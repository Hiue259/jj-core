// ---------------------------------------------------------------- the messages that stay open (session.h), as the room uses them
// A password that is given in the room of messages opens the session, for reading and for sending; while it is open nothing is asked for. What it answers is put together as the short run of the
// wallet program would have said it (messages.h), so that everything behind it is the same: what is certain, what is not, what the closing window asks, a room that was left meanwhile.
static const wchar_t* oturumNeden(int neden, const std::string& kod) { // why it ended; empty: the user wanted it
  switch (neden) {
  case MO_ISTEK: return L"";
  case MO_AYRILDI: return D(L"Bilgisayardan ayrıldın.");
  case MO_YER: return D(L"Başka bir ağa, cüzdana ya da hesaba geçildi.");
  case MO_BOS: return D(L"Bir süredir kullanılmadı.");
  case MO_SURE: return D(L"Açık kalma süresi doldu.");
  case MO_SAAT: return D(L"Bilgisayarın saati değişti.");
  case MO_AG: return D(L"Düğüm başka bir JJ ağında.");
  case MO_SUSTU: return D(L"Cüzdan programı cevap vermedi.");
  case MO_COKTU: return D(L"Cüzdan programı beklenmedik biçimde kapandı.");
  }
  return kod == "surec" || kod.empty() ? D(L"Cüzdan programı mesajları açamadı.") : L"";
}
static bool oturumVar(const KasaYeri& yer) { return moAcik(yer); }
static bool oturumda() { // the form that is shown needs no password
  if (ozRenk != 1 || !ozPencere) return false;
  parolaYeriYazi(); // the place of an empty field follows the picture's choice
  return moAcik(parolaYer);
}
static std::wstring oturumYazi() { // beside the title of the list; another account in the form ends it (moSaat)
  return moHazir ? yerKoy(D(L"Açık, en geç {1}"), saatDakika(moBiter)) : std::wstring();
}
struct OturumIs { // the job of a button that waits for its answer
  int no = 0;
  std::string cevap, kime;
  long long zaman = 0; // the message has gone, and this time was signed
  DWORD kod = 0;
  HANDLE bitti = nullptr;
};
static OturumIs* oturumBekleyen = nullptr; // on the stack of the one who waits; the thread of the windows does one job at a time
static bool oturumYeniye = false;          // a notice leads to the newest message that was not read
static std::string oturumOkunan(MoHaber& h) { // a reading, as `msg-read` would have written it
  std::string s = "{\"mesajlar\":[";
  size_t boy = 200 + h.atlanan.size() * 90;
  for (const std::string& m : h.mesaj) boy += m.size() + 1;
  s.reserve(boy); // one copy
  for (std::string& m : h.mesaj) {
    if (&m != &h.mesaj[0]) s += ",";
    s += m;
    sil(m);
  }
  s += "],\"gosterilmeyen\":[";
  for (const std::string& a : h.atlanan) s += (&a != &h.atlanan[0] ? "," : "") + jsonMetin(a);
  return s + "],\"son\":true,\"gidenEksik\":" + (h.gidenEksik ? "true" : "false") + ",\"dahaVar\":" + (h.dahaVar ? "true" : "false") + ",\"kutu\":" + jsonMetin(moKutu) + ",\"adres\":" + jsonMetin(moAdres) +
         ",\"enCok\":" + std::to_string(moEnCok) + "}\n";
}
static void oturumBitti(const MoHaber& h) { // the one way in which it leaves the room: nothing that was read stays. An unsent text and its recipient do
  for (OdaIs& s : odaIsler[1]) // the texts of what has gone; those that did not go are still in the form
    if (!s.surer && s.soz.empty()) sil(s.alan[1]);
  oturumYeniye = false;
  if (ozRenk != 1 || !ozPencere) return;
  const bool vardi = mesajVar;
  if (vardi) {
    mesajSil();
    odaListeSil();
    odaListeBas = 0;
    odaAcikSatir = -1;
    if (ozCikti) {
      const std::wstring n = oturumNeden(h.neden, h.kod);
      odaBosYazi.clear();
      MoveWindow(ozCikti, odaCiktiYeri.left, odaCiktiYeri.top, odaCiktiYeri.right - odaCiktiYeri.left, odaCiktiYeri.bottom - odaCiktiYeri.top, FALSE);
      SetWindowTextW(ozCikti, (n + (n.empty() ? L"" : L" ") + D(L"Mesajlar kapandı ve buradan silindi. Yeniden okumak için kasa parolanı yaz.")).c_str());
      ShowWindow(ozCikti, SW_SHOWNA);
    }
  }
  if (!odaDC || odaSonuyor) return;
  odaYerlesim(); // the field for the password is there again
  odaYenile();
}
static void oturumYeniAc() { // after a notice: the conversation in which the newest one that was not read stands
  if (!oturumYeniye) return;
  oturumYeniye = false;
  int en = -1;
  long long an = 0;
  for (size_t i = 0; i < odaSatirlar.size() && i < mesajKisi.size(); i++)
    for (size_t m : mesajKisi[i].l)
      if (odaSatirlar[i].yeni && !odaSatirlar[i].uyari && !mesajlar.l[m].giden && !kutuOkunduMu(mesajlar.l[m].zarf) && (en < 0 || mesajlar.l[m].zaman > an)) en = (int)i, an = mesajlar.l[m].zaman;
  if (en >= 0) konusmaAc(en);
}
#ifdef JJ_DENETIM
static bool denemeOturum = false; // check build: a trial takes what happens itself
#endif
static void oturumDagit() { // what has happened goes to whoever waits for it, and to the room
#ifdef JJ_DENETIM
  if (denemeOturum) return;
#endif
  for (MoHaber h; moAl(h);) {
    OturumIs* const b = oturumBekleyen && oturumBekleyen->no == h.no && h.no ? oturumBekleyen : nullptr;
    auto ver = [&](std::string c, DWORD kod) {
      b->cevap = std::move(c);
      b->kod = kod;
      oturumBekleyen = nullptr;
      SetEvent(b->bitti);
    };
    auto neden = [&] { // the word for one that did not begin: why the session could not be opened, else that it has ended
      mesajBittiNeden.clear();
      for (const MoHaber& s : moHaberler)
        if (s.olan == MO_KAPANDI) {
          if (s.neden == MO_ACILMADI) return s.kod.empty() ? std::string("surec") : s.kod;
          mesajBittiNeden = oturumNeden(s.neden, s.kod);
          break;
        }
      return h.kod;
    };
    switch (h.olan) {
    case MO_ACIK:
      if (ozRenk == 1 && ozPencere && odaDC && !odaSonuyor) {
        odaYerlesim();
        odaYenile();
      }
      break;
    case MO_OKUNDU: {
      std::string c = oturumOkunan(h);
      if (b) ver(std::move(c), 0);
      else {
        Silen cSil(c);
        if (ozRenk != 1 || !ozPencere || !odaHazir || odaSonuyor || !moAcik(simdikiKasa())) break;
        mesajListeKur(c, moYeri);
        oturumYeniAc();
        odaYenile();
      }
      break;
    }
    case MO_OKUNAMADI: // one that nobody has asked for: what stands there stays
      if (b) ver("{\"hata\":" + jsonMetin(neden()) + "}\n", 1);
      else if (ozRenk == 1 && ozPencere && !mesajVar && ozCikti && h.kod != "bitti") SetWindowTextW(ozCikti, (L"HATA: " + mesajNeden(h.kod)).c_str());
      break;
    case MO_GITTI:
      if (b) b->zaman = h.zaman; // the word about the copy follows
      break;
    case MO_KOPYA:
      if (b)
        ver("{\"tamam\":true,\"alici\":" + jsonMetin(b->kime) + ",\"zaman\":" + std::to_string(b->zaman) + ",\"kopya\":" + (h.kopyaBelli ? h.id.empty() ? "false" : "true" : h.id.empty() ? "null" : "false") + ",\"id\":" + jsonMetin(h.id) + ",\"kutu\":" + jsonMetin(moKutu) + "}\n", 0);
      break;
    case MO_GITMEDI:
    case MO_BILINMEZ:
      if (b) ver("{\"tamam\":false,\"hata\":" + jsonMetin(h.olan == MO_GITMEDI ? neden() : "bilinmiyor") + ",\"enCok\":" + std::to_string(moEnCok) + "}\n", 1);
      break;
    case MO_KAPANDI: oturumBitti(h); break;
    }
  }
}
static void oturumKapat() { // "Şimdi kapat"
  moKapat(MO_ISTEK);
  oturumDagit();
}
// msg-read and msg-send of the room (cuzdanKomutu), with the answer that the short run would have written. The keys and the mouse are dropped meanwhile, as with every job; what ends the session is
// heard at once
static std::string oturumIsi(const std::vector<std::string>& kalan, const std::string& parola, DWORD& kod, const KasaYeri& yer) {
  kod = 1;
  const bool okuma = kalan[0] == "msg-read";
  auto olmadi = [&](const char* neden) { return std::string(okuma ? "{\"hata\":\"" : "{\"tamam\":false,\"hata\":\"") + neden + "\"}\n"; };
  if (!moAcik(yer)) {
    if (parola.empty()) return olmadi("bitti");
    oturumKapat(); // of another account, or one that is of no use any more: its texts go before the new ones come
    if (!moAc(parola, yer)) return olmadi("surec");
  }
  OturumIs b;
  if (!okuma) b.kime = tamAdresi(kalan[1]);
  b.no = okuma ? moOku(true, GetTickCount64()) : moGonder(b.kime, kalan[2], GetTickCount64());
  if (!b.no) {
    oturumDagit();
    return olmadi(okuma ? "bitti" : b.kime.empty() ? "adres" : moVar() ? "uzun" : "bitti"); // it was not taken
  }
  const ParaYolda yolda(okuma ? 0 : 4); // the closing window asks
  b.bitti = CreateEventW(nullptr, TRUE, FALSE, nullptr);
  if (!b.bitti) { // it is not waited for: whether it goes is not known
    kod = 1;
    return "";
  }
  oturumBekleyen = &b;
  oturumDagit();
  arkada([&] { WaitForSingleObject(b.bitti, INFINITE); }); // session.h ends whatever is silent for too long
  CloseHandle(b.bitti);
  kod = b.kod;
  return std::move(b.cevap);
}
static void oturumBurada() { // the user types or clicks in the room
  if (moHazir && odaHazir && oturumda()) moBurada(GetTickCount64());
}
static void oturumYenile(bool yeniye) { // the room has opened, or something new is in the box: read again without being asked. yeniye: a notice leads there
  if (ozRenk != 1 || !ozPencere || !moAcik(simdikiKasa())) return;
  if (yeniye) oturumYeniye = true;
  moOku(false, GetTickCount64());
}
static void oturumOdada() { // the room is there; one that has read already, before that, does not need it twice
  if (!mesajVar) oturumYenile(false);
}
static void oturumOnde() { // the conversation that is open got something while the user was in another program: read when he is back
  if (!konusmaAcik() || mesajYeri.hesap || !odaOnde()) return;
  for (size_t i : mesajKisi[odaAcikSatir].l)
    if (!mesajlar.l[i].giden && !kutuOkunduMu(mesajlar.l[i].zarf)) return konusmaOkundu();
}
#ifdef JJ_DENETIM
static void oturumDenemesi() { // for a trial that opens only a room: takes the lines and looks at the clock as the window of the picture does
  WNDCLASSW s{};
  s.hInstance = ornek;
  s.lpszClassName = L"JJOturumDenemesi";
  s.lpfnWndProc = [](HWND h, UINT m, WPARAM w, LPARAM l) -> LRESULT {
    if (m != WM_APP + 16 && m != WM_TIMER) return DefWindowProcW(h, m, w, l);
    if (m == WM_TIMER) moSaat(GetTickCount64());
    else moGeldi((int)w, l);
    oturumDagit();
    return 0;
  };
  RegisterClassW(&s);
  moPencere = CreateWindowExW(0, s.lpszClassName, L"", 0, 0, 0, 0, 0, HWND_MESSAGE, nullptr, ornek, nullptr);
  SetTimer(moPencere, 1, 2000, nullptr);
}
#endif
