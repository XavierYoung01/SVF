# Serve check (Nolan, Boss #7720): the web app's own DemoServer over the real pages dir, a throwaway test login.
import sys, tempfile
from pathlib import Path
W = Path.home() / "Projects/web-services/web-demos"
sys.path[:0] = [str(W), str(W / "tests")]
from app import DemoServer
from auth import COOKIE, AuthStore
from state import StateStore
from helpers import http_request, seed_database, start_server, stop_server
slug = sys.argv[1]; pages = W / "pages"
with tempfile.TemporaryDirectory() as t:
    root = Path(t); seed_database(root / "a.db"); auth = AuthStore(root / "a.db"); auth.init()
    st = StateStore(root / "s.db"); st.init()
    srv = DemoServer(("127.0.0.1", 0), pages, auth, st, root / "trash", b"s" * 32); th = start_server(srv)
    h, p = srv.server_address; tok = auth.new_session("allowed"); ok = 0; files = sorted(x for x in (pages / slug).rglob("*") if x.is_file())
    for f in files:
        rel = f.relative_to(pages / slug).as_posix()
        url = f"/p/{slug}/" if rel == "index.html" else f"/p/{slug}/{rel}"
        s, hd, b = http_request(h, p, "GET", url, headers={"Cookie": f"{COOKIE}={tok}"})
        for _ in range(3):  # follow the app's own redirects (the index goes to its capability URL)
            if s not in (301, 302, 303, 307, 308): break
            loc = hd.get("Location"); print("redirect", url, "->", loc.split("/")[1] + "/<cap>/..." if loc.startswith("/v/") else loc)
            s, hd, b = http_request(h, p, "GET", loc, headers={"Cookie": f"{COOKIE}={tok}"})
        ok += s == 200 and b == f.read_bytes()
        if not (s == 200 and b == f.read_bytes()): print("MISMATCH", rel, s)
    print(f"{ok}/{len(files)} byte-identical")
    print("missing:", http_request(h, p, "GET", f"/p/{slug}/nope.json", headers={"Cookie": f"{COOKIE}={tok}"})[0])
    print("no login:", http_request(h, p, "GET", f"/p/{slug}/")[0])
    stop_server(srv, th)
