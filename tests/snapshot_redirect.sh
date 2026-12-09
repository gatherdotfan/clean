#!/bin/sh
# Where a server's redirect from the generic name of its snapshot (/snapshot.tar.bz2) leads. Agave's RPC answers
# with the archive's path from the root (/snapshot-<slot>-<hash>.tar.zst); HTTP allows a path relative to the one
# asked for (snapshot-<slot>-<hash>.tar.zst) and a URL of the same server (http://HOST:PORT/...) too. The download
# refused both as another host's, and --find asked for them as they came, which a server does not serve.
# A redirect to another server is still refused. A permanent redirect (308), which a server in front of Agave's
# may answer with, is followed as the others are: it was taken for an answer of its own.
#
#   tests/snapshot_redirect.sh      (needs build/leansol and python3)
set -u
cd "$(dirname "$0")/.."
B=build/leansol
W=build/tests/snapshot-redirect
NAME=snapshot-1200-9r67SHZcBSFAZhBiAw2cgPsB5TsArx9nHqasU2regDhs.tar.zst
mkdir -p $W
rm -f $W/ports
pass=0
fail=0

# Servers that serve the archive at /NAME and /dir/NAME, and redirect any path that ends in /snapshot.tar.bz2:
# one to the bare name (relative), one to a URL of itself, one to a URL of another address, one to the path from
# the root with 308. And a node's nodes.json, in which validators at all but the third announce the snapshot.
python3 - tests/snapshots/$NAME $W/ports <<'EOF' &
import sys, time, threading, http.server, socketserver
archive = open(sys.argv[1], 'rb').read()
name = sys.argv[1].rsplit('/', 1)[1]
class Server(socketserver.ThreadingMixIn, http.server.HTTPServer):
    daemon_threads = True
    allow_reuse_address = True
def rpc(where):
    class H(http.server.BaseHTTPRequestHandler):
        def log_message(self, *a): pass
        def answer(self, body):
            port = self.server.server_address[1]
            if self.path.endswith('/snapshot.tar.bz2'):
                to = {'relative': name, 'url': 'http://127.0.0.1:%d/%s' % (port, name),
                      'other': 'http://127.0.0.2:%d/%s' % (port, name), 'permanent': '/' + name}[where]
                examples = {'/chapter/snapshot.tar.bz2': '/' + name + '#overview',
                            '/empty/snapshot.tar.bz2': '',
                            '/fragment/snapshot.tar.bz2': '#overview',
                            '/dir/sub/snapshot.tar.bz2': '../' + name,
                            '/space/snapshot.tar.bz2': '/weekly archive/' + name,
                            '/tab/snapshot.tar.bz2': '/weekly\tarchive/' + name}
                to = examples.get(self.path, to)
                self.send_response(308 if where == 'permanent' else 303); self.send_header('Location', to); self.send_header('Content-Length', '0'); self.end_headers()
            elif self.path in ('/query/' + name, '/mirror/' + name):
                # a redirect that changes the query alone, the path kept (one with a URL in its query)
                to = {'/query/': '?download=1', '/mirror/': '?from=http://127.0.0.2/x'}[self.path[:self.path.index('/', 1) + 1]]
                self.send_response(302); self.send_header('Location', to); self.send_header('Content-Length', '0'); self.end_headers()
            elif self.path in ('/' + name, '/dir/' + name, '/query/' + name + '?download=1',
                               '/mirror/' + name + '?from=http://127.0.0.2/x'):
                self.send_response(200); self.send_header('Content-Length', str(len(archive))); self.end_headers()
                if body:
                    try:
                        self.wfile.write(archive)
                    except OSError:
                        pass
            else:
                self.send_response(404); self.send_header('Content-Length', '0'); self.end_headers()
        def do_HEAD(self): self.answer(False)
        def do_GET(self): self.answer(True)
    return Server(('127.0.0.1', 0), H)
rel, url, other, perm = rpc('relative'), rpc('url'), rpc('other'), rpc('permanent')
line = lambda port: '    {"identity": "x", "rpc": "127.0.0.1:%d", "fullSnapshot": "1200-9r67SHZcBSFAZhBiAw2cgPsB5TsArx9nHqasU2regDhs", "incrementalSnapshot": null, "snapshotSlot": null}' % port
body = ('{\n  "tipSlot": 1300,\n  "nodes": [\n' + ',\n'.join(line(s.server_address[1]) for s in (rel, url, perm)) + '\n  ]\n}\n').encode()
class N(http.server.BaseHTTPRequestHandler):
    def log_message(self, *a): pass
    def do_GET(self):
        self.send_response(200); self.send_header('Content-Length', str(len(body))); self.end_headers(); self.wfile.write(body)
nodes = Server(('127.0.0.1', 0), N)
servers = [rel, url, other, nodes, perm]
for s in servers:
    threading.Thread(target=s.serve_forever, daemon=True).start()
open(sys.argv[2], 'w').write(' '.join(str(s.server_address[1]) for s in servers) + '\n')
time.sleep(120)
EOF
PY=$!
trap 'kill $PY 2>/dev/null' EXIT
for _ in $(seq 50); do [ -s $W/ports ] && break; sleep 0.1; done
read REL URL OTHER NODES PERM < $W/ports || { echo "FAIL  the test servers did not start"; exit 1; }
# check NAME WANT_EXIT PATTERN ARGS...: `leansol snapshot ARGS` must exit WANT_EXIT and print a line matching PATTERN
check() {
  name=$1; want=$2; pattern=$3; shift 3
  $B snapshot "$@" > $W/out.txt 2>&1
  code=$?
  if [ $code -eq "$want" ] && grep -qE -- "$pattern" $W/out.txt; then
    echo "ok    $name"; pass=$((pass + 1))
  else
    echo "FAIL  $name (exit $code, wanted $want and /$pattern/)"; tail -3 $W/out.txt; fail=$((fail + 1))
  fi
}

check "a redirect to a relative path" 0 "^result       manifest read" --from 127.0.0.1:$REL --peek --nodes 127.0.0.1:9
check "  of a path in a directory" 0 "^result       manifest read" --url http://127.0.0.1:$REL/dir/snapshot.tar.bz2 --peek --nodes 127.0.0.1:9
check "a redirect to a URL of the same server" 0 "^result       manifest read" --from 127.0.0.1:$URL --peek --nodes 127.0.0.1:9
check "  loaded from there, verified" 0 "^result       verified" --from 127.0.0.1:$URL --accounts $W/store --workers 2 --replace --nodes 127.0.0.1:9
check "a permanent redirect" 0 "^result       manifest read" --from 127.0.0.1:$PERM --peek --nodes 127.0.0.1:9
check "a redirect to another server: refused" 1 "redirects to another host \(http://127\.0\.0\.2:$OTHER/$NAME\)" --from 127.0.0.1:$OTHER --peek --nodes 127.0.0.1:9
check "fragment stays with the client" 0 "^result       manifest read" --url "http://127.0.0.1:$REL/chapter/snapshot.tar.bz2" --peek --nodes 127.0.0.1:9
# a redirect to a query alone keeps the path (RFC 3986 5.2.2): it asked for /query/?download=1, which is not served
check "a redirect to a query alone" 0 "^result       manifest read" --url "http://127.0.0.1:$REL/query/$NAME" --peek --nodes 127.0.0.1:9
check "  one with a URL in its query" 0 "^result       manifest read" --url "http://127.0.0.1:$REL/mirror/$NAME" --peek --nodes 127.0.0.1:9
check "a redirect up a directory (..)" 0 "^result       manifest read" --url "http://127.0.0.1:$REL/dir/sub/snapshot.tar.bz2" --peek --nodes 127.0.0.1:9
check "fragment-only redirect" 1 "redirect Location names only a fragment" --url "http://127.0.0.1:$REL/fragment/snapshot.tar.bz2" --peek --nodes 127.0.0.1:9
check "empty redirect value" 1 "empty Location" --url "http://127.0.0.1:$REL/empty/snapshot.tar.bz2" --peek --nodes 127.0.0.1:9
for invalid in space tab; do
  check "redirect containing $invalid" 1 "Location contains a space or control character" --url "http://127.0.0.1:$REL/$invalid/snapshot.tar.bz2" --peek --nodes 127.0.0.1:9
done
# --find asks for the archive where the redirect leads, and lists that (--base: one at a time, nothing read)
check "--find: the relative one serves it" 0 "^      leansol snapshot --url http://127\.0\.0\.1:$REL/$NAME$" --find --base 1200 --private --nodes 127.0.0.1:$NODES
check "--find: the one of a URL serves it" 0 "^      leansol snapshot --url http://127\.0\.0\.1:$URL/$NAME$" --find --base 1200 --private --nodes 127.0.0.1:$NODES
check "--find: the one of a permanent redirect serves it" 0 "^      leansol snapshot --url http://127\.0\.0\.1:$PERM/$NAME$" --find --base 1200 --private --nodes 127.0.0.1:$NODES

echo "snapshot_redirect: $pass passed, $fail failed"
[ $fail -eq 0 ]
