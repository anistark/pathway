# Serve Pathway at http://<host>:<port>.
#   just serve            this machine only
#   just serve 0.0.0.0    every interface: your local network and Tailscale
serve host="127.0.0.1" port="8000":
    python3 -m http.server {{port}} --bind {{host}}
