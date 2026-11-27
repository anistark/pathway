<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/logo.svg">
    <img src="assets/logo-on-light.svg" width="96" alt="Pathway logo">
  </picture>
</p>

<h1 align="center">Pathway</h1>

<p align="center">Walk a sphere through an endless lattice of tetrahedra.<br>Every step is saved, so you can rewind, replay and fork.</p>

## Get it

```sh
git clone <repo-url> pathway
cd pathway
```

## Run it

```sh
just serve            # http://localhost:8000
just serve 0.0.0.0    # also reachable from other devices on your network
```

Arguments are `just serve <host> <port>`. Without [just](https://just.systems), run `python3 -m http.server 8000`, or open `index.html` directly.
