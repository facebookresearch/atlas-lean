# Publications

Papers whose results are formalized in ATLAS, one folder per paper:
`publications/<slug>/`, where the slug is a short, lowercase name with hyphens.

A paper's folder holds:

- `README.md`: what the paper shows, its main results linked to the Lean
  declarations that state them, and what is fully proved, conditional or
  partial;
- `paper.yaml`: the paper's metadata (title, authors, how to cite it, and its
  topics, named by the subjects of [`graph/taxonomy.json`](../graph/taxonomy.json));
- the paper itself, as a PDF and an interactive HTML page, where its license
  allows.

A paper's reusable results go into [`library/`](../library/), where other
developments can import them, rather than staying in its folder. Paper-specific
Lean modules go under `publications/Publications/`. Build them with
`lake build Publications`.

There are no papers here yet.
