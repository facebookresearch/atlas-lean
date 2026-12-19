# Publications

Papers whose results are formalized in ATLAS, one folder per paper:
`publications/<slug>/`, where the slug is a short, lowercase name with hyphens.

A paper's folder holds:

- `README.md`: what the paper shows, its main results linked to the Lean
  declarations that state them, and what is fully proved, conditional or
  partial;
- `paper.yaml`: the paper's metadata (title, authors, how to cite it, and its
  topics, named by the subjects of [`scripts/taxonomy.json`](../scripts/taxonomy.json));
- the paper itself, as a PDF and an interactive HTML page, where its license
  allows.

A paper's reusable results go into [`library/`](../library/), where other
developments can import them, rather than staying in its folder. No Lake library
builds Lean files placed here yet, and the repository's checks refuse them: Lean
here needs a library declared in `lakefile.toml` and in the checks that list the
libraries.

There are no papers here yet.
