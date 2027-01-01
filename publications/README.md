# Publications

Papers whose results are formalized in ATLAS, each in its own folder
`publications/<slug>/`. The slug is a short, lowercase name with hyphens. A folder
holds:

- `README.md`: what the paper shows, its main results linked to the Lean
  declarations that state them, and what is fully proved, conditional or partial;
- `paper.yaml`: the paper's title, authors, how to cite it, and its topics, named
  by the subjects of [`graph/taxonomy.json`](../graph/taxonomy.json);
- the paper itself, as a PDF and an interactive HTML page, where its license
  allows.

Reusable results go in [`library/`](../library/), where other work can import them.
The checks refuse Lean files here, since no library builds them yet. To add a
library, declare it in `lakefile.toml` and in the checks that list the libraries.
