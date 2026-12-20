# Next circuit after a removal

Let $t$ list the heaps following the current one. If its
new weight is zero, delete it; if a positive weight $r$ remains, place that weight at the back
of $t$. In either case the next surviving heap becomes current.

## Sources

- Éric Duchêne and Gabriel Renault, [*Vertex Nim played on graphs*](https://arxiv.org/pdf/1208.0722v1), arXiv:1208.0722v1, 3 August 2012, Definition 2 and §2, directed circuits.
