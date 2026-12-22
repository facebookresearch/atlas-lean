# Even circuits and the first minimum

Let $p$ list the weights in directed play order,
starting at the current heap. Assume an even number of vertices, at least three, and every
weight greater than one. Write $m$ for the minimum weight. The starting player wins exactly
when the earliest occurrence of $m$ has even one-based index: the zero-based list index plus
one is divisible by two. Later ties do not affect the criterion.

## Sources

- Éric Duchêne and Gabriel Renault, [*Vertex Nim played on graphs*](https://arxiv.org/pdf/1208.0722v1), arXiv:1208.0722v1, 3 August 2012, §2, Theorem 3, even-length case.
