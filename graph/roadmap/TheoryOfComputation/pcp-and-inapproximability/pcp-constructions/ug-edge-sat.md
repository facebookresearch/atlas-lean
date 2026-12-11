# Satisfaction of one unique-game edge

For a labelling `L : Fin V → Fin n`,
an edge `(u, v, p)` with in-range endpoints and an `n`-element permutation
list is satisfied exactly when `π_e (L u) = L v`, read off the list as
`p[(L u).val] = (L v).val`; edges with an out-of-range endpoint or a
permutation list of the wrong length are unsatisfied.

## Sources

- S. Khot, "On the Unique Games Conjecture", _Proceedings of the 25th IEEE Conference on Computational Complexity_, 2010, Section 2.4.
