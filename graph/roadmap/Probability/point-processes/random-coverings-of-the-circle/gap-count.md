# Number of gaps

Stevens' formula counts the gaps of the coverage by the arcs they follow:
`gapCount a x` is the number of arcs `i` that are followed by a gap, all arcs being present
(`IsGapAfter a Finset.univ x i`).

## Sources

- M. C. Wendl, K. Kota, G. M. Weinstock and M. Mitreva, *Coverage theories for metagenomic DNA sequencing based on a generalization of Stevens' theorem*, Journal of Mathematical Biology 67 (2013) 1141–1161, Section 2.1, Theorem 1 (the number of gaps `B`, here with `α = 1`).
