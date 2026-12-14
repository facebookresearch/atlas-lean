# Diminishing entropy gains from random cuts of an existing interval partition

A unit-uniform signal is reported by its cell. Add independent unit-uniform cut locations
and make the locations known to the decoder. Write $S_j$ for the sum of the $j$th powers
of the initial cell lengths. The expected gain in cell-label entropy from one cut is
$S_2/2$ nats. The second cut adds $S_2/2-S_3/6$ in expectation. In particular the decline
in marginal information is strictly positive for every finite partition, including the
single-cell starting design. Zero-length cells need not be removed.

## Sources

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition of August 16, 2024, Exercise III.20, p. 334 (independent unit-uniform draws). Proved here: the first and second cut gains as weighted integrals over the relative cut location. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>
