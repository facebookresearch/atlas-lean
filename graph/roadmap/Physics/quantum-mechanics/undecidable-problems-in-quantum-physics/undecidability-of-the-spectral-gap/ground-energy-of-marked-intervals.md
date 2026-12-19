# Additivity of the computation energy over legal segments

Fix the machine, input, marker evolution and penalties in the single-tape construction. In a properly bounded legal signature with $k\ge1$ successive segments of admissible interior widths $w_1,\ldots,w_k$, let $H_s$ be the restriction of that computation and marker Hamiltonian to the signature block. If $\nu(w)$ is the single-segment ground energy at interior width $w$, then

$$
\lambda_{\min}(H_s)=\sum_{i=1}^k\nu(w_i).
$$

## Depends on

- [Marker signatures and bounded tape segments](marker-signature-sectors.md)
- [Sign of the energy on one marked tape](energy-sign-on-one-tape.md)
- [Ground Energy](ground-energy.md)

## Proof depends on

- [Path factors of a bounded marker walk](legal-marker-walk-grid.md)
- [Initializing a machine history inside a marked segment](segment-history-initialization.md)

## Sources

- J. Bausch, T. S. Cubitt, A. Lucia and D. Perez-Garcia, [*Undecidability of the spectral gap in one dimension*](https://arxiv.org/pdf/1810.01858v2), Physical Review X 10 (2020), 031038; read in arXiv:1810.01858v2, whose numbering and pages are used: §VI, Lemma 21, p. 18.
