# Khot and Micciancio theorem: hardness of approximating the Shortest Vector Problem (SVP)

Approximating the Shortest Vector Problem (SVP) in Euclidean lattices within any constant factor is $\mathsf{NP}$-hard under randomized reductions, and even $2^{(\log n)^{1 - \varepsilon}}$-approximation is hard under quasipolynomial randomized reductions (starting from $2^{(\log n)^{1/2 - \varepsilon}}$ in Khot, 2005 and sharpened by Haviv and Regev, 2012).

**Theorem (Micciancio, 2001; Khot, 2005; Haviv and Regev, 2012).** For the $\ell_2$ Shortest Vector Problem $\mathrm{GapSVP}_\gamma$ on $n$-dimensional integer lattices:

1. (**Constant-factor $\mathsf{NP}$-hardness**) For every constant $\gamma \ge 1$, $\mathrm{GapSVP}_\gamma$ is $\mathsf{NP}$-hard under polynomial-time randomized reductions (so unless $\mathsf{NP} = \mathsf{RP}$, no polynomial-time algorithm approximates $\lambda_1(L)$ within any constant factor).
2. (**Subpolynomial inapproximability**) For every $\varepsilon > 0$, $\mathrm{GapSVP}_\gamma$ with $\gamma(n) = 2^{(\log n)^{1 - \varepsilon}}$ (originally $2^{(\log n)^{1/2 - \varepsilon}}$ by Khot, sharpened to $2^{(\log n)^{1 - \varepsilon}}$ by Haviv–Regev) cannot be solved in polynomial time unless $\mathsf{NP} \subseteq \mathsf{RTIME}(2^{\mathrm{polylog}(n)})$.

## Depends on

- [Approximate lattice problems GapSVP and SIVP](../../../ComputerScience/cryptography/public-key/isogeny-and-lattice-foundations/worst-case-to-average-case-lattice-reductions/gapsvp-and-sivp.md)
- [The class RP](../../complexity-classes/time-and-space-complexity-classes/rp.md)
- [Binary promise reductions for lattice and decoding problems](promise-reductions-for-lattices-and-linear-codes.md)

## Proof depends on

- [CLOSEST VECTOR PROBLEM is NP-complete](../../np-completeness/number-and-packing-problems/closest-vector-problem/closest-vector-np-complete.md)

## Expansion

Formalize locally dense lattices (Ajtai, 1998; Micciancio, 2001) and augmented tensor products of lattices. Build the Khot / Haviv–Regev reduction pipeline from [NP-completeness of CVP](../../np-completeness/number-and-packing-problems/closest-vector-problem/closest-vector-np-complete.md) / Gap-CVP hardness: (1) construct randomized locally dense lattices $(L, t)$ where the shifted lattice $L - t$ contains exponentially many short vectors near a sphere while $L$ has no unusually short vectors (using BCH error-correcting codes and prime-number sieving); (2) reduce hard Gap-CVP instances (with small approximation factor) to $\mathrm{GapSVP}$ with factor $> 1 + \delta$ using a locally dense lattice gadget; and (3) amplify the approximation factor from $1 + \delta$ to any constant (and to $2^{(\log n)^{1 - \varepsilon}}$ in quasipolynomial time) via augmented tensor powers of lattices.

## Sources

- D. Micciancio, "The shortest vector in a lattice is hard to approximate to within some constant", *SIAM Journal on Computing* 30(6) (2001), 2008–2035 (conference version: *FOCS 1998*, 92–98).
- S. Khot, "Hardness of approximating the shortest vector problem in lattices", *Journal of the ACM* 52(5) (2005), 789–808 (conference version: *FOCS 2004*, 126–135).
- I. Haviv and O. Regev, "Tensor-based hardness of the shortest vector problem to within almost polynomial factors", *Theory of Computing* 8 (2012), 513–531.
