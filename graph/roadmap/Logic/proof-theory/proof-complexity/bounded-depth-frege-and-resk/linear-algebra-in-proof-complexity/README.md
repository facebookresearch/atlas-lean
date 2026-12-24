# Linear algebra in proof complexity

Arithmetic proof systems for polynomial identities, short proofs of the determinant identities, and lower bounds for the weak rank principle.

## Arithmetic proof systems for polynomial identities

- [Arithmetic circuit proofs in $\mathbb P_c$](circuit-proofs.md)
- [Arithmetic formula proofs in $\mathbb P_f$](formula-proofs.md)
- [Extended arithmetic formula proofs](extended-formula-proofs.md)
- [Soundness and completeness of $\mathbb P_c$](circuit-proof-soundness-and-completeness.md)
- [Soundness and completeness of $\mathbb P_f$](formula-proof-soundness-and-completeness.md)
- [Polynomial simulation between $\mathbb P_c$ and extended $\mathbb P_f$](circuit-and-extended-formula-simulation.md)
- [Bounding $\mathbb P_c$ proof size by the number of lines](circuit-proof-size-from-lines.md)

All three systems are defined over a semiring. Over a field, the soundness and completeness statements for $\mathbb P_f$ and $\mathbb P_c$ say that an equation between formulas and between circuits, respectively, is provable exactly when its two sides compute the same formal polynomial.

## Remarks

The source's claims beyond the statement above.

Soundness is by induction on the proof and completeness by rewriting both sides as sums of monomials. Proofs are closed under substitution of formulas, respectively circuits, for variables. $\mathbb P_f$ and $\mathbb P_c$ are algebraic analogues of Frege and of circuit Frege (equivalently extended Frege), and over $GF(2)$ they are restricted versions of their propositional counterparts. A short proof of every true identity would put polynomial identity testing in NP. Unlike Frege and extended Frege, these systems [admit balancing and a quasipolynomial simulation of $\mathbb P_c$ by $\mathbb P_f$](balancing-pc-proofs.md).

Source: [P. Hrubeš and I. Tzameret, *Short Proofs for the Determinant Identities*, SIAM Journal on Computing, 2015 (arXiv:1112.6265v2, §1.1, Propositions 1–2 and Remark 3) (not read; unverified)][hrubes2015short].

[hrubes2015short]: https://arxiv.org/abs/1112.6265v2

## Determinant identities and rank lower bounds

- [Short arithmetic proofs of the determinant identities](determinant-identities-pc-proofs.md)
- [Balancing of $\mathbb P_c$ proofs and quasipolynomial simulation by $\mathbb P_f$](balancing-pc-proofs.md)
- [NC$^2$-Frege proofs of the determinant identities and the inversion principle](nc2-frege-determinant-and-inversion.md)
- [Distinct-monomial size of PCR refutations](polynomial-calculus-resolution.md)
- [The weak rank principle](weak-rank-principle.md)
- [Weak rank lower bounds and generators for PCR over $\mathbb F_2$](weak-rank-pcr-f2-lower-bounds.md)
- [Perfect matching encoding of the weak rank principle is hard](weak-rank-perfect-matching-lower-bounds.md)
