# Trace identity for SL(2,C) and the Mandelstam relations

**Theorem.** For all $A, B \in SL(2, \mathbb{C})$, $\operatorname{tr} A \operatorname{tr} B = \operatorname{tr}(AB) + \operatorname{tr}(AB^{-1})$. Consequently traces of holonomies of an $SU(2)$ or $SL(2, \mathbb{C})$ connection around loops through a common point satisfy $T[\alpha]\, T[\beta] = T[\alpha\beta] + T[\alpha\beta^{-1}]$, the relation underlying loop variables.

Setting for the second part. Let $P \to \Sigma$ be a principal bundle with structure group $G = SU(2)$ or $SL(2, \mathbb{C})$ and $\omega$ a connection on it. For a piecewise smooth loop $\gamma$ based at $x \in \Sigma$, let $h_\gamma \in G$ be its holonomy in the fundamental representation (defined up to conjugation by the choice of a point in the fibre over $x$), with the convention $h_{\alpha\beta} = h_\alpha h_\beta$ for the composed loop $\alpha\beta$, and set $T[\gamma] = \operatorname{tr} h_\gamma$.

1. $\operatorname{tr} A \operatorname{tr} B = \operatorname{tr}(AB) + \operatorname{tr}(AB^{-1})$ for $A, B \in SL(2, \mathbb{C})$.
2. $T[\gamma]$ does not depend on the point chosen in the fibre, $T[\gamma^{-1}] = T[\gamma]$, and $T$ of the constant loop is $2$.
3. $T[\alpha]\, T[\beta] = T[\alpha\beta] + T[\alpha\beta^{-1}]$ for loops $\alpha, \beta$ based at $x$.

## Depends on

None.

## Proof depends on

- [Cayley–Hamilton theorem](../../../LinearAlgebra/eigenvalues-and-canonical-forms/characteristic-polynomials-traces-and-newton-identities/characteristic-polynomials-and-the-cayley-hamilt/cayley-hamilton-theorem/aeval-self-charpoly.md)

## Expansion

By the Cayley–Hamilton theorem a $2 \times 2$ matrix with determinant one satisfies $B^2 - (\operatorname{tr} B) B + I = 0$, so $B + B^{-1} = (\operatorname{tr} B)\, I$; multiplying by $A$ and taking traces gives part 1. Part 2 holds because a change of point conjugates $h_\gamma$, and $\operatorname{tr}(B^{-1}) = \operatorname{tr} B$ follows from the same identity. Part 3 is part 1 applied to holonomies. In Major's spinor convention ($\varepsilon_{01}=\varepsilon^{01}=1$), $\varepsilon_{AB}\varepsilon^{CD} = \delta_A{}^C \delta_B{}^D - \delta_A{}^D \delta_B{}^C$. This is the spinor identity underlying the skein relation used in the [theta network evaluation](theta-network-evaluation.md).

## Sources

- C. Rovelli and L. Smolin, "Loop space representation of quantum general relativity", Nuclear Physics B 331 (1990), 80–152. https://doi.org/10.1016/0550-3213(90)90019-A
- S. A. Major, "A spin network primer", American Journal of Physics 67 (1999), 972–980; arXiv:gr-qc/9905020v2, Section 2.1 (the spinor identity). https://doi.org/10.1119/1.19175
- W. M. Goldman, "Trace coordinates on Fricke spaces of some simple hyperbolic surfaces", in *Handbook of Teichmüller Theory*, Vol. II (EMS, 2009), pp. 611–684, [doi:10.4171/055-1/16](https://doi.org/10.4171/055-1/16); arXiv:0901.1404v1, Section 2.2, Theorem 2.2.1, Eq. (2.2.5) (part 1), and Eqs. (2.2.1)–(2.2.4) (the trace of the identity, Cayley–Hamilton and the trace of the inverse). https://arxiv.org/abs/0901.1404v1
