# p-typical formal group laws

Fix a prime $p$ and a commutative $\mathbb Z_{(p)}$-algebra $R$. For each prime $q\ne p$, form
$R[\zeta_q]=R[t]/(1+t+\cdots+t^{q-1})$, with $\zeta_q$ the class of $t$.
A one-dimensional commutative formal group law $F$ over $R$ is **$p$-typical** if

$$
x+_F\zeta_q x+_F\cdots+_F\zeta_q^{q-1}x=0
\quad\text{in }R[\zeta_q][[x]]
$$

for every such $q$, where $+_F$ denotes addition by $F$. This is Ravenel's vanishing condition: his series applies the inverse $q$-series $[1/q]_F$ to the displayed sum, which does not change whether it vanishes. The definition allows $p$-torsion in $R$. When $R$ is torsion free, it is equivalent to the logarithm over $\mathbb Q\otimes_{\mathbb Z}R$ having the form $x+\ell_1x^p+\ell_2x^{p^2}+\cdots$.

Cartier's $p$-typicalization gives a canonical strict isomorphism from each law over $R$ to a $p$-typical one. The universal $p$-typical law is defined over $\mathbb Z_{(p)}[v_1,v_2,\ldots]$, with $|v_i|=2(p^i-1)$ in homological grading. Every $p$-typical law over $R$ is obtained by applying a unique ring map from this polynomial ring to $R$ to the coefficients of the universal law.

## Depends on

- [Commutative formal group laws](../../../RingTheory/formal-power-series/formal-group-laws-and-cartier-modules/commutative-formal-group-law.md)
- [Strict isomorphisms of formal group laws](formal-group-isomorphisms.md)

## Proof depends on

- [Lazard ring](lazard-ring.md), for the universal law to which Cartier first applies the strict change of coordinate.

## Sources

- D. C. Ravenel, [*Complex Cobordism and Stable Homotopy Groups of Spheres*](https://www.sas.rochester.edu/mth/sites/doug-ravenel/mybooks/ravenel.pdf), 2nd ed., Appendix 2, A2.1.17–18 and A2.1.21–25.
