# Clearing necklace denominators with a quantum digraph

Let $s\ge 1$ and let $p$ be a real polynomial in $s$ variables. Write $\bar p$ for its [penalty polynomial](reciprocal-parabola-penalty.md). For each $i$, take the [necklaces](symmetrized-necklace-digraphs.md) for this $s$. For a nonempty finite tournament $T$ let $A_i,B_i,C_i$ denote their homomorphism densities at lengths $4,8,12$, respectively. Each density is the fraction of all vertex maps that preserve arcs.

One can construct a quantum digraph $f(p)$ (a finite formal linear combination of finite digraphs) and an integer $N>0$ with the following evaluation. When every $A_i>0$, put $x_i=B_i/A_i^2$ and $y_i=C_i/A_i^3$. Then

$$
t(f(p),T)=\left(\prod_{i=1}^s A_i^N\right)\bar p(x,y).
$$

When any $A_i=0$, the same digraph combination has density zero; no ratios need be defined there. Evaluation is linear in the digraphs, and if $p$ has integer coefficients the construction is effective and gives integer coefficients for $f(p)$.

## Construction

Choose $N$ strictly greater than every $2a_i+3b_i$ over the terms $c\prod_i x_i^{a_i}y_i^{b_i}$ of the **full** polynomial $\bar p$ and all $i$. If there are no terms, take $N=1$. Clearing the denominators sends that term to

$$
c\prod_{i=1}^s A_i^{N-2a_i-3b_i}B_i^{a_i}C_i^{b_i}.
$$

All exponents are nonnegative, and every $A_i$ retains at least one factor. Replace each product by the disjoint union of the specified numbers of necklaces: a map of that union preserves its arcs exactly when it does so on every component. This gives the required linear combination, including its evaluation at a zero denominator. For integer input, the coefficients of $\bar p$ are integers and collecting like digraphs uses only integer addition. The choice of beads is effective too: enumerate finite labeled tournaments and the root parameters until the finite conditions of the construction hold; existence guarantees termination.

## Depends on

- [A penalty polynomial for the reciprocal parabola](reciprocal-parabola-penalty.md)
- [Symmetrized necklace digraphs](symmetrized-necklace-digraphs.md)
- [Tournament](../../../directed-graphs/tournaments-and-score-sequences/is-tournament.md)

## Sources

- H. Chen, Y. Lin, J. Ma and F. Wei, “Undecidability of polynomial inequalities in tournaments”, *International Mathematics Research Notices* 2025(11), [rnaf131](https://doi.org/10.1093/imrn/rnaf131). [arXiv:2412.04972v2](https://arxiv.org/abs/2412.04972v2), §1 (density of a disjoint union), Lemma 3.5 and its proof (polynomial expansion), and the zero-denominator case in the proof of Lemma 3.6. The common exponent here is specified by the denominators of the monomials being cleared.
