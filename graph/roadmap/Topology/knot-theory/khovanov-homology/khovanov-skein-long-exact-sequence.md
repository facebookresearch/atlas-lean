# Skein long exact sequence in Khovanov homology

Resolving a single crossing of a link diagram $D$ splits $C(D; R)$ into a short exact sequence of shifted resolution complexes, inducing a long exact skein sequence in Khovanov homology.

Let $D$ be an oriented link diagram, $R$ a commutative ring, and fix a crossing $v$ of $D$. Let $D_0$ and $D_1$ be the diagrams obtained by replacing $v$ with its $0$-smoothing and $1$-smoothing, respectively. Placing $v$ last in the crossing order identifies the subcomplex of states with $\alpha_v = 1$ with a shifted copy of $C(D_1; R)$ and the quotient with a shifted copy of $C(D_0; R)$.

1. If $v$ is a **positive crossing** and $D_0$ inherits the orientation of $D$ (so $n_+(D_0) = n_+(D) - 1$ and $n_-(D_0) = n_-(D)$), while $D_1$ is given any orientation with $c' = n_-(D_1) - n_-(D)$ (so $n_+(D_1) = n_+(D) - 1 - c'$), then with the cohomological shift convention $(M[k])^i = M^{i + k}$ there is a short exact sequence of bigraded cochain complexes

$$
0 \longrightarrow C(D_1; R)[-c' - 1]\{3c' + 2\} \longrightarrow C(D; R) \longrightarrow C(D_0; R)\{1\} \longrightarrow 0
$$

(and symmetrically when $v$ is negative, where $D_1$ is the oriented smoothing with subcomplex $C(D_1; R)\{-1\}$ and quotient $C(D_0; R)[c'']\{1 - 3c''\}$ for $c'' = n_-(D) - n_-(D_0)$).
2. Passing to cohomology yields a long exact sequence of bigraded $R$-modules (preserving quantum degree $j$ at every arrow):

$$
\cdots \longrightarrow \operatorname{Kh}^{i - c' - 1, j - 3c' - 2}(D_1; R) \longrightarrow \operatorname{Kh}^{i, j}(D; R) \longrightarrow \operatorname{Kh}^{i, j - 1}(D_0; R) \xrightarrow{\delta} \operatorname{Kh}^{i - c', j - 3c' - 2}(D_1; R) \longrightarrow \cdots,
$$

whose alternating sum of graded ranks recovers $\widehat{J}_D(q) = q \widehat{J}_{D_0}(q) + (-1)^{c' + 1} q^{3c' + 2} \widehat{J}_{D_1}(q)$.

## Depends on

- [Khovanov bigraded cochain complex and Khovanov homology](khovanov-bigraded-chain-complex.md)
- [Exactness of the six-term segments of the long exact homology sequence](../../../CategoryTheory/homological-algebra/complexes-and-homology/long-exact-homology-sequence.md)

## Proof depends on

- [Khovanov bigraded cochain complex and Khovanov homology](khovanov-bigraded-chain-complex.md)
- [Exactness of the six-term segments of the long exact homology sequence](../../../CategoryTheory/homological-algebra/complexes-and-homology/long-exact-homology-sequence.md)

## Sources

- D. Bar-Natan, *On Khovanov's categorification of the Jones polynomial*, Algebr. Geom. Topol. 2 (2002), 337-370, Section 3.4, [doi:10.2140/agt.2002.2.337](https://doi.org/10.2140/agt.2002.2.337).
- J. Rasmussen, *Khovanov homology and the slice genus*, Invent. Math. 182 (2010), no. 2, 419-447, Section 2.1, [doi:10.1007/s00222-010-0275-6](https://doi.org/10.1007/s00222-010-0275-6).
