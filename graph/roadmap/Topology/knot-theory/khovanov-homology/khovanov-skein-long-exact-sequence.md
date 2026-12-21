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
- [Exactness of the six-term segments of the long exact homology sequence](../../../CategoryTheory/homological-algebra/complexes-and-homology/homology-sequences-and-functoriality/long-exact-homology-sequence.md)

## Proof depends on

- [Khovanov bigraded cochain complex and Khovanov homology](khovanov-bigraded-chain-complex.md)
- [Exactness of the six-term segments of the long exact homology sequence](../../../CategoryTheory/homological-algebra/complexes-and-homology/homology-sequences-and-functoriality/long-exact-homology-sequence.md)

## Sources

- P. Turner, *Five lectures on Khovanov homology*, J. Knot Theory Ramifications 26 (2017), no. 3, 1741009, Lecture Three, Section "A long exact sequence", [doi:10.1142/S0218216517410097](https://doi.org/10.1142/S0218216517410097).
- E. S. Lee, *An endomorphism of the Khovanov invariant*, Adv. Math. 197 (2005), no. 2, 554-586, Section 3.1, Theorem 3.1, [doi:10.1016/j.aim.2004.10.015](https://doi.org/10.1016/j.aim.2004.10.015).
