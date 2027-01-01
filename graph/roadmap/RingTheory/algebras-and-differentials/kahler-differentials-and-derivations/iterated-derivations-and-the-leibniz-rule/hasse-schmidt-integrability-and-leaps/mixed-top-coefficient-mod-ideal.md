# A mixed coefficient detects the top component modulo an ideal

Let $k$ be a commutative ring, $R$ a commutative $k$-algebra, $I$ an ideal of $R$, and $D=(D_r)_{r\ge 0}$ an infinite Hasse–Schmidt $k$-derivation of $R$. Fix an integer $n\ge 2$ and assume $D_r(I)\subseteq I$ for every $0\le r<n$. For all positive integers $i,j$ with $i+j=n$, the coefficient $G^D_{i,j}$ of the mixed composition defect has the form

$$
G^D_{i,j}=\binom{n}{i}D_n+H,
$$

where $H$ is a $k$-linear differential operator on $R$ satisfying $H(I)\subseteq I$. The binomial coefficient acts through its image in $k$. No ideal-preservation hypothesis on $D_n$ is required.

## Depends on

- [The mixed composition defect of a Hasse–Schmidt derivation](mixed-composition-defect.md)
- [Logarithmic higher derivations along an ideal](ideal-preserving-sequences.md)

## Proof depends on

- [Series maps and the group law for higher derivations](composition.md)
- [Logarithmic subgroups and integrable first-component submodules](integrable-submodules.md)

## Proof

Write $D^*_r$ for the degree-$r$ coefficient of the inverse sequence. The coefficient of $u^iv^j$ in the defect is the sum of

$$
\binom{a+b}{a}D_{a+b}\circ D^*_d\circ D^*_c
$$

over nonnegative integers $a,b,c,d$ with $a+c=i$ and $b+d=j$. The term with $c=d=0$ is $\binom{n}{i}D_n$. In every other term, $a+b<n$, and $c\le i<n$ and $d\le j<n$. The inverse sequence preserves $I$ in degrees below $n$ because the $I$-logarithmic sequences of length $n-1$ form a subgroup, and inversion commutes with truncation. Thus all three maps in every remaining term preserve $I$. The remaining sum is a differential operator, since Hasse–Schmidt coefficients are differential operators and these are closed under sums, scalar multiples and composition.

## Sources

- M. de la Paz Tirado Hernández, [*Leaps of modules of integrable derivations in the sense of Hasse–Schmidt*](https://arxiv.org/pdf/1901.03580v1), *Journal of Pure and Applied Algebra* 224 (2020), article 106209. In arXiv:1901.03580v1, see §1.4, Lemma 1.48(2), p. 11, using §1.3, Lemma 1.38, p. 9, and Lemmas 1.44–1.45, p. 10.
