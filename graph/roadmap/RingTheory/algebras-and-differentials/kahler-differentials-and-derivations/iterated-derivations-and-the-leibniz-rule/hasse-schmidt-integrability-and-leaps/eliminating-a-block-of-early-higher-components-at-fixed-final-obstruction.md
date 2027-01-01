# Eliminating a block of early higher components at fixed final obstruction

Let $k$ be a commutative ring with identity of prime characteristic $p$, let $A$ be a commutative $k$-algebra, and let $I$ be an ideal of $A$. Write $\operatorname{IDer}_k(\log I;M)$ for the first components of length-$M$ Hasse–Schmidt derivations of $A$ over $k$ that preserve $I$ in every degree.

Fix an integer $n\ge 2$. Assume that for every integer $1<M<n$ that is not a power of $p$,

$$
\operatorname{IDer}_k(\log I;M-1)=\operatorname{IDer}_k(\log I;M).
$$

Let $e,f,N$ be integers with $1\le e\le f<N$ and $N<en$. Suppose $N\ne jp^s$ for every pair of integers $e\le j\le f$ and $s\ge 0$. Let $G$ be a length-$N$ Hasse–Schmidt derivation of $A$ over $k$ with $G_i(I)\subseteq I$ for $0\le i<N$ and $G_i=0$ for $1\le i<e$.

Then there is a length-$N$ Hasse–Schmidt derivation $G'$ of $A$ over $k$ such that

$$
G'_i=0\quad(1\le i\le f),\qquad G'_i(I)\subseteq I\quad(0\le i<N),\qquad (G'_N-G_N)(I)\subseteq I.
$$

The last inclusion means that $G'_N$ and $G_N$ agree on $I$ modulo $I$. Neither operator is required to preserve $I$ in degree $N$.

## Depends on

- [Commutative ring with identity](../../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Ideal of a ring](../../../../commutative-rings/ideals-and-ideal-operations/ideal.md)
- [Hasse–Schmidt derivations of a commutative algebra](higher-derivations.md)
- [Logarithmic higher derivations along an ideal](ideal-preserving-sequences.md)
- [Logarithmic integrals of higher derivations](logarithmic-integrals.md), for the first components at each length

## Proof depends on

- [A logarithmic correction of length floor N over j](a-logarithmic-correction-of-length-floor-n-over-j.md)
- [Scaling, truncating and spacing the coefficient maps](changes-of-parameter.md), including scaling by $-1$ when $j=1$
- [A logarithmic integral spaced to start at a given index](spaced-logarithmic-corrections.md), for $j\ge 2$
- [Extending a spaced sequence to just before the next multiple](extending-across-a-gap-between-multiples.md), for the zero tail when $j$ does not divide $N$
- [Series maps and the group law for higher derivations](composition.md), for cancellation in degree $j$
- [Logarithmic subgroups and integrable first-component submodules](integrable-submodules.md), for composition of the truncations through degree $N-1$
- [Right composition by a logarithmic sequence preserves the final obstruction](composition-preserves-top-obstruction.md)

## Sources

For context only:

- M. de la Paz Tirado Hernández, *Leaps of modules of integrable derivations in the sense of Hasse–Schmidt*, *Journal of Pure and Applied Algebra* 224 (2020), article 106209; in arXiv:1901.03580v1, §4, the proof of Theorem 4.1, pp. 20–22, for the use of such a step (not read; unverified). The form given here and its proof are derived here.
