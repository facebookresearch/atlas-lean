# Bivariate substitution and the mixed coefficients of a Hasse–Schmidt correction

Let $k$ be a commutative ring of prime characteristic $p$, $A$ a commutative $k$-algebra and $I$ an ideal of $A$. Let $n>1$ be an integer divisible by $p$ but not a power of $p$, and let $q$ be the largest power of $p$ dividing $n$.

Let $D$ be an infinite Hasse–Schmidt derivation of $A$ over $k$ with $D_m(I)\subseteq I$ for $0\le m<n$. Write $E$ for its inverse under Hasse–Schmidt composition. For independent formal variables $s,t$, nonnegative integers $i,j$ and $x\in A$, put

$$
B_{i,j}(x)=[s^it^j]\sum_{m\ge 0}D_m(x)(s+t)^m,
\qquad
C_{i,j}=\sum_{a=0}^i\sum_{b=0}^j B_{a,b}\circ E_{j-b}\circ E_{i-a}.
$$

Here $\circ$ denotes ordinary composition of maps. Both $B$ and $C$ are bivariate Hasse–Schmidt derivations: for each $H\in\{B,C\}$, the map $x\mapsto\sum_{i,j\ge 0}H_{i,j}(x)s^it^j$ is a $k$-algebra homomorphism to $A[[s,t]]$ with constant term $x$. Their coefficients satisfy

$$
B_{i,j}=\binom{i+j}{i}D_{i+j},\qquad C_{m,0}=C_{0,m}=0\quad(m>0).
$$

The substitution $s=z^{q+1},\ t=z^q$ in $C$ gives an infinite Hasse–Schmidt derivation in $z$ with degree-$d$ component

$$
\sum_{(q+1)i+qj=d} C_{i,j}\qquad(d\ge 0).
$$

The least positive $i$ with $p\nmid\binom ni$ is $q$. The map $C_{i,j}$ preserves $I$ whenever $i+j<n$ or when $i+j=n$ and $i<q$. At the mixed index $(q,n-q)$ one has

$$
\left(C_{q,n-q}-\binom nq D_n\right)(I)\subseteq I.
$$

Binomial coefficients act through $k$.

## Depends on

- [Hasse–Schmidt derivations of a commutative algebra](higher-derivations.md)
- [Series maps and the group law for higher derivations](composition.md)
- [Logarithmic higher derivations along an ideal](ideal-preserving-sequences.md)
- [Linear map](../../../../../Algebra/modules/linear-map.md)
- [Ideal of a ring](../../../../commutative-rings/ideals-and-ideal-operations/ideal.md)
- [Admissible families of formal power series](../../../../formal-power-series/lagrange-inversion-theorem/coefficientwise-substitution-of-power-series/admissible-families.md)

## Proof depends on

- [The coefficient of a multivariate formal substitution](../../../../formal-power-series/lagrange-inversion-theorem/coefficientwise-substitution-of-power-series/coefficient-formula.md)
- [Binomial theorem in a commutative semiring](../../../../../Combinatorics/binomial-coefficients/binomial-sums/binomial-theorem.md)
- [Logarithmic subgroups and integrable first-component submodules](integrable-submodules.md)
- [A digit product for a binomial coefficient modulo a prime](../../../../../NumberTheory/special-numbers/binomial-coefficients/lucas-s-theorem-for-binomial-coefficients/a-digit-product-for-a-binomial-coefficient-modul.md)

## Sources

- María de la Paz Tirado Hernández, *Leaps of modules of integrable derivations in the sense of Hasse–Schmidt*, *Journal of Pure and Applied Algebra* 224 (2020), article 106209, DOI `10.1016/j.jpaa.2019.106209`. Locators in arXiv:1901.03580v1: §1.3, Definition 1.27, Corollary 1.29 and Lemma 1.31 (p. 8), Proposition 1.33, Notations 1.34 and 1.37 and Lemmas 1.38–1.39 (p. 9), Proposition 1.41 and Notation 1.43 through Lemma 1.45 (p. 10); §1.4, Notation 1.46 and Lemmas 1.47–1.50 (pp. 10–11), Notation 1.51 and the coefficient formula in the proof of Lemma 1.52 (p. 12), in the nonpower case of §4 (p. 20).
