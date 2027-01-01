# Three formulas for asymptotic resurgence

Let $K$ be a field, $S=K[x_1,\ldots,x_n]$ a polynomial ring with its standard grading, and $I$ a nonzero proper homogeneous ideal of $S$. Write $I^r$ for the ordinary ideal power. For $s\ge1$ use the symbolic power

$$
I^{(s)}=\bigcap_{P\in\operatorname{Ass}_S(S/I)}(I^s S_P\cap S).
$$

The intersection uses the associated primes of the quotient module, not just its minimal primes. For an ideal $J$ let $\overline J$ be its integral closure in $S$. In particular, the bar in $\overline{I^r}$ applies **after** forming the ordinary power.

In the following suprema $s,r$ run over positive integers. In the first two, “eventually” means for every integer $t\ge t_0$ for some $t_0\ge1$ that may depend on $s,r$:

$$
\begin{aligned}
\rho_a(I)&=\sup\{s/r : I^{(st)}\not\subseteq I^{rt}\text{ eventually}\},\\
\overline{\rho}_a(I)&=\sup\{s/r : I^{(st)}\not\subseteq \overline{I^{rt}}\text{ eventually}\},\\
\overline{\rho}(I)&=\sup\{s/r : I^{(s)}\not\subseteq \overline{I^r}\}.
\end{aligned}
$$

**Corollary.** These three numbers coincide: $\rho_a(I)=\overline{\rho}_a(I)=\overline{\rho}(I)$. In particular, suppose $I$ is normal, meaning $\overline{I^r}=I^r$ for every positive integer $r$. Then $\rho_a(I)=\rho(I)$, where the ordinary resurgence is $\rho(I)=\sup\{s/r:I^{(s)}\not\subseteq I^r\}$.

## Depends on

- [Field](../../../../Algebra/rings-and-fields/field.md) and [Multivariate polynomials and their coefficients](../../../../Algebra/polynomials/multivariate-polynomials-and-their-coefficients/README.md) give the ambient ring; homogeneity of $I$ means it contains every homogeneous component of each of its elements, as in [Testing membership in a homogeneous ideal by degree](../../../commutative-rings/homogeneous-ideals-and-their-radicals/componentwise-membership.md).
- [Sum, intersection and product of two ideals](../../../commutative-rings/ideals-and-ideal-operations/operations-on-ideals/sum-intersection-product-of-ideals.md) gives the product iterated in $I^r$; [Quotient ring of a commutative ring by an ideal](../../../commutative-rings/ideals-and-ideal-operations/quotient-ring.md) gives $S/I$, regarded here as an $S$-module.
- [Testing an associated prime by embedding a cyclic quotient](../../../noetherian-and-artinian-rings/associated-primes-of-modules/cyclic-submodule-test.md) describes the primes indexing $I^{(s)}$; [Extension and contraction of ideals along a ring homomorphism](../../../commutative-rings/ideals-and-ideal-operations/prime-ideals-and-radicals/extension-and-contraction-of-ideals.md) describes the two operations along the localization map $S\to S_P$, where [Localization of a module at a multiplicatively closed subset](../../../../Algebra/modules/module-localization.md) gives $S_P$ as the localization at the complement of $P$.
- [Integral dependence over an ideal](../integral-over-an-ideal.md) defines $\overline{I^r}$ by monic equations with the coefficient of index $j$ in $(I^r)^j$, and [The integral closure of an ideal is an integrally closed ideal](../closed-ideal.md) gives the ideal used as the target of containment.

## Proof depends on

- Proposition 4.2 replaces $I^{rt}$ by $\overline{I^{rt}}$ without changing the asymptotic supremum, using a fixed shift in the exponent to compare the two families of ordinary powers and their closures.
- Lemma 4.12(1) shows that $I^{(s)}\not\subseteq\overline{I^r}$ forces $s/r<\rho_a(I)$, giving the required upper bound on the single-scale supremum, while its lower bound follows by taking a sufficiently large pair $(st,rt)$ in the definition of $\overline{\rho}_a(I)$.

## Expansion

Formalize Corollary 4.14 with the three noncontainment suprema and the stated consequence for a normal ideal.

## Sources

- Michael DiPasquale, Christopher A. Francisco, Jeffrey Mermin and Jay Schweig, [*Asymptotic resurgence via integral closures*](https://doi.org/10.1090/tran/7835), *Transactions of the American Mathematical Society* **372** (2019), no. 9, 6655–6676, Zbl 1425.14007. Locators for [arXiv:1808.01547v1](https://arxiv.org/abs/1808.01547v1): symbolic powers, p. 1; resurgence and asymptotic resurgence, p. 2; standing hypotheses, p. 15; the integral-closure definitions and Proposition 4.2, p. 16; Lemma 4.12 on pp. 18–19 and Corollary 4.14 on p. 19.
- Related: [Waldschmidt constant and resurgences of independent points](https://github.com/facebookresearch/atlas-lean/blob/33bae7baece25c813e3697fc9deac6e471d2bf81/graph/roadmap/RingTheory/ideals-and-constructions/ideals-of-points-and-standard-monomials/symbolic-powers-of-independent-projective-points/waldschmidt-constant-and-resurgences.md) computes invariants of a particular point configuration.
- Related: [Resurgence of the point ideal of a hyperplane star configuration](https://github.com/facebookresearch/atlas-lean/blob/5c13ef6a6ebf336450f810bb4f7080f5c64d85b2/graph/roadmap/RingTheory/ideals-and-constructions/ideals-of-points-and-standard-monomials/resurgence-of-star-configurations-of-points/resurgence-of-the-point-ideal.md) computes ordinary resurgence for another family of point ideals.
