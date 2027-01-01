# Hilbert's tenth problem is undecidable for rings of non-Archimedean entire functions

Let $R$ be an integral domain with a non-Archimedean absolute value, and $\mathcal{A}_R$ the ring of power series over $R$ with infinite radius of convergence. Then the positive existential theory of $\mathcal{A}_R$ in the language of rings with a constant for the variable $t$ is undecidable, in every characteristic.

Let $R$ be an integral domain with a non-Archimedean absolute value $|\cdot|$, possibly trivial. The ring of *entire functions over $R$* is

$$
\mathcal{A}_R = \Bigl\{ \sum_{n \ge 0} c_n t^n \in R[[t]] : \lim_{M \to \infty} |c_M| \, r^M = 0 \text{ for every } r \in \mathbb{R}_{>0} \Bigr\} .
$$

Let $L_t = \{0, 1, +, \cdot, =, t\}$ be the language of rings with a constant symbol interpreted as the variable $t$. The *positive existential theory* of $\mathcal{A}_R$ in $L_t$ is the set of true sentences of the form $\exists x_1 \cdots \exists x_n \, \theta$ with $\theta$ built from equations of $L_t$-terms by conjunction and disjunction; deciding it amounts to deciding solvability in $\mathcal{A}_R$ of systems of polynomial equations with coefficients in $R'[t]$, where $R'$ is the image of $\mathbb{Z}$ in $R$.

**Theorem (Garcia-Fritz–Pasten).** For every integral domain $R$ with a non-Archimedean absolute value, the positive existential theory of $\mathcal{A}_R$ in the language $L_t$ is undecidable.

Conventions: with the trivial absolute value $\mathcal{A}_R = R[t]$, the polynomial ring, where the result is [Denef's theorem](../undecidability-in-function-fields/polynomial-rings-are-existentially-undecidable.md); for $R = \mathbb{C}_p$ the ring $\mathcal{A}_R$ is the ring of entire $p$-adic analytic functions; the case of an Archimedean absolute value, such as the ring of entire functions on $\mathbb{C}$, is not covered. In positive characteristic the source proves more: $(\mathbb{Z}; 0, 1, +, \cdot)$ is positive existentially interpretable in all these rings $\mathcal{A}_R$ by one uniform interpretation.

## Depends on

- [Hilbert's tenth problem over a ring](../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/hilbert-s-tenth-problem-over-a-ring.md)
- [Commutative ring with identity](../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on


- [Davis–Putnam–Robinson–Matiyasevich theorem](../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/dprm-theorem.md)
- [Analytic Laurent series of norm one under inversion](analytic-laurent-series-norm-one.md)
- [Entire divisors of nonzero polynomials are polynomials](entire-divisors-of-polynomials.md)

## Expansion

The norm-one lemma for analytic Laurent series supplies an input to Theorem 4.1. Theorem 4.1 itself still needs the passage to a complete coefficient field, the analytic quotient and substitution arguments of §§3.3 and 4.2–4.3, and the resulting classifications by the polynomial pairs in (4.1) and (4.2). This includes both $X^2-(t^2-1)Y^2=1$ outside characteristic two and $X^2+tXY+Y^2=1$ in characteristic two.

In characteristic zero, the steps of Denef’s polynomial-ring argument used in Theorem 5.1 still need pages: recovering the integers via $y_n(1)=n$ and obtaining the positive existential interpretation of integer arithmetic. This is also the route used by Lipshitz and Pheidas for $\mathbb C_p$.

In odd positive characteristic, Denef’s polynomial argument would require rigidity for $X^2-(a^2-1)Y^2=1$ with arbitrary nonconstant polynomial $a$, which the source does not establish. In every positive characteristic, the fixed-prime route in Theorem 5.2 instead needs the positive existential definitions of $\{t^{p^k}:k\ge0\}$ and $\{t^m:m\ge1\}$, uniform in the coefficient domain for each prime $p$. The first definition still needs the Pell identities and the translation argument for odd $p$, as well as the separate characteristic-two construction. The polynomial-divisor page supplies an input to the second definition, but not the definition itself. Pheidas’ interpretation of $(\mathbb N;0,1,+,\cdot)$ from the powers of $t$, and the passage to integer arithmetic, also remain to be expanded. The existing Davis–Putnam–Robinson–Matiyasevich dependency provides undecidability of integer arithmetic in the positive existential language; the reductions via these interpretations remain to be linked.

The interpretation uniform across positive characteristics takes a separate route. It still needs the polynomial Büchi theorem and the positive existential description of the $p^r$-th power relation on polynomial inputs for $p\ge17$ (Theorems 6.1–6.2), the auxiliary arithmetic interpretation and recovery of multiplication (Lemmas 7.1–7.2 and §7.3), and the characteristic tests that combine this route with the fixed-prime interpretations for $p<17$ (§7.4). The Büchi argument is not an input to the fixed-prime definition of the powers of $t$.

## Sources

- Natalia Garcia-Fritz and Hector Pasten, *Uniform positive existential interpretation of the integers in rings of entire functions of positive characteristic*, J. Number Theory 156 (2015), 368–393, https://doi.org/10.1016/j.jnt.2015.04.018; Theorem 1.1 of arXiv:1411.7109v1, with the uniform interpretation as Theorem 1.2.
