# An existentially undecidable complete discretely valued field with decidable residue field

For every prime $p$ there is a complete discretely valued field of characteristic $0$ with residue characteristic $p$ whose residue field is existentially decidable and whose one-variable rational polynomials with a zero are decidable, but whose own existential theory is undecidable.

**Theorem (Dittmann).** Let $p$ be a prime number. There is a complete discretely valued field $(E, v)$ with $\mathrm{char}\,E = 0$ and residue field $Ev$ of characteristic $p$ such that

1. the existential theory of $Ev$ in the language of rings is decidable;
2. the existential theory of $E$ in the language of rings $\{+,-,\cdot,0,1\}$ is undecidable;
3. the set of polynomials in $\mathbb{Q}[X]$ with a zero in $E$ is decidable

(Theorem 1.1, Theorem 5.1). Here the existential theory of a field is the set of existential sentences $\exists \bar{x}\,\psi$ ($\psi$ quantifier-free, no parameters) of the language of rings that hold in it.

This answers a question of Anscombe and Fehm on existentially undecidable henselian fields of mixed characteristic with existentially decidable residue field and pointed value group (the value group with a constant for the value of $p$; Remark 5.3 of the source), in the strong form where even the algebraic part of $E$ is decidable.

## Depends on

- [Field](../../../../Algebra/rings-and-fields/field.md)
- [Complete theory of a first-order structure](../../../first-order-logic/theory-of-structure.md)
- [Polynomials in one variable over a semiring](../../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on


- [An existentially decidable field with an existentially undecidable quadratic extension](existentially-undecidable-quadratic-extension.md)
- [A quadratic lift that preserves the residue field](totally-ramified-quadratic-lift.md)
- [Adjoining a square root of p gives the prescribed quadratic residue extension](residue-after-adjoining-root-of-p.md)
- [An existential ring formula for the valuation ring in Dittmann’s construction](existential-formula-for-valuation-ring.md)
- [An existential ring formula for the maximal ideal in Dittmann’s construction](existential-formula-for-maximal-ideal.md)

## Expansion

Use the finite-constant-field refinement of the quadratic-extension construction (Corollary 4.4): take an existentially decidable field $K$ of characteristic $p$ with an existentially undecidable separable quadratic extension $L/K$ such that the subfield of elements of $K$ algebraic over $\mathbb F_p$ is finite. Choose a generator $\alpha$ with $a=\alpha^2-\alpha\in K$. Use the existence of a complete discretely valued field $(F,v)$ of characteristic zero with residue field $K$ and uniformizer $p$. Lift $a$ to $b$ in its valuation ring and put $E=F(\sqrt{p(1+4b)})$. Completeness under finite extension gives completeness of $E$. The ramification lemma gives $Ev=K$; the residue lemma gives $Mv\cong L$ for $M=E(\sqrt p)$, with $M$ complete and its value group equal to $\tfrac12\mathbb Z$ when $v(p)=1$.

Apply the two existential formulas to interpret $L$ as the quotient of the valuation ring of $M$ by its maximal ideal. For integral representatives, equality in the quotient means their difference belongs to the maximal ideal; inequality means their difference has an inverse in the valuation ring. Since $Mv$ is quadratic over $Ev$, $M\ne E$. Interpret $M$ quantifier-free in $E$ using coordinates in the basis $1,\sqrt p$. The resulting effective translations of existential ring sentences transfer undecidability from $L$ to $M$ and then to $E$.

To decide whether a rational-coefficient polynomial has a zero in $E$, identify $\mathbb Q_p$ with the closure of $\mathbb Q$ in $F$. Apply the fundamental equality for finite extensions of $\mathbb Q_p$, using the uniformizer $p$ and the finite constant field in $K$, to bound the degrees of finite subextensions of the relative algebraic closure of $\mathbb Q_p$ in $F$. This gives finiteness of that closure, and finiteness persists in the finite extension $E/F$. A polynomial in $\mathbb Q[X]$ has a zero in $E$ exactly when it has a zero in this finite extension of $\mathbb Q_p$ inside $E$, whose first-order theory is decidable.

## Sources

- Philip Dittmann, "Two examples concerning existential undecidability in fields", *The Journal of Symbolic Logic* 90(2):552–563, 2025, doi:10.1017/jsl.2023.87; read as arXiv:2211.01775v1, <https://arxiv.org/abs/2211.01775v1>: Theorems 1.1 and 5.1 and the proof of Theorem 5.1 of arXiv:2211.01775v1.
