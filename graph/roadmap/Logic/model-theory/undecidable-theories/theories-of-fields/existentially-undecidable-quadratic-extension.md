# An existentially decidable field with an existentially undecidable quadratic extension

For every prime $p$ there is a field of characteristic $p$ whose existential theory in the language of rings is decidable, while some separable quadratic extension of it has undecidable existential theory; so existential decidability does not pass to finite extensions.

**Existential decidability.** A field $K$ is *existentially decidable* if its existential theory in the language of rings $\{+,-,\cdot,0,1\}$ (sentences $\exists \bar{x}\,\psi$ with $\psi$ quantifier-free, no parameters) is decidable; equivalently, one can decide which systems of polynomial equations and inequations with coefficients in the prime field have a solution in $K$.

**Theorem (Dittmann).** Let $p$ be a prime number. There is an existentially decidable field $K$ of characteristic $p$ with a separable quadratic extension $L/K$ whose existential theory is undecidable. Moreover $K$ can be chosen so that the relative algebraic closure of $\mathbb{F}_p$ in $K$ is finite (Theorem 1.2, Corollary 4.4).

The construction also gives (Theorem 3.6): for the specific field $\mathbf{K}$ built in Section 3, which has the same existential theory as $\mathbb{F}_p((s))$, every $\aleph_0$-saturated elementary extension $\mathbf{K}^*$ and every set $S$ of primes, there is a cyclic extension $L/\mathbf{K}^*$ of degree $4$ such that $S$ is many-one reducible to the existential theory of $L$.

## Depends on

- [Field](../../../../Algebra/rings-and-fields/field.md)
- [Complete theory of a first-order structure](../../../first-order-logic/theory-of-structure.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Separable extension](../../../../FieldTheory/extensions-and-closure/separable-and-purely-inseparable-extensions/separable-extension.md)

## Proof depends on

- [Halting is undecidable](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/not-tm2-decidable-halts.md)
- [Effective finite-field point tests by extension degree](effective-finite-field-point-tests.md)
- [Smooth affine point tests determine the existential theory of a regular extension](smooth-affine-points-existential-theory.md)
- [The order-reversing Galois correspondence](../../../../FieldTheory/galois-theory/finite-galois-extensions/galois-correspondence-and-fixed-fields/finite-galois-correspondence.md)
- [Order of the subgroup fixing an intermediate field](../../../../FieldTheory/galois-theory/finite-galois-extensions/galois-correspondence-and-fixed-fields/order-of-the-fixing-subgroup.md)
- [Finite subgroups of a cyclic group are determined by their orders](../../../../GroupTheory/group-basics/cyclic-groups/finite-subgroups-of-cyclic-group-determined-by-order.md)

## Expansion

- Effective finite-field point tests indexed by primes.
- The regular extension $\mathbf K/\mathbb F_p(t)$ with Ershov’s local–global principle (Proposition 3.1).
- The smooth affine point comparison (Lemma 4.1) and equality of existential theories for $\mathbf K$ and $\mathbb F_p((s))$.
- Anscombe and Fehm’s existential decidability result for $\mathbb F_p((s))$ and existential decidability of $\mathbf K$ (Proposition 4.3).
- Residue-field prescriptions in cyclic quartic extensions of $\mathbb F_p(t)$ and of $\mathbf K$ (Lemmas 3.4–3.5).
- The residue-field criterion (Lemma 3.3), finite patterns of rational points for primes greater than four and arbitrary such patterns in a cyclic quartic extension of $\mathbf K^*$.
- The many-one reduction to the existential theory of the quartic extension, including the two small primes, and existential undecidability for an undecidable set of primes (Theorem 3.6).
- The unique proper intermediate field strictly above the base, the two separable quadratic steps and the change in existential decidability.
- Finiteness of the relative algebraic closure of $\mathbb F_p$ in the chosen quadratic base field (Corollary 4.4).

Dittmann credits Kesavan Thanagopal’s thesis, Theorem 3.3.1, with a characteristic-zero example obtained by a similar method.

## Sources

- Philip Dittmann, "Two examples concerning existential undecidability in fields", *The Journal of Symbolic Logic* 90(2):552–563, 2025, doi:10.1017/jsl.2023.87; read as arXiv:2211.01775v1, <https://arxiv.org/abs/2211.01775v1>: Theorem 1.2, Theorem 3.6, Proposition 4.3 and Corollary 4.4 of arXiv:2211.01775v1.
