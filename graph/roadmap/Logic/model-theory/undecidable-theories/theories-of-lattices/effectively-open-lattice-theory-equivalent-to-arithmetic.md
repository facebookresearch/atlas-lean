# The lattice of effectively open subsets of ℝⁿ has the theory of arithmetic

For every n ≥ 1, the first-order theory of the lattice of effectively open subsets of ℝⁿ under inclusion is many-one equivalent to true first-order arithmetic; in particular it is undecidable.

**Theorem (Kudinov and Selivanov).** For a countably based space $X$ with a numbering $\beta$ of a base, a set is *effectively open* if it is $\bigcup\{\beta(a) \mid a \in W_i\}$ for a computably enumerable set $W_i$; for $\mathbb R^n$ the base consists of the open balls with rational centers and radii. Let $\Sigma^0_1(\mathbb R^n)$ be the lattice of effectively open subsets of $\mathbb R^n$ ordered by inclusion, and $\mathrm{FO}(\Sigma^0_1(\mathbb R^n))$ the set of first-order sentences in the signature $\{\subseteq\}$ true in it. For every $n \ge 1$,

$$
\mathrm{FO}(\Sigma^0_1(\mathbb R^n)) \equiv_m \mathrm{FO}(\mathbb N),
$$

where $\mathrm{FO}(\mathbb N)$ is the first-order theory of $(\mathbb N; +, \cdot)$ and $\equiv_m$ is many-one equivalence (Theorem 4.4 of the source).

A separate result of the paper (Theorem 4.1) is hereditary undecidability for strongly computable metric and $\varphi$-spaces in its §2 sense, using a two-parameter copy of the lattice of c.e. sets. It is not the many-one equivalence stated here. Compare the [lattice of all open subsets of real space](lattice-of-open-subsets-of-real-space-has-the.md), whose theory is decidable on the line.

## Depends on

- [Standard enumeration of the recursively enumerable sets](../../../../TheoryOfComputation/degrees-and-hierarchies/productive-creative-simple-and-immune-sets/enum-re.md)
- [Complete theory of a first-order structure](../../../first-order-logic/theory-of-structure.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

- [The theory of the lattice of effectively open subsets of real space reduces to arithmetic](effectively-open-lattice-theory-reduces-to-arithmetic.md)
- [Arithmetic reduces to the theory of the lattice of effectively open subsets of real space](arithmetic-reduces-to-effectively-open-lattice-theory.md)

## Proof depends on

- [Davis–Putnam–Robinson–Matiyasevich theorem](../../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/dprm-theorem.md), for the undecidability corollary
- [The halting problem is recognizable](../../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/tm2-recognizable-halting.md)
- [The halting problem is undecidable](../../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/not-tm2-decidable-halts.md)

## Proof sketch

The two reductions give the equivalence. For the undecidability corollary, the halting set is computably enumerable and noncomputable, so DPRM gives a polynomial whose solvability over the naturals tests membership in that set. Substituting a numeral and existentially quantifying the other variables gives an arithmetic sentence. Deciding true arithmetic would therefore decide halting.

## Sources

- O. Kudinov and V. Selivanov, "First Order Theories of Some Lattices of Open Sets", *Logical Methods in Computer Science* 13(3), 2017, paper 16, pp. 1–18, <https://doi.org/10.23638/LMCS-13(3:16)2017>; read as arXiv:1705.04564v3, <https://arxiv.org/abs/1705.04564v3>: Section 2 (effectively open sets, strongly computable spaces), Theorem 4.1, Proposition 4.2, Lemma 4.3, Theorem 4.4 and Corollary 4.5.
