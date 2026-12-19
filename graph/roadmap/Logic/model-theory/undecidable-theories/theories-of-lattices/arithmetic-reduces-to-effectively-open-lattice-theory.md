# Arithmetic reduces to the theory of the lattice of effectively open subsets of real space

Truth in the natural numbers with addition and multiplication many-one reduces to truth of first-order sentences about inclusion of effectively open subsets of $\mathbb R^n$.

For a countably based space $X$ with a numbering $\beta$ of a base, a set is *effectively open* if it is $\bigcup\{\beta(a) \mid a \in W_i\}$ for a computably enumerable set $W_i$; for $\mathbb R^n$ the base consists of the open balls with rational centers and radii. Let $\Sigma^0_1(\mathbb R^n)$ be the lattice of effectively open subsets of $\mathbb R^n$ ordered by inclusion, and $\mathrm{FO}(\Sigma^0_1(\mathbb R^n))$ the set of first-order sentences in the signature $\{\subseteq\}$ true in it. $\mathrm{FO}(\mathbb N)$ is the first-order theory of $(\mathbb N; +, \cdot)$ and $\le_m$ is many-one reducibility.

**Proposition (Kudinov and Selivanov).** For every $n \ge 1$, $\mathrm{FO}(\mathbb N) \le_m \mathrm{FO}(\Sigma^0_1(\mathbb R^n))$.

## Depends on

- [Standard enumeration of the recursively enumerable sets](../../../../TheoryOfComputation/degrees-and-hierarchies/productive-creative-simple-and-immune-sets/enum-re.md)
- [Complete theory of a first-order structure](../../../first-order-logic/theory-of-structure.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

- [Connectedness of effectively open subsets of real space is first-order definable from inclusion](connectedness-of-effectively-open-sets-is-definable.md)

## Proof depends on

- [The halting problem is recognizable](../../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/tm2-recognizable-halting.md), for a computably enumerable set
- [The halting problem is undecidable](../../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/not-tm2-decidable-halts.md), to choose that set noncomputable

## Proof sketch

The lattice order defines finite meets and joins and the bottom and top elements. Effectively closed sets can be handled by ranging over their effectively open complements; this does not assert that the open lattice is Boolean.

For $n\ge2$, represent numbers by finite sets of computable points modulo equal cardinality. The paper defines finiteness and uses disjoint connected open regions, each containing one point from each of two sets, to test equal cardinality after removing common points. Disjoint union expresses addition and grouping into components of a fixed size expresses multiplication. The interpretation is without parameters.

For $n=1$, the interpretation is instead of $\mathcal E$, the lattice of c.e. subsets of $\mathbb N$. Use parameters $U,V$ that are nonempty effectively open sets each equal to the interior of the other's complement. Require that some effectively open union of components of $U$ has no effectively open complementary union in $U$. That requirement forces infinitely many components; the converse is not needed. To see there are qualifying parameters, take the alternating intervals $(2j,2j+1)$ and $(2j+1,2j+2)$ for $j\in\mathbb Z$ and choose a c.e. noncomputable set of nonnegative indices. If the complementary union were effectively open, testing its rational midpoints would enumerate the complement of that index set.

For any qualifying pair, two rational points in $U$ are in the same component iff the interval between them lies in $U$, a c.e. relation. If they are in different components, a rational point of $V$ lies between them, giving a c.e. test for inequivalence. Thus the infinitely many classes have computable representatives, and the effectively open unions of $U$-components form a copy of $\mathcal E$. Relativize each $\mathcal E$ sentence to that copy and universally quantify over the nonempty definable class of qualifying pairs (Lemma 2.1). Compose this with $\mathrm{FO}(\mathbb N)\le_m\mathrm{FO}(\mathcal E)$, due to Harrington and Nies as cited in §1.

## Expansion

Link the finite-set predicate and the geometric pairing construction in dimension at least two; link the Harrington–Nies arithmetic coding theorem for the line. Corollary 4.5 provides the component formula in both cases but does not supply these separate steps.

## Sources

- O. Kudinov and V. Selivanov, "First Order Theories of Some Lattices of Open Sets", *Logical Methods in Computer Science* 13(3), 2017, paper 16, pp. 1–18, <https://doi.org/10.23638/LMCS-13(3:16)2017>; read as arXiv:1705.04564v3, <https://arxiv.org/abs/1705.04564v3>: §1 (Harrington–Nies), Lemma 2.1, the proof of Theorem 4.4 in both dimensions, and Corollary 4.5.
- L. Harrington and A. Nies, ‘Coding in the lattice of enumerable sets’, *Advances in Mathematics* 133 (1998), 133–162, for the comparison with $\mathrm{FO}(\mathbb N)$, as cited by Kudinov and Selivanov in §1.
