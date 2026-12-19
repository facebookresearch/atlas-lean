# The theory of the lattice of effectively open subsets of real space reduces to arithmetic

Truth of first-order sentences about inclusion of effectively open subsets of $\mathbb R^n$ many-one reduces to truth in the natural numbers with addition and multiplication.

For a countably based space $X$ with a numbering $\beta$ of a base, a set is *effectively open* if it is $\bigcup\{\beta(a) \mid a \in W_i\}$ for a computably enumerable set $W_i$; for $\mathbb R^n$ the base consists of the open balls with rational centers and radii. Let $\Sigma^0_1(\mathbb R^n)$ be the lattice of effectively open subsets of $\mathbb R^n$ ordered by inclusion, and $\mathrm{FO}(\Sigma^0_1(\mathbb R^n))$ the set of first-order sentences in the signature $\{\subseteq\}$ true in it. $\mathrm{FO}(\mathbb N)$ is the first-order theory of $(\mathbb N; +, \cdot)$ and $\le_m$ is many-one reducibility.

**Proposition (Kudinov and Selivanov).** For every $n \ge 1$, $\mathrm{FO}(\Sigma^0_1(\mathbb R^n)) \le_m \mathrm{FO}(\mathbb N)$.

## Depends on

- [Standard enumeration of the recursively enumerable sets](../../../../TheoryOfComputation/degrees-and-hierarchies/productive-creative-simple-and-immune-sets/enum-re.md)
- [Complete theory of a first-order structure](../../../first-order-logic/theory-of-structure.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Heine–Borel theorem](../../../../Topology/metric-spaces/heine-borel.md), for compactness of the rational closed balls

## Proof sketch

Number the effectively open sets by $O_i=\bigcup\beta[W_i]$. Let $K_m$ range over closed positive-radius rational balls. Every open set is the union of the $K_m$ it contains, so $O_i\subseteq O_j$ iff for all $m$, $K_m\subseteq O_i$ implies $K_m\subseteq O_j$. Compactness expresses $K_m\subseteq O_i$ by the existence of a finite list of indices from $W_i$ whose balls cover $K_m$.

The finite-cover test is arithmetical: a finite list of rational open balls covers $K_m$ exactly when some positive rational shrinkage of their radii gives closed balls covering every rational point in the interior of $K_m$ (discard balls of negative reduced radius). The forward direction uses a common positive margin by compactness, and the reverse uses density and closedness of the finite union. The test on each rational point uses rational squared distances. Thus inclusion on indices is arithmetical. Translate inclusion atoms by this relation, equality by mutual inclusion, and quantifiers over open sets by quantifiers over indices. Surjectivity of the numbering, not an injective presentation, makes the translation preserve truth. The recursive syntax translation gives the many-one reduction.

## Sources

- O. Kudinov and V. Selivanov, "First Order Theories of Some Lattices of Open Sets", *Logical Methods in Computer Science* 13(3), 2017, paper 16, pp. 1–18, <https://doi.org/10.23638/LMCS-13(3:16)2017>; read as arXiv:1705.04564v3, <https://arxiv.org/abs/1705.04564v3>: Section 2 (effectively open sets and arithmetically locally compact spaces) and Proposition 4.2 with its proof.
