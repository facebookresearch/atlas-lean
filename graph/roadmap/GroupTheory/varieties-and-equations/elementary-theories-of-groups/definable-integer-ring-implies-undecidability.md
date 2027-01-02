# A definable copy of the integer ring implies undecidability

Let $H$ be a group. Suppose a subset $D$ of a positive finite Cartesian power of $H$, two distinguished elements of $D$, and the graphs of two binary operations on $D$ are definable by first-order group formulas with parameters from $H$. Assume that these data, with the distinguished elements as zero and one and the operations as addition and multiplication, give a ring isomorphic to $(\mathbb Z,0,1,+,\cdot)$. Then the first-order theory of $H$ in the language of groups is undecidable, without naming any of the parameters.

## Depends on

- [The first-order language of groups](../../../Logic/model-theory/first-order-language-of-groups/group-language.md)
- [Complete theory of a first-order structure](../../../Logic/first-order-logic/theory-of-structure.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- Gödel's definability theorem for recursively enumerable subsets of powers of the integers, stated as Theorem 6.3 by Avni and Meiri.
- Finite axiomatizability and essential undecidability of Robinson arithmetic $Q$: no consistent recursively axiomatizable extension of $Q$ in its language is decidable.

## Expansion

The natural numbers $\mathbb N=\{0,1,2,\ldots\}$ are recursively enumerable in $\mathbb Z$, so Theorem 6.3 gives a ring formula defining them. Any fixed integer parameters in that formula can be replaced by their definitions from zero and one. Pull this formula back to $D$ and use addition of one for successor. This gives group formulas defining a copy of standard arithmetic on the natural numbers.

Replace the fixed group parameters by a tuple of variables $\bar u$. There is a single group formula $W(\bar u)$ saying that these formulas define a nonempty domain with the required constants and total single-valued operations and that the resulting structure satisfies the finitely many axioms of $Q$. The original parameter tuple witnesses $W$ in $H$.

For each sentence $\sigma$ in the language of $Q$, let $\sigma^*(\bar u)$ be its effective translation using the defining formulas, with quantifiers restricted to the defined arithmetic domain. The set of sentences $\sigma$ such that

$$
H\models\forall\bar u\,(W(\bar u)\to\sigma^*(\bar u))
$$

is a consistent theory extending $Q$: it is the intersection of the theories obtained from tuples satisfying $W$, and at least one such tuple exists. A decision procedure for the group theory of $H$ would decide this extension of $Q$, contradicting essential undecidability.

## Sources

- N. Avni and C. Meiri, “On the model theory of higher rank arithmetic groups,” *Duke Mathematical Journal* 172 (2023), no. 13, 2537–2590, https://doi.org/10.1215/00127094-2022-0105. This page spells out the logical deduction for the definable copy in Theorem 5.1, p. 25, and its application to Corollary 1.4, p. 2, using §2 items 1–2, p. 6, and Theorem 6.3, p. 37, of https://arxiv.org/pdf/2008.01793v2.
