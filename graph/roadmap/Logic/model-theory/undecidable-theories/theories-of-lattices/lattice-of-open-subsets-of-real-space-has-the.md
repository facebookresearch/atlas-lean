# The lattice of open subsets of ℝⁿ has the theory of second-order arithmetic

For every n ≥ 2, the first-order theory of the lattice of open subsets of ℝⁿ under inclusion is many-one equivalent to second-order arithmetic, so it is far from decidable; for n = 1 the theory is decidable.

**Theorem (Henson, Jockusch, Rubel and Takeuti; reproved by Kudinov and Selivanov).** Let $\boldsymbol\Sigma^0_1(\mathbb R^n)$ be the lattice of all open subsets of $\mathbb R^n$ ordered by inclusion and $\mathrm{FO}(\boldsymbol\Sigma^0_1(\mathbb R^n))$ its first-order theory in the signature $\{\subseteq\}$. For every $n \ge 2$,

$$
\mathrm{FO}(\boldsymbol\Sigma^0_1(\mathbb R^n)) \equiv_m \mathrm{FO}(\mathbb N_2),
$$

where $\mathrm{FO}(\mathbb N_2)$ is the set of true sentences of second-order arithmetic and $\equiv_m$ is many-one equivalence (Theorem 3.2 of Kudinov and Selivanov).

Grzegorczyk had interpreted first-order arithmetic in the lattice of closed subsets of $\mathbb R^n$ for $n \ge 2$, showing undecidability; for $n = 1$ the theory is decidable, a consequence of Rabin's decidability of the monadic second-order theory of the binary tree (see [Rabin's tree theorem](../../../../TheoryOfComputation/omega-automata-and-games/automata-on-infinite-trees/rabin-s-tree-theorem.md)). The lattices of closed and of open sets are anti-isomorphic, so the results transfer.

## Depends on

- [Complete theory of a first-order structure](../../../first-order-logic/theory-of-structure.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on


- [Tarski's undefinability theorem](../../../proof-theory/g-del-s-incompleteness-theorems/tarski-s-undefinability-theorem.md)
- [The open-set lattice theory reduces to second-order arithmetic](open-set-theory-upper-bound.md)
- [Punctured components realize every set of natural numbers](punctured-components-realize-number-sets.md)

## Expansion

*Upper bound.* The general reduction uses a numbering of a base to code open sets and a finite-cover test to define inclusion in second-order arithmetic. The Euclidean application still needs the analytically locally compact presentation of $\mathbb R^n$ asserted in Section 3.1.

*Lower bound.* Punctured connected components supply a representative for every subset of the natural numbers. To obtain the interpretation, establish parameter-free definitions of cofinite opens and of equality of complement sizes, addition, and multiplication on those sizes, as well as the connected-component test. Then define the finite-repair predicate and the class of set codes, define number-in-set membership and equality of the represented sets, and verify that the quotient of the two sorts is isomorphic to $\mathbb N_2$. The congruence-interpretation argument of Lemma 2.1 then gives $\mathrm{FO}(\mathbb N_2)\le_m\mathrm{FO}(\boldsymbol\Sigma^0_1(\mathbb R^n))$.

## Sources

- O. Kudinov and V. Selivanov, "First Order Theories of Some Lattices of Open Sets", *Logical Methods in Computer Science* 13(3), 2017, paper 16, pp. 1–18, <https://doi.org/10.23638/LMCS-13(3:16)2017>; read as arXiv:1705.04564v3, <https://arxiv.org/abs/1705.04564v3>: Section 1 (history: Grzegorczyk, Rabin, Henson–Jockusch–Rubel–Takeuti), Proposition 3.1 and Theorem 3.2.
- C. W. Henson, C. G. Jockusch Jr., L. A. Rubel and G. Takeuti, "First order topology", *Dissertationes Mathematicae* 143, 1977: the original result, cited only beside the paper read.
