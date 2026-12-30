# Two-sorted first-order theories of metric, normed and Banach spaces

The structures are two-sorted structures of [typed first-order logic](../../../first-order-logic/background-theories-in-typed-first-order-logic.md): a sort of scalars, which always form the ordered real [field](../../../../Algebra/rings-and-fields/field.md), and a sort of points or vectors. As in standard many-sorted first-order logic, every sort of a structure is nonempty, so a metric space has at least one point. On the scalar sort every language below has a constant for each rational number, addition, negation and multiplication, and the comparisons $=$, $\lt$, $\le$, $\gt$, $\ge$; on the other sort it has equality.

- The language $\mathcal L_M$ of metric spaces adds one function, a distance $d$ from pairs of points to scalars. A metric space is an $\mathcal L_M$-structure whose distance satisfies the axioms of a [metric](../../../../ComputerScience/machine-learning/unsupervised-learning/single-linkage-hierarchical-clustering/is-metric-fn.md): $d(x, y) \ge 0$ with equality exactly when $x = y$, symmetry and the triangle inequality.
- The language $\mathcal L_N$ of normed spaces has the zero vector, vector addition and negation, multiplication of a vector by a scalar, and a norm $\lVert \cdot \rVert$ from vectors to scalars. A normed space is an $\mathcal L_N$-structure that is a real vector space whose norm is a [norm](../../../../Analysis/banach-spaces/normed-spaces/normed-space.md): nonnegative and zero only at the zero vector, $\lVert a v \rVert = \lvert a \rvert\, \lVert v \rVert$, and the triangle inequality. A normed space that is [complete](../../../../Topology/uniform-spaces/complete-space.md) for the metric $d(v, w) = \lVert v - w \rVert$ is a Banach space.

The [theory](../../../first-order-logic/theory-of-structure.md) of a class of structures is the set of sentences true in every member. $\mathrm{MS}$ is the theory of all metric spaces. $\mathrm{NS}$, $\mathrm{NS}_n$, $\mathrm{NS}_F$ and $\mathrm{NS}_\infty$ are the theories of normed spaces of arbitrary dimension, of [dimension](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimension.md) $n$, of finite dimension and of infinite dimension, and $\mathrm{BS}$, $\mathrm{BS}_n$, $\mathrm{BS}_F$, $\mathrm{BS}_\infty$ are the corresponding theories of Banach spaces.

Call a term or formula additive when every product in it, of two scalars or of a vector by a scalar, has a constant as its left factor. For the additive versions of the languages, the scalars only need to form the real numbers under addition and order, with the rational constants as usual. $\mathrm{MS}^+$, $\mathrm{NS}^+$, $\mathrm{NS}_n^+$, $\mathrm{BS}^+$ and so on are the sets of additive sentences in the corresponding theories.

## Remarks

The source's claims beyond the statement above. $\mathrm{BS}_n = \mathrm{NS}_n$ and $\mathrm{BS}_F = \mathrm{NS}_F$ (§5.1, p. 39). Every additive formula can be rewritten as an equivalent formula without multiplication (§2.4, p. 13).

## Depends on

- [Field](../../../../Algebra/rings-and-fields/field.md)
- [Normed vector space](../../../../Analysis/banach-spaces/normed-spaces/normed-space.md)
- [Metric on a set, as a function](../../../../ComputerScience/machine-learning/unsupervised-learning/single-linkage-hierarchical-clustering/is-metric-fn.md)
- [Dimension of a finite-dimensional vector space](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimension.md)
- [Background theories in typed first-order logic](../../../first-order-logic/background-theories-in-typed-first-order-logic.md)
- [Complete theory of a first-order structure](../../../first-order-logic/theory-of-structure.md)
- [Complete uniform space](../../../../Topology/uniform-spaces/complete-space.md)

## Sources

- R. M. Solovay, R. D. Arthan and J. Harrison, *Some new results on decidability for elementary algebra and geometry*, Annals of Pure and Applied Logic 163(12) (2012) 1765–1802, doi:10.1016/j.apal.2012.04.003. Version read: arXiv:0904.3482v3, §1, p. 3 (the theory MS), §1, p. 4 (the many-sorted first-order setting), §2.1–§2.3, pp. 6–7 (sorts, symbols and the interpretation of the scalars), §2.3.2, pp. 9–10 (metric spaces), §2.3.3, pp. 10–11 (normed and Banach spaces), §2.4, pp. 13–14 (additive formulas and their interpretation), §4, p. 30 (the theory $\mathrm{MS}^+$), and §5.1, pp. 39 and 42 (the names of the normed and Banach space theories and of their additive parts). <https://arxiv.org/abs/0904.3482v3>
