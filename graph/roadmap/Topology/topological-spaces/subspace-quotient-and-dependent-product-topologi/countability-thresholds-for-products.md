# Countability thresholds for products

The cube $\{0,1\}^{\mathbb R}$, with discrete two-point factors, has a countable dense subset but no point has a countable neighbourhood basis. Both conclusions come from the same feature of the [product topology](product-topology.md): a basic open set restricts only finitely many coordinates. For a local basis those finite sets must eventually account for every coordinate that can be restricted at the point. For a dense set it suffices to realise every finite list of open conditions somewhere.

Let $X=\prod_{i\in I}X_i$ have the product topology and suppose $X$ is nonempty. Write $\mathfrak c=2^{\aleph_0}$ for the cardinality of the continuum.

## How many coordinates can a local basis detect?

Fix $x\in X$. Then $x$ has a countable neighbourhood basis **if and only if** each $x_i$ has a countable neighbourhood basis in $X_i$ and the set

$$
J_x=\{i\in I : x_i\text{ belongs to a proper open subset of }X_i\}
$$

is countable.

Indeed, if $(B_n)$ is a local basis at $x$, choose a basic cylinder $C_n$ with $x\in C_n\subseteq B_n$ and let $F_n$ be its finite set of restricted coordinates. If $i\notin\bigcup_n F_n$, no $C_n$ is contained in the inverse image of a proper open neighbourhood of $x_i$: one can change just coordinate $i$ to a point outside that neighbourhood. Hence $J_x\subseteq\bigcup_n F_n$. Each coordinate space embeds as the slice obtained by holding the other coordinates fixed at $x$, so first countability at $x$ passes to $x_i$. Conversely, choose a countable local basis at each $x_i$ for $i\in J_x$. The cylinders using finitely many of these basis elements form a countable local basis at $x$: outside $J_x$ the only open neighbourhood is the whole factor.

It follows that **$X$ is metrizable if and only if each $X_i$ is metrizable and at most countably many factors have more than one point**. For necessity, the coordinate slices are metrizable, and in a metrizable factor with at least two points every point has a proper open neighbourhood. For sufficiency, restrict to the countable set $J$ of nonsingleton factors. This is a homeomorphism onto $\prod_{i\in J}X_i$: its inverse fills every omitted coordinate with its unique point. Choose a compatible metric on each remaining factor and an encoding $J\hookrightarrow\mathbb N$. The [countable-product metric](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/MetricSpace/PiNat.lean#L968 "PiCountable.metricSpace") induces the [product uniformity](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/MetricSpace/PiNat.lean#L843 "PiCountable.pseudoEMetricSpace"), hence the required product topology. The local criterion itself does not require separation: one cannot simply replace $J_x$ by the nonsingleton factors for arbitrary spaces.

## How many coordinates can a dense sequence test?

**Hewitt–Marczewski–Pondiczery, separable case.** If $|I|\leq\mathfrak c$ and every factor is [separable](../topological-bases-and-countability-axioms/separable-space.md), then $X$ is separable. No separation assumption on the factors is needed.

To construct a countable dense set, label the coordinates by distinct infinite binary sequences $b_i$, and choose a sequence $(d_{i,k})_{k\in\mathbb N}$ dense in each $X_i$. For each $m\geq 0$ and each assignment $a:\{0,1\}^m\to\mathbb N$, take the point whose $i$-th coordinate is $d_{i,a(b_i|_m)}$, where $b_i|_m$ is the length-$m$ prefix of $b_i$. There are only countably many such points: the domain of each assignment is finite. Given a nonempty basic cylinder, choose $m$ large enough that the finitely many labels of its restricted coordinates have different prefixes. On those prefixes choose the values of $a$ to hit the respective open sets; extend $a$ arbitrarily elsewhere. The resulting point meets the cylinder, which is the [basis test for density](../topological-bases-and-countability-axioms/dense-iff-meets-nonempty-basis-elements.md).

**Converse bound.** If $X$ is separable, every factor is separable, and at most $\mathfrak c$ factors admit two disjoint nonempty open sets. The first assertion follows by projection. For each index $i$ of the second kind, choose disjoint nonempty opens $U_i,V_i$. Given a dense sequence $(z_n)$ in $X$, associate to $i$ the subset $A_i=\{n:z_n(i)\in U_i\}$ of $\mathbb N$. If $i\ne j$, some $z_n$ meets the nonempty cylinder with restrictions $U_i$ and $V_j$, so $n\in A_i\setminus A_j$. The $A_i$ are distinct, giving the bound. In particular, for nontrivial Hausdorff factors, separability of the product is equivalent to separability of the factors and $|I|\leq\mathfrak c$. Merely having two points is not enough for this converse: a power of an indiscrete two-point space is indiscrete and has a dense singleton, however large the index set.

For discrete two-point factors the two bounds are therefore sharp: the cube indexed by $I$ is metrizable exactly when $I$ is countable, and separable exactly when $|I|\leq\mathfrak c$. Taking $I=\mathbb R$ gives the example above; taking $I=\mathcal P(\mathbb R)$ gives a nonseparable cube.

## Sources

- Edward Marczewski, [*Séparabilité et multiplication cartésienne des espaces topologiques*](https://doi.org/10.4064/fm-34-1-127-143), *Fundamenta Mathematicae* **34** (1947), 127–143. Marczewski assumes [$T_1$ spaces throughout (p. 127)](https://matwbn.icm.edu.pl/ksiazki/fm/fm34/fm34117.pdf#page=1) and [at least two points in each factor in §3 (p. 137)](https://matwbn.icm.edu.pl/ksiazki/fm/fm34/fm34117.pdf#page=6). [§3.2, pp. 138–139](https://matwbn.icm.edu.pl/ksiazki/fm/fm34/fm34117.pdf#page=7) gives the density bound and its converse; as noted on p. 127, the converse argument uses two disjoint nonempty open sets. The finite-prefix construction above proves sufficiency without any separation assumption, and the converse above counts only the factors admitting such a pair. See §3.4, p. 142 for cubes.
- Frédéric Paulin, *Topologie, analyse et calcul différentiel*, version préliminaire, École Normale Supérieure, 2008–2009. [§2.4, p. 57, remark (i)](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_analyseI.pdf#page=57) gives the metrizability criterion when every factor has at least two points. [§4.3, p. 126](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_analyseI.pdf#page=126) gives the discrete cube examples. Its separability criterion also assumes only that each factor has at least two points. Under that hypothesis the claimed necessity of $|I|\leq\mathfrak c$ is false: an arbitrarily large product of indiscrete two-point spaces has a dense singleton.
