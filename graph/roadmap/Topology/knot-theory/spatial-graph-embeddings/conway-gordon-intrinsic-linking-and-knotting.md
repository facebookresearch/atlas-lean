# Conway–Gordon intrinsic linking of $K_6$ and intrinsic knotting of $K_7$ theorem

Every tame embedding of $K_6$ in space contains two disjoint triangles with odd linking number, and every tame embedding of $K_7$ contains a knotted Hamiltonian cycle; both follow from parity invariants that are the same for all embeddings.

A *spatial graph* is a tame (piecewise-linear) embedding $f$ of a finite graph into $\mathbb R^3$ (equivalently $S^3$). For disjoint oriented closed curves $\gamma,\delta$ let $\mathrm{lk}(\gamma,\delta)\in\mathbb Z$ be their linking number, as in [Linking number of two disjoint oriented closed curves](linking-number.md); its parity does not depend on orientations. For a tame knot $\gamma$ let $a_2(\gamma)$ be the coefficient of $z^2$ in its Conway polynomial, as in [Conway polynomial of an oriented link](conway-polynomial.md), whose reduction modulo $2$ is the Arf invariant; a knot with $a_2(\gamma)$ odd is not the unknot.

**Theorem.**

1. For every tame embedding $f$ of $K_6$, summing over the $10$ unordered pairs $\{\gamma,\delta\}$ of vertex-disjoint triangles of $K_6$,

$$\sum_{\{\gamma,\delta\}}\mathrm{lk}\big(f(\gamma),f(\delta)\big)\equiv1\pmod2 .$$

Hence some pair of disjoint triangles of $f(K_6)$ has odd, in particular nonzero, linking number: $K_6$ is intrinsically linked.
2. For every tame embedding $f$ of $K_7$, summing over the $360$ Hamiltonian cycles $\gamma$ of $K_7$,

$$\sum_{\gamma}a_2\big(f(\gamma)\big)\equiv1\pmod2 .$$

Hence some Hamiltonian cycle of $f(K_7)$ is a nontrivial knot: $K_7$ is intrinsically knotted.

## Context

Research-level low-dimensional topology, a cornerstone of spatial graph theory with direct relevance to topological stereochemistry, whose chemical side is in [Chemical enumeration and molecular topology](../../../Chemistry/chemical-informatics-and-molecular-design/chemical-enumeration-and-molecular-topology/README.md): a molecule whose bond graph contains $K_6$ (respectively $K_7$) is necessarily linked (respectively knotted) in every conformation. Together with Sachs's independent work on a spatial analogue of Kuratowski's theorem it started the study of intrinsically linked and knotted graphs; Robertson, Seymour and Thomas later proved Sachs's conjecture that a graph has a linkless embedding exactly when it has no minor in the Petersen family, the seven graphs obtained from $K_6$ by $\Delta Y$ and $Y\Delta$ exchanges.

## Depends on

- [Linking number of two disjoint oriented closed curves](linking-number.md)
- [Conway polynomial of an oriented link](conway-polynomial.md)

## Proof depends on

None.

## Expansion

(1) The sum is unchanged by ambient isotopy, and a crossing change of an edge with itself or with an adjacent edge changes no linking number of disjoint triangles. If $x,y$ are disjoint edges and $a,b$ the two remaining vertices, exactly two pairs of disjoint triangles separate $x$ from $y$, namely $\{x+a,y+b\}$ and $\{x+b,y+a\}$, and a crossing change between $x$ and $y$ changes each of their linking numbers by $\pm1$, so the parity of the sum is unchanged. Any two embeddings are related by isotopy and crossing changes, so the parity is that of one standard embedding, in which exactly one pair of triangles is linked, with linking number $\pm1$. (2) Similarly, the skein relation $a_2(\gamma_+)-a_2(\gamma_-)=\mathrm{lk}(\gamma_0)$, with $\gamma_0$ the two-component link obtained by smoothing the crossing, shows that a crossing change between disjoint edges $x,y$ changes $\sum_\gamma a_2$ by the sum of the linking numbers of the links $\gamma_0$ arising from Hamiltonian cycles through $x$ and $y$; Conway and Gordon show these links come in pairs with equal linking parity, so the change is even, and one evaluates on a standard embedding with exactly one knotted (trefoil) Hamiltonian cycle.

## Sources

- J. H. Conway and C. McA. Gordon, *Knots and links in spatial graphs*, Journal of Graph Theory 7 (1983), no. 4, 445–453. <https://doi.org/10.1002/jgt.3190070410>
- Horst Sachs, *On a spatial analogue of Kuratowski's theorem on planar graphs — an open problem*, in *Graph Theory (Łagów, 1981)*, Lecture Notes in Mathematics, vol. 1018, Springer, 1983, pp. 230–241. <https://doi.org/10.1007/BFb0071633>
- Neil Robertson, Paul Seymour and Robin Thomas, *Sachs' linkless embedding conjecture*, Journal of Combinatorial Theory, Series B 64 (1995), no. 2, 185–227. <https://doi.org/10.1006/jctb.1995.1032>
- Erica Flapan, *When Topology Meets Chemistry*, Cambridge University Press, 2000, Ch. 5 (*Intrinsic Topological Properties of Graphs*, pp. 136–160). <https://doi.org/10.1017/cbo9780511626272>
