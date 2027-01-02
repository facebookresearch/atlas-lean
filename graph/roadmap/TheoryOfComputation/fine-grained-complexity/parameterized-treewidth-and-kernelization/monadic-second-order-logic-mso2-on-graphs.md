# Monadic second-order logic $\mathrm{MSO}_2$ on graphs

Monadic second-order logic $\mathrm{MSO}_2$ on graphs extends first-order logic over the vertex-edge incidence structure with quantification over both vertex subsets and edge subsets, expressing $k$-colorability, Hamiltonicity, and minor containment.

## Definition

Represent a finite graph $G = (V, E)$ as a two-sorted *incidence structure* $\mathcal{I}(G) = (V, E, \mathrm{inc})$, where $\mathrm{inc}(v, e)$ holds if and only if vertex $v \in V$ is an endpoint of edge $e \in E$. The language of *monadic second-order logic with edge quantification* ($\mathrm{MSO}_2$) consists of formulas built from:

- atomic relations $x = y$, $e = e'$, $x \in X$, $e \in F$, and $\mathrm{inc}(x, e)$, where $x, y$ range over vertices, $e, e'$ over edges, $X$ over vertex sets $2^V$, and $F$ over edge sets $2^E$;
- Boolean connectives $\neg, \wedge, \vee, \to$;
- first-order quantifiers $\exists x, \forall x$ (over $V$) and $\exists e, \forall e$ (over $E$), and monadic second-order quantifiers $\exists X, \forall X$ (over $2^V$) and $\exists F, \forall F$ (over $2^E$).

Adding modular cardinality predicates $\mathrm{card}_{p, q}(X)$ ($|X| \equiv p \pmod q$) yields *counting monadic second-order logic* $\mathrm{CMSO}_2$. The weaker fragment $\mathrm{MSO}_1$ omits edge-set quantification.

## Depends on

- [First-order logic on finite structures and the queries it defines](../../computational-complexity/descriptive-complexity/finite-model-theory/first-order-logic-on-finite-structures.md)

## Proof depends on

- [First-order logic on finite structures and the queries it defines](../../computational-complexity/descriptive-complexity/finite-model-theory/first-order-logic-on-finite-structures.md)

## Sources

- B. Courcelle, "The monadic second-order logic of graphs. I. Recognizable sets of finite graphs", *Information and Computation* 85(1):12–75, 1990, Section 1, [https://doi.org/10.1016/0890-5401(90)90043-H](https://doi.org/10.1016/0890-5401(90)90043-H).
- M. Cygan, F. V. Fomin, Ł. Kowalik, D. Lokshtanov, D. Marx, M. Pilipczuk, M. Pilipczuk, and S. Saurabh, *Parameterized Algorithms*, Springer, 2015, Section 7.4, [https://doi.org/10.1007/978-3-319-21275-3](https://doi.org/10.1007/978-3-319-21275-3).
