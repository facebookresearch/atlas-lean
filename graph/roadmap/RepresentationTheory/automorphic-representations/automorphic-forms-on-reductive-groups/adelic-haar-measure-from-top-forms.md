# Adelic Haar measure from a left-invariant top form

Let $k$ be a number field with adele ring $\mathbb A_k$, let $G$ be a connected closed algebraic $k$-subgroup of $\mathrm{GL}_n$ with $n\geq 1$, and let $\omega$ be a nonzero left-invariant differential form over $k$ of degree $d=\dim G$. Here left invariance means invariance under pullback by all left translations over an algebraic closure of $k$. For each place $v$, let $k_v$ be the completion of $k$, equip $G(k_v)$ with its $v$-adic topology, and fix an additive Haar measure $dt$ on $k_v$. Write $|\omega|_v$ for the local left Haar measure given in coordinates $t_1,\ldots,t_d$ by the density $|f(t)|_v$ against the product of $d$ copies of $dt$ when $\omega=f(t)\,dt_1\wedge\cdots\wedge dt_d$. The absolute value is normalized so multiplication by $a\in k_v^\times$ scales additive Haar measure by $|a|_v$. At each finite place $v$, let $\mathcal O_v$ be the valuation ring and put $K_v=G(k_v)\cap\mathrm{GL}_n(\mathcal O_v)$. Since $K_v$ is compact and open, $0<|\omega|_v(K_v)<\infty$. Set $c_v=|\omega|_v(K_v)^{-1}$ at finite places and $c_v=1$ at archimedean places. Define $G(\mathbb A_k)$ as the restricted product of the $G(k_v)$ with respect to the $K_v$ at finite places. Its elements are tuples belonging to $K_v$ at all but finitely many finite places. In the restricted product topology, the subgroups $H_S=\prod_{v\in S}G(k_v)\times\prod_{v\notin S}K_v$ are open and carry their product topologies, where $S$ ranges over finite sets of places containing every archimedean place. On $H_S$, take the product of $c_v|\omega|_v$ on $G(k_v)$ for $v\in S$ and the restrictions of $c_v|\omega|_v$ to $K_v$ for $v\notin S$. These products agree under restriction along inclusions because the normalized measure of each $K_v$ is one. The adelic Haar measure associated to these choices is the unique Radon measure on $G(\mathbb A_k)$ whose restriction to each $H_S$ is this product measure.

## Depends on

- [Additive self-duality of the adele ring](../../../NumberTheory/algebraic-number-theory/adeles-class-field-theory/adelic-groups-and-measures/adele-self-duality.md)
- [Volume of the additive adele quotient](../../../NumberTheory/algebraic-number-theory/adeles-class-field-theory/adelic-groups-and-measures/volume-of-adele-quotient.md)
- [Integration over quotients of locally compact groups](../../../MeasureTheory/haar-measure/integration-over-quotients-of-locally-compact-groups.md)

## Proof depends on

None.

## Sources

- A. Borel, "Some finiteness properties of adele groups over number fields", Publications Mathématiques de l’IHÉS 16 (1963), doi:10.1007/BF02684289, proof of Lemma 5.5, p. 21, product of local measures and passage to the inductive limit; §1.2, pp. 6–7, for the restricted product topology. Borel refers to A. Weil, Adeles and Algebraic Groups, Chapter II, for the measure construction.
