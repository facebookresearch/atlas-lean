# Models of the Peano-system formula are Peano systems

Let $N$ and $Z$ be distinct set variables and $S$ a map variable. If a [pair-aware interpretation](pair-aware-interpretation.md) $I = (M^I, \pi^I)$ satisfies the [Peano-system formula](peano-system-formula.md) $\mathtt{is\_Peano}(N, Z, S)$, then $(I N, I Z, I S, \pi^I)$ is a [Peano system](peano-system.md).

## Remarks

The source's claims beyond the statement above. The source proves the statement in the proof of Theorem 2 (p. 234). It obtains (P1)-(P4) directly from the first four conjuncts of $\mathtt{is\_Peano}(\mathsf N, \mathsf Z, \mathsf S)$, and proves (P5) by contradiction: it takes a set $u \in I\mathsf N \setminus X$ with minimal rank and a $v$ with $\pi^I(v, u) \in I\mathsf S$; the last conjunct gives $v \in u$, so $v$ has rank strictly less than $u$ and therefore lies in $X$ (p. 234). The rank of a set $u \in V$ is defined in the source as the least ordinal $\gamma$ with $u \in V_\gamma$ (p. 226).

## Depends on

- [The Peano-system formula](peano-system-formula.md)
- [Peano systems relative to a pairing function](peano-system.md)
- [Pair-aware interpretations of set and map variables](pair-aware-interpretation.md)

## Proof depends on

- [Ordinal rank in the cumulative hierarchy](../../../SetTheory/axiomatic-set-theory/rank-and-the-von-neumann-hierarchy/rank-in-the-cumulative-hierarchy.md), for the ordinal rank function $\operatorname{rank}$ on sets of the von Neumann universe $V$ used by pair-aware interpretations.
- [Every member of a set in the cumulative hierarchy has strictly smaller ordinal rank](../../../SetTheory/axiomatic-set-theory/rank-and-the-von-neumann-hierarchy/member-has-smaller-rank.md), giving $\operatorname{rank}(v) < \operatorname{rank}(u)$ whenever $v \in u$ in $V$.
- [Membership in a stage of the cumulative hierarchy is characterized by ordinal rank](../../../SetTheory/axiomatic-set-theory/rank-and-the-von-neumann-hierarchy/stage-membership-iff-rank-lt.md), relating $\operatorname{rank}$ on $V$ to membership in the cumulative-hierarchy stages $V_\gamma$ (matching Cantone and Longo's stage-based rank convention on the same hierarchy $V$).
- [In ZF, transfinite induction and minimal elements for von Neumann ordinals](../../../SetTheory/axiomatic-set-theory/transitive-sets-and-von-neumann-ordinals/zf-ordinals-transfinite-induction.md), giving well-foundedness of $<$ on von Neumann ordinals so that the nonempty subset $I N \setminus X \subseteq V$ has a member $u$ of minimal rank (no $w \in I N \setminus X$ with $\operatorname{rank}(w) < \operatorname{rank}(u)$), which suffices for the proof of (P5).
- [In ZF, von Neumann ordinals are linearly ordered and every nonempty definable class has a least ordinal](../../../SetTheory/axiomatic-set-theory/transitive-sets-and-von-neumann-ordinals/zf-ordinal-trichotomy.md), recording ordinal linearity (trichotomy), which strengthens a minimal-rank member of $I N \setminus X$ to one of least rank.
- [A function into a well-founded preorder attains a minimal value on every nonempty predicate](../../../Order/ordered-sets/chains-directed-sets-and-maximality/minimal-and-maximal-elements/exists-minimal-for-well-founded.md), applied to $\operatorname{rank}$ on the set $I N \setminus X$ (taking values in the well-founded set of ordinals below $\operatorname{rank}(I N)$) to choose a counterexample $u \in I N \setminus X$ with no smaller-ranked counterexample.

## Sources

- D. Cantone and C. Longo, "A decidable quantified fragment of set theory with ordered pairs and some undecidable extensions", in M. Faella and A. Murano (eds.), *Games, Automata, Logics and Formal Verification (GandALF 2012)*, Electronic Proceedings in Theoretical Computer Science 96, 2012, pp. 224-237, <https://doi.org/10.4204/EPTCS.96.17> (CC BY), read in arXiv:1210.2461v1, the copy EPTCS deposited, with its published page numbers: proof of Theorem 2, p. 234; §2, p. 226 (rank).
