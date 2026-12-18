# Models of the Peano-system formula are Peano systems

Let $N$ and $Z$ be distinct set variables and $S$ a map variable. If a [pair-aware interpretation](pair-aware-interpretation.md) $I = (M^I, \pi^I)$ satisfies the [Peano-system formula](peano-system-formula.md) $\mathtt{is\_Peano}(N, Z, S)$, then $(I N, I Z, I S, \pi^I)$ is a [Peano system](peano-system.md).

## Remarks

The source's claims beyond the statement above. The source proves the statement in the proof of Theorem 2 (p. 234). It obtains (P1)–(P4) directly from the first four conjuncts of $\mathtt{is\_Peano}(\mathsf N, \mathsf Z, \mathsf S)$, and proves (P5) by contradiction: it takes a set $u \in I\mathsf N \setminus X$ of least rank and a $v$ with $\pi^I(v, u) \in I\mathsf S$; the last conjunct gives $v \in u$, so $v$ has smaller rank than $u$ and therefore lies in $X$ (p. 234). The rank of a set $u \in V$ is the least ordinal $\gamma$ with $u \in V_\gamma$ (p. 226).

## Depends on

- [The Peano-system formula](peano-system-formula.md)
- [Peano systems relative to a pairing function](peano-system.md)
- [Pair-aware interpretations of set and map variables](pair-aware-interpretation.md)

## Proof depends on

- [Ordinal rank of a ZF set](../../../SetTheory/axiomatic-set-theory/rank-and-the-von-neumann-hierarchy/rank-of-a-zf-set.md), for the rank function on sets of the von Neumann universe.
- [Every member of a ZF set has strictly smaller ordinal rank](../../../SetTheory/axiomatic-set-theory/rank-and-the-von-neumann-hierarchy/rank-lt-of-mem.md), for $\operatorname{rank}(v) < \operatorname{rank}(u)$ when $v \in u$.
- [Membership in a von Neumann stage is characterized by ordinal rank](../../../SetTheory/axiomatic-set-theory/rank-and-the-von-neumann-hierarchy/mem-von-neumann-iff-rank-lt.md), relating the recursive rank to membership in the cumulative-hierarchy stages $V_\gamma$.
- [The strict order on ordinals is well-founded](../../../SetTheory/ordinals/ordinals-as-order-types/ordinals-well-founded.md), for the well-foundedness of $<$ on ordinal ranks.
- [A function into a well-founded preorder attains a minimal value on every nonempty predicate](../../../Order/ordered-sets/exists-minimal-for-well-founded.md), applied to $\operatorname{rank}$ on $I N \setminus X$ to obtain a member $u \in I N \setminus X$ of least rank.

## Sources

- D. Cantone and C. Longo, "A decidable quantified fragment of set theory with ordered pairs and some undecidable extensions", in M. Faella and A. Murano (eds.), *Games, Automata, Logics and Formal Verification (GandALF 2012)*, Electronic Proceedings in Theoretical Computer Science 96, 2012, pp. 224–237, <https://doi.org/10.4204/EPTCS.96.17> (CC BY), read in arXiv:1210.2461v1, the copy EPTCS deposited, with its published page numbers: proof of Theorem 2, p. 234; §2, p. 226 (rank).
