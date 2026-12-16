# Models of the Peano-system formula are Peano systems

Let $N$ and $Z$ be distinct set variables and $S$ a map variable. If a [pair-aware interpretation](pair-aware-interpretation.md) $I = (M^I, \pi^I)$ satisfies the [Peano-system formula](peano-system-formula.md) $\mathtt{is\_Peano}(N, Z, S)$, then $(I N, I Z, I S, \pi^I)$ is a [Peano system](peano-system.md).

## Remarks

The source's claims beyond the statement above. The source proves the statement in the proof of Theorem 2 (p. 234). It obtains (P1)–(P4) directly from the first four conjuncts of $\mathtt{is\_Peano}(\mathsf N, \mathsf Z, \mathsf S)$, and proves (P5) by contradiction: it takes a set $u \in I\mathsf N \setminus X$ of least rank and a $v$ with $\pi^I(v, u) \in I\mathsf S$; the last conjunct gives $v \in u$, so $v$ has smaller rank than $u$ and therefore lies in $X$ (p. 234). The rank of a set $u \in V$ is the least ordinal $\gamma$ with $u \in V_\gamma$ (p. 226).

## Depends on

- [The Peano-system formula](peano-system-formula.md)
- [Peano systems relative to a pairing function](peano-system.md)
- [Pair-aware interpretations of set and map variables](pair-aware-interpretation.md)

## Proof depends on

The proof of (P5) uses two facts about the rank of sets (see the Expansion).

## Expansion

The source proves (P5) by taking a set $u \in I N \setminus X$ of least rank and a $v$ with $\pi^I(v, u) \in I S$, and by the step that $v$ has smaller rank than $u$, since $v \in u$ (p. 234), where the rank of a set $u$ is the least ordinal $\gamma$ with $u \in V_\gamma$ (p. 226). A complete expansion adds pages, each resting on a source that proves it, stating that a member of a set of $V$ has smaller rank than the set and that every nonempty subset of $V$ has a member of least rank, for this rank, and lists them above. A lead is pinned Mathlib's [`ZFSet.rank_lt_of_mem`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/SetTheory/ZFC/Rank.lean#L145 "ZFSet.rank_lt_of_mem"), which states the first fact for Mathlib's rank of ZF sets, defined by recursion on membership as the least ordinal above the ranks of the members rather than as the source's least $\gamma$ with $u \in V_\gamma$.

## Sources

- D. Cantone and C. Longo, "A decidable quantified fragment of set theory with ordered pairs and some undecidable extensions", in M. Faella and A. Murano (eds.), *Games, Automata, Logics and Formal Verification (GandALF 2012)*, Electronic Proceedings in Theoretical Computer Science 96, 2012, pp. 224–237, <https://doi.org/10.4204/EPTCS.96.17> (CC BY), read in arXiv:1210.2461v1, the copy EPTCS deposited, with its published page numbers: proof of Theorem 2, p. 234; §2, p. 226 (rank).
