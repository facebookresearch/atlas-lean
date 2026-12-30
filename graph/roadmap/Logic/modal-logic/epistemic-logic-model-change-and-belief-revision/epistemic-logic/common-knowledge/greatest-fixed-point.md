# Common knowledge as a greatest fixed point

Let $M=(W,(R_i)_{i\in A},V)$ be a Kripke model. The set $W$ of worlds is nonempty,
$A$ is the set of agents, each $R_i$ is an arbitrary binary relation on $W$, and $V$ assigns
to each world the atoms true there. Fix a group $G\subseteq A$, possibly empty, and put
$R_G=\bigcup_{i\in G}R_i$. For an event $X\subseteq W$, the event that everyone in $G$
knows $X$ is

$$
E_G(X)=\{w\in W : \forall v\in W,\ w R_G v \Rightarrow v\in X\}.
$$

Write $E_G^0(X)=X$ and $E_G^{k+1}(X)=E_G(E_G^k(X))$ for integers $k\ge 0$. For any event
$P\subseteq W$, let $C_G^+(P)$ consist of the worlds $w$ from which every finite
$R_G$-path of positive length ends in $P$. Define $C_G^0(P)$ by the same condition with
the zero-step path from $w$ to itself also allowed. Paths may repeat worlds.

1. $C_G^+(P)=\bigcap_{k\ge 1}E_G^k(P)$. This event is the greatest fixed point of
   $F(X)=E_G(P\cap X)$ under inclusion: $F(C_G^+(P))=C_G^+(P)$, and every $X\subseteq W$
   with $F(X)=X$ satisfies $X\subseteq C_G^+(P)$.
2. The two conventions satisfy $C_G^0(P)=P\cap C_G^+(P)$ and $C_G^+(P)=E_G(C_G^0(P))$.
3. If $G=\varnothing$, then $C_G^+(P)=W$ and $C_G^0(P)=P$. At any world $w$ with no
   $R_G$-successor, $w\in C_G^+(P)$ for every $P$, whereas $w\in C_G^0(P)$ exactly when
   $w\in P$.
4. If $G=\{i\}$ and $R_i$ is transitive, then $C_G^+(P)=E_{\{i\}}(P)$. If $R_G$ is
   reflexive, then $C_G^0(P)=C_G^+(P)$. The latter condition on $R_G$ holds, in particular,
   when $G$ is nonempty and every member's relation is reflexive.

## Depends on

- [Epistemic models](../model.md)
- [One accessibility step by a group member](../group-rel.md)
- [Reflexive transitive closure](../../../../../SetTheory/sets-functions-relations/binary-relations-as-sets-of-pairs/reflexive-transitive-closure/definition-of-reflexive-transitive-closure.md)

## Proof depends on

- [Iterates of the box operator of a relation and paths](iterates-of-the-box-operator-and-paths.md), for item 1 and for $C_G^0(P)$ as an intersection
- [Greatest fixed points by iteration for maps that preserve infima](../../../../../Order/fixed-points-domain-theory/iteration-for-maps-that-preserve-infima.md), for item 2
- [Satisfaction in an epistemic model](../sat.md)
- [First step of a positive-length path](first-step-of-a-positive-length-path.md)
- [Fixed-point property of common knowledge](sat-common-iff.md)
- [General induction principle for common knowledge](sat-common-induction.md)

## Expansion

The description by iteration and the greatest fixed point have pages of their own, for an arbitrary relation and for complete lattices, listed above. Items 3 and 4 follow from the description by paths. It remains to compare the statement with the cited places of the article by Halpern and Moses and with the book of Fagin, Halpern, Moses and Vardi, and to look for a published form of items 2 to 4 for arbitrary relations.

## Sources

- J. Y. Halpern and Y. Moses, *Knowledge and Common Knowledge in a Distributed Environment*,
  Journal of the ACM 37(3), 549–587 (1990), [arXiv:cs/0006009v1](https://arxiv.org/abs/cs/0006009v1),
  §6, p. 13, clauses (d)–(f), and p. 14 (group steps and positive iteration); Appendix A,
  pp. 37–39 (greatest fixed points under inclusion and the operator for common knowledge).
  These are the conventions for view-based knowledge, where accessibility means equality of views.
- ATLAS, `Cslib.Epistemic.Model`, `groupRel` and the atom and common-knowledge clauses of
  `Sat` in `CSLibExt.Logics.Epistemic.Basic` (arbitrary relations and zero-step semantics),
  and `Cslib.Epistemic.everyoneKnows` in `CSLibExt.Logics.Epistemic.CommonKnowledgeStages`
  (the one-step event). The four claims above for arbitrary frames, with the indicated
  hypotheses in part 4, are derived here.
- Further reading: R. Fagin, J. Y. Halpern, Y. Moses and M. Y. Vardi, *Reasoning About
  Knowledge*, MIT Press, 1995 (not read; unverified).
