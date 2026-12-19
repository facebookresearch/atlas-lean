# Distributed automata with schedulers are closed under intersection

A product construction turns two distributed automata of a class into one that accepts exactly the graphs both accept.

**Lemma.** Let $xywz \in \{\mathtt d, \mathtt D\}\{\mathtt a, \mathtt A\}\{\mathtt\$, \mathtt s, \mathtt S\}\{\mathtt f, \mathtt F\}$. Given two [distributed automata](dist-auto.md) $A_1$ and $A_2$ [in the class](in-class.md) $xywz$ over the same labeling alphabet $\Lambda$, one can effectively construct a distributed automaton $A$ in the class $xywz$ whose [accepted language](accepted-language.md) is $L(A) = L(A_1) \cap L(A_2)$. This remains valid when $A_2$ is only an [$L(A_1)$-distributed automaton](relative-distributed-automata.md) in the class $xywz$, that is, a machine and a scheduler consistent on the graphs $A_1$ accepts, with $L(A_2) \subseteq L(A_1)$ its language in the sense of that page.

The selection parameter $w$ is kept here, because the results that allow omitting it elsewhere need not hold for $L(A_1)$-distributed automata. The construction is similar to the product construction known from deterministic finite automata: the agents run both automata in parallel, a pair of states being accepting when both components are and rejecting when either is; for halting acceptance it is modified (Appendix A.1).

## Depends on

- [Distributed automaton with a scheduler](dist-auto.md)
- [Membership in a class of distributed automata](in-class.md)
- [Accepted Language](accepted-language.md)
- [Distributed automata relative to a class of graphs](relative-distributed-automata.md)

## Proof depends on

None.

## Remarks

The source's note on the selection parameter, Section 3, p. 6: "Note that we should not omit the selection parameter $w \in \{\$, s, S\}$ here, as the results of [8] (which justified omitting the selection parameter elsewhere) do not necessarily hold for $L(A_1)$-distributed automata." Its [8] is J. Esparza and F. Reiter, "A classification of weak asynchronous models of distributed computing", CONCUR 2020, LIPIcs 171, 10:1–10:16, doi:[10.4230/LIPIcs.CONCUR.2020.10](https://doi.org/10.4230/LIPIcs.CONCUR.2020.10).

## Sources

- Flavio T. Principato, Javier Esparza and Philipp Czerner, "Undecidability of the emptiness problem for weak models of distributed computing", *Theoretical Computer Science* 1067, 2026, article 115757, doi:[10.1016/j.tcs.2026.115757](https://doi.org/10.1016/j.tcs.2026.115757); read in arXiv:2504.07339v1 ([arXiv](https://arxiv.org/abs/2504.07339v1)), whose numbering and printed page numbers are used and whose published numbering and text were not checked: Lemma 3, p. 6, with its proof sketch in Section 3, p. 6, and its full proof in Appendix A.1.
