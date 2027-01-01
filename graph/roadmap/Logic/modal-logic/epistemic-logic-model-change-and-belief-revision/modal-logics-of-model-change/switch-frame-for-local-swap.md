# The switch frame for local swap

Let $(W,R)$ be a Kripke frame. Take a set $U$ disjoint from $W$, a bijection $b:W\to U$ and a world $e\notin W\cup U$. The worlds in $U$ are the switches and $e$ is the spy. The enlarged frame has world set $X=W\cup U\cup\{e\}$ and initial relation

$$
A=R\cup\{(e,w):w\in W\}\cup\{(w,b(w)):w\in W\}.
$$

For a memory $S\subseteq W$, the **switch relation** on $X$ is

$$
A_S=(A\setminus T_S^{-1})\cup T_S,\qquad T_S=\{(b(w),w):w\in S\},
$$

where $T_S^{-1}$ is the converse relation. This definition concerns only the frame, not the choice of propositional letters marking its worlds.

## Depends on

- [Kripke model](../../kripke-semantics/kripke-model.md)
- [Monomodal memory logic](monomodal-memory-logic.md)
- [Binary relation as a set of ordered pairs](../../../../SetTheory/sets-functions-relations/binary-relations-as-sets-of-pairs/binary-relation.md)
- [Bijective function](../../../../SetTheory/sets-functions-relations/functions-composition-and-inverses/bijective-function.md)

## Proof depends on

None.

## Sources

- C. Areces, R. Fervari, G. Hoffmann and M. Martel, “Undecidability of Relation-Changing Modal Logics,” *Dynamic Logic: New Trends and Applications* (DALI 2017), LNCS 10669, 2018, pp. 1–16, <https://doi.org/10.1007/978-3-319-73579-5_1>, §4, “Local Swap,” proof of Lemma 6, forward direction, p. 13, for the frame and the relation indexed by memory.
- R. A. Fervari, *Relation-Changing Modal Logics*, PhD thesis, Universidad Nacional de Córdoba, 2014, §5.3, Theorem 5.3.2, forward construction, p. 63, for the disjoint switch copy and the initial frame only.
