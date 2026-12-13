# Deterministic Pushdown Automata (DPDA) Equivalence in Elementary or Polynomial Time

Is language equivalence of deterministic pushdown automata decidable in elementary time, or even in polynomial time? Sénizergues proved that the problem is decidable, and Stirling gave a primitive recursive upper bound, but no elementary bound is known.

A deterministic pushdown automaton $M = (Q, \Sigma, \Gamma, \delta, q_0, Z_0, F)$ has finite sets of states $Q$, input symbols $\Sigma$ and stack symbols $\Gamma$, an initial state $q_0$, an initial stack symbol $Z_0$, accepting states $F \subseteq Q$, and a transition function $\delta$ that, for each state $q$ and top stack symbol $Z$, offers either at most one move on each input symbol $a \in \Sigma$ and no move on the empty word, or exactly one move on the empty word and none on input symbols. It accepts a word when, after reading it, some reachable configuration has a state in $F$. The size $|M|$ is the length of a standard encoding of $M$.

**Question.** Is there an elementary function $f$, that is, one bounded by a tower of exponentials of fixed height, and an algorithm that decides $L(M_1) = L(M_2)$ for DPDAs $M_1, M_2$ over a common input alphabet in time $f(|M_1| + |M_2|)$? Stronger: can it be decided in time polynomial in $|M_1| + |M_2|$?

The question concerns language equivalence under acceptance by final state; acceptance by empty stack, and bisimilarity of the underlying transition systems, are related but distinct problems.

## Depends on

- [Deterministic pushdown automaton](../grammars-and-pushdown-automata/deterministic-context-free-languages/is-deterministic.md)
- [Deterministic context-free language](../grammars-and-pushdown-automata/deterministic-context-free-languages/is-deterministic-context-free.md)

## Proof depends on

None.

## What would settle it

A positive answer to the first question is a decision procedure with a proven elementary running time; for the second, a polynomial-time algorithm. A negative answer to the first question is a non-elementary lower bound for DPDA language equivalence, and to the second, a proof of hardness for a class believed to exceed $\mathrm{P}$. Bounds for subclasses, such as real-time or one-counter deterministic automata, do not settle it.

## Status

As of 2026-12-12, the cited sources leave the complexity of DPDA equivalence open in the versions cited; this page does not certify its present status. Sénizergues's decidability proof uses complete formal systems and gives no elementary bound; Stirling shows the problem is decidable in primitive recursive time.

## Sources

- G. Sénizergues, "L(A)=L(B)? decidability results from complete formal systems", *Theoretical Computer Science* 251(1–2), 2001, doi:10.1016/S0304-3975(00)00285-1.
- C. Stirling, "Deciding DPDA equivalence is primitive recursive", *Automata, Languages and Programming (ICALP 2002)*, LNCS 2380, Springer, 2002, doi:10.1007/3-540-45465-9_70.
