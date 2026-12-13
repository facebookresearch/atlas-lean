# Halting histories yield two one-reversal DPDA languages

Use [finite final-state pushdown acceptors with moving accepting states](moving-accepting-state-pushdown-automata.md): the input alphabet, state set and stack alphabet are finite, and a designated subset of states is accepting. Accepting states may still have outgoing moves. A computation accepts a word exactly when it reads the whole word and ends in an accepting state. Real-time means that every move reads one input letter; deterministic means that at most one move is available from each configuration; and $1$-reversal-bounded means that every computation, accepting or not, changes at most once between non-decreasing and non-increasing stack height.

**Construction lemma.** From every single-tape deterministic Turing machine $Z$, one can effectively construct a finite input alphabet containing three distinct letters $a,b,1$ and two real-time $1$-reversal-bounded deterministic pushdown acceptors $M_1$ and $M_2$, each accepting a strongly counting-regular language, with the following properties:

- if $Z$ does not halt on blank tape, then $L(M_1) \cap L(M_2) = \varnothing$;
- if $Z$ halts on blank tape, then for some fixed word $w$,
  $L(M_1) \cap L(M_2) = \{xw1^n : x \in \{a,b\}^+,\; |x|_a = |x|_b = n\}$.

## Depends on

- [Final-state pushdown acceptors with moving accepting states](moving-accepting-state-pushdown-automata.md)
- [Is Strongly Counting Regular](../../counting-regular-languages/is-strongly-counting-regular.md)
- [Halting of a single-tape machine](../../../computability/halting-problem-for-single-tape-turing-machines/tm0-halts-on.md)

## Proof depends on

- [Unambiguous reversal bounded strongly counting regular](unambiguous-reversal-bounded-strongly-co.md)

## Sources

- O. H. Ibarra, I. McQuillan and B. Ravikumar, "On counting functions and slenderness of languages", *Theoretical Computer Science* 777:356–378, 2019, doi:[10.1016/j.tcs.2018.11.021](https://doi.org/10.1016/j.tcs.2018.11.021); numbering of arXiv:1903.03504v1: the construction in the proof of Theorem 27 in Section 6, pp. 16–17.
