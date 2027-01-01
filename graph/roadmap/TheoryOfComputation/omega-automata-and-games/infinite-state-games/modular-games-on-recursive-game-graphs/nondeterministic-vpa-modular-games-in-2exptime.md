# Modular games with nondeterministic visibly pushdown winning conditions are decidable in doubly exponential time

**Theorem (De Crescenzo, La Torre and Velner).** Whether some modular strategy of player 0 is winning in a [visibly pushdown modular game](visibly-pushdown-modular-game-problem.md) whose winning condition is a nondeterministic Büchi [visibly pushdown automaton](../../../automata-and-formal-languages/context-free-closure-pumping-and-extensions/visibly-pushdown-languages/buchi-and-co-buchi-visibly-pushdown-automata.md) can be decided in doubly exponential time, and so can the same question for nondeterministic co-Büchi visibly pushdown automata: for each of the two problems some deterministic algorithm decides it within $2^{2^{p(n)}}$ steps on inputs of size $n$, for some polynomial $p$.

## Remarks

The source's claims beyond the statement above. When the winning conditions are CaRet or NWTL formulas, the problem is complete for doubly exponential time (Theorem 5, Section 5, p. 267), and hardness for doubly exponential time already holds for conjunctions of disjunctions of path formulas of bounded size, a fragment of LTL (Lemma 6, Section 5, p. 268).

## Depends on

- [Visibly pushdown modular games](visibly-pushdown-modular-game-problem.md)
- [Büchi and co-Büchi visibly pushdown automata](../../../automata-and-formal-languages/context-free-closure-pumping-and-extensions/visibly-pushdown-languages/buchi-and-co-buchi-visibly-pushdown-automata.md)

## Proof depends on

- [Nondeterministic Büchi visibly pushdown automata can be complemented with an exponential blow-up](../../../automata-and-formal-languages/context-free-closure-pumping-and-extensions/visibly-pushdown-languages/exponential-complementation-of-buchi-vpa.md): the complement of the winning condition.
- [Modular games with universal visibly pushdown winning conditions are EXPTIME-complete](universal-vpa-modular-games-exptime-complete.md): the game with the resulting universal co-Büchi automaton.

## Expansion

This page becomes ready once:

- A nondeterministic Büchi visibly pushdown automaton, read as a universal co-Büchi automaton with the same components, accepts exactly the words the nondeterministic automaton rejects, including the words on which it has no run (proof prerequisite; not yet stated)
- A nondeterministic co-Büchi visibly pushdown automaton can be complemented by a nondeterministic Büchi visibly pushdown automaton of exponential size (proof prerequisite; not yet stated)
- An exponential-time algorithm run on inputs of exponential size takes doubly exponential time (proof prerequisite; not yet stated)

## Sources

- I. De Crescenzo, S. La Torre and Y. Velner, *Visibly pushdown modular games*, in *GandALF 2014*, Electronic Proceedings in Theoretical Computer Science 161, pp. 260–274, 2014, doi:10.4204/EPTCS.161.22, read as arXiv:1408.5969v1, the proceedings version, <https://arxiv.org/abs/1408.5969v1>: Section 4 (Theorem 4 and the construction before it, p. 267) and Section 5 (Theorem 5 and Lemma 6, pp. 267–268).
