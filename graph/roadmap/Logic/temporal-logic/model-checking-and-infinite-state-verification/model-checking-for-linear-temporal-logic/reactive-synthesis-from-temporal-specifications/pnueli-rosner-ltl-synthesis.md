# Pnueli–Rosner: LTL reactive synthesis is 2EXPTIME-complete

Deciding whether a linear temporal logic specification over input and output propositions can be implemented by a reactive module is complete for doubly exponential time, and a finite-state implementation exists whenever any implementation does.

**Theorem (Pnueli and Rosner, 1989).** Let $I$ and $O$ be disjoint finite sets of input and output propositions and $\varphi$ an LTL formula over $I \cup O$. The specification $\varphi$ is realizable if there is a strategy $f : (2^I)^+ \to 2^O$ such that for every infinite input sequence $i_0 i_1 \cdots$ the interleaved word $(i_0 \cup f(i_0)) (i_1 \cup f(i_0 i_1)) \cdots$ satisfies $\varphi$. Realizability of $\varphi$ is decidable in time $2^{2^{O(|\varphi|)}}$, and whenever $\varphi$ is realizable it is realized by a finite-state transducer with at most $2^{2^{O(|\varphi|)}}$ states. The realizability problem is $\mathrm{2EXPTIME}$-hard, hence $\mathrm{2EXPTIME}$-complete.

## Expansion

The formula is translated into a nondeterministic Büchi automaton with $2^{O(|\varphi|)}$ states, determinized into a Rabin automaton with doubly exponentially many states and exponentially many pairs, and viewed as a Rabin tree automaton over the computation trees of strategies; realizability is its nonemptiness, decided in time $(m k)^{O(k)}$ for $m$ states and $k$ pairs, which is again doubly exponential here, and regular witnesses give finite-state transducers. The lower bound, from Rosner's thesis, encodes alternating exponential-space machines.

Key unstated prerequisites needed before this node is ready for formalization:

- Strategies as $2^I$-branching computation trees and the tree automaton of a realizable specification
- Safra determinization of Büchi automata and emptiness of Rabin tree automata

## Depends on

None.

## Proof depends on

- [Vardi–Wolper translation with an exponential state bound](../exists-buchi-card-le.md)
- [Safra–Piterman determinization of Büchi automata: state bound](../../../../../TheoryOfComputation/omega-automata-and-games/parity-automata/safra-piterman-determinization-of-b-chi-automata/safra-piterman-wanted.md)

## Sources

- A. Pnueli and R. Rosner, "On the synthesis of a reactive module", in *Proceedings of the 16th ACM Symposium on Principles of Programming Languages* (1989), 179–190, [doi:10.1145/75277.75293](https://doi.org/10.1145/75277.75293) (main theorems).
