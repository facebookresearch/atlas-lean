# The finite-trace lower bound in the delay-word model

The input problem for the HDTA reduction is inclusion of the delay languages of two ordinary timed automata. Amrane et al. retain a final delay, even on words with no actions. Ouaknine and Worrell use finite timed traces consisting of pairs $(t,a)$: a nonnegative delay $t$ followed by an event $a$. Such traces may be empty and do not record a delay after their last event.

For finite traces, Ouaknine and Worrell prove an undecidability lower bound for universality; they take the left automaton to accept all traces to obtain the corresponding inclusion problem. An expansion should connect this lower bound to inclusion of delay languages for effectively presented automata. It should specify the acceptance and guard conventions on both sides and account for trailing delays and traces without events.

## Depends on

- [Delay language of a timed automaton](delay-language-of-a-timed-automaton.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

None.

## Sources

- A. Amrane, H. Bazille, E. Clement, U. Fahrenberg and P. Schlehuber-Caissier, [“Higher-Dimensional Timed Automata for Real-Time Concurrency”](https://doi.org/10.1007/978-3-032-16855-9_4), in *Design and Verification of Cyber-Physical Systems: From Theory to Applications*, LNCS 16060, pp. 66–100 (2026); [arXiv:2401.17444v4](https://arxiv.org/abs/2401.17444v4), §2, Definitions 1–5 and the discussion preceding Lemma 7, and §8, the reduction just before Corollary 56.
- J. Ouaknine and J. Worrell, [“On the Language Inclusion Problem for Timed Automata: Closing a Decidability Gap”](https://www.cs.ox.ac.uk/james.worrell/univ.pdf), LICS 2004, §§1, 3 and 5 (finite timed traces, acceptance and the universality lower bound in Theorem 21).
- R. Alur and D. L. Dill, [“A Theory of Timed Automata”](https://www.cis.upenn.edu/~alur/TCS94.pdf), *Theoretical Computer Science* 126 (1994), 183–235, §§3 and 5 (the infinite-word setting).
