# Real-time Büchi blind-counter automata

Let $k \ge 1$ and let $\mathcal M = (K, \Sigma, \Delta, q_0, F)$ be a real-time Büchi $k$-counter automaton, with its configurations, runs and $\omega$-language $L(\mathcal M)$ as on the page of [real-time Büchi one-counter automata](../omega-languages-of-one-counter-automata/real-time-buchi-one-counter-automata.md). Its counters are *blind* if, whenever $\Delta$ contains a transition $(q, a, i_1, \dots, i_k, q', j_1, \dots, j_k)$ with $i_m = 0$ for some $m$, it also contains the transition obtained by setting $i_m = 1$ and leaving the other entries unchanged: the automaton cannot detect that a counter is empty. A *real-time Büchi $k$-blind-counter automaton* is a real-time Büchi $k$-counter automaton whose counters are blind.

## Remarks

The source's claims beyond the statement above. The source recalls, citing earlier work, that [Petri nets](../../../../ComputerScience/concurrent-systems-and-protocols/petri-nets/place-transition-petri-nets.md) can be read as automata with partially blind counters: the places split into bounded and unbounded ones, each unbounded place acts as a partially blind counter, the numbers of tokens on the bounded places give the state, the transitions form the finite control and their labels are the letters read (p. 245).

## Depends on

- [Real-time Büchi one-counter automata](../omega-languages-of-one-counter-automata/real-time-buchi-one-counter-automata.md)

## Proof depends on

None.

## Sources

- O. Finkel and M. Skrzypczak, *On the expressive power of non-deterministic and unambiguous Petri nets over infinite words*, Fundamenta Informaticae 183(3–4), 2021, pp. 243–291, doi:10.3233/FI-2021-2088; read as arXiv:2107.04025v2, <https://arxiv.org/abs/2107.04025v2>, which carries the journal page numbers used here: §2.1, blind counters (pp. 247–248), and §1, Petri nets as partially blind multicounter automata (p. 245).
