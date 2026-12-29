# Threshold problems for blind mean-payoff games are undecidable

A *weighted game with imperfect information* $G = (Q, q_0, \Sigma, \Delta, w, \mathrm{Obs})$ has a finite set $Q$ of states, an initial state $q_0 \in Q$, a finite alphabet $\Sigma$ of actions, a transition relation $\Delta \subseteq Q \times \Sigma \times Q$ in which every state has at least one $\sigma$-successor for every action $\sigma$, integer weights $w : \Delta \to \mathbb Z$, and a partition $\mathrm{Obs}$ of $Q$ into observations; $G$ is *blind* when $\mathrm{Obs} = \{Q\}$, so that player 1 cannot tell any two states apart. In each round player 1 picks an action $\sigma$ and player 2 picks the next state among the $\sigma$-successors of the present one, starting from $q_0$, so a *play* is an infinite sequence $\pi = q_0 \sigma_0 q_1 \sigma_1 \cdots$ with $(q_i, \sigma_i, q_{i+1}) \in \Delta$ for all $i$. Its two mean-payoff values $\overline{\mathrm{MP}}(\pi)$ and $\underline{\mathrm{MP}}(\pi)$ are the values $\mathrm{LimSupAvg}$ and $\mathrm{LimInfAvg}$, as in [Eval](mean-payoff-value-of-a-real-sequence.md), of its weight sequence $w(q_0, \sigma_0, q_1), w(q_1, \sigma_1, q_2), \dots$.

In a blind game a strategy of player 1 that depends only on what player 1 observes amounts to an infinite word $\alpha \in \Sigma^\omega$, and the *outcomes* of $\alpha$ are the plays whose sequence of actions is $\alpha$.

**Theorem.** Let $\mathrm{MP}$ be either $\overline{\mathrm{MP}}$ or $\underline{\mathrm{MP}}$.

1. No [algorithm](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md) decides, given a blind game, whether some word $\alpha \in \Sigma^\omega$ has $\mathrm{MP}(\pi) > 0$ for every outcome $\pi$ of $\alpha$.
2. No algorithm decides, given a blind game, whether every word $\alpha \in \Sigma^\omega$ has $\sup_\pi \mathrm{MP}(\pi) \ge 0$, the supremum ranging over the outcomes $\pi$ of $\alpha$.

## Expansion

Part 1 is Theorem 4 of Degorre, Doyen, Gentilini, Raskin and Toruńczyk (p. 11). Part 2 is stated by Chatterjee, Doyen, Edelsbrunner, Henzinger and Rannou in the proof sketch of their Theorem 5, from the reduction of Degorre et al. (Appendix B, pp. 22–23); Degorre et al. state the duality between lim sup and lim inf (§2, p. 4).

Pages needed: weighted games with imperfect information and blind games; plays and observation-based strategies; deterministic two-counter machines and their run traces; the gadgets of Figures 2 to 5 (pp. 9–11) and the blind game built from a two-counter machine; the two directions of the reduction, with the positive lower bound on the values in the halting case (pp. 11–12); and the derivation of part 2.

## Remarks

The source's claims beyond the statement above. Degorre et al. also show that the problem is not co-r.e., that finite-memory strategies do not suffice to win mean-payoff games with imperfect information (Theorem 3), and that deciding whether a finite-memory winning strategy exists stays undecidable for blind games (Corollary 2). For the non-strict threshold $\overline{\mathrm{MP}} \ge 0$ they prove undecidability with two observations (Theorem 5) and leave the blind case and the case of $\underline{\mathrm{MP}}$ open (p. 12); for $\underline{\mathrm{MP}} \ge 0$ with partial observation see [mean-payoff games with partial observation](../../imperfect-information-and-multiplayer-games/partial-observation-games/mean-payoff-games-with-partial-observation.md). Degorre et al. note that blind games correspond to universality questions on nondeterministic automata (p. 2).

## Depends on

- [Eval](mean-payoff-value-of-a-real-sequence.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Two-counter machines are universal](../../../equivalence-of-models/counter-machines/two-counter-machines-are-universal.md)

## Sources

- A. Degorre, L. Doyen, R. Gentilini, J.-F. Raskin and S. Toruńczyk, *Energy and mean-payoff games with imperfect information*, in *Computer Science Logic (CSL 2010)*, Lecture Notes in Computer Science 6247, pp. 260–274, 2010, doi:10.1007/978-3-642-15205-4_22 (not read; unverified), read in the authors' version with appendices, whose page numbers are used: the introduction and its footnote on blind games (pp. 2–3); games, plays, strategies, objectives and the threshold problem (§2, pp. 3–5); the reduction for Theorem 2 with Figures 2 to 5 (§3.2, pp. 8–11); Theorems 3, 4 and 5 and Corollary 2 (§4, pp. 11–13). <https://www.mimuw.edu.pl/~szymtor/papers/energy.pdf>
- K. Chatterjee, L. Doyen, H. Edelsbrunner, T. A. Henzinger and P. Rannou, *Mean-payoff automaton expressions*, in *CONCUR 2010 – Concurrency Theory*, Lecture Notes in Computer Science 6269, pp. 269–283, 2010, doi:10.1007/978-3-642-15375-4_19 (not read; unverified), read as arXiv:1006.1492v1, whose page numbers are used: the proof sketch of Theorem 5 (Appendix B, pp. 22–23). <https://arxiv.org/abs/1006.1492v1>
