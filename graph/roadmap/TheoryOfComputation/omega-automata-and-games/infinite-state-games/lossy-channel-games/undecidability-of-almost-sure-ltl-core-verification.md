# Undecidability of almost-sure LTL core verification

Let $G$ be a concurrent stochastic lossy channel game and $\Gamma$ a property to test from its initial location with the channel empty. Suppose each player's objective and $\Gamma$ are almost-sure LTL properties: under a profile, the specified temporal formula over regular sets of states must hold with probability one. The core consists of the profiles that admit no beneficial deviation by a nonempty coalition.

Neither of the following decision problems on input $(G,\Gamma)$ is decidable:

- **E-Core:** Is there a profile in the core under which $\Gamma$ holds?
- **A-Core:** Does $\Gamma$ hold under every profile in the core?

## Proof sketch

Stan, Najib, Lin and Abdulla take a game with a single player and give that player the objective

$$
\Phi=\mathsf{AS}(\mathbf G\mathbf F R_1\;\wedge\;\mathbf F\mathbf G R_2).
$$

Here $R_1$ must be visited infinitely often and the run must eventually stay in $R_2$. They set $\Gamma=\Phi$ and ask E-Core: the question is then whether the player has a strategy achieving $\Phi$. The one-player lower bound they invoke is Lemma 5.12 of Baier, Bertrand and Schnoebelen, with $R_1$ testing membership of the control location in $B$ and $R_2$ testing membership in $A$.

## Depends on

- [The core of a concurrent stochastic lossy channel game](core-of-a-lossy-channel-game.md)
- [Almost-sure temporal objectives in lossy channel games](almost-sure-temporal-objective.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Undecidability of almost-sure recurrence with persistence for lossy channel schedulers](almost-sure-recurrence-and-persistence.md)

## Sources

- D. Stan, M. Najib, A. W. Lin and P. A. Abdulla, [*Concurrent Stochastic Lossy Channel Games*](https://doi.org/10.4230/LIPIcs.CSL.2024.46), CSL 2024, §4, Proposition 17 and the paragraph immediately before it, p. 46:10; see also [arXiv:2311.17037v1](https://arxiv.org/abs/2311.17037v1), §4, Proposition 17.
- C. Baier, N. Bertrand and P. Schnoebelen, [*Verifying nondeterministic probabilistic channel systems against ω-regular linear-time properties*](https://doi.org/10.1145/1297658.1297663), ACM Transactions on Computational Logic 9(1), article 5 (2007), Lemma 5.12; [authors' version](https://arxiv.org/abs/cs/0511023v3), §5.3.2.
