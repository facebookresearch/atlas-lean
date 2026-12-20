# Guarded reachability is equivalent to a careful synthesis solution

Let $\Gamma$ be a guarded two-counter automaton with initial location $l_0$, let $t$ be a target location, and form its two-resource game $G_{\Gamma,t}$. There is a finite run of $\Gamma$ from $(l_0,(0,0))$ to $(t,(0,0))$ if and only if $G_{\Gamma,t}$ has a careful cooperative rational synthesis solution. The synthesis side uses the paper's assumption that every profile, including each unilateral deviation, has a unique infinite outcome. In this game the global specification is Player 1's reachability objective.

## Proof sketch

Given such a run, Player 1 chooses its transitions and Player 2 follows each transition gadget without a challenge. At the target check Player 2 goes to $W_1$, where the play stays. The lower bounds ensure that subtracting them is safe, and the subsequent edge restores them and applies the prescribed update. The play thus keeps both resources nonnegative. Player 1 already wins. Along the play a challenge to a finite upper bound would subtract more of that resource than is available; at the target both resources are zero. No deviation that wins for Player 2 keeps both resources nonnegative.

Conversely, the outcome of a solution reaches $W_1$, so Player 2 loses. At any upper-bound check on the way, exceeding a finite bound would let Player 2 reach a winning sink without making a resource negative. At the target check, a positive value in either coordinate would give Player 2 such a deviation as well. Therefore the upper bounds hold and both values at the target check are zero. Safety of the outcome through the lower-bound checks enforces the lower bounds. Projecting the path up to that target visit onto automaton locations gives the required run.

## Depends on

- [Zero-to-zero reachability in a guarded two-counter automaton](guarded-two-counter-reachability.md)
- [The two-resource game of a guarded counter automaton](two-resource-guard-game.md)
- [Careful cooperative rational synthesis with common resources](careful-cooperative-rational-synthesis-with-comm.md)

## Proof depends on

- [Infinite outcomes for deviations in the guarded reachability reduction](infinite-outcomes-for-guard-game-deviations.md)

## Sources

- R. Condurache, C. Dima, M. Jitaru, Y. Oualhadj and N. Troquard, “Careful Autonomous Agents in Environments With Multiple Common Resources,” *EPTCS* 362 (AREA 2022), pp. 3–14, [doi:10.4204/EPTCS.362.3](https://doi.org/10.4204/EPTCS.362.3); [arXiv:2207.09707v1](https://arxiv.org/abs/2207.09707v1), §3.2, Figures 2–3 and Proposition 4, pp. 9–10 (both directions of the proof).
