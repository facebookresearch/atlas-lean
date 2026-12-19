# Stability is equivalent to the counter-update recurrence

Let a safe strategy profile in the ten-player two-counter simulation game give player $0$ winning probability one. Safety means that player $1$ chooses deterministically at each instruction choice reached with positive probability. Number the successive stage-entry histories from $n=0$, and let $\gamma_n$ be the instruction labeling stage $n$, with $\gamma_0=\mathrm{init}$. For $j\in\{1,2\}$, let $c_j^n$ be the probability of reaching the gray vertex **conditional on entering counter gadget $j$ after this stage-entry history**. The probability $1/4$ of entering the gadget is not a factor in $c_j^n$.

The profile is stable (each active $A$ monitor's conditional winning probability at its stage is $1/3$) if and only if the following rule holds for every $n\geq 0$ and both counters $j$:

- If $\gamma_{n+1}=\mathrm{inc}(j)$, then $c_j^{n+1}=c_j^n/2$.
- If $\gamma_{n+1}=\mathrm{dec}(j)$, then $c_j^{n+1}=2c_j^n$.
- If $\gamma_{n+1}=\mathrm{zero}(j)$, then $c_j^{n+1}=c_j^n=1$.
- If the instruction acts on the other counter, then $c_j^{n+1}=c_j^n$.

The initial gadgets have $c_1^0=c_2^0=1$.

## Depends on

- [The ten-player game for a two-counter machine](two-counter-simulation-game.md)
- [Stability of a safe profile](safe-profile-stability.md)

## Proof depends on

- [Two-stage payoff accounting in the counter gadgets](two-stage-monitor-payoff.md)

## Sources

- M. Ummels and D. Wojtczak, [“The complexity of Nash equilibria in stochastic multiplayer games”](https://arxiv.org/pdf/1109.4017v2#page=29), *Logical Methods in Computer Science* 7(3:20), 2011, §4.3, p. 29: definition of the gray-vertex probabilities and Lemma 4.10, equation (4.1).
