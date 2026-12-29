# Two-counter halting reduces to qualitative FinNE and PureFinNE

Let $M$ be a finite deterministic [two-register program](../../../equivalence-of-models/counter-machines/two-register-minsky-programs-and-reachability.md)
with a designated initial label. Both counters range over the natural numbers and start at zero. Each instruction either
increments one counter and jumps, or branches on one counter, leaving it unchanged on the zero branch and decrementing it
on the positive branch. The other counter is unchanged. The run halts at a label with no instruction, even if this is the
initial label, with no condition on the final counter values.

**Lemma.** There is a computable map taking each such $M$ to a finite initialised
[simple stochastic multiplayer game](stochastic-multiplayer-games-and-the-constrained.md) with $14$ players, rational
transition probabilities and a distinguished player $0$. The output game satisfies both conditions:

- If $M$ halts, some **pure finite-state** Nash equilibrium gives player $0$ winning probability $1$.
- If $M$ runs forever, **no finite-state** Nash equilibrium gives player $0$ winning probability $1$, even allowing
  randomized strategies.

For both FinNE and PureFinNE the reduction uses the qualitative payoff bounds $\vec{x}=(1,0,\ldots,0)$ and
$\vec{y}=(1,\ldots,1)$, with player $0$ first. FinNE allows players to randomize; PureFinNE requires each player to
choose a single successor at every history where that player moves. Neither problem fixes a bound on the size of the
finite memory. The Nash condition tests unilateral deviations by arbitrary strategies, including those with infinite memory.

## Remarks

The source's claims beyond the statement above. In the proof sketch of Theorem 4.14, Ummels and Wojtczak add a third
counter to the simulation of Theorem 4.9. Four additional players check that it increases by one at every simulated step.
The authors also replace the instruction gadget at labels with no outgoing transition and give the new instruction
$\mathrm{halt}$ its own counter gadget. On an infinite run, an equilibrium in which player $0$ wins almost surely must
track the computation and keep incrementing the third counter.

## Depends on

- [Two-register Minsky programs and finite-run reachability](../../../equivalence-of-models/counter-machines/two-register-minsky-programs-and-reachability.md)
- [Stochastic multiplayer games and the constrained Nash equilibrium problem](stochastic-multiplayer-games-and-the-constrained.md)

## Proof depends on

- [Constrained Nash equilibria in simple stochastic multiplayer games are not recursively enumerable](constrained-nash-equilibria-in-ssmgs-not-re.md) — the ten-player simulation used in the proof.

## Sources

- M. Ummels and D. Wojtczak, [The complexity of Nash equilibria in stochastic multiplayer games](https://arxiv.org/pdf/1109.4017), *Logical Methods in Computer Science* 7(3), article 20, 2011. Sections 2.2–2.3 and the opening of Sections 3 and 4 (game, strategies, Nash condition and qualitative bounds); Section 4.3 before Theorem 4.9 (machine and halting convention) and its proof (original simulation); Section 4.4, the paragraph before Theorem 4.14 and the proof sketch of Theorem 4.14 (common reduction and its two cases).
