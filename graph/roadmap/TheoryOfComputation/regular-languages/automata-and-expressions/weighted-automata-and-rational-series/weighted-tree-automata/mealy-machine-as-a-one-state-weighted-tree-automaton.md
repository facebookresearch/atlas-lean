# The one-state weighted tree automaton of a Mealy machine

Let $M=(Q,\Delta,\tau,\nu)$ be a Mealy machine: $Q$ and $\Delta$ are finite nonempty sets,
$\tau:Q\times\Delta\to Q$ is the transition function and $\nu:Q\times\Delta\to\Delta$ is the output
function. For each $q\in Q$, extend the word map $\nu_q:\Delta^*\to\Delta^*$ induced by starting in
state $q$ to $\nu'_q$ by fixing $\infty$.

The ranked alphabet $\Sigma_M$ has one new nullary symbol $e$ and one unary symbol for each
$q\in Q$, and no other symbols. The bottom-up deterministic automaton $A_M$ has the single state $*$
and weights in the prefix-function strong bimonoid on $\Delta^*\cup\{\infty\}$. Its transition at
$e$ has weight $\mathrm{id}$; the transition from $*$ to $*$ at $q$ has weight $\nu'_q$. Its root
weight at $*$ is $\mathrm{id}$.

## Depends on

- [Automaton semigroups and monoids](../../../../../GroupTheory/semigroups-and-monoids/automaton-semigroups/automaton-semigroups.md)
- [The prefix-function strong bimonoid](prefix-function-strong-bimonoid.md)
- [Weighted tree automata over strong bimonoids](weighted-tree-automata-over-strong-bimonoids.md)

## Proof depends on

None.

## Sources

- Z. Fülöp, D. Kószó and H. Vogler, [“Crisp-determinization of weighted tree automata over strong bimonoids”](https://doi.org/10.46298/dmtcs.5943), *Discrete Mathematics & Theoretical Computer Science* 23(1) (2021), §8.1, pp. 36–37 (the construction of $A_M$).
