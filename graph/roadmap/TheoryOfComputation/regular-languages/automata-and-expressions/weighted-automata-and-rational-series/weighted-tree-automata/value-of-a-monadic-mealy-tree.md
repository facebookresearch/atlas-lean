# Value of a monadic tree in the Mealy simulation

For a Mealy machine $M$ and its one-state weighted tree automaton $A_M$, let $r_M$ be the initial
algebra semantics of $A_M$ and $h$ the evaluation into its vector algebra. Identify a one-component
vector with its component at $*$. For $k\ge 0$ and states $q_1,\ldots,q_k$ of $M$, the tree
$t=q_1(\cdots q_k(e)\cdots)$ satisfies

$$
r_M(t)=h(t)_*=\nu'_{q_k}\circ\cdots\circ\nu'_{q_1}.
$$

Here $\nu'_q$ is the word map of state $q$ extended to fix $\infty$. For $k=0$ the tree is $e$ and
the composite is the identity.

## Depends on

- [The one-state weighted tree automaton of a Mealy machine](mealy-machine-as-a-one-state-weighted-tree-automaton.md)
- [Weighted tree automata over strong bimonoids](weighted-tree-automata-over-strong-bimonoids.md)

## Proof depends on

None.

## Sources

- Z. Fülöp, D. Kószó and H. Vogler, [“Crisp-determinization of weighted tree automata over strong bimonoids”](https://doi.org/10.46298/dmtcs.5943), *Discrete Mathematics & Theoretical Computer Science* 23(1) (2021), §8.1, proof of Lemma 8.2, equation (12), p. 38.
