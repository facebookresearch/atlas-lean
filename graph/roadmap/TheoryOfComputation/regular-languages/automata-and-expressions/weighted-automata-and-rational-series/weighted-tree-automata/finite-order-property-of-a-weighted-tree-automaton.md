# The finite order property of a weighted tree automaton

Let $A=(Q,\delta,F)$ be a weighted tree automaton over a finite ranked alphabet with a nullary
symbol and a strong bimonoid $(B,\oplus,\otimes,0,1)$. Write $H_A$ for the smallest subset of $B$
containing all transition weights $\bigcup_{k\ge0}\operatorname{im}(\delta_k)$ and closed under
$\otimes$. The automaton has the *finite order property* when both conditions hold:

1. $H_A$ is finite.
2. For each $h\in H_A$ and $q\in Q$, the element $b=h\otimes F(q)$ has finite additive order:
   $\{nb:n\in\mathbb N\}$ is finite, where $nb$ is the $n$-fold sum under $\oplus$ and $0b=0$.

## Depends on

- [Weighted tree automata over strong bimonoids](weighted-tree-automata-over-strong-bimonoids.md)

## Proof depends on

None.

## Sources

- Z. Fülöp, D. Kószó and H. Vogler, [“Crisp-determinization of weighted tree automata over strong bimonoids”](https://doi.org/10.46298/dmtcs.5943), *Discrete Mathematics & Theoretical Computer Science* 23(1) (2021), §2.3 (generated subsets and finite additive order), §3.1 and §7.1 (finite order property).
