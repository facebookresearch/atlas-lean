# The carrier of the Nerode algebra is the image of tree evaluation

Let $A$ be a weighted tree automaton over a finite ranked alphabet $\Sigma$ with a nullary symbol
and a strong bimonoid $B$. Let $h_{V(A)}$ be the unique homomorphism from the ground $\Sigma$-trees
to its vector algebra. The carrier $Q_N$ of the Nerode algebra $N(A)$ is
$\operatorname{im}(h_{V(A)})$.

## Depends on

- [The Nerode algebra of a weighted tree automaton](nerode-algebra-of-a-weighted-tree-automaton.md)
- [Weighted tree automata over strong bimonoids](weighted-tree-automata-over-strong-bimonoids.md)

## Proof depends on

None.

## Expansion

Separate the universal-algebra step used in Proposition 6.1: Proposition 2.2 identifies the smallest
subalgebra of a $\Sigma$-algebra with the image of the ground-term homomorphism. Apply it to the
vector algebra of the automaton.

## Sources

- Z. Fülöp, D. Kószó and H. Vogler, [“Crisp-determinization of weighted tree automata over strong bimonoids”](https://doi.org/10.46298/dmtcs.5943), *Discrete Mathematics & Theoretical Computer Science* 23(1) (2021), §6.1, Proposition 6.1, p. 21.
