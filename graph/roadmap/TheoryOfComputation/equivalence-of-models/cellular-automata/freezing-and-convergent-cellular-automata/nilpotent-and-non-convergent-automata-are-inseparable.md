# Nilpotent and non-convergent cellular automata are recursively inseparable

Fix a dimension $d\ge 1$. No decidable set of finite descriptions of cellular automata on $\mathbb Z^d$ contains every nilpotent automaton and excludes every non-convergent one. Here *nilpotent* means that some positive iterate of the global map is constant; *convergent* means that the orbit of every configuration converges in the product topology.

The proof starts with a one-dimensional radius-one automaton $F$ with a spreading state $s$. Its new automaton $F_1$ simulates $F$ on one component and flips a bit at each step, except that a neighborhood containing $s$ outputs $(s,0)$. If $F$ is nilpotent, $F_1$ is nilpotent. Otherwise an orbit avoiding $s$ makes the bit keep changing, so $F_1$ is not convergent.

## Depends on

- [Cellular automata on $\mathbb Z^d$](../cellular-automata-on-z-d.md)
- [Convergent cellular automata](convergent-cellular-automata.md)
- [Recursive inseparability](../../../../Logic/model-theory/undecidable-theories/recursively-inseparable.md)

## Proof depends on

- [Nilpotency is undecidable for radius-one cellular automata with a spreading state](nilpotency-with-a-spreading-state.md)
- [Nilpotency and the occurrence of a spreading state](nilpotency-and-occurrence-of-a-spreading-state.md)

## Sources

- Nicolas Ollinger and Guillaume Theyssier, [“Freezing, Bounded-Change and Convergent Cellular Automata”](https://doi.org/10.46298/dmtcs.5734), *DMTCS* 24(1) (2022), [arXiv:1908.06751v4](https://arxiv.org/abs/1908.06751v4), Theorem 1, first item, and its proof (construction of $F_1$), p. 9.
