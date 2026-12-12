# The shrinking-zone simulation

Example 7 of Ollinger and Theyssier constructs a radius-one cellular automaton $\mathcal Z_F$ from a one-dimensional radius-one automaton $F$. A working zone in a valid configuration has at most one head. On a left-to-right sweep the head updates the two data layers to simulate a step of $F$; each bounce shortens the zone by one cell. Lemma 1 states that $\mathcal Z_F$ is convergent but not bounded-change.

## Expansion

Separate the local rule of Example 7 from the simulation assertions of Lemma 1: the configurations $\lambda_{n,c,c'}$ initializing a zone of width $2n+1$ for $n>0$ with data layers from configurations $c,c'$ of $F$, the simulated layers after successive sweeps, and the data states seen between sweeps. The proof of Theorem 1 modifies this simulator; the unmodified $\mathcal Z_F$ is the one in Lemma 1.

## Depends on

- [Cellular automata on $\mathbb Z^d$](../cellular-automata-on-z-d.md)
- [Convergent cellular automata](convergent-cellular-automata.md)
- [Bounded-change cellular automata](bounded-change-cellular-automata.md)

## Proof depends on

None.

## Sources

- Nicolas Ollinger and Guillaume Theyssier, [“Freezing, Bounded-Change and Convergent Cellular Automata”](https://doi.org/10.46298/dmtcs.5734), *DMTCS* 24(1) (2022), [arXiv:1908.06751v4](https://arxiv.org/abs/1908.06751v4), Example 7, the definition of $\lambda_{n,c,c'}$, and Lemma 1 with its proof, pp. 7–9.
