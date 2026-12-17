# The snake-following machine has finite order exactly when no snake exists

Given a two-arrow snake tiling instance $(T,\ell,r)$ with blank symbol $\epsilon$, use tape alphabet $T\cup\{\epsilon\}$ on $\mathbb{Z}^2$ and two distinct states $L$ and $R$. Define a read-only rule $f$ that fixes every configuration whose head scans a blank. At a tile $t$, the rule inspects the neighbor in direction $\ell(t)$ in state $L$ and in direction $r(t)$ in state $R$. It moves to that neighbor without changing state if the neighbor is occupied, the facing colors agree, and the neighbor's right arrow in state $L$ or left arrow in state $R$ points back to the head's current cell. If any of these tests fails, the head stays put and the state switches. The resulting map $T_f$ is reversible, and it has finite order, meaning $T_f^N=\mathrm{id}$ for some integer $N\ge 1$, if and only if the instance admits no snake.

## Depends on

- [Finite State Machines](../groups-of-reversible-turing-machines/reversible-finite-state-automata.md): with sites $\mathbb Z^2$, the reversible finite-state automata defined there are the reversible read-only machines used here.
- [Two-arrow snake tiling](two-arrow-snake-tiling.md)

## Proof depends on

None.

## Sources

- S. Barbieri, J. Kari and V. Salo, "The group of reversible Turing machines: subgroups, generators, and computability", Forum of Mathematics, Sigma 13 (2025), e176, doi:10.1017/fms.2025.10118; arXiv:2303.17270v1, Section 4.4, proof of Theorem 4.12, variable-alphabet case, p. 37.
