# Aaronson–Ambainis: quantum search of spatial regions

Aaronson and Ambainis showed that searching a $d$-dimensional grid of $N$ sites, with movement limited to neighbouring sites, takes $O(\sqrt{N})$ steps for $d \ge 3$ and $O(\sqrt{N}\log^2 N)$ for $d = 2$, and deduced an $O(\sqrt{n})$-qubit protocol for set disjointness.

**Theorem (Aaronson–Ambainis, 2005).** Consider a $d$-dimensional hypercubic grid of $N$ sites, each holding one bit, in which a quantum robot can query the bit at its current location and move to a neighbouring site in one time step (locality-respecting search). A marked site, if one exists, can be found with bounded error in $O(\sqrt{N})$ steps if $d \ge 3$, and in $O(\sqrt{N} \log^2 N)$ steps if $d = 2$. As a consequence, the set disjointness function on $n$ bits has a bounded-error quantum communication protocol using $O(\sqrt{n})$ qubits, matching Razborov's lower bound up to a constant factor.

## Expansion

The algorithm recursively divides the grid into subcubes, searching each with amplitude amplification while accounting for the travel time needed to move between subcubes; for $d \ge 3$ the travel cost is dominated by the query cost at every level of the recursion, giving $O(\sqrt{N})$, while in two dimensions a logarithmic factor remains. The communication protocol has Alice move a logical robot over a grid indexed by $[n]$, with each step needing $O(1)$ qubits of communication to evaluate $x_i \wedge y_i$, and uses the three-dimensional algorithm.

Key unstated prerequisites needed before this node is ready for formalization:

- Amplitude amplification with a known number of marked items and its recursive use.
- The locality-respecting query model on graphs.
- Simulating a spatial search by a two-party protocol with constant communication per step.

## Depends on

- [Amplitude amplification](../../../ComputerScience/quantum-algorithms/amplitude-amplification.md)

## Proof depends on

- [Amplitude amplification](../../../ComputerScience/quantum-algorithms/amplitude-amplification.md)

## Sources

- S. Aaronson and A. Ambainis, “Quantum search of spatial regions”, *Theory of Computing* 1(1) (2005), 47–79, [doi:10.4086/toc.2005.v001a004](https://doi.org/10.4086/toc.2005.v001a004) (main theorems, stated in Section 1).
