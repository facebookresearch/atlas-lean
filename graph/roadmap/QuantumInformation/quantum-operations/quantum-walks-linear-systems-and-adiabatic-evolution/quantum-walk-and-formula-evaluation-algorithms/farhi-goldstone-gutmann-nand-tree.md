# Farhi–Goldstone–Gutmann: quantum evaluation of the NAND tree in time $O(\sqrt{N})$

A continuous-time quantum walk on a balanced binary NAND tree with an attached line, scattered by a wave packet, evaluates the formula with bounded error in time of order the square root of the number of leaves, beating every classical randomized algorithm.

**Theorem (Farhi–Goldstone–Gutmann, 2008).** Let $N = 2^n$ and let $f : \{0,1\}^N \to \{0,1\}$ be the balanced binary NAND formula of depth $n$, whose input $x$ is accessed through a Hamiltonian oracle that attaches the leaves with $x_i = 1$ to the tree. There is an algorithm in the continuous-time (Hamiltonian oracle) model that evaluates $f(x)$ with error probability at most a constant less than $1/2$ in time $O(\sqrt{N})$: a wave packet sent along a semi-infinite line attached to the root is transmitted with substantial probability if $f(x) = 0$ and reflected with substantial probability if $f(x) = 1$. By contrast, the classical randomized query complexity of this formula is $\Theta(N^{0.7537\ldots})$.

## Expansion

The tree's adjacency Hamiltonian is analysed through the energy-dependent ratio of amplitudes at a node and its parent; at energies near zero, a recursion over the levels shows that this ratio is close to $0$ or $\infty$ according to the NAND value of the subtree, with errors controlled up to depth $n$ for energies $|E| = O(N^{-1/2})$. Scattering theory on the attached line then translates the value at the root into transmission or reflection of a wave packet of duration $O(\sqrt{N})$. The classical bound is the Saks–Wigderson and Santha result on randomized evaluation of balanced game trees.

Key unstated prerequisites needed before this node is ready for formalization:

- Continuous-time quantum walks with a Hamiltonian oracle and scattering of wave packets on a semi-infinite line.
- The zero-energy recursion for NAND trees and its error propagation.
- Randomized query complexity of balanced binary NAND trees (Saks–Wigderson, Santha).

## Depends on

- [Finite-dimensional Hamiltonian simulation problem and query models](../../hamiltonian-simulation-and-product-formulas/hamiltonian-simulation-problem.md)

## Proof depends on

- [Finite-dimensional Hamiltonian simulation problem and query models](../../hamiltonian-simulation-and-product-formulas/hamiltonian-simulation-problem.md)

## Sources

- E. Farhi, J. Goldstone and S. Gutmann, “A quantum algorithm for the Hamiltonian NAND tree”, *Theory of Computing* 4(1) (2008), 169–190, [doi:10.4086/toc.2008.v004a008](https://doi.org/10.4086/toc.2008.v004a008) (main result, stated in Section 1).
