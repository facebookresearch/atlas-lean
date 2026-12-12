# Mahajan–Vinay: a combinatorial characterization of the determinant

Mahajan and Vinay expressed the determinant as a signed sum over clow sequences, giving a division-free algorithm with order $n^4$ ring operations over any commutative ring and placing the integer determinant in GapL.

**Theorem (Mahajan–Vinay, 1997).** Let $R$ be a commutative ring and $A \in R^{n \times n}$. A clow (closed ordered walk) is a closed walk $i_0 \to i_1 \to \cdots \to i_k = i_0$ of length $k \ge 1$ in the complete directed graph on $[n]$ (loops allowed) whose head $i_0$ is strictly smaller than every other vertex $i_1, \dots, i_{k-1}$ of the walk; in particular the head occurs only at the start and at the closing step. A clow sequence is a sequence of clows with strictly increasing heads whose lengths sum to $n$. The weight $\mathrm{wt}(W)$ of a clow sequence $W$ is the product of the entries $a_{uv}$ over its edges (with multiplicity), and its sign is $(-1)^{n + c(W)}$, where $c(W)$ is the number of clows. Then

$$
\det A = \sum_{W} (-1)^{n + c(W)}\, \mathrm{wt}(W),
$$

the sum over all clow sequences. (For $A = I_2$ the only clow sequence of nonzero weight is the pair of loops at $1$ and at $2$, of sign $+1$; a closed walk $1 \to 1 \to 1$ is not a clow because its head repeats.) Consequently $\det A$ is computable with $O(n^4)$ additions and multiplications in $R$ and no divisions, by an algebraic branching program with $O(n^3)$ nodes and $O(n^4)$ edges, and for integer matrices whose entries are given in binary the determinant is a $\mathrm{GapL}$ function.

## Expansion

Permutations correspond to clow sequences whose clows are disjoint simple cycles. Mahajan and Vinay construct a sign-reversing, weight-preserving involution on the clow sequences that are not cycle covers: locate the first point, in their traversal order, at which a vertex repeats within a clow or a clow meets a later one, and either split the clow into two clows at the repeated vertex or merge two clows; the head condition guarantees that the resulting sequence is again a clow sequence with strictly increasing heads, the operation changes $c(W)$ by one, and applying it twice returns the original sequence, so all non-permutation terms cancel. The sum over clow sequences is computed by a layered dynamic program whose states record the current head, current vertex, number of edges used and the parity of the number of clows, giving an algebraic branching program with $O(n^3)$ nodes and $O(n^4)$ edges.

For the GapL corollary, the integer weighted DAG is turned into an unweighted one that a nondeterministic logspace machine can traverse. An edge of weight $a = \pm \sum_{j} b_j 2^j$ (binary, polynomially many bits) is replaced by a gadget in which the machine guesses a position $j$ with $b_j = 1$ and then makes $j$ binary guesses, producing exactly $2^j$ paths, with the sign of $a$ recorded in the parity of a counter; the machine reads the bits of $a_{uv}$ from the input as needed. The number of accepting minus rejecting paths then equals $\det A$, so the determinant is a difference of two $\#\mathrm{L}$ functions.

Key unstated prerequisites needed before this node is ready for formalization:

- Clow sequences with the head condition and the sign-reversing involution cancelling non-cycle-cover terms.
- Algebraic branching programs and layered dynamic programming.
- $\mathrm{GapL}$ as differences of counts of accepting paths of logspace machines, and the path gadgets for binary integer weights.

## Depends on

None.

## Proof depends on

- [Valiant's VP versus VNP conjecture](../valiant-s-vp-versus-vnp-conjecture.md)

## Sources

- M. Mahajan and V. Vinay, "Determinant: combinatorics, algorithms, and complexity", Chicago Journal of Theoretical Computer Science 1997, Article 5, [CJTCS 1997 Article 5](https://cjtcs.cs.uchicago.edu/articles/1997/5/contents.html) (§§2-4 and 2-5: clows with non-repeated heads, clow sequences and the cancelling involution; §§3-5 and 3-6: the weighted DAG with $O(n^3)$ vertices and $O(n^4)$ operations; the GapL characterization in the complexity section).
