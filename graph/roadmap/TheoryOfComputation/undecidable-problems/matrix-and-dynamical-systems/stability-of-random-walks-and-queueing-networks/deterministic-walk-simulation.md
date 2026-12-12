# Simulating two counters by a deterministic orthant walk

Let a two-counter machine have control states $s_0,\ldots,s_{m-1}$, with $m\ge1$. Assign $s_0$ the zero vector $v_0$ in $\mathbb N^{m-1}$ and assign $s_i$ the $i$th unit vector $v_i$ for $1\le i<m$. Encode a configuration by

$$
E(s_i,z_1,z_2)=(v_i,z_1,z_2)\in\mathbb N^{m+1}.
$$

Gamarnik constructs a deterministic constrained homogeneous random walk in dimension $m+1$ from the machine's finite update table. Whenever the table takes a configuration $c$ to $c'$, the walk takes $E(c)$ to $E(c')$ in one step. In the stability construction the initial and halting configurations are both $(s_0,0,0)$, encoded by the origin; halting is a positive return to this configuration. The one-step simulation concerns walks **started at an encoded configuration**.

For example, on a move from $s_i$ to a distinct $s_j$ with $i,j>0$ that increments the first counter, the walk subtracts one from control coordinate $i$, adds one to control coordinate $j$, and adds one to coordinate $m$. The second counter and every other coordinate stay unchanged.

## Depends on

- [Two-counter machines with a zero-test table](two-counter-zero-test-table.md)
- [Constrained homogeneous random walks in the orthant](constrained-homogeneous-random-walks.md)

## Proof depends on

None.

## Sources

- D. Gamarnik, “On the undecidability of computing stationary distributions and large deviation rates for constrained random walks,” *Mathematics of Operations Research* 32 (2007), 257–265, [doi:10.1287/moor.1060.0247](https://doi.org/10.1287/moor.1060.0247). [arXiv:math/0204268v1](https://arxiv.org/abs/math/0204268v1), §4 (machine updates and Theorem 1, the restricted halting problem) and §5, pp. 8–10 (return to the common initial and halting configuration, followed by the encoding and its increment example in the proof of Theorem 2), **before** the two auxiliary coordinates are added. The author identifies this as the construction used for stability in the [2002 paper](https://doi.org/10.1287/moor.27.2.272.321).
