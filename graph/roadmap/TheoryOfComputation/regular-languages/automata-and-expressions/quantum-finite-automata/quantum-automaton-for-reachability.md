# Quantum automata for reachability

A *quantum automaton* for reachability has a finite-dimensional complex Hilbert
space $\mathcal H$, a finite set $\mathrm{Act}$ of actions, a unitary operator
$U_a$ on $\mathcal H$ for each $a \in \mathrm{Act}$, and a subspace
$\mathcal H_{\mathrm{ini}}$ of initial states. In a fixed orthonormal basis,
the automaton's finite input consists of the dimension, the action matrices,
and the matrix of the orthogonal projection onto $\mathcal H_{\mathrm{ini}}$.
All matrix entries have rational real and imaginary parts.

A path starts at any unit vector $\psi_0$ in $\mathcal H_{\mathrm{ini}}$ and
follows any infinite action sequence $a_0,a_1,\ldots$, with
$\psi_{n+1}=U_{a_n}\psi_n$ for every $n\ge 0$. Unitarity preserves the norm.
An empty action set or a zero initial subspace gives no paths. There are no
measurements along a path.

## Depends on

- [Unitary matrices](../../../../LinearAlgebra/not-yet-classified/unitary-between/is-unitary-between.md)
- [Orthogonal projection](../../../../QuantumInformation/quantum-foundations/gleason-s-theorem/is-orth-proj.md)

## Proof depends on

None.

## Sources

- Y. Li and M. Ying, “(Un)decidable Problems about Reachability of Quantum
  Systems,” CONCUR 2014, pp. 482–496,
  [doi:10.1007/978-3-662-44584-6_33](https://doi.org/10.1007/978-3-662-44584-6_33);
  [arXiv:1401.6249v1](https://arxiv.org/abs/1401.6249v1), §§2.1–2.2
  (Definition 2.1 and paths) and §2.4 (rational input convention).
