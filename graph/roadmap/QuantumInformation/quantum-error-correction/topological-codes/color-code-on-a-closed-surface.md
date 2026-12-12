# Color code on a closed surface

The color code is a stabilizer code built from a trivalent, three-colourable lattice on a closed surface. It puts one qubit on each vertex and two checks on each plaquette. This page defines the code and asks whether its checks commute, how many qubits it encodes and how heavy its checks are.

Take a lattice cellulating a connected, closed, orientable surface such that three edges meet at every vertex and the faces (plaquettes) can be coloured with three colours so that adjacent faces have different colours. Put a qubit on each vertex. Write $X_i$ and $Z_i$ for the Pauli operators $X$ and $Z$ acting on the qubit at vertex $i$ and as the identity on every other qubit. The *color code* is the stabilizer code whose stabilizer is generated, for every plaquette $p$, by $B_p^X = \prod_{i \in p} X_i$ and $B_p^Z = \prod_{i \in p} Z_i$, the products over the vertices of $p$. The Euler characteristic of the surface is $\chi = f + v - e$, where $f$, $v$ and $e$ are the numbers of faces, vertices and edges of any lattice cellulating it. The weight of a generator is the number of qubits on which it acts nontrivially.

**Theorem.** The generators commute because two plaquettes share an even number of vertices, and the code encodes $k = 4 - 2\chi$ qubits, where $\chi$ is the Euler characteristic of the surface, so $k$ depends only on the surface. Each generator acts on the qubits of one plaquette, so its weight is the size of that plaquette. The weights are uniformly bounded for families of lattices with bounded face size. Trivalence alone does not bound them: a prism over an even $m$-gon is trivalent and face-three-colourable, and its base checks have weight $m$.

## Depends on

- [The Pauli group on $n$ qubits](../stabilizer-formalism/pauli-group-on-n-qubits.md)
- [$[[n, k, d]]$ quantum code](../distance-of-a-quantum-code/n-k-d-quantum-code.md)
- [Stabilizer groups and stabilizer states](../../../TheoryOfComputation/randomized-and-quantum-complexity/bounded-error-quantum-polynomial-time-bqp/stabilizer-groups-and-stabilizer-states.md)

## Proof depends on

- [Dimension of a stabilizer code](../stabilizer-codes/finrank-stabilizer-code.md): the number of encoded qubits

## Sources

- H. Bombin and M. A. Martin-Delgado, *Topological quantum distillation*, Phys. Rev. Lett. 97 (2006), 180501, arXiv:quant-ph/0605138, construction of color codes on closed surfaces, equations (1)–(3) and Figure 1.
