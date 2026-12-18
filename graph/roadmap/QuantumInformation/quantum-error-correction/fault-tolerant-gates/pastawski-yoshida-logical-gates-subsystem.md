# Pastawski–Yoshida: fault-tolerant logical gates in codes with large distance

Pastawski and Yoshida extended the Bravyi–König bound to subsystem codes: a dressed logical unitary spread over regions that can be cleaned of logical operators acts on the logical qubits by an element of the Clifford hierarchy, and for geometrically local subsystem codes with a loss threshold its level is at most the spatial dimension.

**Theorem (Pastawski–Yoshida, 2015).** Let $\mathcal{G}$ be the gauge group of a subsystem code on $n$ qubits (a subgroup of the Pauli group containing $iI$), with stabilizer group $\mathcal{S}$ its centre modulo phases, and code space $C = H_{\mathrm{logical}} \otimes H_{\mathrm{gauge}}$. Bare logical operators are the Pauli operators commuting with all of $\mathcal{G}$; dressed logical operators are those commuting with all of $\mathcal{S}$; one of them is non-trivial if it acts on $H_{\mathrm{logical}}$ other than as a scalar. A region $R$ of qubits is bare-cleanable if it supports no non-trivial dressed logical operator (equivalently, $R$ is correctable), and dressed-cleanable if it supports no non-trivial bare logical operator. A unitary $U$ is a dressed logical unitary if $U C = C$ and $U|_C = [U]_L \otimes [U]_G$ for unitaries $[U]_L$ on $H_{\mathrm{logical}}$ and $[U]_G$ on $H_{\mathrm{gauge}}$. Let $\mathcal{P}_0$ be the scalars and $\mathcal{P}_{m+1} = \{V : V P V^{\dagger} P^{\dagger} \in \mathcal{P}_m \text{ for every Pauli } P\}$ on the logical qubits.

1. (Transversal version.) Let $R_0, \dots, R_m$ be disjoint regions with $R_0$ bare-cleanable and $R_1, \dots, R_m$ dressed-cleanable. If a dressed logical unitary $U$ is supported on $R_0 \cup \dots \cup R_m$ and is a tensor product of unitaries supported on the $R_j$, then $[U]_L \in \mathcal{P}_m$.
2. (Locality-preserving version.) For qubits at the sites of a metric space, let $B(R, s)$ be the set of qubits within distance $s$ of $R$, and let the spread $s_U$ of $U$ be the least $s$ with $\operatorname{supp}(U A U^{\dagger}) \subseteq B(\operatorname{supp} A, s)$ for every operator $A$. If a dressed logical unitary $U$ is supported on the union of disjoint regions $R_0, \dots, R_m$, with $R_0$ bare-cleanable and $R_j^{+} = B(R_j, 2^{j-1} s_U)$ dressed-cleanable for $1 \le j \le m$, then $[U]_L \in \mathcal{P}_m$.
3. (Lattice families.) Consider a family of subsystem codes on $D$-dimensional lattices, $n \to \infty$, with gauge generators of diameter at most a constant $\xi$. If the code distance grows without bound, then for every constant-depth geometrically local circuit $U$ that is a dressed logical unitary, $[U]_L \in \mathcal{P}_{D+1}$ for all sufficiently large members of the family. If in addition the family has a loss threshold $p_\ell > 0$ (independent loss of each qubit with any probability $p < p_\ell$ leaves a correctable set with probability tending to $1$) and $d = \Omega(\log^{1 - 1/D} n)$, then $[U]_L \in \mathcal{P}_D$ for all sufficiently large members.

## Expansion

Part 1 is an induction on $m$. For $m = 0$, every bare logical Pauli operator can be cleaned off $R_0$, so it commutes with $U$ and $[U]_L$ is a scalar. For the inductive step, clean every dressed logical Pauli $P$ off the dressed-cleanable region $R_{m}$. Conjugation by a dressed logical unitary preserves bare logical operators, and the tensor-product structure of the logical action makes the group commutator $U P U^{\dagger} P^{\dagger}$ again a dressed logical unitary, supported on $R_0 \cup \dots \cup R_{m-1}$ and transversal there, so its logical action lies in $\mathcal{P}_{m-1}$ and $[U]_L \in \mathcal{P}_m$. Part 2 repeats the induction with the commutator supports enlarged by the spread at each level, which explains the widths $2^{j-1} s_U$. For part 3 without loss threshold, the union lemma for dressed-cleanable regions at distance at least $\xi$ and a fattened hypercubic tiling give $D + 1$ dressed-cleanable regions with $R_0 = \emptyset$, which costs one level. With a loss threshold, a random lost set is correctable with high probability, and the source extracts from it a bare-cleanable region $R_0$ made of separated balls, which restores level $D$; the bound $d = \Omega(\log^{1-1/D} n)$ is used, together with the disentangling lemma, to show that the remaining cells are dressed-cleanable.

Key unstated prerequisites needed before this node is ready for formalization:

- Subsystem codes: gauge and stabilizer groups, bare and dressed logical operators, and the factorization $C = H_{\mathrm{logical}} \otimes H_{\mathrm{gauge}}$.
- The subsystem cleaning lemma and the union lemma for dressed-cleanable regions.
- Spread of locality-preserving unitaries and the light-cone estimates of the source's Appendix B.
- Loss thresholds, the construction of a bare-cleanable region from a random lost set, and the disentangling lemma.

## Depends on

- [Subsystem code](../subsystem-codes/subsystem-code.md)
- [Clifford hierarchy](../clifford-group/clifford-hierarchy.md)

## Proof depends on

- [Subsystem code](../subsystem-codes/subsystem-code.md)
- [Clifford hierarchy](../clifford-group/clifford-hierarchy.md)
- [Bravyi–König: topologically protected gates of $D$-dimensional stabilizer codes lie in the Clifford hierarchy](bravyi-koenig-constant-depth-logical-gates.md)

## Sources

- F. Pastawski and B. Yoshida, “Fault-tolerant logical gates in quantum error-correcting codes”, *Physical Review A* 91(1) (2015), 012305, [doi:10.1103/physreva.91.012305](https://doi.org/10.1103/physreva.91.012305) (Definition 1 (Clifford hierarchy), Definitions 3–4 (dressed logical unitary, bare- and dressed-cleanable regions), Lemma 5, Lemma 8 with its proof in Appendix B, Corollary 1 and Theorem 4; numbering of the author version [arXiv:1408.1720](https://arxiv.org/abs/1408.1720)).
