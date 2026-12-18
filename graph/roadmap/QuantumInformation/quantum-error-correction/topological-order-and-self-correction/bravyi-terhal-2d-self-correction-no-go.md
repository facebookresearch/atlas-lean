# Bravyi–Terhal: no two-dimensional self-correcting stabilizer quantum memory

Bravyi and Terhal proved that every two-dimensional stabilizer code with local generators has a non-trivial logical operator supported on a strip of bounded width, so its distance is at most linear in the lattice size and some logical operator can be applied by single-qubit errors at bounded energy cost.

**Theorem (Bravyi–Terhal, 2009).** Let $\Lambda = \{1, \dots, L\}^2$, with open or periodic boundary conditions, carry one qubit per site, and let $\mathcal{S} = \langle S_1, \dots, S_m \rangle$ be a stabilizer group ($-I \notin \mathcal{S}$) whose generators $S_a$ are Pauli operators each supported in an $r \times r$ square. Let $C(\mathcal{S})$ be the centralizer of $\mathcal{S}$ in the Pauli group, and call $P \in C(\mathcal{S})$ a non-trivial logical operator if $P \notin \langle iI \rangle \cdot \mathcal{S}$; assume the code has at least one logical qubit, so that such operators exist. Suppose $L \ge 2(r-1)^2$.

1. (Strip logical operators.) There is a non-trivial logical operator supported on a strip $R \times \{1, \dots, L\}$ with $R$ an interval of at most $r$ consecutive columns; hence the code distance satisfies $d \le rL$.
2. (Bounded energy barrier.) For the Hamiltonian $H = -\sum_{a=1}^{m} S_a$ built from the given generators, define the energy cost of a Pauli operator $E$ as $\epsilon(E) = 2\,\#\{a : S_a E = -E S_a\}$, a walk from $I$ to $E$ as a sequence $I = E_0, E_1, \dots, E_t = E$ of Pauli operators in which consecutive terms differ on at most one qubit, and the energy barrier as

$$
d^{\ddagger} = \min_{E \in C(\mathcal{S}) \setminus \langle iI \rangle \mathcal{S}} \;\; \min_{\text{walks } I = E_0, \dots, E_t = E} \;\; \max_{0 \le s \le t} \epsilon(E_s) .
$$

If every qubit lies in the support of at most $c$ generators $S_a$, then $d^{\ddagger}$ is bounded by a constant depending only on $r$ and $c$, independent of $L$.

The barrier is a minimum over non-trivial logical Pauli operators: the theorem exhibits one logical operator that can be reached cheaply, not a cheap path between arbitrary code states, and it depends on the generating set used in $H$, not only on the group $\mathcal{S}$. Consequently no such Hamiltonian is a self-correcting quantum memory in the sense of an energy barrier growing with $L$.

## Expansion

The cleaning lemma states: for any set $M$ of qubits, either $M$ supports a non-trivial logical operator, or for every $P \in C(\mathcal{S})$ there is a product $S$ of generators overlapping $M$ such that $PS$ acts trivially on $M$. Write $L = a(r-1) + br$ with $a, b \ge 0$ and $a + b$ even (possible when $L \ge 2(r-1)^2$) and split $\Lambda$ into an even number of vertical strips of width $r$ or $r - 1$. If no non-trivial logical operator fits in $r$ consecutive columns, clean a non-trivial logical operator off all even strips; every generator meets at most one odd strip, so the restriction to each odd strip is itself in $C(\mathcal{S})$, and one of these restrictions is non-trivial, a contradiction. This gives part 1. For part 2, apply the strip operator row by row: a partially applied operator anticommutes only with generators meeting the strip near the rows where the applied part begins and ends, and the bound $c$ on the number of generators per qubit makes the number of such generators, hence the energy cost, bounded in terms of $r$ and $c$ alone.

Key unstated prerequisites needed before this node is ready for formalization:

- Stabilizer codes, the centralizer $C(\mathcal{S})$, non-trivial logical operators and the code distance.
- The cleaning lemma for an arbitrary region.
- The decomposition of the lattice into an even number of strips of width $r$ or $r - 1$.
- Energy costs of Pauli operators for $H = -\sum_a S_a$ and the row-by-row walk.

## Depends on

- [Stabilizer codes: correctability criterion and distance](../stabilizer-codes-correctability-criterion-and-distance.md)

## Proof depends on

- [Stabilizer codes: correctability criterion and distance](../stabilizer-codes-correctability-criterion-and-distance.md)

## Sources

- S. Bravyi and B. Terhal, “A no-go theorem for a two-dimensional self-correcting quantum memory based on stabilizer codes”, *New Journal of Physics* 11(4) (2009), 043029, [doi:10.1088/1367-2630/11/4/043029](https://doi.org/10.1088/1367-2630/11/4/043029) (Theorem 1 (distance bound), Theorem 2 (energy barrier) with equations (1), (4) and (5); Section II: Lemma 1 (cleaning lemma), Definition 1 and Proposition 1, from which both theorems are derived).
