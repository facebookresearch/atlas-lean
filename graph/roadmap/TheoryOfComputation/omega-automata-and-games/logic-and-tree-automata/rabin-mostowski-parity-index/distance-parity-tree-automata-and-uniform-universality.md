# Distance-parity tree automata and uniform universality

Let $D = \{I_1, R_1, \dots, I_k, R_k\}$ be a finite set of *counter instructions* ordered linearly by $I_1 < R_1 < \dots < I_k < R_k$, where $I_j$ increments counter $j$ and resets all counters below $j$, and $R_j$ resets all counters up to $j$. Starting with all $k$ counters at $0$, the *value* $\mathrm{val}(\alpha) \in \mathbb{N} \cup \{\omega\}$ of an infinite instruction sequence $\alpha \in D^\omega$ is the supremum of all counter values attained while executing $\alpha$ (equivalently, $\sup |w|_{I_r}$ over all $r \in \{1, \dots, k\}$ and all finite factors $w$ of $\alpha$ whose maximal instruction is $I_r$, where $|w|_{I_r}$ denotes the number of occurrences of $I_r$ in $w$). For an infinite binary tree $t : \{0, 1\}^* \to D$, its value is

$$
\mathrm{val}(t) = \sup\{\mathrm{val}(\alpha) \mid \alpha \in D^\omega \text{ is a branch of } t\}.
$$

Under the max-parity convention of [Mostowski parity index and $J$-feasibility](mostowski-parity-index-and-feasibility.md), a *distance-parity tree automaton* (or *distance PTA*) over a finite nonempty alphabet $\Sigma$ is a tuple $\mathcal{D} = (Q, \Sigma, q^{\mathrm{i}}, \Delta, c, d)$ consisting of a nondeterministic parity tree automaton $(Q, \Sigma, q^{\mathrm{i}}, \Delta, c)$ together with an instruction map $d : Q \to D$. A run $\rho : \{0, 1\}^* \to Q$ of $\mathcal{D}$ on $t \in \mathrm{Tr}_\Sigma$ is *accepting* if it satisfies the underlying max-parity condition on every branch, and it induces the instruction tree $\rho_d = d \circ \rho$. The *value* computed by $\mathcal{D}$ on $t \in \mathrm{Tr}_\Sigma$ is

$$
\mathcal{D}(t) = \min\{\mathrm{val}(\rho_d) \mid \rho \text{ is an accepting run of } \mathcal{D} \text{ on } t\},
$$

with $\min \emptyset = \omega$. For each natural number $N < \omega$, the *$N$-bounded language* of $\mathcal{D}$ is $T^{(N)}(\mathcal{D}) = \{t \in \mathrm{Tr}_\Sigma \mid \mathcal{D}(t) \le N\}$. The *parity index* of $\mathcal{D}$ is the Mostowski parity index of its underlying parity condition.

The *uniform inclusion problem* for distance-parity tree automata asks, given a distance PTA $\mathcal{D}$ and a regular tree language $T \subseteq \mathrm{Tr}_\Sigma$, whether there exists $N < \omega$ such that $T \subseteq T^{(N)}(\mathcal{D})$. The *uniform universality problem* for distance-parity tree automata is the special case asking, given a distance PTA $\mathcal{D}$ over $\Sigma$, whether there exists $N < \omega$ such that $T^{(N)}(\mathcal{D}) = \mathrm{Tr}_\Sigma$.

## Depends on

- [Mostowski parity index and $J$-feasibility](mostowski-parity-index-and-feasibility.md)

## Proof depends on

None.

## Sources

- C. Löding, *Logic and Automata over Infinite Trees*, Habilitation thesis, RWTH Aachen University, 2009: Section 5.2, pp. 86–88 (counter instructions $D$, $\mathrm{val}(\alpha)$, $\mathrm{val}(t)$, distance-parity tree automata $\mathcal{D}$, computed value $\mathcal{D}(t)$, $N$-bounded languages $T^{(N)}(\mathcal{D})$, uniform inclusion problem, and uniform universality problem; the thesis writes $\mathcal{T}^\omega_\Sigma$ for $\mathrm{Tr}_\Sigma$).
