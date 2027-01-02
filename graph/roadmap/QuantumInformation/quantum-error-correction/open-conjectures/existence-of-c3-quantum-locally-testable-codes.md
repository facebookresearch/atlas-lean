# Existence of $c^3$ quantum locally testable codes

Is there an infinite family of stabilizer codes on $n \to \infty$ qubits with constant rate, constant relative distance and checks of constant weight that is locally testable with constant soundness? The classical analogue holds by the $c^3$-LTC constructions of 2022, while the cited refereed sources pose the quantum question as open.

An $n$-qubit *stabilizer code* $C \subseteq (\mathbb{C}^2)^{\otimes n}$ is the common $+1$ eigenspace of commuting Pauli operators $S_1, \dots, S_m$ ($m \ge 1$) generating a group that does not contain $-I$; its dimension is $2^k$, and $k/n$ is its rate. It is *$q$-local* if each $S_i$ acts nontrivially on at most $q$ qubits and, following the standard quantum LDPC convention, each qubit lies in the support of at most $q$ of the generators $S_i$. For $k\ge 1$ its distance $d$ is the least number of qubits on which a Pauli operator commuting with every $S_i$, but not in the group they generate up to phase, acts nontrivially.

For $0 \le t \le n$ let $C_t$ be the span of all vectors $E\lvert\psi\rangle$ with $\lvert\psi\rangle \in C$ and $E$ a Pauli operator acting nontrivially on at most $t$ qubits, and let $\Pi_t$ be the orthogonal projector onto $C_t$, so that $\Pi_n = I$. Following Aharonov and Eldar, the distance operator is

$$
D_C = \sum_{t=1}^{n} t\,(\Pi_t - \Pi_{t-1}),
$$

and the code is *locally testable with soundness $s > 0$* if for every density operator $\rho$ on the $n$ qubits

$$
\frac{1}{m} \sum_{i=1}^{m} \operatorname{tr}\!\left(\frac{I - S_i}{2}\,\rho\right) \ge \frac{s}{n}\, \operatorname{tr}(D_C\, \rho).
$$

**Open question ($c^3$-qLTC).** Do there exist constants $q \in \mathbb{N}$ and $r, \delta, s \in (0, 1]$ and stabilizer codes $C_j$ on $n_j$ qubits with $n_j \to \infty$ such that every $C_j$ is $q$-local (checks of weight at most $q$, each qubit in at most $q$ checks), has dimension $2^{k_j}$ with $k_j \ge r n_j$, has distance $d_j \ge \delta n_j$, and is locally testable with soundness at least $s$ with respect to its $q$-local generators?

The normalizations of the soundness inequality vary between sources by constant factors; any of them gives the same question because all parameters are only required to be constants. To compare normalizations by $m$ and by $n$, first delete the checks equal to the identity: they act on no qubit, any number of them can be appended, and deleting them only increases the left side. If $d>1$, every qubit then lies in the support of some check, so $n/q\le m\le nq$.

## Depends on

None.

## Proof depends on

None.

## What would settle it

An explicit or probabilistic family meeting all four constant bounds simultaneously settles it positively. A proof that every family of $q$-local stabilizer codes with $k=\Omega(n)$ encoded qubits and $d=\Omega(n)$ has soundness tending to $0$ settles it negatively. Partial progress combines asymptotically good quantum LDPC codes, such as [quantum Tanner codes](../asymptotically-good-quantum-ldpc-codes/quantum-tanner-codes-have-linear-distance.md), with the local testability of the classical [good locally testable codes](../../../InformationTheory/error-correcting-codes/local-testing-and-decoding/locally-testable-codes/theorem-1-2.md).

## Status

As of 2026-12-12, the cited sources pose this as an open question in the versions cited; this page does not certify its present status. Aharonov and Eldar introduced quantum locally testable codes and connected them to the quantum PCP conjecture. Classical codes with constant rate, distance and locality were constructed by Dinur, Evra, Livne, Lubotzky and Mozes and by Panteleev and Kalachev, who also gave asymptotically good quantum LDPC codes; those quantum codes are not known to be locally testable with constant soundness. The cited preprint of Dinur, Lin and Vidick proposes an approach to quantum locally testable codes through higher-dimensional cubical complexes under its stated assumptions; this page doesn't take it as an unconditional result. As of 2026-12-12, an unrefereed preprint of Gay and Jeronimo (arXiv:2609.20780v1, dated September 17, 2026) claims explicit quantum LDPC CSS codes over qubits with constant rate, constant relative distance and constant-weight local testers of constant soundness; no refereed acceptance of it is verified here, so this page does not treat the question as settled.

## Sources

- D. Aharonov and L. Eldar, "Quantum locally testable codes", *SIAM Journal on Computing* 44 (2015); arXiv:1310.5664.
- I. Dinur, S. Evra, R. Livne, A. Lubotzky and S. Mozes, "Locally testable codes with constant rate, distance, and locality", STOC (2022), arXiv:2111.04808.
- P. Panteleev and G. Kalachev, "Asymptotically good quantum and locally testable classical LDPC codes", STOC (2022), arXiv:2111.03654.
- W. Gay and F. G. Jeronimo, "Asymptotically good quantum locally testable codes", arXiv:2609.20780v1 (unrefereed preprint, September 2026).
- I. Dinur, T.-C. Lin and T. Vidick, "Expansion of higher-dimensional cubical complexes with application to quantum locally testable codes", arXiv:2402.07476v1.
