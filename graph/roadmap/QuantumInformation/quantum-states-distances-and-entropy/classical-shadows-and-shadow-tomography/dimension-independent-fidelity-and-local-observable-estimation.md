# Dimension-free fidelity estimation and local observables from classical shadows

Let $\rho$ be an $n$-qubit state and $\varepsilon, \delta \in (0,1)$. (i) With Clifford shadows, the fidelities $\langle\psi_i|\rho|\psi_i\rangle$ with $M$ arbitrary pure states $\psi_1, \dots, \psi_M$ are estimated to accuracy $\varepsilon$, all at once with probability at least $1 - \delta$, from $O(\log(2M/\delta)/\varepsilon^2)$ snapshots of $\rho$, independently of the number of qubits $n$. (ii) With Pauli shadows, the expectations $\mathrm{Tr}(O_i\rho)$ of $M$ observables $O_1, \dots, O_M$, each acting on at most $k$ qubits with spectral norm $\|O_i\|_\infty \le 1$, are estimated to the same accuracy with the same probability from $O(4^k \log(2M/\delta)/\varepsilon^2)$ snapshots of $\rho$.

## Proof sketch

Apply the main theorem with the shadow norm bounds for the traceless part $O_0 = O - \tfrac{\mathrm{Tr}(O)}{2^n} I$ of each observable $O$: $\mathrm{Tr}(O_0^2) \le 1$ for $O = |\psi\rangle\langle\psi|$ gives a constant Clifford shadow norm, and for $O$ acting on at most $k$ qubits with $\|O\|_\infty \le 1$ the Pauli shadow norm of $O_0$ is at most $2^k$.

## Depends on

- [Classical shadows from randomized measurements](randomized-measurement-classical-shadow.md)

## Proof depends on

- [Huang-Kueng-Preskill: classical shadows predict many properties from few measurements](classical-shadows-predict-many-observables.md)
- [Variance bound for single-snapshot estimators](variance-of-classical-shadow-estimators.md)

## Sources

- Hsin-Yuan Huang, Richard Kueng, John Preskill, "Predicting many properties of a quantum system from very few measurements", Nature Physics 16 (2020); arXiv:2002.08953v2, Theorem 1 with equations (S13) and (S14), p. 13, equations (S16) and (S17), p. 13, with the counts stated after them, pp. 13 and 14, and Propositions 1 and 3, pp. 24 and 26. The counts after (S16) and (S17) are printed without $\delta$; the statement above has the dependence on $\delta$ of (S13).
