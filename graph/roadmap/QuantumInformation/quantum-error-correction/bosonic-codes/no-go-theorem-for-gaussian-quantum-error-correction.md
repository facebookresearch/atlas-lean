# No-go theorem for Gaussian quantum error correction against Gaussian noise

No Gaussian error-correcting code—built from $n \ge 1$ independent uses of a single-mode Gaussian noise channel $\mathcal{T}$, $n - 1$ vacuum ancillas, and Gaussian encoding and decoding unitaries $E, D$—can reduce the channel's entanglement degradation $D[\mathcal{T}] = \min\bigl(\det N / (1 + \det M)^2, 1\bigr)$ below $D[\mathcal{T}]$.

Let $\mathcal{T}$ be a single-mode phase-insensitive (or general single-mode) Gaussian quantum channel acting on covariance matrices $\gamma \in M_2(\mathbb{R})$ by $\gamma \mapsto M \gamma M^T + N$ (with $M, N \in M_2(\mathbb{R})$, $N = N^T \ge 0$, obeying complete positivity $N + i(\Omega - M \Omega M^T) \ge 0$ where $\Omega = \begin{pmatrix} 0 & 1 \\ -1 & 0 \end{pmatrix}$). Following Niset–Fiurášek–Cerf (2009), define the *entanglement degradation* of $\mathcal{T}$ by

$$
D[\mathcal{T}] = \min\!\left(\frac{\det N}{(1 + \det M)^2},\; 1\right) \in [0, 1]
$$

(assuming $1 + \det M \neq 0$; for a pure-loss or additive-Gaussian-noise channel $\det M \ge 0$, so $1 + \det M \ge 1 > 0$). Consider any $n$-mode *Gaussian error-correcting code* ($n \ge 1$) defined by a Gaussian encoding unitary $E$ acting on the input mode plus $n - 1$ vacuum ancillas, $n$ independent uses $\mathcal{T}^{\otimes n}$ of the channel, and a Gaussian decoding unitary $D$ followed by discarding $n - 1$ modes, yielding an effective single-mode Gaussian channel $\mathcal{T}_{\mathrm{eff}}(\rho) = \operatorname{Tr}_{2,\dots,n}\bigl(D\, \mathcal{T}^{\otimes n}\bigl(E(\rho \otimes |0\rangle\langle 0|^{\otimes(n-1)}) E^\dagger\bigr) D^\dagger\bigr)$.

(Niset–Fiurášek–Cerf 2009, Theorem, equation (11), and Lemmas 1–2) No such Gaussian error-correcting code can reduce the entanglement degradation below that of a single unencoded use of $\mathcal{T}$:

$$
D\bigl[\mathcal{T}_{\mathrm{eff}}\bigr] \ge D[\mathcal{T}].
$$

Consequently, no purely Gaussian encoding-and-decoding code within this model can suppress Gaussian channel degradation, motivating non-Gaussian bosonic codes such as GKP, cat, and binomial codes.

## Proof sketch

Niset, Fiurášek and Cerf reduce Gaussian error correction to the no-go theorem for Gaussian entanglement distillation (Eisert–Scheel–Plenio 2002; Fiurášek 2002; Giedke–Cirac 2002): sending half of an infinitely squeezed two-mode EPR state through $\mathcal{T}^{\otimes n}$ produces $n$ copies of the bipartite Gaussian Choi state of $\mathcal{T}$, reducing the Gaussian error-correcting code to a one-way Gaussian protocol on the Choi states (Lemma 1), whose logarithmic negativity is determined monotonically by $D[\mathcal{T}]$ (Lemma 2); improving $D[\mathcal{T}_{\mathrm{eff}}] < D[\mathcal{T}]$ would strictly increase the entanglement of Gaussian states via Gaussian operations alone, contradicting the Gaussian entanglement-distillation no-go theorem.

## Depends on

- [Weyl displacement operators and phase-space commutation relations](weyl-displacement-operators-and-phase-space-commutation.md)
- [Quantum channel](../../quantum-operations/quantum-channel.md)

## Proof depends on

- [Weyl displacement operators and phase-space commutation relations](weyl-displacement-operators-and-phase-space-commutation.md)
- [Quantum channel](../../quantum-operations/quantum-channel.md)

## Sources

- J. Niset, J. Fiurášek and N. J. Cerf, *No-go theorem for Gaussian quantum error correction*, Phys. Rev. Lett. 102 (2009), 120501, Theorem, equation (11) and Lemmas 1–2 (arXiv:0811.3128v2). <https://doi.org/10.1103/PhysRevLett.102.120501>
