# Coordinate Bethe ansatz for the XXX Heisenberg spin chain

For the periodic spin-$1/2$ isotropic XXX Heisenberg chain of length $L$, Bethe's coordinate wave function in the $M$-magnon sector is an exact eigenstate whenever its rapidities satisfy the algebraic Bethe ansatz equations.

Consider the periodic spin-$1/2$ isotropic Heisenberg XXX chain of length $L \ge 2$ on $\mathcal{H} = (\mathbb{C}^2)^{\otimes L}$ with coupling $J \in \mathbb{R} \setminus \{0\}$ and Hamiltonian

$$
H_{\mathrm{XXX}} = J \sum_{n=1}^L \left( \mathbf{S}_n \cdot \mathbf{S}_{n+1} - \frac{1}{4} I \right) = \frac{J}{2} \sum_{n=1}^L \left( P_{n, n+1} - I \right),
$$

with periodic identification $L + 1 \equiv 1$, where $\mathbf{S}_n = \frac{1}{2}\boldsymbol{\sigma}_n$ and $P_{n, n+1}$ swaps sites $n$ and $n + 1$. Let $|0\rangle = |\uparrow\rangle^{\otimes L}$ be the ferromagnetic reference state ($H_{\mathrm{XXX}}|0\rangle = 0$). Since $H_{\mathrm{XXX}}$ commutes with $S^z_{\mathrm{tot}}$, it preserves each $M$-magnon sector ($1 \le M \le L$) spanned by $|n_1, \dots, n_M\rangle = S^-_{n_1} \cdots S^-_{n_M}|0\rangle$ ($1 \le n_1 < \dots < n_M \le L$).

**Theorem (Bethe 1931).** Let $\lambda_1, \dots, \lambda_M \in \mathbb{C} \setminus \{\pm i/2\}$ be pairwise distinct rapidities with quasi-momenta $k_j$ defined by $e^{i k_j} = \frac{\lambda_j + i/2}{\lambda_j - i/2}$. Assume the rapidities satisfy the **Bethe ansatz equations**

$$
\left( \frac{\lambda_j + i/2}{\lambda_j - i/2} \right)^L = \prod_{\substack{l = 1 \\ l \ne j}}^M \frac{\lambda_j - \lambda_l + i}{\lambda_j - \lambda_l - i}, \qquad j = 1, \dots, M,
$$

with all denominators nonzero. Define the **Bethe wave function**

$$
|\Psi(\lambda_1, \dots, \lambda_M)\rangle = \sum_{1 \le n_1 < \dots < n_M \le L} \left( \sum_{\pi \in S_M} A(\pi)\, \prod_{j=1}^M e^{i k_{\pi(j)} n_j} \right) |n_1, \dots, n_M\rangle,
$$

where the amplitudes obey the two-body scattering phase law

$$
\frac{A(\pi \circ (j, j+1))}{A(\pi)} = \frac{\lambda_{\pi(j)} - \lambda_{\pi(j+1)} - i}{\lambda_{\pi(j)} - \lambda_{\pi(j+1)} + i}.
$$

Then $|\Psi(\lambda_1, \dots, \lambda_M)\rangle$ (whenever nonzero) is an exact eigenstate of $H_{\mathrm{XXX}}$ with total momentum $P \equiv \sum_{j=1}^M k_j \pmod{2\pi}$ and exact energy eigenvalue

$$
E(\lambda_1, \dots, \lambda_M) = J \sum_{j=1}^M (\cos k_j - 1) = -\frac{J}{2} \sum_{j=1}^M \frac{1}{\lambda_j^2 + 1/4}.
$$

## Depends on

None.

## Proof depends on

None.

## Sources

- H. Bethe, "Zur Theorie der Metalle. I. Eigenwerte und Eigenfunktionen der linearen Atomkette", *Zeitschrift für Physik* 71 (1931), 205–226. https://doi.org/10.1007/BF01341708, §§1–3 (coordinate Bethe ansatz and Bethe equations for the periodic spin-$1/2$ Heisenberg chain).
- L. A. Takhtadzhan and L. D. Faddeev, "The quantum method of the inverse problem and the Heisenberg XYZ model", *Russian Mathematical Surveys* 34 (1979), 11–68. https://doi.org/10.1070/RM1979v034n05ABEH003909, §1 (review of Bethe's coordinate ansatz, rapidities, and energy formula for the periodic XXX chain).
