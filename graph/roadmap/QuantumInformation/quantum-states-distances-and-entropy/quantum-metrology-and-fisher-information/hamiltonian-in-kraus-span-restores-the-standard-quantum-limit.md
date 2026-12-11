# Hamiltonian in the Kraus span restores the standard quantum limit

If a Hermitian Kraus gauge makes $\beta_{\tilde{K}}$ vanish, equivalently $i\sum_j \dot{K}_j^\dagger K_j$ lies in $\operatorname{span}_{\mathbb{C}}\{K_j^\dagger K_k\}$, then $F_Q \le 4N\|\alpha_{\tilde{K}}\|$ for $N$ parallel uses, so precision scales at best as $1/\sqrt{N}$.

Let $\Lambda_\theta(\rho) = \sum_{j=1}^{r} K_j(\theta)\,\rho\, K_j(\theta)^\dagger$ ($\theta \in I \subseteq \mathbb{R}$) be a $C^1$ single-probe parameter-dependent quantum channel on a finite-dimensional Hilbert space $\mathcal{H}$, and consider $N \ge 1$ parallel uses $\Lambda_\theta^{\otimes N}$ applied to an arbitrary (possibly entangled, ancilla-assisted) probe state $\rho$ on $\mathcal{H}^{\otimes N} \otimes \mathcal{H}_A$.

(Demkowicz-Dobrzański–Kołodyński–Guţă 2012, Eqs. (12)–(13)) A Hermitian gauge $h$ achieves $\beta_{\tilde{K}} = 0$ if and only if the operator $i\sum_j \dot{K}_j^\dagger K_j$ lies in the complex linear span $\operatorname{span}_{\mathbb{C}}\{K_j^\dagger K_k\}_{j,k=1}^{r}$ (equivalently, for unitary encoding followed by a $\theta$-independent channel $K_j(\theta) = K_j e^{-i\theta G}$, the generator $G$ satisfies $G \in \operatorname{span}_{\mathbb{C}}\{K_j^\dagger K_k\}$, the "Hamiltonian-in-Kraus-span" condition). Whenever such a gauge exists, the $N^2$ term vanishes identically and

$$
F_Q\bigl((\Lambda_\theta^{\otimes N} \otimes \mathrm{id}_A)(\rho)\bigr) \le 4 N\,\|\alpha_{\tilde{K}}\|, \qquad \text{hence } \Delta\theta \ge \frac{1}{2\sqrt{N\,\|\alpha_{\tilde{K}}\|}} \quad (\text{when }\|\alpha_{\tilde{K}}\| > 0).
$$

In particular, for qubit phase encoding $e^{-i\theta Z/2}$ followed by independent dephasing with visibility $\eta \in (0, 1)$ ($\rho \mapsto \frac{1+\eta}{2}\rho + \frac{1-\eta}{2} Z\rho Z$), $Z \in \operatorname{span}\{I, Z\} = \operatorname{span}\{K_j^\dagger K_k\}$ and $F_Q(\Lambda_\theta^{\otimes N}(\rho)) \le N\,\frac{\eta^2}{1 - \eta^2}$, ruling out Heisenberg $1/N$ scaling for every fixed $\eta < 1$; the same holds for qubit depolarizing noise with $p \in (0, 1)$ since $\operatorname{span}\{K_j^\dagger K_k\} = M_2(\mathbb{C})$.

## Proof sketch

Since $\beta_{\tilde{K}} = i\sum_j \dot{K}_j^\dagger K_j + \sum_{j,k} h_{jk} K_k^\dagger K_j$, setting $\beta_{\tilde{K}} = 0$ is equivalent to $i\sum_j \dot{K}_j^\dagger K_j \in \operatorname{span}\{K_k^\dagger K_j\}$. For qubit dephasing with $K_0 = \sqrt{(1+\eta)/2}\,e^{-i\theta Z/2}$ and $K_1 = \sqrt{(1-\eta)/2}\,Z e^{-i\theta Z/2}$, choosing $h = -\frac{1}{2\sqrt{1-\eta^2}} X$ gives $\beta_{\tilde{K}} = 0$ and $\|\alpha_{\tilde{K}}\| = \frac{\eta^2}{4(1-\eta^2)}$, yielding $4N\|\alpha_{\tilde{K}}\| = N\eta^2/(1-\eta^2)$.

## Depends on

- [Channel-extension bound on quantum Fisher information](noisy-quantum-metrology-and-asymptotic-sql-recovery.md)

## Proof depends on

- [Channel-extension bound on quantum Fisher information](noisy-quantum-metrology-and-asymptotic-sql-recovery.md)

## Sources

- R. Demkowicz-Dobrzański, J. Kołodyński and M. Guţă, *The elusive Heisenberg limit in quantum-enhanced metrology*, Nature Commun. 3 (2012), 1063, Channel extension section, Eqs. (12)–(13). <https://doi.org/10.1038/ncomms2067>
