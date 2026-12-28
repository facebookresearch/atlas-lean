# Entropy limits for normalized frequency-typical projections

Let $\Phi:\mathcal L(A)\to\mathcal L(B)$ be a quantum channel and $\Phi^c:\mathcal L(A)\to\mathcal L(E)$ its environment channel for a fixed isometric dilation. All spaces are nonzero, finite-dimensional and complex. Let $\rho$ be a density operator on $A$ and choose an orthonormal eigenbasis $v_1,\ldots,v_d$ on its support, with positive eigenvalues $\lambda_1,\ldots,\lambda_d$.

For an integer $n\ge 1$ and $\delta>0$, let $T_{n,\delta}$ be the span of the tensors $v_{j_1}\otimes\cdots\otimes v_{j_n}$ whose indices satisfy

$$
\left|\frac{1}{n}\#\{k:1\le k\le n,\ j_k=j\}-\lambda_j\right|<\delta
\qquad (1\le j\le d).
$$

There is a choice of tolerances $\delta_n>0$ giving nonzero subspaces $T_n=T_{n,\delta_n}$ such that, for the orthogonal projection $P_n$ onto $T_n$ and the state $\tau_n=P_n/\dim T_n$, the following three limits hold along the same sequence:

$$
\begin{aligned}
\lim_{n\to\infty}\frac{S(\tau_n)}{n}&=S(\rho),\\
\lim_{n\to\infty}\frac{S(\Phi^{\otimes n}(\tau_n))}{n}&=S(\Phi(\rho)),\\
\lim_{n\to\infty}\frac{S((\Phi^c)^{\otimes n}(\tau_n))}{n}&=S(\Phi^c(\rho)).
\end{aligned}
$$

Here $S$ is von Neumann entropy with logarithms to base two.

## Depends on

- [Quantum channel](../../quantum-operations/quantum-channel.md)
- [Complementary channel and coherent-information representation](coherent-information-and-complementary-channel.md)
- [Density matrices, pure states and reduced states](../../quantum-states-distances-and-entropy/density-matrices-and-fidelity/density-matrices-and-reduced-states.md)
- [Von Neumann entropy and Holevo information](../classical-quantum-information/von-neumann-entropy-and-holevo-information.md)
- [Empirical distribution of a type](../../../InformationTheory/entropy-and-mutual-information/method-of-types/empirical.md)

## Proof depends on

- [Weak law of large numbers](../../../Probability/laws-of-large-numbers/l2-weak-law-of-large-numbers/l2-weak-law.md)
- [Tail bound for a sum of independent sub-Gaussian variables](../../../Probability/concentration-inequalities/sub-gaussian-random-variables-and-tail-bounds/measure-sum-range-ge-le-of-i-indep-fun.md)
- [Concavity of von Neumann entropy](../classical-quantum-information/holevo-information-properties.md)
- [Finite Kraus representation for complex matrix maps](../../../Analysis/operator-algebras/completely-positive-maps-and-kraus-families/choi-theorem/exists-kraus.md)
- [Positive-operator-valued measurements and the Born rule](../../quantum-operations/povms-and-measurement-readout/povm-and-born-rule.md)
- [Schumacher compression](../schumacher-compression.md)
- [Holevo–Schumacher–Westmoreland classical capacity theorem](holevo-schumacher-westmoreland-classical-capacity-theorem.md)

## Sources

- C. H. Bennett, P. W. Shor, J. A. Smolin and A. V. Thapliyal, *Entanglement-assisted capacity of a quantum channel and the reverse Shannon theorem*, IEEE Transactions on Information Theory 48 (2002). [arXiv:quant-ph/0106052v2](https://arxiv.org/pdf/quant-ph/0106052v2), §II.A, p. 12, display immediately before Lemma 1 and (15)–(18); §II.B, pp. 13–15, (20)–(21) and the support restriction and frequency test at (27).
