# Divisor sums give the Fourier coefficients at positive indices

Let $k\geq3$ be an even natural number. Write the normalized level-one Eisenstein series of weight $k$ as $E_k(z)=\sum_{m\geq0}a_m q^m$, with $q=\exp(2\pi i z)$ for $z$ in the upper half-plane. Its constant coefficient is $a_0=1$. For $m\geq1$ the coefficient is $a_m=-(2k/B_k)\,\sigma_{k-1}(m)$, where $B_k$ is the $k$th Bernoulli number and $\sigma_{k-1}(m)=\sum_{d\mid m,\ d>0}d^{k-1}$.

Source: Mathlib, [`EisensteinSeries.E_qExpansion_coeff`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/ModularForms/EisensteinSeries/QExpansion.lean#L323 "EisensteinSeries.E_qExpansion_coeff").
