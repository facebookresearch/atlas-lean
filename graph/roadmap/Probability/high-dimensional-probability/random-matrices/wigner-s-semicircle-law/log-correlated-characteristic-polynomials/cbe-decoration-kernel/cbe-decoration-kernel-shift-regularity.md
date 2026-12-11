# Shift regularity of the circular beta-ensemble decoration kernel

Fix $\beta>0$, $\sigma\in\{1,i\}$, a height cutoff $k_7>0$, and the finite-window kernel parameters $k_1,k_4,k_5$ in the scale order of §1.3, with $k_1$ large before the auxiliary cutoffs $k_4,k_5$. Write $E_{k_1}=C([-2\pi k_1,0],\mathbb C)$ and let

$$
F=\{f\in E_{k_1}:\|f\|_\infty>e^{-k_7}\}.
$$

Use the finite-window decoration probability kernel $\mathfrak p_{k_1}(v,df)$, writing $\mathfrak p_{k_1}$ as in (2.78) with its cutoff $k_4$ and mesh parameter $k_5$ suppressed. The variable $v$ is the shift in the barrier, not the observed height of a peak.

For $x\in\mathbb R$ define $\mu_x$ as the law on $E_{k_1}$ of $e^{-\sqrt{4/\beta}\,x}f$ for $f$ with law $\mathfrak p_{k_1}(x,df)$. Uniformly for $|x|\le(\log k_1)^{17/18}$ and $|a|\le1$, the Radon–Nikodym derivative on $F$ satisfies

$$
\frac{d(\mu_{x+a}|_F)}{d(\mu_x|_F)}(f)=e^{-\sqrt2 a}(1+o_{k_1}(1)),
\qquad k_1\to\infty,
$$

for $\mu_x$-almost every $f$ in $F$. The statement compares height-shifted kernels; it does not assert a limit for the path decorations themselves as the window grows.

## Depends on

- [Finite-window decoration kernel for the circular beta-ensemble](cbe-decoration-kernel-definition.md)

## Proof depends on

The density estimate for the unaveraged kernel is identified below.

## Expansion

State and link the uniform density comparison for the unaveraged kernel from Lemma 10.2, p. 98, used in Corollary 10.3.

## Sources

- E. Paquette and O. Zeitouni, *The extremal landscape for the $\mathrm C\beta\mathrm E$ ensemble*, Forum Math. Sigma 13 (2025), e1, [DOI](https://doi.org/10.1017/fms.2024.129). Equations (2.52)–(2.55), pp. 35–36, and (2.78), p. 48, define the kernel, with its connection to the complex stochastic sine equation in Remark 1.9, p. 7. Section 10.2, Lemma 10.2 and Corollary 10.3, pp. 98–99, give the kernel comparison and the uniform range; the use in the maximum law is in §1.3, pp. 10–11.
