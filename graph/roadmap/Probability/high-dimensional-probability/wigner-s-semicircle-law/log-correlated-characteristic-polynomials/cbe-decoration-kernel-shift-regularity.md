# Shift regularity of the circular beta-ensemble decoration kernel

Fix $\beta>0$, a real-part or imaginary-part mode of the circular $\beta$-ensemble OPUC field, a height cutoff $k_7>0$, and a microscopic window parameter $k_1>1$. Write $E_{k_1}=C([-2\pi k_1,0],\mathbb C)$ and let

$$
F=\{f\in E_{k_1}:\|f\|_\infty>e^{-k_7}\}.
$$

Use the decoration probability kernel $\mathfrak p_{k_1}(v,df)$ of Paquette–Zeitouni, (2.78): it is the law of the barrier-filtered, linearly interpolated terminal decoration of the coupled flat-initial-condition diffusions in (2.52)–(2.55). The real-part law has the independent uniform phase average in (2.78). Here $v$ is the height parameter entering the shifted barrier, not the observed height of a local maximum.

For $x\in\mathbb R$ define $\mu_x$ as the law on $E_{k_1}$ of $e^{-\sqrt{4/\beta}\,x}f$ for $f$ with law $\mathfrak p_{k_1}(x,df)$. Uniformly for $|x|\le(\log k_1)^{17/18}$ and $|a|\le1$, the Radon–Nikodym derivative on $F$ satisfies

$$
\frac{d(\mu_{x+a}|_F)}{d(\mu_x|_F)}(f)=e^{\sqrt2 a}(1+o_{k_1}(1)),
\qquad k_1\to\infty,
$$

for $\mu_x$-almost every $f$ in $F$. The statement compares height-shifted kernels; it does not assert a limit for the path decorations themselves as the window grows.

## Depends on

- [Local diffusion coupling for circular beta-ensemble Prüfer phases](cbe-prufer-local-diffusion-coupling.md)

## Proof depends on

The kernel construction and density estimate that this corollary needs are identified below.

## Expansion

State the flat-initial-condition diffusion and barrier-filtered kernel of (2.52)–(2.55) and the phase average of (2.78), then link the uniform density comparison for the unaveraged kernel from Lemma 10.2. The terminal decoration law retains both phase and modulus in the real-part case.

## Sources

- E. Paquette and O. Zeitouni, *The extremal landscape for the $\mathrm C\beta\mathrm E$ ensemble*, Forum Math. Sigma 13 (2025), e1, [DOI](https://doi.org/10.1017/fms.2024.129). Equations (2.52)–(2.55), pp. 35–36, and (2.78), p. 48, define the kernel, with its connection to the complex stochastic sine equation in Remark 1.9, p. 7. Section 10.2, Lemma 10.2 and Corollary 10.3, pp. 98–99, give the kernel comparison and the uniform range; the use in the maximum law is in §1.3, pp. 10–11.
