# Operator-norm bound for a binary coordinate sweep

For $d\ge 1$, let $G_d$ be the symmetric group of the slots $\{0,1\}^d$, and let $\mu_d$ be the probability mass function of one binary coordinate sweep in increasing coordinate order. For a unitary irreducible complex representation $\rho$ of $G_d$ of dimension $D$, put $K_{d,\rho}=\sum_{\pi\in G_d}\mu_d(\pi)\rho(\pi)$. The statement that there are absolute constants $g>0$ and $d_0\ge 1$ such that for every $d\ge d_0$ and every such $\rho$, $\|K_{d,\rho}\|_{\mathrm{op}}\le D^{-g}$.

## Depends on

- [Coordinate-fiber sweeps on the binary cube](binary-sweep-step-law.md)
- [Fourier transform on a finite group](../../../../../RepresentationTheory/finite-group-representations/fourier-transform-on-finite-groups/fourier.md)

## Proof depends on

- [Conditional sweep moments on perturbed product grids](conditional-perturbed-grid-moments.md)
- [Boundary maximum principle for subharmonic functions](../../../../../Analysis/potential-theory/subharmonic-functions/subharmonic-boundary-maximum-principle.md)
- [Jensen's inequality for the logarithm of an analytic function](../../../../../Analysis/complex-analysis/entire-functions/value-distribution-and-zeros/log-norm-le-circle-average-log-norm.md)

## Sources

- OpenAI, [*Conditional coordinate sweeps and analytic transfer*](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Conditional-coordinate-sweeps-and-analytic-transfer-September-26-2026/main.pdf), September 26, 2026, Theorem 1.1 and §7, equation (25). Section 1: "For the irreducible unitary representation $\rho_\lambda$ of $S_N$ indexed by $\lambda\vdash N$, put $K_\lambda=\mathbb E_{g\sim B_N}\rho_\lambda(g)$, $D_\lambda=\dim\rho_\lambda$." Theorem 1.1: "There are absolute constants $g>0$ and $d_0$ such that, for $d\ge d_0$ and every $\lambda\vdash 2^d$, $\|K_\lambda\|_{\mathrm{op}}\le D_\lambda^{-g}$." The source is an unrefereed preprint.
- OpenAI Math, commit fd4aeeb2: [`BinaryContractionTarget`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/ComparatorChallenges/BinarySweep.lean#L55-L59) in the comparator challenge file, the first conjunct of [`OAI.binary_sweep_contraction_and_mixing`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/BinarySweep/Main.lean#L10-L15); [comparator configuration](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/ComparatorChallenges/BinarySweep.json).
- The only source given for this statement is OpenAI's published material (the openai/math repository at revisions 3344da59 and fd4aeeb2), which we have not read; we have not checked the statement against a source.
