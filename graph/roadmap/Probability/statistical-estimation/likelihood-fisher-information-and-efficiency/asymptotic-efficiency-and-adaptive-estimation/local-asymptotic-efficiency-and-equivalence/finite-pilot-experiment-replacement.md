# Replacing one factor of an experiment using a finite pilot

Let $\mathcal A=(P_\theta:\theta\in\Theta)$, $\mathcal E=(Q_\theta:\theta\in\Theta)$, and $\mathcal F=(R_\theta:\theta\in\Theta)$ be experiments on measurable spaces $(X,\mathscr X)$, $(Y,\mathscr Y)$, and $(Z,\mathscr Z)$, respectively, with common nonempty parameter set $\Theta$. The product experiments $\mathcal A\otimes\mathcal E$ and $\mathcal A\otimes\mathcal F$ have laws $P_\theta\otimes Q_\theta$ and $P_\theta\otimes R_\theta$ on the corresponding product sigma-algebras.

Let $J$ be a finite nonempty index set with its discrete sigma-algebra, let $T:X\to J$ be measurable, and let $\Theta_j\subseteq\Theta$ be nonempty for each $j\in J$. Write $\mathcal E|_{\Theta_j}$ and $\mathcal F|_{\Theta_j}$ for the experiments restricted to parameters in $\Theta_j$. Define

$$
\eta=\max_{j\in J}\Delta(\mathcal E|_{\Theta_j},\mathcal F|_{\Theta_j}),\qquad b=\sup_{\theta\in\Theta}P_\theta\{x\in X:\theta\notin\Theta_{T(x)}\}.
$$

With total variation normalized as $\|P-Q\|_{\mathrm{TV}}=2\sup_B|P(B)-Q(B)|$ over measurable events $B$, the Le Cam distance satisfies

$$
\Delta(\mathcal A\otimes\mathcal E,\mathcal A\otimes\mathcal F)\le \eta+2b.
$$

## Proof sketch

For any $\tau>0$, choose Markov kernels in both directions for each restricted comparison with error at most $\eta+\tau$. The product kernel keeps the pilot value $x$ and applies the kernel indexed by $T(x)$ to the other observation. The choice is measurable because $J$ is finite and $T$ is measurable. For fixed $\theta$, the conditional error is at most $\eta+\tau$ on $\{x:\theta\in\Theta_{T(x)}\}$ and at most $2$ on its complement. Integrating over the unchanged pilot law gives the claimed bound in both directions as $\tau$ tends to zero.

## Depends on

- [Le Cam pseudometric and experiment types](../../../minimax-lower-bounds/comparison-of-statistical-experiments/le-cam-deficiency-and-torgersen-comparison/le-cam-pseudometric.md)

## Proof depends on

- Total variation of mixtures with a common mixing law is bounded by the integral of the conditional total variation errors.

## Sources

- Michael Nussbaum, [Asymptotic equivalence of density estimation and Gaussian white noise](https://doi.org/10.1214/aos/1032181160), *Annals of Statistics* 24 (1996), 2399–2430. §3, Lemma 3.1, equations (32)–(33), Theorem 3.2, and the product case preceding Theorem 3.2, pp. 2410–2411. The bound isolates the finite-pilot comparison in that product case; Lemma 3.4 and the proof of Theorem 1.1, p. 2412, illustrate its second use with the pilot and replacement roles reversed.
