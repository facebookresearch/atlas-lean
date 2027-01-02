# Le Cam's theorem on superefficiency

An estimator can beat the efficient asymptotic risk of a locally asymptotically normal model only on a set of parameter values of Lebesgue measure zero, so Hodges-type superefficiency is necessarily negligible.

**Theorem (Le Cam).** Let $\Theta \subseteq \mathbb{R}^k$ be open and let the experiments $(P_{n,\vartheta})_{\vartheta \in \Theta}$ be locally asymptotically normal at every $\vartheta \in \Theta$ with rate $\sqrt{n}$ and nonsingular Fisher information $I_\vartheta$ depending continuously on $\vartheta$. Assume the experiments and the limiting laws $L_\vartheta$ are measurable probability kernels in $\vartheta$. Let $T_n$ be measurable estimators such that for every $\vartheta \in \Theta$, $\sqrt{n}(T_n - \vartheta) \rightsquigarrow L_\vartheta$ under $P_{n,\vartheta}$. Then for every Borel bowl-shaped loss $\ell : \mathbb{R}^k \to [0, \infty)$ (symmetric, with convex sublevel sets) the set

$$
\Bigl\{ \vartheta \in \Theta : \int \ell \, dL_\vartheta < \int \ell \, dN_k(0, I_\vartheta^{-1}) \Bigr\}
$$

has Lebesgue measure zero.

## Expansion

Use the almost-everywhere regularity argument before applying the convolution theorem. On compact parameter sets, the centred sampling laws converge in measure in a metric for weak convergence. Translating the parameter by $h/\sqrt n$ preserves this convergence in measure to the same limit kernel, by continuity of translations in measure. Pass to a common subsequence for a countable dense set of $h$ and a compact exhaustion of $\Theta$. At almost every parameter the centred limits along that subsequence are then the same for those local shifts. Local asymptotic normality extends the comparison to all fixed shifts by continuity in the Gaussian limit experiment. The convolution theorem gives $L_\vartheta=N_k(0,I_\vartheta^{-1})*Q_\vartheta$ there. A centred Gaussian assigns at least as much mass to a symmetric convex sublevel set as to any translate. Integrating this inequality over $Q_\vartheta$ and then over loss levels gives the risk comparison.

## Depends on

- [Hájek–Le Cam local asymptotic minimax theorem](../../statistical-estimation/likelihood-fisher-information-and-efficiency/asymptotic-efficiency-and-adaptive-estimation/local-asymptotic-efficiency-and-equivalence/hajek-le-cam-local-asymptotic-minimax-theorem.md)
- [Hájek's convolution theorem](../../statistical-estimation/likelihood-fisher-information-and-efficiency/asymptotic-efficiency-and-adaptive-estimation/hajek-convolution.md)

## Proof depends on

- [Hájek–Le Cam local asymptotic minimax theorem](../../statistical-estimation/likelihood-fisher-information-and-efficiency/asymptotic-efficiency-and-adaptive-estimation/local-asymptotic-efficiency-and-equivalence/hajek-le-cam-local-asymptotic-minimax-theorem.md)
- [Hájek's convolution theorem](../../statistical-estimation/likelihood-fisher-information-and-efficiency/asymptotic-efficiency-and-adaptive-estimation/hajek-convolution.md)

## Sources

- A. W. van der Vaart, "Asymptotic Statistics", *Cambridge University Press*, 1998, Section 8.6, <https://doi.org/10.1017/cbo9780511802256>.
