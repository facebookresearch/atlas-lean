# Le Cam's theorem on superefficiency

An estimator can beat the efficient asymptotic risk of a locally asymptotically normal model only on a set of parameter values of Lebesgue measure zero, so Hodges-type superefficiency is necessarily negligible.

**Theorem (Le Cam).** Let $\Theta \subseteq \mathbb{R}^k$ be open and let the experiments $(P_{n,\vartheta})_{\vartheta \in \Theta}$ be locally asymptotically normal at every $\vartheta \in \Theta$ with rate $\sqrt{n}$ and nonsingular Fisher information $I_\vartheta$ depending continuously on $\vartheta$. Let $T_n$ be estimators such that for every $\vartheta \in \Theta$, $\sqrt{n}(T_n - \vartheta) \rightsquigarrow L_\vartheta$ under $P_{n,\vartheta}$. Then for every bowl-shaped loss $\ell : \mathbb{R}^k \to [0, \infty)$ (symmetric, with convex sublevel sets) the set

$$
\Bigl\{ \vartheta \in \Theta : \int \ell \, dL_\vartheta < \int \ell \, dN_k(0, I_\vartheta^{-1}) \Bigr\}
$$

has Lebesgue measure zero.

## Expansion

The proof combines the local asymptotic minimax theorem with a Fubini argument. For any compact ball $B$ and Lebesgue-integrable prior on local parameters, the averaged risk over $h$ in a shrinking neighbourhood is bounded below by the Gaussian risk; if superefficiency held on a set of positive measure, Lebesgue's density theorem would produce a point where the local average of the limit risks is strictly below the bound, contradicting the minimax inequality. One needs the bounded-convergence step for the limit risks (truncating $\ell$) and measurability of $\vartheta \mapsto \int \ell\, dL_\vartheta$, which follows from it being a pointwise limit of measurable functions.

## Depends on

- [Hájek–Le Cam local asymptotic minimax theorem](../../statistical-estimation/asymptotic-efficiency-and-adaptive-estimation/local-asymptotic-efficiency-and-equivalence/hajek-le-cam-local-asymptotic-minimax-theorem.md)
- [Hájek's convolution theorem](../../statistical-estimation/asymptotic-efficiency-and-adaptive-estimation/hajek-convolution.md)

## Proof depends on

- [Hájek–Le Cam local asymptotic minimax theorem](../../statistical-estimation/asymptotic-efficiency-and-adaptive-estimation/local-asymptotic-efficiency-and-equivalence/hajek-le-cam-local-asymptotic-minimax-theorem.md)
- [Hájek's convolution theorem](../../statistical-estimation/asymptotic-efficiency-and-adaptive-estimation/hajek-convolution.md)

## Sources

- A. W. van der Vaart, "Asymptotic Statistics", *Cambridge University Press*, 1998, Section 8.6, <https://doi.org/10.1017/cbo9780511802256>.
