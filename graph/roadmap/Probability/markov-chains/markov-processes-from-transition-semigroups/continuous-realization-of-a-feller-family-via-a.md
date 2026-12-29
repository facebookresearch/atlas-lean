# Continuous realization of a Markov family via a moment bound

Let $E=[l,r]$ be a compact real interval with its Borel sets. For each $t\ge 0$ let $K_t$ be a
Markov kernel on $E$: $K_t(z,\cdot)$ is a probability measure and $z\mapsto K_t(z,B)$ is measurable
for every Borel set $B$. Suppose $K_0(z,\cdot)=\delta_z$ for every $z\in E$ and $K_{s+t}=K_sK_t$
for all $s,t\ge 0$ (first run for time $s$, then for time $t$). Assume that for some real
$p>0$, $a>0$ and finite $C$,

$$
\int_E |z-y|^p\,K_h(z,dy)\le C h^{1+a}
\qquad(z\in E,\ 0\le h\le 1).
$$

Fix any $x\in E$. On $E^{[0,\infty)}$ with its coordinate sigma-algebra and the path measure $P_x$,
write $X_t(\omega)=\omega(t)$. There exists an $E$-valued process $Y$ on this same space such that:

- Each $Y_t$ is measurable and $P_x(Y_t=X_t)=1$ for each fixed $t\ge 0$. The exceptional set may depend on $t$.
- For **every** $\omega$, the path $t\mapsto Y_t(\omega)$ is continuous and $Y_0(\omega)=x$.
- $Y$ is Markov with kernels $K_h$ for its own natural filtration $\mathcal F_s^Y=\sigma(Y_u:0\le u\le s)$.
  That is, for all $s,h\ge 0$, $A\in\mathcal F_s^Y$ and Borel $B\subseteq E$,

    $$
    P_x\bigl(A\cap\{Y_{s+h}\in B\}\bigr)=\int_A K_h(Y_s(\omega),B)\,P_x(d\omega).
    $$

The assertion includes a singleton interval; if $E$ is empty there is no starting point to test.
Neither the Feller property nor joint measurability in time and state is assumed. See the
[two tests of the moment bound](README.md#two-tests-for-the-moment-bound) for the contrast between
reflection and jumps.

## Depends on

- [Path-space measure of a Markov semigroup](path-measure.md)
- [Natural filtration of a family of functions](../../stochastic-processes/filtrations/filtration-natural.md)

## Proof depends on

- [Ordered finite projections of the Markov path measure](map-ordered-path-measure.md) give the
  time-zero law $K_0(x,\cdot)=\delta_x$ and, for $s<t$, the pair law $K_s(x,dz)K_{t-s}(z,dy)$.
- [Tonelli's theorem for a measure and a kernel](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/lintegral-comp-prod.md) applies to $|z-y|^p$ under
  this pair law. For $0<h=|t-s|\le 1$ the inner integral is at most $Ch^{1+a}$, uniformly in the
  earlier state. Hence $\mathbb E_x|X_t-X_s|^p\le Ch^{1+a}$; equal times give zero. For $h>1$,
  use $|X_t-X_s|^p\le (r-l)^p\le (r-l)^p h^{1+a}$.
- [Kolmogorov continuous modification on the half-line](../../stochastic-calculus/construction-of-brownian-motion/kolmogorov-continuity-theorem/exists-continuous-modification.md)
  applies to the measurable real coordinate pairs with time exponent $1+a$ and constant
  $\max\{C,(r-l)^p\}$. Its construction uses the same dyadic limits on every $[0,2^n]$, $n\ge 0$,
  on the intersection of the countably many full-measure events. Thus the continuous versions agree
  on overlaps. It preserves the closed interval on every path and agrees with $X_0$ at zero.
  On the measurable null set $\{X_0\ne x\}$ use the entire constant path at $x$, not just a
  replacement of its initial value.
- Processes that agree almost surely at each fixed time have the same finite-dimensional laws. This
  transfers every finite list of observations to $Y$, including after the constant-path replacement.
- [Appending one time to a finite chain law](map-init-last-finite-chain-law-snoc.md) gives the Markov
  identity for a cylinder in finitely many past observations: include $s$ as the last past time,
  append $s+h$ for $h>0$, and integrate the indicator of $B$ in the last coordinate. For $h=0$ use $K_0$.
- [Dynkin's π–λ theorem](../../../MeasureTheory/measurable-spaces/pi-systems-and-the-theorem/dynkin-s-pi-lambda-theorem/induction-on-inter.md)
  extends the identity in $A$ to $\mathcal F_s^Y$: the past cylinders form a generating π-system
  containing the whole space, and both sides are finite measures in $A$.

## Sources

- **Continuous modification.** V. Krätschmer and M. Urusov, [*A Kolmogorov–Chentsov type theorem on general metric spaces with applications to limit theorems for Banach-valued processes*](https://arxiv.org/pdf/2107.13837v2#page=4),
  arXiv:2107.13837v2 (2022), Remark 1.1, p. 2, and Proposition 2.1, (2.2), Remark 2.1 and proof,
  pp. 4–5. The [arXiv listing](https://arxiv.org/abs/2107.13837v2) reports the paper as forthcoming
  in the *Journal of Theoretical Probability*. For $[0,\infty)$ take the
  relatively open sets $[0,n)$, $n=1,2,\ldots$, with covering exponent $1$. The small-increment
  estimate above gives (2.2) for gaps below $1$ with moment exponent $p$, time exponent $1+a$
  and positive constant $\max\{1,C\}$. The interval $E$ is complete and separable. The proposition
  gives continuity on every path; its proof patches the versions on overlapping sets and uses a
  constant path on the exceptional set.
- **Markov property under the same finite-dimensional laws.** C. Boubel and N. Juillet,
  [*The Markov-quantile process attached to a family of marginals*](https://jep.centre-mersenne.org/item/10.5802/jep.177.pdf#page=19),
  *Journal de l’École polytechnique — Mathématiques* **9** (2022), 1–62, (1), p. 3, and §2.1,
  Remark/Notation 2.2, Notation 2.5, Definition 2.8, Remark 2.9 and Remark/Definition 2.11,
  pp. 15–18. The last equivalence applies to subsets of the real time axis: conditioning on the
  process's own past reduces to conditioning on its present exactly when each ordered finite law
  is the concatenation of the consecutive two-time laws. Here $X$ and $Y$ have the same such laws.
  In particular, for $h>0$ their common law at $s,s+h$ is $K_s(x,dz)K_h(z,dy)$, so the given
  $K_h$ remains a version of the conditional law, determined up to $K_s(x,\cdot)$-null sets.
- ATLAS, [dyadic extensions on nested intervals](https://github.com/facebookresearch/atlas-lean/blob/8d287073cd1eee563289b8e98a4228349aeb9927/library/MathlibExt/Probability/KolmogorovContinuousModification.lean#L303-L358)
  and [continuous modification preserving closed sets](https://github.com/facebookresearch/atlas-lean/blob/8d287073cd1eee563289b8e98a4228349aeb9927/library/MathlibExt/Probability/KolmogorovContinuousModification.lean#L451-L497).
- ATLAS, [Markov identity from finite-dimensional laws](https://github.com/facebookresearch/atlas-lean/blob/8d287073cd1eee563289b8e98a4228349aeb9927/library/MathlibExt/Probability/MarkovPathMeasure.lean#L204-L398),
  for the cylinder and π–λ steps on coordinate space. These steps use only the fixed-time kernels
  and the ordered laws, not the joint measurability hypothesis of the initial-law existence theorem.
- **Further reading on the formalization.** R. Degenne, D. Ledvinka, E. Marion and P. Pfaffelhuber,
  [*Formalization of Brownian motion in Lean*](https://arxiv.org/abs/2511.20118v2), preprint
  (2025), §2.3 and Theorems 4.20–4.21, pp. 8, 24–26. This is background on the continuity
  criterion only.
