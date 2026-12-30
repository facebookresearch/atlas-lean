# Sample lower bounds for angular accuracy at two memory scales

The following is claimed in the openai/math noiseless Gaussian regression formal development (revision 3344da59).

Consider an admissible seeded learner in dimension $d$ with $M$ bits of persistent state and a deterministic horizon $T$. It reads independent standard Gaussian rows $x$ and exact labels $\langle x,s\rangle$ for an unknown unit signal $s$. It may stop at initialization or after any row; its unit estimate uses only the independent seed, terminal time, and terminal state. Let $P_s(\varepsilon)$ be the probability of angular error at most $\varepsilon$ for a fixed signal, and $P_{\rm av}(\varepsilon)$ the corresponding probability with an independent uniform sphere signal. All success probabilities and the quotient $2/3$ are in $[0,\infty]$ (division in the extended nonnegative reals). Logs are natural.

**Fixed quadratic memory.** For every fixed real $A>0$ there are $c_A>0$ and $d_A$ such that, whenever $d\ge d_A$, $M\le Ad^2$, and $0<\varepsilon\le1/10$, every such learner satisfies

$$
P_{\rm av}(\varepsilon)\ge\tfrac23\quad\Longrightarrow\quad T\ge c_A d\log(1/\varepsilon).
$$

**Subquadratic memory.** There is a single $c>0$ such that for every sequence $M(d)=o(d^2)$ of natural bit budgets there is a threshold $d_M$. For every $d\ge d_M$, every horizon $T$ and every $0<\varepsilon\le1/10$, an admissible learner with this budget satisfies

$$
\left[P_{\rm av}(\varepsilon)\ge\tfrac23\ \text{ or }\ \forall s\in S^{d-1},\ P_s(\varepsilon)\ge\tfrac23\right]
\quad\Longrightarrow\quad T\ge cd\log(1/\varepsilon).
$$

## Depends on

- [Seeded finite-state noiseless Gaussian learner](seeded-noiseless-gaussian-learner.md)
- [Success](success.md)
- [Uniform Success](uniform-success-2.md)

## Proof depends on

- [Uniform angular success at a finite sample budget](finite-budget-angular-success.md)
- [Reflection bounds angular success below a linear sample budget](reflection-at-constant-accuracy.md)

## Sources

- [Claimed statement: the two memory regimes, success disjunction, and conjunction](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/NoiselessRegression.lean#L98-L119); [experiment and admissibility](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/NoiselessRegression.lean#L71-L94).
- [Claimed proof of `OAI.NoiselessRegression.main`, including `uniformSuccess_of_pointwise`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianRegression/Main.lean#L20-L92); [claimed proof of the logarithmic extraction](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianRegression/Precision.lean#L47-L125).
- [Formalization scope](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/140.md#scope); [*Memory and precision in noiseless Gaussian regression*, Theorem 1.2 and Corollaries 1.3–1.4, p. 3](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Memory-and-precision-in-noiseless-Gaussian-regression-September-27-2026/paper.pdf#page=3), claimed (preprint, 27 Sep 2026).
- The only source given for this statement is OpenAI's published material (the openai/math repository at revision 3344da59), which we have not read; we have not checked the statement against a source.
