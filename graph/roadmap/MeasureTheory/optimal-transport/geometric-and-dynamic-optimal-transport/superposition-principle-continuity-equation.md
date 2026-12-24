# Ambrosio's superposition principle for the continuity equation

Under the integrability condition below, a probability distribution evolving by the continuity equation can be represented by a law on particle paths, with the prescribed velocity along almost every path.

Let $d\ge 1$ and let $(\mu_t)_{0\le t\le 1}$ be a curve of Borel probability measures on $\mathbb R^d$, continuous when tested against each bounded continuous real function. Let $v:[0,1]\times\mathbb R^d\to\mathbb R^d$ be Borel and write $v_t(x)=v(t,x)$. Assume the [distributional test identity](continuity-equation-weak-solutions.md) for $\partial_t\mu_t+\nabla\cdot(v_t\mu_t)=0$ on $(0,1)\times\mathbb R^d$. For a fixed real $p\ge 1$ impose the following integrability condition:

$$
\begin{cases}
\displaystyle\int_0^1\int_{\mathbb R^d}|v_t(x)|^p\,d\mu_t(x)\,dt<\infty & (p>1),\\[6pt]
\displaystyle\int_0^1\int_{\mathbb R^d}\frac{|v_t(x)|}{1+|x|}\,d\mu_t(x)\,dt<\infty & (p=1).
\end{cases}
$$

At $p=1$ only the test identity is taken from the linked formulation, not its global unweighted integrability hypothesis.

Then there is a Borel probability measure $\eta$ on $\Gamma=C([0,1];\mathbb R^d)$ with its uniform topology such that:

1. For every $t\in[0,1]$, the pushforward $(e_t)_\#\eta$ equals $\mu_t$, where $e_t(\gamma)=\gamma(t)$.
2. For $\eta$-almost every $\gamma$, the path is absolutely continuous and $\dot\gamma(t)=v_t(\gamma(t))$ for Lebesgue-almost every $t$.
3. The actions agree as nonnegative integrals in $[0,\infty]$:

    $$
    \int_\Gamma\int_0^1|\dot\gamma(t)|^p\,dt\,d\eta(\gamma)
    =\int_0^1\int_{\mathbb R^d}|v_t(x)|^p\,d\mu_t(x)\,dt.
    $$

## Depends on

- [Distributional solutions of the continuity equation](continuity-equation-weak-solutions.md)
- [Probability measure](../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Absolutely continuous function on an interval](../../real-functions/absolutely-continuous-functions/absolute-continuity-on-an-interval/absolutely-continuous-on-interval.md)
- [Lower Lebesgue integral](../../integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral.md)

## Proof depends on

- [Gaussian smoothing of the continuity equation](gaussian-smoothing-of-the-continuity-equation.md)
- [Flow laws for Gaussian regularizations](flow-laws-for-gaussian-regularizations.md)
- [Tightness and marginals of regularized flow laws](tightness-of-regularized-flow-laws.md)
- [Characteristics of a narrow limit of regularized flow laws](characteristics-of-limit-flow-laws.md)
- [Tonelli's theorem for iterated integrals](../../integration/product-measures-and-iterated-integrals/iterated-integrals/lintegral-lintegral-swap.md)

## Sources

- L. Ambrosio, N. Gigli, and G. Savaré, [*Gradient Flows in Metric Spaces and in the Space of Probability Measures*](https://doi.org/10.1007/978-3-7643-8722-8), 2nd ed., Birkhäuser, 2008: Chapter 8, Theorem 8.2.1.
- L. Ambrosio, [*Transport equation and Cauchy problem for non-smooth vector fields*](https://doi.org/10.1007/978-3-540-75914-0_1), in *Calculus of Variations and Nonlinear Partial Differential Equations*, Lecture Notes in Mathematics 1927, Springer, 2008, 1–41: Section 3.
- L. Ambrosio and G. Crippa, [*Continuity equations and ODE flows with non-smooth velocity*](https://cvgmt.sns.it/document/5299/), Proc. Roy. Soc. Edinburgh Sect. A 144 (2014), 1191–1244. Numbering in the authors' Edinburgh text: §1, Remarks 2–3; §2, (3)–(4); §3, Definition 10, Remark 11 and Theorem 12, pp. 10–14 (weighted hypothesis and path projection); §9, notes on §3, p. 48 ($p>1$).
- P. Bernard, [*Young measures, superposition and transport*](https://arxiv.org/pdf/math/0701451v2), Indiana Univ. Math. J. 57 (2008), 247–276. Numbering in arXiv:math/0701451v2: §3, curve measure on p. 6; §5.1, Theorem 19, (4), and Propositions 20–21; §5.3, Theorem 25 and the weighted case on p. 14; Appendix B, (7) and proof of Lemma 38, p. 21 (decomposition integral for nonnegative Borel tests).
