# The square-integrable stochastic integral under the usual conditions

Let $(\Omega,\mathcal F,(\mathcal F_t),\mathbb P)$ be a filtered probability space with a right-continuous filtration, a complete probability measure and all null sets in $\mathcal F_0$. Fix $0<T<\infty$. Let $M$ be a real continuous martingale on $[0,T]$ with $\mathbb E[M_T^2]<\infty$. Its bracket $A=\langle M\rangle$ starts at zero, is continuous, adapted and nondecreasing, and makes $M^2-A$ a martingale. No absolute continuity of $A$ is assumed.

Take real progressive processes $H$ of finite squared norm

$$
\|H\|_{M,T}^2=\mathbb E\int_{(0,T]} H_s^2\,dA_s,
$$

identifying processes whose difference has norm zero. Here progressive means measurable on each $[0,t]\times\Omega$ for $\mathcal B([0,t])\otimes\mathcal F_t$. Every such $H$ is a limit of [elementary integrands](elementary-integrand.md) in this norm.

The [elementary integral](elementary-stochastic-integral-against-a-continu.md) has a unique linear isometric extension $H\mapsto I(H)$ into the continuous square-integrable martingales starting at zero with the terminal $L^2$ norm. The output is unique up to indistinguishability, meaning equality at all times off one null set. For every sequence of elementary integrands $H^{(n)}$ with $\|H^{(n)}-H\|_{M,T}\to0$,

$$
\lim_{n\to\infty}\mathbb E\left[\sup_{0\le t\le T}|I_t(H^{(n)})-I_t(H)|^2\right]=0.
$$

At each $0\le t\le T$ the isometry reads

$$
\mathbb E[I_t(H)^2]=\mathbb E\int_{(0,t]}H_s^2\,dA_s.
$$

## Depends on

- [Filtrations and stopping times](../../martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md)
- [Martingales indexed by a preordered set](../../martingales/martingales-submartingales-and-supermartingales/martingale-indexed-by-a-preorder.md)
- [Quadratic variation of continuous local martingales](../../martingales/quadratic-variation-of-continuous-local-martingales/quadratic-variation-process-m-for-continuous-loc.md)
- [Elementary integrand](elementary-integrand.md)
- [Elementary stochastic integral and its isometry](elementary-stochastic-integral-against-a-continu.md)
- [The space of $L^p$ functions](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)

## Proof depends on

- [Integrability of the bracket on a finite horizon](../../martingales/quadratic-variation-of-continuous-local-martingales/bracket-integrability-on-a-finite-horizon.md)
- [Density of elementary integrands for the bracket measure](density-for-the-bracket-measure.md)
- [Doob's continuous-time $L^2$ maximal inequality](../../martingales/doob-s-maximal-inequalities/lintegral-i-sup-sq-le-of-continuous.md)
- [Completeness of continuous martingales in the terminal norm](complete-continuous-martingales.md)
- [Unique bounded extension of a bounded linear map from a dense subspace](../../../Analysis/operator-theory/bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-extension-and-operator-convergence/bounded-extension-from-a-dense-subspace.md): extend the elementary integral in the terminal norm.

## Sources

- A. Etheridge, [*Continuous martingales and stochastic calculus*](https://www.stats.ox.ac.uk/~etheridg/ctsmartingales.pdf#page=48), Oxford lecture notes, 11 March 2018, §6, p. 36 and Proposition 6.20(iii), pp. 45–46; §7.1, (33)–(39), Proposition 7.4 and Theorem 7.5, pp. 48–50; §7.2, Proposition 7.9, p. 54. The finite horizon uses the martingale stopped at $T$.
- A. Eberle, [*Introduction to Stochastic Analysis*](https://wt.iam.uni-bonn.de/fileadmin/WT/Inhalt/people/Andreas_Eberle/IntroStoAn1819/IntroStochAnalysis201819.pdf#page=103), Bonn lecture notes, 15 April 2019, §5.1, (5.8) and Lemma 5.2, pp. 99–100, for convergence in the supremum norm in mean square; §5.2, Assumption A, (5.17)–(5.20), Theorem 5.7, Definition 5.8 and Theorem 5.9 with the restriction remark, pp. 104–106, for the extension on the closure of elementary integrands and the isometry at each time.
