# Asymptotic law of the Pearson chi-square test of independence

Let an $r \times c$ table of counts $N_{jk}$ ($r, c \ge 2$) be multinomial with $n$ trials and cell probabilities $p_{jk} = a_jb_k$, where $a$ and $b$ are probability vectors with all entries positive. With observed margins $N_{j\cdot}$, $N_{\cdot k}$, let $E_{jk} = N_{j\cdot}N_{\cdot k}/n$ and $X^2 = \sum_{j,k}(N_{jk} - E_{jk})^2/E_{jk}$, with the convention that the terms with $E_{jk} = 0$ are omitted; that event has probability tending to $0$. Then $X^2 \to \chi^2_{(r-1)(c-1)}$ in distribution as $n \to \infty$. The number of degrees of freedom is $rc - 1$ minus the $(r - 1) + (c - 1)$ estimated margin parameters. The goodness-of-fit statistic for fully specified cell probabilities is a separate statement.

## Depends on

- [Multinomial distribution](../../distributions/discrete/multinomial-laws-and-agreement-coupled-labellings/multinomial-distribution/multinomial.md)
- [Chi-square distribution](../../distributions/continuous/gamma-and-chi-square-laws/chi-square-distribution/chi-square-measure.md)
- [Pearson's chi-square statistic for independence in a two-way table](pearson-chi-square-statistic-for-independence-in-a-two-way-table.md)
- [Pearson's chi-square statistic](pearson-s-chi-square-goodness-of-fit-test/pearson-statistic.md)

## Proof depends on

- [Measure of a set under a probability mass function on a finite type](../../distributions/discrete/finite-distributions-as-probability-measures/to-measure-apply-fintype.md)
- [Product measure for an arbitrary family of probability spaces](../../foundations/laws-of-random-variables-and-identical-distribut/infinite-pi.md)
- [Coordinate projections of a product of probability spaces preserve measure](../../foundations/laws-of-random-variables-and-identical-distribut/measure-preserving-eval-infinite-pi.md)
- [Coordinates of a product of probability spaces are independent](../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/i-indep-fun-infinite-pi.md)
- [Equality in distribution on possibly different measure spaces](../../foundations/identically-distributed-random-variables/equality-in-distribution-on-possibly-different-m.md)
- [Cell counts of n i.i.d. draws are multinomial](../exact-binomial-tests-and-the-clopper-pearson-int/conditional-binomial-tests/has-law-counts-multinomial.md)
- [L¹ distance from the empirical frequencies of a sample to a vector](../../concentration-inequalities/hoeffding-s-inequality/empirical-l1-dist.md)
- [Sample size for an L¹ deviation bound](../../concentration-inequalities/hoeffding-s-inequality/measure-real-le-empirical-l1-dist-le-of.md)
- [Convergence in distribution depends only on the laws of the terms](../../statistical-estimation/likelihood-fisher-information-and-efficiency/asymptotic-normality-of-maximum-likelihood/congr-map.md)
- [Pearson's chi-square theorem with estimated parameters](pearson-s-chi-square-goodness-of-fit-test/tendsto-in-distribution-pearson-statisti-3.md)
- [Margin frequencies solve the modified minimum chi-square equations of the independence model](margin-frequencies-solve-the-minimum-chi-square-equations-of-independence.md)

## Expansion

Cramér (cited below), §30.5, pp. 442–443, states the limit law for his statistic (30.5.1), which is defined only when every row and column total is positive, and obtains it from his theorem with estimated parameters (§30.3), whose rank condition (d) he does not check for this model. The route through [Pearson's chi-square theorem with estimated parameters](pearson-s-chi-square-goodness-of-fit-test/tendsto-in-distribution-pearson-statisti-3.md) takes the parameter $\theta = (x_1, \dots, x_{r-1}, y_1, \dots, y_{c-1}) \in \mathbb{R}^{r+c-2}$, with $x_r = 1 - \sum_{j<r} x_j$ and $y_c = 1 - \sum_{k<c} y_k$, the cell probabilities $p_\theta(j, k) = x_j^+\,y_k^+$, where $t^+ = \max(t, 0)$, the true parameter $\theta_0 = (a_1, \dots, a_{r-1}, b_1, \dots, b_{c-1})$, and the observed margin frequencies $\hat\theta_n = (N_{1\cdot}/n, \dots, N_{r-1\,\cdot}/n, N_{\cdot 1}/n, \dots, N_{\cdot\,c-1}/n)$ as estimators. It still needs the following.

- The weighted Jacobian $J$ of $p_\theta$ at $\theta_0$ is injective, that is, of rank $r + c - 2$ (Cramér's condition (d) for this model). Leads: A. W. van der Vaart, *Asymptotic Statistics*, Cambridge University Press, 1998, Chapter 17; E. L. Lehmann and J. P. Romano, *Testing Statistical Hypotheses*, 3rd ed., Springer, 2005, §14.3; A. Agresti, *Categorical Data Analysis*, 3rd ed., Wiley, 2013.
- The observed margin frequencies satisfy the efficient grouped-count expansion of that theorem: $\sqrt n(\hat\theta_n - \theta_0) - L(r_n) \to 0$ in probability, where $r_n$ is the vector of Pearson residuals at $\theta_0$ and $L$ is linear with $JL$ the orthogonal projection onto the range of $J$. Leads: the margin frequencies solve the modified minimum chi-square equations ([Margin frequencies solve the modified minimum chi-square equations of the independence model](margin-frequencies-solve-the-minimum-chi-square-equations-of-independence.md)), and Cramér's equation (30.3.17), §30.3, p. 431, gives this expansion for the consistent solution of those equations under his conditions (a)–(d); M. W. Birch, "A new proof of the Pearson–Fisher theorem", *Annals of Mathematical Statistics* 35 (1964), 817–824, Lemma 4, p. 821, gives the corresponding expansion for maximum likelihood estimates under his conditions (A)–(E).
- A page for convergence in distribution. Lead: Mathlib's `MeasureTheory.TendstoInDistribution`.

## Sources

- J. Watkins, *Asymptotic evaluations: contingency tables*, lecture slides (chapter 11), University of Arizona, "Degrees of freedom", <https://math.arizona.edu/~jwatkins/J2_contingency.pdf>
- H. Cramér, *Mathematical Methods of Statistics*, Princeton University Press, 1946, §30.5, pp. 441–443, with the theorem of §30.3, pp. 424–434.
