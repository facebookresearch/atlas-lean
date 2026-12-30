# Gaussian groups with incidental means

In the Neyman–Scott model there are $n\ge 1$ groups of a common integer size $T\ge 2$. For $1\le i\le n$ and $1\le t\le T$ the observations are

$$
Y_{it}=\alpha_i+U_{it},\qquad U_{it}\sim N(0,\sigma^2).
$$

The means $\alpha_i\in\mathbb R$ are separate nuisance parameters. For given means the errors are independent with the same Gaussian law. The parameter of interest is the common variance $\sigma^2>0$. Increasing $n$ at fixed $T$ introduces one more unknown mean per new group.

Write $\bar Y_i=T^{-1}\sum_{t=1}^T Y_{it}$ and $Q_i=\sum_{t=1}^T(Y_{it}-\bar Y_i)^2$. For a candidate mean $a\in\mathbb R$ and variance $v>0$, the group likelihood is

$$
L_i(a,v)=(2\pi v)^{-T/2}\exp\!\left(-\frac{1}{2v}\sum_{t=1}^T(Y_{it}-a)^2\right).
$$

## Depends on

- [Normal location family with fixed variance](../gaussian-mean-family.md)
- [Likelihood of an iid sample](../iid-likelihood.md)
- [Group mean of observations](../../../../linear-models-multivariate/cochran-s-theorem/group-mean.md)

## Proof depends on

None.

## Sources

- M. Schumann, T. A. Severini and G. Tripathi, [*The role of score and information bias in panel data likelihoods*](https://cris.maastrichtuniversity.nl/ws/files/185174881/Schumann-2022-The-role-of-score-and.pdf#page=17), Journal of Econometrics 235(2) (2023), 1215–1238, Example 6.1, p. 1219, and Appendix B.1, (B.1), p. 1230, for the model conditional on the group effect and the individual likelihood.
- R. Koenker, [*Incidental Parameters and Dynamic Bias in Panel Data*](http://www.econ.uiuc.edu/~roger/courses/508/lectures/L18.pdf), University of Illinois, Economics 536, Lecture 18, Fall 2016, p. 1, opening model with one mean per group and independent Gaussian errors.
