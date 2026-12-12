# Geweke time-domain linear Granger causality and instantaneous feedback

Geweke's time-domain Granger causality indices quantify directional linear predictive improvement and instantaneous innovation dependence between two vector time-series blocks via log-determinant ratios of prediction-error covariances.

**Definition (Granger 1969; Geweke 1982).** Let $Z_t = (X_t^{\mathsf{T}}, Y_t^{\mathsf{T}})^{\mathsf{T}}$ ($X_t \in \mathbb{R}^{d_1}$, $Y_t \in \mathbb{R}^{d_2}$, $d_1, d_2 \ge 1$) be a zero-mean jointly weakly stationary, purely nondeterministic vector time series. Let:

- $\Sigma_{XX}^r \succ 0$ be the one-step linear prediction-error covariance of $X_t$ given only its own past $\{X_{t-k} : k \ge 1\}$;
- $\Sigma_{YY}^r \succ 0$ be the one-step linear prediction-error covariance of $Y_t$ given only its own past $\{Y_{t-k} : k \ge 1\}$;
- $\Sigma = \begin{pmatrix} \Sigma_{11} & \Sigma_{12} \\ \Sigma_{21} & \Sigma_{22} \end{pmatrix} \succ 0$ be the joint one-step linear prediction-error covariance of $Z_t$ given the joint past $\{Z_{t-k} : k \ge 1\}$.

Geweke's **directed linear Granger causality indices**, **instantaneous linear feedback**, and **total linear dependence** are

$$
F_{Y \to X} = \log\frac{\det \Sigma_{XX}^r}{\det \Sigma_{11}}, \qquad F_{X \to Y} = \log\frac{\det \Sigma_{YY}^r}{\det \Sigma_{22}},
$$

$$
F_{X \cdot Y} = \log\frac{\det \Sigma_{11}\,\det \Sigma_{22}}{\det \Sigma}, \qquad F_{X,Y} = \log\frac{\det \Sigma_{XX}^r\,\det \Sigma_{YY}^r}{\det \Sigma}.
$$

## Depends on

- [Multivariate autoregressive MVAR(p) process and companion matrix](multivariate-autoregressive-process.md)

## Proof depends on

- [Multivariate autoregressive MVAR(p) process and companion matrix](multivariate-autoregressive-process.md)

## Sources

- C. W. J. Granger, "Investigating causal relations by econometric models and cross-spectral methods", *Econometrica* 37(3) (1969), 424–438, [doi:10.2307/1912791](https://doi.org/10.2307/1912791).
- J. Geweke, "Measurement of linear dependence and feedback between multiple time series", *Journal of the American Statistical Association* 77(378) (1982), 304–313, Section 2, Equations (2.2)–(2.6), [doi:10.1080/01621459.1982.10477803](https://doi.org/10.1080/01621459.1982.10477803).
