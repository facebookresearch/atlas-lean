# Conditional log-likelihood for Rasch item difficulties

Let $N\ge 1$ people independently answer the same $k\ge 1$ items under the Rasch model. Write $x_{vi}\in\{0,1\}$ for the observed answer of person $v$ to item $i$ and $r_v=\sum_{i=1}^k x_{vi}$ for that person's raw score. Let $Z_r(\beta)$ be the sum of the weights $\exp(-\sum_i\beta_i y_i)$ over all binary patterns $y$ of score $r$.

On the space $H=\{\beta\in\mathbb R^k:\sum_i\beta_i=0\}$ of normalized item difficulties, the log-likelihood conditional on all the raw scores is

$$\ell_x(\beta)=\sum_{v=1}^N\left(-\sum_{i=1}^k\beta_i x_{vi}-\log Z_{r_v}(\beta)\right).$$

A conditional maximum-likelihood estimate is a vector in $H$ maximizing $\ell_x$ on $H$.

## Depends on

- [Rasch pattern probability given the raw score](rasch-pattern-probability-given-the-raw-score.md)

## Proof depends on

None.

## Sources

- Helmut Strasser, *The covariance structure of cml-estimates in the Rasch model*, peer-reviewed manuscript dated 23 August 2012, Statistics & Risk Modeling, §1, p. 2, (1) and the maximization that follows, and §3, pp. 10–11, (14) and the sample criterion following Lemma 3.1, <https://research.wu.ac.at/ws/portalfiles/portal/19849780/covariance_final.pdf>. The manuscript uses item easiness, the negative of the difficulty used here.
