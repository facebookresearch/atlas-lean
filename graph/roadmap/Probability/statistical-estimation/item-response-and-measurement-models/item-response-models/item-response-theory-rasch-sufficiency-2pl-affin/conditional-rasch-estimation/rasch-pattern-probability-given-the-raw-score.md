# Rasch pattern probability given the raw score

Let $k\ge 1$ be the number of items. Fix a real ability $\theta$ and real item difficulties $\beta_1,\ldots,\beta_k$ with $\sum_i\beta_i=0$. Let $X_1,\ldots,X_k$ be independent binary responses with success probabilities

$$\Pr(X_i=1)=\frac{\exp(\theta-\beta_i)}{1+\exp(\theta-\beta_i)}.$$

Write $S=\sum_i X_i$. For $r\in\{0,\ldots,k\}$ let $D_r$ be the set of binary vectors of length $k$ with sum $r$, and put

$$Z_r(\beta)=\sum_{y\in D_r}\exp\left(-\sum_{i=1}^k\beta_i y_i\right).$$

For every $x\in D_r$ the conditional probability is independent of $\theta$ and is given by

$$\Pr(X=x\mid S=r)=\frac{\exp\left(-\sum_{i=1}^k\beta_i x_i\right)}{Z_r(\beta)}.$$

## Depends on

- [Rasch model](../../rasch-model-response-law.md)

## Proof depends on

- [Response-pattern masses under the Rasch model](../rasch-pmf-apply.md)
- [Weight of an event under conditioned weights](../../../../../moments/finite-probability-moments-least-squares-and-mod/prob-cond-weights.md)

## Background

- [The raw score is sufficient in the Rasch model](../total-score-sufficient-rasch.md)

## Sources

- Helmut Strasser, *The covariance structure of cml-estimates in the Rasch model*, peer-reviewed manuscript dated 23 August 2012, Statistics & Risk Modeling, §1, p. 2, and §3, p. 10, the definitions of $\gamma$ and $q$, <https://research.wu.ac.at/ws/portalfiles/portal/19849780/covariance_final.pdf>. The manuscript uses item easiness, the negative of the difficulty used here.
- Patrick Mair and Reinhold Hatzinger, *Extended Rasch Modeling: The eRm Package for the Application of IRT Models in R*, Journal of Statistical Software 20(9) (2007), §2.2, (3), p. 3, for the difficulty convention, <https://www.jstatsoft.org/article/view/v020i09>.
