# Can this experiment separate treatment from day?

Four test pieces are available, two on each of two days. A machine has a reference setting and a new setting. Should both pieces on the first day use the reference setting? The answer depends on what difference the experiment should identify.

## An illustrative run sheet

Each piece is processed once. Let $t=1$ denote the new setting and $d=1$ the second day; zero denotes the reference setting or the first day. The proposed **additive mean model** is $m(t,d)=a+bt+gd$, so $b$ is the new-minus-reference difference at either fixed day. The run sheet contains allocations. All response values calculated below are illustrative model means, not measurements or estimates. For the crossed layout, assign one piece per setting **within each day**; a fair coin on each day can decide which piece gets the new setting.

| Piece | Day $d$ | Confounded $t$ | Crossed $t$ |
|---|---:|---:|---:|
| A | 0 | 0 | 0 |
| B | 0 | 0 | 1 |
| C | 1 | 1 | 0 |
| D | 1 | 1 | 1 |

**Before computing:** write the four rows $(1,t,d)$ for each layout. Which two columns coincide? What else, besides treatment, changes between the observed settings?

## Two explanations for the same four means

In the confounded layout $t=d$. In piece order A–D the coefficient vectors $(a,b,g)=(10,2,3)$ and $(10,4,1)$ both predict $(10,10,15,15)$. The predicted difference of 5 identifies $b+g$, not $b$: moving in direction $(0,1,-1)$ leaves every prediction unchanged. Repeating either occupied cell adds no new row direction, even if independent replication reduces sampling variance.

## Crossing restores the within-day comparison

In the crossed layout the same two vectors predict $(10,12,13,15)$ and $(10,14,11,15)$ respectively. Subtract A from B or C from D: for **any** additive mean vector both within-day differences equal $b$. Averaging them supplies the [row-space certificate](../../../statistical-estimation/identifiability-from-partial-observations/identifiability-and-gauge-freedom/estimable-linear-functions.md):

$$
w=(-1,1,-1,1)^{\mathsf T}/2,\qquad X^{\mathsf T}w=(0,1,0)^{\mathsf T}.
$$

The treatment contrasts are 2 and 4. Rows A, B and C are already linearly independent: A fixes $a$, B minus A fixes $b$, and C minus A fixes $g$. The two designs thus have ranks 2 and 3. A rank of 3 refers to the **three-column additive design**, not the four-column [saturated treatment-by-day model](two-by-two-design.md).

## Reproduce the calculation

Base R, with only the run sheet above as input:

```r
day <- c(0, 0, 1, 1)
confounded <- cbind(1, day, day)
crossed <- cbind(1, c(0, 1, 0, 1), day)
coef <- cbind(c(10, 2, 3), c(10, 4, 1))
w <- c(-1, 1, -1, 1) / 2
confounded %*% coef
crossed %*% coef
c(qr(confounded)$rank, qr(crossed)$rank)  # 2, 3
drop(crossprod(crossed, w))                # 0, 1, 0
drop(crossprod(w, crossed %*% coef))       # 2, 4
```

## Audit what the contrast means

- **Missing cells:** delete D. Under additivity B minus A still identifies $b$. Delete B and C instead: only the diagonal remains and $b$ is lost. Correct rank after deletion does not tell whether the remaining pieces represent the intended population.
- **Interaction:** replace the last mean in $(10,12,13,15)$ by 19. The two within-day differences are now 2 and 6. Their average is 4, but there is no common difference of 4 on both days. The [four-cell interaction contrast](ols-estimator-two-by-two-design-interact.md) is $6-2=4$. With one piece in each cell the saturated model leaves no residual degrees of freedom to estimate pure error.
- **Assignment and dependence:** a technician who always gives the new setting to the smoother piece can produce the same crossed matrix as a coin toss. The matrix does not certify random assignment. Two readings of the same piece are not two independently assigned pieces either. State the assignment rule, the unit, the missingness mechanism and the model before reporting an effect or its uncertainty.

## Sources

- Gary W. Oehlert, [*A First Course in Design and Analysis of Experiments*](https://users.stat.umn.edu/~gary/book/fcdae.pdf), §§2.1 and 2.4 (confounding and randomization), §§8.2 and 8.9 (interaction and single replicates), §13.2 (randomized complete blocks), and Appendix A.6 (estimable functions). The run sheet and coefficients are illustrative.
