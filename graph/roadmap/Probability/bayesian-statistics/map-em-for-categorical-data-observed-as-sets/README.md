# MAP EM for categorical data observed as sets

## The E-step and the M-step

- [E-step weights of set-valued observations](responsibility.md)
- [Expected category counts](expected-count.md)
- [Posterior-mode M-step](map-step.md)
- [Complete-data likelihood of set-valued observations](complete-likelihood.md)
- [Observed-data posterior kernel](posterior-kernel.md)
- [E-step weights are nonnegative](responsibility-nonneg.md)
- [E-step weights vanish off the observed set](responsibility-of-not-mem.md)
- [E-step weights sum to one](sum-responsibility.md)
- [E-step weights sum to one over the observed set](sum-mem-responsibility.md)
- [Expected counts are nonnegative](expected-count-nonneg.md)
- [Expected counts sum to the number of observations](sum-expected-count.md)
- [The M-step is nonnegative](map-step-nonneg.md)
- [The M-step is a probability vector](sum-map-step.md)

## Complete-data and observed-data likelihoods

- [The observed-data likelihood is the marginal of the complete-data likelihood](sum-complete-likelihood.md)
- [Complete-data likelihood as a product of powers](complete-likelihood-eq-prod-pow.md)

## The categorical law and the E-step as a conditional probability

- [Mass of a set under the categorical law](weight-law-apply.md)
- [Mass of a finite set under the categorical law](weight-law-apply-finset.md)
- [Probability that every latent category lies in its observed set](pi-weight-law-alignable.md)
- [The E-step weight is a conditional probability](cond-pi-weight-law-eval.md)

## The M-step maximizes the expected complete-data posterior kernel

- [The M-step maximizes the expected complete-data posterior kernel](prod-rpow-le-prod-map-step-rpow.md)

## EM ascent

- [The observed-data posterior kernel is nonnegative](posterior-kernel-nonneg.md)
- [EM ascent for the observed-data posterior](posterior-kernel-le-posterior-kernel-map.md)
- [The M-step keeps every observed set of positive mass](sum-mem-map-step-pos.md)
- [The observed-data posterior is nondecreasing along EM iterates](monotone-posterior-kernel-iterate.md)
