# Likelihood and maximum likelihood estimators
- [Logistic and softmax regression](logistic-and-softmax-regression/README.md)

- [Maximum likelihood for Bernoulli samples](bernoulli-mle/README.md)
- [Consistency of maximum likelihood](consistency-of-maximum-likelihood/README.md)
- [Estimating equations and misspecified models](estimating-equations-and-misspecified-models/README.md)

## Bernoulli likelihood is maximized at the sample proportion
The [Poisson likelihood of an observed count](../../../../Biology/statistical-genetics/variant-calling-and-interpretation/gene-constraint-scores-pli-and-loeuf/poisson-lik.md), its [positivity](../../../../Biology/statistical-genetics/variant-calling-and-interpretation/gene-constraint-scores-pli-and-loeuf/poisson-lik-pos.md) and its [recursion](../../../../Biology/statistical-genetics/variant-calling-and-interpretation/gene-constraint-scores-pli-and-loeuf/poisson-lik-succ.md) are stated with gene constraint scores.
## Definition

- [Normalized density family](normalized-density-family.md)
- [Pushforward of a probability mass function](pushforward-of-a-probability-mass-function.md)

## Likelihood and maximum likelihood

- [Normalized density families are determined by their densities](ext.md)
- [Population law](law.md)
- [Population laws are probability measures](is-probability-measure-law.md)
- [Likelihood of an iid sample](iid-likelihood.md)
- [Likelihood of the empty sample](iid-likelihood-nil.md)
- [Maximum likelihood estimator](is-maximum-likelihood-estimator.md)
- [Characterization of maximum likelihood estimators](is-maximum-likelihood-estimator-iff.md)
- [Induced likelihood](induced-likelihood.md)
- [Normal location family with fixed variance](gaussian-mean-family.md)
- [The sample mean maximizes the normal likelihood with known variance](sample-mean-is-the-normal-mean-mle.md)
- [Score, information and the most informative item in the two-parameter logistic model](ability-estimation-in-the-two-parameter-logistic-model.md)
- [Affine invariance of the two-parameter logistic response law](affine-invariance-of-the-two-parameter-logistic-response-law.md)
- [Invariance of a finite-mixture two-parameter logistic model under a change of ability scale](scale-invariance-of-a-finite-mixture-two-parameter-logistic-model.md)
- [Linear linking of score scales](linear-linking-of-score-scales.md)
- [Equipercentile linking of score distributions](equipercentile-linking-of-score-distributions.md)


## Likelihood of independent Poisson counts

- [Poisson log-likelihood of counts](poisson-log-lik.md)
- [Probability of a count vector under independent Poisson laws](pi-poisson-measure-real-singleton.md)
- [The Poisson-random-field log-likelihood](log-pi-poisson-measure-real-singleton.md)

## Incidental parameters and latent structure

- [Neyman–Scott inconsistency for groups of any size](neyman-scott-incidental-parameter-inconsistency.md)
- [The Neyman–Scott problem](neyman-scott/README.md)
- [Hidden Markov and latent structure models](hidden-markov-and-latent-structure-models/README.md)

## Maximum likelihood estimate of a Poisson rate

- [The Poisson kernel is largest at the count](exp-neg-mul-pow-le.md)
- [Maximum likelihood estimate of a Poisson rate](sep-is-max-on-poisson-lik-mul.md)
- [No maximum likelihood estimate among positive rates for a zero count](exists-is-max-on-poisson-lik-mul-ioi-iff.md)

## Maximum likelihood for a bounded binomial size

- [Binomial size likelihood ratio](binomial-size-likelihood-ratio.md)
- [Is Max On binomial size iff](is-max-on-binomial-size-iff.md)
- [Is Max On binomial size iff floor](is-max-on-binomial-size-iff-floor.md)
- [Binomial size mle](binomial-size-mle.md)

## Maximum likelihood for a negative binomial mean with known size

- [Negative binomial likelihood of a common mean](nb-likelihood.md)
- [Mean-dependent part of a negative binomial block log-likelihood](nb-block-log-lik.md)
- [Profile negative binomial log-likelihood of a block](nb-profile-log-lik.md)
- [Log of the negative binomial mass function](log-neg-binomial-real-of-pos.md)
- [Log-likelihood of a common negative binomial mean](log-nb-likelihood.md)
- [The profile bounds the mean-dependent part](nb-block-log-lik-le-nb-profile-log-lik.md)
- [Log-likelihood at the sample mean](log-nb-likelihood-mean.md)
- [The likelihood at the sample mean is positive](nb-likelihood-mean-pos.md)
- [The sample mean maximizes the negative binomial likelihood](nb-likelihood-le-mean.md)
- [The sample mean is a maximum likelihood estimate](is-max-on-nb-likelihood-mean.md)
- [Additivity of the block log-likelihood at a common mean](nb-block-log-lik-add.md)
- [Pooling two blocks does not raise the profile log-likelihood](nb-profile-log-lik-add-le.md)

## EM for finite mixtures with nonnegative component weights

- [Responsibilities of a nonnegative finite mixture](responsibility.md)
- [Responsibilities as quotients](responsibility-apply.md)
- [Nonnegativity of responsibilities](responsibility-nonneg.md)
- [Responsibilities sum to one](sum-responsibility.md)
- [Responsibility of a single contributing component](responsibility-eq-one.md)
- [Responsibilities of proportional weights](responsibility-of-eq-const-mul.md)
- [Normalized weights form a probability vector](is-dist-normalize-weights-or-zero.md)
- [Gibbs' inequality with the zero-total convention](prod-rpow-le-prod-normalize-weights-or-z.md)
- [Gibbs' inequality, logarithmic form](sum-mul-log-le-sum-mul-log-normalize-wei.md)
- [Positivity of the responsibility-weighted geometric product](prod-prod-rpow-responsibility-pos.md)
- [EM minorization for nonnegative finite mixtures](prod-sum-mul-prod-prod-rpow-le.md)
- [EM ascent for nonnegative finite mixtures](prod-sum-mul-le-of-surrogate-le.md)

## Bayesian information criterion and integrated completed likelihood

- [Bayesian information criterion](bic.md)
- [Classification entropy of membership probabilities](classification-entropy.md)
- [Integrated completed likelihood criterion](icl.md)
- [ICL as BIC plus the sum of `t log t`](icl-eq-bic-add-sum-mul-log.md)
- [The classification entropy is nonnegative](classification-entropy-nonneg.md)
- [ICL is at most BIC](icl-le-bic.md)
- [Zero classification entropy means hard assignments](classification-entropy-eq-zero-iff.md)
- [ICL equals BIC exactly for hard assignments](icl-eq-bic-iff.md)
