# Two-groups model and local false discovery rates

## The two-groups model

- [Two-groups model](two-groups-model.md)
- [Mixture density of the two-groups model](mixture-density.md)
- [Law of a null z-value](null-law.md)
- [Law of a non-null z-value](alt-law.md)
- [Joint law of null indicator and z-value](joint-law.md)
- [Local false discovery rate](local-fdr.md)
- [Tail-area false discovery rate](tail-fdr.md)
- [Mixture density is nonnegative](mixture-density-nonneg.md)
- [Null part of the mixture is dominated by the mixture](mul-f-le-mixture-density.md)
- [Mixture density is measurable](measurable-mixture-density.md)
- [Mixture density is integrable](integrable-mixture-density.md)
- [Local false discovery rate is measurable](measurable-local-fdr.md)
- [Local fdr times mixture density equals the null part](local-fdr-mul-mixture-density.md)
- [Local false discovery rate is nonnegative](local-fdr-nonneg.md)
- [Local false discovery rate is at most one](local-fdr-le-one.md)
- [Null law as the integral of the null density](null-law-apply.md)
- [Non-null law as the integral of the non-null density](alt-law-apply.md)
- [Joint probability of a null case in a set](joint-law-null-prod.md)
- [Joint probability of a non-null case in a set](joint-law-alt-prod.md)
- [z-value has the mixture law](joint-law-univ-prod.md)
- [Marginal z-value law of the joint law is the mixture](map-snd-joint-law.md)
- [Null probability as an integral of the local fdr](joint-law-null-prod-eq-lintegral-local-f.md)
- [Local fdr is the posterior null probability](cond-exp-null-eq-local-fdr.md)
- [Tail-area fdr is the posterior null probability given a region](cond-null-eq-tail-fdr.md)
- [Tail-area fdr is the average local fdr over the region](tail-fdr-eq-set-integral-local-fdr.md)

## Storey's positive false discovery rate for i.i.d. tests

- [True-null set of a test outcome vector](null-set.md)
- [Rejection set of a test outcome vector](rejected-set.md)
- [Probability of a test outcome vector](outcome-weight.md)
- [Storey's positive false discovery rate](positive-fdr.md)
- [Storey's theorem: pFDR is a posterior null probability](positive-fdr-eq.md)
- [Law of a test's null and rejection pair](pair-law.md)
- [Storey's theorem in the two-groups model](positive-fdr-pair-law-eq-tail-fdr.md)

## Storey's estimator of the null proportion

- [Storey's estimator of the null proportion](storey-pi0.md)
- [Conservative bias of Storey's null proportion estimator](le-integral-storey-pi0.md)

## Storey's q-value

- [Storey's q-value](q-value.md)
- [q-value is at most the pFDR of the smallest region](q-value-le.md)
- [q-value is monotone in the statistic](monotone-q-value.md)
- [q-value equals the pFDR when the pFDR is monotone](q-value-eq-of-monotone.md)

## The beta-uniform mixture of p-values and its log-likelihood-ratio score

- [Beta-uniform mixture density](bum-density.md)
- [Beta-uniform mixture log-likelihood](bum-log-lik.md)
- [Maximum-likelihood estimate of the beta-uniform mixture](is-bummle.md)
- [Beta-uniform mixture as a two-groups model](bum-model.md)
- [Adjusted log-likelihood-ratio score](bum-score.md)
- [Beta(a, 1) density](beta-pdfreal-shape-one.md)
- [Mixture density of the two-groups form](mixture-density-bum-model.md)
- [Laws of the two components](bum-model-null-law-alt-law.md)
- [The mixture density is positive](bum-density-pos.md)
- [Distribution function of the mixture](integral-bum-density.md)
- [A maximum-likelihood estimate has nonnegative log-likelihood](nonneg-bum-log-lik.md)
- [The score is the shifted log-likelihood ratio](bum-score-eq-log-div.md)
- [The score as a difference of log density ratios](bum-score-eq-llr-sub.md)
- [Positive scores mark P-values smaller than the threshold](bum-score-pos-iff.md)
- [Negative scores mark P-values larger than the threshold](bum-score-neg-iff.md)
- [The signal density tends to the uniform density as `a → 1`](tendsto-beta-pdfreal-shape-nhds-one.md)
- [The score tends to zero as `a → 1`](tendsto-bum-score-nhds-one.md)
- [The score tends to `-∞` as `τ → 0⁺`](tendsto-bum-score-nhds-gt-zero.md)
- [All scores become positive as `τ → 1`](eventually-bum-score-pos-nhds-one.md)
- [Expected score under the uniform law](integral-bum-score.md)
- [When the expected score is negative](integral-bum-score-neg-iff.md)

## Posterior expected false discovery rate and its largest controlled call set

- [Posterior Expected FDR](posterior-expected-fdr.md)
- [First Calls](first-calls.md)
- [Bayes FDRCount](bayes-fdrcount.md)
- [Posterior expectation of the false discovery proportion](integral-false-discovery-proportion.md)
- [Card first Calls](card-first-calls.md)
- [The first calls have the smallest total](sum-first-calls-le-sum.md)
- [Running means of sorted error probabilities are nondecreasing](posterior-expected-fdr-first-calls-mono.md)
- [The largest call set with controlled posterior expected FDR](bayes-fdrcount-spec.md)

## Related topics

- [Benjamini–Hochberg procedure](../multiple-testing/benjamini-hochberg-procedure/README.md): the frequentist false discovery rate control whose Bayesian reading is the tail-area false discovery rate $\operatorname{Fdr}$ (Efron 2008, Section 2).
- [Knockoff filter](../multiple-testing/knockoff-filter/README.md): Barber and Candès's false discovery rate control for variable selection in regression.
- [Valid p-values and false discovery proportion](../multiple-testing/valid-p-values-and-false-discovery-proportion/README.md): the false discovery proportion whose expectation is the false discovery rate.
- [Empirical Bayes and Tweedie's formula](../../bayesian-statistics/empirical-bayes-and-tweedie-s-formula/README.md): empirical Bayes estimation in the same normal-means setting, where the marginal density of the z-values again carries the Bayes rule.
