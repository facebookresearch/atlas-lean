# Score, information and the most informative item in the two-parameter logistic model

Let $J$ be a finite nonempty set of items with discriminations $a_j > 0$ and difficulties $b_j$, let $p_j(\theta) = \sigma(a_j(\theta - b_j))$ with $\sigma(x) = 1/(1 + e^{-x})$, and let the responses $(Y_j)_{j \in J}$ be independent given $\theta$ with $P(Y_j = 1 \mid \theta) = p_j(\theta)$, so their law is the product of these Bernoulli laws. The derivative in $\theta$ of the log-likelihood is the score $\sum_j a_j(Y_j - p_j(\theta))$, which has mean $0$ under this product law, and the Fisher information is $I(\theta) = \sum_j a_j^2p_j(\theta)(1 - p_j(\theta)) > 0$, the variance of the score. For any fixed ability value $\hat\theta$ and finite nonempty set $E \subseteq J$ of eligible items, some $j \in E$ maximizes the item information $a_j^2p_j(\hat\theta)(1 - p_j(\hat\theta))$. Here $\hat\theta$ is any fixed value: existence of a maximum-likelihood ability estimate, unbiasedness, asymptotic distributions and confidence statements are not claimed.

## Depends on

- [Two-parameter logistic model](../../item-response-and-measurement-models/item-response-models/two-parameter-logistic-model.md): the product of the Bernoulli laws with success probabilities $p_j(\theta)$.
- [The σ-algebra on a binary response](../../../../MeasureTheory/measurable-spaces/constructions-of-measurable-spaces/bool-measurable-space.md): the power set of $\{0,1\}$.
- [Product σ-algebra of a family of measurable spaces](../../../../MeasureTheory/measurable-spaces/constructions-of-measurable-spaces/measurable-space-pi.md): the σ-algebra on the response patterns $\{0,1\}^J$.
- [Logistic function](../../../../StatisticalMechanics/random-cluster-model/convexity-of-the-free-energy-and-edge-densities/fsc-logistic.md): the function $\sigma$, which [equals $1/(1 + e^{-x})$](../../../../StatisticalMechanics/random-cluster-model/convexity-of-the-free-energy-and-edge-densities/fsc-logistic-eq-sigmoid.md).
- [Log-likelihood of the ability](../../item-response-and-measurement-models/item-response-models/two-plability-log-likelihood.md): the log-likelihood.
- [Score of the ability in the two-parameter logistic model](../../item-response-and-measurement-models/item-response-models/two-plability-score.md): the score as a function of the ability.
- [Score vector of a parametric family](../fisher-information-and-the-cram-r-rao-bound/likelihood-inference-with-a-vector-parameter/score.md): the score, here with a real parameter.
- [Expected value of a random variable](../../../foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md): the mean.
- [Fisher information](../fisher-information-and-the-cram-r-rao-bound/fisher-information.md): the information $I(\theta)$.
- [Variance under a finite weight](../../../moments/finite-probability-moments-least-squares-and-mod/variance.md): the variance, under the product law on the finite set $\{0, 1\}^J$.

## Proof depends on

- [The derivative of the log-likelihood is the score](../../item-response-and-measurement-models/item-response-models/two-plability-log-likelihood-has-deriv-a.md): the log-likelihood has the score as derivative at every $\theta$.
- [Score of the two-parameter logistic model](../../item-response-and-measurement-models/item-response-models/item-score/two-pl-score-eq-sum.md): the score is $\sum_j a_j(Y_j - p_j(\theta))$.
- [Law of the two-parameter logistic response pattern](../../item-response-and-measurement-models/item-response-models/item-score/two-pl-law-of-eq-to-measure.md): the law with density the pattern probabilities is the product law.
- [The 2PL score has mean zero](../../item-response-and-measurement-models/item-response-models/item-score/integral-vector-score-two-pl.md): the score has mean $0$.
- [Test information of the two-parameter logistic model](../../item-response-and-measurement-models/item-response-models/item-information/vector-fisher-information-two-pl.md): the information is $\sum_j a_j^2p_j(\theta)(1 - p_j(\theta))$, it is the Fisher information, and it is positive.
- [Variance of a projected score](../fisher-information-and-the-cram-r-rao-bound/likelihood-inference-with-a-vector-parameter/variance-inner-score.md): the variance of the score is the information.
- [Every finite type is countable](../../../../SetTheory/sets-functions-relations/countable-sets/finite-to-countable.md): the item set $J$ is at most countable.
- [Countability of the Boolean type](../../../../SetTheory/sets-functions-relations/countable-sets/bool-countable.md): each response takes values in the countable set $\{0,1\}$.
- [Finite products of countable types are countable](../../../../SetTheory/sets-functions-relations/countable-sets/countable-finite-product.md): countability of the pattern space $\{0,1\}^J$.
- [Measurable singletons in the Boolean space](../../../../MeasureTheory/measurable-spaces/constructions-of-measurable-spaces/bool-measurable-singletons.md): the two singleton events for one response.
- [Measurable singletons in a countable product](../../../../MeasureTheory/measurable-spaces/constructions-of-measurable-spaces/pi-measurable-singletons.md): measurability of each singleton pattern event $\{y\}$ for $y\in\{0,1\}^J$.
- [Countable spaces with measurable singletons are discrete](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/discrete-of-countable-singletons.md): every subset of $\{0,1\}^J$ is measurable for the product σ-algebra.
- [Every function on a discrete measurable space is measurable](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-of-discrete.md): the score is measurable.
- [Functions of a finite-valued random variable are square integrable](../../../hypothesis-testing/score-wald-and-likelihood-ratio-tests/pearson-s-chi-square-goodness-of-fit-test/mem-lp-comp-of-discrete.md): the score is square integrable under the product law.
- [The identity map has the law of its measure](../../../foundations/laws-of-random-variables-and-identical-distribut/has-law-id.md): the identity map of $\{0, 1\}^J$ has the product law.
- [Variance against a finite PMF is a finite variance](../../../moments/finite-probability-moments-least-squares-and-mod/variance-to-measure-eq.md): that variance is the variance under the finite weights of the product law.
- [A function on a nonempty finite set attains its maximum](../../../../SetTheory/finite-sets/bounds-and-extrema-of-finite-sets/exists-max-image.md): some $j \in E$ maximizes the item information.

## Expansion

- A settled source that states this result as given. F. M. Lord, *Applications of Item Response Theory to Practical Testing Problems*, Lawrence Erlbaum, 1980, which Chang and Ying cite for likelihood inference on the ability and, in its Chapter 10, for the maximum-information choice, is a lead.

## Sources

- H.-H. Chang and Z. Ying, "Nonlinear sequential designs for logistic item response theory models with applications to computerized adaptive tests", *The Annals of Statistics* 37(3) (2009), 1466–1488: the two-parameter logistic model, (1.3), p. 1467; the item information (1.4) and the choice of the item that maximizes it at the current ability estimate, p. 1468; the two-parameter logistic item information (3.1) and the likelihood equation (3.3), p. 1471; the information of $n$ items (3.5), p. 1472; the conditional variance $a_k^2G(a_k(\theta - b_k))\bar G(a_k(\theta - b_k))$ of $a_k[Y_k - G(a_k(\theta - b_k))]$ in the proof of Theorem 2, p. 1475.
- F. B. Baker, *The Basics of Item Response Theory*, 2nd ed., ERIC Clearinghouse on Assessment and Evaluation, 2001: the ability estimation equation [5-1], p. 86; the test information as the sum of the item informations [6-2], p. 109; the two-parameter logistic item information $a_i^2P_i(\theta)Q_i(\theta)$ [6-3], p. 111.
