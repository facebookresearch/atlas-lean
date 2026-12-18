# External-contour probabilities are bounded by products of contour weights

In a restricted Pirogov–Sinai finite-volume Gibbs measure, prescribing compatible external contours costs at most the product of their contour weights.

Use the range-one contour model and restricted Gibbs distribution

$$
\mu^q_{\Lambda;\Phi}(\omega)
 =\frac{e^{-\beta H_{\Lambda;\Phi}(\omega)}}{Z^q_\Phi(\Lambda)},
\qquad \omega\in\Omega^q_\Lambda.
$$

Let $\Lambda$ be finite and $c$-connected. Let $\gamma'_1,\ldots,\gamma'_k$ be pairwise compatible contours of type $q$, each lying in the exterior of every other one, with

$$
d_\infty(\operatorname{supp}\gamma'_i,\Lambda^c)>1.
$$

**Lemma (external-contour probability bound).** If $\Gamma'$ is the family of external contours of the sampled configuration, then

$$
\mu^q_{\Lambda;\Phi}
 \bigl(\Gamma'\supset\{\gamma'_1,\ldots,\gamma'_k\}\bigr)
 \le \prod_{i=1}^k w^q(\gamma'_i).
$$

## Depends on

- [Pirogov–Sinai contour partition function as a polymer model](pirogov-sinai-contour-polymer-representation.md): restricted measures, external contours, and recursively defined weights

## Proof depends on

- [Pirogov–Sinai contour partition function as a polymer model](pirogov-sinai-contour-polymer-representation.md): factorization after fixing the prescribed external contours

## Sources

- S. Friedli and Y. Velenik, *Statistical Mechanics of Lattice Systems*, Cambridge University Press, 2017, Chapter 7, Lemma 7.26 and equation (7.36), [public Chapter 7 PDF](https://www.unige.ch/~velenik/smbook/Pirogov-Sinai_Theory.pdf), [doi:10.1017/9781316882603](https://doi.org/10.1017/9781316882603).
