# Converse of the Slepian–Wolf theorem

Let $\mathcal{X}$ and $\mathcal{Y}$ be finite sets and let $p$ be a probability mass function on
$\mathcal{X} \times \mathcal{Y}$, the joint law of a pair $(X, Y)$, with marginals $p_X$ and $p_Y$.
In bits, let $H(X, Y)$ be the Shannon entropy of $p$ and let

$$H(X \mid Y) = -\sum_{x, y} p(x, y) \log_2 \frac{p(x, y)}{p_Y(y)}, \qquad
H(Y \mid X) = -\sum_{x, y} p(x, y) \log_2 \frac{p(x, y)}{p_X(x)},$$

where every term with $p(x, y) = 0$ is $0$. If a rate pair $(R_1, R_2)$ is achievable for $p$ by
[distributed source codes](distributed-lossless-source-codes.md) (two separate encoders, one joint
decoder, error probability tending to $0$), then

$$R_1 \ge H(X \mid Y), \qquad R_2 \ge H(Y \mid X), \qquad R_1 + R_2 \ge H(X, Y).$$

## Remarks

The source's claims beyond the statement above. Polyanskiy and Wu prove a stronger converse: for a
rate pair outside the region given by these three inequalities, the least error probability of codes
whose two encoders output $nR_1$ and $nR_2$ bits tends to $1$ as $n \to \infty$ (Theorem 11.16 and its
proof, pp. 225–226).

## Depends on

- [Distributed lossless source codes and achievable rate pairs](distributed-lossless-source-codes.md)
- [Shannon entropy](../../entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/shannon-entropy.md)
- [Conditional entropy of a finite joint law](../../entropy-and-mutual-information/conditional-entropy-and-mutual-information/finite-conditional-entropy.md)

## Proof depends on

- [Fano's inequality for finite joint laws with zero probabilities](../../information-inequalities/fano-s-inequality/fano-inequality-zero-probabilities.md)
- [Entropy of a product distribution on words](../../../Dynamics/ergodic-theory/kolmogorov-sinai-entropy/sum-neg-mul-log-prod.md)
- [Chain rule for entropy](../../entropy-and-mutual-information/conditional-entropy-and-mutual-information/shannon-entropy-eq-add-finite-conditiona.md)
- [Conditioning does not increase entropy](../../entropy-and-mutual-information/conditional-entropy-and-mutual-information/finite-conditional-entropy-le.md)
- [Entropy is at most the logarithm of the alphabet size](../../entropy-and-mutual-information/finite-information-measures-agreement-with-mathl/shannon-entropy-le-logb-card.md)

## Sources

- A. El Gamal and Y.-H. Kim, *Lecture Notes on Network Information Theory*, arXiv:1001.3404v4 (2010),
  Lecture Notes 11: the converse, pp. 11-4 and 11-5; the statement of the theorem, p. 11-9.
  <https://arxiv.org/pdf/1001.3404v4> The arXiv listing (v5) states that the
  notes were converted into the book A. El Gamal and Y.-H. Kim, *Network Information Theory*, Cambridge
  University Press, 2011 (not read; unverified).
- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, Cambridge University Press, 2025,
  Theorem 11.16 and the converse part of its proof, pp. 225–226, in the stronger form described under
  Remarks; author's copy (prepublication edition of 16 August 2024):
  <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>
- D. Slepian and J. K. Wolf, *Noiseless coding of correlated information sources*, IEEE Transactions on
  Information Theory 19(4) (1973), pp. 471–480 (not read; unverified). El Gamal and Kim credit the
  theorem to this paper (p. 11-9, reference [1]); Polyanskiy and Wu credit to it the form with side
  information at the decoder, Theorem 11.13 and Corollary 11.14 (p. 223).
