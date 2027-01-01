# Achievability in the Slepian–Wolf theorem

Let $\mathcal{X}$ and $\mathcal{Y}$ be finite sets and let $p$ be a probability mass function on
$\mathcal{X} \times \mathcal{Y}$, the joint law of a pair $(X, Y)$, with marginals $p_X$ and $p_Y$.
In bits, let $H(X, Y)$ be the Shannon entropy of $p$ and let

$$H(X \mid Y) = -\sum_{x, y} p(x, y) \log_2 \frac{p(x, y)}{p_Y(y)}, \qquad
H(Y \mid X) = -\sum_{x, y} p(x, y) \log_2 \frac{p(x, y)}{p_X(x)},$$

where every term with $p(x, y) = 0$ is $0$. Every rate pair $(R_1, R_2)$ with

$$R_1 > H(X \mid Y), \qquad R_2 > H(Y \mid X), \qquad R_1 + R_2 > H(X, Y)$$

is achievable for $p$ by [distributed source codes](distributed-lossless-source-codes.md): there are codes with two separate encoders and one
joint decoder, one code for each block length $n \ge 1$, whose error probabilities tend to $0$.

## Remarks

The source's claims beyond the statement above. El Gamal and Kim prove the statement by random
binning: every sequence of each source gets an independent, uniformly random bin index, each encoder
sends the bin index of its block, and the decoder looks for the unique pair in the two bins that is
jointly typical (pp. 11-16 to 11-19), with joint typicality defined through the
empirical frequencies of symbol pairs (Lecture Notes 2, p. 2-17). They note that the
same statement fails in general for zero-error coding with variable-length codes (p. 11-19), and they
state the extension to $k$ sources: the optimal rate region is the set of rate tuples in which, for
every subset $S$ of the sources, the rates of the sources in $S$ add up to at least the conditional
entropy of those sources given all the others (Theorem 3, p. 11-32).

## Depends on

- [Distributed lossless source codes and achievable rate pairs](distributed-lossless-source-codes.md)
- [Shannon entropy](../../entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/shannon-entropy.md)
- [Conditional entropy of a finite joint law](../../entropy-and-mutual-information/conditional-entropy-and-mutual-information/finite-conditional-entropy.md)

## Proof depends on

- [Joint typicality (finite iid)](../joint-typicality.md)
- [Chain rule for entropy](../../entropy-and-mutual-information/conditional-entropy-and-mutual-information/shannon-entropy-eq-add-finite-conditiona.md)

## Sources

- A. El Gamal and Y.-H. Kim, *Lecture Notes on Network Information Theory*, arXiv:1001.3404v4 (2010),
  Lecture Notes 11: the statement of the theorem, p. 11-9; achievability, pp. 11-16 to 11-19.
  <https://arxiv.org/pdf/1001.3404v4> The arXiv listing (v5) states that the
  notes were converted into the book A. El Gamal and Y.-H. Kim, *Network Information Theory*, Cambridge
  University Press, 2011 (not read; unverified).
- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, Cambridge University Press, 2025,
  Theorem 11.16 and the achievability part of its proof, pp. 225–226, for codes whose two encoders
  output $nR_1$ and $nR_2$ bits; author's copy (prepublication edition of 16 August 2024):
  <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>
- D. Slepian and J. K. Wolf, *Noiseless coding of correlated information sources*, IEEE Transactions on
  Information Theory 19(4) (1973), pp. 471–480 (not read; unverified). El Gamal and Kim credit the
  theorem to this paper (p. 11-9, reference [1]); Polyanskiy and Wu credit to it the form with side
  information at the decoder, Theorem 11.13 and Corollary 11.14 (p. 223).
- T. M. Cover, *A proof of the data compression theorem of Slepian and Wolf for ergodic sources*, IEEE
  Transactions on Information Theory 21(2) (1975), pp. 226–228 (not read; unverified). El Gamal and Kim
  credit the random-binning proof to this paper (p. 11-16).
