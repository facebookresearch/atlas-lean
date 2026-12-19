# Fano's inequality for finite joint laws with zero probabilities

Let $\alpha$ and $\beta$ be finite sets with $|\alpha| \ge 2$, and let $p$ be a probability mass
function on $\alpha \times \beta$, the joint law of a pair $(X, Y)$; some values $p(a, b)$ may be $0$.
Let $g : \beta \to \alpha$ be an estimator of $X$ from $Y$. Put $p_Y(b) = \sum_{a} p(a, b)$, let

$$P_e = \sum_{b \in \beta} \sum_{a \ne g(b)} p(a, b)$$

be the probability that $g(Y) \ne X$, and let

$$H(X \mid Y) = -\sum_{a, b} p(a, b) \log_2 \frac{p(a, b)}{p_Y(b)}$$

be the conditional entropy in bits, where every term with $p(a, b) = 0$ is $0$. Then

$$H(X \mid Y) \le -P_e \log_2 P_e - (1 - P_e) \log_2 (1 - P_e) + P_e \log_2 (|\alpha| - 1),$$

with $0 \log_2 0 = 0$, so the binary entropy term is $0$ when $P_e = 0$ or $P_e = 1$.

## Remarks

The source's claims beyond the statement above. Polyanskiy and Wu allow an arbitrary observation $Y$
and a randomized estimator, and they also bound $I(X; Y)$ from below by
$(1 - P_e) \log \frac{1}{P_{\max}} - h(P_e)$, where $P_{\max}$ is the largest value of the law of $X$
and $h$ is the binary entropy (Theorem 3.12, (3.19), p. 57).

[Fano's inequality, general form](fano-inequality-general.md) states the bound in nats under the extra
assumption that every $p(a, b)$ is positive.

## Depends on

- [Conditional entropy of a finite joint law](../../entropy-and-mutual-information/conditional-entropy-and-mutual-information/finite-conditional-entropy.md)

## Proof depends on

- [Chain rule for entropy](../../entropy-and-mutual-information/conditional-entropy-and-mutual-information/shannon-entropy-eq-add-finite-conditiona.md)
- [Conditioning does not increase entropy](../../entropy-and-mutual-information/conditional-entropy-and-mutual-information/finite-conditional-entropy-le.md)
- [Entropy is at most the logarithm of the alphabet size](../../entropy-and-mutual-information/finite-information-measures-agreement-with-mathl/shannon-entropy-le-logb-card.md)

## Sources

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, Cambridge University Press, 2025,
  Theorem 3.12, (3.18), p. 57, which holds for every joint law of $X$ and $Y$ with $|\alpha| < \infty$,
  zero probabilities included; author's copy (prepublication edition of 16 August 2024):
  <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>
- M. M. Wilde, *From Classical to Quantum Shannon Theory*, arXiv:1106.1445v8 (2019), Theorem 10.7.3,
  (10.79), pp. 305–306: for any random variables $X \to Y \to \hat{X}$ with $X$ on a finite alphabet,
  $H(X \mid Y) \le h_2(p_e) + p_e \log (|\mathcal{X}| - 1)$ with $p_e = \Pr[\hat{X} \ne X]$, logarithms
  to base 2 and $0 \log 0 = 0$ for outcomes of probability zero (Section 10.1, pp. 288–289).
  <https://arxiv.org/pdf/1106.1445v8.pdf>
- Y. Polyanskiy and Y. Wu, *Lecture notes on information theory*, MIT 6.441, Spring 2016,
  [MIT OpenCourseWare](https://ocw.mit.edu/courses/6-441-information-theory-spring-2016/5d8f16adc3385c9ff2975b121bd620e4_MIT6_441S16_course_notes.pdf),
  Theorem 5.3, (5.6), p. 54: the same bound for $|\mathcal{X}| = M < \infty$ and any $X \to Y \to \hat{X}$.
