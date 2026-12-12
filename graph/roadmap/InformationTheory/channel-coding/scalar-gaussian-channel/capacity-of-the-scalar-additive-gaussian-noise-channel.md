# Capacity of the scalar additive Gaussian noise channel

Let $N > 0$ and $P \ge 0$. Let $K_N$ be the channel kernel that sends $x \in \mathbb R$ to the normal law $\mathcal N(x, N)$, the law of
$x + Z$ for $Z$ with law $\mathcal N(0, N)$, and for a probability law $p$ on $\mathbb R$ let $p \otimes K_N$ be the joint law of input and
output, with mutual information $I(p \otimes K_N)$ in bits, a value in $[0, \infty]$. Then

$$\sup\Big\{ I(p \otimes K_N) : p \text{ a probability law on } \mathbb R,\ \int x^2 \, dp(x) \le P \Big\} = \tfrac12 \log_2\Big(1 + \frac{P}{N}\Big),$$

the supremum running over all such laws, centered or not.

## Remarks

In the source (Polyanskiy and Wu, Section 20.3), the stationary AWGN channel is $Y = X + Z$ with $Z \sim \mathcal N(0, \sigma^2)$
independent of $X$ and the power constraint $\mathbb E X^2 \le P$ (Definition 20.10), and its information capacity, the supremum of
$I(X; X + Z)$ over the laws of $X$ with $\mathbb E X^2 \le P$, is $\tfrac12 \log(1 + P/\sigma^2)$ (Theorem 20.11, (20.4)). If $X$ has law $p$
and is independent of $Z$, the pair $(X, X + Z)$ has law $p \otimes K_N$, so the supremum above is the source's. Theorem 20.11 also
equates the information capacity with the operational capacity of the channel, which is not stated here: this is a statement
about mutual information, not a coding theorem. For the complex AWGN channel Theorem 20.11 gives $\log(1 + P/\sigma^2)$, which is not stated here either.

The supremum is attained. The centered normal law $\mathcal N(0, P)$ gives exactly $\tfrac12 \log_2(1 + P/N)$ bits, and by the Gaussian
saddle point (Polyanskiy and Wu, Theorem 5.11) it is the only law that does when $P > 0$; for $P = 0$ the only admissible law is the
point mass at $0$, which gives $0$.

## Informally uses

- [Differential entropy and Gaussian maximum entropy](../differential-entropy-and-gaussian-maximum-entropy.md): in the classical
  proof of the bound, the output $X + Z$ has second moment at most $P + N$, so its differential entropy is at most
  $\tfrac12 \log(2\pi e (P + N))$, that of $\mathcal N(0, P + N)$ (Polyanskiy and Wu, Theorem 2.8, (2.20) with $d = 1$).
- [Mutual information of the Gaussian channel as a difference of entropies](awgn-mutual-information-as-entropy-difference.md): in the same proof, the
  mutual information is written as $h(X + Z) - h(Z)$ (Polyanskiy and Wu, Theorem 3.4(d), with the shift step of Example 3.2).

## Sources

- T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 2nd edition, Wiley, 2006, Chapter 9 (the Gaussian channel).
- C. E. Shannon, "A mathematical theory of communication", *Bell System Technical Journal* 27:379–423 and 623–656, 1948.
- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, Cambridge University Press, 2025 (author draft),
  Section 20.3, Definition 20.10 and Theorem 20.11, (20.4), with the information capacity as the supremum of $I(X; X + Z)$ over
  $\mathbb E X^2 \le P$ in its proof and the Gaussian saddle point, Theorem 5.11, for the capacity-achieving input;
  Theorem 2.8, (2.20), and Theorem 3.4(d) with Example 3.2, for the two steps under informal uses. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>
