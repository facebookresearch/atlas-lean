# AEP and typical sets (finite iid)

For i.i.d. $X_1, \dots, X_n$ with law $p$ on a finite alphabet, $\varepsilon > 0$, base-2 logarithms, the [entropy](../entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/shannon-entropy.md) $H(p)$ in bits, and the typical
set $A_\varepsilon^{(n)}$ of strings with positive [product probability](../channel-coding/random-coding-bound-and-gallager-s-exponent/block-input-prob.md) $p^{\otimes n}(x^n)$ and $\lvert -\frac1n\log p^{\otimes n}(x^n)-H(p)\rvert\le\varepsilon$, using $z/0=0$ for the empty block:

1. $\Pr(X^n \in A_\varepsilon^{(n)}) \to 1$ as $n \to \infty$;
2. $\lvert A_\varepsilon^{(n)} \rvert \le 2^{n(H(p) + \varepsilon)}$ for every $n \ge 1$;
3. $\lvert A_\varepsilon^{(n)} \rvert \ge (1 - \varepsilon)\, 2^{n(H(p) - \varepsilon)}$ for every $n \ge 1$ with
   $\Pr(X^n \in A_\varepsilon^{(n)}) \ge 1 - \varepsilon$.

## Sources

- M. M. Wilde, *From Classical to Quantum Shannon Theory*, arXiv:1106.1445v8 (2019), Definition 14.2.3 and
  Properties 14.3.1 and 14.3.2, (14.13)–(14.15). <https://arxiv.org/pdf/1106.1445v8.pdf>
- J. Watrous, *The Theory of Quantum Information*, Cambridge University Press, 2018 (author copy), Definition 5.41 and
  Propositions 5.42 and 5.43. <https://cs.uwaterloo.ca/~watrous/TQI/TQI.pdf>
- C. E. Shannon, A mathematical theory of communication, Bell System Technical Journal 27 (1948), Theorem 3 (the
  probability statement). <https://onlinelibrary.wiley.com/doi/10.1002/j.1538-7305.1948.tb01338.x>
