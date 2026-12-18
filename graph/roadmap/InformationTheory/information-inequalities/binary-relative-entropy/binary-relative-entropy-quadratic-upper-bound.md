# Quadratic upper bound on the binary relative entropy

For all reals $\delta$ and $\varepsilon$ with $0 < \delta \le \frac12$ and $0 \le \varepsilon \le 1 - 2\delta$,

$$
\delta \log_2 \frac{\delta}{\delta + \varepsilon} + (1 - \delta) \log_2 \frac{1 - \delta}{1 - \delta - \varepsilon} \le \frac{\varepsilon^2}{\delta \log 2},
$$

where $\log$ is the natural logarithm; equivalently, the [binary relative entropy](binary-relative-entropy.md) in nats satisfies

$$
\mathrm{kl}(\delta \,\|\, \delta + \varepsilon) = \delta \log \frac{\delta}{\delta + \varepsilon} + (1 - \delta) \log \frac{1 - \delta}{1 - \delta - \varepsilon} \le \frac{\varepsilon^2}{\delta}.
$$

## Remarks

The source's claims beyond the statement above. Lemma 20 reads: "For any $0 \le \delta \le \frac12$ and $\varepsilon \le 1 - 2\delta$ we have" this inequality (Appendix E, p. 1598). Its proof begins: "We show that $h_\delta(\varepsilon) \ge 0$ for $\delta \le \frac12$ and $0 \le \varepsilon \le \varepsilon_0$, where $\varepsilon_0 := \frac12 - \delta + \frac12\sqrt{1 - 2\delta}$." (p. 1598).

## Depends on

- [Binary relative entropy](binary-relative-entropy.md)
- [Binary Relative Entropy eq of Real](binary-relative-entropy-eq-of-real.md)

## Proof depends on

None.

## Sources

- T. Jaksch, R. Ortner and P. Auer, "Near-optimal Regret Bounds for Reinforcement Learning", *Journal of Machine Learning Research* 11 (2010), 1563–1600, [PDF](https://www.jmlr.org/papers/volume11/jaksch10a/jaksch10a.pdf): Appendix E, Lemma 20 and its proof, p. 1598.
