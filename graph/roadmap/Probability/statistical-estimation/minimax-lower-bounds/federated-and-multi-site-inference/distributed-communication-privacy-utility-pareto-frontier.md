# Communication–privacy–utility Pareto frontier for distributed statistical estimation

Under simultaneous $b$-bit per-user communication and $\varepsilon$-local differential privacy constraints across $n$ sites with $\min(\varepsilon^2, \varepsilon, b) = o(d)$ and $n \min(\varepsilon^2, \varepsilon, b) > d$, the minimax squared $\ell_2$ risk for $d$-dimensional $\ell_2$-ball mean estimation scales as $\Theta(d / (n \min(\varepsilon^2, \varepsilon, b)))$.

Let $n \ge 1$, $d \ge 1$, $b \ge 1$, and $\varepsilon > 0$. Consider $n$ distributed clients, each holding one observation $X_i \in \mathbb{R}^d$ drawn i.i.d. from a distribution $P \in \mathcal{P}_2(1)$ supported on the unit Euclidean ball $\{x \in \mathbb{R}^d : \|x\|_2 \le 1\}$ with unknown mean $\theta(P) = \mathbb{E}_P[X]$. Each client $i$ applies a randomized channel $Q_i : \mathbb{R}^d \to \{0, 1\}^b$ that simultaneously satisfies:

1. **Communication constraint:** the output $Z_i = Q_i(X_i)$ uses at most $b$ bits;
2. **Local privacy constraint:** $Q_i$ is $\varepsilon$-locally differentially private ($Q_i(z \mid x) \le e^\varepsilon Q_i(z \mid x')$ for all $z \in \{0, 1\}^b$ and $x, x'$ in the unit ball).

Then, whenever $\min(\varepsilon^2, \varepsilon, b) = o(d)$ and $n \min(\varepsilon^2, \varepsilon, b) > d$, the joint communication–privacy minimax squared $\ell_2$ risk satisfies (Chen, Kairouz, and Özgür 2020, Theorem 2.2 in arXiv:2007.11707v3)

$$
\inf_{Q \in \mathcal{Q}_{\varepsilon, b}} \inf_{\hat{\theta}} \sup_{P \in \mathcal{P}_2(1)} \mathbb{E}\bigl[\|\hat{\theta}(Z_{1:n}) - \theta(P)\|_2^2\bigr] \asymp \frac{d}{n \min(\varepsilon^2,\, \varepsilon,\, b)}.
$$

## Depends on

- [Minimax rates for multidimensional mean estimation under local differential privacy](../differentially-private-minimax-theory/ldp-minimax-mean-estimation-rates.md)
- [Information-theoretic minimax lower bounds for communication-constrained distributed estimation](communication-constrained-distributed-minimax-lower-bound.md)

## Proof depends on

- [Minimax rates for multidimensional mean estimation under local differential privacy](../differentially-private-minimax-theory/ldp-minimax-mean-estimation-rates.md)
- [Information-theoretic minimax lower bounds for communication-constrained distributed estimation](communication-constrained-distributed-minimax-lower-bound.md)
- [SQKR upper bound for empirical mean estimation](sqkr-empirical-mean-upper-bound.md)
- [Statistical lower bound for mean estimation under communication and privacy constraints](statistical-mean-communication-privacy-lower-bound.md)
- [Communication and privacy lower bound for empirical mean estimation](empirical-mean-communication-privacy-lower-bound.md)
- [Statistical mean estimation without shared randomness](statistical-mean-without-shared-randomness.md)

## Sources

- W.-N. Chen, P. Kairouz, and A. Özgür, *Breaking the communication-privacy-accuracy trilemma*, Advances in Neural Information Processing Systems 33 (NeurIPS 2020), [NeurIPS](https://proceedings.neurips.cc/paper/2020/hash/222afbe0d68c61de60374b96f1d86715-Abstract.html), Section 2 and Theorems 1–3.
- W.-N. Chen, P. Kairouz, and A. Özgür, *Breaking the communication-privacy-accuracy trilemma*, IEEE Transactions on Information Theory 69 (2023), 1261–1281, [DOI:10.1109/TIT.2022.3218772](https://doi.org/10.1109/TIT.2022.3218772), Sections II–IV.
