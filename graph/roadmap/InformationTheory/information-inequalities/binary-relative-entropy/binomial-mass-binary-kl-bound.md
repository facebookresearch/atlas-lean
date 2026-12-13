# Binomial probabilities are bounded by the exponential of binary relative entropy

For every $p \in [0,1]$ and integers $0 \le k \le m$ with $m \ge 1$,

$$
\binom{m}{k} p^k (1-p)^{m-k} \le \exp\Big(-m\, \mathrm{kl}\Big(\frac{k}{m} \,\Big\|\, p\Big)\Big),
$$

where $\mathrm{kl}$ is the binary relative entropy in nats.

## Sources

- T. M. Cover and J. A. Thomas, "Elements of Information Theory", Wiley-Interscience, 2nd ed., 2006.
