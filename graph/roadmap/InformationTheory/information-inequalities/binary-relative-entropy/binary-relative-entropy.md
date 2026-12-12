# Binary relative entropy

For $q, p \in [0,1]$, the *binary relative entropy* in nats is the [relative entropy of measures](../../entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/kl-div.md) (Kullback–Leibler divergence)

$$
\mathrm{kl}(q \,\|\, p) = D\big(\mathrm{Ber}(q) \,\|\, \mathrm{Ber}(p)\big) \in [0, \infty]
$$

of the Bernoulli law $\mathrm{Ber}(q)$ with respect to the Bernoulli law $\mathrm{Ber}(p)$, where $\mathrm{Ber}(r)$ is the law on the two outcomes true and false that gives probability $r$ to true and $1 - r$ to false. Its value is $\infty$ when $\mathrm{Ber}(q)$ gives positive probability to an outcome to which $\mathrm{Ber}(p)$ gives probability $0$.

## Sources

- T. M. Cover and J. A. Thomas, "Elements of Information Theory", Wiley-Interscience, 2nd ed., 2006.
