# Mutual information of a joint probability measure

Let $\mu$ be a probability measure on
the product $X \times Y$ of two measurable spaces, with marginals $\mu_X$ and $\mu_Y$. The mutual
information of $\mu$, in bits and possibly infinite, is

$$I(\mu) = \frac{D_{\mathrm{KL}}(\mu \parallel \mu_X \otimes \mu_Y)}{\ln 2} \in [0, \infty],$$

where $D_{\mathrm{KL}}$ is the Kullback–Leibler divergence in nats.

Equivalently, $\ln 2 \cdot I(\mu) = D_{\mathrm{KL}}(\mu \parallel \mu_X \otimes \mu_Y)$ in $[0, \infty]$, including the value $+\infty$.

## Sources

- Y. Polyanskiy and Y. Wu, Lecture Notes on Information Theory, MIT OpenCourseWare 6.441 (Spring 2016), §2.3, Definition 2.3 (defines $I(X; Y) = D(P_{XY} \parallel P_X P_Y)$, not restricted to discrete variables).
