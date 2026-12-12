# Huxley's zero-density estimate for the Riemann zeta function

Huxley's zero-density theorem establishes a constant $c > 0$ such that $N(\sigma, T) \ll T^{(12/5)(1 - \sigma)} (\log T)^c$ uniformly for $\tfrac{1}{2} \le \sigma \le 1$ and $T \ge 2$, improving Ingham's exponent above $\sigma = \tfrac{3}{4}$.

There exist absolute constants $C > 0$ and $c > 0$ such that for every real $\sigma$ with $\tfrac{1}{2} \le \sigma \le 1$ and every real $T \ge 2$,

$$
N(\sigma, T) \le C\, T^{\frac{12}{5}(1 - \sigma)} (\log T)^c.
$$

Moreover, for every $\eta > 0$ there exists a positive constant $C(\eta)$ such that uniformly for $\tfrac{2}{3} \le \sigma \le 1$ and $T \ge 2$,

$$
N(\sigma, T) \ll_\eta \left(T^{(2 + \eta)(1 - \sigma)} + T^{\frac{3(1 - \sigma)}{3\sigma - 1}}\right) (\log T)^{C(\eta)}.
$$

## Depends on

- [Zero-density counting function $N(\sigma, T)$](zero-density-counting-function.md)

## Proof depends on

- [Zero-density counting function $N(\sigma, T)$](zero-density-counting-function.md)
- [Ingham's zero-density estimate for the Riemann zeta function](ingham-zero-density-estimate.md)
- [The Montgomery–Vaughan weighted large sieve](../../../../distribution-of-primes/sieve-methods/large-sieve/weighted-large-sieve.md)

## Expansion

Break the proof into (following Vaughan, Chapter 28, Theorem 28.1 equation (28.10) and Corollary 28.2 at $q = 1$, where $N_1(\sigma, 1, T) = 2 N(\sigma, T)$ by conjugate symmetry): (1) classifying nontrivial zeros $\rho = \beta + i\gamma$ with $\beta \ge \sigma$ into Type I (large Dirichlet polynomial) and Type II (large Mellin integral) zeros via a mollified zero detector; (2) proving Huxley's interval-subdivision large-values estimate for Dirichlet polynomials using Halász–Montgomery duality and the mean-value theorem; (3) deducing the bound $N(\sigma, T) \ll_\eta (T^{(2+\eta)(1-\sigma)} + T^{3(1-\sigma)/(3\sigma - 1)})(\log T)^{C(\eta)}$ for $\tfrac{2}{3} \le \sigma \le 1$; and (4) combining with Ingham's bound on $[\tfrac{1}{2}, \tfrac{3}{4}]$ to obtain $N(\sigma, T) \ll T^{(12/5)(1 - \sigma)} (\log T)^c$ uniformly on $[\tfrac{1}{2}, 1]$.

## Sources

- M. N. Huxley, *On the difference between consecutive primes*, [Invent. Math. 15 (1972), 164–170](https://doi.org/10.1007/BF01418933).
- R. C. Vaughan, [*Math 597-05 Chapter 28: Zero Density Estimates*](https://personal.science.psu.edu/rcv4/597-5f25/Class597-28.pdf) (October 19, 2025), Theorem 28.1 equation (28.10) and Corollary 28.2 (at $q = 1$).
- T. Jameson, [*The Ingham–Huxley Zero-Density Theorem*](https://www.maths.lancs.ac.uk/jameson/inghux.pdf), Lancaster University lecture notes, Introduction.
