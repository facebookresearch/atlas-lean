# Exponential bound on a power of one minus a probability

For $\delta \in [0, 1]$, an integer $M \ge 1$ and any $\gamma > 0$, $(1 - \delta)^M \le e^{-\delta M} \le e^{-M/\gamma} + (1 - \gamma \delta)^+$.

Let $M \ge 1$ be an integer, let $\delta$ be a real number with $0 \le \delta \le 1$, and let $\gamma > 0$ be a real number. Then

$$(1 - \delta)^M \le e^{-\delta M} \le e^{-M/\gamma} + (1 - \gamma \delta)^+,$$

where $e$ is the base of the natural logarithm and $t^+ = \max\{t, 0\}$ for a real number $t$.

The page assumes that $0 \le \delta \le 1$ and that $M \ge 1$ is an integer.

## Proof depends on

- [Linear lower bound for the exponential](../../../Analysis/special-functions/elementary-transcendental-functions/real-and-complex-exponential-functions/add-one-le-exp.md)
- [The exponential lies below its chord on the unit interval](../../../ComputerScience/machine-learning/online-learning-and-boosting/hedge-algorithm/exp-neg-mul-le.md)

## Sources

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, Cambridge University Press, 2025, [doi:10.1017/9781108966351](https://doi.org/10.1017/9781108966351); read in the authors' prepublication copy of 16 August 2024, <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>, with that copy's page numbers: Section 25.1.2, proof of Theorem 25.2, p. 495; Frequently used notation, p. 1.
