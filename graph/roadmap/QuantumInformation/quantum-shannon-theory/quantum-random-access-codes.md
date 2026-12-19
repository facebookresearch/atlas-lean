# Quantum random access codes

**Definition (Watrous, §5.3, equations (5.285)–(5.286), p. 302).** Let $\Sigma$ and $\Gamma$ be finite nonempty input and output alphabets, let $r$ be a probability distribution on $\Sigma$, let $n$ be a positive integer, and let $\mathcal Y$ be a finite-dimensional complex Hilbert space. A quantum random access code for $n$ independent input symbols of law $r$ consists of:

- A density operator $\rho_x$ on $\mathcal Y$ for each input string $x=(x_1,\ldots,x_n)\in\Sigma^n$.
- For each $k\in\{1,\ldots,n\}$, a measurement $\mu_k$ on $\mathcal Y$ with outcomes in $\Gamma$: the effect $\mu_k(b)$ is positive semidefinite for every $b\in\Gamma$, and $\sum_{b\in\Gamma}\mu_k(b)$ is the identity on $\mathcal Y$.

To learn about coordinate $k$, the decoder measures the encoded state using $\mu_k$. The definition does not require a single measurement that reads out all coordinates.

## Depends on

- [Density matrices, pure states and reduced states](../quantum-states-distances-and-entropy/density-matrices-and-fidelity/density-matrices-and-reduced-states.md)
- [Positive-operator-valued measurements and the Born rule](../quantum-operations/povms-and-measurement-readout/povm-and-born-rule.md)

## Sources

- J. Watrous, *The Theory of Quantum Information*, Cambridge University Press, 2018 (author copy), §5.3, equations (5.285)–(5.286), p. 302. <https://cs.uwaterloo.ca/~watrous/TQI/TQI.pdf>
