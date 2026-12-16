# Comparison of suspension-colimit and spectrum homotopy groups

For every pointed CW complex $(X, x_0)$ and every integer $k \in \mathbb{Z}$, the $k$-th homotopy group of the suspension spectrum $\Sigma^\infty X$ is naturally isomorphic to the suspension colimit $\operatorname{colim}_{n \to \infty} \pi_{n+k}(\Sigma^n X)$, and for $X = S^0$ this agrees with $\pi_{n+k}(S^n)$ whenever $n \ge \max(k + 2, 1 - k)$.

Let $(X, x_0)$ be a pointed CW complex. Its suspension spectrum $\Sigma^\infty X$ is represented as a sequential CW spectrum with $n$-th space $\Sigma^n X = S^n \wedge X$ and identity structure maps $S^1 \wedge \Sigma^n X \xrightarrow{\cong} \Sigma^{n+1} X$. Because $\Sigma^\infty X$ is cofibrant and semistable in symmetric spectra (and every sequential spectrum of spaces computes its homotopy groups by the sequential colimit), for every $k \in \mathbb{Z}$ there is a natural isomorphism

$$
\pi_k(\Sigma^\infty X) = [\Sigma^k \mathbb{S}, \Sigma^\infty X] \xrightarrow{\;\sim\;} \operatorname{colim}_{n : n + k \ge 2} \pi_{n+k}(\Sigma^n X, *),
$$

with transition maps given by the suspension homomorphism $E$. Taking $X = S^0$ gives $\Sigma^\infty S^0 = \mathbb{S}$, and the Freudenthal suspension theorem identifies the $k$-th **stable homotopy group of spheres** $\pi_k^s := \pi_k(\mathbb{S})$ as:

1. $\pi_k^s = 0$ for all $k < 0$ (since $\pi_{n+k}(S^n) = 0$ whenever $0 \le n + k < n$).
2. $\pi_k^s \cong \pi_{n+k}(S^n)$ for every $k \ge 0$ and every $n \ge k + 2$.

## Depends on

- [Suspension spectra](../suspension-spectra.md)
- [Homotopy groups of a spectrum](../stable-homotopy-groups.md)
- [Sequential spectra of based spaces](../sequential-spectra.md)
- [Suspension homomorphism on homotopy groups](../../unstable-to-stable-and-serre-finiteness/suspension-homomorphism.md)

## Proof depends on

- [Sequential and symmetric models of spectra](../sequential-spectrum-comparison.md)
- [Freudenthal suspension theorem](../../unstable-to-stable-and-serre-finiteness/freudenthal-suspension-theorem.md)
- [Homotopy groups of a spectrum](../stable-homotopy-groups.md)

## Sources

- J. F. Adams, [*Stable Homotopy and Generalised Homology*](https://press.uchicago.edu/ucp/books/book/chicago/S/bo21302708.html), University of Chicago Press, 1974, Part III, Section 2 and Section 4.
- M. A. Mandell, J. P. May, S. Schwede, and B. Shipley, [“Model categories of diagram spectra”](https://doi.org/10.1112/S0024611501012692), *Proceedings of the London Mathematical Society* **82** (2001), 441–512, Definition 7.2 and Proposition 9.4.
