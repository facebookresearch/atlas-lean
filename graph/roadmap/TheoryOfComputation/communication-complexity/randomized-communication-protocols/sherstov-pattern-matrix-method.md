# Sherstov's pattern matrix method: lifting approximate degree to communication complexity

Any Boolean function with high approximate polynomial degree lifts systematically via a pattern-matrix gadget to a two-party communication problem with high randomized and quantum communication complexity.

**Theorem (Sherstov, 2008/2011).** Let $f : \{0, 1\}^n \to \{-1, +1\}$ be a Boolean function, let $\varepsilon \in (0, 1/2)$, and let $d = \widetilde{\deg}_{\varepsilon}(f)$ be the minimum degree of a real multilinear polynomial $p$ satisfying $|f(x) - p(x)| \le \varepsilon$ for all $x \in \{0, 1\}^n$. For an integer parameter $m \ge 1$, let $F_{n, m}(x, (V, w)) = f(x|_V \oplus w)$ be the $(m, n)$-pattern matrix of $f$ (where Alice holds $x \in \{0, 1\}^{mn}$, Bob holds an $n$-tuple of block indices $V \in [m]^n$ and a mask $w \in \{0, 1\}^n$). Then the bounded-error quantum communication complexity (with arbitrary prior entanglement) of $F_{n, m}$ satisfies

$$
Q^*_{\varepsilon/4}(F_{n, m}) \ge \frac{d}{4} \log_2 m - O(1),
$$

and in particular the randomized communication complexity satisfies $R_{1/3}(F_{n, m}) = \Omega(\widetilde{\deg}_{1/3}(f) \log m)$ for $m \ge 4$.

## Depends on

- [Distributional communication complexity](dist-complexity.md)
- [Decision-tree depth and degree of a Boolean function](../query-and-communication-measures/decision-tree-depth-and-degree-of-a-boolean.md)

## Proof depends on

- [Distributional communication complexity](dist-complexity.md)

## Expansion

Define the $\varepsilon$-approximate degree $\widetilde{\deg}_\varepsilon(f)$ and its LP-dual characterization (existence of a dual polynomial $\psi : \{0, 1\}^n \to \mathbb{R}$ orthogonal to all polynomials of degree $< d$, with $\|\psi\|_1 = 1$ and $\langle \psi, f \rangle > \varepsilon$). Define the $(m, n)$-pattern matrix $A$ of any function $\phi : \{0, 1\}^n \to \mathbb{R}$ and compute its exact singular values via Fourier analysis on $\{0, 1\}^{mn}$: $\|A\| \le \sqrt{2^{mn} m^n} \max_{S \subseteq [n]} (|\hat{\phi}(S)| m^{-|S|/2})$. Apply the generalized discrepancy method (Klauck / Razborov) to the pattern matrix of the dual polynomial $\psi$ to obtain the $\Omega(d \log m)$ lower bound for randomized and quantum communication.

## Sources

- A. A. Sherstov, "The pattern matrix method", *SIAM Journal on Computing* 40(6) (2011), 1969–2000 (conference version: *STOC 2008*, 85–94).
