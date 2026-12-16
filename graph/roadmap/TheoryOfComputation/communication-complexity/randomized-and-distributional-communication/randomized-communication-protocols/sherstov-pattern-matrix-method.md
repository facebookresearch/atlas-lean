# Sherstov's pattern matrix method: lifting approximate degree to communication complexity

Any Boolean function with high approximate polynomial degree lifts via a pattern-matrix gadget to a two-party communication problem with high randomized and quantum communication complexity.

**Theorem (Sherstov, 2008/2011).** Let $f : \{0, 1\}^n \to \{-1, +1\}$ be a Boolean function, let $\varepsilon \in (0, 1/2)$, and let $d = \widetilde{\deg}_{\varepsilon}(f)$ be the minimum degree of a real multilinear polynomial $p$ satisfying $|f(x) - p(x)| \le \varepsilon$ for all $x \in \{0, 1\}^n$. For an integer parameter $m \ge 1$, let $F_{n, m}(x, (V, w)) = f(x|_V \oplus w)$ be the $(m, n)$-pattern matrix of $f$ (where Alice holds $x \in \{0, 1\}^{mn}$, Bob holds an $n$-tuple of block indices $V \in [m]^n$ and a mask $w \in \{0, 1\}^n$). Then for every $\delta < \varepsilon / 2$, the $\delta$-error quantum communication complexity (with arbitrary prior entanglement) of $F_{n, m}$ satisfies

$$
Q^*_{\delta}(F_{n, m}) \ge \frac{d}{4} \log_2 m - O\!\left(\log \frac{1}{\varepsilon - 2\delta}\right),
$$

and in particular for $\delta = \varepsilon / 4$ and $m \ge 4$, $Q^*_{\varepsilon/4}(F_{n, m}) \ge \frac{d}{4} \log_2 m - O(\log(1/\varepsilon))$. Consequently, by error reduction and the constant-factor equivalence of bounded-error approximate degrees, $R_{1/3}(F_{n, m}) = \Omega(\widetilde{\deg}_{1/3}(f) \log m)$.

## Depends on

- [Randomized communication complexity](rand-complexity.md)
- [Communication matrix](../../rectangles-rank-and-deterministic-protocols/deterministic-communication-protocols/comm-matrix.md)

## Proof depends on

- [Distributional communication complexity](dist-complexity.md)

## Expansion

Add planned prerequisite pages for $\varepsilon$-approximate polynomial degree $\widetilde{\deg}_\varepsilon(f)$ (and its LP-dual characterization: a dual polynomial $\psi : \{0, 1\}^n \to \mathbb{R}$ orthogonal to all polynomials of degree $< d$, with $\|\psi\|_1 = 1$ and $\langle \psi, f \rangle > \varepsilon$) and entanglement-assisted quantum communication complexity $Q^*_\delta(F)$. Define the $(m, n)$-pattern matrix $A$ of any function $\phi : \{0, 1\}^n \to \mathbb{R}$ and compute its singular values via Fourier analysis on $\{0, 1\}^{mn}$: with normalized Fourier coefficients, $\|A\| \le \sqrt{2^{mn} (2m)^n} \max_{S \subseteq [n]} (|\hat{\phi}(S)| m^{-|S|/2})$. Apply the generalized discrepancy method (Klauck / Razborov) to the pattern matrix of the dual polynomial $\psi$ to obtain the $\Omega(d \log m)$ lower bound for randomized and quantum communication.

## Sources

- A. A. Sherstov, "The pattern matrix method", *SIAM Journal on Computing* 40(6) (2011), 1969–2000 (conference version: *STOC 2008*, 85–94).
