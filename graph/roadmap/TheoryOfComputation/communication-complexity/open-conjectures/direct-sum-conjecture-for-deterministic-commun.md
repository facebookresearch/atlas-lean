# Direct sum conjecture for deterministic two-party communication

The deterministic direct sum question asks whether computing $k$ independent instances of a total two-party function $f$ requires communication $\Omega(k\,D(f))$, that is, at least a fixed positive fraction of $k$ times the cost of a single instance. Whether such a fraction exists is open.

Let $X$ and $Y$ be finite nonempty sets and $Z$ a finite set. A deterministic protocol with outputs in $Z$ is a finite binary tree whose internal nodes are owned by Alice, labelled by a map $X \to \{0,1\}$, or by Bob, labelled by a map $Y \to \{0,1\}$, and whose leaves are labelled by elements of $Z$; on inputs $(x, y)$ the run announces the bits along a root-to-leaf path and outputs the leaf label. For $g : X \times Y \to Z$ let $D(g)$ be the least depth of a protocol that outputs $g(x, y)$ on every $(x, y)$. For a total function $f : X \times Y \to \{0,1\}$ and $k \ge 1$ let

$$
f^{(k)} : X^k \times Y^k \to \{0,1\}^k, \qquad f^{(k)}(\vec{x}, \vec{y}) = \bigl(f(x_1, y_1), \dots, f(x_k, y_k)\bigr).
$$

**Conjecture (direct sum, constant-factor form).** There is a constant $c > 0$ such that for all finite nonempty $X$ and $Y$, every total $f : X \times Y \to \{0,1\}$ and every $k \ge 1$,

$$
D\bigl(f^{(k)}\bigr) \ge c\,k\,D(f).
$$

Running an optimal protocol for $f$ on each instance gives $D(f^{(k)}) \le k\,D(f)$, so the conjecture says this is optimal up to a constant factor. A constant $f$ has $D(f) = D(f^{(k)}) = 0$. Totality matters: Feder, Kushilevitz, Naor and Nisan exhibit a partial function whose amortized deterministic complexity is much smaller than its complexity.

## Depends on

- [Deterministic communication complexity](../rectangles-rank-and-deterministic-protocols/deterministic-communication-protocols/comm-complexity.md)

## Proof depends on

None.

## What would settle it

A proof of $D(f^{(k)}) \ge c\,k\,D(f)$ for a universal $c > 0$ settles it positively. A family of total functions $f_m$ and numbers $k_m$ with $D(f_m^{(k_m)}) / (k_m D(f_m)) \to 0$ refutes it.

## Status

As of 2026-12-12, the cited sources pose the direct sum question for deterministic communication complexity in the versions cited; this page does not certify its present status. Feder, Kushilevitz, Naor and Nisan prove, for every function, a lower bound on the amortized complexity $D(f^{(k)})/k$ of roughly the square root of $D(f)$, minus a term logarithmic in the input length. A 2024 preprint of Mackenzie and Saffidine claims a family of total functions for which solving $\ell$ instances costs less than $(1-\epsilon)\ell$ times the cost of one instance for some small $\epsilon > 0$, refuting the exact form $D(f^{(k)}) = k\,D(f)$ but not the constant-factor form above; it is unrefereed in the version cited.

## Sources

- T. Feder, E. Kushilevitz, M. Naor and N. Nisan, "Amortized communication complexity", *SIAM Journal on Computing* 24 (1995), [https://doi.org/10.1137/S0097539792235864](https://doi.org/10.1137/S0097539792235864).
- E. Kushilevitz and N. Nisan, *Communication Complexity*, Cambridge University Press, 1997.
- S. Mackenzie and A. Saffidine, "Refuting the direct sum conjecture for total functions in deterministic communication complexity", preprint, [arXiv:2411.19003](https://arxiv.org/abs/2411.19003). The source is an unrefereed preprint.
