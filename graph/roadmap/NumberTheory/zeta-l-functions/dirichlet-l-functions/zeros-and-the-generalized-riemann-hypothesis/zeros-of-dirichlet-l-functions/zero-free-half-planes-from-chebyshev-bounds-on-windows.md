# Zero-free half-planes from one-sided bounds for weighted Chebyshev sums on windows

For a Dirichlet character $\chi$ and a real number $y \ge 1$ let

$$\psi^\sharp(y, \chi) = \sum_{1 \le n \le y} \Lambda(n)\, \chi(n) \Bigl(\frac{y}{n} - 1\Bigr),$$

where $\Lambda$ is the von Mangoldt function, and put

$$G_\chi(y) = \psi^\sharp(y, \chi) - y \log y + (1 + \gamma)\, y$$

if $\chi$ is the trivial character modulo $1$, with $\gamma$ Euler's constant, and

$$G_\chi(y) = \psi^\sharp(y, \chi) + y\, \frac{L'(1, \chi)}{L(1, \chi)}$$

if $\chi$ is nonprincipal, that is, not the trivial character of its modulus.

Let $(\chi_i)_{i \in I}$ be a finite family of Dirichlet characters, each of which is either the
trivial character modulo $1$ or a nonprincipal character, let $a_i > 0$ for $i \in I$, and let
$G(y) = \sum_{i \in I} a_i \operatorname{Re} G_{\chi_i}(y)$. Let $0 < \theta < 1$, $\delta > 0$ and
$C \in \mathbb{R}$, and suppose that for every $Y_0 \ge 1$ there is $Y \ge Y_0$ with

$$G(y) \le C\, y^\theta \qquad \text{for all } y \in [Y, Y^{1 + \delta}].$$

Then $L(s, \chi_i) \ne 0$ for every $i \in I$ and every complex number $s$ with
$\operatorname{Re} s > \theta$; for the trivial character modulo $1$, whose $L$-function is the Riemann
zeta function, the pole $s = 1$ is excluded.

The bound is required only on the windows $[Y, Y^{1+\delta}]$, at arbitrarily large $Y$, not for all
large $y$.

As of 7 December 2026, this statement is not proved in this library.

## Depends on

- [Dirichlet character of a given modulus](../../conductors-and-primitive-dirichlet-characters/is-dirichlet-character-modulus.md), for Dirichlet characters, of a positive modulus
- [Meromorphic continuation of Hecke L-functions](../../hecke-l-function-meromorphic-continuation.md), for the continued $L$-functions of the nonprincipal characters, whose values $L(1, \chi)$ and $L'(1, \chi)$ and whose zeros the statement involves, and, in its case $K = \mathbb{Q}$, $\chi = 1$, $\tau = 0$, for $\zeta$, the $L$-function of the trivial character modulo $1$, holomorphic on $\mathbb{C}$ except for a simple pole at $s = 1$
- [Stieltjes constants exist, and the zeroth is Euler's constant](../../../riemann-zeta/stieltjes-constants/ramanujan-part1-ch7-entry13-bernoullipol.md), for Euler's constant $\gamma$, the limit of $\sum_{j \le m} 1/j - \log m$ (the case $k = 0$)
- [Von Mangoldt function](../../../../arithmetic-functions/multiplicative-functions/mobius-and-von-mangoldt-functions/the-von-mangoldt-function/von-mangoldt-function.md), for the function $\Lambda$ in the weighted Chebyshev functions $\psi^\sharp$

## Sources

- Formal proof: L. Alpöge's Lean library of 20 November 2026 at commit 40e56bab026552e089d7afcfeff08d2defb9c005 (archive hash 9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc, the sha256 of its source archive `lean.tar.gz`, as A. Sutherland's verification record, <https://math.mit.edu/~drew/grh/>, page last updated 27 November 2026, gives it), mirrored on branch `original` of https://github.com/leanprover-community/riemann-hypothesis (read on 7 December 2026). In their joint statement of 21 November 2026, the Lean FRO and the Mathlib Initiative write: "We hereby certify that both the statement and the proof of the Riemann Hypothesis are correct." (https://leanprover-community.github.io/blog/posts/riemann-hypothesis/); that certification is reported by that source and was not checked here. The paths cited below are those of the copy of the library at commit 79c751e0b0a5ea3bbfc20198c852fa85f28661e6 of the same repository (<https://github.com/leanprover-community/riemann-hypothesis/tree/79c751e0b0a5ea3bbfc20198c852fa85f28661e6>); that repository's README (read on 11 December 2026, at commit f2af39bd) says that the proof was originally published without a license and that the repository uses the Apache License 2.0. The statement of this page is `Deduction.zeroFree_of_rpow_window` (`src/Development/AutomorphicArithmetic/DedekindLFunctions/LandauTheorems/ZeroFreeOfRpowWindow.lean`, lines 11–14), for the families `Deduction.CharFamily` with the functions `ramp` ($\psi^\sharp$), `Gchi` ($G_\chi$), `Gm` ($G$) and the conclusion `ZeroFree` of `src/Development/AutomorphicArithmetic/DedekindLFunctions/CharFamily.lean`, lines 10–40.
