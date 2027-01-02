# Local root numbers and global root-number product formula for elliptic curves over Q

The global root number $w(E) \in \{1, -1\}$ in the functional equation of $L(E, s)$ factors as the finite product $w(E) = \prod_{v \le \infty} w_v(E)$ of local root numbers, with $w_\infty(E) = -1$, $w_p(E) = 1$ at good primes, and $w_p(E) = \mp 1$ at split or nonsplit multiplicative primes.

Let $E$ be an elliptic curve over $\mathbb{Q}$ with global root number $w(E) \in \{1, -1\}$ in the completed functional equation $\Lambda(E, s) = w(E)\Lambda(E, 2 - s)$. For every place $v$ of $\mathbb{Q}$, let $w_v(E) \in \{1, -1\}$ be the local root number attached to the local Weil–Deligne representation of $E/\mathbb{Q}_v$. Then $w_p(E) = 1$ for all primes $p$ of good reduction and

$$
w(E) = \prod_{v \le \infty} w_v(E) = - \prod_{p \mid N_E} w_p(E),
$$

with explicit local values:

1. $w_\infty(E) = -1$ at the archimedean place;
2. $w_p(E) = +1$ whenever $E$ has good reduction at $p$;
3. $w_p(E) = -1$ whenever $E$ has split multiplicative reduction at $p$, and $w_p(E) = +1$ whenever $E$ has nonsplit multiplicative reduction at $p$;
4. at primes $p$ of additive reduction, $w_p(E) \in \{1, -1\}$ is determined by the local $\varepsilon$-factor of the Weil–Deligne representation. At $p\ge 5$ distinguish potentially multiplicative reduction, where the ramified quadratic twist gives $w_p(E)=\left(\frac{-1}{p}\right)$, from potentially good reduction, where the sign is determined by $e = 12 / \gcd(v_p(\Delta_{\min}(E)), 12)$ and the Legendre symbols $\left(\frac{-1}{p}\right)$, $\left(\frac{-2}{p}\right)$, and $\left(\frac{-3}{p}\right)$.

## Expansion

Decompose the proof following Rohrlich (1994, §§2–3) and Rohrlich (1993, §2):

- construction of the local Weil–Deligne representation $\sigma'_p$ of $E/\mathbb{Q}_p$ and Deligne's local $\varepsilon$-factor $\varepsilon(\sigma'_p, \psi_p, dx_p)$;
- compatibility between the global Fricke root number $w(E) = -\varepsilon(w_N)$ of the modular newform $f_E$ and the product $\prod_v w_v(E)$ of local $\varepsilon$-factors (via local-global compatibility for $\mathrm{GL}_2$);
- evaluation of $w_p(E)$ for good, multiplicative, and tame/wild additive reduction types (including Rohrlich's explicit table for $p \ge 5$ and Halberstadt/Dokchitser formulas for $p = 2, 3$).

## Depends on

- [Analytic continuation and functional equation of the $L$-function of an elliptic curve over $\mathbb{Q}$](../../../zeta-l-functions/root-number-and-parity/functional-equation-of-the-l-function-of-an-elliptic-curve.md), for the global root number $w(E)$ in $\Lambda(E, s) = w(E)\Lambda(E, 2 - s)$
- [Local epsilon factor](../../../zeta-l-functions/tate-local/is-local-epsilon-factor-at.md), for local $\varepsilon$-factors
- [Kodaira–Néron classification of special fibers and Tate's algorithm](../invariants-and-conjecture/kodaira-neron-reduction-classification.md), for good, multiplicative, and additive reduction types

## Proof depends on

- [Analytic continuation and functional equation of the $L$-function of an elliptic curve over $\mathbb{Q}$](../../../zeta-l-functions/root-number-and-parity/functional-equation-of-the-l-function-of-an-elliptic-curve.md), linking $w(E)$ to the Fricke eigenvalue of the modular newform
- [Local epsilon factor](../../../zeta-l-functions/tate-local/is-local-epsilon-factor-at.md), for properties of local $\varepsilon$-factors
- [Conductor of an elliptic curve over Q](conductor-of-an-elliptic-curve.md), for the primes dividing $N_E$ where $w_p(E)$ can be $-1$

## Sources

- David E. Rohrlich, [*Elliptic curves and the Weil–Deligne group*](https://doi.org/10.1090/crmp/004/10), in *Elliptic Curves and Related Topics*, CRM Proc. Lecture Notes 4, AMS, 1994, pp. 125–157, §§2–3.
- David E. Rohrlich, *Variation of the root number in families of elliptic curves*, Compositio Math. 87 (1993), 119–151, §2.
