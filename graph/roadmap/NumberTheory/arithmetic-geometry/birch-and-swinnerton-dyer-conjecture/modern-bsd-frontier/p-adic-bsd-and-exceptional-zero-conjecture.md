# p-adic Birch and Swinnerton-Dyer and Mazur–Tate–Teitelbaum exceptional zero conjectures

The $p$-adic Birch and Swinnerton-Dyer conjecture predicts $\operatorname{ord}_{s = 1} L_p(E, \alpha, s) = r + e$ for $r = \operatorname{rk} E(\mathbb{Q})$, where $e = 1$ in the split multiplicative exceptional-zero case ($a_p = 1$) and $e = 0$ otherwise, together with a leading-coefficient formula involving the $p$-adic regulator and the Mazur–Tate–Teitelbaum $\mathcal{L}$-invariant.

**Conjectures (Mazur–Tate–Teitelbaum, 1986).** Let $E$ be an elliptic curve over $\mathbb{Q}$ of Mordell–Weil rank $r = \operatorname{rk} E(\mathbb{Q})$, and let $p$ be a prime of good ordinary or multiplicative reduction with unit root $\alpha \in \mathbb{Z}_p^\times$ and $p$-adic $L$-function $L_p(E, \alpha, s)$. Set $e = 1$ if $E$ has split multiplicative reduction at $p$ (so $\alpha = a_p = 1$ and the multiplier $1 - \alpha^{-1}$ vanishes, forcing an extra zero at $s = 1$), and $e = 0$ otherwise.

1. **$p$-adic Birch and Swinnerton-Dyer conjecture.** The order of vanishing of $L_p(E, \alpha, s)$ at $s = 1$ is

$$
\operatorname{ord}_{s = 1} L_p(E, \alpha, s) = r + e,
$$

and the leading coefficient at $s = 1$ satisfies

$$
\frac{L_p^{(r + e)}(E, \alpha, 1)}{(r + e)!} = c_\infty \cdot \mathcal{E}_p(E) \cdot \frac{R_p(E/\mathbb{Q}) \cdot |\text{Ш}(E/\mathbb{Q})| \cdot \prod_\ell c_\ell}{|E(\mathbb{Q})_{\mathrm{tors}}|^2},
$$

where $c_\infty = [E(\mathbb{R}) : E(\mathbb{R})^0] \in \{1, 2\}$ accounts for the normalization $\Omega_E = c_\infty \Omega_E^+$ in the definition of $L_p$, $R_p(E/\mathbb{Q})$ is the $p$-adic height regulator (using the canonical $p$-adic height pairing on $E(\mathbb{Q})$), and $\mathcal{E}_p(E)$ equals $(1 - \alpha^{-1})^2$ (good ordinary), $1 - \alpha^{-1} = 2$ (nonsplit multiplicative), or the Mazur–Tate–Teitelbaum $\mathcal{L}$-invariant $\mathcal{L}_p(E)$ (split multiplicative).

2. **Exceptional zero conjecture (split multiplicative case, $e = 1$).** When $E$ has split multiplicative reduction at $p$ with Tate period $q_E \in p\mathbb{Z}_p \setminus \{0\}$, the conjecture predicts that the first derivative of $L_p(E, 1, s)$ at $s = 1$ is governed by $\mathcal{L}_p(E) = \log_p(q_E) / \operatorname{ord}_p(q_E)$ (using the Iwasawa $p$-adic logarithm with $\log_p(p) = 0$):

$$
L_p'(E, 1, 1) = \mathcal{L}_p(E) \cdot \frac{L(E, 1)}{\Omega_E^+}.
$$

## Expansion

Part (1) (the $p$-adic Birch and Swinnerton-Dyer conjecture, including nondegeneracy of the $p$-adic height regulator $R_p(E/\mathbb{Q})$) remains open in general. Part (2) (the Mazur–Tate–Teitelbaum exceptional zero conjecture) is settled unconditionally for every prime $p \ge 5$ by the Greenberg–Stevens theorem via Hida families.

## Depends on

- [p-adic L-function of a modular elliptic curve](p-adic-l-function-of-an-elliptic-curve.md), for the $p$-adic $L$-function $L_p(E, \alpha, s)$
- [Strong Birch and Swinnerton-Dyer conjecture](../invariants-and-conjecture/strong-bsd-conjecture.md), for the classical BSD invariants and leading-coefficient structure
- [The Tate curve over Laurent series](../../../../AlgebraicGeometry/elliptic-curves/reduction-and-integral-models/tate-curve/tate-laurent.md), for the Tate curve parametrization yielding $q_E$ in the split multiplicative case

## Proof depends on

- [p-adic L-function of a modular elliptic curve](p-adic-l-function-of-an-elliptic-curve.md), for the interpolation formula and vanishing of $1 - \alpha^{-1}$ when $\alpha = 1$
- [Strong Birch and Swinnerton-Dyer conjecture](../invariants-and-conjecture/strong-bsd-conjecture.md), for the classical leading coefficient at $s = 1$
- [The Tate curve over Laurent series](../../../../AlgebraicGeometry/elliptic-curves/reduction-and-integral-models/tate-curve/tate-laurent.md), for the Tate period $q_E$

## Sources

- Barry Mazur, John Tate, and Jeremy Teitelbaum, [*On $p$-adic analogues of the conjectures of Birch and Swinnerton-Dyer*](https://doi.org/10.1007/BF01388731), Invent. Math. 84 (1986), 1–48, Chapter II, §§1–2, pp. 34–40.
