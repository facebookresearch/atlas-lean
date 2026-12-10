# The lower bound for $J(U)$

Let the data, $\Delta$, $c_1$, $c_2$, $c_3$ and $J(U)$ be as in
[the evaluation of $J(U)$ by the residue theorem](../residue-evaluation-of-j-proof/residue-evaluation-of-j.md), let $-d$ be a fundamental discriminant with
$d > 4$, $h = h(-d)$, $U$ [Oesterlé's parameter](../split-primes-below-parameter.md), $V = (d/4)^{1/h}$, $P(d)$ the set of primes dividing $d$ other than the
largest one and $P_U(d) = \{p \in P(d) : p < U\}$, and suppose the hypotheses of [Oesterlé's (3.5.2)](../../../../zeta-l-functions/dirichlet-l-functions/oesterl-s-fundamental-identity/norm-partial-euler-one-ge.md),
with $P = P_U(d)$, the primes of $P(d)$ below $U$, and those of
[its logarithmic derivative at $1$](logarithmic-derivative-at-one.md) and [the partial Euler product on $\Delta$](partial-euler-product-on-the-path.md).

**Lemma.** There are a real constant $\kappa_1$ and a constant $\kappa_2 \ge 0$, depending only on $\Psi$, $M$ and $\Delta$, such that
$|J(U)| \ge |c_1| \alpha_6 \log d \prod_{p \in P_U(d)} |G_p(1)|$, with
$\alpha_6 = \alpha_2\bigl(1 + \bigl(\sum_{p \in P_U(d)} \operatorname{Re}(G_p'(1)/G_p(1)) - \alpha_3 - \kappa_1 - \kappa_2 \alpha_4 \prod_{p \in P_U(d)} (1 - p^{-1/4})^{-2}\bigr)(\log d)^{-1}\bigr)$,
whenever $\alpha_6 \ge 0$ (after Oesterlé's (3.5.6)).

Oesterlé prints the product in (3.5.6) and the sum and the product in $\alpha_6$ over $P(d)$ (p. 319); this page takes the primes of $P(d)$ below $U$, as [Oesterlé's (3.5.2)](../../../../zeta-l-functions/dirichlet-l-functions/oesterl-s-fundamental-identity/norm-partial-euler-one-ge.md) does.

## Proof

By (3.2.1), $|J(U)| \ge |c_1||G(U, 1)|\bigl(\log d + \operatorname{Re}(G'(U, 1)/G(U, 1)) + \operatorname{Re} c_2\bigr) - |J_1(U)|$, using
$|z| \ge \operatorname{Re} z$; bound $|J_1(U)|$ by (3.2.2) and then use (3.5.2)–(3.5.4). This gives the lemma with $\kappa_1 = -\operatorname{Re} c_2$ and
$\kappa_2 = c_3/|c_1|$.

## Depends on

- [Evaluation of $J(U)$ by the residue theorem](../residue-evaluation-of-j-proof/residue-evaluation-of-j.md), for $c_1$, $c_2$, $c_3$ and $J(U)$
- [Split primes below Oesterlé's parameter $U$](../split-primes-below-parameter.md), for $U$
- [Oesterlé's (3.5.2)](../../../../zeta-l-functions/dirichlet-l-functions/oesterl-s-fundamental-identity/norm-partial-euler-one-ge.md), for $\alpha_2$, with $P = P_U(d)$

## Proof depends on

- [Evaluation of $J(U)$ by the residue theorem](../residue-evaluation-of-j-proof/residue-evaluation-of-j.md), for (3.2.1)–(3.2.2)
- [Oesterlé's (3.5.2)](../../../../zeta-l-functions/dirichlet-l-functions/oesterl-s-fundamental-identity/norm-partial-euler-one-ge.md), applied with $P = P_U(d)$
- [The logarithmic derivative at $1$ of the partial Euler product](logarithmic-derivative-at-one.md)
- [The partial Euler product on the path $\Delta$](partial-euler-product-on-the-path.md)

## Sources

- Joseph Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki, vol. 1983/84,
  exposé 631, Astérisque 121–122 (1985), 309–323, §3.5 (pp. 318–319),
  [https://www.numdam.org/item/SB_1983-1984__26__309_0/](https://www.numdam.org/item/SB_1983-1984__26__309_0/): (3.5.6) and $\alpha_6$.
