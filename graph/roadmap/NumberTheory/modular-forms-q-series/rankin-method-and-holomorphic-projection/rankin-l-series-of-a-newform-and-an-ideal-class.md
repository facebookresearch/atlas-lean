# Rankin $L$-series of a newform and an ideal class

Let $N \ge 1$, let $K$ be an imaginary quadratic field of discriminant $D$ prime to $N$, with quadratic character
$\varepsilon$, and let $\mathcal{A}$ be an ideal class of $K$, with $r_{\mathcal{A}}(n)$ as for the
[theta series of $\mathcal{A}$](theta-series-of-an-ideal-class.md). For $f(z) = \sum_{n \ge 1} a_n e^{2\pi i n z}$ in the space
spanned by the newforms of weight $2$ on $\Gamma_0(N)$, put

$$
L_{\mathcal{A}}(f, s) = \sum_{\substack{n \ge 1 \\ (n, DN) = 1}} \varepsilon(n)\, n^{1 - 2s} \cdot \sum_{n \ge 1} a_n\, r_{\mathcal{A}}(n)\, n^{-s},
$$

the first factor being the Dirichlet $L$-function of $\varepsilon$ at $2s - 1$ with the Euler factors at the primes
dividing $N$ removed. If $f$ is a Hecke eigenform normalized by $a_1 = 1$ and $\chi$ is a complex character of the ideal
class group of $K$, put

$$
L(f, \chi, s) = \sum_{\mathcal{A}} \chi(\mathcal{A})\, L_{\mathcal{A}}(f, s).
$$

The series defining $L_{\mathcal{A}}(f, s)$ converges absolutely for $\operatorname{Re}(s) > 3/2$.

## Depends on

- [Theta series of an ideal class](theta-series-of-an-ideal-class.md), for $r_{\mathcal{A}}(n)$
- [Quadratic Dirichlet character of a fundamental discriminant](../../congruences/power-residues-reciprocity/kronecker-symbol-and-quadratic-characters/quadratic-dirichlet-character.md), for $\varepsilon$
- [Cusp form](../modular-forms/modular-group-slash-action-and-q-expansions/modular-curves-and-hecke-operators-of-level-n/cusp-form.md), for the weight-two forms on $\Gamma_0(N)$
- [Primitive forms of type (k, ε) on Γ₀(N)](../../algebraic-number-theory/galois-representations/deligne-serre-theorem-on-weight-one-forms/analytic-input-steps/proof-of-rankin-bound/primitive-forms-of-type-k-epsilon.md), with $k = 2$ and $\varepsilon = 1$, for the newforms

## Proof depends on

None.

## Sources

- B. H. Gross and D. B. Zagier, *Heegner points and derivatives of $L$-series*, Invent. Math. 84 (1986), 225–320,
  <https://doi.org/10.1007/BF01388809>: Chapter I, §5, (5.3) and (5.4) and the paragraph after them, p. 229.
