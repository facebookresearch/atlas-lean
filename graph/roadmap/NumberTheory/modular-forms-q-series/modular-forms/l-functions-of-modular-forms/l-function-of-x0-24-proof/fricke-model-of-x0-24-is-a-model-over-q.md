# Fricke's model of $X_0(24)$ is a model over $\mathbb{Q}$

Let $j$ be the modular invariant, $j_{24}(z) = j(24z)$, and $X_0(24)$ the modular curve of level $24$: the unique
projective smooth curve over $\mathbb{Q}$ whose function field is $\mathbb{Q}(j, j_{24})$, whose complex points form the
compact Riemann surface $\Gamma_0(24)\backslash\mathfrak{H}^*$ of the
[congruence subgroup $\Gamma_0(24)$](../../modular-curves-and-hecke-operators-of-level-n/congruence-subgroup-gamma0.md). Let
$\sigma$ and $\tau$ be Fricke's functions of [Fricke's model of $X_0(24)$](fricke-model-of-x0-24.md), with
$\sigma^2 = \tau^3 + 11\tau^2 + 36\tau + 36$, and let $F_{24}$ be the irreducible plane curve over $\mathbb{Q}$ defined by

$$Y^2 = X^3 + 11X^2 + 36X + 36.$$

Then:

- $j(z)$ and $j(24z)$ are rational functions of $\sigma(z)$ and $\tau(z)$ with coefficients in $\mathbb{Q}$: there are
  $J, J' \in \mathbb{Q}(X, Y)$ with $j = J(\tau, \sigma)$ and $j_{24} = J'(\tau, \sigma)$;
- the rational map $\theta_{24} \colon F_{24} \dashrightarrow X_0(24)$ that they define is birational;
- hence the normalization of $F_{24}$ is isomorphic over $\mathbb{Q}$ to $X_0(24)$, by an isomorphism that sends the point
  $(\tau(z), \sigma(z))$ to the image of $z$, for all but finitely many points.

## Depends on

- [Congruence subgroup $\Gamma_0(N)$](../../modular-curves-and-hecke-operators-of-level-n/congruence-subgroup-gamma0.md), for $\Gamma_0(24)$
- [Fricke's model of $X_0(24)$](fricke-model-of-x0-24.md), for $\sigma$ and $\tau$

## Proof depends on

- [Fricke's model of $X_0(24)$](fricke-model-of-x0-24.md), for the functions $\sigma$, $\tau$ and their relation

The rest of its proof is that of the source below: the expressions of $j$ and $j_{24}$ in $\sigma$ and $\tau$ are Fricke's,
as Ligozat cites them ((4.1.0), p. 42), and $\theta_{24}$ has degree $1$ because $j(z)$ and $j(24z)$ determine $z$ up to
$\Gamma_0(24)$, and so a unique pair $(\tau, \sigma)$, away from finitely many points of $F_{24}$ (Lemme 4.1.1, p. 42).

## Sources

- G. Ligozat, *Courbes modulaires de genre 1*, Mémoires de la Société Mathématique de France 43 (1975),
  <https://doi.org/10.24033/msmf.178>, [https://www.numdam.org/item/MSMF_1975__43__5_0/](https://www.numdam.org/item/MSMF_1975__43__5_0/):
  p. 12 ($X_N$, the unique projective smooth curve over $\mathbb{Q}$ with function field $\mathbb{Q}(j, j_N)$); p. 42, §4.1 (the
  curve $F_N$ over $\mathbb{Q}$, $Y^2 = F_N(X)$, irreducible; $j$ and $j_N$ rational in $\sigma$ and $\tau$ over $\mathbb{Q}$,
  (4.1.0), from Fricke [9]; Lemme 4.1.1, $\theta_N \colon F_N \to X_N$ is birational, with its proof; and its Corollaire, the
  normalization of $F_N$ is isomorphic over $\mathbb{Q}$ to $X_N$); p. 44, the table (4.2.4), row $24$, for $F_{24}$.
- R. Fricke, *Die elliptischen Funktionen und ihre Anwendungen*, II, Teubner, Leipzig–Berlin, 1922, as listed in
  Ligozat's bibliography ([9], p. 79), as cited by Ligozat; not read for this page.
