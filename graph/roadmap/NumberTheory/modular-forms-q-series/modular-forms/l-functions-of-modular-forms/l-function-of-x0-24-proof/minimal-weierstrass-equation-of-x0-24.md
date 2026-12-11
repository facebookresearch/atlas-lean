# A minimal equation of the modular curve $X_0(24)$

Let $j$ be the modular invariant, $j_{24}(z) = j(24z)$, and $\mathfrak{H}^*$ the union of the upper half-plane and the
cusps of [$\Gamma_0(24)$](../../modular-curves-and-hecke-operators-of-level-n/congruence-subgroup-gamma0.md). Let $X_0(24)$ be
the modular curve of level $24$: the unique projective smooth curve over $\mathbb{Q}$ whose function field is
$\mathbb{Q}(j, j_{24})$, and $P_{24}$ the image in it of the cusp $i\infty$ of $\mathfrak{H}^*$.

Then $X_0(24)$ has genus $1$, $P_{24}$ is a rational point, and with origin $P_{24}$, $X_0(24)$ is an elliptic curve over
$\mathbb{Q}$ of which

$$y^2 = x^3 - x^2 - 4x + 4$$

is a minimal equation: among the equations $y^2 + \lambda xy + \mu y = x^3 + \alpha x^2 + \beta x + \gamma$ with
$\lambda, \mu, \alpha, \beta, \gamma \in \mathbb{Z}$ and origin the point at infinity that define a curve isomorphic to
$X_0(24)$ over $\mathbb{Q}$, it is one whose discriminant has the least absolute value.

## Depends on

- [Congruence subgroup $\Gamma_0(N)$](../../modular-curves-and-hecke-operators-of-level-n/congruence-subgroup-gamma0.md), for $\Gamma_0(24)$ and its cusps

## Proof depends on

Its proof uses the inputs listed in the expansion note.

## Expansion

This node is still to be broken down. A good expansion states and links, following Ligozat's construction of the
minimal equations (§§4.1–4.2, pp. 41–45):

- the genus of $X_0(24)$: $24 \in \mathfrak{M}_1$, the levels of genus $1$ (p. 13), from the genus formula of §1.3 (p. 12);
- the rationality of $P_{24}$ (p. 12, citing [15, 2.1]);
- Fricke's model $F_{24}$ of $X_0(24)$: the functions $\sigma$, $\tau$ of §4.1 with $j(z)$ and $j(24z)$ rational in them,
  Lemme 4.1.1 ($\theta_N \colon F_N \to X_N$ is birational) and its Corollaire (the normalization of $F_N$ is isomorphic over
  $\mathbb{Q}$ to $X_N$) (p. 42), and Fricke's equation of $F_{24}$, $\sigma^2 = \tau^3 + 11\tau^2 + 36\tau + 36$ (table (4.2.4),
  row $24$, p. 44);
- the change of variables (4.2.5) for $N = 24$, $\sigma = y$, $\tau = x - 4$ (p. 45);
- the minimality of the resulting equation: Définition 4.2.1 and Proposition 4.2.2 (p. 43), with the algorithm for a
  minimal equation that Ligozat cites there.

## Sources

- G. Ligozat, *Courbes modulaires de genre 1*, Mémoires de la Société Mathématique de France 43 (1975),
  <https://doi.org/10.24033/msmf.178>, [https://www.numdam.org/item/MSMF_1975__43__5_0/](https://www.numdam.org/item/MSMF_1975__43__5_0/):
  p. 12 (« c'est l'unique courbe projective et lisse sur $\mathbb{Q}$ dont le corps des fonctions est $\mathbb{Q}(j,j_N)$ »; « Les images des points $z = 0$, $z = i\infty$ de $\mathfrak{H}^*$ dans $X_N$ sont des points $P_1$ et $P_N$ rationnels sur $\mathbb{Q}$ ([15, 2.1]). »);
  p. 13 ($24 \in \mathfrak{M}_1$, the levels of genus $1$);
  p. 42, the Corollaire of Lemme 4.1.1 (« La normalisée de $F_N$ est isomorphe sur $\mathbb{Q}$ à $X_N$. ») and §4.2, the equations (4.2.0) and their preorder by the absolute value of the discriminant;
  p. 43, Définition 4.2.1 of a minimal equation, and the table (4.2.4) of Fricke's equations $\sigma^2 = a\tau^4 + b\tau^3 + c\tau^2 + d\tau + e$ of $F_N$, row $24$: $a = 0$, $b = 1$, $c = 11$, $d = 36$, $e = 36$ (p. 44);
  p. 45, the passage (4.2.5) to a minimal equation for $N = 24$: « $\sigma = y$, $\tau = x - 4$ », and the table (4.2.6), column $24$: $\lambda = 0$, $\mu = 0$, $\alpha = -1$, $\beta = -4$, $\gamma = 4$.
