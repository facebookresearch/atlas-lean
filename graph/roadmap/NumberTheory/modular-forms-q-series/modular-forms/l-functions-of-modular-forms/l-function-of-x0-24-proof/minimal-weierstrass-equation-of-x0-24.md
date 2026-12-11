# A minimal equation of the modular curve $X_0(24)$

Let $j$ be the modular invariant, $j_{24}(z) = j(24z)$, and $\mathfrak{H}^*$ the union of the upper half-plane and the
cusps of [$\Gamma_0(24)$](../../modular-curves-and-hecke-operators-of-level-n/congruence-subgroup-gamma0.md). Let $X_0(24)$ be
the modular curve of level $24$: the unique projective smooth curve over $\mathbb{Q}$ whose function field is
$\mathbb{Q}(j, j_{24})$, and $P_1$ and $P_{24}$ the images in it of the cusps $0$ and $i\infty$ of $\mathfrak{H}^*$.

Then $X_0(24)$ has genus $1$, $P_1$ and $P_{24}$ are rational points, and

$$y^2 = x^3 - x^2 - 4x + 4$$

is a minimal equation of the elliptic curve $(X_0(24), P_1)$ over $\mathbb{Q}$, with origin $P_1$: among the equations
$y^2 + \lambda xy + \mu y = x^3 + \alpha x^2 + \beta x + \gamma$ with $\lambda, \mu, \alpha, \beta, \gamma \in \mathbb{Z}$ and
origin the point at infinity that define a curve isomorphic to it over $\mathbb{Q}$, it is one whose discriminant has the
least absolute value. Translation by $P_{24} - P_1$ identifies $(X_0(24), P_1)$ with the elliptic curve
$(X_0(24), P_{24})$, with origin $P_{24}$.

## Depends on

- [Congruence subgroup $\Gamma_0(N)$](../../modular-curves-and-hecke-operators-of-level-n/congruence-subgroup-gamma0.md), for $\Gamma_0(24)$ and its cusps

## Proof depends on

Its proof uses the inputs listed in the expansion note.

## Expansion

This node is still to be broken down. A good expansion states and links, following Ligozat's construction of the
minimal equations (§§4.1–4.2, pp. 41–45):

- the genus of $X_0(24)$: $24 \in \mathfrak{M}_1$, the levels of genus $1$ (p. 13), from the genus formula of §1.3 (p. 12);
- the rationality of $P_1$ and $P_{24}$ (p. 12, citing [15, 2.1]);
- Fricke's model $F_{24}$ of $X_0(24)$: the functions $\sigma$, $\tau$ of §4.1 with $j(z)$ and $j(24z)$ rational in them,
  and their behaviour at the cusps: for $N = 24$, $\sigma(z) = 6 + O(q)$ and $\tau(z) = 12q + O(q^2)$ as $q \to 0$, and
  $\tau$, $\sigma$ tend to $+\infty$ as $\mathrm{Im}(z)$ tends to $0^+$ on the imaginary axis (p. 41);
  Lemme 4.1.1 ($\theta_N \colon F_N \to X_N$ is birational) and its Corollaire (the normalization of $F_N$ is isomorphic over
  $\mathbb{Q}$ to $X_N$) (p. 42), and Fricke's equation of $F_{24}$, $\sigma^2 = \tau^3 + 11\tau^2 + 36\tau + 36$ (table (4.2.4),
  row $24$, p. 44);
- the change of variables (4.2.5) for $N = 24$, $\sigma = y$, $\tau = x - 4$ (p. 45), under which the point at infinity of
  the minimal equation, the neutral element $(0,1,0)$ of (4.2.0) (p. 42), is the image of the cusp $0$, and the cusp
  $i\infty$ goes to $(4, 6)$;
- the minimality of the resulting equation: Définition 4.2.1 and Proposition 4.2.2 (p. 43), with the algorithm for a
  minimal equation that Ligozat cites there;
- translation by a rational point is an automorphism of the curve, carrying one origin to another; here by
  $P_{24} - P_1$, of order $4$ (table (3.3.1), p. 40).

## Sources

- G. Ligozat, *Courbes modulaires de genre 1*, Mémoires de la Société Mathématique de France 43 (1975),
  <https://doi.org/10.24033/msmf.178>, [https://www.numdam.org/item/MSMF_1975__43__5_0/](https://www.numdam.org/item/MSMF_1975__43__5_0/):
  p. 12 (« c'est l'unique courbe projective et lisse sur $\mathbb{Q}$ dont le corps des fonctions est $\mathbb{Q}(j,j_N)$ »; « Les images des points $z = 0$, $z = i\infty$ de $\mathfrak{H}^*$ dans $X_N$ sont des points $P_1$ et $P_N$ rationnels sur $\mathbb{Q}$ ([15, 2.1]). »);
  p. 13 ($24 \in \mathfrak{M}_1$, the levels of genus $1$);
  p. 40, the table (3.3.1) of the order of $P_1 - P_N$ for $N \in \mathfrak{M}_1 \cup \mathfrak{M}_2$, column $24$: $4$;
  p. 41, §4.1 (for $N = 24$: « $\sigma(z) = 6 + O(q)$, $\tau(z) = 12\,q + O(q^2)$ » as $q \to 0$; and $\tau$ « tendant vers $0^+$ lorsque $\mathrm{Im}(z)$ tend vers $+\infty$ et vers $+\infty$ lorsque $\mathrm{Im}(z)$ tend vers $0^+$ », $\sigma$ « tendant vers $+\infty$ lorsque $\mathrm{Im}(z)$ tend vers $0^+$ »);
  p. 42, the Corollaire of Lemme 4.1.1 (« La normalisée de $F_N$ est isomorphe sur $\mathbb{Q}$ à $X_N$. ») and §4.2, the equations (4.2.0), « l'élément neutre de la loi de groupe étant le point $(0,1,0)$ », and their preorder by the absolute value of the discriminant;
  p. 43, Définition 4.2.1 of a minimal equation, and the table (4.2.4) of Fricke's equations $\sigma^2 = a\tau^4 + b\tau^3 + c\tau^2 + d\tau + e$ of $F_N$, row $24$: $a = 0$, $b = 1$, $c = 11$, $d = 36$, $e = 36$ (p. 44);
  p. 45, the passage (4.2.5) to a minimal equation for $N = 24$: « $\sigma = y$, $\tau = x - 4$ », and the table (4.2.6), column $24$: $\lambda = 0$, $\mu = 0$, $\alpha = -1$, $\beta = -4$, $\gamma = 4$.
