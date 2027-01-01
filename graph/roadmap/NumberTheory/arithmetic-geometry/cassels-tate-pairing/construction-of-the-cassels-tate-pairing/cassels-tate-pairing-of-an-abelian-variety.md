# The Cassels–Tate pairing of an abelian variety

Let $K$ be a number field, $\bar K$ an algebraic closure, $A$ an
[abelian variety](../../../../AlgebraicGeometry/abelian-varieties/abelian-schemes/abelian-scheme.md) over $K$ and $A^\vee$ its
[dual abelian variety](../../../../AlgebraicGeometry/abelian-varieties/rigidity-line-bundles-and-duality/dual-abelian-variety.md). Let $\text{Ш}(K, A)$ and
$\text{Ш}(K, A^\vee)$ be the Shafarevich–Tate groups, the classes in $H^1(G_K, A(\bar K))$ and
$H^1(G_K, A^\vee(\bar K))$ that vanish in $H^1(G_v, A(\bar K_v))$ and $H^1(G_v, A^\vee(\bar K_v))$ at every place
$v$, the localization being restriction to a decomposition group $G_v$ followed by the extension of coefficients
$A(\bar K) \subseteq A(\bar K_v)$, as in [The Shafarevich–Tate and Selmer groups of an abelian variety](../selmer-and-shafarevich-tate-groups/selmer-and-shafarevich-tate-groups.md).
Cochains are continuous inhomogeneous cochains, the group law of $\bar K^\times$ is written additively, and for a
global cochain $\alpha$ its restriction to $G_v$ is written $\alpha_v$.

The **Cassels–Tate pairing** is the map

$$\langle\,,\rangle \colon \text{Ш}(K, A) \times \text{Ш}(K, A^\vee) \to \mathbb{Q}/\mathbb{Z}$$

defined as follows (the Weil pairing definition). Let $a \in \text{Ш}(K, A)$ and $a' \in \text{Ш}(K, A^\vee)$, and
choose $m \ge 1$ killing both. Let $e_m \colon A[m] \times A^\vee[m] \to \bar K^\times$ be the
[Weil pairing through a Poincaré divisor](weil-pairing-through-a-poincare-divisor.md), as Poonen and
Stoll define it in §12.2, the inverse of Lang's (their footnote 21), and let $\vee$ be the cup product of cochains that
$e_m$ induces.

1. Choose cocycles $\tau \in Z^1(G_K, A[m])$ and $\tau' \in Z^1(G_K, A^\vee[m])$ whose classes map to $a$ and $a'$ under
   the maps induced by $A[m] \subseteq A(\bar K)$ and $A^\vee[m] \subseteq A^\vee(\bar K)$, which are onto
   $H^1(G_K, -)[m]$ by the Kummer sequences.
2. Choose a cochain $\sigma \in C^1(G_K, A[m^2])$ with $m\sigma = \tau$. Then $d\sigma$ takes values in $A[m]$, and
   $d\sigma \vee \tau'$ is a $3$-cocycle with values in $\bar K^\times$. As $H^3(G_K, \bar K^\times) = 0$, there is
   $\bar\varepsilon \in C^2(G_K, \bar K^\times)$ with $d\sigma \vee \tau' = d\bar\varepsilon$.
3. For each place $v$, since the image of $a$ in $H^1(G_v, A(\bar K_v))$ is zero, choose
   $\beta_v \in A(\bar K_v)$ with $d\beta_v$ equal to the image of $\tau_v$, choose $Q_v \in A(\bar K_v)$ with
   $mQ_v = \beta_v$, and let $\rho_v = dQ_v \in Z^1(G_v, A[m^2])$. Then $\sigma_v - \rho_v$ takes values in $A[m]$, and

    $$\bar\gamma_v = (\sigma_v - \rho_v) \vee \tau'_v - \bar\varepsilon_v \in C^2(G_v, \bar K_v^\times)$$

    is a $2$-cocycle, whose class is an element $\bar c_v$ of $\mathrm{Br}(K_v) = H^2(G_v, \bar K_v^\times)$.
4. $\langle a, a' \rangle = \sum_v \mathrm{inv}_v(\bar c_v)$, where $\mathrm{inv}_v \colon \mathrm{Br}(K_v) \to \mathbb{Q}/\mathbb{Z}$ is the
   local invariant map.

All but finitely many $\bar c_v$ vanish for suitable local choices. More precisely, there is a finite Galois
extension $L/K$ through whose Galois group $\sigma$, $\tau'$ and $\bar\varepsilon$ factor and which contains the
values of $\bar\varepsilon$ and $e_m$. Let $T$ be the finite set consisting of the archimedean places, the
places of bad reduction of $A$, the places above the primes dividing $m$, the places ramified in $L$, and the places
at which some value of $\bar\varepsilon$ or of $e_m$ is not a unit. For $v \notin T$, $a$ is unramified at $v$ and
one can take both $\beta_v$ and $Q_v$ in $A(K_v^{\mathrm{un}})$, where $K_v^{\mathrm{un}}$ is the maximal unramified
extension of $K_v$ in $\bar K_v$.
For these choices $\bar\gamma_v$ is inflated from a $2$-cocycle of the Galois group of a finite unramified extension
$L'_w/K_v$ with values in its unit group $U_{L'_w}$, and $\bar c_v = 0$.

The value does not depend on the choices made, nor on $m$ (replacing $m$ by a multiple gives the same value). The
pairing is [biadditive](biadditivity-of-the-cassels-tate-pairing.md). For the
steps, see [Construction of the Cassels–Tate pairing](README.md).

## Depends on

- [Abelian scheme](../../../../AlgebraicGeometry/abelian-varieties/abelian-schemes/abelian-scheme.md), for abelian varieties over a field
- [Dual abelian variety](../../../../AlgebraicGeometry/abelian-varieties/rigidity-line-bundles-and-duality/dual-abelian-variety.md), for $A^\vee$
- [Positive-degree continuous cohomology of a profinite group with discrete coefficients is torsion](../../../../RepresentationTheory/group-cohomology/continuous-cohomology/profinite-group-cohomology/exists-nsmul-eq-zero-of-discrete-topolog.md), for a common annihilator $m$ of $a$ and $a'$
- [The reduction lemma for isogenies over the ring of S-integers](../selmer-and-shafarevich-tate-groups/reduction-lemma-for-isogenies.md), for the Kummer sequences over $K$
- [Isogenies of abelian schemes](../../../../AlgebraicGeometry/abelian-varieties/isogenies-of-abelian-schemes.md), for surjectivity of multiplication by $m$ on geometric points
- [The Weil pairing is biadditive, Galois-equivariant and compatible in m](bilinearity-of-the-weil-pairing.md), for the pairing of Galois modules (items 1 and 2)
- [The Weil pairing through a Poincaré divisor](weil-pairing-through-a-poincare-divisor.md), for $e_m$
- [The Shafarevich–Tate and Selmer groups of an abelian variety](../selmer-and-shafarevich-tate-groups/selmer-and-shafarevich-tate-groups.md), for $\text{Ш}(K, A)$ and the local groups
- [Vanishing of the third cohomology of the multiplicative group of a number field](../../../algebraic-number-theory/galois-representations/galois-cohomology-of-number-fields/vanishing-of-h3-of-the-multiplicative-group.md), for the cochain $\bar\varepsilon$ in step 2
- [Local class field theory: cohomology and the existence theorem](../../../p-adic-numbers/class-field-theory-of-local-fields/local-class-field-theory-cohomology.md), for the local invariant maps (its item 2)
- [Cohomology of a profinite group with discrete coefficients](../../../../RepresentationTheory/group-cohomology/continuous-cohomology/profinite-group-cohomology/discrete-coefficients/cohomology-with-discrete-coefficients.md), for continuous cochains
- [Cup products for profinite groups](../../../../RepresentationTheory/group-cohomology/continuous-cohomology/profinite-group-cohomology/discrete-coefficients/cup-products.md), for their cup products

## Proof depends on

- [The cochains of the Cassels–Tate construction are cocycles](cocycle-conditions-in-the-cassels-tate-construction.md), for steps 2 and 3
- [The Cassels–Tate pairing does not depend on the choices](independence-of-the-choices-in-the-cassels-tate-pairing.md)
- [The Cassels–Tate pairing does not depend on m](independence-of-m-in-the-cassels-tate-pairing.md)
- [Cohomology as a direct limit over finite quotients](../../../../RepresentationTheory/group-cohomology/continuous-cohomology/profinite-group-cohomology/discrete-coefficients/cohomology-as-a-direct-limit-over-finite-quotients.md), for factorization of continuous cochains through finite quotients
- [Prime-to-p divisibility over the maximal unramified extension](prime-to-p-divisibility-at-good-reduction.md), for surjectivity of $[m]$ on $A(K_v^{\mathrm{un}})$ at $v \notin T$
- [Places of good reduction](../selmer-and-shafarevich-tate-groups/places-of-good-reduction.md), for $H^1(G_v/I_v, A(K_v^{\mathrm{un}})) = 0$ at a place $v \notin T$
- [Néron–Ogg–Shafarevich criterion for abelian varieties, easy direction: ℓ-power torsion](../../../../AlgebraicGeometry/abelian-varieties/good-reduction-l-power-torsion-unramified.md), for the points of $A[m]$ over $K_v^{\mathrm{un}}$ at a place $v \notin T$, for the choice of $\beta_v$ in $A(K_v^{\mathrm{un}})$
- [Local class field theory: cohomology and the existence theorem](../../../p-adic-numbers/class-field-theory-of-local-fields/local-class-field-theory-cohomology.md), for $\hat H^r(\operatorname{Gal}(L'_w/K_v), U_{L'_w}) = 0$ for a finite unramified extension (its item 1)

## Sources

- B. Poonen and M. Stoll, *The Cassels-Tate pairing on polarized abelian varieties*, Ann. of Math. (2) 150 (1999),
  1109–1149, doi:10.2307/121064: §2, p. 1114 (the values $D(a, a')$ and Lang's reciprocity law); §12.2, "The Weil
  pairing definition", pp. 1143–1144 (the definition of $e_m$ and the construction above, with the normalization of
  $e_m$ in footnote 21; "One checks that the value is well-defined, and unchanged if $m$ is
  replaced by a prime-to-$p$ multiple"), and §3, pp. 1115–1117, for two other definitions.
- J. S. Milne, *Arithmetic Duality Theorems*, 2nd ed., 2006, <https://www.jmilne.org/math/Books/ADTnot.pdf>:
  Chapter I, Proposition 6.9 and its proof (pp. 78–79, the case $r = 1$, with footnote 14 correcting the order of the
  terms $\beta_{v,1}$ and $\beta_{1,v}$; the special case where $a$ is divisible by $m$ in $H^1(G_K, A)$ is the first
  definition given there).
