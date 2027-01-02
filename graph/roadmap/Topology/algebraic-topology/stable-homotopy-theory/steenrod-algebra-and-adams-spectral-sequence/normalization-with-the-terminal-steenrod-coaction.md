# Normalization with the terminal Steenrod coaction

Let $p$ be a prime and $k=\mathbb F_p$. Use $k$ coefficients and tensor
products over $k$. Write $A=\mathcal A_p$ for the Steenrod algebra and
$C=\mathcal A_*$ for its degreewise dual, so $C_i=(A^i)^*$ with $*$
denoting the linear dual over $k$. Let $Y$ be a bounded-below spectrum
with finite-dimensional cohomology in each degree. Give $V=H_*(Y)$ the
left $C$-coaction $\rho:V\to C\otimes V$ dual to the left action of $A$
on $H^*(Y)$. In tensor pairings use the graded convention: passing
homogeneous factors of degrees $a,b$ across one another contributes
$(-1)^{ab}$.

The sphere spectrum $\mathbb S$ has homology $k$ in degree zero with
coaction $1\mapsto 1\otimes 1$. Write $\Sigma^t k$ for the same trivial
comodule concentrated in degree $t\in\mathbb Z$. Work in graded left
$C$-comodules with degree-zero morphisms. Write $\Delta$ and $\varepsilon$
for the coproduct and counit. Put $\bar C=\ker\varepsilon$ and let
$\pi(c)=c-\varepsilon(c)1$. Set

$$
\bar\Delta=(\pi\otimes\pi)\Delta|_{\bar C},
\qquad \bar\rho=(\pi\otimes 1_V)\rho.
$$

The normalized cofree resolution starts with $\rho$ and has terms
$C\otimes\bar C^{\otimes s}\otimes V$ with coaction on the first factor.
Its coboundary is computed in the full tensor product by summing the
coproducts with alternating signs from left to right, starting with
$+1$, and adding the coaction on $V$ with sign $(-1)^{s+1}$. The sum
lands in the normalized term. Applying $\operatorname{Hom}_C(\Sigma^t k,-)$ gives the
following cobar cochain complex for every integer $t$:

$$
B_t^s=(\bar C^{\otimes s}\otimes V)_t,\qquad
d^s=\sum_{i=1}^{s}(-1)^i\bar\Delta_i+(-1)^{s+1}\bar\rho_{\mathrm{last}}
\quad(s\ge 0).
$$

The subscript $t$ denotes internal degree. In $d^s:B_t^s\to B_t^{s+1}$,
the map $\bar\Delta_i$ splits the $i$th coalgebra factor, and
$\bar\rho_{\mathrm{last}}$ acts on $V$,
leaving the other factors unchanged. With $\bar C^{\otimes 0}=k$ the sum
is empty at $s=0$: $d^0=-\bar\rho$ on $V_t$. Its kernel consists of
$v\in V_t$ with $\rho(v)=1\otimes v$. For all $s\ge 0$ there are natural
isomorphisms

$$
H^s(B_t^\bullet)\cong\operatorname{Ext}_C^s(\Sigma^t k,V).
$$

## Depends on

- [The mod-p Steenrod algebra](steenrod-algebra.md)
- [Milnor dual Steenrod algebra](milnor-dual-steenrod-algebra.md)
- [Sphere spectrum](../../../not-yet-classified/stable-spectra-infinity-source/sphere-spectrum.md)
- [Eilenberg–MacLane spectra](../spectra-and-framed-bordism/eilenberg-maclane-spectrum.md)
- [Ext by shifted morphisms](../../../../CategoryTheory/homological-algebra/resolutions-and-derived-functors/ext-and-tor/ext-by-shifted-morphisms/statement.md)

## Proof depends on

- [Cofaces of the two-sided cobar construction](../../../../CategoryTheory/monads/comonads-and-cobar-constructions/cobar-cosimplicial/two-sided-cobar-map-app.md)
- [Ext from an injective resolution](../../../../CategoryTheory/homological-algebra/resolutions-and-derived-functors/ext-and-tor/ext-groups-and-their-computation-by-resolutions/homology-data-ext.md)

## Expansion

Separate exactness of the normalized resolution from the calculation of
its degree-$t$ primitives. The two end cofaces have different roles: the
sphere has trivial coaction, whereas the coefficient coaction on $V$
need not be trivial.

## Sources

- The normalization and sign convention above are derived here. For the
  cobar complex and its cohomology, see D. C. Ravenel, *Complex Cobordism
  and Stable Homotopy Groups of Spheres*, 2nd ed., AMS Chelsea Publishing,
  2004, Appendix 1, A1.2.11–A1.2.12 (not read; unverified).
