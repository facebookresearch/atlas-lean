/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.AlgebraicGeometry.EllipticCurve.Reduction
public import MathlibExt.AlgebraicGeometry.EllipticCurve.SelmerSha
public import MathlibExt.AlgebraicGeometry.EllipticCurve.SelmerUnramified

/-!
# Unramifiedness of the Selmer group outside bad places

The subgroup of Galois cohomology classes of torsion points unramified outside a set of finite
places is in MathlibExt.AlgebraicGeometry.EllipticCurve.SelmerUnramified, and the Selmer group of
an elliptic curve is in MathlibExt.AlgebraicGeometry.EllipticCurve.SelmerSha. The statement below
is the inclusion of the $n$-Selmer group of an elliptic curve over a number field in the classes
unramified outside the places of bad reduction and the places dividing $n$.
-/

public section

namespace WantedExt.NumberTheory.SelmerUnramifiedWanted

open IsDedekindDomain NumberField

universe u

/-- **Selmer classes are unramified outside bad places and $n$.** The repository page states that
for an elliptic curve $E$ over a number field $K$ and an integer $n \ge 1$, if $S$ is a finite set
of places of $K$ containing all archimedean places, all finite places at which $E$ has bad
reduction and all finite places dividing $n$, then

$$
\operatorname{Sel}^{(n)}(E/K) \subseteq H^1(G_K, E[n]; S),
$$

where $H^1(G_K, E[n]; S)$ is the subgroup of the classes in $H^1(G_K, E[n])$ whose restriction to
the inertia group $I_v \subseteq G_{K_v}$ is trivial for every place $v \notin S$.

Here $\bar K$ is an algebraic closure of $K$, $G_K = \operatorname{Gal}(\bar K / K)$ is its absolute
Galois group, $E[n]$ is the group of $n$-torsion points of $E(\bar K)$, and for a place $v$ of $K$,
$K_v$ is the completion of $K$ at $v$ and $G_{K_v}$ is its absolute Galois group.
$\operatorname{Sel}^{(n)}(E/K)$ is the $n$-Selmer group of $E$ with local conditions only at the
finite places $v$ of $K$, through their completions $K_v$. It imposes no condition at the
archimedean places, so it contains the page's $n$-Selmer group, and the inclusion stated is at least
as strong as the page's. The set $S$ is a set of finite places of $K$ such that every finite place
$v \notin S$ is a place of good reduction of $E$, meaning that the chosen minimal model of $E$ over
the valuation ring of $K_v$ has good reduction, and does not divide $n$, meaning that $n$ is not in
the prime ideal of $v$; the page's $S$ also contains the archimedean places, which impose no
condition. The inertia group $I_v$ is read as the inertia subgroup in $G_K$ of a valuation subring
of $\bar K$ lying over $v$, for every such valuation subring. The statement does not require the
page's assumptions that $n \ge 1$ and that $S$ is finite.

Source: as stated on the repository page `graph/roadmap/NumberTheory/arithmetic-geometry/`
`birch-and-swinnerton-dyer-conjecture/mordell-weil-and-descent/`
`unramified-selmer-inclusion.md`,
which credits [Joseph H. Silverman, *The Arithmetic of Elliptic Curves* (Chapter X, Lemma X.4.3
(p. 333) for $H^1(G_K, E[n]; S)$ and Corollary X.4.4 (p. 334))][silverman2009elliptic] (not read;
unverified). -/
theorem_wanted selmerGroup_le_unramifiedOutside {K : Type u} [Field K] [NumberField K]
    [DecidableEq (AlgebraicClosure K)] (W : WeierstrassCurve K) [W.IsElliptic] (n : ℕ)
    (S : Set (HeightOneSpectrum (𝓞 K)))
    (hS : ∀ v ∉ S, ((W.baseChange (v.adicCompletion K)).minimal
        (v.adicCompletionIntegers K)).HasGoodReduction (v.adicCompletionIntegers K) ∧
      (n : 𝓞 K) ∉ v.asIdeal) :
    W.selmerGroup (fun v : HeightOneSpectrum (𝓞 K) => v.adicCompletion K) n ≤
      W.unramifiedOutside n S

end WantedExt.NumberTheory.SelmerUnramifiedWanted
