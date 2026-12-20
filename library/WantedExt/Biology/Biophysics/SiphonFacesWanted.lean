/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Biophysics.SiphonFaces
public import Domains.Biology.Dynamics.ComplexBalanced
public import Mathlib.Analysis.Convex.Intrinsic

/-!
# Steady states in the relative interiors of faces of invariant polyhedra

For a complex-balanced mass-action system with positive rate constants and a positive initial
point, a face of the stoichiometric compatibility class of the initial point, indexed by a
nonempty set `Z` of species that is exactly the set of species vanishing on the whole nonempty
face, contains a steady state in its relative interior if and only if `Z` is a siphon. The face
is `Domains.Biology.Biophysics.SiphonFaces.compatibilityFace`.
-/

@[expose] public section

namespace Domains.Biology.Biophysics.SiphonFaces

open MathlibExt.Biology.Dynamics.ComplexBalanced
open WantedExt.Biology.Biophysics.SiphonPrimeDecompositionWanted

variable {S ρ : Type*} [Fintype S] [Fintype ρ]

/-- **Steady states in the relative interiors of faces of invariant polyhedra.** Let a chemical
reaction network on finitely many species $S$, with finitely many reactions $r$ from the reactant
complex $y_r$ to the product complex $y'_r$, carry mass-action dynamics
$\frac{dc}{dt} = \sum_r k_r \, c^{y_r} (y'_r - y_r)$ with positive rate constants $k_r$, and
suppose it is complex balanced: some $c^* \in \mathbb{R}^S_{> 0}$ has, at every complex, the total
rate $k_r (c^*)^{y_r}$ of the reactions with that reactant complex equal to the total rate of the
reactions with that product complex. Let $c^{(0)} \in \mathbb{R}^S_{> 0}$, let $\mathcal{S}$ be
the span of the reaction vectors $y'_r - y_r$, and for a set $Z$ of species let
$F_Z = \{c \in (c^{(0)} + \mathcal{S}) \cap \mathbb{R}^S_{\ge 0} : c_i = 0 \text{ for } i \in Z\}$.
If $Z$ is nonempty, $F_Z$ is nonempty and $Z$ is exactly the set of species $i$ with $c_i = 0$ for
every $c \in F_Z$, then $F_Z$ contains a steady state of the mass-action system in its relative
interior if and only if $Z$ is a siphon: every reaction whose product complex contains a species of
$Z$ has a species of $Z$ in its reactant complex.

Source: the ATLAS roadmap page *Boundary steady states lie on siphon faces* (item 4), which
restricts A. Shiu and B. Sturmfels, *Siphons in chemical reaction networks*, arXiv:0904.4529v2
(2010), Lemma 2.4, p. 6; the source states the equivalence for every face, without the conditions
on $Z$. -/
theorem_wanted exists_massActionField_eq_zero_mem_intrinsicInterior_iff_isSiphon
    (N : ReactionNetwork S ρ) {k : ρ → ℝ} (hk : ∀ r, 0 < k r)
    (hcb : ∃ c : S → ℝ, (∀ s, 0 < c s) ∧ N.IsComplexBalanced k c)
    {c₀ : S → ℝ} (hc₀ : ∀ s, 0 < c₀ s) {Z : Finset S} (hZ : Z.Nonempty)
    (hF : (compatibilityFace N c₀ Z).Nonempty)
    (hZF : ∀ i, (∀ c ∈ compatibilityFace N c₀ Z, c i = 0) ↔ i ∈ Z) :
    (∃ c ∈ intrinsicInterior ℝ (compatibilityFace N c₀ Z), N.massActionField k c = 0) ↔
      IsSiphon N Z

end Domains.Biology.Biophysics.SiphonFaces
