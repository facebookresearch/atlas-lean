/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.RepresentationTheory.Character
public import Mathlib.RepresentationTheory.FDRep
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RepresentationTheory.Irreducible
import Mathlib.RepresentationTheory.Maschke
import Mathlib.RepresentationTheory.Semisimple

/-!
# Minimal nontrivial complex representation degree and quasirandom groups

A finite group of order at least two has a nontrivial finite-dimensional complex
representation, its regular representation, so the least dimension of such a
representation exists. A nontrivial representation of least dimension is irreducible: by
Maschke's theorem a proper nonzero subrepresentation has a complement, both are of smaller
dimension, so both are trivial, and then so is the whole representation.

Source: W. T. Gowers, *Quasirandom groups*, Combin. Probab. Comput. 17(3) (2008), 363–387,
Section 3, https://doi.org/10.1017/s0963548307008826.
-/

@[expose] public section

universe u

namespace MathlibExt.GroupTheory.MinimalNontrivialRepresentationDegreeWanted

/-- **Quasirandom group.** A group `G` is `D`-quasirandom, for a real threshold `D`, if every
nontrivial finite-dimensional complex representation of `G` has dimension at least `D`. -/
def IsQuasirandom (G : Type u) [Group G] (D : ℝ) : Prop :=
  ∀ V : FDRep ℂ G, ¬ Representation.IsTrivial V.ρ → D ≤ (Module.finrank ℂ V : ℝ)

end MathlibExt.GroupTheory.MinimalNontrivialRepresentationDegreeWanted

end

universe u

namespace MathlibExt.GroupTheory.MinimalNontrivialRepresentationDegreeWanted

/-- The regular representation of `G`, carried by `Fin m → ℂ` through a bijection
`e : G ≃ Fin m`: the element `g` sends `f` to `i ↦ f (e (g⁻¹ * e⁻¹ i))`. -/
private def regularRep {G : Type u} [Group G] {m : ℕ} (e : G ≃ Fin m) :
    Representation ℂ G (Fin m → ℂ) where
  toFun g := LinearMap.funLeft ℂ ℂ fun i => e (g⁻¹ * e.symm i)
  map_one' := by
    refine LinearMap.ext fun f => funext fun i => ?_
    simp [LinearMap.funLeft_apply]
  map_mul' g h := by
    refine LinearMap.ext fun f => funext fun i => ?_
    simp [LinearMap.funLeft_apply, mul_assoc]

private theorem regularRep_not_isTrivial {G : Type u} [Group G] [Nontrivial G] {m : ℕ}
    (e : G ≃ Fin m) : ¬ Representation.IsTrivial (regularRep e) := by
  classical
  intro htriv
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  have h := congrFun (Representation.isTrivial_apply (regularRep e) g (Pi.single (e 1) 1)) (e g)
  have hne : e g ≠ e 1 := fun h' => hg (e.injective h')
  simp [regularRep, LinearMap.funLeft_apply, hne] at h

/-- A nontrivial representation of least dimension is irreducible. -/
private theorem isIrreducible_of_minimal {G : Type u} [Group G] [Finite G] (V : FDRep ℂ G)
    (hV : ¬ Representation.IsTrivial V.ρ)
    (hmin : ∀ W : FDRep ℂ G, ¬ Representation.IsTrivial W.ρ →
      Module.finrank ℂ V ≤ Module.finrank ℂ W) :
    Representation.IsIrreducible V.ρ := by
  have : NeZero (Nat.card G : ℂ) := ⟨Nat.cast_ne_zero.2 Nat.card_pos.ne'⟩
  -- A proper subrepresentation is acted on trivially.
  have hsub : ∀ W : Subrepresentation V.ρ, W ≠ ⊤ → ∀ g : G, ∀ w ∈ W, V.ρ g w = w := by
    intro W hW g w hw
    by_contra hne
    have hnt : ¬ Representation.IsTrivial (FDRep.of W.toRepresentation).ρ := by
      intro h
      apply hne
      have := Representation.isTrivial_apply (FDRep.of W.toRepresentation).ρ g ⟨w, hw⟩
      exact congrArg Subtype.val this
    have hWtop : W.toSubmodule ≠ ⊤ := fun h =>
      hW (Subrepresentation.toSubmodule_injective h)
    have hlt : Module.finrank ℂ W.toSubmodule < Module.finrank ℂ V :=
      Submodule.finrank_lt hWtop
    exact absurd (hmin _ hnt) (not_le.2 hlt)
  -- If every element acts trivially on `W` and on a complement, it acts trivially on `V`.
  have htriv : ∀ W W' : Subrepresentation V.ρ, IsCompl W W' → W ≠ ⊤ → W' ≠ ⊤ → False := by
    intro W W' hc hW hW'
    apply hV
    refine ⟨fun g => LinearMap.ext fun v => ?_⟩
    have hv : v ∈ (W ⊔ W').toSubmodule := by
      rw [hc.sup_eq_top]
      exact Submodule.mem_top
    rw [Subrepresentation.toSubmodule_sup, Submodule.mem_sup] at hv
    obtain ⟨w, hw, w', hw', rfl⟩ := hv
    rw [map_add, hsub W hW g w hw, hsub W' hW' g w' hw']
    rfl
  refine { exists_pair_ne := ⟨⊥, ⊤, fun h => ?_⟩, eq_bot_or_eq_top := fun W => ?_ }
  · apply hV
    refine ⟨fun g => LinearMap.ext fun v => ?_⟩
    have hv : v ∈ (⊤ : Subrepresentation V.ρ).toSubmodule := Submodule.mem_top
    rw [← h] at hv
    have hv0 : v = 0 := (Submodule.mem_bot ℂ).1 hv
    rw [hv0, map_zero]
    rfl
  · by_contra hW
    push Not at hW
    obtain ⟨W', hc⟩ := exists_isCompl W
    exact htriv W W' hc hW.2 fun h => hW.1 (eq_bot_of_isCompl_top (h ▸ hc))

/-- The minimal nontrivial complex representation degree of a finite group `G` of order at
least two, together with its defining conditions: the degree is attained by a nontrivial
finite-dimensional complex representation and bounds below the dimension of every such
representation. It is also attained by a nontrivial irreducible representation, so restricting
the minimum to these representations gives the same degree. Nontriviality means that some
group element acts differently from the identity. For every real `D ≥ 1`, the group is
`D`-quasirandom exactly when its degree, cast to `ℝ`, is at least `D`.

Source: W. T. Gowers, *Quasirandom groups*, Combin. Probab. Comput. 17(3) (2008), 363–387,
Section 3, https://doi.org/10.1017/s0963548307008826. -/
public noncomputable def minimalNontrivialRepresentationDegree
    (G : Type u) [Group G] [Finite G] (hG : 2 ≤ Nat.card G) :
    {n : ℕ //
      (∃ V : FDRep ℂ G, ¬ Representation.IsTrivial V.ρ ∧ Module.finrank ℂ V = n) ∧
      (∀ V : FDRep ℂ G, ¬ Representation.IsTrivial V.ρ → n ≤ Module.finrank ℂ V) ∧
      (∃ V : FDRep ℂ G, ¬ Representation.IsTrivial V.ρ ∧
        Representation.IsIrreducible V.ρ ∧ Module.finrank ℂ V = n) ∧
      (∀ D : ℝ, 1 ≤ D → (IsQuasirandom G D ↔ D ≤ (n : ℝ)))} := by
  classical
  have hex : ∃ n : ℕ, ∃ V : FDRep ℂ G,
      ¬ Representation.IsTrivial V.ρ ∧ Module.finrank ℂ V = n := by
    have : Nontrivial G := Finite.one_lt_card_iff_nontrivial.1 hG
    let e : G ≃ Fin (Nat.card G) := Finite.equivFin G
    exact ⟨_, FDRep.of (regularRep e), regularRep_not_isTrivial e, rfl⟩
  have hmin : ∀ V : FDRep ℂ G, ¬ Representation.IsTrivial V.ρ →
      Nat.find hex ≤ Module.finrank ℂ V := fun V hV => Nat.find_min' hex ⟨V, hV, rfl⟩
  refine ⟨Nat.find hex, ?_⟩
  obtain ⟨V₀, hV₀, hdim⟩ := Nat.find_spec hex
  refine ⟨⟨V₀, hV₀, hdim⟩, hmin, ⟨V₀, hV₀, ?_, hdim⟩, fun D _ => ?_⟩
  · exact isIrreducible_of_minimal V₀ hV₀ fun W hW => hdim ▸ hmin W hW
  · constructor
    · intro hD
      exact hdim ▸ hD V₀ hV₀
    · intro hD V hV
      exact hD.trans (by exact_mod_cast hmin V hV)

end MathlibExt.GroupTheory.MinimalNontrivialRepresentationDegreeWanted
