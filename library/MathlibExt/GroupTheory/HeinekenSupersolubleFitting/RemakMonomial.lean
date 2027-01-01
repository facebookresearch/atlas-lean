/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.HeinekenSupersolubleFitting.RemakRow

/-!
# Automorphisms of a power of the concrete factor are monomial modulo the center
-/

@[expose] public section

namespace HeinekenWitness.Remak

open Key (PQ)
open Subgroup hiding commutator
variable {ι : Type*} [Finite ι] [DecidableEq ι]
/-- The direct power of the central quotient `PQ` indexed by the given type. -/
abbrev V (ι : Type*) := ι → PQ
/-- The subgroup supported on a single coordinate of the direct power. -/
abbrev axis (i : ι) : Subgroup (V ι) := (embed i).range
/-- The unordered family of coordinate subgroups of the direct power. -/
abbrev axes (ι : Type*) [DecidableEq ι] : Set (Subgroup (V ι)) := Set.range (@axis ι _)
private abbrev row (e : MulAut (V ι)) (i : ι) := (Pi.evalMonoidHom (fun _ :
    ι => PQ) i).comp e.toMonoidHom
/-- Projection modulo the center of the quotient factor `PQ`. -/
abbrev factorCenterProjection := QuotientGroup.mk' (center PQ)

private theorem rows (e : MulAut (V ι)) : ∃ s :
    Equiv.Perm ι, ∀ i, Function.Surjective (part (row e i) (s i)) := by
  have hs (i : ι) : Function.Surjective (row e i) :=
    fun x => ⟨e.symm (fun _ => x), by change e (e.symm _) i = _; rw [e.apply_symm_apply]⟩
  choose σ hσ using fun i => dominant (row e i) (hs i)
  have honto : Function.Surjective σ := by
    intro j
    by_contra hn
    have hc (x : PQ) : e (embed j x) ∈ center (V ι) := by
      rw [Subgroup.center_pi]; intro i _
      exact off_central _ (hσ i) (fun hij => hn ⟨i, hij⟩) ⟨x, rfl⟩
    apply not_all_central
    intro x _
    have h := hc x
    have h' : embed j x ∈ center (V ι) := by
      have hm := (characteristic_iff_le_comap.mp (inferInstance :
        (center (V ι)).Characteristic) e.symm) h
      simpa only [mem_comap, MulEquiv.coe_toMonoidHom, e.symm_apply_apply] using hm
    rw [Subgroup.center_pi] at h'
    have hvalue : (embed j x) j ∈ center PQ := h' j (Set.mem_univ j)
    change (Pi.mulSingle (M := fun _ : ι => PQ) j x j) ∈ center PQ at hvalue
    rwa [Pi.mulSingle_eq_same] at hvalue
  exact ⟨Equiv.ofBijective σ ⟨Finite.injective_iff_surjective.mpr honto, honto⟩, hσ⟩

private def monoAut (s : Equiv.Perm ι) (f : ι → MulAut PQ) : MulAut (V ι) where
  toFun x i := f i (x (s i))
  invFun y j := (f (s.symm j)).symm (y (s.symm j))
  left_inv x := by funext i; simp
  right_inv y := by funext i; simp
  map_mul' x y := by funext i; exact map_mul _ _ _

omit [Finite ι] in
private lemma mono_single (s : Equiv.Perm ι) (f : ι → MulAut PQ) (j : ι) (x : PQ) :
    monoAut s f (embed j x) = embed (s.symm j) (f (s.symm j) x) := by
  funext i
  by_cases hj : i = s.symm j
  · subst i; simp [monoAut, embed]
  · have hh : s i ≠ j := fun h => hj (s.eq_symm_apply.mpr h)
    change f i (Pi.mulSingle (M := fun _ : ι => PQ) j x (s i)) = Pi.mulSingle (M :=
      fun _ : ι => PQ) (s.symm j) (f (s.symm j) x) i
    rw [Pi.mulSingle_eq_of_ne hj, Pi.mulSingle_eq_of_ne hh, map_one]

omit [Finite ι] in
private lemma mono_axis (s : Equiv.Perm ι) (f : ι → MulAut PQ) (j : ι) :
    (axis j).map (monoAut s f).toMonoidHom = axis (s.symm j) := by
  ext v
  constructor
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩; exact ⟨_, (mono_single s f j x).symm⟩
  · rintro ⟨x, rfl⟩; obtain ⟨y, rfl⟩ := (f (s.symm j)).surjective x
    exact ⟨_, ⟨y, rfl⟩, mono_single s f j y⟩

/-- Every automorphism of the direct power agrees modulo the center, on every element, with an
automorphism permuting the coordinate axes. -/
theorem monomial_mod_center (e : MulAut (V ι)) : ∃ m : MulAut (V ι),
    (Set.image (fun S : Subgroup (V ι) => S.map m.toMonoidHom) (axes ι) = axes ι) ∧
    ∀ (x : V ι) (i : ι), factorCenterProjection (e x i) = factorCenterProjection (m x i) := by
  obtain ⟨s, hs⟩ := rows e
  let f (i : ι) := MulEquiv.ofBijective (part (row e i)
    (s i)) ⟨Finite.injective_iff_surjective.mpr (hs i), hs i⟩
  refine ⟨monoAut s f, ?_, ?_⟩
  · ext S; constructor
    · rintro ⟨_, ⟨j, rfl⟩, rfl⟩; exact ⟨_, (mono_axis s f j).symm⟩
    · rintro ⟨k, rfl⟩; exact ⟨axis (s k), ⟨s k, rfl⟩,
        (mono_axis s f (s k)).trans (congrArg axis (s.symm_apply_apply k))⟩
  · intro x i
    let e₁ := factorCenterProjection.comp (row e i)
    let e₂ := factorCenterProjection.comp (row (monoAut s f) i)
    suffices e₁ = e₂ from DFunLike.congr_fun this x
    apply MonoidHom.pi_ext
    intro j u
    change factorCenterProjection (part (row e i) j u) = factorCenterProjection
      (f i (Pi.mulSingle (M := fun _ : ι => PQ) j u (s i)))
    by_cases h : s i = j
    · subst j; rw [Pi.mulSingle_eq_same]; rfl
    · rw [Pi.mulSingle_eq_of_ne h, map_one, map_one]
      exact (QuotientGroup.eq_one_iff _).mpr (off_central _ (hs i) h ⟨u, rfl⟩)

end HeinekenWitness.Remak
