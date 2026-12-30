/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.HeinekenSupersolubleFitting.RemakLift

/-!
# Lifts of all axes in one setwise-stable decomposition of a key group
-/

@[expose] public section

namespace HeinekenWitness.Remak

open Key
open Subgroup hiding commutator
open scoped Pointwise
variable {G : Type*} [Group G]
/-- The image of the derived subgroup in the quotient by its center. -/
abbrev bar (G : Type*) [Group G] := (Key.R G).map (pr (G := G))
private noncomputable def coord (c : Chart (Key.R G)) : V (Fin c.n) ≃* bar G :=
  (MonoidHom.ofInjective c.inj).trans (MulEquiv.subgroupCongr c.image)

private def diagAut {ι : Type*} (a : ι → MulAut PQ) : MulAut (V ι) where
  toFun x i := a i (x i)
  invFun x i := (a i).symm (x i)
  left_inv x := funext (fun i => (a i).symm_apply_apply (x i))
  right_inv x := funext (fun i => (a i).apply_symm_apply (x i))
  map_mul' x y := funext (fun i => map_mul (a i) (x i) (y i))

private theorem diag_single {ι : Type*} [DecidableEq ι] (a : ι → MulAut PQ) (i : ι) (p : PQ) :
    diagAut a (embed i p) = embed i (a i p) := by
  funext j
  change a j (Pi.mulSingle (M := fun _ : ι => PQ) i p j) = Pi.mulSingle (M :=
    fun _ : ι => PQ) i (a i p) j
  by_cases h : j = i
  · subst j; rw [Pi.mulSingle_eq_same, Pi.mulSingle_eq_same]
  · rw [Pi.mulSingle_eq_of_ne h, Pi.mulSingle_eq_of_ne h, map_one]

/-- The factor parameterization is a group isomorphism. Its coordinate embeddings have lifts to
injective maps from `P` inside the original derived group. Setwise stability is expressed by the
existence of the permuted index for every operator and index, also for inverse operators. -/
theorem key_stable_axes {Q : Type*} [Group Q] (h : Member G) (hQ : IsPGroup 5 Q)
    (ρ : Q →* MulAut (bar G)) : ∃ (n : ℕ) (F : V (Fin n) ≃* bar G) (l : Fin n → P →* G),
    (∀ i, Function.Injective (l i) ∧ (l i).range ≤ Key.R G ∧
      ∀ x : P, (F (embed i (toPQ x))).val = pr (l i x)) ∧
    ∀ g i, ∃ j, ((axis i).map F.toMonoidHom).map (ρ g).toMonoidHom = (axis j).map F.toMonoidHom :=
      by
  obtain ⟨c⟩ := key_chart h
  let f := coord c
  let σ := (MulAut.congr f.symm).toMonoidHom.comp ρ
  obtain ⟨a, ha⟩ := stable_family hQ σ
  let D := diagAut (fun i => (diag a i).symm)
  let E := (D.trans a.val).trans f
  have hE (i : Fin c.n) (x : PQ) : E (embed i x) = f (column a i x) := by
    change f (a.val (D (embed i x))) = _
    rw [show D (embed i x) = embed i ((diag a i).symm x) from diag_single _ _ _]; rfl
  choose l hi hle hm _ using fun i => lift_sheared_axis c a i
  refine ⟨c.n, E, l, fun i => ⟨hi i, hle i, fun x => ?_⟩, fun g i => ?_⟩
  · rw [hE]; exact (hm i x).symm
  · have hline (k : Fin c.n) : (axis k).map E.toMonoidHom =
      ((axis k).map a.val.toMonoidHom).map f.toMonoidHom := by
      rw [← column_range]; ext v; constructor
      · rintro ⟨_, ⟨x, rfl⟩, rfl⟩; exact ⟨_, ⟨x, rfl⟩, (hE k x).symm⟩
      · rintro ⟨_, ⟨x, rfl⟩, rfl⟩; exact ⟨_, ⟨x, rfl⟩, hE k x⟩
    let S := (axis i).map a.val.toMonoidHom
    have hS : S ∈ a.val • axes (Fin c.n) := ⟨axis i, ⟨i, rfl⟩, rfl⟩
    have hS' : (σ g) • S ∈ a.val • axes (Fin c.n) :=
      ha g ▸ (show (σ g) • S ∈ σ g • (a.val • axes (Fin c.n)) from ⟨S, hS, rfl⟩)
    obtain ⟨_, ⟨j, rfl⟩, hj⟩ := hS'
    refine ⟨j, ?_⟩
    rw [hline, hline]
    change (S.map f.toMonoidHom).map (ρ g).toMonoidHom = _
    change (axis j).map a.val.toMonoidHom = S.map (σ g).toMonoidHom at hj
    rw [hj, Subgroup.map_map S, Subgroup.map_map S]
    apply congrArg (fun z => S.map z)
    apply MonoidHom.ext
    intro x
    exact (f.apply_symm_apply ((ρ g) (f x))).symm

end HeinekenWitness.Remak
