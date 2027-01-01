/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.UnitDistance.Basic
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Unit-distance drawings of Cartesian powers

`SimpleGraph.UnitDistEmbedding.cartesianPower` combines finite drawings by rotating
one factor to avoid coincidences. Only edges, not all pairs at unit distance, matter.
-/

namespace SimpleGraph

variable {V : Type*} (G : SimpleGraph V)

/-- **Cartesian power.** Words are adjacent when they agree except in one coordinate,
where the two letters are adjacent in `G`. -/
@[expose] public def cartesianPower (d : ℕ) : SimpleGraph (Fin d → V) where
  Adj x y := ∃ i, G.Adj (x i) (y i) ∧ ∀ j, j ≠ i → x j = y j
  symm := by
    constructor
    rintro x y ⟨i, h, he⟩
    exact ⟨i, h.symm, fun j hj ↦ (he j hj).symm⟩
  loopless := ⟨by rintro x ⟨i, h, _⟩; exact h.ne rfl⟩

private theorem exists_rotation {X Y : Type*} [Finite X] [Finite Y]
    (f : X ↪ ℂ) (g : Y ↪ ℂ) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ Function.Injective (fun p : X × Y ↦ f p.1 + u * g p.2) := by
  let : Infinite Circle := Infinite.of_injective _ (AddCircle.injective_toCircle
    (show (1 : ℝ) ≠ 0 from one_ne_zero))
  let bad (p : (X × Y) × (X × Y)) := (f p.2.1 - f p.1.1) / (g p.1.2 - g p.2.2)
  have hf : ((fun z : Circle ↦ (z : ℂ)) ⁻¹' Set.range bad).Finite :=
    (Set.finite_range bad).preimage (show Function.Injective (fun z : Circle ↦ (z : ℂ))
      from Subtype.val_injective).injOn
  obtain ⟨u, hu⟩ := hf.exists_notMem
  refine ⟨u, Circle.norm_coe u, ?_⟩
  rintro ⟨x, y⟩ ⟨x', y'⟩ (h : f x + (u : ℂ) * g y = f x' + (u : ℂ) * g y')
  by_cases he : y = y'
  · subst y'
    exact Prod.ext (f.injective (add_right_cancel h)) rfl
  · exfalso
    apply hu
    refine ⟨((x, y), (x', y')), ?_⟩
    apply (div_eq_iff (sub_ne_zero.mpr (g.injective.ne he))).2
    rw [mul_sub]
    linear_combination -h

variable {G} [Finite V]

/-- **Unit-distance drawings of Cartesian powers.** Every finite Cartesian power of a
finite graph admitting a unit-distance drawing in the complex plane admits one too. -/
public theorem UnitDistEmbedding.cartesianPower (e : G.UnitDistEmbedding ℂ) (d : ℕ) :
    Nonempty ((G.cartesianPower d).UnitDistEmbedding ℂ) := by
  induction d with
  | zero => exact ⟨.subsingleton _ 0⟩
  | succ d ih =>
    obtain ⟨t⟩ := ih
    obtain ⟨u, hu, hinj⟩ := exists_rotation e.p t.p
    let split (x : Fin (d + 1) → V) : V × (Fin d → V) := (x 0, fun i ↦ x i.succ)
    have hs : Function.Injective split := by
      intro x y h
      funext i
      exact Fin.cases (congrArg Prod.fst h) (fun j ↦ congrFun (congrArg Prod.snd h) j) i
    refine ⟨⟨⟨_, hinj.comp hs⟩, ?_⟩⟩
    rintro x y ⟨i, h, he⟩
    change dist (e.p (x 0) + u * t.p (fun j ↦ x j.succ))
      (e.p (y 0) + u * t.p (fun j ↦ y j.succ)) = 1
    cases i using Fin.cases with
    | zero =>
      have ht : (fun j : Fin d ↦ x j.succ) = (fun j ↦ y j.succ) :=
        funext fun j ↦ he _ j.succ_ne_zero
      rw [ht, dist_add_right, e.unit_dist h]
    | succ i =>
      have ht : (G.cartesianPower d).Adj (fun j ↦ x j.succ) (fun j ↦ y j.succ) :=
        ⟨i, h, fun j hj ↦ he _ (Fin.succ_injective _ |>.ne hj)⟩
      rw [he _ i.succ_ne_zero.symm, dist_add_left, dist_eq_norm, ← mul_sub, norm_mul, hu,
        one_mul, ← dist_eq_norm, t.unit_dist ht]

end SimpleGraph
