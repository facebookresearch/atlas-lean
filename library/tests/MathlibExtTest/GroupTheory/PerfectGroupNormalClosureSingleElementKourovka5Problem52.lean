/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Order.Group.OrderIso
import Mathlib.Algebra.Order.Monoid.Unbundled.TypeTags
import Mathlib.Algebra.Order.Field.Rat
import MathlibExt.GroupTheory.PerfectGroupNormalClosureSingleElementKourovka5Problem52
import MathlibExt.GroupTheory.WiegoldNormalRank.CyclicReduction
import MathlibExt.GroupTheory.WiegoldNormalRank.ForestPiece
import MathlibExt.GroupTheory.WiegoldNormalRank.OpenedPieces
import MathlibExt.GroupTheory.WiegoldNormalRank.WeakDiskSigns
import MathlibExt.GroupTheory.WiegoldNormalRank.SignIncidence
import MathlibExt.GroupTheory.WiegoldNormalRank.AlternatingEars
import MathlibExt.GroupTheory.WiegoldNormalRank.AlternatingRoot
import MathlibExt.GroupTheory.WiegoldNormalRank.Candidate
import MathlibExt.GroupTheory.WiegoldNormalRank.StackedWitness
import MathlibExt.GroupTheory.WiegoldNormalRank.BasedSurgery
import MathlibExt.GroupTheory.WiegoldNormalRank.PathSurgery
import MathlibExt.GroupTheory.WiegoldNormalRank.ChordLabels
import MathlibExt.GroupTheory.WiegoldNormalRank.CutPolygonMap
import MathlibExt.GroupTheory.WiegoldNormalRank.SewnPerimeters
import MathlibExt.GroupTheory.WiegoldNormalRank.StemSewing
import MathlibExt.GroupTheory.WiegoldNormalRank.CutOpenDisk
import MathlibExt.GroupTheory.WiegoldNormalRank.DiskTurns
import MathlibExt.GroupTheory.WiegoldNormalRank.LexAction
import MathlibExt.GroupTheory.WiegoldNormalRank.SeparateLetters

/-!
# Tests for the normal-rank obstruction

Exercise the frozen refutation, a conjugated negative power of a four-syllable relator, and
its signed rim index. The smaller examples test ordered actions, flat words, and the edge
pairings that distinguish disk pieces from annular pieces.
-/

open Monoid.Coprod MathlibExt.GroupTheory.WiegoldNormalRank

private abbrev Z := Multiplicative ℤ

-- The square has zero total displacement; the diagonal joining opposite corners has displacement
-- two, not zero. Giving that diagonal the identity label makes neither new face flat.
example : let u := [Multiplicative.ofAdd (1 : ℤ), Multiplicative.ofAdd 1]
          let v := [Multiplicative.ofAdd (-1 : ℤ), Multiplicative.ofAdd (-1)]
          (u ++ v).prod = (1 : Z) ∧ u.prod ≠ 1 ∧ v.prod ≠ 1 := by decide

example : Subgroup.normalClosure
    {((inl (Multiplicative.ofAdd (2 : ℤ)) * inr (Multiplicative.ofAdd (3 : ℤ)) : Z ∗ Z) ^ (-2 : ℤ))}
      ≠ ⊤ := by
  have h := normalClosure_short_ne_top (A := Z) (fun _ _ c h ↦ Int.add_le_add_right h c.toAdd)
    (Multiplicative.ofAdd (2 : ℤ)) (Multiplicative.ofAdd (3 : ℤ)) 1 (-2)
  simpa using h

example (x : Lex (Fin 2 → ℤ)) :
    lexAction (fun _ : Fin 2 ↦ MonoidHom.id (ℤ ≃o ℤ)) (OrderIso.addRight 3) x 1 = x 1 + 3 := rfl

example : ∃ σ : (ℚ ≃o ℚ) →* ℚ ≃o ℚ, σ (OrderIso.addRight 1) 5 < σ 1 0 := by
  apply exists_action_separating_letters (MonoidHom.id (ℚ ≃o ℚ)) (x := 0) (y := 5) _ (by decide)
  intro h
  have h₀ : (0 : ℚ) = 0 + 1 := DFunLike.congr_fun h 0
  exact zero_ne_one ((zero_add (1 : ℚ)) ▸ h₀)

-- The two right syllables agree. The cut must be allowed to move to the left syllables.
private noncomputable def four (i : ℕ) : ℝ ≃o ℝ :=
  OrderIso.addRight (if i % 4 = 0 then 2 else 1)

example : ∃ (σ : (ℝ ≃o ℝ) ∗ (ℝ ≃o ℝ) →* Lex (Fin 16 → ℝ) ≃o Lex (Fin 16 → ℝ))
    (x : Lex (Fin 16 → ℝ)), σ (alternatingPrefix four 4)⁻¹ x = x ∧
      Function.Injective (fun i : Fin 4 ↦ σ (alternatingPrefix four i.val)⁻¹ x) := by
  apply relative_stacking (n := 4) (g := four) (MonoidHom.id _) Function.injective_id
  · intro j
    simp [four]
  · decide
  · intro j h
    have h₀ := DFunLike.congr_fun h (0 : ℝ)
    change 0 + (if j % 4 = 0 then (2 : ℝ) else 1) = 0 at h₀
    split at h₀ <;> norm_num at h₀
  · intro d hd hd' hpar hper
    obtain rfl : d = 2 := by omega
    have h₀ := DFunLike.congr_fun (hper 0) (0 : ℝ)
    change (0 : ℝ) + 1 = 0 + 2 at h₀
    norm_num at h₀

example (a b : Z) : DiskReduction ([⟨false, a⟩, ⟨true, b⟩, ⟨true, b⁻¹⟩, ⟨false, a⁻¹⟩] :
    List (Syllable Z)) := by
  apply diskReduction_of_coprod_eq_one
  simp

example (a b : Z) : HasCutPolygonMap ([⟨false, a⟩, ⟨true, b⟩, ⟨true, b⁻¹⟩, ⟨false, a⁻¹⟩] :
    List (Syllable Z)) := by
  apply cutPolygonMap_of_reduction
  apply diskReduction_of_coprod_eq_one
  simp

example (a : Z) : EarDisk ([⟨false, a⟩, ⟨true, 1⟩, ⟨false, a⁻¹⟩, ⟨true, 1⟩] :
    List (Syllable Z)) := by
  apply earDisk_of_flat _ (List.cons_ne_nil _ _)
  · change ([false, true, false, true, false] : List Bool).IsChain (· ≠ ·)
    decide
  · simp [spellingValue, syllableValue]

-- The connected one-edge sphere has two one-dart faces. No commutativity of the labels is needed.
private abbrev sphereEdge : Ribbon.Band (Fin 2) := ⟨(0, 1), by decide⟩

example {G : Type*} [Group G] (a : G) : Ribbon.ConjProduct [a⁻¹] a⁻¹ := by
  let lab : Fin 2 → G := fun i ↦ if i = 0 then a else a⁻¹
  let fs : List (List (Fin 2)) := [[0], [1]]
  have hf : Ribbon.FaceList fs := {
    nodup := by decide
    covers := by decide
    nonempty := by decide }
  have hp : Ribbon.facePerm fs = 1 := by simp [Ribbon.facePerm, fs]
  have hc : (Ribbon.sew (Ribbon.disks (Ribbon.facePerm fs)) [sphereEdge]).cc = ⊤ := by
    rw [hp]
    apply Setoid.eq_top_iff.mpr
    intro x y
    apply MetaMathlibExt.sup_sameCycle_setoid_swap_iff.mpr
    fin_cases x <;> fin_cases y <;> simp
  have he : MetaMathlibExt.cycleQuotientCount (Equiv.swap (0 : Fin 2) 1) + 1 = 2 := by
    have h := MetaMathlibExt.cycleQuotientCount_swap_mul_of_not_sameCycle
      (σ := (1 : Equiv.Perm (Fin 2))) (x := 0) (y := 1) (by simp)
    simpa [MetaMathlibExt.cycleQuotientCount_one] using h
  have result := Ribbon.genus_zero_boundary_product [] [0] [[1]] [sphereEdge] lab hf
    (by simp [Ribbon.Separate]) (by simp [sphereEdge, lab]) (fun d ho ↦ by
      fin_cases d <;> exfalso <;> exact ho sphereEdge (by simp) (by decide)) hc (by
        change MetaMathlibExt.cycleQuotientCount
          (Ribbon.pairing [sphereEdge] * Ribbon.facePerm fs) + 2 = 1 + 2
        rw [hp]; simp [Ribbon.pairing, sphereEdge]; omega) (by simp)
  simpa [Ribbon.wordValue, lab] using result

-- Self-sewing a single flat monochromatic square splits its boundary circuit in two.
-- The unsewn words are `a` and `a⁻¹`, not individually trivial.
example {G : Type*} [Group G] (a : G) (ha : a ≠ 1) :
    let lab (d : Fin 4) := if d = 1 then a else if d = 3 then a⁻¹ else 1
    let p := ([0, 1, 2, 3] : List (Fin 4)).formPerm
    lab 0 * lab 2 = 1 ∧ Ribbon.wordValue lab [0, 1, 2, 3] = 1 ∧
      Equiv.swap 0 2 * p = ([0, 1] : List (Fin 4)).formPerm * [2, 3].formPerm ∧
      Ribbon.wordValue lab [0, 1] ≠ 1 ∧ Ribbon.wordValue lab [2, 3] ≠ 1 := by
  dsimp only
  refine ⟨by simp, by simp [Ribbon.wordValue], ?_, by simpa [Ribbon.wordValue] using ha,
    by simpa [Ribbon.wordValue] using ha⟩
  exact Ribbon.split_perimeter 0 2 [1] [3] (by decide)

-- Two ears of the same color can be attached along their only segment edges. The resulting
-- component is still a disk (two disks and one band), with no exposed segments at all.
example : let pieces : List (List (Fin 4)) := [[0, 1], [2, 3]]
          let seams : List (Ribbon.Band (Fin 4)) := [⟨(0, 2), by decide⟩]
          let segments : List (Fin 4) := [0, 2]
          let exposed := segments.filter (fun d ↦ !(seams.flatMap Ribbon.ends).contains d)
          let q := (Ribbon.sew (Ribbon.disks (Ribbon.facePerm pieces)) seams).next
          pieces.length - seams.length = 1 ∧ exposed = [] ∧ q = [0, 1, 2, 3].formPerm := by
  refine ⟨rfl, rfl, ?_⟩
  ext d
  fin_cases d <;> rfl

-- A negative rim receives its identity at the beginning; the genuine inverse letters stay together.
example (a b : Z) : paddedRim ([⟨false, a⟩, ⟨true, b⟩] : List (Syllable Z)) (-1) =
    [⟨false, 1⟩, ⟨true, b⁻¹⟩, ⟨false, a⁻¹⟩] := by
  simp [paddedRim, powerSpelling, reverseSpelling]

-- Two positive windings and one negative winding of a two-letter word contribute six
-- actual junctures, not eight: the two rim pads are not segments.
example (a b : Z) : let w : List (Syllable Z) := [⟨false, a⟩, ⟨true, b⟩]
                    let k : Fin 2 → ℤ := ![2, -1]
                    Nat.card (RimJunctures fun i ↦ (paddedRim w (k i)).length) = 6 := by
  dsimp only
  rw [rimJunctures_card]
  change (∑ i : Fin 2, ((![2, -1] : Fin 2 → ℤ) i).natAbs) * 2 = 6
  decide

example : cyclicChanges [false, true, false, true] = 4 := by decide

-- A two-edge conjugator creates an internal two-dart circuit, not a third surviving boundary.
example : Ribbon.stemCircuits ([(1, 5), (2, 4)] : List (ℕ × ℕ)) [3] [0] =
    [[3, 2], [4, 1], [5, 0]] := rfl

example : (Nat.card (Quot (StemSewing.VertexSeam (s := fun _ : Fin 2 ↦ 1)
      (r := fun _ ↦ 3))) : ℤ) - Nat.card (Quot (StemSewing.EdgeSeam (s := fun _ : Fin 2 ↦ 1)
      (r := fun _ ↦ 3))) + 1 = -1 := by
  exact StemSewing.euler_sewn _ _

-- The surviving normal generator obstruction applies to long words, powers and conjugates.
example (t : (ℝ ≃o ℝ) ∗ (ℝ ≃o ℝ)) :
    let w := inl (OrderIso.addRight (1 : ℝ)) * inr (OrderIso.addRight (3 : ℝ)) *
      inl (OrderIso.addRight (2 : ℝ)) * inr (OrderIso.addRight (3 : ℝ))
    Subgroup.normalClosure {t * w ^ (-3 : ℤ) * t⁻¹} ≠ ⊤ := by
  have nt : Nontrivial (ℝ ≃o ℝ) := ⟨1, OrderIso.addRight 1, fun e ↦ by
    have val := DFunLike.congr_fun e 0
    change (0 : ℝ) = 0 + 1 at val
    linarith⟩
  exact line_free_product_ne_top (MonoidHom.id _) Function.injective_id _

-- A cut two positions into a double backwards winding starts at index three, not two.
example {A : Type*} [Group A] (a b c d : A) :
    let w : List (Syllable A) := [⟨false, a⟩, ⟨true, b⟩, ⟨false, c⟩, ⟨true, d⟩]
    spellingValue ((paddedRim w (-2)).rotate 2) = spellingValue (w.rotate 3) ^ (-2 : ℤ) := by
  intro w
  exact signed_rim_at w (-2) 2 (by decide) (by change 2 < 9; decide)

open MathlibExt.GroupTheory.PerfectGroupNormalClosureSingleElementKourovka5Problem52Wanted in
example : ¬finitelyGeneratedPerfectNormallyMonogenic :=
  finitelyGeneratedPerfectNormallyMonogenic_refuted

example : extendRational (OrderIso.addRight (2 : ℚ)) (3 : ℝ) = 5 := by
  have h := extendRational_rat (OrderIso.addRight (2 : ℚ)) 3
  norm_num at h ⊢
  exact h
