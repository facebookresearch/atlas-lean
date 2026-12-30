/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.JuschenkoMonod.HalfLineAction
public import MathlibExt.GroupTheory.JuschenkoMonod.LayerCake
import MathlibExt.GroupTheory.JuschenkoMonod.TruncatedEnergy
import MathlibExt.GroupTheory.JuschenkoMonod.CubeMass

/-! # Finite Følner sets for the affine half-line action

For a finite family, choose a displacement bound also covering its toggled coordinates.
Normalize the product vectors truncated beyond these sites. Their uniform energy budget
tends to zero, so their squared weights have arbitrarily small relative loss. The finite
layer-cake argument selects a nonempty set of finite subsets with small summed exit count.
-/

public section

namespace MathlibExt.GroupTheory.JuschenkoMonod

open Filter
open scoped Topology symmDiff
private theorem bounds (g : wobblingGroup) : ∃ b : ℕ,
    (∀ i, (g.val i - i).natAbs ≤ b) ∧ (halfLineOffset g).card ≤ b ∧
    ∀ i : ℤ, g.val i ∈ halfLineOffset g → i.natAbs ≤ b ∧ (g.val i).natAbs ≤ b := by
  obtain ⟨m, hm⟩ := g.property
  let D := halfLineOffset g
  let k := D.sup Int.natAbs
  refine ⟨m + k + D.card, fun i => by have h := hm i; omega,
    show D.card ≤ m + k + D.card by omega, fun i hi => ?_⟩
  have h₁ : (g.val i).natAbs ≤ k := Finset.le_sup hi
  have h₂ := hm i
  omega

/-- For any finite family of bounded-displacement permutations of the integers, with each
acting on finite sets by its half-line correction, the total relative exit count of a finite
nonempty family of finite subsets can be made arbitrarily small. -/
theorem halfLineAction_folner {I : Type*} (π : I → wobblingGroup) (K : Finset I)
    (d : ℝ) (hd : 0 < d) :
    ∃ A : Finset (Finset ℤ), A.Nonempty ∧
      (∑ g ∈ K, (exits (halfLineAction (π g)) A : ℝ)) < d * A.card := by
  classical
  choose b hb using fun i : I => bounds (π i)
  let B := K.sup b
  let t := d / (4 * ((K.card : ℝ) + 1))
  have ht : 0 < t := by dsimp [t]; positivity
  have hnear := (affineBudget_tendsto B).eventually_lt_const (sq_pos_of_pos ht)
  obtain ⟨n, hn, he⟩ := ((eventually_ge_atTop (1 : ℕ)).and hnear).exists
  have hn' : 0 < n := hn
  have htend := (radialFactor_tail hn').eventually_lt_const (by positivity : (0 : ℝ) < 2/n)
  obtain ⟨R, hBR, hR⟩ := ((eventually_ge_atTop B).and htend).exists
  let U := Finset.Icc (-(R : ℤ)) (R : ℤ)
  let r (i : ℤ) := truncatedFactor n R i.natAbs
  have supp (i : ℤ) (hi : i ∉ U) : r i = 0 := by
    have h : ¬ (-(R : ℤ) ≤ i ∧ i ≤ R) := fun h => hi (Finset.mem_Icc.mpr h)
    simp [r, truncatedFactor, show ¬i.natAbs ≤ R by omega]
  let w := cubeMass U r
  have pos (E : Finset ℤ) : 0 ≤ w E := sq_nonneg _
  have hmass : (∑ E ∈ U.powerset, w E) = 1 := cubeMass_sum U r
  have small (i : I) (hi : i ∈ K) : loss (halfLineAction (π i)) w U.powerset ≤ 3*t := by
    have hle : b i ≤ B := Finset.le_sup hi
    obtain ⟨bd, hcard, hsite⟩ := hb i
    have energy := truncated_affine_energy (π i).val (halfLineOffset (π i)) hn' hBR hR.le
      (fun x => (bd x).trans hle) (hcard.trans hle) (fun x hx =>
        ⟨((hsite x hx).1).trans hle, ((hsite x hx).2).trans hle⟩)
    have hl := cubeMass_loss_le (π i).val (halfLineOffset (π i)) U r
      (fun j => (truncatedFactor_mem ..).1) supp _ energy ht
    have he' : affineBudget n B / t < t := (div_lt_iff₀ ht).mpr (by simpa [sq] using he)
    have heq : (⇑(halfLineAction (π i))) =
        fun E => E.map (π i).val.toEmbedding ∆ halfLineOffset (π i) :=
      funext (halfLineAction_apply _)
    rw [heq]
    exact hl.trans (by linarith)
  apply exists_small_exits (fun i => halfLineAction (π i)) K d U.powerset w pos
    (fun _ => cubeMass_out supp)
  rw [hmass, mul_one]
  have hsum := Finset.sum_le_sum small
  simp only [Finset.sum_const, nsmul_eq_mul] at hsum
  apply hsum.trans_lt
  have hscale : t * (4 * ((K.card : ℝ) + 1)) = d := div_mul_cancel₀ _ (by positivity)
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) K.card) ht.le]

end MathlibExt.GroupTheory.JuschenkoMonod
