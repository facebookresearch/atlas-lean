/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.FreeGroup.Reduce
public import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic

/-!
# Free pairs from four limiting operators

On a normed space, take four nonzero linear maps with a common upper
norm bound, one for each signed generator. On the image of each map,
the opposite map vanishes and every other map, including the map itself,
is bounded below by a positive multiple of the input norm.
If the signed actions of a pair are sufficiently close to these maps after
nonzero rescaling, the pair generates a free subgroup. We only track transitions between the
four cones that correspond to adjacent letters of a reduced word.
-/

namespace MathlibExt.GroupTheory.LinearGroupFreePair

/-- The four signed letters for a pair of group elements. -/
public abbrev Letter := Fin 2 × Bool

/-- Change the sign of a letter, keeping its generator. -/
@[expose] public def opposite (i : Letter) : Letter := (i.1, !i.2)

/-- Changing the sign of a letter twice preserves it. -/
@[simp] public theorem opposite_opposite (i : Letter) : opposite (opposite i) = i := by
  simp [opposite]

variable {G X : Type*} [Group G]

/-- Evaluate a signed letter in a given pair of group elements. -/
@[expose] public def signed (g : Fin 2 → G) (i : Letter) : G :=
  bif i.2 then g i.1 else (g i.1)⁻¹

/-- Evaluating the opposite letter gives the inverse. -/
@[simp] public theorem signed_opposite (g : Fin 2 → G) (i : Letter) :
    signed g (opposite i) = (signed g i)⁻¹ := by
  cases i with | mk j b => cases b <;> simp [signed, opposite]

private theorem word_transition (g : Fin 2 → G) (ρ : G →* Function.End X)
    (D : Letter → Set X)
    (h : ∀ i k, k ≠ opposite i → ∀ x ∈ D k, ρ (signed g i) x ∈ D i)
    (i : Letter) (w : List Letter) (hw : FreeGroup.IsReduced (i :: w)) :
    ∃ j : Letter, ∀ k ≠ j, ∀ x ∈ D k, ρ (((i :: w).map (signed g)).prod) x ∈ D i := by
  induction w generalizing i with
  | nil => exact ⟨opposite i, by simpa using h i⟩
  | cons a w ih =>
    obtain ⟨ha, hw⟩ := FreeGroup.isReduced_cons_cons.mp hw
    have he : a ≠ opposite i := by
      rintro rfl
      have e := ha rfl
      simp [opposite] at e
    obtain ⟨j, hj⟩ := ih a hw
    refine ⟨j, fun k hk x hx ↦ ?_⟩
    rw [List.map_cons, List.prod_cons, map_mul]
    exact h i a he _ (hj k hk x hx)

/-- Let a group act on a set with four pairwise disjoint nonempty domains
indexed by the signed letters. If each signed generator sends every
domain except the opposite one into its own, the pair freely generates. -/
public theorem free_of_transitions (g : Fin 2 → G) (ρ : G →* Function.End X)
    (D : Letter → Set X) (hne : ∀ i, (D i).Nonempty)
    (hd : ∀ i j, i ≠ j → Disjoint (D i) (D j))
    (h : ∀ i k, k ≠ opposite i → ∀ x ∈ D k, ρ (signed g i) x ∈ D i) :
    Function.Injective (FreeGroup.lift g) := by
  rw [injective_iff_map_eq_one]
  intro w hw
  have hr : FreeGroup.IsReduced w.toWord := FreeGroup.isReduced_toWord
  rw [← FreeGroup.mk_toWord (x := w), FreeGroup.lift_mk] at hw
  cases he : w.toWord with
  | nil => exact FreeGroup.toWord_eq_nil_iff.mp he
  | cons i v =>
    rw [he] at hw hr
    change ((i :: v).map (signed g)).prod = 1 at hw
    obtain ⟨j, hj⟩ := word_transition g ρ D h i v hr
    have aux : ∀ i j : Letter, ∃ k : Letter, k ≠ i ∧ k ≠ j := by decide
    obtain ⟨k, hi, hk⟩ := aux i j
    obtain ⟨x, hx⟩ := hne k
    have hm := hj k hk x hx
    rw [hw, map_one] at hm
    exact (Set.disjoint_left.mp (hd k i hi) hx hm).elim

variable {E : Type*} [NormedAddCommGroup E] {c M : ℝ}

private theorem cone_step (hc : 0 < c) (hc' : c ≤ 1) (hM : 1 ≤ M)
    (x y z : E) (F B : E → E) (hx : 0 < ‖x‖) (hz : c * ‖x‖ ≤ ‖z‖)
    (he : 4 * M * ‖y - z‖ ≤ c ^ 2 * ‖x‖)
    (hf : 2 * c * ‖z‖ ≤ ‖F z‖) (hb : B z = 0)
    (hF : ‖F y - F z‖ ≤ M * ‖y - z‖) (hB : ‖B y - B z‖ ≤ M * ‖y - z‖) :
    0 < ‖y‖ ∧ c * ‖y‖ ≤ ‖F y‖ ∧ ‖B y‖ < c * ‖y‖ := by
  have hz0 : 0 < ‖z‖ := (mul_pos hc hx).trans_le hz
  have herr : 4 * M * ‖y - z‖ ≤ c * ‖z‖ := by
    nlinarith [mul_le_mul_of_nonneg_left hz hc.le]
  have he' : 4 * ‖y - z‖ ≤ ‖z‖ := by nlinarith [norm_nonneg (y - z)]
  have hy : ‖z‖ ≤ ‖y‖ + ‖y - z‖ := by linarith [norm_sub_norm_le z y, norm_sub_rev z y]
  have hy' : ‖y‖ ≤ ‖z‖ + ‖y - z‖ := by linarith [norm_sub_norm_le y z]
  have hs := mul_le_mul_of_nonneg_right (hc'.trans hM) (norm_nonneg (y - z))
  refine ⟨by linarith, ?_, ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left hy' hc.le, norm_sub_norm_le (F z) (F y),
      norm_sub_rev (F z) (F y), mul_pos hc hz0]
  · rw [hb, sub_zero] at hB
    nlinarith [mul_le_mul_of_nonneg_left hy hc.le, mul_pos hc hz0]

variable {K : Type*} [NormedField K] [NormedSpace K E]

private def cone (L : Letter → Module.End K E) (c : ℝ) (i : Letter) : Set E :=
  {x | 0 < ‖x‖ ∧ ‖L (opposite i) x‖ < c * ‖x‖ ∧
    ∀ j ≠ opposite i, c * ‖x‖ ≤ ‖L j x‖}

private theorem cone_disjoint (L : Letter → Module.End K E) (c : ℝ)
    (i j : Letter) (h : i ≠ j) : Disjoint (cone L c i) (cone L c j) := by
  have he : opposite i ≠ opposite j := fun e ↦ h (by simpa using congrArg opposite e)
  exact Set.disjoint_left.mpr fun _ hi hj ↦ hi.2.1.not_ge (hj.2.2 _ he)

private theorem cone_smul (L : Letter → Module.End K E) {i : Letter} {x : E}
    (hx : x ∈ cone L c i) {a : K} (ha : a ≠ 0) : a • x ∈ cone L c i := by
  have hp := norm_pos_iff.mpr ha
  refine ⟨by rw [norm_smul]; exact mul_pos hp hx.1, ?_, fun j hj ↦ ?_⟩
  · rw [map_smul, norm_smul, norm_smul, mul_left_comm c]
    exact mul_lt_mul_of_pos_left hx.2.1 hp
  · rw [map_smul, norm_smul, norm_smul, mul_left_comm c]
    exact mul_le_mul_of_nonneg_left (hx.2.2 _ hj) hp.le

/-- Four nonzero linear maps on a normed space with a common norm bound
`M ≥ 1` define a free pair criterion. On each image the opposite map
must vanish, and each other map must give an output norm at least
`2c` times the input norm, with `0 < c ≤ 1`.
If a linear action of the signed generators differs from those maps,
after nonzero rescalings, by at most `c² / (4M)` times the input norm,
the lift of the pair is injective. -/
public theorem free_of_cones (g : Fin 2 → G) (ρ : G →* Module.End K E)
    (L : Letter → Module.End K E) (hc : 0 < c) (hc' : c ≤ 1) (hM : 1 ≤ M)
    (hn : ∀ i, L i ≠ 0) (hb : ∀ i x, ‖L i x‖ ≤ M * ‖x‖)
    (hz : ∀ i x, L (opposite i) (L i x) = 0)
    (ht : ∀ i j, j ≠ opposite i → ∀ x, 2 * c * ‖L i x‖ ≤ ‖L j (L i x)‖)
    (he : ∀ i, ∃ a : K, a ≠ 0 ∧
      ∀ x, 4 * M * ‖a • ρ (signed g i) x - L i x‖ ≤ c ^ 2 * ‖x‖) :
    Function.Injective (FreeGroup.lift g) := by
  let act : G →* Function.End E :=
    { toFun := fun g x ↦ ρ g x
      map_one' := by rw [map_one]; rfl
      map_mul' := fun x y ↦ by rw [map_mul]; rfl }
  refine free_of_transitions g act (cone L c) ?_ (cone_disjoint L c) ?_
  · intro i
    obtain ⟨x, hx⟩ : ∃ x, L i x ≠ 0 := by
      by_contra! h
      exact hn i (LinearMap.ext h)
    have hp := norm_pos_iff.mpr hx
    refine ⟨L i x, hp, by rw [hz, norm_zero]; exact mul_pos hc hp, fun j hj ↦ ?_⟩
    exact (show c * ‖L i x‖ ≤ 2 * c * ‖L i x‖ by linarith [mul_pos hc hp]).trans
      (ht i j hj x)
  · intro i k hk x hx
    have hi : i ≠ opposite k := fun e ↦ hk (by simp [e])
    obtain ⟨a, ha, he⟩ := he i
    let y := a • ρ (signed g i) x
    have bound (j : Letter) : ‖L j y - L j (L i x)‖ ≤ M * ‖y - L i x‖ := by
      rw [← map_sub]; exact hb _ _
    have aux (j : Letter) (hj : j ≠ opposite i) :=
      cone_step hc hc' hM x y (L i x) (L j) (L (opposite i)) hx.1 (hx.2.2 i hi)
        (he x) (ht i j hj x) (hz i x) (bound j) (bound _)
    have hnop : ∀ i : Letter, i ≠ opposite i := by decide
    obtain ⟨hy, _, ho⟩ := aux i (hnop i)
    have hy' : y ∈ cone L c i := ⟨hy, ho, fun j hj ↦ (aux j hj).2.1⟩
    have h := cone_smul L hy' (inv_ne_zero ha)
    dsimp only [y] at h
    rw [inv_smul_smul₀ ha] at h
    exact h

end MathlibExt.GroupTheory.LinearGroupFreePair
