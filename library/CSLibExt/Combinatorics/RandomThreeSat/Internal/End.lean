/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Combinatorics.RandomThreeSat.Internal.Frame
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A subcriticality test for the final random matching

Pure literals may be given separate variables. Only the mixed degree pairs contribute to
the number of ordered pairs of distinct tokens at a variable after this splitting.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.RandomThreeSatWanted.Internal

noncomputable section

open Finset Filter Topology Occupancy Rates
open scoped BigOperators

variable {n : ℕ}

/-- Ordered pairs of distinct tokens at a variable carrying both signs. -/
def mixedPairs (i j : ℕ) : ℝ :=
  if 1 ≤ i ∧ 1 ≤ j then falling (i+j) else 0

/-- Ordered pairs of different occurrences at mixed variables. -/
def Frame.pairs (F : Frame n) : ℝ := stat F.label mixedPairs

/-- Reference number of positions per variable. -/
def Point.mass (p : Point) : ℝ := 2 * p.two + 3 * p.three

/-- Reference number of ordered within-clause position pairs per variable. -/
def Point.fan (p : Point) : ℝ := 2 * p.two + 6 * p.three

/-- Truncated bound on the mixed-variable pair density. -/
def Point.pairs (p : Point) (K : ℕ) : ℝ :=
  ∑ ij ∈ square K, falling (ij.1 + ij.2) * p.bound ij.1 ij.2

/-- Nonnegative clause densities, positive mass and a strict uniform bound on branching. -/
def Subcritical (p : Point) : Prop :=
  0 ≤ p.two ∧ 0 ≤ p.three ∧ 0 < p.mass ∧ ∃ L : ℝ, 0 ≤ L ∧
    p.fan * L < p.mass^2 ∧ ∀ K : ℕ, 17 ≤ K → p.pairs K ≤ L

private theorem falling_add (i j : ℕ) : falling (i+j) = falling i + falling j + 2 * (i : ℝ)*j := by
  cases i <;> cases j <;> simp [falling, Nat.add_comm, Nat.add_left_comm]
  ring

private theorem point_pairs (s : Slab) (u : ℝ) (K : ℕ) :
    (point s u).pairs K = (weight s u K (sameTerm s u) +
      2 * weight s u K (mixTerm s u)) * s.B u ^ 2 := by
  simp only [Point.pairs, point, weight, mul_sum, ← sum_add_distrib, sum_mul]
  refine sum_congr rfl fun ij hij => ?_
  simp only [square, mem_product, mem_Ico] at hij
  have h : s.B u ^ (ij.1+ij.2-2) * s.B u ^ 2 = s.B u ^ (ij.1+ij.2) := by
    rw [← pow_add, Nat.sub_add_cancel (by omega)]
  rw [falling_add, Slab.bound, ← h, sameTerm, mixTerm]
  ring

-- A good final slab has a subcritical right endpoint.
theorem subcritical_end {s : Slab} (hs : Good s) (hf : Final s) :
    Subcritical (point s 1) := by
  have hu : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one,le_rfl⟩
  have hx := sub_pos.mpr (hs.Y_lt_A hu)
  have ha := hs.A_pos hu
  have hy := s.Y_nonneg hu
  have hb := hs.B_pos hu
  have hq := q_pos
  have he : (point s 1).mass = s.stubs 1 := by
    rw [Point.mass, Slab.stubs_eq, add_comm]; rfl
  have hfan : (point s 1).fan = 2 * q * (s.A 1 - s.Y 1)^2 * s.A 1 := by
    simp only [Point.fan, point, Slab.twos, Slab.threes]
    ring
  have hm : 0 < q - margin := by norm_num [q,margin,scale]
  refine ⟨?_,?_,he.symm ▸ hs.stubs_pos hu, (q - margin) / (2 * s.A 1) * s.B 1 ^ 2,
    by positivity, ?_, ?_⟩
  · change 0 ≤ s.twos 1
    unfold Slab.twos; positivity
  · change 0 ≤ s.threes 1
    unfold Slab.threes; positivity
  · rw [hfan, he, Slab.stubs]
    field_simp
    nlinarith [margin_pos]
  · intro K hK
    rw [point_pairs]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    rw [le_div_iff₀ (by positivity)]
    linarith only [hs.terminal hf hK]

private theorem pairs_nonneg (i j : ℕ) : 0 ≤ falling (i+j) := by unfold falling; positivity

-- The total mixed-variable pair count is nonnegative.
theorem Frame.pairs_nonneg (F : Frame n) : 0 ≤ F.pairs := by
  unfold Frame.pairs stat
  refine sum_nonneg fun i _ => ?_
  unfold mixedPairs
  split
  · unfold falling; positivity
  · exact le_rfl

private theorem cell_eq (i j : ℕ) (K : ℕ) (h : (i, j) ∈ square K) :
    ∑ ij ∈ square K, falling (ij.1 + ij.2) * cell ij.1 ij.2 i j = falling (i+j) := by
  rw [sum_eq_single_of_mem (i,j) h]
  · simp [cell]
  · intro ij _ hn
    have hne : ¬(i = ij.1 ∧ j = ij.2) := fun h => hn (Prod.ext h.1.symm h.2.symm)
    simp [cell,hne]

private theorem pointwise_tail {b η : ℝ} (hb : 1 < b) (hη : 0 < η) {K : ℕ}
    (hk : ∀ k ≥ K, (k : ℝ) ^ 2 / b ^ k ≤ η) (i j : ℕ) :
    mixedPairs i j ≤ (∑ ij ∈ square K, falling (ij.1 + ij.2) * cell ij.1 ij.2 i j) +
      η * expWeight b i j := by
  have hb' := zero_lt_one.trans hb
  have he : 0 ≤ η * expWeight b i j := by unfold expWeight; positivity
  have hg : 0 ≤ ∑ ij ∈ square K, falling (ij.1 + ij.2) * cell ij.1 ij.2 i j := by
    refine sum_nonneg fun ij _ => mul_nonneg (pairs_nonneg _ _) ?_
    unfold cell; split <;> simp
  unfold mixedPairs
  split
  · by_cases h : (i,j) ∈ square K
    · rw [cell_eq i j K h]; exact le_add_of_nonneg_right he
    · simp only [square, mem_product, mem_Ico] at h
      refine le_add_of_nonneg_of_le hg (le_trans ?_
        ((div_le_iff₀ (pow_pos hb' (i+j))).mp (hk (i+j) (by omega))))
      rw [falling, sq]
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.sub_le _ _)) (Nat.cast_nonneg _)
  · exact add_nonneg hg he

private theorem bound_pairs {F : Frame n} {p : Point} {b M δ η : ℝ} {K : ℕ}
    (hb : 1 < b) (hη : 0 < η) (hk : ∀ k ≥ K, (k : ℝ) ^ 2 / b ^ k ≤ η)
    (h : Fits F p b M K δ) :
    F.pairs ≤ n * (p.pairs K + δ * (∑ ij ∈ square K, falling (ij.1+ij.2)) + η*M) := by
  unfold Frame.pairs stat
  refine le_trans (sum_le_sum fun v _ => pointwise_tail hb hη hk
    (count F.label (v,true)) (count F.label (v,false))) ?_
  rw [sum_add_distrib, sum_comm]
  simp only [← mul_sum]
  rw [mul_add]
  apply add_le_add
  · rw [Point.pairs, mul_sum, ← sum_add_distrib, mul_sum]
    refine sum_le_sum fun ij hij => ?_
    have h₀ := mul_le_mul_of_nonneg_left (h.2.2.2.2 ij hij) (pairs_nonneg ij.1 ij.2)
    unfold stat at h₀
    exact h₀.trans (by ring_nf; exact le_rfl)
  · exact (mul_le_mul_of_nonneg_left h.2.1 hη.le).trans (by ring_nf; exact le_rfl)

private theorem pairs_control {p : Point} {b M ε L : ℝ} (hb : 1 < b) (hM : 0 < M)
    (hε : 0 < ε) (hL : ∀ K : ℕ, 17 ≤ K → p.pairs K ≤ L) :
    ∃ K : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∀ {n : ℕ} (F : Frame n), Fits F p b M K δ →
      F.pairs ≤ n * (L + ε) := by
  let η := ε / (2 * M)
  have hη : 0 < η := by unfold η; positivity
  have ht := tendsto_pow_const_div_const_pow_of_one_lt 2 hb
  obtain ⟨K,hK⟩ := eventually_atTop.1 (((tendsto_order.1 ht).2 η hη).and (eventually_ge_atTop 17))
  let W := ∑ ij ∈ square K, falling (ij.1+ij.2)
  have hw : 0 ≤ W := sum_nonneg fun _ _ => pairs_nonneg _ _
  let δ := ε / 2 / (W+1)
  have hδ : 0 < δ := by unfold δ; positivity
  refine ⟨K,δ,hδ,fun {n} F h => ?_⟩
  have he : δ * (W+1) = ε/2 := div_mul_cancel₀ _ (by positivity)
  have hm : η * M = ε/2 := by unfold η; field_simp
  refine (bound_pairs hb hη (fun k hk => (hK k hk).1.le) h).trans ?_
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  change p.pairs K + δ * W + η*M ≤ L + ε
  linarith [hL K (hK K le_rfl).2]

/-- Uniform small failure when mass and branching bounds have fixed slack. -/
def SparseMatching (b : ℝ) : Prop :=
  ∀ a c L : ℝ, 0 ≤ a → 0 ≤ c → 0 < 2*a + 3*c → 0 < L →
    (2*a + 6*c) * L < (2*a + 3*c)^2 →
    ∀ M : ℝ, 0 < M → ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ n : ℕ in atTop, ∀ F : Frame n, F.Valid → stat F.label (expWeight b) ≤ M*n →
        |F.num 2 - n*a| ≤ δ*n → |F.num 3 - n*c| ≤ δ*n →
        F.pairs ≤ n*L → F.failure ≤ ε

-- For `b > 1`, the sparse matching estimate gives safety at each subcritical point.
theorem safe_of_subcritical {b : ℝ} (hb : 1 < b) (h : SparseMatching b) {p : Point}
    (hp : Subcritical p) : Safe b p := by
  obtain ⟨h₂,h₃,hm,L,hL,hgap,hw⟩ := hp
  have hf : 0 < p.fan := by unfold Point.fan; unfold Point.mass at hm; linarith
  let η := (p.mass ^ 2 - p.fan * L) / (2 * p.fan)
  have hη : 0 < η := div_pos (sub_pos.mpr hgap) (by positivity)
  have hgap' : p.fan * (L+η) < p.mass ^ 2 := by
    have he : η * (2 * p.fan) = p.mass ^ 2 - p.fan * L := div_mul_cancel₀ _ (by positivity)
    linarith
  intro M hM ε hε
  obtain ⟨δ,hδ,ht⟩ := h p.two p.three (L+η) h₂ h₃ hm (by positivity) hgap' M hM ε hε
  obtain ⟨K,γ,hγ,hp⟩ := pairs_control hb hM hη hw
  refine ⟨K, min δ γ, lt_min hδ hγ, ?_⟩
  filter_upwards [ht] with n hn
  rintro F ⟨hvalid,he,hx,hy,hcells⟩
  have h₀ := mul_le_mul_of_nonneg_right (min_le_left δ γ) (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  have h₁ := mul_le_mul_of_nonneg_right (min_le_right δ γ) (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  refine hn F hvalid he (hx.trans h₀) (hy.trans h₀) (hp F
    ⟨hvalid,he,hx.trans h₁,hy.trans h₁, fun ij hij => (hcells ij hij).trans ?_⟩)
  exact mul_le_mul_of_nonneg_left (add_le_add_right (min_le_right _ _) _) (Nat.cast_nonneg n)

end

end MathlibExt.Combinatorics.RandomThreeSatWanted.Internal
