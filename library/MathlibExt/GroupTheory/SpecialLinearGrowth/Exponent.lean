/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.SpecialLinearGrowth.Translate
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Combinatorics.Additive.SmallTripling

/-!
# From bounded powers to a uniform exponent

Consider symmetric generating sets containing one in finite groups.
Two alternative bounds on the same power, of the form in
`uniform_exponent`, suffice above a fixed cardinality threshold.
Small tripling bounds the longer power. For large sets the positive
margins in the exponents absorb the constants. Below the threshold,
choose the exponent small enough that strict failure of tripling growth
forces the set to be closed under multiplication.
-/

@[expose] public noncomputable section

namespace MetaMathlibExt.SpecialLinearGrowth

open Finset Filter
open scoped Pointwise Topology

private theorem margins {n : ℕ} (hn : 0 < n) (d m l b : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      (∀ j ∈ range b, (j : ℝ) ^ (1 + δ) < j + 1) ∧
      1 / 2 + (1 + δ * l) * d ≤ (↑(d + 1 : ℕ) : ℝ) ∧
      ε * n / 2 + (1 - ε) * ((1 + δ * l) * ↑(n + m) - m) ≤ n := by
  have small : ∀ᶠ δ : ℝ in 𝓝 0, ∀ j ∈ range b, (j : ℝ) ^ (1 + δ) < j + 1 := by
    rw [Finset.eventually_all]
    intro j _
    have f : ContinuousAt (fun δ : ℝ => (j : ℝ) ^ (1 + δ)) 0 :=
      continuousAt_const.rpow (continuousAt_const.add continuousAt_id) (Or.inr (by simp))
    exact f.eventually_lt continuousAt_const (by simp)
  have fst : ∀ᶠ δ : ℝ in 𝓝 0, 1 / 2 + (1 + δ * l) * d < (↑(d + 1 : ℕ) : ℝ) := by
    have f : ContinuousAt (fun δ : ℝ => 1 / 2 + (1 + δ * l) * d) 0 := by fun_prop
    exact f.eventually_lt continuousAt_const (by push_cast; linarith)
  have snd : ∀ᶠ δ : ℝ in 𝓝 0,
      ε * n / 2 + (1 - ε) * ((1 + δ * l) * ↑(n + m) - m) < n := by
    have f : ContinuousAt (fun δ : ℝ =>
      ε * n / 2 + (1 - ε) * ((1 + δ * l) * ↑(n + m) - m)) 0 := by fun_prop
    apply f.eventually_lt continuousAt_const
    push_cast
    linarith [mul_pos he (show (0 : ℝ) < n by exact_mod_cast hn)]
  have pos : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
  obtain ⟨δ,hδ,s,a,c⟩ := (pos.and ((small.and (fst.and snd)).filter_mono
    nhdsWithin_le_nhds)).exists
  exact ⟨δ, hδ, s, a.le, c.le⟩

private theorem first_margin {d : ℕ} {N Q C t : ℝ} (hn : 1 ≤ N) (hq : 0 < Q)
    (hc : C < N ^ (1 / 2 : ℝ)) (small : Q ≤ N ^ (1 + t))
    (margin : 1 / 2 + (1 + t) * d ≤ (↑(d + 1 : ℕ) : ℝ)) :
    C * Q ^ d < N ^ (d + 1) := by
  have pos : 0 < N := zero_lt_one.trans_le hn
  calc
    _ < N ^ (1 / 2 : ℝ) * Q ^ d := mul_lt_mul_of_pos_right hc (pow_pos hq _)
    _ ≤ N ^ (1 / 2 : ℝ) * (N ^ (1 + t)) ^ d :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq.le small _) (by positivity)
    _ = N ^ ((1 / 2 : ℝ) + (1 + t) * d) := by
      rw [Real.rpow_add pos (1 / 2), Real.rpow_mul_natCast pos.le]
    _ ≤ N ^ (d + 1) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hn margin

private theorem second_margin {n m : ℕ} {N H Q C t ε : ℝ} (hn : 0 < N) (hh : 1 ≤ H)
    (hq : 0 < Q) (ht : 0 ≤ t) (hc : C < H ^ (ε * n / 2))
    (small : Q ≤ N ^ (1 + t)) (few : N ≤ H ^ (1 - ε))
    (margin : ε * n / 2 + (1 - ε) * ((1 + t) * ↑(n + m) - m) ≤ n) :
    C * Q ^ (n + m) < H ^ n * N ^ m := by
  have pos : 0 < H := zero_lt_one.trans_le hh
  let β := (1 + t) * ↑(n + m) - m
  have hb : 0 ≤ β := by
    unfold β
    push_cast
    nlinarith [mul_nonneg ht (show (0 : ℝ) ≤ (n : ℝ) + m by positivity)]
  calc
    _ < H ^ (ε * n / 2) * Q ^ (n + m) := mul_lt_mul_of_pos_right hc (pow_pos hq _)
    _ ≤ H ^ (ε * n / 2) * (N ^ (1 + t)) ^ (n + m) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq.le small _) (by positivity)
    _ = H ^ (ε * n / 2) * N ^ β * N ^ m := by
      rw [mul_assoc, ← Real.rpow_natCast N m, ← Real.rpow_add hn,
        show β + m = (1 + t) * ↑(n + m) from sub_add_cancel _ _,
        Real.rpow_mul_natCast hn.le]
    _ ≤ H ^ (ε * n / 2) * (H ^ (1 - ε)) ^ β * N ^ m :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hn.le few hb) (by positivity)) (by positivity)
    _ = H ^ (ε * n / 2 + (1 - ε) * β) * N ^ m := by
      rw [Real.rpow_add pos, Real.rpow_mul pos.le]
    _ ≤ _ := by
      rw [← Real.rpow_natCast H n]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hh margin)
        (by positivity)

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {A : Finset G}

private theorem whole (symm : A⁻¹ = A) (one : 1 ∈ A)
    (gen : Subgroup.closure (A : Set G) = ⊤) (few : (A ^ 3).card < A.card + 1) :
    A.card = Fintype.card G := by
  have e : A = A ^ 2 := eq_of_subset_of_card_le (subset_pow one (by decide))
    ((card_le_card (pow_subset_pow_right one (by decide : 2 ≤ 3))).trans
      (Nat.le_of_lt_succ few))
  have all (g : G) : g ∈ A := by
    refine generated symm gen (P := fun x => x ∈ A) one ?_ g
    intro a ha b hb
    rw [e, sq]
    exact mem_mul.mpr ⟨_, ha, _, hb, rfl⟩
  exact (card_eq_iff_eq_univ _).mpr (eq_univ_of_forall all)

omit [Fintype G] in
private theorem longer {M : ℕ} (hm : 3 ≤ M) (symm : A⁻¹ = A) (one : 1 ∈ A) {δ : ℝ}
    (h : ((A ^ 3).card : ℝ) < (A.card : ℝ) ^ (1 + δ)) :
    ((A ^ M).card : ℝ) ≤ (A.card : ℝ) ^ (1 + δ * ↑(M - 2)) := by
  have hn : (0 : ℝ) < A.card := by exact_mod_cast card_pos.mpr ⟨1,one⟩
  rw [add_comm, Real.rpow_add_one hn.ne'] at h
  rw [add_comm, Real.rpow_add_one hn.ne', Real.rpow_mul_natCast hn.le]
  exact small_pow_of_small_tripling hm h.le symm

/-- Fix natural powers and constants with `n` positive and `M ≥ 3`.
For each positive real `ε`, choose a positive `δ` uniformly for all
symmetric generating sets containing one in finite groups that satisfy
the displayed alternative above size `D`. Then the cube has size at
least the size of the set to power `1+δ`, or the set has size at least
the group order to power `1-ε`. Use `Finset.small_pow_of_small_tripling`
to bound the power of length `M`. -/
theorem uniform_exponent (n m d M D C₁ C₂ : ℕ) (hn : 0 < n) (hm : 3 ≤ M)
    (ε : ℝ) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (G : Type*) [Group G] [Fintype G] [DecidableEq G] (A : Finset G),
        A⁻¹ = A → 1 ∈ A → Subgroup.closure (A : Set G) = ⊤ →
        (D < A.card →
          A.card ^ (d + 1) ≤ C₁ * (A ^ M).card ^ d ∨
            Fintype.card G ^ n * A.card ^ m ≤ C₂ * (A ^ M).card ^ (n + m)) →
        (A.card : ℝ) ^ (1 + δ) ≤ (A ^ 3).card ∨
          (Fintype.card G : ℝ) ^ (1 - ε) ≤ A.card := by
  have h₁ : ∀ᶠ N : ℕ in atTop, (C₁ : ℝ) < (N : ℝ) ^ (1 / 2 : ℝ) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
      tendsto_natCast_atTop_atTop).eventually (eventually_gt_atTop _)
  have h₂ : ∀ᶠ H : ℕ in atTop, (C₂ : ℝ) < (H : ℝ) ^ (ε * n / 2) :=
    ((tendsto_rpow_atTop (by positivity : 0 < ε * n / 2)).comp
      tendsto_natCast_atTop_atTop).eventually (eventually_gt_atTop _)
  obtain ⟨b,hb⟩ := eventually_atTop.mp ((eventually_gt_atTop D).and (h₁.and h₂))
  obtain ⟨δ,hδ,small,m₁,m₂⟩ := margins hn d m (M - 2) b he
  refine ⟨δ,hδ,?_⟩
  intro G _ _ _ A symm one gen bound
  have pos : 0 < A.card := card_pos.mpr ⟨1,one⟩
  have ha : (1 : ℝ) ≤ A.card := by exact_mod_cast pos
  have hh : (1 : ℝ) ≤ Fintype.card G := ha.trans (by exact_mod_cast A.card_le_univ)
  by_cases trip : (A.card : ℝ) ^ (1 + δ) ≤ (A ^ 3).card
  · exact Or.inl trip
  right
  have strict := lt_of_not_ge trip
  by_cases tiny : A.card < b
  · have lt : (A ^ 3).card < A.card + 1 := by
      exact_mod_cast strict.trans (small _ (mem_range.mpr tiny))
    rw [whole symm one gen lt]
    simpa using Real.rpow_le_rpow_of_exponent_le hh (show 1 - ε ≤ 1 by linarith)
  have big := le_of_not_gt tiny
  obtain ⟨hd,c₁,_⟩ := hb A.card big
  have c₂ := (hb (Fintype.card G) (big.trans A.card_le_univ)).2.2
  have q : (0 : ℝ) < (A ^ M).card := by
    exact_mod_cast card_pos.mpr (show (A ^ M).Nonempty from ⟨1,one_mem_pow one⟩)
  have upper := longer hm symm one strict
  by_contra! few
  rcases bound hd with h | h
  · exact (first_margin ha q c₁ upper m₁).not_ge (by exact_mod_cast h)
  · exact (second_margin (zero_lt_one.trans_le ha) hh q (by positivity) c₂
      upper few.le m₂).not_ge (by exact_mod_cast h)

end MetaMathlibExt.SpecialLinearGrowth
