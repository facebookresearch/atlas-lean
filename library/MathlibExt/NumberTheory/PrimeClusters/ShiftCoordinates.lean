/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

/-!
# Local coordinates of the prime cluster sieve

At a prime where the forbidden residues are distinct, record a function's value at each
such residue and its common value elsewhere. The same average handles uniform sampling
and sampling conditional on one shift avoiding zero.
-/

namespace MathlibExt.NumberTheory.PrimeClusters

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Mean of a table on `p` residues with the slots in `S` omitted. Each slot occupies one
residue and `none` gives the common value at the remaining residues. -/
@[expose] public noncomputable def localMean (p : ℕ) (S : Finset ι) (f : Option ι → ℝ) : ℝ :=
  f none + (∑ i ∈ univ \ S, (f (some i) - f none)) / ((p : ℝ) - S.card)

/-- Centered negative indicator of membership in a set of forbidden residues. -/
@[expose] public noncomputable def shiftFactor (p : ℕ) (A : Finset ι) : Option ι → ℝ
  | none => A.card / (p : ℝ)
  | some i => A.card / (p : ℝ) - if i ∈ A then 1 else 0

private lemma hit_count (S A : Finset ι) :
    ∑ i ∈ univ \ S, (if i ∈ A then (1 : ℝ) else 0) = (A \ S).card := by
  rw [sum_boole]
  congr 2
  ext
  simp [and_comm]

/-- The local mean of the centered indicator, excluding the slots in `S`. -/
public lemma localMean_shiftFactor (p : ℕ) (S A : Finset ι) :
    localMean p S (shiftFactor p A) =
      A.card / (p : ℝ) - (A \ S).card / ((p : ℝ) - S.card) := by
  simp only [localMean, shiftFactor, sub_right_comm _ _ ((A.card : ℝ) / p), sub_self,
    zero_sub, sum_neg_distrib, hit_count, neg_div]
  ring

/-- Joint moment for two sets of forbidden residues after omitting `S`. -/
public lemma localMean_mul_shiftFactor (p : ℕ) (S A B : Finset ι) :
    localMean p S (fun x ↦ shiftFactor p A x * shiftFactor p B x) =
      A.card / (p : ℝ) * (B.card / (p : ℝ)) +
        ((((A ∩ B) \ S).card : ℝ) - A.card / (p : ℝ) * (B \ S).card -
          B.card / (p : ℝ) * (A \ S).card) / ((p : ℝ) - S.card) := by
  have h (i : ι) :
      shiftFactor p A (some i) * shiftFactor p B (some i) -
          shiftFactor p A none * shiftFactor p B none =
        (if i ∈ A ∩ B then 1 else 0) - A.card / (p : ℝ) * (if i ∈ B then 1 else 0) -
          B.card / (p : ℝ) * (if i ∈ A then 1 else 0) := by
    by_cases ha : i ∈ A <;> by_cases hb : i ∈ B <;> simp [shiftFactor, ha, hb] <;> ring
  simp only [localMean, h]
  simp only [sum_sub_distrib, ← mul_sum, hit_count, shiftFactor]

variable {p : ℕ} {S : Finset ι}

omit [Fintype ι] [DecidableEq ι] in
private lemma pair_scale {x y k : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hx' : x ≤ k) (hy' : y ≤ k) (hp : 2 ≤ p) (hs : S.card ≤ 1) :
    x * y / (p * ((p : ℝ) - S.card)) ≤ 2 * k ^ 2 / (p : ℝ) ^ 2 := by
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hs' : (S.card : ℝ) ≤ 1 := by exact_mod_cast hs
  have h : 0 < (p : ℝ) - S.card := by linarith
  calc
    _ ≤ k * k / (p * ((p : ℝ) - S.card)) := by have := hx.trans hx'; gcongr
    _ = 2 * k ^ 2 / (p * (2 * ((p : ℝ) - S.card))) := by field_simp
    _ ≤ _ := by
      rw [sq (p : ℝ)]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left (by linarith) (by positivity))

omit [DecidableEq ι] in
private lemma real_card_le (A : Finset ι) :
    (A.card : ℝ) ≤ Fintype.card ι := by exact_mod_cast card_le_univ A

/-- For `p ≥ 2` and `S.card ≤ 1`, the conditional mean differs from `#(A ∩ S) / p`
by at most `2k² / p²`, where `k` is the number of slots. -/
public lemma localMean_shiftFactor_error (A : Finset ι) (hp : 2 ≤ p) (hs : S.card ≤ 1) :
    |localMean p S (shiftFactor p A) - (A ∩ S).card / (p : ℝ)| ≤
      2 * (Fintype.card ι : ℝ) ^ 2 / (p : ℝ) ^ 2 := by
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hs' : (S.card : ℝ) ≤ 1 := by exact_mod_cast hs
  have ht : 0 < (p : ℝ) - S.card := by linarith
  rw [localMean_shiftFactor]
  have ha : (A.card : ℝ) = (A \ S).card + ((A ∩ S).card : ℝ) :=
    by exact_mod_cast (card_sdiff_add_card_inter A S).symm
  rw [ha]
  convert pair_scale (by positivity) (by positivity) (real_card_le (A \ S)) (real_card_le S)
    hp hs using 1
  rw [show ((A \ S).card + ((A ∩ S).card : ℝ)) / p - (A \ S).card / ((p : ℝ) - S.card) -
        (A ∩ S).card / (p : ℝ) = -(((A \ S).card : ℝ) * S.card / (p * ((p : ℝ) - S.card))) by
      field_simp; ring, abs_neg, abs_of_nonneg (by positivity)]

/-- For `p ≥ 2` and at most one omitted slot (`S.card ≤ 1`), the joint moment differs
from `#((A ∩ B) \ S) / p` by at most `8k² / p²`, where `k` is the number of slots. -/
public lemma localMean_mul_shiftFactor_error (A B : Finset ι) (hp : 2 ≤ p) (hs : S.card ≤ 1) :
    |localMean p S (fun x ↦ shiftFactor p A x * shiftFactor p B x) -
      ((A ∩ B) \ S).card / (p : ℝ)| ≤ 8 * (Fintype.card ι : ℝ) ^ 2 / (p : ℝ) ^ 2 := by
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hs' : (S.card : ℝ) ≤ 1 := by exact_mod_cast hs
  have ht : 0 < (p : ℝ) - S.card := by linarith
  let D := p * ((p : ℝ) - S.card)
  have hd : 0 < D := by unfold D; positivity
  let K := (Fintype.card ι : ℝ) ^ 2 / (p : ℝ) ^ 2
  have hc (U V : Finset ι) : U.card * (V.card : ℝ) / D ≤ 2 * K := by
    rw [show 2 * K = 2 * (Fintype.card ι : ℝ) ^ 2 / (p : ℝ) ^ 2 by unfold K; ring]
    exact pair_scale (by positivity) (by positivity) (real_card_le U) (real_card_le V) hp hs
  have hab : A.card / (p : ℝ) * (B.card / (p : ℝ)) ≤ K := by
    unfold K
    rw [div_mul_div_comm, sq, sq]
    gcongr <;> exact card_le_univ _
  rw [localMean_mul_shiftFactor]
  let U := (A ∩ B) \ S
  have he :
      A.card / (p : ℝ) * (B.card / (p : ℝ)) +
        ((U.card : ℝ) - A.card / (p : ℝ) * (B \ S).card -
          B.card / (p : ℝ) * (A \ S).card) / ((p : ℝ) - S.card) - U.card / (p : ℝ) =
      A.card / (p : ℝ) * (B.card / (p : ℝ)) + U.card * (S.card : ℝ) / D -
        A.card * ((B \ S).card : ℝ) / D - B.card * ((A \ S).card : ℝ) / D := by
    unfold D
    field_simp
    ring
  rw [he, abs_le]
  have hk : 0 ≤ K := by unfold K; positivity
  rw [show 8 * (Fintype.card ι : ℝ) ^ 2 / (p : ℝ) ^ 2 = 8 * K by unfold K; ring]
  constructor
  · linarith [hc A (B \ S), hc B (A \ S), show 0 ≤ A.card / (p : ℝ) *
      (B.card / (p : ℝ)) + U.card * (S.card : ℝ) / D by positivity]
  · linarith [hc U S, show 0 ≤ A.card * ((B \ S).card : ℝ) / D by positivity,
      show 0 ≤ B.card * ((A \ S).card : ℝ) / D by positivity]

/-- Linear term of the second moment when the active slots are `A` on the left and
`B` on the right. Each omitted slot counts once for each side on which it is active.
Every other slot counts only when active on both sides. -/
@[expose] public noncomputable def jointRate (p : ℕ) (S A B : Finset ι) : ℝ :=
  (A ∩ S).card / (p : ℝ) + (B ∩ S).card / (p : ℝ) + ((A ∩ B) \ S).card / (p : ℝ)

/-- Upper bound for the quadratic errors in a local moment with `k` slots. -/
@[expose] public noncomputable def localLoss (k p : ℕ) : ℝ :=
  64 * (k : ℝ) ^ 2 / (p : ℝ) ^ 2

private lemma lower_exp {x d y : ℝ} (hx : 0 ≤ x) (hd : 0 ≤ d) (hd' : d ≤ 1)
    (hx' : x ^ 2 ≤ d / 4) (hy : x - d / 4 ≤ y) : Real.exp (x - d) ≤ 1 + y := by
  have h1 : |x| ≤ 1 := by rw [abs_of_nonneg hx]; nlinarith
  have h2 : Real.exp x ≤ 1 + x + x ^ 2 := by
    have h := (abs_le.mp (Real.exp_bound h1 (by decide : 0 < 2))).2
    rw [abs_of_nonneg hx] at h
    norm_num [sum_range_succ, Nat.factorial] at h
    nlinarith [sq_nonneg x]
  rw [Real.exp_sub, div_le_iff₀ (Real.exp_pos _)]
  have hp : 0 ≤ 1 + y := by linarith
  refine h2.trans (le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp d) hp))
  nlinarith [mul_nonneg hd (show 0 ≤ y + 1 / 4 by linarith)]

/-- For `k` slots, assume `p ≥ 2`, `p ≥ 8k` and that `S` omits at most one slot from
the local mean. For any active sets `A` and `B`, the local second moment is at least
`exp (jointRate p S A B - localLoss k p)`. The sum of the absolute values of its three
nonconstant terms is at most `jointRate p S A B + localLoss k p`. -/
public lemma local_pair_bounds (A B : Finset ι) (hp : 2 ≤ p) (hk : 8 * Fintype.card ι ≤ p)
    (hs : S.card ≤ 1) :
    let a := localMean p S (shiftFactor p A)
    let b := localMean p S (shiftFactor p B)
    let c := localMean p S (fun x ↦ shiftFactor p A x * shiftFactor p B x)
    Real.exp (jointRate p S A B - localLoss (Fintype.card ι) p) ≤ 1 + (a + b + c) ∧
      |a| + |b| + |c| ≤ jointRate p S A B + localLoss (Fintype.card ι) p := by
  let k : ℝ := Fintype.card ι
  let d := localLoss (Fintype.card ι) p
  let x := jointRate p S A B
  have hp' : 0 < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  have hd : 0 ≤ d := by unfold d localLoss; positivity
  have hd' : d ≤ 1 := by
    have h : 8 * k ≤ (p : ℝ) := by unfold k; exact_mod_cast hk
    rw [show d = (8 * k) ^ 2 / (p : ℝ) ^ 2 by unfold d localLoss k; ring]
    exact (div_le_one (by positivity)).mpr (by gcongr)
  have hx : 0 ≤ x := by unfold x jointRate; positivity
  have h (C : Finset ι) : C.card / (p : ℝ) ≤ k / p :=
    div_le_div_of_nonneg_right (real_card_le C) hp'.le
  have hx' : x ^ 2 ≤ d / 4 := by
    calc
      _ ≤ (4 * k / p) ^ 2 := by
        apply pow_le_pow_left₀ hx
        unfold x jointRate
        rw [mul_div_assoc]
        linarith [h (A ∩ S), h (B ∩ S), h ((A ∩ B) \ S), div_nonneg
          (show 0 ≤ k by unfold k; positivity) hp'.le]
      _ = _ := by unfold d localLoss k; ring
  have ha := localMean_shiftFactor_error A hp hs
  have hb := localMean_shiftFactor_error B hp hs
  have hc := localMean_mul_shiftFactor_error A B hp hs
  constructor
  · refine lower_exp hx hd hd' hx' ?_
    unfold jointRate localLoss
    simp only [mul_div_assoc] at ha hb hc ⊢
    linarith [(abs_le.mp ha).1, (abs_le.mp hb).1, (abs_le.mp hc).1,
      show 0 ≤ (Fintype.card ι : ℝ) ^ 2 / (p : ℝ) ^ 2 by positivity]
  · have aux {a b c : ℝ} (h : |a - b| ≤ c) (hb : 0 ≤ b) : |a| ≤ b + c := by
      rw [abs_le] at *
      constructor <;> linarith
    unfold jointRate localLoss
    simp only [mul_div_assoc] at ha hb hc ⊢
    linarith [aux ha (by positivity), aux hb (by positivity), aux hc (by positivity),
      show 0 ≤ (Fintype.card ι : ℝ) ^ 2 / (p : ℝ) ^ 2 by positivity]

end MathlibExt.NumberTheory.PrimeClusters
