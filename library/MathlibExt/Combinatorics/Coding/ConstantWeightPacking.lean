/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.HammingBall
public import MathlibExt.InformationTheory.HammingBallVolume
public import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Binary packings on a constant-weight sphere

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, prepublication
version of August 16, 2024, §27.2, Theorem 27.6, (27.11)–(27.12), p. 528, gives the Hamming-sphere
packing bounds for $0≤k≤d$. The integer-radius inequality here also includes $k>d$, when the
layer is empty and the binomial numerator is zero.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>
-/

@[expose] public section

namespace MathlibExt.Combinatorics.Coding.ConstantWeightPacking
open Finset Real

/-- **Hamming distance on supports.** The distance of two subsets of $[d]$ counts the
coordinates at which their binary indicators differ.

Source: Y. Polyanskiy and Y. Wu,
[*Information Theory: From Coding to Learning*](https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf),
prepublication version of August 16, 2024, §27.2, Theorem 27.6, p. 528 (binary sphere
metric). -/
def supportDist {d : ℕ} (s t : Finset (Fin d)) : ℕ :=
  hammingDist (fun i ↦ decide (i ∈ s)) (fun i ↦ decide (i ∈ t))

/-- **Packing bound at integer radius.** Among the $k$-subsets of $[d]$ there is a family
with pairwise distances strictly greater than $r$ and cardinality at least
$\binom{d}{k}/\sum_{j=0}^r\binom{d}{j}$, expressed without division.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, prepublication
version of August 16, 2024, §27.2, Theorem 27.6, (27.11), p. 528, bounds the packing number for
weights $0≤k≤d$.
This proof gives the division-free bound also for $k>d$, where its left side is zero.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
theorem exists_packing (d k r : ℕ) : ∃ C : Finset (Finset (Fin d)),
    (∀ s ∈ C, s.card = k) ∧ (C : Set (Finset (Fin d))).Pairwise (fun s t ↦ r < supportDist s t) ∧
    d.choose k ≤ C.card * ∑ j ∈ range (r+1), d.choose j := by
  classical
  let S := (univ : Finset (Fin d)).powersetCard k
  let good := S.powerset.filter fun c : Finset (Finset (Fin d)) ↦
    (c : Set (Finset (Fin d))).Pairwise (fun s t ↦ r < supportDist s t)
  obtain ⟨C, hC, hmax⟩ := exists_max_image good card (show good.Nonempty from ⟨∅, by simp [good]⟩)
  obtain ⟨hCS, hsep⟩ := mem_filter.mp hC
  have hsub := mem_powerset.mp hCS
  refine ⟨C, fun s hs ↦ (mem_powersetCard.mp (hsub hs)).2, hsep, ?_⟩
  let word (s : Finset (Fin d)) (i : Fin d) := decide (i ∈ s)
  have hinj : Function.Injective word := fun s t h ↦ by
    ext i; simpa only [word, decide_eq_decide] using congrFun h i
  have hcover : S.image word ⊆ C.biUnion (fun c ↦ Hamming.ball (word c) r) := by
    intro v hv
    obtain ⟨s, hs, rfl⟩ := mem_image.mp hv
    by_contra h
    have hfar (c) (hc : c ∈ C) : r < supportDist c s := by
      apply lt_of_not_ge; intro hle
      exact h (mem_biUnion.mpr ⟨c, hc, Hamming.mem_ball.mpr hle⟩)
    have hnot : s ∉ C := fun hc ↦ by simpa [supportDist] using hfar s hc
    have hg : insert s C ∈ good := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hs hsub), ?_⟩
      rw [coe_insert, Set.pairwise_insert_of_notMem hnot]
      refine ⟨hsep, fun b hb ↦ ⟨?_, hfar b hb⟩⟩
      simpa only [supportDist, hammingDist_comm] using hfar b hb
    have hh := hmax _ hg; rw [card_insert_of_notMem hnot] at hh; omega
  calc d.choose k = (S.image word).card := by simp [card_image_of_injective _ hinj, S]
       _ ≤ _ := (card_le_card hcover).trans card_biUnion_le
       _ = _ := by simp [Hamming.card_ball]

private lemma pow_div_le_choose {d k : ℕ} (hkd : k ≤ d) :
    ((d : ℝ) / k)^k ≤ d.choose k := by
  induction k generalizing d with
  | zero => simp
  | succ k ih =>
    obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
    by_cases hk : k = 0
    · subst k; simp
    have h : (k : ℝ) ≤ d := by exact_mod_cast (by omega : k ≤ d)
    have hk' : 0 < (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk
    have hr : ((d : ℝ) + 1) / (k+1) ≤ d / k := by
      rw [div_le_div_iff₀ (by positivity) hk']; linarith
    have hc : ((d:ℝ)+1) * d.choose k = ((d+1).choose (k+1) : ℝ) * (k+1) := by
      exact_mod_cast Nat.add_one_mul_choose_eq d k
    push_cast; rw [pow_succ, mul_div_assoc', div_le_iff₀ (by positivity)]
    calc _ ≤ (d.choose k : ℝ) * (d+1) := mul_le_mul_of_nonneg_right
               ((pow_le_pow_left₀ (by positivity) hr k).trans (ih (by omega))) (by positivity)
         _ = _ := by linarith

private lemma entropy_le {p : ℝ} (h₁ : p < 1) : binEntropy p ≤ p * (1 - log p) := by
  have hp := sub_pos.mpr h₁
  have h := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (inv_pos.mpr hp)) hp.le
  rw [mul_sub, mul_inv_cancel₀ hp.ne', mul_one] at h
  rw [log_inv] at h
  rw [← qaryEntropy_two, MathlibExt.InformationTheory.HammingBallVolume.qaryEntropy_eq]
  norm_num; linarith

/-- **Packing at half the weight.** For $1\le k\le d$, a family of $k$-subsets exists with
pairwise Hamming distances strictly greater than the real radius $k/2$ and natural logarithm
of its size at least $(k/2)\log(d/(2ek))$.

Source: Y. Polyanskiy and Y. Wu,
[*Information Theory: From Coding to Learning*](https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf),
prepublication version of August 16, 2024, §27.2, Theorem 27.6, eq. (27.12), p. 528. -/
theorem exists_log_packing {d k : ℕ} (hk : 0 < k) (hkd : k ≤ d) : ∃ C : Finset (Finset (Fin d)),
    (∀ s ∈ C, s.card = k) ∧
    (C : Set (Finset (Fin d))).Pairwise (fun s t ↦ (k : ℝ) / 2 < supportDist s t) ∧
    (k : ℝ)/2 * log (d / (2 * exp 1 * k)) ≤ log C.card := by
  obtain ⟨C, hC, hsep, hcount⟩ := exists_packing d k (k/2)
  refine ⟨C, hC, fun s hs t ht hne ↦ ?_, ?_⟩
  · have h : k/2 < supportDist s t := hsep hs ht hne
    change (k:ℝ)/2 < (supportDist s t : ℝ)
    rw [div_lt_iff₀ (by norm_num : (0:ℝ)<2)]; exact_mod_cast (by omega : k < supportDist s t * 2)
  have hK : (0:ℝ) < k := by exact_mod_cast hk
  have hD : (0:ℝ) < d := by exact_mod_cast hk.trans_le hkd
  let p : ℝ := k/(2*d)
  have hp : 0 < p := by dsimp [p]; positivity
  have hp' : p ≤ 1/2 := by
    dsimp [p]; rw [div_le_div_iff₀ (by positivity) (by norm_num), one_mul]
    exact_mod_cast (by omega : k*2 ≤ 2*d)
  have hdP : d*p = (k:ℝ)/2 := by dsimp [p]; field_simp
  let B := ∑ j ∈ range (k/2+1), d.choose j
  have hb := MathlibExt.InformationTheory.HammingBallVolume.sum_choose_mul_pow_le_exp (q := 2)
    (n := d) (e := k/2) (by decide) hp.le (by norm_num; exact hp') (by
      rw [mul_comm, hdP, le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
      exact_mod_cast Nat.div_mul_le_self k 2)
  have hB : (B : ℝ) ≤ exp (d * binEntropy p) := by simpa [B] using hb
  have hc₀ : 0 < C.card := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, zero_mul] at hcount
    exact (Nat.choose_pos hkd).not_ge hcount
  have h₁ := Real.log_le_log (pow_pos (div_pos hD hK) k) (pow_div_le_choose hkd)
  rw [log_pow] at h₁
  have hh : (d.choose k : ℝ) ≤ C.card * exp (d * binEntropy p) :=
    (show (d.choose k : ℝ) ≤ C.card * B by exact_mod_cast hcount).trans (by gcongr)
  have h₂ := Real.log_le_log (by exact_mod_cast Nat.choose_pos hkd) hh
  rw [log_mul (by positivity) (exp_pos _).ne', log_exp] at h₂
  have h₃ := mul_le_mul_of_nonneg_left (entropy_le (p := p) (by linarith)) hD.le
  rw [← mul_assoc, hdP] at h₃
  have hlogp : log p = log k - (log 2 + log d) := by
    dsimp [p]; rw [log_div (by positivity) (by positivity), log_mul (by norm_num) hD.ne']
  rw [hlogp] at h₃
  rw [log_div hD.ne' (by positivity), log_mul (by positivity) hK.ne',
    log_mul (by norm_num) (exp_pos _).ne', log_exp]
  rw [log_div hD.ne' hK.ne'] at h₁
  linarith

end MathlibExt.Combinatorics.Coding.ConstantWeightPacking
