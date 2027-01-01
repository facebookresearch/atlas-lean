/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Coding.LinearCode
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import MathlibExt.InformationTheory.HammingBallVolume
import MathlibExt.Probability.Distributions.UniformDotProduct

/-! # Distance of a uniform random binary generator matrix -/

public section

namespace Cslib.CodingTheory

open Finset

private abbrev Word (n : ℕ) := Fin n → ZMod 2
private abbrev Gen (k n : ℕ) := Matrix (Fin k) (Fin n) (ZMod 2)

private theorem card_encode_fiber {k n : ℕ} {x : Word k} (hx : x ≠ 0) (y : Word n) :
    (univ.filter fun G : Gen k n ↦ LinearCode.encode G x = y).card = 2 ^ ((k - 1) * n) := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by simpa [funext_iff] using hx
  let e : {G : Gen k n // LinearCode.encode G x = y} ≃
      ((j : Fin n) → {c : Word k // c ⬝ᵥ x = y j}) :=
    { toFun := fun G j ↦ ⟨fun a ↦ G.1 a j, (dotProduct_comm _ _).trans (congrFun G.2 j)⟩
      invFun := fun c ↦ ⟨Matrix.of fun a j ↦ (c j).1 a,
        funext fun j ↦ (dotProduct_comm _ _).trans (c j).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_pi]
  simp_rw [← Nat.card_eq_fintype_card, MetaMathlibExt.card_dotProduct_fiber hi]
  simp [pow_mul]

private theorem good_of_avoids_ball {k n d : ℕ} (G : Gen k n)
    (h : ∀ x : Word k, x ≠ 0 → d < hammingNorm (LinearCode.encode G x)) :
    G.rank = k ∧
      (∀ x y : Word k, x ≠ y → d ≤ hammingDist (LinearCode.encode G x) (LinearCode.encode G y)) ∧
      (d : ℕ∞) ≤ (LinearCode.ofGenerator G).minDist := by
  have hdif (x y : Word k) (hxy : x ≠ y) :
      d < hammingDist (LinearCode.encode G x) (LinearCode.encode G y) := by
    rw [hammingDist_eq_hammingNorm_sub]
    simpa only [LinearCode.encode, Matrix.sub_vecMul] using h (x - y) (sub_ne_zero.mpr hxy)
  have hinj : Function.Injective G.vecMulLinear := by
    intro x y he
    by_contra hne
    have ht := hdif x y hne
    change LinearCode.encode G x = LinearCode.encode G y at he
    simp [he] at ht
  refine ⟨?_, fun x y hne ↦ (hdif x y hne).le, LinearCode.le_minDist_iff.mpr ?_⟩
  · rw [← LinearCode.finrank_ofGenerator, LinearCode.ofGenerator,
      LinearMap.finrank_range_of_inj hinj, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hne
    exact_mod_cast (hdif x y (fun he ↦ hne (he ▸ rfl))).le

private theorem binary_ball_bound (n d k t : ℕ) (hd : 2 * d ≤ n)
    (hr : (k : ℝ) + t ≤ n * (1 - Real.binEntropy ((d : ℝ) / n) / Real.log 2)) :
    ((Hamming.ball (0 : Word n) d).card : ℝ) * 2 ^ (k + t) ≤ 2 ^ n := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let p := (d : ℝ) / n
  have hpn : p * n = d := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp_all [p]
    · exact div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne')
  have hp : p ≤ 1 - 1 / (2 : ℝ) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · norm_num [p]
    · apply (div_le_iff₀ (by exact_mod_cast hn : (0 : ℝ) < n)).mpr
      have hd' : 2 * (d : ℝ) ≤ n := by exact_mod_cast hd
      linarith
  have hv := MathlibExt.InformationTheory.HammingBallVolume.sum_choose_mul_pow_le_exp
    (q := 2) (n := n) (e := d) (p := p) (by decide) (by dsimp [p]; positivity) hp hpn.ge
  have hb : ((Hamming.ball (0 : Word n) d).card : ℝ) ≤ Real.exp (n * Real.binEntropy p) := by
    simpa [Hamming.card_ball, Real.qaryEntropy_two] using hv
  have hx := mul_le_mul_of_nonneg_right hr hlog.le
  change ((k : ℝ) + t) * Real.log 2 ≤ n * (1 - Real.binEntropy p / Real.log 2) * Real.log 2 at hx
  field_simp at hx
  calc _ ≤ Real.exp (n * Real.binEntropy p) * 2 ^ (k + t) :=
         mul_le_mul_of_nonneg_right hb (by positivity)
       _ = Real.exp (n * Real.binEntropy p + (k + t : ℕ) * Real.log 2) := by
         rw [Real.exp_add, Real.exp_nat_mul (Real.log 2), Real.exp_log (by norm_num : (0 : ℝ) < 2)]
       _ ≤ Real.exp (n * Real.log 2) := Real.exp_le_exp.mpr (by push_cast; nlinarith)
       _ = _ := by rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]

/-- **Distance of a random binary generator.** Choose a binary $k\times n$ matrix $G$ uniformly
among all such matrices. For natural $d,t$ with $2d\le n$ and $k+t\le n(1-H_2(d/n))$, the
probability is strictly greater than $1-2^{-t}$ that $G$ has rank $k$, distinct messages encode
at distance at least $d$, and the row code has minimum distance at least $d$. Here $H_2$ is
binary entropy in bits, with endpoint value zero; for $n=0$ take $d/n=0$. A code with fewer than
two words has infinite minimum distance. At $d=0$ the event still requires full row rank.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), draft dated August 26, 2025, §4.2.2, proof of Theorem 4.2.1, pp. 77–78; the zero-distance and empty-block cases are proved here. -/
theorem random_binary_generator_distance (k n d t : ℕ) (hd : 2 * d ≤ n)
    (hr : (k : ℝ) + t ≤ n * (1 - Real.binEntropy ((d : ℝ) / n) / Real.log 2)) :
    let good : Set (Matrix (Fin k) (Fin n) (ZMod 2)) := {G |
      G.rank = k ∧
        (∀ x y : Fin k → ZMod 2, x ≠ y →
          d ≤ hammingDist (LinearCode.encode G x) (LinearCode.encode G y)) ∧
        (d : ℕ∞) ≤ (LinearCode.ofGenerator G).minDist}
    1 - 1 / (2 : ℝ) ^ t < (Nat.card good : ℝ) / (2 : ℝ) ^ (k * n) := by
  classical
  intro good
  let B := Hamming.ball (0 : Word n) d
  let M := (univ : Finset (Word k)).erase 0
  let bad (x : Word k) := univ.filter fun G : Gen k n ↦ LinearCode.encode G x ∈ B
  let T : ℝ := 2 ^ (k * n)
  have hT : 0 < T := by dsimp [T]; positivity
  have hb (x : Word k) (hx : x ∈ M) : ((bad x).card : ℝ) ≤ T / 2 ^ (k + t) := by
    have hx' := ne_of_mem_erase hx
    have hk : 0 < k := by
      by_contra! h
      obtain rfl : k = 0 := by omega
      exact hx' (Subsingleton.elim _ _)
    have hcount : (bad x).card = B.card * 2 ^ ((k - 1) * n) := by
      dsimp only [bad]
      rw [← sum_card_fiberwise_eq_card_filter univ B (fun G : Gen k n ↦ LinearCode.encode G x)]
      simp_rw [card_encode_fiber hx']
      simp
    rw [hcount, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, le_div_iff₀ (by positivity)]
    have hv := mul_le_mul_of_nonneg_right (binary_ball_bound n d k t hd hr)
      (by positivity : (0 : ℝ) ≤ 2 ^ ((k - 1) * n))
    have hpow : n + (k - 1) * n = k * n := by
      rw [Nat.add_comm, ← Nat.succ_mul, show (k - 1).succ = k by omega]
    rw [← pow_add, hpow] at hv
    simpa only [B, T, mul_right_comm _ (2 ^ (k + t) : ℝ)] using hv
  have hsub : (univ.filter fun G : Gen k n ↦ G ∉ good) ⊆ M.biUnion bad := by
    intro G hG
    by_contra hn
    apply (mem_filter.mp hG).2
    apply good_of_avoids_ball
    intro x hx
    by_contra! hb'
    apply hn
    exact mem_biUnion.mpr ⟨x, by simp [M, hx], mem_filter.mpr ⟨mem_univ _, by
      simpa [B, Hamming.mem_ball] using hb'⟩⟩
  have hu : ((univ.filter fun G : Gen k n ↦ G ∉ good).card : ℝ) < T / 2 ^ t := by
    calc
      ((univ.filter fun G : Gen k n ↦ G ∉ good).card : ℝ) ≤ ((M.biUnion bad).card : ℝ) :=
        Nat.cast_le.mpr (card_le_card hsub)
      _ ≤ ∑ x ∈ M, ((bad x).card : ℝ) := by exact_mod_cast card_biUnion_le
      _ ≤ ∑ _x ∈ M, T / 2 ^ (k + t) := sum_le_sum hb
      _ = (M.card : ℝ) * (T / 2 ^ (k + t)) := by simp
      _ < (2 : ℝ) ^ k * (T / 2 ^ (k + t)) := by
        apply mul_lt_mul_of_pos_right _ (div_pos hT (by positivity))
        have hm := card_erase_lt_of_mem (mem_univ (0 : Word k))
        have hmk : M.card < 2 ^ k := by simpa only [M, card_univ, Fintype.card_fun,
          Fintype.card_fin, ZMod.card] using hm
        exact_mod_cast hmk
      _ = _ := by rw [pow_add]; field_simp
  have htot := card_filter_add_card_filter_not (s := (univ : Finset (Gen k n)))
    (p := fun G ↦ G ∈ good)
  have htcard : Fintype.card (Gen k n) = 2 ^ (k * n) := by
    change Fintype.card (Fin k → Fin n → ZMod 2) = _
    simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin, ← pow_mul, Nat.mul_comm n k]
  rw [card_univ, htcard] at htot
  have htot' := congrArg (Nat.cast : ℕ → ℝ) htot
  push_cast at htot'
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, lt_div_iff₀ hT]
  change (1 - 1 / 2 ^ t) * T < _
  change _ + _ = T at htot'
  rw [sub_mul, one_mul, one_div_mul_eq_div]
  linarith only [hu, htot']

end Cslib.CodingTheory
