/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Coding.ListDecoding
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import MathlibExt.InformationTheory.HammingBallVolume

/-!
# Constant-weight slices of translates of a code

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §7.6, Exercise 7.18, p. 157, suggests translation and asks for the
asymptotic rate $R+H_q(\lambda)-1-o(1)$ for $(\rho,L)$-(average) list decoding at
$\rho<\lambda\le1-1/q$. Here the finite slice count and explicit rate loss are proved for
ordinary lists; no average-radius result is claimed.
-/

namespace MathlibExt.Combinatorics.Coding.ListDecoding

open Finset

variable {A : Type*} [AddGroup A] [Fintype A] [DecidableEq A] {n : ℕ}

private lemma card_weight_layer (w : ℕ) :
    #{u : Fin n → A | hammingNorm u = w} = n.choose w * (Fintype.card A - 1) ^ w := by
  cases w with
  | zero => simp [Finset.filter_eq']
  | succ w =>
    let ball := Hamming.ball (0 : Fin n → A)
    have h : (univ.filter fun u : Fin n → A ↦ hammingNorm u = w + 1) = ball (w + 1) \ ball w := by
      ext u
      simp only [ball, mem_filter, mem_univ, true_and, mem_sdiff, Hamming.mem_ball,
        hammingDist_zero_left]
      omega
    have hsub : ball w ⊆ ball (w + 1) := fun _ hu ↦ Hamming.mem_ball.mpr
      ((Hamming.mem_ball.mp hu).trans (Nat.le_succ _))
    rw [h, card_sdiff_of_subset hsub]
    simp only [ball, Hamming.card_ball, Fintype.card_fin, sum_range_succ, Nat.add_sub_cancel_left]

omit [Fintype A] in
private lemma hammingDist_shift (a b s : Fin n → A) :
    hammingDist (a + s) (b + s) = hammingDist a b :=
  hammingDist_comp (fun i x ↦ x + s i) (fun _ _ _ h ↦ add_right_cancel h)

/-- **Constant-weight extraction by translation.** Let $C$ be any length-$n$ code over a finite
additive group of order $q$. For every natural $w$, some translate of $C$ has a weight-$w$
slice $D$ satisfying $|C|\binom{n}{w}(q-1)^w ≤ |D|q^n$. The same $D$ preserves every ordinary
list-decoding bound for $C$: neither the Hamming radius nor the maximum list size increases.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §7.6, Exercise 7.18, p. 157. The exercise asks for an asymptotic
rate bound at relative weight $\lambda$ and relative decoding radius $\rho$ satisfying
$\rho<\lambda\le 1-1/q$. It does not state the finite bound above for ordinary lists. -/
public theorem exists_constantWeight_slice (C : Finset (Fin n → A)) (w : ℕ) :
    ∃ s : Fin n → A,
      let D := (C.image (fun c ↦ c + s)).filter (fun u ↦ hammingNorm u = w)
      C.card * n.choose w * (Fintype.card A - 1) ^ w ≤ D.card * Fintype.card A ^ n ∧
        ∀ e L : ℕ, IsListDecodable C e L → IsListDecodable D e L := by
  classical
  let good (s : Fin n → A) := C.filter fun c ↦ hammingNorm (c + s) = w
  have hrow (c : Fin n → A) : #{s | hammingNorm (c + s) = w} =
      n.choose w * (Fintype.card A - 1) ^ w := by
    rw [← card_weight_layer (A := A) (n := n)]
    exact card_equiv (Equiv.addLeft c) fun s ↦ by simp
  have hsum : ∑ s, (good s).card = C.card * (n.choose w * (Fintype.card A - 1) ^ w) := by
    simp only [good, card_filter]
    rw [sum_comm]
    simp only [sum_boole, hrow, sum_const, Nat.nsmul_eq_mul, Nat.cast_id]
  obtain ⟨s, -, hs⟩ := univ.exists_max_image (fun s ↦ (good s).card) univ_nonempty
  refine ⟨s, ?_, fun e L hC y ↦ ?_⟩
  · rw [filter_image, card_image_of_injective _ (add_left_injective s), mul_assoc C.card, ← hsum]
    simpa only [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, Nat.nsmul_eq_mul,
      mul_comm (Fintype.card A ^ n)] using sum_le_sum hs
  · have hd (c : Fin n → A) : hammingDist y (c + s) = hammingDist (y - s) c := by
      simpa only [sub_add_cancel] using hammingDist_shift (y - s) c s
    refine (card_le_card (filter_subset_filter _ (filter_subset _ _))).trans ?_
    rw [filter_image, card_image_of_injective _ (add_left_injective s)]
    simpa only [hd] using hC (y - s)

open Real

/-- **Rate of a constant-weight list-decodable slice.** Let $C$ be a nonempty length-$n$ code
on an additive alphabet of size $q ≥ 2$, with $n>0$. For every $0≤w≤n$, one translate has a
nonempty weight-$w$ slice $D$ with
$R(D) ≥ R(C)+H_q(w/n)-1-\log_q(n+1)/n$, where $R(C)=\log_q|C|/n$. Every ordinary
list-decoding guarantee for $C$ holds for $D$ with the same parameters.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §7.6, Exercise 7.18, p. 157. The exercise asks for an asymptotic
rate bound at relative weight $\lambda$ and relative decoding radius $\rho$ satisfying
$\rho<\lambda\le 1-1/q$. It does not state the finite bound above for ordinary lists. -/
public theorem exists_constantWeight_slice_rate (C : Finset (Fin n → A)) (hC : C.Nonempty)
    (hq : 2 ≤ Fintype.card A) (hn : 0 < n) {w : ℕ} (hw : w ≤ n) :
    let q := Fintype.card A
    ∃ s : Fin n → A,
      let D := (C.image (fun c ↦ c + s)).filter (fun u ↦ hammingNorm u = w)
      D.Nonempty ∧ logb q C.card / n + qaryEntropy q ((w : ℝ) / n) / log q - 1 -
          logb q ((n : ℝ) + 1) / n ≤ logb q D.card / n ∧
        ∀ e L : ℕ, IsListDecodable C e L → IsListDecodable D e L := by
  intro q
  obtain ⟨s, hcount, hlist⟩ := exists_constantWeight_slice C w
  let D := (C.image (fun c ↦ c + s)).filter (fun u ↦ hammingNorm u = w)
  let H := qaryEntropy q ((w : ℝ) / n)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hq' : (1 : ℝ) < q := by exact_mod_cast (show 1 < Fintype.card A by omega)
  have hlog := log_pos hq'
  have hc : 0 < (C.card : ℝ) := by exact_mod_cast hC.card_pos
  have hnat : C.card * (n.choose w * (q - 1) ^ w) ≤ D.card * q ^ n := by
    simpa only [← mul_assoc] using hcount
  have hreal : (C.card : ℝ) * (n.choose w * (((q - 1 : ℕ) : ℝ) ^ w)) ≤ D.card * (q : ℝ) ^ n := by
    exact_mod_cast hnat
  rw [Nat.cast_sub (show 1 ≤ q by dsimp [q]; omega), Nat.cast_one] at hreal
  have hvol := MathlibExt.InformationTheory.HammingBallVolume.choose_mul_pow_ge hq hn hw
  have h : C.card * (exp (n * H) / (n + 1)) ≤ D.card * (q : ℝ) ^ n :=
    (mul_le_mul_of_nonneg_left hvol hc.le).trans hreal
  have hpos : 0 < (C.card : ℝ) * (exp (n * H) / (n + 1)) := by positivity
  have hD : 0 < (D.card : ℝ) := pos_of_mul_pos_left (hpos.trans_le h) (by positivity)
  refine ⟨s, card_pos.mp (Nat.cast_pos.mp hD), ?_, hlist⟩
  have hbound := log_le_log hpos h
  rw [log_mul hc.ne' (by positivity), log_div (exp_ne_zero _) (by positivity), log_exp,
    log_mul hD.ne' (by positivity), log_pow] at hbound
  change logb q C.card / n + H / log q - 1 - logb q ((n : ℝ) + 1) / n ≤ logb q D.card / n
  simp only [logb]
  field_simp
  linarith only [hbound]

end MathlibExt.Combinatorics.Coding.ListDecoding
