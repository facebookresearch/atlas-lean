/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Field

namespace InformationTheory

open Real Finset

private def imbalance {n : ℕ} (w : Fin n → Bool) : ℝ := ∑ i, if w i then 1 else -1

private noncomputable def avg (n : ℕ) (f : ℝ → ℝ) : ℝ :=
  (∑ w : Fin n → Bool, f (imbalance w)) / (2:ℝ)^n

private lemma step (n : ℕ) (f : ℝ → ℝ) :
    avg (n+1) f = avg n (fun x => (f (x+1)+f (x-1))/2) := by
  dsimp only [avg]; rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Bool)).sum_comp,
    Fintype.sum_prod_type]; simp only [Fin.consEquiv_apply,Fintype.sum_bool]
  have part b (w : Fin n → Bool) : imbalance (Fin.cons b w)=(if b then 1 else -1)+imbalance w := by
    dsimp only [imbalance]; rw [Fin.sum_univ_succ]; simp
  simp_rw [part]; simp only [ite_true,Bool.false_eq_true,ite_false];
  simp_rw [← sum_div,sum_add_distrib,add_comm (1:ℝ),neg_add_eq_sub]; rw [pow_succ]; ring

private lemma moments (n : ℕ) : avg n (fun x => x^2)=n ∧
    avg n (fun x => x^4)=3*(n:ℝ)^2-2*n := by
  induction n with
  | zero => simp [avg,imbalance]
  | succ n ih =>
    rw [step,step]; have two (x : ℝ) : ((x+1)^2+(x-1)^2)/2=x^2+1 := by ring
    have four (x : ℝ) : ((x+1)^4+(x-1)^4)/2=x^4+6*x^2+1 := by ring
    simp_rw [two,four]; dsimp only [avg] at ih ⊢
    simp only [sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,
      Fintype.card_bool,nsmul_eq_mul,mul_one,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_succ]
    have h := ih.1; have g := ih.2; field_simp at h g ⊢; constructor <;> nlinarith

/-- **A majority bit saves order square-root block distortion on a fair source.**
Draw a uniform word of $n>0$ bits. Store whether ones are at least as numerous as zeros,
and reconstruct every position by that one bit. With $S$ the number of ones minus the
number of zeros, the Hamming error count is $(n-|S|)/2$ for every word. Its mean is at most
$n/2-\sqrt n/(4\sqrt6)$. The bound concerns the unnormalized number of errors, not the
fraction of positions in error. Ties are encoded as one.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Part V, Exercise V.15(b), p. 548, asks for a one-bit scheme with an
unspecified square-root saving for large fair blocks. The majority reconstruction, exact
pointwise loss and explicit finite-length constant here are proved here; no optimality
among all one-bit quantizers is claimed.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem one_bit_hamming_quantizer (n : ℕ) (hn : 0 < n) :
    let S := fun w : Fin n → Bool => ∑ i, if w i then (1 : ℝ) else -1
    let bit := fun w => decide (0 ≤ S w)
    let loss := fun w => ∑ i, if w i = bit w then (0 : ℝ) else 1
    (∀ w, loss w = ((n : ℝ) - |S w|) / 2) ∧
      (∑ w, loss w) / (2 : ℝ) ^ n ≤ n / 2 - √(n : ℝ) / (4 * √6) := by
  classical
  intro S bit loss
  have exactLoss w : loss w=((n:ℝ)-|S w|)/2 := by
    by_cases m : 0≤S w
    · have row i : (if w i=bit w then (0:ℝ) else 1)=(1-(if w i then 1 else -1))/2 := by
        dsimp [bit]; cases w i <;> simp [m]
      dsimp only [loss]; simp_rw [row,← sum_div,sum_sub_distrib]; rw [abs_of_nonneg m]; simp [S]
    · have row i : (if w i=bit w then (0:ℝ) else 1)=(1+(if w i then 1 else -1))/2 := by
        dsimp [bit]; cases w i <;> simp [m]
      dsimp only [loss]; simp_rw [row,← sum_div,sum_add_distrib]
      rw [abs_of_neg (lt_of_not_ge m)]; simp [S]
  refine ⟨exactLoss,?_⟩
  let c := √6*√(n:ℝ)
  have np : 0<(n:ℝ) := Nat.cast_pos.mpr hn
  have cp : 0<c := mul_pos (sqrt_pos.mpr (by norm_num)) (sqrt_pos.mpr np)
  have cs : c^2=6*n := by dsimp [c]; rw [mul_pow,sq_sqrt (by norm_num : (0:ℝ)≤6),sq_sqrt np.le]
  have pt (x : ℝ) : x^2 ≤ c*|x|+x^4/c^2 := by
    by_cases h : |x|≤c
    · nlinarith [mul_le_mul_of_nonneg_right h (abs_nonneg x),sq_abs x,
        div_nonneg (by positivity : 0≤x^4) (sq_nonneg c)]
    · have h' := (sq_le_sq₀ cp.le (abs_nonneg x)).mpr (le_of_not_ge h); rw [sq_abs] at h'
      have q : x^2 ≤ x^4/c^2 :=
        (le_div_iff₀ (sq_pos_of_pos cp)).mpr (by
          nlinarith [mul_le_mul_of_nonneg_left h' (sq_nonneg x)])
      linarith [mul_nonneg cp.le (abs_nonneg x)]
  have bound := div_le_div_of_nonneg_right (sum_le_sum (s := univ) fun w _ =>
    pt (imbalance (n := n) w)) (by positivity : 0≤(2:ℝ)^n)
  simp only [sum_add_distrib,← mul_sum,← sum_div,add_div,mul_div_assoc,
    div_right_comm _ (c^2)] at bound
  change avg n (fun x => x^2) ≤ c*avg n abs+avg n (fun x => x^4)/c^2 at bound
  rw [(moments n).1,(moments n).2,cs] at bound
  have s6 := sq_sqrt (by norm_num : (0:ℝ)≤6); have sn := sq_sqrt np.le
  have lower : √(n:ℝ)/(2*√6) ≤ avg n abs := by
    have b : (3*(n:ℝ)^2-2*n)/(6*n) ≤ n/2 := (div_le_iff₀ (by positivity)).mpr (by nlinarith)
    have h : n/2 ≤ c*avg n abs := by linarith
    apply (div_le_iff₀ (by positivity : (0:ℝ)<2*√6)).mpr
    apply (le_of_mul_le_mul_left (a := √(n:ℝ)) _ (sqrt_pos.mpr np))
    dsimp only [c] at h; nlinarith
  have val : (∑ w,loss w)/(2:ℝ)^n = ((n:ℝ)-avg n abs)/2 := by
    simp_rw [exactLoss,← sum_div,sum_sub_distrib]; dsimp only [avg,imbalance,S]
    simp only [sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,
      nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]; field_simp
  rw [val]; have rel : √(n:ℝ)/(4*√6)=(√(n:ℝ)/(2*√6))/2 := by ring
  rw [rel]; linarith

end InformationTheory
