/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Additive.SzemerediGowersBound.Internal.Descent

import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Tactic
import MathlibExt.Analysis.Fourier.FiniteAbelianDFT
import MathlibExt.Analysis.Normed.Algebra.ExponentialLimit
import MathlibExt.Combinatorics.Additive.BalogSzemerediGowersExtraction
import MathlibExt.Combinatorics.Additive.SzemerediGowersBound.Internal.Straightening

/-!
# Recurrence of correlation tensors

The recurrence estimate `TensorRecurrence` for symmetric functions on `(ZMod p)^(d+1)` whose
sections are autocorrelations of functions bounded by `1`. This is an auxiliary result for
`MathlibExt.Combinatorics.Additive.SzemerediGowersBound`.

* `tensorRecurrence`: for all `d` and all `b ≥ 2`, `TensorRecurrence d b w` holds with
  `w = tower (d + 8) b`, that is, with `w = b ^ (2 ^ (2 ^ (d + 8)))`.
-/

open scoped BigOperators ComplexConjugate Pointwise
open Finset MathlibExt.Analysis.Fourier.FiniteAbelianDFTWanted

namespace MathlibExt.Combinatorics.Additive.SzemerediGowersBound.Internal

section

variable {d m p : ℕ} {G : Type*} [AddCommGroup G] [Fintype G]
variable {I : Type*} [Fintype I]

-- The autocorrelation of a real function.
private noncomputable def autocorr {T : Type*} [Fintype T] [AddCommGroup T] (g : T → ℝ) (t : T) :=
  𝔼 z, g z * g (z + t)

-- The average of the translates of `g` by the points `a i` with weights `w i`.
private noncomputable def acStep {T : Type*} [AddCommGroup T] (g : T → ℝ) (a : I → T)
    (w : I → ℝ) (z : T) := 𝔼 i, w i * g (z + a i)

private lemma AC_step {T : Type*} [Fintype T] [AddCommGroup T] (g : T → ℝ) (a : I → T) (w : I → ℝ) :
    (𝔼 i, 𝔼 j, w i * w j * autocorr g (a j - a i)) = 𝔼 z, acStep g a w z ^ 2 := by
  have he (z : T) : acStep g a w z ^ 2 =
      𝔼 i, 𝔼 j, (w i * g (z + a i)) * (w j * g (z + a j)) := by
    simp_rw [← mul_expect, ← expect_mul]; exact sq _
  simp_rw [he]
  rw [expect_comm (f := fun z i => 𝔼 j, (w i * g (z + a i)) * (w j * g (z + a j)))]
  refine expect_congr rfl fun i _ => ?_
  rw [expect_comm (f := fun z j => (w i * g (z + a i)) * (w j * g (z + a j)))]
  refine expect_congr rfl fun j _ => ?_
  rw [autocorr, mul_expect]
  symm
  refine Fintype.expect_equiv (Equiv.addRight (a i)) _ _ fun z => ?_
  simp only [Equiv.coe_addRight, show z + a i + (a j - a i) = z + a j by abel]
  ring

private lemma split_expect {J : Type*} [Fintype J] (F : (Fin (d + 1) → J) → ℝ) :
    (𝔼 h, F h) = 𝔼 z, 𝔼 h : Fin d → J, F (Fin.cons z h) := by
  rw [← expect_product', univ_product_univ]
  symm
  exact Fintype.expect_equiv (Fin.consEquiv fun _ => J) _ _ (fun _ => rfl)

-- The indicator of the residues `x` satisfying `d * x.val ≤ m / 4`.
private noncomputable def cutoff (d : ℕ) (x : ZMod m) : ℝ := if d * x.val ≤ m / 4 then 1 else 0

private lemma cutoff_bound [NeZero m] (hd : 1 ≤ d) :
    (4 * (d : ℝ))⁻¹ ≤ 𝔼 x : ZMod m, cutoff d x := by
  let S := univ.filter fun x : ZMod m => d * x.val ≤ m / 4
  have hm := NeZero.pos m
  have hS : m ≤ 4 * d * S.card := by
    have he : (range (m / (4 * d) + 1)).card ≤ S.card := by
      have aux (n : ℕ) (hn : n ∈ range (m / (4 * d) + 1)) : n < m ∧ d * n ≤ m / 4 := by
        rw [mem_range, Nat.lt_succ_iff, Nat.le_div_iff_mul_le (by positivity)] at hn
        constructor
        · nlinarith [Nat.mul_le_mul_left n hd]
        · rw [Nat.le_div_iff_mul_le (by decide : 0 < 4)]
          nlinarith
      apply card_le_card_of_injOn (fun n : ℕ => (n : ZMod m))
      · intro i hi
        exact mem_filter.mpr
          ⟨mem_univ _, by rw [ZMod.val_natCast_of_lt (aux i hi).1]; exact (aux i hi).2⟩
      · intro i hi j hj heq
        simpa [ZMod.val_natCast_of_lt (aux i hi).1, ZMod.val_natCast_of_lt (aux j hj).1] using
          congrArg ZMod.val heq
    rw [card_range] at he
    have hl :=
      (Nat.div_lt_iff_lt_mul (by positivity : 0 < 4 * d)).mp (show m / (4 * d) < S.card by omega)
    rw [mul_comm]; exact hl.le
  rw [Fintype.expect_eq_sum_div_card, ZMod.card]
  unfold cutoff
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  change _ ≤ (S.card : ℝ) / m
  have hs : (m : ℝ) ≤ 4 * d * S.card := by exact_mod_cast hS
  field_simp
  linarith

end

section

variable {d m p : ℕ} {G : Type*} [AddCommGroup G] [Fintype G]
variable {I : Type*} [Fintype I]

private lemma conj_expect (f : I → ℂ) : conj (𝔼 i, f i) = 𝔼 i, conj (f i) := by
  simp [Fintype.expect_eq_sum_div_card]

-- The normalized Fourier transform of a real function.
private noncomputable def fourier (g : G → ℝ) (ψ : AddChar G ℂ) : ℂ := 𝔼 x, (g x : ℂ) * ψ x

private lemma ft_AC (g : G → ℝ) (ψ : AddChar G ℂ) :
    fourier (autocorr g) ψ = ↑(‖fourier g ψ‖ ^ 2 : ℝ) := by
  rw [Complex.ofReal_pow, ← Complex.mul_conj', fourier, fourier]
  conv_lhs =>
    simp only [autocorr, Complex.ofReal_expect, Complex.ofReal_mul, expect_mul]
    rw [expect_comm]
  rw [mul_comm (𝔼 x, (g x : ℂ) * ψ x)]
  rw [conj_expect, expect_mul]
  refine expect_congr rfl fun x _ => ?_
  rw [mul_expect]
  refine Fintype.expect_equiv (Equiv.addLeft x) _ _ fun t => ?_
  simp only [Equiv.coe_addLeft, AddChar.map_add_eq_mul, map_mul, Complex.conj_ofReal]
  have h : ψ x * conj (ψ x) = 1 := by rw [Complex.mul_conj', AddChar.norm_apply]; simp
  linear_combination -(g x : ℂ) * g (x + t) * ψ t * h

private lemma invert_ft (g : G → ℝ) (x : G) :
    (g x : ℂ) = ∑ ψ : AddChar G ℂ, conj (ψ x) * fourier g ψ := by
  rw [dft_inversion (fun x => (g x : ℂ)) x, mul_sum]
  refine sum_congr rfl fun ψ _ => ?_
  rw [Complex.star_def, fourier, Fintype.expect_eq_sum_div_card, div_eq_inv_mul, mul_left_comm]
  simp [dftFun, mul_comm]

private lemma ft_parseval (g : G → ℝ) : (𝔼 x, g x ^ 2) = ∑ ψ : AddChar G ℂ, ‖fourier g ψ‖ ^ 2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_expect, Complex.ofReal_sum, ← Complex.mul_conj', Complex.ofReal_pow]
  calc
    _ = 𝔼 x, (g x : ℂ) * (∑ ψ : AddChar G ℂ, ψ x * conj (fourier g ψ)) := by
      refine expect_congr rfl fun x _ => ?_
      have hh := congrArg (starRingEnd ℂ) (invert_ft g x)
      simp only [map_sum, map_mul, Complex.conj_conj, Complex.conj_ofReal] at hh
      rw [← hh, sq]
    _ = _ := by
      simp only [mul_sum, ← mul_assoc, expect_sum_comm, ← expect_mul]
      rfl

private lemma sum_AC (g : G → ℝ) (hg : ∀ x, |g x| ≤ 1) :
    (∑ ψ : AddChar G ℂ, ‖fourier g ψ‖ ^ 2) ≤ 1 := by
  rw [← ft_parseval]
  apply expect_le univ_nonempty
  intro i _
  nlinarith [(abs_le.mp (hg i)).1, (abs_le.mp (hg i)).2]

private lemma AC_weights (g : G → ℝ) (t : G) :
    (autocorr g t : ℂ) = ∑ ψ : AddChar G ℂ, conj (ψ t) * ↑(‖fourier g ψ‖ ^ 2 : ℝ) := by
  simp only [← ft_AC]
  exact invert_ft _ _

private lemma weighted_restrict (g : G → ℝ) (a : I → G) (w : I → ℝ) :
    (𝔼 i, 𝔼 j, w i * w j * autocorr g (a j - a i)) =
    ∑ ψ : AddChar G ℂ, ‖fourier g ψ‖ ^ 2 * ‖𝔼 i, (w i : ℂ) * ψ (a i)‖ ^ 2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_expect, Complex.ofReal_mul, Complex.ofReal_sum, AC_weights, mul_sum,
    expect_sum_comm]
  refine sum_congr rfl fun ψ _ => ?_
  conv_rhs => rhs; rw [Complex.ofReal_pow, ← Complex.mul_conj', conj_expect, expect_mul]
  rw [mul_expect]
  refine expect_congr rfl fun i _ => ?_
  rw [mul_expect, mul_expect]
  refine expect_congr rfl fun j _ => ?_
  rw [sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_neg_eq_conj, map_mul, Complex.conj_conj,
    map_mul, Complex.conj_ofReal]
  ring

-- The real part of the Fourier transform of `F` in its first variable.
private noncomputable def spectrum (F : (Fin (d + 1) → G) → ℝ) (h : Fin d → G) (ψ : AddChar G ℂ) :=
  (fourier (fun t => F (Fin.cons t h)) ψ).re

private lemma IsCorrelationTensor.weights {F : (Fin (d + 1) → G) → ℝ} (hF : IsCorrelationTensor d F)
    (h : Fin d → G) :
    ∃ g : G → ℝ, (∀ x, |g x| ≤ 1) ∧ (∀ t, F (Fin.cons t h) = autocorr g t) ∧
      (∀ ψ, spectrum F h ψ = ‖fourier g ψ‖ ^ 2) := by
  obtain ⟨g, hg, he⟩ := hF.2 h
  change ∀ t, F (Fin.cons t h) = autocorr g t at he
  refine ⟨g, hg, he, fun ψ => ?_⟩
  simp only [spectrum, he, ft_AC, Complex.ofReal_re]

private lemma spectrum_mass {F : (Fin (d + 1) → G) → ℝ} (hF : IsCorrelationTensor d F)
    (h : Fin d → G) :
    (∀ ψ, 0 ≤ spectrum F h ψ) ∧ ∑ ψ, spectrum F h ψ ≤ 1 := by
  obtain ⟨g, hg, _, he⟩ := hF.weights h
  simp_rw [he]
  exact ⟨fun _ => sq_nonneg _, sum_AC _ hg⟩

private lemma spectrum_energy {F : (Fin (d + 1) → G) → ℝ} (hF : IsCorrelationTensor d F) :
    (𝔼 x, F x ^ 2) = 𝔼 h, ∑ ψ, spectrum F h ψ ^ 2 := by
  rw [split_expect, expect_comm]
  refine expect_congr rfl fun h _ => ?_
  obtain ⟨g, _, he, hw⟩ := hF.weights h
  simp only [he, hw, ft_parseval, ft_AC, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]

end

section

variable {d m p : ℕ} {G : Type*} [AddCommGroup G] [Fintype G]
variable {I J : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

private lemma sq_avg_le (r : I → ℝ) : (𝔼 i, r i) ^ 2 ≤ 𝔼 i, (r i) ^ 2 := by
  simpa using expect_mul_sq_le_sq_mul_sq (univ : Finset I) r (fun _ => 1)

private lemma avg_natpow {u : ℝ} (r : I → ℝ) (hu : 0 ≤ u) (hr : u ≤ 𝔼 i, r i) (d : ℕ) :
    u ^ (2 ^ d : ℕ) ≤ 𝔼 i, (r i) ^ (2 ^ d : ℕ) := by
  induction d with
  | zero => simpa
  | succ d ih =>
    simp only [pow_succ 2 d, pow_mul]
    exact (pow_le_pow_left₀ (by positivity) ih 2).trans (sq_avg_le _)

private lemma avg_pow2 (r : I → ℝ) (d : ℕ) :
    (𝔼 i, r i) ^ (2 ^ d : ℕ) ≤ 𝔼 i, (r i) ^ (2 ^ d : ℕ) := by
  cases d with
  | zero => simp
  | succ d =>
    simp only [pow_succ' 2 d, pow_mul]
    exact avg_natpow _ (sq_nonneg _) (sq_avg_le _) _

omit [Nonempty I] in
private lemma avg_pair (f : I → ℂ) : ‖𝔼 i, f i‖ ^ 2 = 𝔼 i, 𝔼 j, (conj (f i) * f j).re := by
  have he : ((‖𝔼 i, f i‖ ^ 2 : ℝ) : ℂ) = 𝔼 i, 𝔼 j, conj (f i) * f j := by
    simp_rw [← mul_expect, ← expect_mul, ← conj_expect, Complex.ofReal_pow, ← Complex.conj_mul']
  simpa only [Complex.ofReal_re, Complex.re_expect] using congrArg Complex.re he

private lemma jensen_C (f : I → ℂ) : ‖𝔼 i, f i‖ ^ 2 ≤ 𝔼 i, ‖f i‖ ^ 2 :=
  (pow_le_pow_left₀ (norm_nonneg _) (RCLike.norm_expect_le (K := ℂ)) 2).trans (sq_avg_le _)

private lemma axis_CS (g : G → ℝ) (hg : ∀ z, |g z| ≤ 1) (a : I → G) (B : G → ℂ) :
    ‖𝔼 h, B h * (autocorr g h : ℂ)‖ ^ 2 ≤
    𝔼 i, 𝔼 j, 𝔼 x, (conj (B (x + a i)) * B (x + a j)).re * autocorr g (a j - a i) := by
  let T (y x : G) := B x * (g (y + x) : ℂ)
  have he : (𝔼 h, B h * (autocorr g h : ℂ)) = 𝔼 y, (g y : ℂ) * 𝔼 x, T y x := by
    simp only [autocorr, Complex.ofReal_expect, Complex.ofReal_mul, mul_expect]
    rw [expect_comm]
    exact expect_congr rfl fun y _ => expect_congr rfl fun x _ => by unfold T; ring
  have h1 (y : G) : ‖(g y : ℂ) * 𝔼 x, T y x‖ ^ 2 ≤ 𝔼 x, ‖𝔼 i, T y (x + a i)‖ ^ 2 := by
    have hshift : (𝔼 x, 𝔼 i, T y (x + a i)) = 𝔼 x, T y x := by
      rw [expect_comm, ← Fintype.expect_const (ι := I) (𝔼 x, T y x)]
      exact expect_congr rfl fun i _ => Fintype.expect_equiv (Equiv.addRight (a i)) _ _ fun _ => rfl
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine le_trans
      (pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg _) (hg y)) 2) ?_
    rw [← hshift]
    exact jensen_C _
  rw [he]
  refine (jensen_C _).trans ((expect_le_expect (fun y _ => h1 y)).trans (le_of_eq ?_))
  simp_rw [avg_pair]
  let K (i j : I) (x y : G) := (conj (T y (x + a i)) * T y (x + a j)).re
  have hp : (𝔼 y, 𝔼 x, 𝔼 i, 𝔼 j, K i j x y) = 𝔼 i, 𝔼 j, 𝔼 x, 𝔼 y, K i j x y := by
    rw [expect_comm]
    have perm (x : G) : (𝔼 y, 𝔼 i, 𝔼 j, K i j x y) = 𝔼 i, 𝔼 j, 𝔼 y, K i j x y := by
      rw [expect_comm]
      exact expect_congr rfl fun _ _ => expect_comm _ _ _
    simp_rw [perm]
    rw [expect_comm]
    exact expect_congr rfl fun _ _ => expect_comm _ _ _
  refine hp.trans ?_
  refine expect_congr rfl fun i _ => expect_congr rfl fun j _ => expect_congr rfl fun x _ => ?_
  rw [autocorr, mul_expect]
  refine Fintype.expect_equiv (Equiv.addRight (x + a i)) _ _ fun y => ?_
  simp only [K, T, Equiv.coe_addRight, show y + (x + a i) + (a j - a i) = y + (x + a j) by abel,
    map_mul, Complex.conj_ofReal, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im]
  ring

-- On every axis-parallel line `F` is an autocorrelation of a function bounded by `1`.
private def HasAxisCorrelation (F : (Fin d → G) → ℝ) : Prop := ∀ (h : Fin d → G) (i : Fin d),
  ∃ g : G → ℝ, (∀ z, |g z| ≤ 1) ∧ ∀ t, F (Function.update h i t) = autocorr g t

private lemma IsCorrelationTensor.controlled {F : (Fin (d + 1) → G) → ℝ}
    (hF : IsCorrelationTensor d F) : HasAxisCorrelation F := by
  intro h i
  let σ := Equiv.swap (0 : Fin (d + 1)) i
  obtain ⟨g, hg, he⟩ := hF.2 (fun j => h (σ j.succ))
  refine ⟨g, hg, fun t => ?_⟩
  rw [← hF.1 _ σ, ← show F (Fin.cons t (fun j => h (σ j.succ))) = autocorr g t from he t]
  congr 1
  funext j
  refine Fin.cases ?_ (fun j => ?_) j
  · simp [σ]
  · have hn : σ j.succ ≠ i := by
      have he' : σ 0 = i := Equiv.swap_apply_left _ _
      rw [← he']; exact σ.injective.ne (Fin.succ_ne_zero j)
    simp [hn]

private lemma HasAxisCorrelation.tail {F : (Fin (d + 1) → G) → ℝ} (hF : HasAxisCorrelation F)
    (z : G) :
    HasAxisCorrelation (fun h : Fin d → G => F (Fin.cons z h)) := by
  intro h i
  obtain ⟨g, hg, he⟩ := hF (Fin.cons z h) i.succ
  refine ⟨g, hg, fun t => ?_⟩
  rw [← he]
  apply congrArg F
  funext j
  refine Fin.cases ?_ (fun j => ?_) j
  · simp [Ne.symm (Fin.succ_ne_zero i)]
  · simp [Function.update_apply]

private lemma HasAxisCorrelation.head {F : (Fin (d + 1) → G) → ℝ} (hF : HasAxisCorrelation F)
    (h : Fin d → G) :
    ∃ g : G → ℝ, (∀ z, |g z| ≤ 1) ∧ ∀ t, F (Fin.cons t h) = autocorr g t := by
  obtain ⟨g, hg, he⟩ := hF (Fin.cons 0 h) 0
  refine ⟨g, hg, fun t => ?_⟩
  rw [← he]
  apply congrArg F
  funext j
  refine Fin.cases ?_ (fun j => ?_) j <;> simp

-- The average of `K` over the differences of pairs of points of the grid with sides `a`.
private noncomputable def gridAvg (a : I → G) (K : (Fin d → G) → ℝ) : ℝ :=
  𝔼 A : Fin d → I, 𝔼 B : Fin d → I, K (fun l => a (B l) - a (A l))

omit [Fintype G] [Nonempty I] in
private lemma grid_step (a : I → G) (K : (Fin (d + 1) → G) → ℝ) :
    gridAvg a K = 𝔼 i, 𝔼 j, gridAvg a (fun h : Fin d → G => K (Fin.cons (a j - a i) h)) := by
  unfold gridAvg
  rw [split_expect]
  refine expect_congr rfl fun i _ => ?_
  conv_lhs => enter [2, A]; rw [split_expect]
  rw [expect_comm]
  refine expect_congr rfl fun j _ => expect_congr rfl fun A _ => expect_congr rfl fun B _ => ?_
  apply congrArg K
  funext l
  refine Fin.cases ?_ (fun n => ?_) l <;> simp

private lemma AC_abs (g : G → ℝ) (hg : ∀ x, |g x| ≤ 1) (t : G) : |autocorr g t| ≤ 1 := by
  rw [autocorr, ← Real.norm_eq_abs]
  refine (RCLike.norm_expect_le (K := ℝ)).trans (expect_le univ_nonempty fun z _ => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact (mul_le_mul (hg _) (hg _) (abs_nonneg _) zero_le_one).trans (by simp)

omit [Nonempty I] in
private lemma AC_grid_nonneg (g : G → ℝ) (a : I → G) : 0 ≤ 𝔼 i, 𝔼 j, autocorr g (a j - a i) := by
  have h := AC_step g a (fun _ => 1)
  simpa using (le_trans (expect_nonneg (fun z _ => sq_nonneg _)) h.symm.le)

-- The residues `x` satisfying `d * x.val ≤ m / 4`.
private abbrev ShortIndex (m d : ℕ) := {x : ZMod m // d * x.val ≤ m / 4}

private instance instNonemptyShortIndex : Nonempty (ShortIndex m d) := ⟨0, by simp⟩

-- The point of `ZMod p` indexed by a short residue, for the step `q`.
private def gridStep (p m d q : ℕ) (x : ShortIndex m d) : ZMod p := ↑(x.val.val * q)

-- The proportion of short points.
private noncomputable def fraction (m d : ℕ) [NeZero m] := (𝔼 x : ZMod m, cutoff d x) ^ d

open Classical in
private lemma short_expect [NeZero m] (K : (Fin d → ZMod m) → ℝ) :
    (𝔼 h, if IsShort h then K h else 0) =
      fraction m d * 𝔼 h : Fin d → ShortIndex m d, K (fun i => (h i).val) := by
  let S := univ.filter fun x : ZMod m => d * x.val ≤ m / 4
  have hc : Fintype.card (ShortIndex m d) = S.card := Fintype.card_subtype _
  have hfr : fraction m d = ((S.card : ℝ) / m) ^ d := by
    unfold fraction cutoff
    rw [Fintype.expect_eq_sum_div_card, ← sum_filter, sum_const, nsmul_eq_mul, mul_one, ZMod.card]
  have he : (∑ h : Fin d → ShortIndex m d, K (fun i => (h i).val)) =
      ∑ h ∈ univ.filter (IsShort (m := m) (d := d)), K h := by
    apply sum_bij (fun h _ i => (h i).val)
    · exact fun h _ => mem_filter.mpr ⟨mem_univ _, fun i => (h i).property⟩
    · intro h _ k _ heq
      exact funext fun i => Subtype.ext (congrFun heq i)
    · intro h hh
      exact ⟨fun i => ⟨h i, (mem_filter.mp hh).2 i⟩, mem_univ _, rfl⟩
    · exact fun _ _ => rfl
  have hs : 0 < S.card := by rw [← hc]; exact Fintype.card_pos
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, ← sum_filter, he, hfr]
  simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card, hc, Nat.cast_pow, div_pow]
  field_simp

private lemma grid_eq_restrict [NeZero m] {F : (Fin d → ZMod p) → ℝ} (q : ℕ) :
    restrictedAverage m q F = fraction m d ^ 2 * gridAvg (gridStep p m d q) F := by
  classical
  let L (A B : Fin d → ZMod m) := F (fun i => (↑((B i).val * q) : ZMod p) - ↑((A i).val * q))
  have he : restrictedAverage m q F = 𝔼 A, if IsShort A then (𝔼 B, if IsShort B then L A B else 0)
    else 0 := by
    unfold restrictedAverage
    refine expect_congr rfl fun A _ => ?_
    by_cases ha : IsShort A <;> simp [ha, L]
  rw [he, short_expect, sq, mul_assoc]
  congr 1
  rw [gridAvg, mul_expect]
  refine expect_congr rfl fun A _ => ?_
  rw [short_expect]
  rfl

-- A lower bound for the square of the proportion of short points.
private noncomputable def retain (d : ℕ) : ℝ := ((4 * ((d : ℝ) + 1))⁻¹) ^ (2 * (d + 1))

private lemma choose_graph {F : (Fin (d + 1) → G) → ℝ} (hF : IsCorrelationTensor d F) :
    ∃ r : (Fin d → G) → AddChar G ℂ, (𝔼 x, F x ^ 2) ≤ 𝔼 h, spectrum F h (r h) := by
  classical
  have hmax (h : Fin d → G) : ∃ ψ, ∀ φ, spectrum F h φ ≤ spectrum F h ψ := by
    obtain ⟨ψ, _, he⟩ := exists_max_image univ (spectrum F h) univ_nonempty
    exact ⟨ψ, fun φ => he _ (mem_univ _)⟩
  choose r hr using hmax
  refine ⟨r, ?_⟩
  rw [spectrum_energy hF]
  refine expect_le_expect fun h _ => ?_
  obtain ⟨hpos, hs⟩ := spectrum_mass hF h
  calc
    _ ≤ ∑ ψ, spectrum F h ψ * spectrum F h (r h) := sum_le_sum fun ψ _ => by
      rw [sq]; exact mul_le_mul_of_nonneg_left (hr h ψ) (hpos ψ)
    _ ≤ _ := by rw [← sum_mul]; exact mul_le_of_le_one_left (hpos _) hs

private lemma popular_graph {F : (Fin (d + 1) → G) → ℝ} (hF : IsCorrelationTensor d F) {τ : ℝ}
    (ht : 0 < τ) (hτ : 2 * τ ≤ 𝔼 x, F x ^ 2) :
    ∃ (r : (Fin d → G) → AddChar G ℂ) (D : Finset (Fin d → G)),
      τ ≤ D.dens ∧ ∀ h ∈ D, τ ≤ spectrum F h (r h) := by
  classical
  obtain ⟨r, hr⟩ := choose_graph hF
  let D := univ.filter fun h => τ ≤ spectrum F h (r h)
  refine ⟨r, D, ?_, fun h hh => (mem_filter.mp hh).2⟩
  have hu : (𝔼 h, spectrum F h (r h)) ≤ τ + D.dens := by
    conv_rhs => lhs; rw [← Fintype.expect_const (ι := Fin d → G) τ]
    rw [← expect_indicator_one, ← expect_add_distrib]
    refine expect_le_expect fun h _ => ?_
    by_cases hh : h ∈ D
    · obtain ⟨hpos, hs⟩ := spectrum_mass hF h
      rw [Set.indicator_of_mem (mem_coe.mpr hh), Pi.one_apply]
      linarith [(single_le_sum (fun i _ => hpos i) (mem_univ (r h))).trans hs]
    · rw [Set.indicator_of_notMem (mt mem_coe.mp hh), add_zero]
      exact le_of_not_ge fun hle => hh (mem_filter.mpr ⟨mem_univ _, hle⟩)
  linarith

end

section

variable {d m p : ℕ} {G : Type*} [AddCommGroup G] [Fintype G]

open Classical in
-- The graph of `r` over `S`.
private noncomputable def graphOf (S : Finset G) (r : G → AddChar G ℂ) :=
  S.image (fun x => (x, r x))

open Classical in
private lemma graphDifferences_eq {G : Type*} [AddCommGroup G] (S : Finset G)
    (r : G → AddChar G ℂ) :
    graphDifferences S r = graphOf S r - graphOf S r := by
  have he : (fun x y : AddChar G ℂ => Classical.propDecidable (x = y)) =
    (inferInstance : DecidableEq (AddChar G ℂ)) :=
    Subsingleton.elim _ _
  unfold graphDifferences
  rw [he]
  rfl

open Classical in
-- The characters `r x`, replaced by zero for `x` outside `S`.
private noncomputable def masked (S : Finset G) (r : G → AddChar G ℂ) (x t : G) :
    ℂ := if x ∈ S then r x t else 0

-- The points `x`, `x + h`, `y`, `y + h` are in `S` and `r` has equal increments at `x` and `y`.
private noncomputable def legal (S : Finset G) (r : G → AddChar G ℂ) (h x y : G) : Prop :=
  x ∈ S ∧ x + h ∈ S ∧ y ∈ S ∧ y + h ∈ S ∧ r x + r (y + h) = r (x + h) + r y

open Classical in
private lemma avg_mask4 (S : Finset G) (r : G → AddChar G ℂ) (h x y : G) :
    (𝔼 t, (conj (conj (masked S r x t) * masked S r (x + h) t) *
        (conj (masked S r y t) * masked S r (y + h) t)).re) = if legal S r h x y then 1 else 0 := by
  let ψ := r x + r (y + h) - (r (x + h) + r y)
  have he (t : G) : conj (conj (r x t) * r (x + h) t) * (conj (r y t) * r (y + h) t) = ψ t := by
    simp only [ψ, AddChar.sub_apply, AddChar.add_apply, AddChar.map_neg_eq_conj, map_mul,
      Complex.conj_conj]
    ring
  by_cases h1 : x ∈ S
  · by_cases h2 : x + h ∈ S
    · by_cases h3 : y ∈ S
      · by_cases h4 : y + h ∈ S
        · simp only [masked, h1, h2, h3, h4, ite_true, he, legal, true_and, ← Complex.re_expect]
          split
          next hh =>
            have : ψ = 0 := sub_eq_zero.mpr hh
            simp [this]
          next hh =>
            have : ψ ≠ 0 := sub_ne_zero.mpr hh
            rw [AddChar.expect_eq_zero_iff_ne_zero.mpr this, Complex.zero_re]
        · simp [masked, h4, legal]
      · simp [masked, h3, legal]
    · simp [masked, h2, legal]
  · simp [masked, h1, legal]

private lemma cross_fourth (g : G → ℝ) (hg : ∀ z, |g z| ≤ 1) (B : G → ℂ) :
    (𝔼 x, (B x).re * autocorr g x) ^ 4 ≤
    𝔼 h, ‖𝔼 x, conj (B x) * B (x + h)‖ ^ 2 := by
  let Y (h : G) := 𝔼 x, conj (B x) * B (x + h)
  have h1 := axis_CS g hg id B
  have h2 : (𝔼 x, (B x).re * autocorr g x) ^ 2 ≤ 𝔼 h, ‖Y h‖ := by
    have h3 := (pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2).trans h1
    simp only [id_eq, Complex.re_expect, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero, sq_abs] at h3
    apply h3.trans
    apply expect_le univ_nonempty
    intro i _
    have hj (j : G) :
      (𝔼 x, ((B (x + i)).re * (B (x + j)).re - (conj (B (x + i))).im * (B (x + j)).im) *
      autocorr g (j - i)) =
        (Y (j - i)).re * autocorr g (j - i) := by
      unfold Y
      rw [← expect_mul, Complex.re_expect]
      congr 1
      apply Fintype.expect_equiv (Equiv.addRight i)
      intro x
      simp [show x + i + (j - i) = x + j by abel]
    simp only [Complex.conj_re]
    simp_rw [hj]
    have he : (𝔼 h, ‖Y h‖) = 𝔼 j, ‖Y (j - i)‖ := by
      symm
      exact Fintype.expect_equiv (Equiv.subRight i) _ _ fun _ => rfl
    rw [he]
    refine expect_le_expect fun j _ => ?_
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (AC_abs g hg _)).trans (Complex.abs_re_le_norm _)
  rw [show 4 = 2 * 2 by decide, pow_mul]
  exact (pow_le_pow_left₀ (sq_nonneg _) h2 2).trans (sq_avg_le _)

open Classical in
private lemma legal_count (S : Finset G) (r : G → AddChar G ℂ) :
    (𝔼 h, 𝔼 x, 𝔼 y, if legal S r h x y then (1 : ℝ) else 0) * (Fintype.card G : ℝ) ^ 3 ≤
      (graphOf S r).addEnergy (graphOf S r) := by
  let T := univ.filter fun z : G × G × G => legal S r z.1 z.2.1 z.2.2
  have hc : T.card ≤ (graphOf S r).addEnergy (graphOf S r) := by
    rw [addEnergy_eq_card_filter]
    let u (x : G) := (x, r x)
    have hu (x : G) (hx : x ∈ S) : u x ∈ graphOf S r := mem_image_of_mem _ hx
    apply card_le_card_of_injOn
      (fun z : G × G × G => ((u z.2.1, u (z.2.2 + z.1)), (u (z.2.1 + z.1), u z.2.2)))
    · rintro ⟨h, x, y⟩ hz
      obtain ⟨h1, h2, h3, h4, he⟩ := (mem_filter.mp hz).2
      refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr ⟨hu _ h1, hu _ h4⟩,
        mem_product.mpr ⟨hu _ h2, hu _ h3⟩⟩, ?_⟩
      exact Prod.ext (show x + (y + h) = x + h + y by abel) he
    · rintro ⟨h, x, y⟩ _ ⟨h', x', y'⟩ _ he
      simp only [u, Prod.mk.injEq] at he
      obtain rfl : x = x' := he.1.1.1
      obtain rfl : y = y' := he.2.2.1
      obtain rfl : h = h' := add_left_cancel he.2.1.1
      rfl
  have hs : (∑ h, ∑ x, ∑ y, if legal S r h x y then (1 : ℝ) else 0) = T.card := by
    unfold T
    rw [card_filter, Nat.cast_sum, Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  simp only [Fintype.expect_eq_sum_div_card, ← sum_div, hs]
  have h0 : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  apply le_trans _ (Nat.cast_le.mpr hc)
  field_simp
  exact le_rfl

open Classical in
private lemma graph_energy (S : Finset G) (r : G → AddChar G ℂ) (K : G → G → ℝ)
    (hk : ∀ t, ∃ g : G → ℝ, (∀ z, |g z| ≤ 1) ∧ ∀ x, K t x = autocorr g x) :
    (𝔼 t, 𝔼 x, (masked S r x t).re * K t x) ^ 4 * (Fintype.card G : ℝ) ^ 3 ≤
      (graphOf S r).addEnergy (graphOf S r) := by
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity)) (legal_count S r)
  have haux (t : G) : (𝔼 x, (masked S r x t).re * K t x) ^ 4 ≤
      𝔼 h, ‖𝔼 x, conj (masked S r x t) * masked S r (x + h) t‖ ^ 2 := by
    obtain ⟨g, hg, h⟩ := hk t
    simp only [h]
    exact cross_fourth g hg (fun x => masked S r x t)
  apply (avg_pow2 (fun t => 𝔼 x, (masked S r x t).re * K t x) 2).trans
  apply (expect_le_expect (fun t _ => haux t)).trans
  simp_rw [avg_pair]
  rw [expect_comm]
  refine expect_le_expect fun h _ => ?_
  rw [expect_comm]
  refine expect_le_expect fun x _ => ?_
  rw [expect_comm]
  exact expect_le_expect fun y _ => (avg_mask4 S r h x y).le

omit [Fintype G] in
private lemma graph_card (S : Finset G) (r : G → AddChar G ℂ) : (graphOf S r).card = S.card := by
  classical
  exact card_image_of_injOn (fun _ _ _ _ h => (congrArg Prod.fst h))

open Classical in
private lemma energy_row (S : Finset G) (r : G → AddChar G ℂ) (K : G → G → ℝ)
    (hk : ∀ t, ∃ g : G → ℝ, (∀ z, |g z| ≤ 1) ∧ ∀ x, K t x = autocorr g x) {τ : ℝ} (ht : 0 < τ)
    (hS : ∀ x ∈ S, τ ≤ (fourier (fun t => K t x) (r x)).re) :
    (τ * S.card / (Fintype.card G : ℝ)) ^ 4 * (Fintype.card G : ℝ) ^ 3 ≤
      (graphOf S r).addEnergy (graphOf S r) := by
  refine le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ 4)
    (by positivity)) (graph_energy S r K hk)
  rw [expect_comm]
  calc
    _ = 𝔼 x, if x ∈ S then τ else 0 := by
      rw [Fintype.expect_eq_sum_div_card, ← sum_filter, show univ.filter (fun x => x ∈ S) = S by
        ext; simp,
        sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ _ := by
      apply expect_le_expect
      intro x _
      by_cases hm : x ∈ S
      · have he := hS x hm
        simp only [fourier, Complex.re_expect, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero] at he
        simpa only [masked, hm, ite_true, mul_comm] using he
      · simp [hm, masked]

open Classical in
private lemma row_bsg (S : Finset G) (r : G → AddChar G ℂ) (K : G → G → ℝ)
    (hk : ∀ t, ∃ g : G → ℝ, (∀ z, |g z| ≤ 1) ∧ ∀ x, K t x = autocorr g x) {τ δ : ℝ} (ht : 0 < τ)
    (hδ : 0 < δ) (hd : δ * Fintype.card G ≤ S.card)
    (hS : ∀ x ∈ S, τ ≤ (fourier (fun t => K t x) (r x)).re) :
    ∃ T ⊆ S, (τ ^ 4 * δ / 2) * S.card / 2 ≤ T.card ∧
      ((graphDifferences T r).card : ℝ) ≤ 1024 * S.card / (τ ^ 4 * δ / 2) ^ 9 := by
  have h0 : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  have he : 2 * (τ ^ 4 * δ / 2) * ((graphOf S r).card : ℝ) ^ 3 ≤
    (graphOf S r).addEnergy (graphOf S r) := by
    apply le_trans _ (energy_row S r K hk ht hS)
    rw [graph_card]
    calc
      _ = τ ^ 4 * S.card ^ 3 * δ := by ring
      _ ≤ τ ^ 4 * S.card ^ 3 * (S.card / (Fintype.card G : ℝ)) := by
        exact mul_le_mul_of_nonneg_left ((le_div_iff₀ h0).mpr hd) (by positivity)
      _ = _ := by field_simp
  have hne : (graphOf S r).Nonempty := by
    rw [← card_pos, graph_card]
    exact Nat.cast_pos.mp ((mul_pos hδ h0).trans_le hd)
  obtain ⟨_, U, hU, hsize, hdiff⟩ :=
    exists_subset_card_sub_le_of_le_addEnergy (by positivity) hne he
  let T := U.image Prod.fst
  have htS : T ⊆ S := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
    obtain ⟨y, hy, rfl⟩ := mem_image.mp (hU hp)
    exact hy
  have heq : graphOf T r = U := by
    unfold graphOf T
    rw [image_image]
    simpa using show U.image ((fun x => (x, r x)) ∘ Prod.fst) = U.image id from by
      apply image_congr
      intro p hp
      obtain ⟨y, hy, rfl⟩ := mem_image.mp (hU hp)
      rfl
  rw [graph_card, ← heq, graph_card] at hsize
  rw [graph_card, ← heq] at hdiff
  exact ⟨T, htS, hsize, by rwa [graphDifferences_eq]⟩

open Classical in
-- The points of the line through `h` in direction `i` that belong to `S`.
private noncomputable def row (S : Finset (Fin d → G)) (i : Fin d) (h : Fin d → G) :=
  univ.filter fun x => Function.update h i x ∈ S

omit [AddCommGroup G] in
private lemma row_update (S : Finset (Fin d → G)) (i : Fin d) (h : Fin d → G) (z : G) :
    row S i (Function.update h i z) = row S i h := by
  classical
  simp [row]

private lemma row_avg (S : Finset (Fin d → G)) (i : Fin d) :
    (𝔼 h, ((row S i h).card : ℝ)) = S.dens * Fintype.card G := by
  have hn : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  conv_rhs => rw [← expect_indicator_one, ← expect_expect_update _ i, expect_mul]
  refine expect_congr rfl fun h _ => ?_
  have he : (𝔼 y, Set.indicator (S : Set (Fin d → G)) (1 : (Fin d → G) → ℝ)
      (Function.update h i y)) = (row S i h).dens := by
    classical
    rw [← expect_indicator_one]
    simp [row, Set.indicator]
  rw [he, nnratCast_dens, div_mul_cancel₀ _ hn]

private lemma IsCorrelationTensor.row_bound {F : (Fin (d + 1) → G) → ℝ}
    (hF : IsCorrelationTensor d F) (h : Fin d → G) (i : Fin d) (t : G) :
    ∃ g : G → ℝ, (∀ x, |g x| ≤ 1) ∧ ∀ z,
    F (Fin.cons t (Function.update h i z)) = autocorr g z := hF.controlled.tail t h i

private lemma restrict_rows {F : (Fin (d + 1) → G) → ℝ} (hF : IsCorrelationTensor d F)
    (S : Finset (Fin d → G)) (r : (Fin d → G) → AddChar G ℂ) {τ δ : ℝ} (ht : 0 < τ) (hδ : 0 < δ)
    (hd : δ ≤ S.dens) (hS : ∀ x ∈ S, τ ≤ spectrum F x (r x)) (i : Fin d) :
    ∃ T ⊆ S, τ ^ 4 * δ ^ 2 / 16 ≤ T.dens ∧ ∀ h,
      ((graphDifferences (row T i h) fun x => r (Function.update h i x)).card : ℝ) ≤
        1024 * Fintype.card G / (τ ^ 4 * δ / 4) ^ 9 := by
  classical
  let v := τ ^ 4 * δ / 4
  have hv : 0 < v := by unfold v; positivity
  let P (h : Fin d → G) (x : G) := r (Function.update h i x)
  have step (h : Fin d → G) : ∃ U ⊆ row S i h,
      v * ((row S i h).card - δ / 2 * (Fintype.card G : ℝ)) / 2 ≤ U.card ∧
      ((graphDifferences U (P h)).card : ℝ) ≤ 1024 * Fintype.card G / v ^ 9 := by
    by_cases hh : δ / 2 * (Fintype.card G : ℝ) ≤ (row S i h).card
    · obtain ⟨U, hU, hsize, hbound⟩ := row_bsg (row S i h) (P h)
        (fun t x => F (Fin.cons t (Function.update h i x))) (hF.row_bound h i) ht (half_pos hδ) hh
        (fun x hx => hS _ (mem_filter.mp hx).2)
      rw [show τ ^ 4 * (δ / 2) / 2 = v by unfold v; ring] at hsize hbound
      refine ⟨U, hU, le_trans ?_ hsize, hbound.trans ?_⟩
      · gcongr; exact sub_le_self _ (by positivity)
      · have h1 : (row S i h).card ≤ Fintype.card G := card_le_univ _
        gcongr
    · refine ⟨∅, empty_subset _, ?_, ?_⟩
      · rw [card_empty, Nat.cast_zero]
        exact div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos hv.le (sub_nonpos.mpr (le_of_not_ge hh))) (by norm_num)
      · simpa [graphDifferences] using (by positivity : 0 ≤ 1024 * (Fintype.card G : ℝ) / v ^ 9)
  choose U hu hsize hbound using step
  let T := univ.filter fun h : Fin d → G => h i ∈ U (Function.update h i 0)
  have hsub : T ⊆ S := by
    intro h hh
    have h1 := (mem_filter.mp (hu _ (mem_filter.mp hh).2)).2
    simpa using h1
  have hrow (h : Fin d → G) : row T i h = U (Function.update h i 0) := by
    ext x; simp [T, row]
  refine ⟨T, hsub, ?_, ?_⟩
  · have hs (h : Fin d → G) : v * ((row S i h).card - δ / 2 * (Fintype.card G : ℝ)) / 2 ≤
      (row T i h).card := by
      rw [hrow]; simpa only [row_update] using hsize (Function.update h i 0)
    have ha := expect_le_expect (s := univ) (fun h _ => hs h)
    simp only [div_eq_mul_inv, ← expect_mul, ← mul_expect, expect_sub_distrib, Fintype.expect_const,
      row_avg] at ha
    have hp : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
    apply le_of_mul_le_mul_right _ hp
    have hm := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hd hp.le) hv.le
    unfold v at ha hm
    linarith
  · intro h
    rw [hrow]
    simpa [P, v] using hbound (Function.update h i 0)

-- The lower bound for the density that is left after `n` restrictions.
private noncomputable def graphMass (τ : ℝ) (n : ℕ) := τ ^ (9 * 2 ^ n - 8 : ℕ)

private lemma mass_antitone {τ : ℝ} (ht : 0 < τ) (ht' : τ ≤ 1 / 2) : Antitone (graphMass τ) := by
  intro i j hij
  apply pow_le_pow_of_le_one ht.le (by linarith)
  exact Nat.sub_le_sub_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hij)) _

private lemma mass_step {τ : ℝ} (ht : 0 < τ) (ht' : τ ≤ 1 / 2) (n : ℕ) :
    graphMass τ (n + 1) ≤ τ ^ 4 * (graphMass τ n) ^ 2 / 16 := by
  have h2 := Nat.one_le_pow n 2 (by decide)
  have he : 9 * 2 ^ (n + 1) - 8 = 4 + (4 + (9 * 2 ^ n - 8) * 2) := by rw [pow_succ]; omega
  unfold graphMass
  rw [he, pow_add, pow_add, pow_mul]
  have h4 := pow_le_pow_left₀ ht.le ht' 4
  calc
    _ ≤ (1 / 2 : ℝ) ^ 4 * (τ ^ 4 * (τ ^ (9 * 2 ^ n - 8 : ℕ)) ^ 2) :=
      mul_le_mul_of_nonneg_right h4 (by positivity)
    _ = _ := by ring

-- Along every line in direction `i`, the graph of `r` over `S` has few differences.
private def SmallRows (S : Finset (Fin d → G)) (r : (Fin d → G) → AddChar G ℂ) (τ : ℝ) (i : Fin d) :
    Prop :=
  ∀ h, ((graphDifferences (row S i h) fun x => r (Function.update h i x)).card : ℝ) ≤
    1024 * Fintype.card G / (τ ^ 4 * graphMass τ d / 4) ^ 9

private lemma SmallRows.subset {S T : Finset (Fin d → G)} {r : (Fin d → G) → AddChar G ℂ} {τ : ℝ}
    {i : Fin d} (hS : SmallRows S r τ i) (h : T ⊆ S) : SmallRows T r τ i := by
  classical
  intro x
  have hrow : row T i x ⊆ row S i x :=
    fun z hz => mem_filter.mpr ⟨mem_univ _, h (mem_filter.mp hz).2⟩
  exact le_trans (Nat.cast_le.mpr (card_le_card
    (sub_subset_sub (image_subset_image hrow) (image_subset_image hrow)))) (hS x)

private lemma all_rows {F : (Fin (d + 1) → G) → ℝ} (hF : IsCorrelationTensor d F) {τ : ℝ}
    (ht : 0 < τ) (ht' : τ ≤ 1 / 2) (hτ : 2 * τ ≤ 𝔼 x, F x ^ 2) :
    ∃ (r : (Fin d → G) → AddChar G ℂ) (S : Finset (Fin d → G)),
      graphMass τ d ≤ S.dens ∧
      (∀ x ∈ S, τ ≤ spectrum F x (r x)) ∧ ∀ i, SmallRows S r τ i := by
  classical
  obtain ⟨r, D, hD, hd⟩ := popular_graph hF ht hτ
  have aux (J : Finset (Fin d)) : ∃ S ⊆ D,
      graphMass τ J.card ≤ S.dens ∧ ∀ i ∈ J, SmallRows S r τ i := by
    induction J using Finset.induction_on with
    | empty => exact ⟨D, Subset.rfl, by simpa [graphMass] using hD, by simp⟩
    | @insert i J hi ih =>
      obtain ⟨S, hS, hsize, hgood⟩ := ih
      have hδ : 0 < graphMass τ J.card := by unfold graphMass; positivity
      obtain ⟨T, hT, hts, htb⟩ := restrict_rows hF S r ht hδ hsize (fun x hx => hd _ (hS hx)) i
      refine ⟨T, hT.trans hS, ?_, fun j hj => ?_⟩
      · rw [card_insert_of_notMem hi]
        exact (mass_step ht ht' _).trans hts
      · rcases mem_insert.mp hj with rfl | hj
        · intro h
          have h1 : graphMass τ d ≤ graphMass τ J.card :=
            mass_antitone ht ht' (by simpa using card_le_univ J)
          have h2 : 0 < graphMass τ d := by unfold graphMass; positivity
          refine (htb h).trans ?_
          gcongr
        · exact (hgood j hj).subset hT
  obtain ⟨S, hS, hsize, hgood⟩ := aux univ
  exact ⟨r, S, by simpa only [card_univ, Fintype.card_fin] using hsize,
    fun x hx => hd _ (hS hx), fun i => hgood i (mem_univ _)⟩

-- Half the lower bound for the mean square in the recurrence estimate.
private noncomputable def threshold (d b : ℕ) : ℝ := ((b : ℝ)⁻¹) ^ (2 ^ (d + 2) : ℕ) / 2

end

section

variable {G : Type*} [AddCommGroup G] [Finite G]

private lemma char_mult (ψ : AddChar G ℂ) (x : G) (n : ℕ) :
    ‖ψ (n • x) - 1‖ ≤ n * ‖ψ x - 1‖ := by
  simpa [AddChar.map_nsmul_eq_pow] using NormedSpace.norm_pow_sub_pow_le (ψ x) 1 n

end

section

variable {d p m : ℕ} {G : Type*} [AddCommGroup G] [Fintype G]
variable {I : Type*} [Fintype I] [Nonempty I]

-- The average of `K` over the translated grid with base point `z` and sides `a`.
private noncomputable def patchAvg (a : I → G) (z : Fin d → G) (K : (Fin d → G) → ℝ) : ℝ :=
  𝔼 A : Fin d → I, K (fun l => z l + a (A l))

omit [Nonempty I] in
private lemma patch_AC (a : I → G) (z : G) {g : G → ℝ} (hg : ∀ x, |g x| ≤ 1) :
    (𝔼 i, autocorr g (z + a i)) ^ 2 ≤ 𝔼 i, 𝔼 j, autocorr g (a j - a i) := by
  have he : (𝔼 i, autocorr g (z + a i)) = 𝔼 x, g x * acStep g a (fun _ => 1) (x + z) := by
    simp only [autocorr, acStep, one_mul, mul_expect, add_assoc]
    exact expect_comm _ _ _
  rw [he]
  apply (expect_mul_sq_le_sq_mul_sq _ _ _).trans
  have hx : 𝔼 x, g x ^ 2 ≤ 1 := expect_le univ_nonempty fun x _ => by
    rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (hg _)
  apply (mul_le_of_le_one_left (expect_nonneg (fun x _ => sq_nonneg _)) hx).trans
  have h := AC_step g a (fun _ => 1)
  simp only [one_mul] at h
  rw [h]
  exact le_of_eq (Fintype.expect_equiv (Equiv.addRight z) _ _ fun _ => rfl)

private lemma patch_lower (a : I → G) (z : Fin d → G) {K : (Fin d → G) → ℝ}
    (hk : HasAxisCorrelation K) :
    (patchAvg a z K) ^ (2 ^ d : ℕ) ≤ gridAvg a K := by
  induction d with
  | zero =>
    have h0 (x : Fin 0 → G) : K x = K 0 := congrArg K (Subsingleton.elim _ _)
    simp [patchAvg, gridAvg, h0]
  | succ d ih =>
    let y := fun i : Fin d => z i.succ
    let V (A : Fin d → I) := fun i => y i + a (A i)
    let B (A : Fin d → I) (i : I) := K (Fin.cons (z 0 + a i) (V A))
    have hp : patchAvg a z K = 𝔼 A, 𝔼 i, B A i := by
      unfold patchAvg
      rw [split_expect, expect_comm]
      refine expect_congr rfl fun A _ => expect_congr rfl fun i _ => ?_
      apply congrArg K
      funext j
      refine Fin.cases ?_ (fun n => ?_) j <;> simp [V, y]
    let C (A : Fin d → I) (i j : I) := K (Fin.cons (a j - a i) (V A))
    have hs (A : Fin d → I) : (𝔼 i, B A i) ^ 2 ≤ 𝔼 i, 𝔼 j, C A i j := by
      obtain ⟨g, hg, he⟩ := hk.head (V A)
      simp only [B, C, he]
      exact patch_AC _ _ hg
    have ht : (patchAvg a z K) ^ 2 ≤ 𝔼 i, 𝔼 j, 𝔼 A, C A i j := by
      rw [hp]
      apply (sq_avg_le _).trans
      apply (expect_le_expect fun A _ => hs A).trans
      rw [expect_comm]
      exact le_of_eq (expect_congr rfl fun i _ => expect_comm _ _ _)
    rw [pow_succ', pow_mul, grid_step]
    refine (avg_natpow _ (sq_nonneg _) ht d).trans (expect_le_expect fun i _ => ?_)
    refine (avg_pow2 _ d).trans (expect_le_expect fun j _ => ?_)
    exact ih y (hk.tail _)

private lemma local_peak {g : G → ℝ} (a : I → G) (ψ : AddChar G ℂ)
    (ha : ∀ i, (1 : ℝ) / 2 ≤ (ψ (a i)).re) :
    ‖fourier g ψ‖ ^ 2 / 4 ≤ 𝔼 i, 𝔼 j, autocorr g (a j - a i) := by
  have h := weighted_restrict g a (fun _ => 1)
  simp only [one_mul, Complex.ofReal_one] at h
  rw [h]
  apply le_trans _ (single_le_sum (fun ψ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)) (mem_univ ψ))
  have hh : (1 : ℝ) / 2 ≤ ‖𝔼 i, ψ (a i)‖ := by
    apply le_trans _ (Complex.re_le_norm _)
    rw [Complex.re_expect]
    exact le_expect univ_nonempty fun _ _ => ha _
  rw [div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _)

private lemma patch_capture (a : I → G) (z : Fin d → G) {F : (Fin (d + 1) → G) → ℝ}
    (hf : IsCorrelationTensor d F) (T : Finset (Fin d → I)) (r : (Fin d → G) → AddChar G ℂ) {τ : ℝ}
    (ht : 0 ≤ τ)
    (hs : ∀ A ∈ T, τ ≤ spectrum F (fun i => z i + a (A i)) (r (fun i => z i + a (A i))))
    (hp : ∀ A ∈ T, ∀ j, (1 : ℝ) / 2 ≤ (r (fun i => z i + a (A i)) (a j)).re) :
    (T.dens * (τ / 4)) ^ (2 ^ d : ℕ) ≤ gridAvg a F := by
  let Y (A : Fin d → I) := fun i => z i + a (A i)
  let K (l k : I) (h : Fin d → G) := F (Fin.cons (a k - a l) h)
  have hpt (A : Fin d → I) :
      Set.indicator (T : Set (Fin d → I)) 1 A * (τ / 4) ≤ 𝔼 l, 𝔼 k, K l k (Y A) := by
    obtain ⟨g, _, he, hw⟩ := hf.weights (Y A)
    simp only [K, he]
    by_cases ha : A ∈ T
    · have hm : τ ≤ spectrum F (Y A) (r (Y A)) := hs _ ha
      rw [hw] at hm
      rw [Set.indicator_of_mem (mem_coe.mpr ha), Pi.one_apply, one_mul]
      exact (div_le_div_of_nonneg_right hm (by norm_num : (0 : ℝ) ≤ 4)).trans
        (local_peak a (r (Y A)) (hp _ ha))
    · rw [Set.indicator_of_notMem (mt mem_coe.mp ha), zero_mul]
      exact AC_grid_nonneg _ _
  have hs' : T.dens * (τ / 4) ≤ 𝔼 l, 𝔼 k, patchAvg a z (K l k) := by
    rw [← expect_indicator_one, expect_mul]
    apply (expect_le_expect fun A _ => hpt A).trans
    rw [expect_comm]
    exact le_of_eq (expect_congr rfl fun l _ => expect_comm _ _ _)
  rw [grid_step]
  have h0 : 0 ≤ T.dens * (τ / 4) := by positivity
  refine (avg_natpow _ h0 hs' d).trans (expect_le_expect fun i _ => ?_)
  refine (avg_pow2 _ d).trans (expect_le_expect fun j _ => ?_)
  exact patch_lower a z (hf.controlled.tail _)

-- Every dense partial family of characters with few graph differences along lines is nearly
-- trivial, at some step `q`, on a proportion of a translated grid that suffices for the recurrence
-- estimate.
private def PatchLaw (d b w : ℕ) : Prop :=
  ∀ (p m N : ℕ) [Fact p.Prime] [Fact m.Prime], 2 * N < p → p ≤ 4 * N → w ≤ m →
  m ^ (2 ^ w : ℕ) ≤ N → ∀ (r : (Fin d → ZMod p) → AddChar (ZMod p) ℂ) (S : Finset (Fin d → ZMod p)),
    graphMass (threshold d b) d ≤ S.dens →
    (∀ i, SmallRows S r (threshold d b) i) →
    ∃ (q : ℕ) (z : Fin d → ZMod p) (T : Finset (Fin d → ShortIndex m (d + 1))),
      0 < q ∧ m * q ≤ N ∧
      (∀ A ∈ T, let h := fun i => z i + gridStep p m (d + 1) q (A i)
                h ∈ S ∧ ‖r h q - 1‖ ≤ (2 * (m : ℝ))⁻¹) ∧
      8 / (w : ℝ) ≤ retain d * (T.dens * (threshold d b / 4)) ^ (2 ^ d : ℕ)

private lemma recurrence_of_patch {b w : ℕ} (hb : 2 ≤ b) (law : PatchLaw d b w) :
    TensorRecurrence d b w := by
  classical
  intro p m N ip im hp hp' hw hn F hF he
  have hb0 : 0 < b := by omega
  have ht : 0 < threshold d b := by unfold threshold; positivity
  have ht' : threshold d b ≤ 1 / 2 := by
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact pow_le_one₀ (by positivity)
      (inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ b by omega)))
  obtain ⟨r, S, hS, hsp, hrow⟩ := all_rows hF ht ht' (by unfold threshold; linarith only [he])
  obtain ⟨q, z, T, hq, hq', hT, hfin⟩ := law p m N hp hp' hw hn r S hS hrow
  refine ⟨q, hq, hq', hfin.trans ?_⟩
  rw [grid_eq_restrict]
  have hl : retain d ≤ fraction m (d + 1) ^ 2 := by
    unfold retain fraction
    rw [pow_mul']
    have hh := cutoff_bound (d := d + 1) (m := m) (by omega)
    push_cast at hh
    exact pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) hh _) _
  refine mul_le_mul hl (patch_capture _ z hF T r ht.le (fun A hA => hsp _ (hT A hA).1) ?_)
    (by positivity) (sq_nonneg _)
  intro A hA j
  let h := fun i => z i + gridStep p m (d + 1) q (A i)
  have hm : 0 < m := NeZero.pos _
  have hp1 : ‖r h (gridStep p m (d + 1) q j) - 1‖ ≤ 1 / 2 := by
    rw [gridStep, Nat.cast_mul, ← nsmul_eq_mul]
    apply (char_mult _ _ _).trans
    have hh : ‖r h q - 1‖ ≤ (2 * (m : ℝ))⁻¹ := (hT A hA).2
    apply (mul_le_mul (Nat.cast_le.mpr j.val.val_lt.le) hh (norm_nonneg _) (by positivity)).trans
    exact le_of_eq (by field_simp)
  have h2 := (Complex.abs_re_le_norm _).trans hp1
  rw [Complex.sub_re, Complex.one_re, abs_le] at h2
  change _ ≤ (r h _).re
  linarith

end

section

-- The exponent `128 * 32 ^ d * 16384 ^ d` in the size of the steps that straighten a graph.
private def growth (d : ℕ) : ℕ := 128 * 32 ^ d * 16384 ^ d

-- The inverse of `threshold`.
private def startU (d b : ℕ) : ℕ := 2 * b ^ (2 ^ (d + 2) : ℕ)
-- The exponent in `startB`.
private def powerBudget (d : ℕ) : ℕ := 512 * (2 ^ d) ^ 2
-- The parameter with which partial families of characters are straightened.
private def startB (d b : ℕ) : ℕ := (startU d b) ^ powerBudget d

private lemma start_eq {d b : ℕ} : threshold d b = ((startU d b : ℕ) : ℝ)⁻¹ := by
  unfold threshold startU
  rw [inv_pow, div_eq_mul_inv, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_inv_rev]

private lemma start_large {b : ℕ} (d : ℕ) (hb : 2 ≤ b) : 4 * (d + 1) ≤ startU d b := by
  have h1 := Nat.lt_two_pow_self (n := d)
  have h2 := Nat.lt_two_pow_self (n := 2 ^ (d + 2))
  have h3 := Nat.pow_le_pow_left hb (2 ^ (d + 2))
  rw [pow_add 2 d 2] at h2 h3
  unfold startU
  rw [pow_add 2 d 2]
  omega

private lemma budget_pos (d : ℕ) : 512 ≤ powerBudget d := Nat.le_mul_of_pos_right _ (by positivity)

private lemma start_size {b : ℕ} (d : ℕ) (hb : 2 ≤ b) : 32 * (d + 1) ^ 2 ≤ startB d b := by
  have hu := start_large d hb
  have hpos := budget_pos d
  have hu' : 0 < startU d b := by omega
  apply le_trans _ (Nat.pow_le_pow_right hu' (show 3 ≤ powerBudget d by omega))
  have h1 := Nat.pow_le_pow_left hu 2
  rw [pow_succ]
  nlinarith [Nat.mul_le_mul_left ((startU d b) ^ 2) (show 2 ≤ startU d b by omega)]

private lemma start_cost {b : ℕ} (d : ℕ) (hb : 2 ≤ b) :
    (startB d b) ^ growth d + 2 ≤ tower (d + 8) b := by
  have h1 : startU d b ≤ b ^ (2 ^ (d + 3) : ℕ) := by
    have h : 2 ≤ b ^ (2 ^ (d + 2) : ℕ) := hb.trans (Nat.le_self_pow (by positivity) _)
    unfold startU
    rw [show d + 3 = (d + 2) + 1 by omega, pow_succ 2 (d + 2), pow_mul b, sq]
    exact Nat.mul_le_mul_right _ h
  have h2 : 2 ^ (d + 3) * powerBudget d * growth d = 2 ^ (22 * d + 19) := by
    unfold powerBudget growth
    rw [show (512 : ℕ) = 2 ^ 9 by decide, show (128 : ℕ) = 2 ^ 7 by decide,
      show (32 : ℕ) = 2 ^ 5 by decide, show (16384 : ℕ) = 2 ^ 14 by decide]
    simp only [← pow_mul, ← pow_add]
    congr 1; ring
  have h3 : 22 * d + 19 + 1 ≤ 2 ^ (d + 8) := by
    have ht := Nat.lt_two_pow_self (n := d)
    rw [pow_add]; omega
  have h4 : 2 ^ (22 * d + 19) + 1 ≤ 2 ^ (2 ^ (d + 8) : ℕ) := by
    have h5 := Nat.pow_le_pow_right (by decide : 0 < 2) h3
    rw [pow_succ] at h5
    have hp : 0 < (2 : ℕ) ^ (22 * d + 19) := by positivity
    omega
  have hb' : 0 < b := by omega
  calc
    _ ≤ ((b ^ (2 ^ (d + 3) : ℕ)) ^ powerBudget d) ^ growth d + 2 := by unfold startB; gcongr
    _ = b ^ (2 ^ (22 * d + 19) : ℕ) + 2 := by rw [← pow_mul, ← pow_mul, ← mul_assoc, h2]
    _ ≤ b ^ (2 ^ (22 * d + 19) + 1 : ℕ) := by
      have hx : 2 ≤ b ^ (2 ^ (22 * d + 19) : ℕ) := hb.trans (Nat.le_self_pow (by positivity) _)
      rw [pow_succ b (2 ^ (22 * d + 19))]; nlinarith
    _ ≤ _ := Nat.pow_le_pow_right hb' h4

private lemma start_row {d b p : ℕ} (hb : 2 ≤ b) :
    1024 * (p : ℝ) / (threshold d b ^ 4 * graphMass (threshold d b) d / 4) ^ 9 ≤
      startB d b * (p : ℝ) := by
  let u : ℝ := startU d b
  let g := 9 * 2 ^ d - 8
  have hu : (2 : ℝ) ≤ u := by
    unfold u; exact_mod_cast (show 2 ≤ startU d b from by have := start_large d hb; omega)
  have hu1 : 1 ≤ u := by linarith
  have hu0 : 0 < u := by linarith
  have h0 : 0 < (2 : ℕ) ^ d := by positivity
  have h1 : 28 + (4 + g) * 9 ≤ powerBudget d := by
    unfold g powerBudget
    have he : 9 * 2 ^ d - 8 ≤ 9 * 2 ^ d := Nat.sub_le _ _
    nlinarith
  rw [start_eq, graphMass, startB, Nat.cast_pow]
  change 1024 * (p : ℝ) / (u⁻¹ ^ 4 * u⁻¹ ^ g / 4) ^ 9 ≤ u ^ powerBudget d * p
  calc
    _ = (2 : ℝ) ^ 28 * u ^ ((4 + g) * 9) * p := by
      rw [← pow_add, inv_pow, pow_mul, div_pow, inv_pow]; field_simp; ring
    _ ≤ u ^ 28 * u ^ ((4 + g) * 9) * p := by gcongr
    _ ≤ _ := by
      rw [← pow_add]; exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hu1 h1) (by positivity)

private lemma final_score {d b w : ℕ} (hb : 2 ≤ b) (hw : startB d b ≤ w) {v : ℝ}
    (hv : graphMass (threshold d b) d ≤ v + (startB d b : ℝ)⁻¹) :
    8 / (w : ℝ) ≤ retain d * (v * (threshold d b / 4)) ^ (2 ^ d : ℕ) := by
  let a := threshold d b
  let g := 9 * 2 ^ d - 8
  have hu : 4 * ((d : ℝ) + 1) ≤ (startU d b : ℝ) := by exact_mod_cast start_large d hb
  have hu' : (2 : ℝ) ≤ startU d b := by linarith [Nat.cast_nonneg (α := ℝ) d]
  have hu0 : (0 : ℝ) < startU d b := by linarith
  have ha : 0 ≤ a := by unfold a; rw [start_eq]; positivity
  have ha2 : a ≤ 1 / 2 := by
    unfold a; rw [start_eq, one_div]; exact inv_anti₀ (by norm_num) hu'
  have ha1 : a ≤ 1 := by linarith
  have hB : (startB d b : ℝ)⁻¹ = a ^ powerBudget d := by
    unfold a startB
    rw [start_eq, Nat.cast_pow, inv_pow]
  let X : ℕ := 2 ^ d
  have hd : d + 1 ≤ X := Nat.lt_two_pow_self
  have hg : g ≤ 9 * X := Nat.sub_le _ _
  have he : 2 * (d + 1) + (g + 4) * X + 3 ≤ powerBudget d := by
    change 2 * (d + 1) + (g + 4) * X + 3 ≤ 512 * X ^ 2
    nlinarith [Nat.mul_le_mul_right X hg]
  have he' : g + 1 ≤ powerBudget d := by nlinarith [show 1 ≤ X by omega]
  have hden : a ^ (g + 1) ≤ v := by
    rw [hB] at hv
    change a ^ g ≤ v + a ^ powerBudget d at hv
    have h1 := pow_le_pow_of_le_one ha ha1 he'
    have h2 : 2 * a ^ (g + 1) ≤ a ^ g := by
      rw [pow_succ]; nlinarith [mul_le_mul_of_nonneg_left ha2 (pow_nonneg ha g)]
    linarith
  have hretain : a ^ (2 * (d + 1)) ≤ retain d := by
    unfold a retain
    rw [start_eq]
    exact pow_le_pow_left₀ (by positivity) (inv_anti₀ (by positivity) hu) _
  have hscore : a ^ (g + 4) ≤ v * (threshold d b / 4) := by
    have h3 : a ^ 3 ≤ a / 4 := by
      nlinarith [mul_le_mul_of_nonneg_right (show a ^ 2 ≤ 1 / 4 by nlinarith) ha]
    rw [show g + 4 = g + 1 + 3 by omega, pow_add]
    exact mul_le_mul hden h3 (by positivity) ((pow_nonneg ha _).trans hden)
  have hw' : (w : ℝ)⁻¹ ≤ a ^ powerBudget d := by
    rw [← hB]
    have h0 : 0 < startB d b := by unfold startB; exact pow_pos (Nat.cast_pos.mp hu0) _
    exact inv_anti₀ (by positivity) (by exact_mod_cast hw)
  rw [div_eq_mul_inv]
  calc
    _ ≤ 8 * a ^ (2 * (d + 1) + (g + 4) * X + 3) :=
      mul_le_mul_of_nonneg_left (hw'.trans (pow_le_pow_of_le_one ha ha1 he)) (by norm_num)
    _ ≤ a ^ (2 * (d + 1) + (g + 4) * X) := by
      rw [pow_add a _ 3, mul_left_comm]
      apply mul_le_of_le_one_right (by positivity)
      linarith [pow_le_pow_left₀ ha ha2 3]
    _ = a ^ (2 * (d + 1)) * (a ^ (g + 4)) ^ X := by rw [← pow_mul, ← pow_add]
    _ ≤ _ :=
      mul_le_mul hretain (pow_le_pow_left₀ (by positivity) hscore _) (by positivity)
        (by unfold retain; positivity)

end

section

variable {p d b w m N : ℕ}

-- The number of short residues.
private def shortLen (m d : ℕ) : ℕ := m / 4 / (d + 1) + 1

private lemma short_size (hm : 32 * (d + 1) ^ 2 ≤ m) :
    2 ≤ shortLen m d ∧ shortLen m d ≤ m ∧ 2 * m ≤ shortLen m d ^ 2 := by
  have h1 : 8 * (d + 1) ≤ m / 4 / (d + 1) := by
    rw [Nat.le_div_iff_mul_le (by omega), Nat.le_div_iff_mul_le (by decide : 0 < 4)]
    nlinarith
  have h2 : m / 4 < (m / 4 / (d + 1) + 1) * (d + 1) :=
    (Nat.div_lt_iff_lt_mul (by omega)).mp (by omega)
  have h3 := Nat.div_le_self (m / 4) (d + 1)
  have h4 : m < (m / 4 / (d + 1) + 1) * (d + 1) * 4 :=
    (Nat.div_lt_iff_lt_mul (by decide : 0 < 4)).mp h2
  unfold shortLen
  refine ⟨by omega, by omega, ?_⟩
  nlinarith [Nat.mul_le_mul_left (m / 4 / (d + 1) + 1) h1]

-- Short residues are indexed by an initial segment.
private def shortEquiv [NeZero m] (hd : shortLen m d ≤ m) :
    ShortIndex m (d + 1) ≃ Fin (shortLen m d) where
  toFun :=
    fun j => ⟨j.val.val, Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le (by omega : 0 < d + 1)).mpr
    (by rw [mul_comm]; exact j.property))⟩
  invFun := fun j => ⟨(j.val : ZMod m), by
    rw [ZMod.val_natCast_of_lt (j.isLt.trans_le hd), mul_comm]
    exact (Nat.le_div_iff_mul_le (by omega : 0 < d + 1)).mp (Nat.le_of_lt_succ j.isLt)⟩
  left_inv := fun j => Subtype.ext (ZMod.natCast_zmod_val _)
  right_inv := fun j => Fin.ext (ZMod.val_natCast_of_lt (j.isLt.trans_le hd))

private lemma room_final (d : ℕ) (hb : 2 ≤ b) (hw : w = tower (d + 8) b) (hm : w ≤ m)
    (hn : m ^ (2 ^ w : ℕ) ≤ N) :
    startB d b ≤ w ∧ m * (startB d b * shortLen m d) ^ 2 ^ startB d b ^ growth d ≤ N := by
  let B := startB d b
  have hB : 16 ≤ B :=
    le_trans (by decide : 16 ≤ 32)
      ((Nat.le_mul_of_pos_right _ (by positivity : 0 < (d + 1) ^ 2)).trans (start_size d hb))
  have hc : B ^ growth d + 2 ≤ w := hw.symm ▸ start_cost d hb
  have hg : growth d ≠ 0 := by unfold growth; positivity
  have hb' : B ≤ B ^ growth d := Nat.le_self_pow hg _
  have hbw : B ≤ w := by omega
  have hbm := hbw.trans hm
  have hm0 : 0 < m := by omega
  have hL := (short_size ((start_size d hb).trans hbm)).2.1
  refine ⟨hbw, ?_⟩
  calc
    _ ≤ m * (m * m) ^ 2 ^ B ^ growth d :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul hbm hL) _)
    _ = m ^ (2 * 2 ^ B ^ growth d + 1) := by rw [← sq, ← pow_mul, pow_succ']
    _ ≤ N := by
      apply le_trans _ hn
      apply Nat.pow_le_pow_right hm0
      have h1 := Nat.pow_le_pow_right (by decide : 0 < 2) hc
      rw [pow_add] at h1
      have hp : 0 < (2 : ℕ) ^ (B ^ growth d) := by positivity
      omega

private lemma grid_to_patch [NeZero m] (hL : shortLen m d ≤ m) (z : Fin d → ZMod p) (q : ℕ)
    (V : Finset (Fin d → Fin (shortLen m d))) (Q : (Fin d → ZMod p) → Prop)
    (h : ∀ x ∈ V, Q fun i => z i + (x i).val • (q : ZMod p)) :
    ∃ T : Finset (Fin d → ShortIndex m (d + 1)),
      (∀ A ∈ T, Q fun i => z i + gridStep p m (d + 1) q (A i)) ∧
      T.dens = V.dens := by
  classical
  let e : (Fin d → ShortIndex m (d + 1)) ≃ (Fin d → Fin (shortLen m d)) :=
    Equiv.arrowCongr (Equiv.refl _) (shortEquiv hL)
  refine ⟨V.map e.symm.toEmbedding, fun A hA => ?_, dens_map_equiv _⟩
  have he : (fun i => z i + gridStep p m (d + 1) q (A i)) =
      fun i => z i + (e A i).val • (q : ZMod p) := by
    funext i
    change z i + ↑((A i).val.val * q) = z i + (A i).val.val • (q : ZMod p)
    rw [Nat.cast_mul, nsmul_eq_mul]
  rw [he]
  exact h _ (by simpa using hA)

private lemma all_patches (d b : ℕ) (hb : 2 ≤ b) : PatchLaw d b (tower (d + 8) b) := by
  classical
  intro p m N hp hm _ _ hwm hn r S hS hr
  let B := startB d b
  let L := shortLen m d
  obtain ⟨hbw, hroom⟩ := room_final d hb rfl hwm hn
  have hsize : 32 * (d + 1) ^ 2 ≤ B := start_size d hb
  have hb16 : 16 ≤ B :=
    le_trans (by decide : 16 ≤ 32)
      ((Nat.le_mul_of_pos_right _ (by positivity : 0 < (d + 1) ^ 2)).trans hsize)
  have hd : d ≤ B := by nlinarith [Nat.le_self_pow (by decide : 2 ≠ 0) (d + 1)]
  obtain ⟨hl, hlm, hml⟩ := short_size (hsize.trans (hbw.trans hwm))
  obtain ⟨z, q, V, hq, hqN, hV, hgood⟩ := exists_grid_norm_apply_sub_one_le hb16 hd hl S r
    fun i h => by
      have h1 := hr i h
      rw [ZMod.card] at h1
      convert h1.trans (start_row hb) using 5
      ext x; simp [row]
  have he : ((L : ℝ) ^ 2)⁻¹ ≤ (2 * (m : ℝ))⁻¹ := by
    have hm0 : 0 < m := NeZero.pos _
    apply inv_anti₀ (by positivity : (0 : ℝ) < 2 * m)
    exact_mod_cast hml
  obtain ⟨T, hT, ht⟩ := grid_to_patch hlm z q V (fun h => h ∈ S ∧ ‖r h q - 1‖ ≤ (2 * (m : ℝ))⁻¹)
    fun x hx => ⟨(hgood x hx).1, (hgood x hx).2.trans he⟩
  refine ⟨q, z, T, hq, (Nat.mul_le_mul_left _ hqN).trans hroom, hT, ?_⟩
  rw [ht]
  exact final_score hb hbw (hS.trans hV)

-- For `b ≥ 2` tensor recurrence holds at `tower (d + 8) b`.
public theorem tensorRecurrence (d b : ℕ) (hb : 2 ≤ b) :
    TensorRecurrence d b (tower (d + 8) b) :=
  recurrence_of_patch hb (all_patches d b hb)

end

end MathlibExt.Combinatorics.Additive.SzemerediGowersBound.Internal
