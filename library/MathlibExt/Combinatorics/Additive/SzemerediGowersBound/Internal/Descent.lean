/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Additive.GowersNorm
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Basic

import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Analysis.Fourier.FiniteAbelian.Orthogonality
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic
import MathlibExt.Analysis.Normed.Algebra.ExponentialLimit
import MathlibExt.Combinatorics.Additive.SzemerediGowersBound.Internal.MonomialRecurrence

/-!
# Local inverse estimates for the Gowers norms

A function on `ZMod p` with a large `U^(k-1)` norm and mean not too negative has a large average
along some long arithmetic progression, provided that certain tensors of cube correlations satisfy a
recurrence estimate. This is an auxiliary result for
`MathlibExt.Combinatorics.Additive.SzemerediGowersBound`.

* `tower j b` is the number `b ^ (2 ^ (2 ^ j))`.
* `HasBias N L D f`: there are `x` in `ZMod p` and a step `q > 0` with `L q ≤ N` such that
  `f x + f (x + q) + ⋯ + f (x + (L - 1) q) ≥ L / D`.
* `LocalInverse k b D`: for every prime `p` with `2 N < p ≤ 4 N` and every `L ≥ D` with
  `L ^ (2 ^ D) ≤ N`, every `f : ZMod p → ℝ` bounded by `1`, of mean at least `-1 / D` and of
  `U^(k-1)` norm at least `1 / b`, satisfies `HasBias N L D f`.
* `IsCorrelationTensor d F`: the real function `F` of `d + 1` variables in a finite abelian group
  `G` is invariant under permutations of its variables, and for all values `h` of the last `d`
  variables there is `g : G → ℝ` bounded by `1` with `F (r, h) = 𝔼 z, g z * g (z + r)` for all `r`.
* `restrictedAverage m q F`: the average, over all pairs `a`, `b` in `(ZMod m)^d`, of the value of
  `F` at the point of `(ZMod p)^d` with coordinates `(b i).val * q - (a i).val * q`, where a pair
  counts as zero unless `a` and `b` are both short (`IsShort`).
* `TensorRecurrence d b w`: for all primes `p` and `m` with `2 N < p ≤ 4 N`, `w ≤ m` and
  `m ^ (2 ^ w) ≤ N`, every correlation tensor `F` of `d + 1` variables in `ZMod p` with
  `𝔼 h, F h ^ 2 ≥ (1 / b) ^ (2 ^ (d + 2))` satisfies `restrictedAverage m q F ≥ 8 / w` for some
  `q > 0` with `m q ≤ N`.
* `localInverse_of_tensorRecurrence`: if `TensorRecurrence d b (tower (d + 8) b)` holds for all
  `d ≥ 1` and `b ≥ 2`, then `LocalInverse k b (tower (k + 7) b)` holds for all `k ≥ 2` and `b ≥ 2`.
-/

open scoped BigOperators ComplexConjugate
open Finset MathlibExt.Combinatorics.Additive.GowersNorm

namespace MathlibExt.Combinatorics.Additive.SzemerediGowersBound.Internal

section

/-- The number `b ^ (2 ^ (2 ^ j))`. -/
@[expose] public def tower (j b : ℕ) : ℕ := b ^ (2 ^ (2 ^ j) : ℕ)

/-- A step `q > 0` with `Lq ≤ N` gives an `L`-term sum ≥ `L / D`. -/
@[expose] public def HasBias {p : ℕ} (N L D : ℕ) (f : ZMod p → ℝ) : Prop :=
  ∃ x : ZMod p, ∃ q : ℕ, 0 < q ∧ L * q ≤ N ∧
    (L : ℝ) / D ≤ ∑ i ∈ range L, f (x + ↑(i * q))

/-- The local inverse estimate at order `k - 1` with parameters `b,D`. -/
@[expose] public def LocalInverse (k b D : ℕ) : Prop :=
  ∀ (p N L : ℕ) [Fact p.Prime], 2 * N < p → p ≤ 4 * N → D ≤ L → L ^ (2 ^ D : ℕ) ≤ N →
  ∀ f : ZMod p → ℝ, (∀ x, |f x| ≤ 1) → -(D : ℝ)⁻¹ ≤ (𝔼 x, f x) →
    (b : ℝ)⁻¹ ≤ gowersNorm (k - 1) (fun x => (f x : ℂ)) → HasBias N L D f

-- For each character there is a short step `q` with `Re ψ(iq) ≥ 1/2` for `i < L`.
private lemma phase_step {p L : ℕ} [NeZero p] (hL : 2 ≤ L) (ψ : AddChar (ZMod p) ℂ) :
    ∃ q : ℕ, 0 < q ∧ q ≤ (2 * L) ^ 2 ^ 16 ∧ ∀ i < L, (1 : ℝ) / 2 ≤ (ψ ↑(i * q)).re := by
  obtain ⟨q, hq, hq', h⟩ := exists_norm_pow_pow_sub_one_le (univ : Finset Unit) le_rfl
    (by omega : 2 ≤ 2 * L) (by omega) (fun _ => ψ 1) (fun _ => ψ.norm_apply 1)
  refine ⟨q, hq, by simpa using hq', fun i hi => ?_⟩
  have h1 : ψ ↑(i * q) = (ψ 1 ^ q) ^ i := by
    rw [← pow_mul, ← AddChar.map_nsmul_eq_pow, nsmul_one, mul_comm]
  have h2 : ‖ψ 1 ^ q - 1‖ ≤ ((2 * L : ℕ) : ℝ)⁻¹ := by simpa using h () (mem_univ _)
  have h3 : ‖ψ ↑(i * q) - 1‖ ≤ 1 / 2 := by
    rw [h1]
    calc
      _ ≤ (i : ℝ) * ‖ψ 1 ^ q - 1‖ := by
        simpa [norm_pow] using NormedSpace.norm_pow_sub_pow_le (ψ 1 ^ q) 1 i
      _ ≤ L * ((2 * L : ℕ) : ℝ)⁻¹ := by gcongr
      _ = 1 / 2 := by push_cast; field_simp
  have h4 := (Complex.abs_re_le_norm _).trans h3
  rw [Complex.sub_re, Complex.one_re, abs_le] at h4
  linarith

private lemma linear_bias {p b D L N : ℕ} [NeZero p] (hb : 2 ≤ b) (hD : 8 * b ^ 2 ≤ D) (hL : D ≤ L)
    (hN : L ^ (2 ^ D : ℕ) ≤ N) (f : ZMod p → ℝ) (hz : -(D : ℝ)⁻¹ ≤ 𝔼 x, f x)
    (ψ : AddChar (ZMod p) ℂ) (hc : ((b : ℝ)⁻¹) ^ 2 ≤ ‖𝔼 x, (f x : ℂ) * conj (ψ x)‖) :
    HasBias N L D f := by
  have h32 : 32 ≤ D := by nlinarith
  have hl : 0 < L := by omega
  obtain ⟨q, hq, hq', hphase⟩ := phase_step (by omega : 2 ≤ L) ψ
  have hlen : L * q ≤ N := by
    refine le_trans ?_ ((Nat.pow_le_pow_right hl
      (Nat.pow_le_pow_right (by decide) (by omega : 18 ≤ D))).trans hN)
    calc
      _ ≤ L * (L ^ 2) ^ 2 ^ 16 := Nat.mul_le_mul_left _
        (hq'.trans (Nat.pow_le_pow_left (by rw [sq]; exact Nat.mul_le_mul_right _ (by omega)) _))
      _ = L ^ (2 * 2 ^ 16 + 1) := by rw [← pow_mul, ← pow_succ']
      _ ≤ _ := Nat.pow_le_pow_right hl (by norm_num)
  let S (x : ZMod p) := ∑ i ∈ range L, f (x + ↑(i * q))
  let C := ∑ x, (f x : ℂ) * conj (ψ x)
  have hC : (p : ℝ) / (b : ℝ) ^ 2 ≤ ‖C‖ := by
    rw [Fintype.expect_eq_sum_div_card, norm_div, ZMod.card, Complex.norm_natCast] at hc
    have hp : (0 : ℝ) < p := Nat.cast_pos.mpr (NeZero.pos p)
    rw [div_eq_inv_mul, ← inv_pow]
    exact (le_div_iff₀ hp).mp hc
  have hT : (L : ℝ) / 2 ≤ ‖∑ i ∈ range L, ψ ↑(i * q)‖ := by
    refine le_trans ?_ (Complex.re_le_norm _)
    rw [Complex.re_sum]
    simpa [div_eq_mul_inv] using sum_le_sum (s := range L) (fun i hi => hphase i (mem_range.mp hi))
  have hid : (∑ i ∈ range L, ψ ↑(i * q)) * C = ∑ x, (S x : ℂ) * conj (ψ x) := by
    simp only [S, Complex.ofReal_sum, sum_mul]
    rw [sum_comm (s := univ)]
    refine sum_congr rfl fun i _ => ?_
    unfold C
    rw [mul_sum]
    symm
    apply Fintype.sum_equiv (Equiv.addRight (↑(i * q) : ZMod p))
    intro x
    simp only [Equiv.coe_addRight, AddChar.map_add_eq_mul, map_mul]
    have hh : ψ ↑(i * q) * conj (ψ ↑(i * q)) = 1 := by
      rw [Complex.mul_conj', AddChar.norm_apply]; simp
    linear_combination -(f (x + ↑(i * q)) : ℂ) * conj (ψ x) * hh
  have hp : (0 : ℝ) < p := Nat.cast_pos.mpr (NeZero.pos p)
  have hS : L * (-(D : ℝ)⁻¹ * p) ≤ ∑ x, S x := by
    rw [Fintype.expect_eq_sum_div_card, ZMod.card, le_div_iff₀ hp] at hz
    unfold S
    rw [sum_comm]
    calc
      _ = ∑ _i ∈ range L, -(D : ℝ)⁻¹ * p := by simp
      _ ≤ _ := by
        refine sum_le_sum fun i _ => hz.trans_eq ?_
        symm
        exact Fintype.sum_equiv (Equiv.addRight (↑(i * q) : ZMod p)) _ f (fun _ => rfl)
  have hbound : ((L : ℝ) / 2) * (p / (b : ℝ) ^ 2) ≤ ∑ x, |S x| := by
    apply (mul_le_mul hT hC (by positivity) (norm_nonneg _)).trans
    rw [← norm_mul, hid]
    simpa [norm_mul] using (norm_sum_le (univ : Finset (ZMod p)) (fun x => (S x : ℂ) * conj (ψ x)))
  by_contra hn
  have hlt : ∑ x, |S x| < ∑ x : ZMod p, (2 * ((L : ℝ) / D) - S x) := by
    apply sum_lt_sum_of_nonempty univ_nonempty
    intro x _
    have hx : S x < (L : ℝ) / D := lt_of_not_ge (fun he => hn ⟨x, q, hq, hlen, he⟩)
    rw [abs_lt]
    have hpos : 0 < (L : ℝ) / D := by positivity
    constructor <;> linarith
  rw [sum_sub_distrib, sum_const, card_univ, ZMod.card, nsmul_eq_mul] at hlt
  have hd : 8 * (b : ℝ) ^ 2 ≤ D := by exact_mod_cast hD
  have hbad : ((L : ℝ) / 2) * (p / (b : ℝ) ^ 2) < 3 * p * L / D := by
    simp only [div_eq_mul_inv] at hlt hbound ⊢
    linarith only [hbound, hS, hlt]
  have hb0 : 0 < b := by omega
  field_simp at hbad
  linarith

private lemma small_inverse {k b D : ℕ} (hk : 2 ≤ k) (hk' : k ≤ 3) (hb : 2 ≤ b)
    (hD : 8 * b ^ 2 ≤ D) :
    LocalInverse k b D := by
  intro p N L inst _ _ hL hN f hf hz hU
  have hU' : (b : ℝ)⁻¹ ≤ gowersNorm 2 (fun x => (f x : ℂ)) := by
    rcases (by omega : k = 2 ∨ k = 3) with rfl | rfl
    · exact hU.trans (gowersNorm_le_gowersNorm_succ 1 _)
    · exact hU
  have hf' : 𝔼 x, ‖(f x : ℂ)‖ ^ 2 ≤ 1 := by
    refine expect_le univ_nonempty fun x _ => ?_
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact pow_le_one₀ (abs_nonneg _) (hf x)
  obtain ⟨ψ, hψ⟩ := exists_character_correlation_of_le_gowersNorm_two _ hf' (by positivity) hU'
  exact linear_bias hb hD hL hN f hz ψ hψ

private lemma eight_mul_sq_le_tower {k b : ℕ} (hb : 2 ≤ b) : 8 * b ^ 2 ≤ tower (k + 7) b := by
  have hb0 : 0 < b := by omega
  calc 8 * b ^ 2 ≤ b ^ 3 * b ^ 2 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hb 3)
       _ = b ^ 5 := by ring
       _ ≤ tower (k + 7) b := Nat.pow_le_pow_right hb0 (by
          have := Nat.lt_two_pow_self (n := k + 7)
          have := Nat.lt_two_pow_self (n := 2 ^ (k + 7)); omega)

end

section

private noncomputable def sample {p : ℕ} (m q : ℕ) (f : ZMod p → ℝ) (x : ZMod p) (y : ZMod m) : ℝ :=
  f (x + (↑(y.val * q) : ZMod p))

private noncomputable def U {p : ℕ} [NeZero p] (d : ℕ) (f : ZMod p → ℝ) :=
  gowersNorm d (fun x => (f x : ℂ))

private lemma nobias_sum {p N L D : ℕ} {f : ZMod p → ℝ} (hL : 0 < L) (hf : ∀ x, |f x| ≤ 1)
    (hn : ¬ HasBias N L D f) (H q : ℕ) (x : ZMod p) (hq : 0 < q) (hh : H * q ≤ N) :
    (∑ i ∈ range H, f (x + (↑(i * q) : ZMod p))) ≤ H / (D : ℝ) + L := by
  induction H using Nat.strong_induction_on generalizing x with
  | ind H ih =>
    by_cases h : H < L
    · refine le_trans (sum_le_sum (g := fun _ => (1 : ℝ)) (fun i _ => (abs_le.mp (hf _)).2)) ?_
      simp only [sum_const, card_range, nsmul_eq_mul, mul_one]
      exact le_add_of_nonneg_of_le (by positivity) (by exact_mod_cast h.le)
    have hle : L ≤ H := le_of_not_gt h
    have h1 : (∑ i ∈ range L, f (x + (↑(i * q) : ZMod p))) < L / (D : ℝ) :=
      lt_of_not_ge fun he => hn ⟨x, q, hq, (Nat.mul_le_mul_right _ hle).trans hh, he⟩
    have h2 := ih (H - L) (by omega) (x + (↑(L * q) : ZMod p))
      ((Nat.mul_le_mul_right _ (Nat.sub_le H L)).trans hh)
    conv_lhs => arg 1; rw [← Nat.add_sub_of_le hle]
    rw [sum_range_add]
    simp only [add_mul, Nat.cast_add, ← add_assoc] at *
    rw [Nat.cast_sub hle, sub_div] at h2
    linarith

private lemma sample_sum {p m N L D H q t : ℕ} [NeZero m] {f : ZMod p → ℝ} (hL : 0 < L)
    (hf : ∀ x, |f x| ≤ 1) (hn : ¬ HasBias N L D f) (x : ZMod p) (y : ZMod m) (hq : 0 < q)
    (hm : m * q ≤ N) (ht : 0 < t) (hh : H * t ≤ m) :
    (∑ i ∈ range H, sample m q f x (y + (↑(i * t) : ZMod m))) ≤ H / (D : ℝ) + 2 * L := by
  have hlt := y.val_lt
  have hstep (c a J : ℕ) (hc : (↑c : ZMod m) = y + ↑(a * t)) (hlen : J * t ≤ m)
      (hbound : ∀ i < J, c + i * t < m) :
      (∑ i ∈ range J, sample m q f x (y + ↑((a + i) * t))) ≤ J / (D : ℝ) + L := by
    have hlen' : J * (t * q) ≤ N := by
      rw [← mul_assoc]; exact (Nat.mul_le_mul_right _ hlen).trans hm
    refine le_trans (le_of_eq ?_)
      (nobias_sum hL hf hn J (t * q) (x + ↑(c * q)) (by positivity) hlen')
    refine sum_congr rfl fun i hi => ?_
    have he : y + ↑((a + i) * t) = (↑(c + i * t) : ZMod m) := by
      rw [add_mul, Nat.cast_add, Nat.cast_add, ← add_assoc, hc]
    rw [he, sample, ZMod.val_natCast_of_lt (hbound i (mem_range.mp hi)), add_mul, Nat.cast_add,
      ← add_assoc, mul_assoc]
  by_cases hcross : ∃ i, i < H ∧ m ≤ y.val + i * t
  · let a := Nat.find hcross
    have ha : a < H ∧ m ≤ y.val + a * t := Nat.find_spec hcross
    have hle := (Nat.mul_le_mul_right t ha.1.le).trans hh
    have h1 := hstep y.val 0 a (by simp) hle (fun i hi => by
      have := Nat.find_min hcross hi
      omega)
    simp only [zero_add] at h1
    let c := y.val + a * t - m
    have he : (↑c : ZMod m) = y + ↑(a * t) := by
      unfold c
      rw [Nat.cast_sub ha.2]; simp
    have h2 := hstep c a (H - a) he ((Nat.mul_le_mul_right t (Nat.sub_le H a)).trans hh)
      (fun i hi => by
        have h3 := (Nat.mul_le_mul_right t (show a + i ≤ H by omega)).trans hh
        rw [add_mul] at h3
        unfold c; omega)
    have h3 := sum_range_add (fun i => sample m q f x (y + ↑(i * t))) a (H - a)
    rw [Nat.add_sub_of_le ha.1.le] at h3
    rw [h3]
    rw [Nat.cast_sub ha.1.le, sub_div] at h2
    linarith
  · have h1 := hstep y.val 0 H (by simp) hh (fun i hi => lt_of_not_ge fun hn => hcross ⟨i, hi, hn⟩)
    simp only [zero_add] at h1
    linarith

private lemma uNorm_le_one {p : ℕ} [NeZero p] {f : ZMod p → ℝ} (hf : ∀ x, |f x| ≤ 1) (s : ℕ) :
    U s f ≤ 1 := by
  have aux (d : ℕ) (g : ZMod p → ℂ) (hg : ∀ x, ‖g x‖ ≤ 1) : ‖gowersPow d g‖ ≤ 1 := by
    induction d generalizing g with
    | zero =>
      rw [gowersPow_zero]
      exact (RCLike.norm_expect_le (K := ℂ)).trans (expect_le univ_nonempty fun x _ => hg x)
    | succ d ih =>
      rw [gowersPow_succ]
      refine (RCLike.norm_expect_le (K := ℂ)).trans
        (expect_le univ_nonempty fun h _ => ih _ fun x => ?_)
      change ‖g x * conj (g (x + h))‖ ≤ 1
      rw [norm_mul, RCLike.norm_conj]
      exact (mul_le_mul (hg _) (hg _) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  exact Real.rpow_le_one (norm_nonneg _) (aux s _ fun x => by simpa using hf x) (by positivity)

private lemma sample_mean {p m N L D q : ℕ} [NeZero m] {f : ZMod p → ℝ} (hL : 0 < L)
    (hf : ∀ x, |f x| ≤ 1) (hn : ¬ HasBias N L D f) (x : ZMod p) (hq : 0 < q) (hm : m * q ≤ N)
    (hlm : L * D ≤ m) (hd : 0 < D) : (𝔼 y, sample m q f x y) ≤ 2 / (D : ℝ) := by
  have he : (∑ y, sample m q f x y) = (∑ i ∈ range m, f (x + (↑(i * q) : ZMod p))) := by
    apply sum_bij (fun y _ => y.val)
    · exact fun y _ => mem_range.mpr y.val_lt
    · exact fun _ _ _ _ he => ZMod.val_injective m he
    · intro i hi
      exact ⟨i, mem_univ _, ZMod.val_natCast_of_lt (mem_range.mp hi)⟩
    · exact fun y _ => rfl
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  rw [Fintype.expect_eq_sum_div_card, ZMod.card, he, div_le_iff₀ hm0]
  have ha : (L : ℝ) * D ≤ m := by exact_mod_cast hlm
  apply (nobias_sum hL hf hn m q x hq hm).trans
  field_simp
  linarith

private lemma descend {p m N L D M H q b' D' k : ℕ} [NeZero p] [Fact m.Prime] {f : ZMod p → ℝ}
    (hL : 0 < L) (hd : 8 * D' * b' ≤ D) (hb' : 2 ≤ b') (hD' : b' ≤ D') (hM : 2 * M < m)
    (hM' : m ≤ 4 * M) (hh : H ^ (2 ^ D' : ℕ) ≤ M) (hH : L * D ≤ H) (hf : ∀ x, |f x| ≤ 1)
    (hz : -(D : ℝ)⁻¹ ≤ 𝔼 x, f x) (hq : 0 < q) (hm : m * q ≤ N) (hi : LocalInverse k b' D')
    (hu : 2 / (b' : ℝ) ≤ 𝔼 x, U (k - 1) (sample m q f x)) : HasBias N L D f := by
  have hb0 : 0 < b' := by omega
  have hd' : 0 < D' := by omega
  have hdd : 8 * D' ≤ D := le_trans (Nat.le_mul_of_pos_right _ hb0) hd
  have hd0 : 0 < D := by omega
  have hHD := (Nat.le_mul_of_pos_left _ hL).trans hH
  have hHM := (Nat.le_self_pow (by positivity : (2 : ℕ) ^ D' ≠ 0) H).trans hh
  have hdR : 8 * (D' : ℝ) * b' ≤ D := by exact_mod_cast hd
  have hdR' : 8 * (D' : ℝ) ≤ D := by exact_mod_cast hdd
  have hHR : (L : ℝ) * D ≤ H := by exact_mod_cast hH
  have hH0 : 0 < H := by omega
  by_contra hn
  have aux (x : ZMod p) : U (k - 1) (sample m q f x) ≤
    (b' : ℝ)⁻¹ + D' * (2 / (D : ℝ) - 𝔼 y, sample m q f x y) := by
    have hf' : ∀ y, |sample m q f x y| ≤ 1 := fun _ => hf _
    have hs := sample_mean hL hf hn x hq hm (hH.trans (by omega)) hd0
    rcases le_or_gt (U (k - 1) (sample m q f x)) (b' : ℝ)⁻¹ with hx | hx
    · exact hx.trans (le_add_of_nonneg_right (mul_nonneg (by positivity) (sub_nonneg.mpr hs)))
    have hmean : (𝔼 y, sample m q f x y) < -(D' : ℝ)⁻¹ := by
      by_contra! hneg
      obtain ⟨y, t, ht, ht', hy⟩ := hi m M H hM hM' (by omega) hh _ hf' hneg hx.le
      have hsum := sample_sum hL hf hn x y hq hm ht (ht'.trans (by omega))
      have hle : H / (D : ℝ) + 2 * L < H / (D' : ℝ) := by
        have h1 : (L : ℝ) ≤ H / (D : ℝ) := (le_div_iff₀ (by positivity)).mpr hHR
        have h2 : 3 * (H / (D : ℝ)) < H / (D' : ℝ) := by
          field_simp
          linarith [show 0 < (D' : ℝ) by positivity]
        linarith
      exact (not_lt_of_ge (hy.trans hsum)) hle
    apply (uNorm_le_one hf' _).trans
    have hprod := mul_le_mul_of_nonneg_left hmean.le (Nat.cast_nonneg D')
    rw [mul_neg, mul_inv_cancel₀ (by positivity)] at hprod
    linarith [show (0 : ℝ) ≤ D' * (2 / (D : ℝ)) by positivity, show (0 : ℝ) ≤ (b' : ℝ)⁻¹ by
      positivity]
  have hE : (𝔼 x, 𝔼 y, sample m q f x y) = 𝔼 x, f x := by
    rw [expect_comm]
    have he (y : ZMod m) : (𝔼 x, sample m q f x y) = 𝔼 x, f x :=
      Fintype.expect_equiv (Equiv.addRight (↑(y.val * q) : ZMod p)) _ _ fun _ => rfl
    simp_rw [he]
    simp
  have hfin := hu.trans (expect_le_expect fun x _ => aux x)
  rw [expect_add_distrib, ← mul_expect, expect_sub_distrib, hE] at hfin
  simp only [expect_const, univ_nonempty] at hfin
  have hnum : (b' : ℝ)⁻¹ + D' * (2 / (D : ℝ) + (D : ℝ)⁻¹) < 2 / (b' : ℝ) := by
    field_simp
    linarith [show 0 < (D' : ℝ) * b' by positivity]
  linarith [mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg D')]

-- Direction extraction: if `f` is bounded by `1` and has a large `U^k` norm, then for some step `q`
-- the restrictions of `f` to `ZMod m` have a large `U^(k-1)` norm, on average over translates.
private def Direction (k b w : ℕ) : Prop :=
  ∀ (p m N : ℕ) [Fact p.Prime] [Fact m.Prime], 2 * N < p → p ≤ 4 * N → w ≤ m →
    m ^ (2 ^ w : ℕ) ≤ N → ∀ f : ZMod p → ℝ, (∀ x, |f x| ≤ 1) → (b : ℝ)⁻¹ ≤ U k f →
    ∃ q : ℕ, 0 < q ∧ m * q ≤ N ∧ 2 / (w : ℝ) ≤ 𝔼 x, U (k - 1) (sample m q f x)

private lemma pay {k b : ℕ} (hb : 2 ≤ b) :
    8 * tower (k + 7) (tower (k + 6) b) * tower (k + 6) b ≤ tower (k + 1 + 7) b := by
  let d : ℕ := 2 ^ (2 ^ (k + 6) : ℕ)
  have hd : 4 ≤ d := by
    have := Nat.lt_two_pow_self (n := k + 6)
    have := Nat.lt_two_pow_self (n := 2 ^ (k + 6))
    unfold d; omega
  have h1 : (2 : ℕ) ^ (2 ^ (k + 7) : ℕ) = d * d := by
    rw [show k + 7 = k + 6 + 1 by omega, pow_succ 2 (k + 6), mul_two, pow_add]
  have h2 : (2 : ℕ) ^ (2 ^ (k + 1 + 7) : ℕ) = d * d * (d * d) := by
    rw [show k + 1 + 7 = k + 7 + 1 by omega, pow_succ 2 (k + 7), mul_two, pow_add, h1]
  have hds : 3 + d * (d * d) + d ≤ d * d * (d * d) := by
    have h3 : d ≤ d * d := Nat.le_mul_of_pos_left _ (by omega)
    have h4 : d * d ≤ d * d * d := Nat.le_mul_of_pos_right _ (by omega)
    have h5 := Nat.mul_le_mul_left (d * d * d) hd
    nlinarith
  rw [show tower (k + 6) b = b ^ d from rfl, tower, tower, h1, h2]
  calc
    _ ≤ b ^ 3 * (b ^ d) ^ (d * d) * b ^ d := by gcongr; exact Nat.pow_le_pow_left hb 3
    _ = b ^ (3 + d * (d * d) + d) := by rw [← pow_mul, ← pow_add, ← pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by omega) hds

private lemma fit {m L N w D E : ℕ} (hL : D ≤ L) (hn : L ^ (2 ^ D : ℕ) ≤ N) (hw : 2 ≤ w)
    (he : w ≤ E) (hd : 8 * E * w ≤ D) (hm : m ≤ 4 * (L ^ 2) ^ (2 ^ E : ℕ)) :
    m ^ (2 ^ w : ℕ) ≤ N := by
  have ht : 8 * E ≤ D := le_trans (Nat.le_mul_of_pos_right _ (by omega)) hd
  have hl : 2 ≤ L := by omega
  have hm' : 4 ≤ (L ^ 2) ^ (2 ^ E : ℕ) :=
    le_trans (Nat.pow_le_pow_left hl 2) (Nat.le_self_pow (by positivity) _)
  calc
    _ ≤ ((L ^ 2) ^ (2 ^ E : ℕ) * (L ^ 2) ^ (2 ^ E : ℕ)) ^ (2 ^ w : ℕ) := Nat.pow_le_pow_left
      (hm.trans (Nat.mul_le_mul_right _ hm')) _
    _ = L ^ (2 ^ (1 + E + 1 + w) : ℕ) := by
      rw [← sq, ← pow_mul, ← pow_mul, ← pow_mul, pow_add 2 (1 + E + 1), pow_add 2 (1 + E),
        pow_add 2 1]
      simp only [pow_one, mul_assoc]
    _ ≤ _ :=
      (Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by decide) (by omega))).trans hn

private lemma inverse_step {k b : ℕ} (hb : 2 ≤ b)
    (hi : LocalInverse k (tower (k + 6) b) (tower (k + 7) (tower (k + 6) b)))
    (hs : Direction k b (tower (k + 6) b)) : LocalInverse (k + 1) b (tower (k + 1 + 7) b) := by
  intro p N L inst hp hp' hL hN f hf hz hu
  let w := tower (k + 6) b
  let E := tower (k + 7) w
  let D := tower (k + 1 + 7) b
  let M := (L ^ 2) ^ (2 ^ E : ℕ)
  have hw : 2 ≤ w := hb.trans (Nat.le_self_pow (by positivity) _)
  have he : w ≤ E := Nat.le_self_pow (by positivity) _
  have hd : 8 * E * w ≤ D := pay hb
  have ht : 8 * E ≤ D := le_trans (Nat.le_mul_of_pos_right _ (by omega)) hd
  change D ≤ L at hL
  have hl : 0 < L := by omega
  have hM : L ≤ M :=
    (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans (Nat.le_self_pow (by positivity) _)
  obtain ⟨m, hpr, hm, hm'⟩ := Nat.exists_prime_lt_and_le_two_mul (2 * M) (by omega)
  have hm4 : m ≤ 4 * M := by omega
  let _ : Fact m.Prime := ⟨hpr⟩
  obtain ⟨q, hq, hq', hgood⟩ := hs p m N hp hp' (by change w ≤ m; omega)
    (fit hL hN hw he hd hm4) f hf hu
  exact descend hl hd hw he hm hm4 le_rfl (by rw [sq]; gcongr) hf hz hq hq' hi hgood

private lemma inverse_of_direction
    (dirs : ∀ k b : ℕ, 3 ≤ k → 2 ≤ b → Direction k b (tower (k + 6) b)) (k b : ℕ) (hk : 2 ≤ k)
    (hb : 2 ≤ b) :
    LocalInverse k b (tower (k + 7) b) := by
  induction k generalizing b with
  | zero => omega
  | succ k ih =>
    rcases le_or_gt (k + 1) 3 with h | h
    · exact small_inverse hk h hb (eight_mul_sq_le_tower hb)
    · exact inverse_step hb (ih _ (by omega) (hb.trans (Nat.le_self_pow (by positivity) _)))
        (dirs k b (by omega) hb)

end

section

variable {d m p : ℕ} {G : Type*} [AddCommGroup G]

private abbrev Vertex (d : ℕ) := Fin d → Bool

private def cubePoint (z : G) (h : Fin d → G) (ω : Vertex d) := z + ∑ i, if ω i then h i else 0

private noncomputable def cubeAverage [Fintype G] (f : G → ℝ) (h : Fin d → G) :=
  𝔼 z, ∏ ω : Vertex d, f (cubePoint z h ω)

private def axisVertex (i : Fin d) : Vertex d := fun j => decide (j = i)

private def IsMiddle {m : ℕ} (z : ZMod m) : Prop := m / 4 ≤ z.val ∧ z.val < 3 * (m / 4)

/-- All coordinates of `a` have representatives at most `m / (4 d)`. -/
@[expose] public def IsShort {m : ℕ} (a : Fin d → ZMod m) := ∀ i, d * (a i).val ≤ m / 4

private def Allowed (v : Fin d → ZMod m) (ω : Vertex d) (y : ZMod m) : Prop :=
  (ω = (fun _ => false) → IsMiddle y ∧ IsShort (fun i => y + v i)) ∧
  (∀ i, ω = axisVertex i → d * (y + v i).val ≤ m / 4)

open Classical in
private noncomputable def cutAt (v : Fin d → ZMod m) (g : ZMod m → ℝ) (ω : Vertex d) (y : ZMod m) :
    ℝ :=
  if Allowed v ω y then g y else 0

private noncomputable def testAverage [NeZero m] (v : Fin d → ZMod m) (g : ZMod m → ℝ) :=
  𝔼 z, 𝔼 h : Fin d → ZMod m, ∏ ω : Vertex d, cutAt v g ω (cubePoint z h ω)

open Classical in
/-- Average over pairs of grid indices, counting pairs not both short as zero. -/
@[expose] public noncomputable def restrictedAverage {p : ℕ} (m q : ℕ) [NeZero m]
    (F : (Fin d → ZMod p) → ℝ) : ℝ :=
  𝔼 a : Fin d → ZMod m, 𝔼 b : Fin d → ZMod m, if IsShort a ∧ IsShort b then
    F (fun i => (↑((b i).val * q) : ZMod p) - ↑((a i).val * q)) else 0

private lemma forall_allowed_iff (v h : Fin d → ZMod m) (z : ZMod m) :
    (∀ ω : Vertex d, Allowed v ω (cubePoint z h ω)) ↔
    IsMiddle z ∧ IsShort (fun i => z + v i) ∧ IsShort (fun i => z + v i + h i) := by
  have hz : cubePoint z h (fun _ => false) = z := by simp [cubePoint]
  have hi (i : Fin d) : cubePoint z h (axisVertex i) = z + h i := by simp [cubePoint, axisVertex]
  constructor
  · intro hh
    have he := (hh (fun _ => false)).1 rfl
    rw [hz] at he
    refine ⟨he.1, he.2, fun i => ?_⟩
    have ht := (hh (axisVertex i)).2 i rfl
    rwa [hi, add_right_comm] at ht
  · rintro ⟨h1, h2, h3⟩ ω
    constructor
    · rintro rfl
      rw [hz]; exact ⟨h1, h2⟩
    · rintro i rfl
      rw [hi, add_right_comm]; exact h3 i

private lemma testAverage_le [NeZero m] (hd : 2 ≤ d) (v : Fin d → ZMod m) {g : ZMod m → ℝ}
    (hg : ∀ y, |g y| ≤ 1) : testAverage v g ≤ U d g := by
  let top : Vertex d := fun _ => true
  have htop (y : ZMod m) : cutAt v g top y = g y := by
    have hgate : Allowed v top y := by
      constructor
      · intro h
        have he := congrFun h (⟨0, by omega⟩ : Fin d)
        contradiction
      · intro i h
        obtain ⟨j, hj⟩ : ∃ j : Fin d, j ≠ i := by
          by_cases h0 : i.val = 0
          · exact ⟨⟨1, by omega⟩, fun hh => by have := congrArg Fin.val hh; simp [h0] at this⟩
          · exact ⟨⟨0, by omega⟩, fun hh => h0 (congrArg Fin.val hh.symm)⟩
        have he := congrFun h j
        simp [top, axisVertex, hj] at he
    simp [cutAt, hgate]
  let F (ω : Vertex d) := fun y => (cutAt v g ω y : ℂ)
  have h1 : ((testAverage v g : ℝ) : ℂ) = gowersInner d F := by
    simp [testAverage, gowersInner, F, cubePoint, Complex.ofReal_expect, Complex.ofReal_prod]
  have h2 (ω : Vertex d) : gowersNorm d (F ω) ≤ 1 := by
    apply uNorm_le_one (f := cutAt v g ω)
    intro y
    unfold cutAt; split
    · exact hg y
    · norm_num
  have ht : gowersNorm d (F top) = U d g := by simp only [F, htop, U]
  have hh := norm_gowersInner_le d F
  rw [← h1, Complex.norm_real, Real.norm_eq_abs, ← mul_prod_erase _ _ (mem_univ top), ht] at hh
  apply (le_abs_self _).trans (hh.trans _)
  apply mul_le_of_le_one_right (gowersNorm_nonneg _ _)
  simpa using prod_le_prod₀ (s := univ.erase top) (fun ω _ => gowersNorm_nonneg d (F ω))
    (fun ω _ => h2 ω)

private lemma short_sum {a : Fin d → ZMod m} (ha : IsShort a) (ω : Vertex d) :
    (∑ i, if ω i then (a i).val else 0) ≤ m / 4 := by
  by_cases hd : d = 0
  · subst d; simp
  apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero hd)
  rw [mul_sum]
  calc
    _ ≤ ∑ _i : Fin d, m / 4 := sum_le_sum fun i _ => by split <;> simp [ha i]
    _ = _ := by simp

private lemma no_wrap [NeZero m] {a b : Fin d → ZMod m} {z : ZMod m} (hz : IsMiddle z)
    (ha : IsShort a) (hb : IsShort b) (ω : Vertex d) :
    (cubePoint z (b - a) ω).val + (∑ i, if ω i then (a i).val else 0) =
      z.val + (∑ i, if ω i then (b i).val else 0) := by
  let A := ∑ i, if ω i then (a i).val else 0
  let B := ∑ i, if ω i then (b i).val else 0
  have hA : A ≤ m / 4 := short_sum ha ω
  have hB : B ≤ m / 4 := short_sum hb ω
  unfold IsMiddle at hz
  have h1 : A ≤ z.val + B := by omega
  have h2 : z.val + B - A < m := by omega
  have he : cubePoint z (b - a) ω = (↑(z.val + B - A) : ZMod m) := by
    rw [Nat.cast_sub h1, Nat.cast_add, ZMod.natCast_zmod_val, cubePoint, add_sub_assoc]
    simp only [A, B, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero, ZMod.natCast_zmod_val,
      ← sum_sub_distrib, Pi.sub_apply]
    congr 1
    apply sum_congr rfl
    intro i _; split <;> simp
  rw [he, ZMod.val_natCast_of_lt h2]
  exact Nat.sub_add_cancel h1

private lemma sample_pt [NeZero m] {a b : Fin d → ZMod m} {z : ZMod m} (x : ZMod p) (q : ℕ)
    (hz : IsMiddle z) (ha : IsShort a) (hb : IsShort b) (ω : Vertex d) :
    x + (↑((cubePoint z (b - a) ω).val * q) : ZMod p) = cubePoint (x + (↑(z.val * q) : ZMod p))
      (fun i => (↑((b i).val * q) : ZMod p) - ↑((a i).val * q)) ω := by
  have hh := congrArg (fun n : ℕ => (↑(n * q) : ZMod p)) (no_wrap hz ha hb ω)
  simp only [add_mul, sum_mul, Nat.cast_sum, Nat.cast_add, ite_mul, zero_mul, Nat.cast_ite,
    Nat.cast_zero] at hh
  conv_rhs => rw [cubePoint, add_assoc]
  congr 1
  rw [← eq_sub_iff_add_eq] at hh
  rw [hh, add_sub_assoc, ← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  split <;> simp

open Classical in
private lemma expect_testAverage [NeZero m] [NeZero p] (q : ℕ) (f : ZMod p → ℝ) :
    (𝔼 v : Fin d → ZMod m, 𝔼 x, testAverage v (sample m q f x)) =
    (𝔼 z : ZMod m, if IsMiddle z then restrictedAverage m q (cubeAverage f (d := d)) else 0) := by
  let φ (z : ZMod m) (v h : Fin d → ZMod m) (x : ZMod p) :=
    ∏ ω : Vertex d, cutAt v (sample m q f x) ω (cubePoint z h ω)
  have perm : (𝔼 v : Fin d → ZMod m, 𝔼 x, testAverage v (sample m q f x)) =
      𝔼 z, 𝔼 v, 𝔼 h, 𝔼 x, φ z v h x := by
    unfold testAverage
    rw [expect_comm (f := fun z v => 𝔼 h, 𝔼 x, φ z v h x)]
    apply expect_congr rfl
    intro v _
    rw [expect_comm]
    exact expect_congr rfl fun z _ => expect_comm _ _ _
  rw [perm]
  refine expect_congr rfl fun z _ => ?_
  by_cases hz : IsMiddle z
  · rw [ite_eq_left hz]
    unfold restrictedAverage
    apply Fintype.expect_equiv (Equiv.addLeft (fun _ : Fin d => z))
    intro v
    let a : Fin d → ZMod m := fun i => z + v i
    apply Fintype.expect_equiv (Equiv.addLeft a)
    intro h
    let b := a + h
    change (𝔼 x, φ z v h x) = if IsShort a ∧ IsShort b then
      cubeAverage f (fun i => (↑((b i).val * q) : ZMod p) - ↑((a i).val * q)) else 0
    by_cases hs : IsShort a ∧ IsShort b
    · rw [ite_eq_left hs]
      have hg := (forall_allowed_iff v h z).mpr ⟨hz, hs.1, hs.2⟩
      unfold cubeAverage
      apply Fintype.expect_equiv (Equiv.addRight (↑(z.val * q) : ZMod p))
      intro x
      refine prod_congr rfl fun ω _ => ?_
      unfold cutAt
      rw [ite_eq_left (hg ω), sample]
      have he := sample_pt x q hz hs.1 hs.2 ω
      rw [show b - a = h from add_sub_cancel_left _ _] at he
      rw [he]; rfl
    · rw [ite_eq_right hs]
      have hn : ¬ ∀ ω : Vertex d, Allowed v ω (cubePoint z h ω) :=
        fun hh => hs ((forall_allowed_iff v h z).mp hh).2
      obtain ⟨ω, hω⟩ := not_forall.mp hn
      have he (x : ZMod p) : φ z v h x = 0 := prod_eq_zero (mem_univ ω) (by simp [cutAt, hω])
      simp [he]
  · have he (v h : Fin d → ZMod m) (x : ZMod p) : φ z v h x = 0 := by
      have hn : ¬ ∀ ω : Vertex d, Allowed v ω (cubePoint z h ω) :=
        fun hh => hz ((forall_allowed_iff v h z).mp hh).1
      obtain ⟨ω, hω⟩ := not_forall.mp hn
      exact prod_eq_zero (mem_univ ω) (by simp [cutAt, hω])
    simp [he, hz]

open Classical in
private lemma expect_isMiddle [NeZero m] (hm : 8 ≤ m) (a : ℝ) (ha : 0 ≤ a) :
    a / 4 ≤ 𝔼 z : ZMod m, if IsMiddle z then a else 0 := by
  let S := univ.filter (fun z : ZMod m => IsMiddle z)
  have hs : m ≤ 4 * S.card := by
    have he : (Ico (m / 4) (3 * (m / 4))).card ≤ S.card := by
      apply card_le_card_of_injOn (fun n : ℕ => (n : ZMod m))
      · intro i hi
        have hi' := mem_Ico.mp hi
        exact mem_filter.mpr
          ⟨mem_univ _, by unfold IsMiddle; rw [ZMod.val_natCast_of_lt (by omega)]; exact hi'⟩
      · intro i hi j hj heq
        have := mem_Ico.mp hi
        have := mem_Ico.mp hj
        simpa [ZMod.val_natCast_of_lt (show i < m by omega),
          ZMod.val_natCast_of_lt (show j < m by omega)]
          using congrArg ZMod.val heq
    rw [Nat.card_Ico] at he
    omega
  rw [Fintype.expect_eq_sum_div_card, ZMod.card, ← sum_filter, sum_const, nsmul_eq_mul]
  change _ ≤ (S.card : ℝ) * a / m
  have hs' : (m : ℝ) ≤ 4 * S.card := by exact_mod_cast hs
  have hm0 : 0 < m := by omega
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < m)]
  nlinarith

private lemma cube_transfer [NeZero m] [NeZero p] (hd : 2 ≤ d) (hm : 8 ≤ m) (q : ℕ) {f : ZMod p → ℝ}
    (hf : ∀ x, |f x| ≤ 1) (hc : 0 ≤ restrictedAverage m q (cubeAverage f (d := d))) :
    restrictedAverage m q (cubeAverage f (d := d)) / 4 ≤ 𝔼 x, U d (sample m q f x) := by
  apply (expect_isMiddle hm _ hc).trans
  rw [← expect_testAverage]
  exact expect_le univ_nonempty fun v _ => expect_le_expect fun x _ => testAverage_le hd v fun y =>
    hf _

variable [Fintype G]

private lemma cube_cons (f : G → ℝ) (h : Fin d → G) (r : G) :
    cubeAverage f (d := d + 1) (Fin.cons r h) =
    𝔼 z, (∏ ω : Vertex d, f (cubePoint z h ω)) * (∏ ω : Vertex d, f (cubePoint (z + r) h ω)) := by
  refine expect_congr rfl fun z _ => ?_
  rw [← (Fin.consEquiv fun _ => Bool).prod_comp, Fintype.prod_prod_type, Fintype.prod_bool,
    mul_comm]
  change (∏ ω : Vertex d, f (cubePoint z (d := d + 1) (Fin.cons r h) (Fin.cons false ω))) *
    (∏ ω : Vertex d, f (cubePoint z (d := d + 1) (Fin.cons r h) (Fin.cons true ω))) = _
  congr 1
  · refine prod_congr rfl fun ω _ => ?_
    simp [cubePoint, Fin.sum_univ_succ]
  · refine prod_congr rfl fun ω _ => ?_
    simp [cubePoint, Fin.sum_univ_succ, add_assoc]

private lemma cube_variance (f : G → ℝ) (d : ℕ) :
    gowersNorm (d + 1) (fun z => (f z : ℂ)) ^ (2 ^ (d + 1) : ℕ) =
      𝔼 h : Fin d → G, cubeAverage f h ^ 2 := by
  have he : gowersPow (d + 1) (fun z => (f z : ℂ)) =
      ((𝔼 h : Fin (d + 1) → G, cubeAverage f h : ℝ) : ℂ) := by
    rw [gowersPow_eq_cubeAverage, expect_comm]
    simp [cubeAverage, cubePoint, Complex.ofReal_expect, Complex.ofReal_prod]
  have hev : (𝔼 h : Fin (d + 1) → G, cubeAverage f h) = 𝔼 h : Fin d → G, cubeAverage f h ^ 2 := by
    have heq : (𝔼 h : Fin (d + 1) → G, cubeAverage f h) =
        𝔼 r : G, 𝔼 h : Fin d → G, cubeAverage f (d := d + 1) (Fin.cons r h) := by
      rw [← expect_product', univ_product_univ]
      symm
      exact Fintype.expect_equiv (Fin.consEquiv fun _ => G) _ _ fun _ => rfl
    rw [heq, expect_comm]
    refine expect_congr rfl fun h _ => ?_
    let g (z : G) := ∏ ω : Vertex d, f (cubePoint z h ω)
    simp_rw [cube_cons]
    change (𝔼 r, 𝔼 z, g z * g (z + r)) = (𝔼 z, g z) ^ 2
    rw [expect_comm, sq, expect_mul]
    refine expect_congr rfl fun z _ => ?_
    rw [mul_expect]
    exact Fintype.expect_equiv (Equiv.addLeft z) _ _ (fun _ => rfl)
  rw [hev] at he
  rw [gowersNorm, he, Complex.norm_real, Real.norm_of_nonneg (expect_nonneg fun _ _ => sq_nonneg _),
     ← Real.rpow_mul_natCast (expect_nonneg fun _ _ => sq_nonneg _)]
  push_cast
  rw [one_div, inv_mul_cancel₀ (by positivity), Real.rpow_one]

private lemma cube_perm (f : G → ℝ) (h : Fin d → G) (σ : Equiv.Perm (Fin d)) :
    cubeAverage f (h ∘ σ) = cubeAverage f h := by
  refine expect_congr rfl fun z _ => ?_
  symm
  apply Fintype.prod_equiv (Equiv.arrowCongr σ.symm (Equiv.refl Bool))
  intro ω
  unfold cubePoint
  congr 2
  symm
  exact Fintype.sum_equiv σ _ _ (fun _ => rfl)

/-- A symmetric tensor with first sections given by autocorrelations of 1-bounded functions. -/
@[expose] public def IsCorrelationTensor (d : ℕ) (F : (Fin (d + 1) → G) → ℝ) : Prop :=
  (∀ (h : Fin (d + 1) → G) (σ : Equiv.Perm (Fin (d + 1))), F (h ∘ σ) = F h) ∧
  ∀ h : Fin d → G, ∃ g : G → ℝ, (∀ z, |g z| ≤ 1) ∧ ∀ r : G,
    F (Fin.cons r h) = 𝔼 z, g z * g (z + r)

private lemma cube_sections {f : G → ℝ} (hf : ∀ z, |f z| ≤ 1) (d : ℕ) :
    IsCorrelationTensor d (cubeAverage f) := by
  refine ⟨cube_perm f, fun h => ⟨_, ?_, cube_cons f h⟩⟩
  intro z
  rw [Finset.abs_prod]
  simpa using prod_le_prod₀ (s := univ) (fun ω _ => abs_nonneg (f (cubePoint z h ω)))
    (fun ω _ => hf (cubePoint z h ω))

/-- The restricted-average recurrence estimate with parameters `d,b,w`. -/
@[expose] public def TensorRecurrence (d b w : ℕ) : Prop :=
  ∀ (p m N : ℕ) [Fact p.Prime] [Fact m.Prime], 2 * N < p → p ≤ 4 * N → w ≤ m →
    m ^ (2 ^ w : ℕ) ≤ N → ∀ F : (Fin (d + 1) → ZMod p) → ℝ, IsCorrelationTensor d F →
    ((b : ℝ)⁻¹) ^ (2 ^ (d + 2) : ℕ) ≤ (𝔼 h, F h ^ 2) →
    ∃ q : ℕ, 0 < q ∧ m * q ≤ N ∧ 8 / (w : ℝ) ≤ restrictedAverage m q F

private lemma direction_of_recurrence {b w : ℕ} (hd : 1 ≤ d) (hw : 8 ≤ w)
    (h : TensorRecurrence d b w) :
    Direction (d + 2) b w := by
  intro p m N ip im hp hp' hm hn f hf hu
  have hv : ((b : ℝ)⁻¹) ^ (2 ^ (d + 2) : ℕ) ≤
      𝔼 h : Fin (d + 1) → ZMod p, cubeAverage f h ^ 2 := by
    rw [← cube_variance f (d + 1)]
    exact pow_le_pow_left₀ (by positivity) hu _
  obtain ⟨q, hq, hq', hgood⟩ := h p m N hp hp' hm hn _ (cube_sections hf d) hv
  refine ⟨q, hq, hq', le_trans ?_ (cube_transfer (d := d + 1) (by omega) (hw.trans hm) q hf
    ((by positivity : (0 : ℝ) ≤ 8 / w).trans hgood))⟩
  simp only [div_eq_mul_inv] at hgood ⊢
  linarith only [hgood]

private lemma eight_le_tower (k : ℕ) {b : ℕ} (hb : 2 ≤ b) : 8 ≤ tower (k + 6) b := by
  have := Nat.lt_two_pow_self (n := k + 6)
  have := Nat.lt_two_pow_self (n := 2 ^ (k + 6))
  exact le_trans (Nat.pow_le_pow_left hb 3) (Nat.pow_le_pow_right (by omega) (by omega))

-- Positive-degree tensor recurrence implies the local inverse bound for `k,b ≥ 2`.
public theorem localInverse_of_tensorRecurrence
    (h : ∀ d b : ℕ, 1 ≤ d → 2 ≤ b → TensorRecurrence d b (tower (d + 8) b)) (k b : ℕ)
    (hk : 2 ≤ k) (hb : 2 ≤ b) :
    LocalInverse k b (tower (k + 7) b) := by
  refine inverse_of_direction (fun k b hk hb => ?_) k b hk hb
  obtain ⟨d, rfl⟩ : ∃ d, k = d + 2 := ⟨k - 2, by omega⟩
  exact direction_of_recurrence (by omega) (eight_le_tower _ hb) (h d b (by omega) hb)

end

end MathlibExt.Combinatorics.Additive.SzemerediGowersBound.Internal
