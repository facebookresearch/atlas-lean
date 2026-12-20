/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.NumberTheory.Real.GoldenRatio
public import MathlibExt.Combinatorics.Words.RelativePositionBinaryWords
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Data.Bool.Count
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.List.GetD
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import MathlibExt.Combinatorics.Words.SubstitutionImageFrequency
import MathlibExt.Combinatorics.Words.LetterFrequencyEquivalences


/-!
# Relative position asymptotic to n and the golden ratio
For a primitive binary substitution and a fixed point containing both letters infinitely
often, the normalized relative position tends to one exactly when the golden vector is
a right eigenvector of the incidence matrix.
The square of the binary incidence matrix is strictly positive. Bounded gaps between
substitution boundaries preserve the normalized counts' upper and lower limits, which
coincide by uniqueness of the positive frequency fixed point. The frequency and position
theorems then identify the golden vector.
Source: Michael Coons, Christopher Ramsey and Nicolae Strungaru, *Relative Position
in Binary Substitutions*, Journal of Integer Sequences 28 (2025), Article 25.1.5
(arXiv:2410.12173), Lemma 41 (`jis-2025-25.1.5-lem-41`).
-/
namespace MetaMathlibExt
open Filter Topology
private theorem cut_limsup (A H : ℕ → ℕ) (hA : ∀ n, A n ≤ n)
    (hinc : ∀ k m, k ≤ m → A m ≤ A k + (m - k))
    (hH : StrictMono H) (hH₀ : H 0 = 0) (C : ℕ)
    (hstep : ∀ n, H (n + 1) ≤ H n + C) :
    limsup (fun n : ℕ => (A (H n) : ℝ) / H n) atTop =
      limsup (fun n : ℕ => (A n : ℝ) / n) atTop := by
  let x (n : ℕ) : ℝ := (A n : ℝ) / n
  have hx (n : ℕ) : 0 ≤ x n ∧ x n ≤ 1 := by
    refine ⟨by dsimp [x]; positivity, ?_⟩
    by_cases hn : n = 0
    · simp [x, hn]
    · exact (div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))).mpr
        (Nat.cast_le.mpr (hA n))
  have hb : atTop.IsBoundedUnder (· ≤ ·) x := ⟨1, by
    change ∀ᶠ n : ℕ in atTop, x n ≤ 1
    exact .of_forall fun n => (hx n).2⟩
  have hl : atTop.IsBoundedUnder (· ≥ ·) x := ⟨0, by
    change ∀ᶠ n : ℕ in atTop, 0 ≤ x n
    exact .of_forall fun n => (hx n).1⟩
  have hbH : atTop.IsBoundedUnder (· ≤ ·) (x ∘ H) :=
    ⟨1, by
      change ∀ᶠ n : ℕ in atTop, x (H n) ≤ 1
      exact .of_forall fun n => (hx (H n)).2⟩
  have htH : Tendsto H atTop atTop :=
    tendsto_atTop.2 fun n => eventually_atTop.2 ⟨n, fun m hm => hm.trans (hH.id_le m)⟩
  change limsup (x ∘ H) atTop = limsup x atTop
  refine le_antisymm (htH.limsup_comp_le_limsup ?_ hb) ?_
  · exact (show (map H atTop).IsBoundedUnder (· ≥ ·) x from
      ⟨0, by
        change ∀ᶠ n : ℕ in atTop, 0 ≤ x (H n)
        exact .of_forall fun n => (hx (H n)).1⟩).isCoboundedUnder_le
  let j (m : ℕ) := Nat.findGreatest (fun n => H n ≤ m) m
  have hc (m : ℕ) : H (j m) ≤ m ∧ m ≤ H (j m) + C := by
    have hleft : H (j m) ≤ m := Nat.findGreatest_spec (P := fun n => H n ≤ m)
      (Nat.zero_le m)
      (by rw [hH₀]; exact Nat.zero_le m)
    have hright : m < H (j m + 1) := by
      by_contra! h
      exact Nat.findGreatest_is_greatest (Nat.lt_succ_self (j m))
        ((hH.id_le (j m + 1)).trans h) h
    exact ⟨hleft, hright.le.trans (hstep (j m))⟩
  have htj : Tendsto j atTop atTop := by
    refine tendsto_atTop.2 fun n => eventually_atTop.2 ⟨H n, fun m hm => ?_⟩
    exact Nat.le_findGreatest ((hH.id_le n).trans hm) hm
  have hbnd : ∀ᶠ m : ℕ in atTop, x m ≤ x (H (j m)) + (C : ℝ) / m := by
    filter_upwards [htj.eventually (eventually_ge_atTop 1)] with m hm
    have hk : 0 < H (j m) := by
      have := hH (show 0 < j m by omega)
      omega
    have hmpos : 0 < m := hk.trans_le (hc m).1
    have hnum : A m ≤ A (H (j m)) + C := by
      have := hinc (H (j m)) m (hc m).1
      have := (hc m).2
      omega
    calc x m
      _ ≤ ((A (H (j m)) : ℝ) + C) / m :=
        div_le_div_of_nonneg_right (by exact_mod_cast hnum) (Nat.cast_nonneg _)
      _ = (A (H (j m)) : ℝ) / m + (C : ℝ) / m := add_div _ _ _
      _ ≤ x (H (j m)) + (C : ℝ) / m :=
        add_le_add (div_le_div_of_nonneg_left (Nat.cast_nonneg _)
          (Nat.cast_pos.mpr hk) (Nat.cast_le.mpr (hc m).1)) le_rfl
  apply (limsup_le_iff hl.isCoboundedUnder_le hb).2
  intro y hy
  let e : ℝ := (y - limsup (x ∘ H) atTop) / 2
  have he : 0 < e := by dsimp [e]; linarith
  have hupper := htj.eventually
    (eventually_lt_add_pos_of_limsup_le hbH le_rfl he)
  have herr := (tendsto_const_div_atTop_nhds_zero_nat (C : ℝ)).eventually
    (eventually_lt_nhds he)
  filter_upwards [hbnd, hupper, herr] with m h₁ h₂ h₃
  change x (H (j m)) < limsup (x ∘ H) atTop + e at h₂
  dsimp only [e] at h₂ h₃
  linarith

private theorem positive_matrix_frequency (A B H : ℕ → ℕ)
    (hsum : ∀ n, A n + B n = n)
    (hincA : ∀ k m, k ≤ m → A m ≤ A k + (m - k))
    (hincB : ∀ k m, k ≤ m → B m ≤ B k + (m - k))
    (hH : StrictMono H) (hH₀ : H 0 = 0) (K : ℕ)
    (hstep : ∀ n, H (n + 1) ≤ H n + K)
    (a b c d : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hdet : 0 ≤ (a : ℝ) * d - b * c)
    (himageA : ∀ n, A (H n) = a * A n + b * B n)
    (himageB : ∀ n, B (H n) = c * A n + d * B n) :
    ∃ f : ℝ, 0 < f ∧ f < 1 ∧
      Tendsto (fun n : ℕ => (A n : ℝ) / n) atTop (𝓝 f) := by
  let x (n : ℕ) : ℝ := (A n : ℝ) / n
  have hA (n : ℕ) : A n ≤ n := by have := hsum n; omega
  have hB (n : ℕ) : B n ≤ n := by have := hsum n; omega
  have hx (n : ℕ) : 0 ≤ x n ∧ x n ≤ 1 := by
    refine ⟨by dsimp [x]; positivity, ?_⟩
    by_cases hn : n = 0
    · simp [x, hn]
    · exact (div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))).mpr
        (Nat.cast_le.mpr (hA n))
  have xub : atTop.IsBoundedUnder (· ≤ ·) x := ⟨1, by
    change ∀ᶠ n : ℕ in atTop, x n ≤ 1
    exact .of_forall fun n => (hx n).2⟩
  have xlb : atTop.IsBoundedUnder (· ≥ ·) x := ⟨0, by
    change ∀ᶠ n : ℕ in atTop, 0 ≤ x n
    exact .of_forall fun n => (hx n).1⟩
  have xHub : atTop.IsBoundedUnder (· ≤ ·) (x ∘ H) := ⟨1, by
    change ∀ᶠ n : ℕ in atTop, x (H n) ≤ 1
    exact .of_forall fun n => (hx (H n)).2⟩
  have xHlb : atTop.IsBoundedUnder (· ≥ ·) (x ∘ H) := ⟨0, by
    change ∀ᶠ n : ℕ in atTop, 0 ≤ x (H n)
    exact .of_forall fun n => (hx (H n)).1⟩
  have har : 0 < (a : ℝ) := Nat.cast_pos.mpr ha
  have hbr : 0 < (b : ℝ) := Nat.cast_pos.mpr hb
  have hcr : 0 < (c : ℝ) := Nat.cast_pos.mpr hc
  have hdr : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  let T (z : ℝ) := max 0 (min 1 z)
  have hT (z : ℝ) : 0 ≤ T z ∧ T z ≤ 1 := by
    dsimp [T]
    exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hTeq (z : ℝ) (hz : 0 ≤ z ∧ z ≤ 1) : T z = z := by
    simp only [T, min_eq_right hz.2, max_eq_right hz.1]
  have hconv (u v : ℝ) (hu : 0 < u) (hv : 0 < v) (z : ℝ)
      (hz : 0 ≤ z ∧ z ≤ 1) : 0 < u * z + v * (1 - z) := by
    by_cases hz₀ : z = 0
    · simp [hz₀, hv]
    · have := mul_pos hu (lt_of_le_of_ne hz.1 (Ne.symm hz₀))
      have := mul_nonneg hv.le (sub_nonneg.mpr hz.2)
      linarith
  let D (z : ℝ) := ((a : ℝ) + c) * z + ((b : ℝ) + d) * (1 - z)
  let F (z : ℝ) := ((a : ℝ) * T z + b * (1 - T z)) / D (T z)
  have hD (z : ℝ) (hz : 0 ≤ z ∧ z ≤ 1) : 0 < D z :=
    hconv _ _ (by linarith) (by linarith) z hz
  have hTc : Continuous T := continuous_const.max (continuous_const.min continuous_id)
  have hFc : Continuous F := by
    exact ((continuous_const.mul hTc).add
      (continuous_const.mul (continuous_const.sub hTc))).div
      ((continuous_const.mul hTc).add
        (continuous_const.mul (continuous_const.sub hTc))) (fun z => (hD _ (hT z)).ne')
  have hFm : Monotone F := by
    intro z t hzt
    have htt : T z ≤ T t := max_le_max le_rfl (min_le_min le_rfl hzt)
    dsimp only [F]
    apply (div_le_div_iff₀ (hD _ (hT z)) (hD _ (hT t))).2
    dsimp only [D]
    nlinarith [mul_nonneg hdet (sub_nonneg.mpr htt)]
  have hcut : ∀ᶠ n : ℕ in atTop, F (x n) = x (H n) := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hn₀ : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
    have hHn : (H n : ℝ) ≠ 0 := by
      exact (Nat.cast_pos.mpr (hn.trans_le (hH.id_le n))).ne'
    have hbn : 1 - x n = (B n : ℝ) / n := by
      have hs : (A n : ℝ) + B n = n := by exact_mod_cast hsum n
      dsimp [x]
      field_simp
      linarith
    dsimp only [F]
    rw [hTeq _ (hx n), hbn]
    have hnum : (a : ℝ) * x n + b * ((B n : ℝ) / n) = (A (H n) : ℝ) / n := by
      rw [himageA]
      dsimp [x]
      push_cast
      ring
    have hden : D (x n) = (H n : ℝ) / n := by
      have hs := hsum (H n)
      rw [himageA, himageB] at hs
      dsimp [D]
      rw [hbn]
      dsimp [x]
      rw [← hs]
      push_cast
      ring
    rw [hnum, hden, div_div_div_cancel_right₀ hn₀]
  have hUs : limsup (x ∘ H) atTop = limsup x atTop :=
    cut_limsup A H hA hincA hH hH₀ K hstep
  have hLs : liminf (x ∘ H) atTop = liminf x atTop := by
    have hBs := cut_limsup B H hB hincB hH hH₀ K hstep
    have hbfull : ∀ᶠ n : ℕ in atTop, (B n : ℝ) / n = 1 - x n := by
      filter_upwards [eventually_ne_atTop (0 : ℕ)] with n hn
      dsimp [x]
      have hs : (A n : ℝ) + B n = n := by exact_mod_cast hsum n
      field_simp
      linarith
    have htH : Tendsto H atTop atTop :=
      tendsto_atTop.2 fun n => eventually_atTop.2 ⟨n, fun m hm => hm.trans (hH.id_le m)⟩
    have hcomp : ∀ᶠ n : ℕ in atTop, (B (H n) : ℝ) / H n = 1 - x (H n) :=
      htH.eventually hbfull
    have h₁ : limsup (fun n : ℕ => (B (H n) : ℝ) / H n) atTop =
        limsup (fun n => 1 - x (H n)) atTop := limsup_congr hcomp
    have h₂ : limsup (fun n : ℕ => (B n : ℝ) / n) atTop =
        limsup (fun n => 1 - x n) atTop := limsup_congr hbfull
    rw [h₁, h₂] at hBs
    change limsup (fun n => 1 - (x ∘ H) n) atTop =
      limsup (fun n => 1 - x n) atTop at hBs
    rw [limsup_const_sub atTop (x ∘ H) 1 xHub.isCoboundedUnder_ge xHlb,
      limsup_const_sub atTop x 1 xub.isCoboundedUnder_ge xlb] at hBs
    linarith
  have hUf : F (limsup x atTop) = limsup x atTop := by
    rw [hFm.map_limsup_of_continuousAt x hFc.continuousAt xub xlb.isCoboundedUnder_le]
    have he : (F ∘ x) =ᶠ[atTop] (x ∘ H) := hcut
    exact (limsup_congr he).trans hUs
  have hLf : F (liminf x atTop) = liminf x atTop := by
    rw [hFm.map_liminf_of_continuousAt x hFc.continuousAt xub.isCoboundedUnder_ge xlb]
    have he : (F ∘ x) =ᶠ[atTop] (x ∘ H) := hcut
    exact (liminf_congr he).trans hLs
  have hL : 0 ≤ liminf x atTop ∧ liminf x atTop ≤ 1 := by
    exact ⟨le_liminf_of_le xub.isCoboundedUnder_ge (.of_forall fun n => (hx n).1),
      (liminf_le_limsup xub xlb).trans
        (limsup_le_of_le xlb.isCoboundedUnder_le (.of_forall fun n => (hx n).2))⟩
  have hU : 0 ≤ limsup x atTop ∧ limsup x atTop ≤ 1 :=
    ⟨hL.1.trans (liminf_le_limsup xub xlb),
      limsup_le_of_le xlb.isCoboundedUnder_le (.of_forall fun n => (hx n).2)⟩
  have hroot (z : ℝ) (hz : 0 ≤ z ∧ z ≤ 1) (hf : F z = z) :
      0 < z ∧ z < 1 ∧
        (c : ℝ) * (z / (1 - z)) ^ 2 + ((d : ℝ) - a) * (z / (1 - z)) - b = 0 := by
    have hf' : ((a : ℝ) * z + b * (1 - z)) / D z = z := by
      simpa only [F, hTeq z hz] using hf
    have hz₀ : 0 < z := by
      rw [← hf']
      exact div_pos (hconv _ _ har hbr z hz) (hD z hz)
    have hz₁ : z < 1 := by
      rw [← hf']
      apply (div_lt_one (hD z hz)).2
      have hrest := hconv _ _ hcr hdr z hz
      dsimp [D]
      nlinarith
    refine ⟨hz₀, hz₁, ?_⟩
    have he := (div_eq_iff (hD z hz).ne').mp hf'
    dsimp [D] at he
    field_simp
    nlinarith
  obtain ⟨hL₀, hL₁, hLpoly⟩ := hroot _ hL hLf
  obtain ⟨hU₀, hU₁, hUpoly⟩ := hroot _ hU hUf
  let r := liminf x atTop / (1 - liminf x atTop)
  let s := limsup x atTop / (1 - limsup x atTop)
  have hr : 0 < r := div_pos hL₀ (sub_pos.mpr hL₁)
  have hs : 0 < s := div_pos hU₀ (sub_pos.mpr hU₁)
  change (c : ℝ) * r ^ 2 + ((d : ℝ) - a) * r - b = 0 at hLpoly
  change (c : ℝ) * s ^ 2 + ((d : ℝ) - a) * s - b = 0 at hUpoly
  have hfactor : (r - s) * ((c : ℝ) * (r + s) + d - a) = 0 := by
    nlinarith [hLpoly, hUpoly]
  have hrs : r = s := by
    rcases mul_eq_zero.mp hfactor with h | h
    · linarith
    · have hp : 0 < (c : ℝ) * r * s + b := by positivity
      have hz : (c : ℝ) * r * s + b = 0 := by linear_combination r * h - hLpoly
      linarith
  have hLU : liminf x atTop = limsup x atTop := by
    dsimp [r, s] at hrs
    field_simp at hrs
    nlinarith
  exact ⟨limsup x atTop, hU₀, hU₁,
    tendsto_of_liminf_eq_limsup hLU rfl xub xlb⟩

private theorem primitive_cross_counts (ϱ : Bool → List Bool)
    (hprim : ∃ p, ∀ i j, 0 < ((!![(ϱ true).count true, (ϱ false).count true;
      (ϱ true).count false, (ϱ false).count false] :
      Matrix (Fin 2) (Fin 2) ℕ) ^ p) i j) :
    0 < (ϱ false).count true ∧ 0 < (ϱ true).count false := by
  let M : Matrix (Fin 2) (Fin 2) ℕ :=
    !![(ϱ true).count true, (ϱ false).count true;
      (ϱ true).count false, (ϱ false).count false]
  obtain ⟨p, hp⟩ := hprim
  constructor
  · by_contra! h
    have hz : M 0 1 = 0 := by simpa [M] using h
    have hpow (n : ℕ) : (M ^ n) 0 1 = 0 := by
      induction n with
      | zero => simp
      | succ n ih => simp [pow_succ, Matrix.mul_apply, Fin.sum_univ_two, hz, ih]
    have hpos := hp 0 1
    change 0 < (M ^ p) 0 1 at hpos
    rw [hpow] at hpos
    omega
  · by_contra! h
    have hz : M 1 0 = 0 := by simpa [M] using h
    have hpow (n : ℕ) : (M ^ n) 1 0 = 0 := by
      induction n with
      | zero => simp
      | succ n ih => simp [pow_succ, Matrix.mul_apply, Fin.sum_univ_two, hz, ih]
    have hpos := hp 1 0
    change 0 < (M ^ p) 1 0 at hpos
    rw [hpow] at hpos
    omega

private theorem primitive_diagonal_sum (ϱ : Bool → List Bool)
    (hprim : ∃ p, ∀ i j, 0 < ((!![(ϱ true).count true, (ϱ false).count true;
      (ϱ true).count false, (ϱ false).count false] :
      Matrix (Fin 2) (Fin 2) ℕ) ^ p) i j) :
    0 < (ϱ true).count true + (ϱ false).count false := by
  by_contra! h
  have ha : (ϱ true).count true = 0 := by omega
  have hd : (ϱ false).count false = 0 := by omega
  let M : Matrix (Fin 2) (Fin 2) ℕ :=
    !![(ϱ true).count true, (ϱ false).count true;
      (ϱ true).count false, (ϱ false).count false]
  have hM₀ : M 0 0 = 0 := ha
  have hM₁ : M 1 1 = 0 := hd
  have hpow (n : ℕ) : (M ^ n) 0 0 * (M ^ n) 0 1 = 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      simp only [pow_succ, Matrix.mul_apply, Fin.sum_univ_two, hM₀, hM₁,
        mul_zero, zero_add, add_zero]
      calc
        _ = ((M ^ n) 0 0 * (M ^ n) 0 1) * (M 0 1 * M 1 0) := by ring
        _ = 0 := by rw [ih]; simp
  obtain ⟨p, hp⟩ := hprim
  have hpos : 0 < (M ^ p) 0 0 * (M ^ p) 0 1 := Nat.mul_pos (hp 0 0) (hp 0 1)
  rw [hpow] at hpos
  omega

private theorem primitive_frequency (ϱ : Bool → List Bool)
    (hprim : ∃ p, ∀ i j, 0 < ((!![(ϱ true).count true, (ϱ false).count true;
      (ϱ true).count false, (ϱ false).count false] :
      Matrix (Fin 2) (Fin 2) ℕ) ^ p) i j)
    {w : ℕ → Bool} (hfix : IsSubstitutionImage ϱ w w) :
    ∃ f : ℝ, 0 < f ∧ f < 1 ∧
      Tendsto (fun n : ℕ => (letterCount w false n : ℝ) / n) atTop (𝓝 f) := by
  obtain ⟨hb, hc⟩ := primitive_cross_counts ϱ hprim
  have htrace := primitive_diagonal_sum ϱ hprim
  have hμ (b : Bool) : 0 < (ϱ b).length := by
    cases b
    · exact List.length_pos_iff_ne_nil.mpr fun h => by simp [h] at hb
    · exact List.length_pos_iff_ne_nil.mpr fun h => by simp [h] at hc
  let u (n : ℕ) := List.ofFn fun i : Fin n => w i
  let v (n : ℕ) := (u n).flatMap ϱ
  let ℓ (n : ℕ) := (v n).length
  let A (n : ℕ) := (u n).count true
  let B (n : ℕ) := (u n).count false
  have hsum (n : ℕ) : A n + B n = n := by
    simpa only [A, B, u, List.length_ofFn] using List.count_true_add_count_false (u n)
  have hustep (n : ℕ) : u (n + 1) = u n ++ [w n] := by
    simp only [u, List.ofFn_succ', Fin.val_castSucc, Fin.val_last, List.concat_eq_append]
  have hℓstep (n : ℕ) : ℓ (n + 1) = ℓ n + (ϱ (w n)).length := by
    simp only [ℓ, v, hustep, List.flatMap_append, List.flatMap_singleton, List.length_append]
  have hℓmono : StrictMono ℓ := by
    apply strictMono_nat_of_lt_succ
    intro n
    rw [hℓstep]
    exact Nat.lt_add_of_pos_right (hμ (w n))
  have hℓ₀ : ℓ 0 = 0 := by simp [ℓ, v, u]
  let K := max (ϱ true).length (ϱ false).length
  have hK (b : Bool) : (ϱ b).length ≤ K := by
    cases b
    · exact Nat.le_max_right _ _
    · exact Nat.le_max_left _ _
  have hℓle (n k : ℕ) : ℓ (n + k) ≤ ℓ n + k * K := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.add_succ, hℓstep, Nat.succ_mul]
      have := hK (w (n + k))
      omega
  have hinc (C : ℕ → ℕ) (hC : ∀ n, C (n + 1) ≤ C n + 1) :
      ∀ k m, k ≤ m → C m ≤ C k + (m - k) := by
    intro k m hkm
    induction m, hkm using Nat.le_induction with
    | base => simp
    | succ m hkm ih => have := hC m; omega
  have hincA : ∀ k m, k ≤ m → A m ≤ A k + (m - k) := by
    apply hinc
    intro n
    simp only [A, hustep, List.count_append]
    cases w n <;> simp
  have hincB : ∀ k m, k ≤ m → B m ≤ B k + (m - k) := by
    apply hinc
    intro n
    simp only [B, hustep, List.count_append]
    cases w n <;> simp
  have hv (n : ℕ) : u (ℓ n) = v n := by
    have h (i : Fin (ℓ n)) : w i = (v n)[i] :=
      (hfix.2 n i i.isLt).trans (List.getD_eq_getElem _ _ i.isLt)
    simp only [u, h]
    exact List.ofFn_getElem
  have hcount (α : Bool) (n : ℕ) :
      (u (ℓ n)).count α = (ϱ true).count α * A n + (ϱ false).count α * B n := by
    rw [hv]
    change ((u n).flatMap ϱ).count α = _
    rw [List.count_flatMap, Finset.sum_list_map_count]
    have he : ∑ b ∈ (u n).toFinset, (u n).count b • (ϱ b).count α =
        ∑ b : Bool, (u n).count b • (ϱ b).count α := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro b hb hb'
      have hnot : b ∉ u n := by simpa using hb'
      simp [List.count_eq_zero_of_not_mem hnot]
    simp only [Function.comp_apply]
    rw [he]
    simp [A, B, mul_comm]
  let a := (ϱ true).count true
  let b := (ϱ false).count true
  let c := (ϱ true).count false
  let d := (ϱ false).count false
  let a₂ := a * a + b * c
  let b₂ := a * b + b * d
  let c₂ := c * a + d * c
  let d₂ := c * b + d * d
  have hAimage (n : ℕ) : A (ℓ (ℓ n)) = a₂ * A n + b₂ * B n := by
    change (u (ℓ (ℓ n))).count true = _
    rw [hcount]
    change a * ((u (ℓ n)).count true) + b * ((u (ℓ n)).count false) = _
    rw [hcount, hcount]
    dsimp [a, b, c, d, a₂, b₂]
    ring
  have hBimage (n : ℕ) : B (ℓ (ℓ n)) = c₂ * A n + d₂ * B n := by
    change (u (ℓ (ℓ n))).count false = _
    rw [hcount]
    change c * ((u (ℓ n)).count true) + d * ((u (ℓ n)).count false) = _
    rw [hcount, hcount]
    dsimp [a, b, c, d, c₂, d₂]
    ring
  have ha₂ : 0 < a₂ := (Nat.mul_pos hb hc).trans_le (Nat.le_add_left _ _)
  have hd₂ : 0 < d₂ := (Nat.mul_pos hc hb).trans_le (Nat.le_add_right _ _)
  have hb₂ : 0 < b₂ := by
    have h : 0 < b * (a + d) := Nat.mul_pos hb htrace
    dsimp [b₂]
    nlinarith
  have hc₂ : 0 < c₂ := by
    have h : 0 < c * (a + d) := Nat.mul_pos hc htrace
    dsimp [c₂]
    nlinarith
  have hdet : 0 ≤ (a₂ : ℝ) * d₂ - b₂ * c₂ := by
    have he : (a₂ : ℝ) * d₂ - b₂ * c₂ = ((a : ℝ) * d - b * c) ^ 2 := by
      dsimp [a₂, b₂, c₂, d₂]
      push_cast
      ring
    rw [he]
    exact sq_nonneg _
  have hHstep (n : ℕ) : ℓ (ℓ (n + 1)) ≤ ℓ (ℓ n) + K * K := by
    have hstep : ℓ (n + 1) ≤ ℓ n + K := by rw [hℓstep]; exact Nat.add_le_add_left (hK _) _
    exact (hℓmono.monotone hstep).trans (hℓle (ℓ n) K)
  obtain ⟨f, hf₀, hf₁, hf⟩ := positive_matrix_frequency A B (ℓ ∘ ℓ) hsum hincA hincB
    (hℓmono.comp hℓmono) (by simp only [Function.comp_apply, hℓ₀]) (K * K) hHstep
    a₂ b₂ c₂ d₂ ha₂ hb₂ hc₂ hd₂ hdet hAimage hBimage
  have hBfreq : Tendsto (fun n : ℕ => (B n : ℝ) / n) atTop (𝓝 (1 - f)) := by
    apply (tendsto_const_nhds.sub hf).congr'
    filter_upwards [eventually_ne_atTop (0 : ℕ)] with n hn
    have hs : (A n : ℝ) + B n = n := by exact_mod_cast hsum n
    field_simp
    linarith
  refine ⟨1 - f, sub_pos.mpr hf₁, by linarith, ?_⟩
  simpa only [B, u, List.count_ofFn, letterCount, ← Nat.Iio_eq_range,
    ← Fin.map_valEmbedding_univ, Finset.filter_map, Finset.card_map,
    Function.comp_def, Fin.valEmbedding_apply] using hBfreq


private theorem golden_slope_iff {d : ℝ} (hd₀ : 0 < d) (hd₁ : d < 1) :
    1 / d - 1 / (1 - d) = 1 ↔ (1 - d) / d = Real.goldenRatio := by
  have hd : d ≠ 0 := hd₀.ne'
  have hf : 1 - d ≠ 0 := (sub_pos.mpr hd₁).ne'
  have hφ := Real.goldenRatio_sq
  constructor
  · intro h
    have ht : 0 < (1 - d) / d := div_pos (sub_pos.mpr hd₁) hd₀
    have he : ((1 - d) / d) ^ 2 = (1 - d) / d + 1 := by
      field_simp at h ⊢
      nlinarith
    have hp : ((1 - d) / d - Real.goldenRatio) *
        ((1 - d) / d + Real.goldenRatio - 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp hp with hzero | hzero
    · linarith
    · have := Real.one_lt_goldenRatio
      linarith
  · intro h
    have he : 1 - d = Real.goldenRatio * d := (div_eq_iff hd).mp h
    field_simp
    nlinarith [sq_nonneg d]

open Filter Topology in
/-- **Relative position asymptotic to $n$ and the golden ratio.** Let $\varrho$ be a substitution
on the letters $a, b$ with substitution matrix $M$, where $M_{11} = |\varrho(a)|_a$,
$M_{12} = |\varrho(b)|_a$, $M_{21} = |\varrho(a)|_b$ and $M_{22} = |\varrho(b)|_b$ ($|v|_x$ is
the number of letters $x$ in $v$), and suppose $\varrho$ is primitive (some power of $M$ has all
entries positive). Let $w$ be a one-sided fixed point of $\varrho$ (so $\varrho(w) = w$) in which
both letters occur infinitely often, let $p_a(n)$ and $p_b(n)$ be the positions of the $n$-th $a$
and the $n$-th $b$ in $w$, and let $r(n) = p_b(n) - p_a(n)$. Then $r(n)/n \to 1$ as
$n \to \infty$ if and only if $(\varphi, 1)^T$ is an eigenvector of $M$, where
$\varphi = (1 + \sqrt 5)/2$ is the golden ratio.

Since $(\varphi, 1)^T$ is positive, this is the same as being a right Perron–Frobenius
eigenvector of $M$.

Source: Michael Coons, Christopher Ramsey and Nicolae Strungaru, *Relative Position in
Binary Substitutions*, Journal of Integer Sequences 28 (2025), Article 25.1.5, Lemma 41
(`jis-2025-25.1.5-lem-41`). -/
public theorem primitive_relativePosition_div_tendsto_one_iff (ϱ : Bool → List Bool)
    (hprim : ∃ p, ∀ i j, 0 < ((!![(ϱ true).count true, (ϱ false).count true; (ϱ true).count false,
        (ϱ false).count false] : Matrix (Fin 2) (Fin 2) ℕ) ^ p) i j)
    {w : ℕ → Bool} (hw : BothLettersInfinite w) (hfix : IsSubstitutionImage ϱ w w) :
    Tendsto (fun n : ℕ => (relativePosition w n : ℝ) / n) atTop (𝓝 1) ↔
      ∃ c : ℝ, ((!![(ϱ true).count true, (ϱ false).count true; (ϱ true).count false,
          (ϱ false).count false] : Matrix (Fin 2) (Fin 2) ℕ).map (Nat.cast : ℕ → ℝ)).mulVec
          ![Real.goldenRatio, 1] = c • ![Real.goldenRatio, 1]
    := by
  obtain ⟨d, hd₀, hd₁, hfreq⟩ := primitive_frequency ϱ hprim hfix
  obtain ⟨hb, hc⟩ := primitive_cross_counts ϱ hprim
  have hμa : ϱ true ≠ [] := by
    intro h
    simp [h] at hc
  have hμb : ϱ false ≠ [] := by
    intro h
    simp [h] at hb
  have hab : true ∈ ϱ true ++ ϱ false ∧ false ∈ ϱ true ++ ϱ false := by
    exact ⟨List.mem_append_right _ (List.count_pos_iff.mp hb),
      List.mem_append_left _ (List.count_pos_iff.mp hc)⟩
  have hfa := ((letter_frequency_tfae hw hd₀ hd₁).out 1 2).mp hfreq
  let L : ℝ := (ϱ true).length * (1 - d) + (ϱ false).length * d
  have hL : 0 < L := by
    have ha : 0 < ((ϱ true).length : ℝ) :=
      Nat.cast_pos.mpr (List.length_pos_iff_ne_nil.mpr hμa)
    have hb' : 0 < ((ϱ false).length : ℝ) :=
      Nat.cast_pos.mpr (List.length_pos_iff_ne_nil.mpr hμb)
    dsimp [L]
    positivity
  have htrans := frequency_substitution_image ϱ hμa hμb hab hw hfix hfa
  simp only [sub_sub_cancel] at htrans
  have haeq : ((ϱ true).count true : ℝ) * (1 - d) +
      (ϱ false).count true * d = L * (1 - d) := by
    have h := tendsto_nhds_unique htrans.1 hfa
    change (_ / L) = 1 - d at h
    exact (div_eq_iff hL.ne').mp h |>.trans (mul_comm _ _)
  have hbeq : ((ϱ true).count false : ℝ) * (1 - d) +
      (ϱ false).count false * d = L * d := by
    have h := tendsto_nhds_unique htrans.2 hfreq
    change (_ / L) = d at h
    exact (div_eq_iff hL.ne').mp h |>.trans (mul_comm _ _)
  have hrel := tendsto_relativePosition_div_of_frequency hd₀ hd₁ hfreq
  have hlimit : Tendsto (fun n : ℕ => (relativePosition w n : ℝ) / n) atTop (𝓝 1) ↔
      1 / d - 1 / (1 - d) = 1 := by
    constructor
    · exact fun h => tendsto_nhds_unique hrel h
    · intro h
      simpa only [h] using hrel
  rw [hlimit, golden_slope_iff hd₀ hd₁]
  constructor
  · intro h
    refine ⟨L, ?_⟩
    have hf : 1 - d = Real.goldenRatio * d := (div_eq_iff hd₀.ne').mp h
    have ha' : ((ϱ true).count true : ℝ) * Real.goldenRatio +
        (ϱ false).count true = L * Real.goldenRatio := by
      apply (mul_right_cancel₀ hd₀.ne')
      nlinarith [haeq]
    have hb' : ((ϱ true).count false : ℝ) * Real.goldenRatio +
        (ϱ false).count false = L := by
      apply (mul_right_cancel₀ hd₀.ne')
      nlinarith [hbeq]
    ext i
    fin_cases i
    · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply,
        Matrix.of_apply, Pi.smul_apply, smul_eq_mul] using ha'
    · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply,
        Matrix.of_apply, Pi.smul_apply, smul_eq_mul] using hb'
  · rintro ⟨k, hk⟩
    have hk₀ : ((ϱ true).count true : ℝ) * Real.goldenRatio +
        (ϱ false).count true = k * Real.goldenRatio := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply,
        Matrix.of_apply, Pi.smul_apply, smul_eq_mul] using congrFun hk 0
    have hk₁ : ((ϱ true).count false : ℝ) * Real.goldenRatio +
        (ϱ false).count false = k := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply,
        Matrix.of_apply, Pi.smul_apply, smul_eq_mul] using congrFun hk 1
    let t : ℝ := (1 - d) / d
    have ht : 0 < t := div_pos (sub_pos.mpr hd₁) hd₀
    have htd : t * d = 1 - d := div_mul_cancel₀ _ hd₀.ne'
    have hC : 0 < ((ϱ true).count false : ℝ) := Nat.cast_pos.mpr hc
    have hB : 0 < ((ϱ false).count true : ℝ) := Nat.cast_pos.mpr hb
    have htpoly : ((ϱ true).count false : ℝ) * t ^ 2 +
        ((ϱ false).count false - (ϱ true).count true : ℝ) * t -
        (ϱ false).count true = 0 := by
      have ha' : ((ϱ true).count true : ℝ) * t + (ϱ false).count true = L * t := by
        apply (mul_right_cancel₀ hd₀.ne')
        nlinarith [haeq]
      have hb' : ((ϱ true).count false : ℝ) * t + (ϱ false).count false = L := by
        apply (mul_right_cancel₀ hd₀.ne')
        nlinarith [hbeq]
      nlinarith
    have hφpoly : ((ϱ true).count false : ℝ) * Real.goldenRatio ^ 2 +
        ((ϱ false).count false - (ϱ true).count true : ℝ) * Real.goldenRatio -
        (ϱ false).count true = 0 := by
      linear_combination Real.goldenRatio * hk₁ - hk₀
    have hfactor : (t - Real.goldenRatio) *
        (((ϱ true).count false : ℝ) * (t + Real.goldenRatio) +
          (ϱ false).count false - (ϱ true).count true) = 0 := by
      nlinarith [htpoly, hφpoly]
    rcases mul_eq_zero.mp hfactor with h | h
    · dsimp [t] at h
      linarith
    · have hpos : 0 < ((ϱ true).count false : ℝ) * t * Real.goldenRatio +
          (ϱ false).count true := by positivity
      have hz : ((ϱ true).count false : ℝ) * t * Real.goldenRatio +
          (ϱ false).count true = 0 := by linear_combination t * h - htpoly
      linarith

end MetaMathlibExt
