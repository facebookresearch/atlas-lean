/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.Fourier.ZMod
import MathlibExt.InformationTheory.PolynomialJetSampling
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import MathlibExt.NumberTheory.ModularSquareRootCounts
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
public import MathlibExt.NumberTheory.ModularInverseProductMean
public import MathlibExt.NumberTheory.ModularInverseProductMeanCoprimeSumMulAdditiveCharacter
public import MathlibExt.NumberTheory.ReciprocalRootDistanceSum
public import MathlibExt.NumberTheory.ModularInverseProductMeanWeightedRootDistance
public import MathlibExt.NumberTheory.DivisorGCDSum
public import MathlibExt.NumberTheory.ModularProductEstimate
public import MathlibExt.NumberTheory.ModularInverseProductMeanModularProductSumOddEstimate

/-!
# The two-factor modular product sum

`MetaMathlibExt.modularProductSum_two_explicit_estimate` bounds the error in the two-factor
modular product sum for a modulus at least two and a residue coprime to the modulus.
Fourier inversion reduces the estimate to Kloosterman sums. For primes we bound trace
fibers over finite fields and descend through quadratic extensions. For higher prime powers
we average over shifts and count the contributing square roots. The Chinese remainder
theorem combines the local bounds.

## Reference

O. Bordellès and L. Tóth, *Mean Values of the Product of an Integer and Its Modular
Inverse*, INTEGERS 24 (2024), Article A33, Theorem 3.
-/

namespace MetaMathlibExt

open Complex Finset

variable {n : ℕ} [NeZero n]

private lemma pairSum (hn : 2 ≤ n) {m : ℕ} (hm : m.Coprime n) :
    (modularProductSum 2 n m : ℂ) =
      ∑ u : (ZMod n)ˣ, ((u : ZMod n).val : ℂ) *
        ((↑(u⁻¹ * ZMod.unitOfCoprime m hm) : ZMod n).val : ℂ) := by
  let instLocalAuto1 : Fact (1 < n) := ⟨hn⟩
  let r := ZMod.unitOfCoprime m hm
  let F (u : (ZMod n)ˣ) : Fin 2 → ℕ :=
    ![(u : ZMod n).val, (↑(u⁻¹ * r) : ZMod n).val]
  unfold modularProductSum
  rw [Nat.cast_sum]
  symm
  refine sum_bij (fun u _ ↦ F u) ?_ ?_ ?_ ?_
  · intro u _
    have h (v : (ZMod n)ˣ) : (v : ZMod n).val ∈ Icc 1 n :=
      mem_Icc.mpr ⟨ZMod.val_pos.mpr v.ne_zero, (ZMod.val_lt _).le⟩
    refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr ?_, ?_, ?_⟩
    · intro j
      fin_cases j
      · exact h u
      · exact h (u⁻¹ * r)
    · intro j
      fin_cases j
      · exact ZMod.val_coe_unit_coprime u
      · exact ZMod.val_coe_unit_coprime (u⁻¹ * r)
    · rw [← ZMod.natCast_eq_natCast_iff, Fin.prod_univ_two]
      simp [F, ← Units.val_mul, r]
  · intro u _ v _ huv
    apply Units.ext
    simpa [F] using congrArg (fun a : Fin 2 → ℕ => (a 0 : ZMod n)) huv
  · intro a ha
    obtain ⟨ha, hc, hp⟩ := mem_filter.mp ha
    have hv (i : Fin 2) : (a i : ZMod n).val = a i := by
      have hle := (mem_Icc.mp (Fintype.mem_piFinset.mp ha i)).2
      have hne : a i ≠ n := by
        intro h
        have hi := hc i
        rw [h, Nat.coprime_self] at hi
        omega
      exact ZMod.val_cast_of_lt (lt_of_le_of_ne hle hne)
    let u := ZMod.unitOfCoprime (a 0) (hc 0)
    have he : u⁻¹ * r = ZMod.unitOfCoprime (a 1) (hc 1) := by
      rw [inv_mul_eq_iff_eq_mul]
      apply Units.ext
      rw [Fin.prod_univ_two, ← ZMod.natCast_eq_natCast_iff, Nat.cast_mul] at hp
      exact hp.symm
    refine ⟨u, mem_univ _, ?_⟩
    funext i
    fin_cases i
    · exact hv 0
    · change (↑(u⁻¹ * r) : ZMod n).val = a 1
      rw [he]
      exact hv 1
  · intro u _
    simp [Fin.prod_univ_two, F, r]

-- Center at the mean over all residues so the zero Fourier coefficient vanishes.
-- The mean over units is then 1/2, which accounts for the correction in sawPair.
private noncomputable def saw (x : ZMod n) : ℂ := x.val - ((n : ℂ) - 1) / 2

private lemma sawSum (hn : 2 ≤ n) :
    (∑ u : (ZMod n)ˣ, saw (u : ZMod n)) = (n.totient : ℂ) / 2 := by
  let instLocalAuto2 : Fact (1 < n) := ⟨hn⟩
  have h (u : (ZMod n)ˣ) : saw (u : ZMod n) + saw ((-u : (ZMod n)ˣ) : ZMod n) = 1 := by
    let instLocalAuto3 : NeZero (u : ZMod n) := ⟨u.ne_zero⟩
    rw [saw, saw, Units.val_neg, ZMod.val_neg_of_ne_zero, Nat.cast_sub (ZMod.val_lt _).le]
    ring
  have hs := sum_congr (s₁ := univ) rfl (fun u _ ↦ h u)
  have he : (∑ u : (ZMod n)ˣ, saw (↑(-u) : ZMod n)) = ∑ u : (ZMod n)ˣ, saw (u : ZMod n) :=
    Equiv.sum_comp (Equiv.neg (ZMod n)ˣ) (fun u ↦ saw (u : ZMod n))
  rw [sum_add_distrib, sum_const, card_univ, ZMod.card_units_eq_totient, nsmul_eq_mul,
    mul_one, he] at hs
  linear_combination hs / 2

private lemma sawPair (hn : 2 ≤ n) {m : ℕ} (hm : m.Coprime n) :
    (modularProductSum 2 n m : ℂ) - (n : ℂ) ^ 2 * n.totient / 4 =
      (∑ u : (ZMod n)ˣ, saw (u : ZMod n) *
        saw (↑(u⁻¹ * ZMod.unitOfCoprime m hm) : ZMod n)) - n.totient / 4 := by
  let e := (Equiv.inv (ZMod n)ˣ).trans (Equiv.mulRight (ZMod.unitOfCoprime m hm))
  let f (u : (ZMod n)ˣ) := saw (u : ZMod n)
  let c := ((n : ℂ) - 1) / 2
  have hf : ∑ u, f u = (n.totient : ℂ) / 2 := sawSum hn
  have hid (u : (ZMod n)ˣ) : ((u : ZMod n).val : ℂ) = f u + c := (sub_add_cancel _ _).symm
  rw [pairSum hn hm]
  change (∑ u : (ZMod n)ˣ, ((u : ZMod n).val : ℂ) * ((e u : ZMod n).val : ℂ)) - _ =
    (∑ u, f u * f (e u)) - _
  simp_rw [hid, add_mul, mul_add]
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, ← sum_mul, ← mul_sum,
    e.sum_comp f, hf, sum_const, card_univ, ZMod.card_units_eq_totient, nsmul_eq_mul]
  unfold c
  ring

private noncomputable def cf (n k : ℕ) : ℂ :=
  -1 / (1 - exp (2 * Real.pi * I * (-(k : ℂ)) / n))

private lemma fourierSaw (hn : 2 ≤ n) (x : ZMod n) :
    saw x = ∑ k ∈ range n with ¬ n ∣ k, cf n k * ZMod.stdAddChar ((k : ZMod n) * x) := by
  let f (x : ZMod n) : ℂ := x.val
  have toRange (g : ZMod n → ℂ) : (∑ a, g a) = ∑ a ∈ range n, g a := by
    refine sum_nbij' ZMod.val (fun a ↦ ↑a) (fun a _ ↦ mem_range.mpr a.val_lt)
      (fun _ _ ↦ mem_univ _) (fun a _ ↦ ZMod.natCast_zmod_val a)
      (fun _ ha ↦ ZMod.val_cast_of_lt (mem_range.mp ha)) ?_
    simp
  have hinv := congrFun (ZMod.dft.symm_apply_apply f) x
  rw [ZMod.invDFT_apply, smul_eq_mul, toRange, mul_sum] at hinv
  simp only [smul_eq_mul] at hinv
  have h0 : ZMod.dft f 0 = (n : ℂ) * ((n : ℂ) - 1) / 2 := by
    rw [ZMod.dft_apply, toRange]
    simp only [mul_zero, neg_zero, AddChar.map_zero_eq_one, one_smul]
    have ht : ∀ k ∈ range n, f k = (k : ℂ) :=
      fun k hk ↦ congrArg Nat.cast (ZMod.val_cast_of_lt (mem_range.mp hk))
    rw [sum_congr rfl ht, ← Nat.cast_sum, Finset.sum_range_id]
    rw [Nat.cast_div (Nat.even_mul_pred_self n).two_dvd (by norm_num), Nat.cast_mul,
      Nat.cast_sub (by omega : 1 ≤ n)]
    norm_num
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne n)
  rw [← sum_filter_add_sum_filter_not (range n) (fun k ↦ n ∣ k),
    sum_eq_single_of_mem 0 (mem_filter.mpr ⟨mem_range.mpr (by omega), dvd_zero _⟩)
      (fun k hk hne ↦ (hne (Nat.eq_zero_of_dvd_of_lt (mem_filter.mp hk).2
        (mem_range.mp (mem_filter.mp hk).1))).elim),
    Nat.cast_zero, zero_mul, AddChar.map_zero_eq_one, one_mul, h0] at hinv
  unfold saw
  change f x - ((n : ℂ) - 1) / 2 = _
  rw [← hinv, show (n : ℂ)⁻¹ * (n * (n - 1) / 2) = ((n : ℂ) - 1) / 2 by field_simp,
    add_sub_cancel_left]
  refine sum_congr rfl fun k hk ↦ ?_
  have h := sum_mul_additive_character hn (mem_filter.mp hk).2
  rw [← Ico_add_one_right_eq_Icc, Nat.sub_add_cancel (by omega : 1 ≤ n),
    sum_Ico_eq_sub _ (by omega : 1 ≤ n)] at h
  have hk' : ZMod.dft f k = (n : ℂ) * cf n k := by
    rw [ZMod.dft_apply, toRange]
    calc
      _ = ∑ b ∈ range n, (b : ℂ) * exp (2 * Real.pi * I * (-(k * b : ℂ)) / n) := by
        refine sum_congr rfl fun b hb ↦ ?_
        have he := ZMod.stdAddChar_coe (N := n) (-((k : ℤ) * b))
        push_cast at he
        rw [smul_eq_mul, mul_comm (b : ZMod n), he, mul_comm]
        simp only [f, ZMod.val_cast_of_lt (mem_range.mp hb)]
      _ = _ := by simpa [cf, ← mul_div_assoc] using h
  rw [hk']
  field_simp

private noncomputable def ks (ψ : AddChar (ZMod n) ℂ) (a b : ZMod n) : ℂ :=
  ∑ u : (ZMod n)ˣ, ψ (a * (u : ZMod n) + b * (↑u⁻¹ : ZMod n))

omit [NeZero n] in
private lemma cfBounds (hn : 2 ≤ n) :
    (∑ k ∈ range n with ¬ n ∣ k, ‖cf n k‖) ≤ n / 2 * Real.log (Real.exp 1 * n) ∧
    (∑ k ∈ range n with ¬ n ∣ k, Real.sqrt (n.gcd k) * ‖cf n k‖) ≤
      1 / 2 * Real.sqrt n * (∑ d ∈ n.divisors, Real.sqrt d) * Real.log (Real.exp 1 * n) := by
  have h := sum_inv_norm_one_sub_additive_character hn (ℓ := 1) le_rfl (s := -1) (Or.inr rfl)
  have h' := sum_sqrt_gcd_div_norm_one_sub_additive_character hn (one_dvd n)
  have he : (range n).filter (fun k ↦ ¬ n ∣ k) =
      (Icc 1 (n - 1)).filter (fun k ↦ ¬ n ∣ k) := by
    ext k
    simp only [mem_filter, mem_Icc, mem_range]
    have : ¬ n ∣ k → k ≠ 0 := fun hk he ↦ hk (he ▸ dvd_zero n)
    omega
  constructor
  · simpa [cf, norm_div] using h.1.trans h.2.le
  · rw [he]
    simpa only [cf, norm_div, norm_neg, norm_one, mul_one_div, Nat.div_one] using h'

private lemma estimateKS (hn : 2 ≤ n) (r : (ZMod n)ˣ)
    (hK : ∀ k : ℕ, ∀ b : ZMod n, ‖ks ZMod.stdAddChar k b‖ ≤
      4 * (n.divisors.card : ℝ) ^ 2 * Real.sqrt n * Real.sqrt (n.gcd k)) :
    ‖∑ u : (ZMod n)ˣ, saw (u : ZMod n) * saw (↑(u⁻¹ * r) : ZMod n)‖ ≤
      (n : ℝ) ^ 2 * (∑ d ∈ n.divisors, Real.sqrt d) *
        ((n.divisors.card : ℝ) * Real.log (Real.exp 1 * n)) ^ 2 := by
  let S := (range n).filter fun k ↦ ¬ n ∣ k
  let C := 4 * (n.divisors.card : ℝ) ^ 2 * Real.sqrt n
  have expn :
      (∑ u : (ZMod n)ˣ, saw (u : ZMod n) * saw (↑(u⁻¹ * r) : ZMod n)) =
        ∑ k ∈ S, ∑ l ∈ S, cf n k * cf n l *
          ks ZMod.stdAddChar (k : ZMod n) ((l : ZMod n) * (r : ZMod n)) := by
    simp_rw [fourierSaw hn, sum_mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [sum_comm]
    refine sum_congr rfl fun l _ ↦ ?_
    rw [ks, mul_sum]
    refine sum_congr rfl fun u _ ↦ ?_
    rw [AddChar.map_add_eq_mul, Units.val_mul, mul_assoc (l : ZMod n),
      mul_comm (r : ZMod n)]
    ring
  rw [expn]
  calc
    _ ≤ ∑ k ∈ S, ∑ l ∈ S, C * (Real.sqrt (n.gcd k) * ‖cf n k‖) * ‖cf n l‖ := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun k _ ↦
        (norm_sum_le _ _).trans (sum_le_sum fun l _ ↦ ?_))
      rw [norm_mul, norm_mul]
      exact (mul_le_mul_of_nonneg_left (hK _ _) (by positivity)).trans_eq (by unfold C; ring)
    _ = C * (∑ k ∈ S, Real.sqrt (n.gcd k) * ‖cf n k‖) * (∑ l ∈ S, ‖cf n l‖) := by
      simp_rw [← mul_sum, ← sum_mul, ← mul_sum]
    _ ≤ C * (1 / 2 * Real.sqrt n * (∑ d ∈ n.divisors, Real.sqrt d) *
        Real.log (Real.exp 1 * n)) * (n / 2 * Real.log (Real.exp 1 * n)) := by
      have hb := cfBounds hn
      have hc : 0 ≤ C := by unfold C; positivity
      exact mul_le_mul (mul_le_mul_of_nonneg_left hb.2 hc) hb.1 (by positivity)
        (mul_nonneg hc ((show 0 ≤ ∑ k ∈ S, Real.sqrt (n.gcd k) * ‖cf n k‖ by
          positivity).trans hb.2))
    _ = _ := by
      unfold C
      linear_combination
        (n * (n.divisors.card : ℝ) ^ 2 * (∑ d ∈ n.divisors, Real.sqrt d) *
          Real.log (Real.exp 1 * n) ^ 2) * Real.sq_sqrt (Nat.cast_nonneg n)

private lemma estimateOfBound {n m : ℕ} (hn : 2 ≤ n) (hmn : Nat.Coprime m n)
    (hK : ∀ [NeZero n], ∀ k : ℕ, ∀ b : ZMod n, ‖ks ZMod.stdAddChar k b‖ ≤
      4 * (n.divisors.card : ℝ) ^ 2 * Real.sqrt n * Real.sqrt (n.gcd k)) :
    |(modularProductSum 2 n m : ℝ) - (n : ℝ) ^ 2 * n.totient / 4| ≤
      (n : ℝ) ^ 2 * (∑ d ∈ n.divisors, Real.sqrt d) *
          ((n.divisors.card : ℝ) * Real.log (Real.exp 1 * n)) ^ 2 +
        n * n.totient / 4 := by
  let instLocalAuto4 : NeZero n := ⟨by omega⟩
  rw [← Real.norm_eq_abs, ← Complex.norm_real]
  push_cast
  rw [sawPair hn hmn]
  refine (norm_sub_le _ _).trans (add_le_add (estimateKS hn _ hK) ?_)
  rw [norm_div, Complex.norm_natCast]
  norm_num
  have h : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  gcongr
  exact le_mul_of_one_le_left (by positivity) h

open Polynomial MathlibExt.InformationTheory.PolynomialJetSampling

section Counting

variable {K J : Type} [Field K] [Finite K] [Fintype J]

-- Choose a nonzero linear combination by imposing D * B conditions on the coefficients.
-- The first D Hasse derivatives vanish at every point of s, so each root counts D times.
private lemma jetCount (s : Finset K) (D B M : ℕ) (P : J → K[X]) (Q : J → Fin D → K[X])
    (hsize : D * B < Fintype.card J)
    (hp : ∀ i, 0 < (P i).natDegree ∧ (P i).natDegree ≤ M)
    (hi : Function.Injective fun i ↦ (P i).natDegree)
    (hq : ∀ i j, (Q i j).natDegree < B)
    (he : ∀ x ∈ s, ∃ w : K, w ≠ 0 ∧ ∀ i (j : Fin D),
      w * (hasseDeriv j.val (P i)).eval x = (Q i j).eval x) :
    s.card * D ≤ M := by
  classical
  let instLocalAuto5 := Fintype.ofFinite K
  let T (c : J → K) (j : Fin D) := ∑ i, c i • Q i j
  let U (c : J → K) (j : Fin D) (k : Fin B) := (T c j).coeff k
  have hcard : Fintype.card (Fin D → Fin B → K) < Fintype.card (J → K) := by
    simp only [Fintype.card_fun, Fintype.card_fin, ← pow_mul, mul_comm B D]
    exact pow_lt_pow_right₀ Fintype.one_lt_card hsize
  obtain ⟨a, b, hab, h⟩ := Fintype.exists_ne_map_eq_of_card_lt U hcard
  let c := a - b
  have hz (j : Fin D) : T c j = 0 := by
    ext k
    by_cases hk : k < B
    · have hu := congrFun (congrFun h j) (⟨k,hk⟩ : Fin B)
      have ht : T c j = T a j - T b j := by simp [T, c, sub_smul, sum_sub_distrib]
      rw [ht, coeff_sub, coeff_zero, sub_eq_zero]
      exact hu
    · rw [coeff_zero]
      unfold T
      rw [finsetSum_coeff]
      exact sum_eq_zero fun i _ ↦ by
        rw [smul_eq_C_mul, coeff_C_mul,
          coeff_eq_zero_of_natDegree_lt ((hq i j).trans_le (le_of_not_gt hk)),
          mul_zero]
  let F := ∑ i, c i • P i
  have hF : F ≠ 0 := by
    obtain ⟨i,hi'⟩ := Function.ne_iff.mp hab
    obtain ⟨m,hm,hmax⟩ := exists_max_image (univ.filter fun i ↦ c i ≠ 0)
      (fun i ↦ (P i).natDegree) ⟨i, mem_filter.mpr ⟨mem_univ _, sub_ne_zero.mpr hi'⟩⟩
    intro hf
    have hh := congrArg (fun f : K[X] ↦ f.coeff (P m).natDegree) hf
    dsimp only [F] at hh
    rw [finsetSum_coeff, sum_eq_single_of_mem m (mem_univ _), smul_eq_C_mul, coeff_C_mul,
      coeff_natDegree,
      coeff_zero] at hh
    · have hne : P m ≠ 0 := fun h₀ ↦ by simpa [h₀] using (hp m).1
      exact mul_ne_zero (mem_filter.mp hm).2 (leadingCoeff_ne_zero.mpr hne) hh
    · intro i h₁ h₂
      by_cases hc : c i = 0
      · simp [hc]
      have hd := lt_of_le_of_ne (hmax i (mem_filter.mpr ⟨h₁,hc⟩)) (hi.ne h₂)
      rw [smul_eq_C_mul, coeff_C_mul, coeff_eq_zero_of_natDegree_lt hd, mul_zero]
  have hd : ∏ x ∈ s, (X - C x) ^ D ∣ F := by
    refine prod_dvd_of_coprime (fun x _ y _ hxy ↦
      (pairwise_coprime_X_sub_C Function.injective_id hxy).pow) ?_
    intro x hx
    obtain ⟨w,hw,hw'⟩ := he x hx
    rw [← sub_zero F, ← local_iff]
    intro j
    simp only [map_zero, eval_zero]
    apply (mul_eq_zero.mp (show w * (hasseDeriv j.val F).eval x = 0 from ?_)).resolve_left hw
    have hv := congrArg (eval x) (hz j)
    simp only [T, eval_finsetSum, eval_smul, smul_eq_mul, eval_zero] at hv
    simp only [F, map_sum, map_smul, eval_finsetSum, eval_smul, smul_eq_mul, mul_sum]
    rw [← hv]
    exact sum_congr rfl fun i _ ↦ by rw [← hw' i j, mul_left_comm]
  have hdeg := natDegree_le_of_dvd hd hF
  rw [natDegree_prod_of_monic _ _ (fun x _ ↦ (monic_X_sub_C x).pow _)] at hdeg
  simp only [natDegree_pow, natDegree_X_sub_C, mul_one, sum_const, smul_eq_mul] at hdeg
  exact hdeg.trans (natDegree_sum_le_of_forall_le _ _ fun i _ ↦
    (natDegree_smul_le _ _).trans (hp i).2)

end Counting

section Step

variable {K : Type} [Field K]

private noncomputable def block (p L D i j k : ℕ) (R : K[X]) : K[X] :=
  X ^ i * (X ^ (D * D)) ^ j * (X ^ L * X ^ (D * L)) ^ (p - k) *
    (X ^ L * (X ^ (D * L - L) * R + R ^ D)) ^ k

private noncomputable def jet (p L i j k r : ℕ) (R S : K[X]) : K[X] :=
  ∑ m ∈ range (k + 1),
    (X ^ j * (X ^ L) ^ (p - k) * ((X ^ L) ^ m * S ^ (k - m) * (k.choose m : K[X]))) *
      hasseDeriv r (X ^ i * (X ^ L) ^ (p - k) * (R ^ m * (X ^ L) ^ (k - m)))

private lemma jetDeg {p L i j k r : ℕ} (hk : k < p) {R S : K[X]}
    (hr : R.natDegree ≤ 2 * L) (hs : S.natDegree ≤ 2 * L) :
    (jet p L i j k r R S).natDegree ≤ j + i + 8 * (p * L) := by
  refine natDegree_sum_le_of_forall_le _ _ fun m hm ↦ ?_
  have hm' : m ≤ p := by have := mem_range.mp hm; omega
  have h₁ := Nat.mul_le_mul_right L (Nat.sub_le p k)
  have h₂ := Nat.mul_le_mul_right L hm'
  have h₃ := Nat.mul_le_mul_right L (show k - m ≤ p by omega)
  have h₄ := Nat.mul_le_mul_left m hr
  have h₅ := Nat.mul_le_mul_left (k - m) hs
  rw [show m * (2 * L) = 2 * (m * L) by ring] at h₄
  rw [show (k - m) * (2 * L) = 2 * ((k - m) * L) by ring] at h₅
  apply natDegree_mul_le.trans
  refine (Nat.add_le_add
    (natDegree_mul_le.trans (Nat.add_le_add natDegree_mul_le
      (natDegree_mul_le.trans (Nat.add_le_add natDegree_mul_le le_rfl))))
    ((natDegree_hasseDeriv_le _ _).trans ((Nat.sub_le _ _).trans
      (natDegree_mul_le.trans (Nat.add_le_add natDegree_mul_le natDegree_mul_le))))).trans ?_
  simp only [natDegree_pow, natDegree_natCast, natDegree_X, mul_one]
  omega

private lemma jetEval (p L i j k r : ℕ) (R S : K[X]) (x : K) :
    (jet p L i j k r R S).eval x =
    (hasseDeriv r ((x ^ j * (x ^ L) ^ (p - k)) •
      (X ^ i * (X ^ L) ^ (p - k) * (R * C (x ^ L) + X ^ L * C (S.eval x)) ^ k))).eval x := by
  rw [add_pow, mul_sum, Finset.smul_sum, map_sum, eval_finsetSum, jet, eval_finsetSum]
  refine sum_congr rfl fun m _ ↦ ?_
  have he :
      X ^ i * (X ^ L) ^ (p - k) *
        ((R * C (x ^ L)) ^ m * (X ^ L * C (S.eval x)) ^ (k - m) * (k.choose m : K[X])) =
      ((x ^ L) ^ m * S.eval x ^ (k - m) * (k.choose m : K)) •
        (X ^ i * (X ^ L) ^ (p - k) * (R ^ m * (X ^ L) ^ (k - m))) := by
    rw [smul_eq_C_mul]
    simp only [map_mul, map_natCast, map_pow]
    ring
  rw [he]
  simp only [map_smul, eval_smul, smul_eq_mul, eval_mul, eval_pow, eval_X, eval_natCast]
  ring

private lemma blockJets {p L D : ℕ} [Fact p.Prime] [CharP K p] (hd : 0 < D)
    (hdl : p * L = D) (hf : ∃ e, D = p ^ e)
    (R S : K[X]) (x : K) (hx : x ≠ 0) (hq : x ^ (D * D) = x)
    (ht : x ^ L * R.eval x ^ D = x ^ (D * L) * S.eval x)
    (i j k : ℕ) (hk : k < p) (r : Fin D) :
    (x ^ D / x) * (hasseDeriv r.val (block p L D i j k R)).eval x =
      (jet p L i j k r.val R S).eval x := by
  rw [jetEval, ← smul_eq_mul, ← eval_smul, ← map_smul]
  apply (local_iff x D _ _).mpr _ r
  let f := Ideal.Quotient.mk (Ideal.span {(X - C x) ^ D})
  have eqD : f (X ^ D) = f (C (x ^ D)) := by
    obtain ⟨e, he⟩ := hf
    rw [map_pow C, Ideal.Quotient.eq, Ideal.mem_span_singleton, he,
      ← sub_pow_char_pow _ _ e (p := p)]
  have eqM (m : ℕ) : f X ^ (D * m) = f (C (x ^ (D * m))) := by
    rw [pow_mul, ← map_pow, eqD, pow_mul]
    simp only [map_pow]
  have eqR : f (R ^ D) = f (C (R.eval x ^ D)) := by
    obtain ⟨e, he⟩ := hf
    rw [map_pow C, Ideal.Quotient.eq, Ideal.mem_span_singleton, he,
      ← sub_pow_char_pow _ _ e (p := p)]
    exact pow_dvd_pow_of_dvd (dvd_iff_isRoot.mpr (by simp [IsRoot])) _
  have hbig : f (X ^ L * (X ^ (D * L - L) * R + R ^ D) * C (x ^ L)) =
      f (C (x ^ (D * L)) * (R * C (x ^ L) + X ^ L * C (S.eval x))) := by
    have hle : L ≤ D * L := Nat.le_mul_of_pos_left _ hd
    rw [mul_add, ← mul_assoc, ← pow_add, Nat.add_sub_of_le hle, add_mul,
      mul_assoc (X ^ L) (R ^ D), mul_comm (R ^ D), mul_add (C _)]
    simp only [map_add, map_mul, eqR, map_pow f, eqM]
    have e := congrArg (fun z ↦ f (C z)) ht
    simp only [map_mul] at e
    rw [e]
    ring
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq]
  change f _ = f _
  rw [smul_eq_C_mul, smul_eq_C_mul, block]
  have ep : (x ^ L) ^ (p - k) * (x ^ L) ^ k = x ^ D := by
    rw [← pow_add, Nat.sub_add_cancel hk.le, ← pow_mul, mul_comm L, hdl]
  have eu : (x ^ (D * L)) ^ (p - k) * (x ^ (D * L)) ^ k = x := by
    rw [← pow_add, Nat.sub_add_cancel hk.le, ← pow_mul, mul_assoc, mul_comm L, hdl, hq]
  apply ((isUnit_iff_ne_zero.mpr hx).map (f.comp C)).mul_right_cancel
  · change f _ * f (C x) = f _ * f (C x)
    have hw : x ^ D / x * x = x ^ D := div_mul_cancel₀ _ hx
    conv_lhs => rw [map_mul, mul_right_comm, ← map_mul, ← map_mul C, hw, ← ep]
    conv_rhs => rhs; arg -1; arg -1; rw [← eu]
    have et := eqM D
    rw [hq] at et
    simp only [map_mul, map_pow f, et, eqM] at hbig ⊢
    have hz := congrArg (fun z ↦ z ^ k) hbig
    simp only [map_pow] at hz ⊢
    linear_combination
      (f X ^ i * f (C x) ^ j * (f (C x) ^ L * f X ^ L *
        f (C x) ^ (D * L)) ^ (p - k)) * hz


end Step

section Fibers

variable {K : Type} [Field K]

private lemma blockDeg {p L D i j k : ℕ} (hL : 0 < L) (hD : 2 ≤ D)
    (he : p * L = D) (hk : k < p) {R : K[X]} (hR : R.natDegree = 2 * L) :
    (block p L D i j k R).natDegree =
      i + D * L * (k + p * j) + D + D * D := by
  have hr : R ≠ 0 := by intro h; rw [h, natDegree_zero] at hR; omega
  have hdl : 2 * L ≤ D * L := Nat.mul_le_mul_right _ hD
  let B := X ^ (D * L - L) * R + R ^ D
  have hb : B.natDegree = 2 * (D * L) := by
    unfold B
    rw [natDegree_add_eq_right_of_natDegree_lt, natDegree_pow, hR]
    · ring
    rw [natDegree_mul (by simp) hr, natDegree_X_pow, natDegree_pow, hR,
      show D * (2 * L) = 2 * (D * L) by ring]
    omega
  have hb' : B ≠ 0 := by intro h; rw [h, natDegree_zero] at hb; omega
  change (X ^ i * (X ^ (D * D)) ^ j * (X ^ L * X ^ (D * L)) ^ (p - k) *
    (X ^ L * B) ^ k).natDegree = _
  simp (disch := simp [hb']) only [natDegree_mul, natDegree_pow, natDegree_X, mul_one, hb]
  apply Nat.add_right_cancel (m := k * (L + D * L))
  have hz : (p - k) * (L + D * L) + k * (L + D * L) = p * (L + D * L) := by
    rw [← add_mul, Nat.sub_add_cancel hk.le]
  rw [add_right_comm _ (k * _), add_assoc _ ((p - k) * _), hz, ← he]
  ring

private lemma stepBound [Finite K] {p L D : ℕ} [Fact p.Prime] [CharP K p]
    (hL : 0 < L) (hD : 2 ≤ D) (he : p * L = D) (hf : ∃ e, D = p ^ e)
    (R S : K[X]) (hr : R.natDegree = 2 * L) (hs : S.natDegree ≤ 2 * L)
    (s : Finset K) (h : ∀ x ∈ s, x ≠ 0 ∧ x ^ (D * D) = x ∧
      x ^ L * R.eval x ^ D = x ^ (D * L) * S.eval x) :
    s.card ≤ D * L + 36 * D := by
  let J := Fin (D * L) × Fin (L + 32) × Fin p
  let P (t : J) := block p L D t.1 t.2.1 t.2.2 R
  let Q (t : J) (r : Fin D) := jet p L t.1 t.2.1 t.2.2 r R S
  have hl : L ≤ D := by rw [← he]; exact Nat.le_mul_of_pos_left _ (Fact.out : p.Prime).pos
  have hdeg (t : J) := blockDeg (i := t.1.val) (j := t.2.1.val) hL hD he t.2.2.isLt hr
  apply Nat.le_of_mul_le_mul_right _ (show 0 < D by omega)
  refine jetCount s D (D * L + (L + 32) + 8 * D) _ P Q ?_ ?_ ?_ ?_ ?_
  · simp only [J, Fintype.card_prod, Fintype.card_fin]
    rw [show D * L * ((L + 32) * p) = D * (D * L + 32 * D) by rw [← he]; ring]
    exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  · intro t
    unfold P
    rw [hdeg]
    have ht : t.2.2.val + p * t.2.1.val ≤ p * (L + 32) := by
      have := Nat.mul_le_mul_left p t.2.1.isLt
      rw [Nat.mul_succ] at this
      omega
    have h₁ := Nat.mul_le_mul_left (D * L) ht
    rw [show D * L * (p * (L + 32)) = D * D * (L + 32) by rw [← he]; ring] at h₁
    have h₂ := Nat.mul_le_mul_left D hl
    have h₃ := Nat.le_mul_of_pos_left D (by omega : 0 < D)
    rw [show (D * L + 36 * D) * D = D * D * (L + 32) + 4 * (D * D) by ring]
    omega
  · have digits {a b c d m : ℕ} (ha : a < m) (hb : b < m) (h : a + m * c = b + m * d) :
        a = b ∧ c = d := by
      have hm := congrArg (· % m) h
      simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hm
      exact ⟨hm, Nat.eq_of_mul_eq_mul_left (by omega : 0 < m) (by omega)⟩
    intro t u ht
    dsimp only [P] at ht
    rw [hdeg, hdeg] at ht
    obtain ⟨hi,hjk⟩ := digits t.1.isLt u.1.isLt (Nat.add_right_cancel (Nat.add_right_cancel ht))
    obtain ⟨hk,hj⟩ := digits t.2.2.isLt u.2.2.isLt hjk
    exact Prod.ext (Fin.ext hi) (Prod.ext (Fin.ext hj) (Fin.ext hk))
  · intro t r
    exact (jetDeg t.2.2.isLt hr.le hs).trans_lt (by rw [he]; omega)
  · intro x hx
    obtain ⟨hx,hq,ht⟩ := h x hx
    exact ⟨x ^ D / x, by positivity, fun t ↦
      blockJets (by omega) he hf R S x hx hq ht _ _ _ t.2.2.isLt⟩

end Fibers

section Trace

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]

-- Split the trace into two halves related by Frobenius. Multiplying the first half
-- by X ^ (p ^ r) clears the denominators from the inverse term.
private noncomputable def lo (p r : ℕ) (a b : K) : K[X] :=
  ∑ t ∈ range (r + 1), (C (a ^ p ^ t) * X ^ (p ^ r + p ^ t) +
    C (b ^ p ^ t) * X ^ (p ^ r - p ^ t))

private lemma loDeg (r : ℕ) (a b : K) (ha : a ≠ 0) :
    (lo p r a b).natDegree = 2 * p ^ r := by
  have hp := (Fact.out : p.Prime).pos
  have hL : 0 < p ^ r := by positivity
  have hb (i : ℕ) : (C (b ^ p ^ i) * X ^ (p ^ r - p ^ i)).natDegree ≤ p ^ r :=
    natDegree_mul_le.trans (by simp)
  have he (i : ℕ) :
      (C (a ^ p ^ i) * X ^ (p ^ r + p ^ i) + C (b ^ p ^ i) * X ^ (p ^ r - p ^ i)).natDegree =
      p ^ r + p ^ i := by
    have h := pow_ne_zero (p ^ i) ha
    have h₁ : 0 < p ^ i := by positivity
    rw [natDegree_add_eq_left_of_natDegree_lt, natDegree_C_mul h, natDegree_X_pow]
    rw [natDegree_C_mul h, natDegree_X_pow]
    exact (hb i).trans_lt (by omega)
  rw [lo, sum_range_succ, natDegree_add_eq_right_of_natDegree_lt, he, two_mul]
  rw [he]
  apply lt_of_le_of_lt (b := 2 * p ^ r - 1) _ (by omega)
  apply natDegree_sum_le_of_forall_le
  intro i hi
  rw [he]
  have hlt := Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt (mem_range.mp hi)
  omega

variable [Fintype K] [DecidableEq K] [Algebra (ZMod p) K] [CharP K p]

private lemma traceFiber (r : ℕ) (hdeg : Module.finrank (ZMod p) K = r + 1 + (r + 1))
    (a b : K) (ha : a ≠ 0) (t : ZMod p) :
    #{x ∈ (univ : Finset K) | x ≠ 0 ∧ Algebra.trace (ZMod p) K (a * x + b / x) = t} ≤
      p ^ (r + 1) * p ^ r + 36 * p ^ (r + 1) := by
  classical
  let D := p ^ (r + 1)
  let L := p ^ r
  let R := lo p r a b
  let S := C (algebraMap (ZMod p) K t) * X ^ L - R
  have hp := (Fact.out : p.Prime).two_le
  have hd : 2 ≤ D := hp.trans (Nat.le_self_pow (by omega) _)
  have hr : R.natDegree = 2 * L := loDeg r a b ha
  have hs : S.natDegree ≤ 2 * L := by
    apply (natDegree_sub_le _ _).trans
    exact max_le (natDegree_mul_le.trans (by simp; omega)) hr.le
  refine stepBound (p := p) (by positivity) hd (pow_succ' p r).symm
    ⟨_,rfl⟩ R S hr hs _ ?_
  intro x hx
  obtain ⟨hx,ht⟩ := (mem_filter.mp hx).2
  have hcard : Fintype.card K = D * D := by
    rw [Module.card_eq_pow_finrank (K := ZMod p), ZMod.card, hdeg, pow_add]
  refine ⟨hx, hcard ▸ FiniteField.pow_card x, ?_⟩
  let z := a * x + b / x
  let u := ∑ i ∈ range (r + 1), z ^ p ^ i
  have hu : R.eval x = x ^ L * u := by
    unfold R lo u
    rw [eval_finsetSum, mul_sum]
    refine sum_congr rfl fun i hi ↦ ?_
    have hle := Nat.pow_le_pow_right (by omega : 0 < p)
      (show i ≤ r by have := mem_range.mp hi; omega)
    simp only [z, L, eval_add, eval_mul, eval_pow, eval_C, eval_X, add_pow_char_pow, mul_pow,
      div_pow, pow_add]
    rw [pow_sub₀ _ hx hle]
    ring
  have hv : algebraMap (ZMod p) K t = u + u ^ D := by
    rw [← ht, FiniteField.algebraMap_trace_eq_sum_pow, hdeg, Nat.card_eq_fintype_card,
      ZMod.card, sum_range_add]
    unfold u D
    rw [sum_pow_char_pow]
    congr 1
    exact sum_congr rfl fun i _ ↦ by rw [pow_add p (r + 1) i, mul_comm (p ^ (r + 1)), pow_mul]
  unfold S
  rw [eval_sub, eval_mul, eval_C, eval_pow, eval_X, hv, hu, mul_pow, ← pow_mul,
    mul_comm L D]
  ring

end Trace

section Lifting

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

private noncomputable def fieldSum (ψ : AddChar K ℂ) (a b : K) : ℂ :=
  ∑ x : K, if x = 0 then 0 else ψ (a * x + b / x)

variable {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K]

private noncomputable def lifted (ψ : AddChar (ZMod p) ℂ) (K : Type) [Field K]
    [Algebra (ZMod p) K] : AddChar K ℂ :=
  ψ.compAddMonoidHom (Algebra.trace (ZMod p) K).toAddMonoidHom

private lemma uniform [CharP K p] (ψ : AddChar (ZMod p) ℂ) (hne : ψ ≠ 1)
    (r : ℕ) (hdeg : Module.finrank (ZMod p) K = r + 1 + (r + 1))
    (a b : K) (ha : a ≠ 0) :
    ‖fieldSum (lifted ψ K) a b‖ ≤ (36 * (p : ℝ) + 1) * Real.sqrt (Fintype.card K) := by
  let f (x : K) := Algebra.trace (ZMod p) K (a * x + b / x)
  let s := univ.erase (0 : K)
  let A (t : ZMod p) := (s.filter fun x ↦ f x = t).card
  let D := p ^ (r + 1)
  let N := D * p ^ r + 36 * D
  have hA (t : ZMod p) : A t ≤ N := by
    apply le_trans _ (traceFiber r hdeg a b ha t)
    exact card_le_card fun x hx ↦ by simpa [s, f, and_assoc] using hx
  have hsum : ∑ t, A t = Fintype.card K - 1 := by
    unfold A
    rw [← card_eq_sum_card_fiberwise (fun x (_ : x ∈ s) ↦ mem_univ (f x))]
    simp [s]
  have hid : fieldSum (lifted ψ K) a b = ∑ t, (A t - (N : ℂ)) * ψ t := by
    simp only [sub_mul, sum_sub_distrib, ← mul_sum, AddChar.sum_eq_zero_of_ne_one hne,
      mul_zero, sub_zero]
    rw [fieldSum]
    change (∑ x : K, if x = 0 then 0 else ψ (f x)) = _
    rw [show (∑ x, if x = 0 then 0 else ψ (f x)) = ∑ x with x ≠ 0, ψ (f x) by
      simp [sum_filter]]
    rw [show (univ.filter fun x : K ↦ ¬ x = 0) = s by ext; simp [s],
      ← sum_fiberwise_of_maps_to (fun x (_ : x ∈ s) ↦ mem_univ (f x))]
    exact sum_congr rfl fun t _ ↦ by
      simp only [A, ← nsmul_eq_mul, ← sum_const]
      exact sum_congr rfl fun x hx ↦ congrArg ψ (mem_filter.mp hx).2
  have hp := (Fact.out : p.Prime).pos
  have hd : 1 ≤ D := Nat.one_le_pow _ _ hp
  have hcard : Fintype.card K = D ^ 2 := by
    rw [Module.card_eq_pow_finrank (K := ZMod p), ZMod.card, hdeg, pow_add, sq]
  rw [hid]
  apply (norm_sum_le _ _).trans
  have he (t : ZMod p) : ‖((A t : ℂ) - N) * ψ t‖ = (N : ℝ) - A t := by
    rw [norm_mul, AddChar.norm_apply, mul_one, norm_sub_rev]
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hA t))]
  simp_rw [he]
  rw [sum_sub_distrib, sum_const, card_univ, ZMod.card, nsmul_eq_mul, ← Nat.cast_sum, hsum,
    Nat.cast_sub Fintype.card_pos, hcard, Nat.cast_pow, Real.sqrt_sq (by positivity)]
  have hh : D = p * p ^ r := pow_succ' _ _
  unfold N
  push_cast
  rw [hh, Nat.cast_mul, Nat.cast_pow]
  have h₁ : (1 : ℝ) ≤ (p : ℝ) * p ^ r := by exact_mod_cast (hh ▸ hd : 1 ≤ p * p ^ r)
  linarith

end Lifting

section Doubling

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

-- The split and nonsplit quadratic forms involve y² and d * y² respectively.
-- When d is a nonsquare the two lists together cover each element exactly twice.
private lemma squarePair (h : ringChar K ≠ 2) {d : K} (hd : quadraticChar K d = -1)
    (f : K → ℂ) :
    (∑ y, f (y ^ 2)) + (∑ y, f (d * y ^ 2)) = 2 * ∑ t, f t := by
  have hf (g : K → ℂ) : (∑ y, g (y ^ 2)) =
      ∑ t, ((quadraticChar K t : ℂ) + 1) * g t := by
    rw [← sum_fiberwise_of_maps_to (fun y (_ : y ∈ (univ : Finset K)) ↦ mem_univ (y ^ 2))]
    refine sum_congr rfl fun t _ ↦ ?_
    have hc : ((univ.filter fun y : K ↦ y ^ 2 = t).card : ℂ) =
        quadraticChar K t + 1 := by
      have hi := quadraticChar_card_sqrts h t
      have he : {x : K | x ^ 2 = t}.toFinset = univ.filter fun y ↦ y ^ 2 = t := by
        ext
        simp
      rw [he] at hi
      exact_mod_cast hi
    rw [← hc, ← nsmul_eq_mul, ← sum_const]
    exact sum_congr rfl fun y hy ↦ congrArg g (mem_filter.mp hy).2
  have hd0 : d ≠ 0 := by intro e; simp [e] at hd
  have he := Equiv.sum_comp (Equiv.mulLeft₀ d hd0) (fun t ↦
    ((quadraticChar K t : ℂ) + 1) * f t)
  rw [hf, hf (fun t ↦ f (d * t)), ← he, ← sum_add_distrib,
    ← Equiv.sum_comp (Equiv.mulLeft₀ d hd0) f, mul_sum]
  refine sum_congr rfl fun y _ ↦ ?_
  simp only [Equiv.mulLeft₀_apply, map_mul, hd]
  push_cast
  ring

private noncomputable def phase (χ : AddChar K ℂ) (a b x t : K) : ℂ :=
  if t = 0 then 0 else χ (2 * (a + b / t) * x)

private lemma splitSum (χ : AddChar K ℂ) (a b : K) (h2 : (2 : K) ≠ 0) :
    fieldSum χ a b ^ 2 = ∑ x, ∑ y, phase χ a b x (x ^ 2 - y ^ 2) := by
  let e : K × K ≃ K × K :=
    { toFun := fun z ↦ (z.1 + z.2, z.1 - z.2)
      invFun := fun z ↦ ((z.1 + z.2) / 2, (z.1 - z.2) / 2)
      left_inv := by rintro ⟨x,y⟩; ext <;> dsimp <;> field_simp <;> ring
      right_inv := by rintro ⟨x,y⟩; ext <;> dsimp <;> field_simp <;> ring }
  rw [sq, fieldSum, sum_mul_sum, ← Fintype.sum_prod_type', ← Fintype.sum_prod_type',
    ← e.sum_comp]
  refine sum_congr rfl ?_
  rintro ⟨x,y⟩ _
  dsimp [e, phase]
  rw [sq_sub_sq]
  split_ifs with h₁ h₂ h₃ <;>
    simp_all only [mul_eq_zero, zero_mul, mul_zero, or_self, not_true_eq_false]
  rw [← AddChar.map_add_eq_mul]
  congr 1
  field_simp
  ring

omit [DecidableEq K] [Fintype K] in
open QuadraticAlgebra in
private lemma quadTrace (d : K) (z : QuadraticAlgebra K d 0) :
    Algebra.trace K _ z = 2 * z.re := by
  rw [Algebra.trace_eq_matrix_trace (basis d 0), Matrix.trace, Fin.sum_univ_two]
  have h : basis d 0 1 = (⟨0,1⟩ : QuadraticAlgebra K d 0) := by
    ext <;> simp [basis]
  simp [Matrix.diag_apply, Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply, h, two_mul]

open QuadraticAlgebra in
private lemma extensionSum (χ : AddChar K ℂ) (a b d : K) [Fact (¬IsSquare d)]
    [Fintype (QuadraticAlgebra K d 0)] [DecidableEq (QuadraticAlgebra K d 0)] :
    fieldSum (χ.compAddMonoidHom (Algebra.trace K (QuadraticAlgebra K d 0)).toAddMonoidHom)
        (algebraMap K _ a) (algebraMap K _ b) =
      ∑ x, ∑ y, phase χ a b x (x ^ 2 - d * y ^ 2) := by
  rw [fieldSum, ← (equivProd d 0).symm.sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ ?_
  let z : QuadraticAlgebra K d 0 := ⟨x,y⟩
  have hz : z.norm = x ^ 2 - d * y ^ 2 := by simp [QuadraticAlgebra.norm_def, z]; ring
  change (if z = 0 then 0 else χ (Algebra.trace K _
    (algebraMap K _ a * z + algebraMap K _ b / z))) = _
  simp only [phase, ← hz, QuadraticAlgebra.norm_eq_zero_iff_eq_zero]
  split
  · rfl
  rw [quadTrace]
  congr 1
  simp only [div_eq_mul_inv, QuadraticAlgebra.inv_def, re_add, re_mul, algebraMap_re, algebraMap_im,
    re_smul, re_star, smul_eq_mul, zero_mul, mul_zero, add_zero]
  change 2 * (a * x + b * ((z.norm)⁻¹ * x)) = _
  ring

private lemma doubleBound (χ : AddChar K ℂ) (hc : χ ≠ 1) (a b : K) (ha : a ≠ 0)
    (h : ringChar K ≠ 2) {d : K} (hd : quadraticChar K d = -1) [Fact (¬IsSquare d)]
    [Fintype (QuadraticAlgebra K d 0)] [DecidableEq (QuadraticAlgebra K d 0)] :
    ‖fieldSum χ a b ^ 2 +
      fieldSum (χ.compAddMonoidHom (Algebra.trace K (QuadraticAlgebra K d 0)).toAddMonoidHom)
        (algebraMap K _ a) (algebraMap K _ b)‖ ≤ 2 * (Fintype.card K : ℝ) := by
  have h2 : (2 : K) ≠ 0 := Ring.two_ne_zero h
  rw [splitSum χ a b h2, extensionSum, ← sum_add_distrib]
  have hp (x : K) := squarePair h hd (fun t ↦ phase χ a b x (x ^ 2 - t))
  simp_rw [hp]
  rw [← mul_sum]
  have he (x : K) : (∑ t, phase χ a b x (x ^ 2 - t)) = ∑ t, phase χ a b x t :=
    (Equiv.subLeft (x ^ 2)).sum_comp (phase χ a b x)
  simp_rw [he]
  rw [sum_comm, sum_eq_single (-b / a), norm_mul, Complex.norm_ofNat]
  · gcongr
    apply (norm_sum_le _ _).trans
    exact (sum_le_card_nsmul _ _ 1 fun x _ ↦ by
      unfold phase
      split <;> simp [AddChar.norm_apply]).trans (by simp)
  · intro t _ ht
    by_cases ht0 : t = 0
    · simp [phase, ht0]
    have hn : 2 * (a + b / t) ≠ 0 := mul_ne_zero h2 (by
      intro eq
      apply ht
      field_simp at eq ⊢
      linear_combination eq)
    simpa only [phase, ite_eq_right ht0, AddChar.mulShift_apply] using
      AddChar.sum_eq_zero_of_ne_one
        (show χ.mulShift (2 * (a + b / t)) ≠ 1 from
          mt (χ.mulShift_unit_eq_one_iff (isUnit_iff_ne_zero.mpr hn)).mp hc)
  · simp

end Doubling

section Descent

variable {p : ℕ} [Fact p.Prime] (ψ : AddChar (ZMod p) ℂ)

private def evenBound (c : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] [Algebra (ZMod p) K] [CharP K p],
    ∀ r : ℕ, Module.finrank (ZMod p) K = r + 1 + (r + 1) →
    ∀ a b : K, a ≠ 0 →
      ‖fieldSum (lifted ψ K) a b‖ ≤ (c + 3 : ℝ) * Real.sqrt (Fintype.card K)

-- If the normalized sum over the quadratic extension is bounded by c + 4, the square
-- of the normalized sum over K is at most c + 6, which is at most (c + 3)².
private lemma descend (hp : p ≠ 2) (hne : ψ ≠ 1) {c : ℕ} (ih : evenBound ψ (c + 1))
    (K : Type) [Field K] [Fintype K] [DecidableEq K] [Algebra (ZMod p) K] [CharP K p]
    (a b : K) (ha : a ≠ 0) :
    ‖fieldSum (lifted ψ K) a b‖ ≤ (c + 3 : ℝ) * Real.sqrt (Fintype.card K) := by
  classical
  have h : ringChar K ≠ 2 := by rwa [ringChar.eq K p]
  obtain ⟨d,hd⟩ := quadraticChar_exists_neg_one h
  let instLocalAuto6 : Fact (¬ IsSquare d) := ⟨quadraticChar_neg_one_iff_not_isSquare.mp hd⟩
  let L := QuadraticAlgebra K d 0
  let instLocalAuto7 : Fintype L := Fintype.ofEquiv (K × K) (QuadraticAlgebra.equivProd d 0).symm
  let instLocalAuto8 : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  have hc : lifted ψ K ≠ 1 := by
    intro he
    apply hne
    ext x
    obtain ⟨y, rfl⟩ := Algebra.trace_surjective (ZMod p) K x
    exact DFunLike.congr_fun he y
  have hm := doubleBound (lifted ψ K) hc a b ha h hd
  have hl : (lifted ψ K).compAddMonoidHom (Algebra.trace K L).toAddMonoidHom = lifted ψ L := by
    ext x
    change ψ (Algebra.trace _ K (Algebra.trace K L x)) = ψ (Algebra.trace _ L x)
    rw [Algebra.trace_trace]
  rw [hl] at hm
  have hr : Module.finrank (ZMod p) L = Module.finrank (ZMod p) K - 1 + 1 +
      (Module.finrank (ZMod p) K - 1 + 1) := by
    rw [← Module.finrank_mul_finrank (ZMod p) K L,
      show Module.finrank K L = 2 from QuadraticAlgebra.finrank_eq_two d 0]
    have := Module.finrank_pos (R := ZMod p) (M := K)
    omega
  have hb := ih L _ hr (algebraMap K L a) (algebraMap K L b)
    ((_root_.map_ne_zero (algebraMap K L)).mpr ha)
  have hcard : Fintype.card L = Fintype.card K ^ 2 := by
    rw [Fintype.card_congr (QuadraticAlgebra.equivProd d 0), Fintype.card_prod, sq]
  rw [hcard, Nat.cast_pow, Real.sqrt_sq (by positivity)] at hb
  have hx := add_le_add hm hb
  have ht (x y : ℂ) : ‖x‖ ≤ ‖x + y‖ + ‖y‖ := by
    simpa using norm_sub_le (x + y) y
  replace hx := (ht _ _).trans hx
  rw [norm_pow] at hx
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  push_cast at hx
  refine hx.trans ?_
  nlinarith [show 0 ≤ (c : ℝ) ^ 2 * Fintype.card K by positivity,
    show 0 ≤ (c : ℝ) * Fintype.card K by positivity]

private lemma primeFieldBound (hp : p ≠ 2) (hne : ψ ≠ 1) (a b : ZMod p) (ha : a ≠ 0) :
    ‖fieldSum ψ a b‖ ≤ 3 * Real.sqrt p := by
  have aux (i : ℕ) (hi : i ≤ 36 * p) : evenBound ψ i := by
    induction hi using Nat.decreasingInduction with
    | self =>
      intro K _ _ _ _ _ r hr x y hx
      refine (uniform ψ hne r hr x y hx).trans ?_
      push_cast
      gcongr
      norm_num
    | of_succ i _ ih =>
      intro K _ _ _ _ _ r _ x y hx
      exact descend ψ hp hne ih K x y hx
  have he : lifted ψ (ZMod p) = ψ := by
    ext x
    change ψ (Algebra.trace _ _ x) = _
    rw [Algebra.trace_self_apply]
  simpa [he, ZMod.card] using descend ψ hp hne (c := 0)
    (aux 1 (by have := (Fact.out : p.Prime).pos; omega)) (ZMod p) a b ha

end Descent

section Shifts

private lemma linearCount {c : ℕ} (hc : 0 < c) :
    #{x : ZMod n | (c : ZMod n) * x = 0} ≤ c := by
  have hn := NeZero.pos n
  let f (x : ZMod n) := c * x.val / n
  refine (card_le_card_of_injOn f (t := range c) ?_ ?_).trans (card_range c).le
  · intro x _
    exact mem_range.mpr ((Nat.div_lt_iff_lt_mul hn).mpr
      (Nat.mul_lt_mul_of_pos_left x.val_lt hc))
  · have he (x : ZMod n) (h : (c : ZMod n) * x = 0) : n * f x = c * x.val :=
      Nat.mul_div_cancel' ((ZMod.natCast_eq_zero_iff _ _).mp (by simpa using h))
    intro x hx y hy hxy
    apply ZMod.val_injective
    apply Nat.eq_of_mul_eq_mul_left hc
    rw [← he x (mem_filter.mp hx).2, ← he y (mem_filter.mp hy).2, hxy]

open scoped ComplexConjugate in
private lemma quadraticSum (ψ : AddChar (ZMod n) ℂ) (hψ : ψ.IsPrimitive)
    (u l v : ZMod n) (hu : IsUnit u) {d : ℕ} (hd : 0 < d) :
    ‖∑ t : ZMod n, ψ (u * d ^ 2 * t ^ 2 + l * t + v)‖ ≤
      2 * d * Real.sqrt n := by
  let F (t : ZMod n) := u * d ^ 2 * t ^ 2 + l * t + v
  let S := ∑ t, ψ (F t)
  let T := univ.filter fun x : ZMod n ↦ ((2 * d ^ 2 : ℕ) : ZMod n) * x = 0
  have hc : T.card ≤ 2 * d ^ 2 := linearCount (by positivity)
  have hs : S * conj S = ∑ x ∈ T, ψ (u * d ^ 2 * x ^ 2 + l * x) * n := by
    calc
      _ = ∑ t, ∑ x, ψ (F (x + t) - F t) := by
        unfold S
        rw [map_sum, mul_sum]
        refine sum_congr rfl fun t _ ↦ ?_
        rw [← Equiv.sum_comp (Equiv.addRight t) (fun x ↦ ψ (F x)), sum_mul]
        refine sum_congr rfl fun x _ ↦ ?_
        rw [AddChar.starComp_apply (by rw [ZMod.ringChar_zmod_n]; exact NeZero.pos n),
          AddChar.inv_apply, sub_eq_add_neg, ← AddChar.map_add_eq_mul]
        rfl
      _ = _ := by
        unfold T
        rw [sum_comm, sum_filter]
        refine sum_congr rfl fun x _ ↦ ?_
        have he (t : ZMod n) : F (x + t) - F t =
            u * d ^ 2 * x ^ 2 + l * x + t * (u * (((2 * d ^ 2 : ℕ) : ZMod n) * x)) := by
          unfold F
          push_cast
          ring
        simp_rw [he, AddChar.map_add_eq_mul, ← mul_sum]
        rw [AddChar.sum_mulShift _ hψ, ZMod.card]
        simp only [hu.mul_right_eq_zero, Nat.cast_ite, Nat.cast_zero, mul_ite, mul_zero]
  change ‖S‖ ≤ _
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq, show ‖S‖ * ‖S‖ = ‖S * conj S‖ by rw [norm_mul, Complex.norm_conj], hs]
  apply (norm_sum_le _ _).trans
  simp only [norm_mul, AddChar.norm_apply, Complex.norm_natCast, one_mul, sum_const, nsmul_eq_mul]
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  have hc' : (T.card : ℝ) ≤ 2 * (d : ℝ) ^ 2 := by exact_mod_cast hc
  gcongr
  nlinarith [sq_nonneg (d : ℝ)]

private lemma shiftZero (ψ : AddChar (ZMod n) ℂ) (hψ : ψ.IsPrimitive)
    (u w v : ZMod n) {d e : ℕ} (hn : n = d * (d * e))
    (hs : (∑ t : ZMod n, ψ (u * d ^ 2 * t ^ 2 + d * w * t + v)) ≠ 0) :
    ZMod.castHom (show d ∣ n from ⟨_, hn⟩) (ZMod d) w = 0 := by
  let F (t : ZMod n) := u * d ^ 2 * t ^ 2 + d * w * t + v
  have hz : (d : ZMod n) * (d * e) = 0 := by
    norm_cast
    exact (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_of_eq hn)
  have he (t : ZMod n) : F (t + e) = w * (d * e) + F t := by
    unfold F
    linear_combination (u * (2 * t + e)) * hz
  have h := Equiv.sum_comp (Equiv.addRight (e : ZMod n)) (fun t ↦ ψ (F t))
  change (∑ t, ψ (F (t + e))) = ∑ t, ψ (F t) at h
  simp only [he, AddChar.map_add_eq_mul, ← mul_sum] at h
  have h1 : ψ (w * (d * e)) = 1 := mul_right_cancel₀ hs (h.trans (one_mul _).symm)
  have h2 := (hψ.zmod_char_eq_one_iff n _).mp h1
  have he' : 0 < d * e := Nat.pos_of_ne_zero fun he' ↦ NeZero.ne n (by rw [hn, he', mul_zero])
  rw [← ZMod.natCast_zmod_val w, map_natCast, ZMod.natCast_eq_zero_iff]
  apply Nat.dvd_of_mul_dvd_mul_right he'
  rw [← hn, ← ZMod.natCast_eq_zero_iff]
  simpa using h2

end Shifts

section Lifts

variable {d q : ℕ} [NeZero d]

omit [NeZero d] in
private lemma sameResidue (hn : n = d * q) (x y : ZMod n)
    (hc : ZMod.castHom (show d ∣ n from ⟨q, hn⟩) (ZMod d) x =
      ZMod.castHom (show d ∣ n from ⟨q, hn⟩) (ZMod d) y)
    (hv : x.val / d = y.val / d) : x = y := by
  apply ZMod.val_injective
  have he : x.val % d = y.val % d := by
    change Nat.ModEq d x.val y.val
    rw [← ZMod.natCast_eq_natCast_iff]
    simpa only [ZMod.castHom_apply, ZMod.cast_eq_val] using hc
  exact (Nat.mod_add_div _ _).symm.trans (by rw [he, hv, Nat.mod_add_div])

private lemma countLifts (hn : n = d * q) (s : Finset (ZMod n)ˣ) (a b : ZMod n)
    (hb : IsUnit b)
    (hs : ∀ u ∈ s, ZMod.castHom (show d ∣ n from ⟨q, hn⟩) (ZMod d)
      (a - b * (u : ZMod n) ^ 2) = 0) :
    s.card ≤ Nat.card {x : ZMod d // x ^ 2 = 1} * q := by
  obtain h | ⟨v,hv⟩ := s.eq_empty_or_nonempty
  · simp [h]
  let π := ZMod.castHom (show d ∣ n from ⟨q, hn⟩) (ZMod d)
  have he (u : (ZMod n)ˣ) (hu : u ∈ s) : π (u : ZMod n) ^ 2 = π (v : ZMod n) ^ 2 := by
    apply (hb.map π).mul_left_cancel
    have h (w : (ZMod n)ˣ) (hw : w ∈ s) : π b * π (w : ZMod n) ^ 2 = π a := by
      symm
      simpa only [map_sub, map_mul, map_pow, sub_eq_zero] using hs w hw
    rw [h _ hu, h _ hv]
  let f (u : s) : {x : ZMod d // x ^ 2 = 1} × Fin q :=
    (⟨π (u.val : ZMod n) * π (↑v⁻¹ : ZMod n), by
      rw [mul_pow, he _ u.property, ← mul_pow, ← map_mul, Units.mul_inv, map_one, one_pow]⟩,
      ⟨(u.val : ZMod n).val / d, (Nat.div_lt_iff_lt_mul (NeZero.pos d)).mpr
        (by rw [mul_comm, ← hn]; exact ZMod.val_lt _)⟩)
  have hf : Function.Injective f := by
    intro x y hxy
    apply Subtype.ext
    apply Units.ext
    apply sameResidue hn
    · exact ((v⁻¹).isUnit.map π).mul_right_cancel
        (congrArg (fun z ↦ z.1.val) hxy)
    · exact congrArg (fun z ↦ z.2.val) hxy
  simpa [Nat.card_prod] using Nat.card_le_card_of_injective f hf

private def translate (c : ZMod n) (hc : c ^ 3 = 0) (u : (ZMod n)ˣ) : (ZMod n)ˣ :=
  let x := (↑u⁻¹ : ZMod n)
  let y := x - c * x ^ 2 + c ^ 2 * x ^ 3
  have he : ((u : ZMod n) + c) * y = 1 := by
    have h : (u : ZMod n) * x = 1 := Units.mul_inv u
    unfold y
    linear_combination (1 - c * x + c ^ 2 * x ^ 2) * h + x ^ 3 * hc
  ⟨u + c, y, he, (mul_comm _ _).trans he⟩

end Lifts

-- Average over translations by d * t. The inverse expansion stops at degree two since
-- n divides d³. Shifting t by e shows that only a = b * u² modulo d can contribute.
private lemma localShift (ψ : AddChar (ZMod n) ℂ) (hψ : ψ.IsPrimitive)
    (a b : ZMod n) (hb : IsUnit b) {d e : ℕ} [NeZero d] (hn : n = d * (d * e))
    (hd : n ∣ d ^ 3) (hr : Nat.card {x : ZMod d // x ^ 2 = 1} ≤ 4) :
    ‖ks ψ a b‖ ≤ 8 * Real.sqrt n := by
  let F (u : (ZMod n)ˣ) (t : ZMod n) :=
    ψ (b * (u : ZMod n) ^ 3 * d ^ 2 * t ^ 2 + d * (a - b * (u : ZMod n) ^ 2) * t +
      (a * (↑u⁻¹ : ZMod n) + b * (u : ZMod n)))
  have he (t : ZMod n) : (∑ u, F u t) = ks ψ a b := by
    have ht : ((d : ZMod n) * t) ^ 3 = 0 := by
      rw [mul_pow, ← Nat.cast_pow, (ZMod.natCast_eq_zero_iff _ _).mpr hd, zero_mul]
    let g (u : (ZMod n)ˣ) := translate ((d : ZMod n) * t) ht u⁻¹
    have hg : Function.Injective g := by
      intro u v eq
      apply inv_injective
      apply Units.ext
      have h : (↑u⁻¹ : ZMod n) + d * t = (↑v⁻¹ : ZMod n) + d * t := congrArg Units.val eq
      exact add_right_cancel h
    unfold ks
    conv_rhs =>
      rw [← Equiv.sum_comp (Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg))]
    refine sum_congr rfl fun u _ ↦ ?_
    change F u t = ψ (a * ((↑u⁻¹ : ZMod n) + d * t) +
      b * ((↑(u⁻¹)⁻¹ : ZMod n) - d * t * (↑(u⁻¹)⁻¹ : ZMod n) ^ 2 +
        ((d : ZMod n) * t) ^ 2 * (↑(u⁻¹)⁻¹ : ZMod n) ^ 3))
    rw [inv_inv]
    unfold F
    congr 1
    ring
  let s := univ.filter fun u ↦ (∑ t, F u t) ≠ 0
  have hcard : s.card ≤ 4 * (d * e) := by
    refine (countLifts hn s a b hb ?_).trans (Nat.mul_le_mul_right _ hr)
    intro u hu
    exact shiftZero ψ hψ (b * (u : ZMod n) ^ 3) _ _ hn (mem_filter.mp hu).2
  have heq : (n : ℂ) * ks ψ a b = ∑ u ∈ s, ∑ t, F u t := by
    unfold s
    rw [sum_filter]
    have hz (z : ℂ) : (if z ≠ 0 then z else 0) = z := by split <;> grind
    simp_rw [hz]
    rw [sum_comm]
    simp_rw [he]
    simp [ZMod.card]
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast NeZero.pos n
  apply le_of_mul_le_mul_left _ hn0
  rw [show (n : ℝ) * ‖ks ψ a b‖ = ‖(n : ℂ) * ks ψ a b‖ by simp, heq]
  calc
    _ ≤ ∑ _u ∈ s, 2 * (d : ℝ) * Real.sqrt n := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun u _ ↦ ?_)
      exact quadraticSum ψ hψ _ _ _ (hb.mul (u.isUnit.pow 3)) (NeZero.pos d)
    _ ≤ (4 * (d * e) : ℝ) * (2 * d * Real.sqrt n) := by
      rw [sum_const, nsmul_eq_mul]
      gcongr
      exact_mod_cast hcard
    _ = _ := by
      have h : (n : ℝ) = d * ((d : ℝ) * e) := by exact_mod_cast hn
      linear_combination -(8 * Real.sqrt n) * h

private lemma swapKS (ψ : AddChar (ZMod n) ℂ) (a b : ZMod n) :
    ks ψ a b = ks ψ b a := by
  unfold ks
  rw [← Equiv.sum_comp (Equiv.inv (ZMod n)ˣ) (fun u : (ZMod n)ˣ ↦
    ψ (a * (u : ZMod n) + b * (↑u⁻¹ : ZMod n)))]
  exact sum_congr rfl fun u _ ↦ by simp [add_comm]

private lemma trivialKS (ψ : AddChar (ZMod n) ℂ) (a b : ZMod n) :
    ‖ks ψ a b‖ ≤ n := by
  refine (norm_sum_le _ _).trans ?_
  simp [AddChar.norm_apply, ZMod.card_units_eq_totient, Nat.totient_le]

private lemma primeKS {p : ℕ} [Fact p.Prime] (ψ : AddChar (ZMod p) ℂ) (hψ : ψ.IsPrimitive)
    (a b : ZMod p) (hb : IsUnit b) : ‖ks ψ a b‖ ≤ 4 * Real.sqrt p := by
  by_cases hp : p = 2
  · apply (trivialKS _ _ _).trans
    rw [hp]
    norm_num
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  have he : ks ψ b a = fieldSum ψ b a := by
    unfold ks fieldSum
    symm
    rw [← sum_filter_of_ne (p := fun x : ZMod p ↦ x ≠ 0) (by
      intro x _ hx he
      simp [he] at hx)]
    symm
    refine sum_bij (fun u _ ↦ (u : ZMod p)) (fun u _ ↦ mem_filter.mpr ⟨mem_univ _, u.ne_zero⟩)
      (fun _ _ _ _ h ↦ Units.ext h) ?_ ?_
    · exact fun x hx ↦ ⟨Units.mk0 x (mem_filter.mp hx).2, mem_univ _, rfl⟩
    · intro u _
      rw [ite_eq_right u.ne_zero, div_eq_mul_inv, Units.val_inv_eq_inv_val]
  have hne : ψ ≠ 1 := by
    have h := hψ (one_ne_zero : (1 : ZMod p) ≠ 0)
    rwa [AddChar.mulShift_one] at h
  rw [swapKS, he]
  exact (primeFieldBound ψ hp hne b a hb.ne_zero).trans (by gcongr; norm_num)

private lemma powerKSUnit {p : ℕ} [Fact p.Prime] (r : ℕ)
    (ψ : AddChar (ZMod (p ^ (r + 1))) ℂ) (hψ : ψ.IsPrimitive)
    (a b : ZMod (p ^ (r + 1))) (hb : IsUnit b) :
    ‖ks ψ a b‖ ≤ ((r : ℝ) + 2) ^ 2 * Real.sqrt ↑(p ^ (r + 1) : ℕ) := by
  have hp := (Fact.out : p.Prime)
  cases r with
  | zero =>
    have hh : ∀ {m : ℕ} [NeZero m], m = p → ∀ χ : AddChar (ZMod m) ℂ, χ.IsPrimitive →
        ∀ x y : ZMod m, IsUnit y → ‖ks χ x y‖ ≤ 4 * Real.sqrt m := by
      rintro m _ rfl
      exact primeKS
    simpa only [Nat.cast_zero, zero_add, show (2 : ℝ) ^ 2 = 4 by norm_num] using
      hh (m := p ^ (0 + 1)) (pow_one p) ψ hψ a b hb
  | succ r =>
    let i := (r + 2) / 2
    have hi : i ≠ 0 := by unfold i; omega
    have he : p ^ (r + 2) = p ^ i * (p ^ i * p ^ ((r + 2) % 2)) := by
      rw [← pow_add, ← pow_add]
      congr 1
      unfold i
      omega
    have hd : p ^ (r + 2) ∣ (p ^ i) ^ 3 := by
      rw [← pow_mul]
      exact pow_dvd_pow _ (by unfold i; omega)
    have hr : Nat.card {x : ZMod (p ^ i) // x ^ 2 = 1} ≤ 4 := by
      rw [ZMod.card_sq_eq_one_all (pow_ne_zero _ hp.ne_zero),
        Nat.primeFactors_prime_pow hi hp, hp.factorization_pow]
      by_cases h : p = 2
      · subst p
        simp only [erase_singleton, card_empty, pow_zero, mul_one]
        split_ifs <;> decide
      · simp [Ne.symm h]
    refine (localShift ψ hψ a b hb he hd hr).trans ?_
    gcongr
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) r]

private lemma lowerChar {m p : ℕ} [NeZero m] (hp : 0 < p) (hn : n = m * p)
    (ψ : AddChar (ZMod n) ℂ) (hψ : ψ.IsPrimitive) :
    ∃ χ : AddChar (ZMod m) ℂ, χ.IsPrimitive ∧ ∀ x : ZMod n,
      χ (ZMod.castHom (show m ∣ n from ⟨p, hn⟩) (ZMod m) x) = ψ (p * x) := by
  have he (k : ℕ) : ψ (p : ZMod n) ^ k = ψ (p * (k : ZMod n)) := by
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_comm]
  have h : ψ (p : ZMod n) ^ m = 1 := by
    rw [he, mul_comm, ← Nat.cast_mul, ← hn, ZMod.natCast_self, AddChar.map_zero_eq_one]
  let χ := AddChar.zmodChar m h
  have hc (k : ℕ) : χ k = ψ (p * (k : ZMod n)) := (AddChar.zmodChar_apply' h k).trans (he k)
  refine ⟨χ, AddChar.zmod_char_primitive_of_eq_one_only_at_zero _ _ ?_, ?_⟩
  · intro x hx
    rw [← ZMod.natCast_zmod_val x, hc, hψ.zmod_char_eq_one_iff n, ← Nat.cast_mul,
      ZMod.natCast_eq_zero_iff, hn, mul_comm p] at hx
    rw [← ZMod.natCast_zmod_val x, ZMod.natCast_eq_zero_iff]
    exact Nat.dvd_of_mul_dvd_mul_right hp hx
  · intro x
    rw [← ZMod.natCast_zmod_val x, map_natCast, hc]

-- When p divides both coefficients, group units by their reductions modulo n / p.
-- Each fiber has the same size as the kernel, which has at most p elements.
private lemma lowerKS {m p : ℕ} [NeZero m] (hp : 0 < p) (hn : n = m * p)
    (ψ : AddChar (ZMod n) ℂ) (hψ : ψ.IsPrimitive) (k l : ℕ) :
    ∃ χ : AddChar (ZMod m) ℂ, χ.IsPrimitive ∧
      ‖ks ψ ↑(p * k) ↑(p * l)‖ ≤ p * ‖ks χ k l‖ := by
  obtain ⟨χ,hχ,hc⟩ := lowerChar hp hn ψ hψ
  let h : m ∣ n := ⟨p, hn⟩
  let π := ZMod.unitsMap h
  let G (v : (ZMod m)ˣ) := χ (k * (v : ZMod m) + l * (↑v⁻¹ : ZMod m))
  have hf : ks ψ ↑(p * k) ↑(p * l) = ∑ u, G (π u) := by
    refine sum_congr rfl fun u _ ↦ ?_
    unfold G
    rw [← map_inv]
    have hv (v : (ZMod n)ˣ) : (π v : ZMod m) = ZMod.castHom h (ZMod m) (v : ZMod n) := rfl
    rw [hv, hv, ← map_natCast (ZMod.castHom h (ZMod m)) k,
      ← map_natCast (ZMod.castHom h (ZMod m)) l, ← map_mul, ← map_mul, ← map_add, hc]
    push_cast
    congr 1
    ring
  have hker : Nat.card π.ker ≤ p := by
    let g (u : π.ker) : Fin p := ⟨(u.val : ZMod n).val / m,
      (Nat.div_lt_iff_lt_mul (NeZero.pos m)).mpr
        (by rw [mul_comm, ← hn]; exact ZMod.val_lt _)⟩
    have hg : Function.Injective g := by
      intro u v he
      apply Subtype.ext
      apply Units.ext
      apply sameResidue hn
      · exact congrArg Units.val ((MonoidHom.mem_ker.mp u.property).trans
          (MonoidHom.mem_ker.mp v.property).symm)
      · exact congrArg Fin.val he
    simpa using Nat.card_le_card_of_injective g hg
  have he : (∑ u, G (π u)) = (Nat.card π.ker : ℂ) * ks χ k l := by
    rw [← sum_fiberwise_of_maps_to (fun u (_ : u ∈ univ) ↦ mem_univ (π u)), ks, mul_sum]
    refine sum_congr rfl fun v _ ↦ ?_
    obtain ⟨w, rfl⟩ := ZMod.unitsMap_surjective h v
    have hcard : #{u | π u = π w} = Nat.card π.ker := by
      rw [← Nat.card_congr (π.fiberEquivKer w)]
      change _ = Nat.card {u // π u = π w}
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    change _ = _ * G (π w)
    rw [← hcard, ← nsmul_eq_mul, ← sum_const]
    exact sum_congr rfl fun u hu ↦ congrArg G (mem_filter.mp hu).2
  refine ⟨χ, hχ, ?_⟩
  rw [hf, he, norm_mul, Complex.norm_natCast]
  gcongr

private lemma powerKS {p : ℕ} [Fact p.Prime] (r : ℕ)
    (ψ : AddChar (ZMod (p ^ r)) ℂ) (hψ : ψ.IsPrimitive) (k l : ℕ) :
    ‖ks ψ k l‖ ≤ ((r : ℝ) + 1) ^ 2 * Real.sqrt ↑(p ^ r : ℕ) *
      Real.sqrt ((p ^ r).gcd k) := by
  have hp := (Fact.out : p.Prime)
  induction r generalizing k l with
  | zero =>
    apply (trivialKS _ _ _).trans
    simp
  | succ r ih =>
    have hge : 1 ≤ Real.sqrt ((p ^ (r + 1)).gcd k) := by
      have h : 1 ≤ (p ^ (r + 1)).gcd k := Nat.gcd_pos_of_pos_left _ (pow_pos hp.pos _)
      exact Real.one_le_sqrt.mpr (by exact_mod_cast h)
    have hu : ‖ks ψ k l‖ ≤ ((r : ℝ) + 2) ^ 2 * Real.sqrt ↑(p ^ (r + 1) : ℕ) →
        ‖ks ψ k l‖ ≤ ((↑(r + 1 : ℕ) : ℝ) + 1) ^ 2 * Real.sqrt ↑(p ^ (r + 1) : ℕ) *
          Real.sqrt ((p ^ (r + 1)).gcd k) := by
      rw [Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two]
      exact fun h ↦ h.trans (le_mul_of_one_le_right (by positivity) hge)
    by_cases hl : p ∣ l
    · by_cases hk : p ∣ k
      · obtain ⟨k, rfl⟩ := hk
        obtain ⟨l, rfl⟩ := hl
        obtain ⟨χ,hχ,hc⟩ := lowerKS hp.pos (pow_succ p r) ψ hψ k l
        refine hc.trans ((mul_le_mul_of_nonneg_left (ih χ hχ k l) (Nat.cast_nonneg p)).trans ?_)
        rw [pow_succ' p r, Nat.gcd_mul_left, Nat.cast_mul, Nat.cast_mul,
          Real.sqrt_mul (Nat.cast_nonneg p), Real.sqrt_mul (Nat.cast_nonneg p)]
        calc
          _ = ((r : ℝ) + 1) ^ 2 * (Real.sqrt p * Real.sqrt ↑(p ^ r : ℕ)) *
              (Real.sqrt p * Real.sqrt ((p ^ r).gcd k)) := by
            linear_combination -(((r : ℝ) + 1) ^ 2 * Real.sqrt ↑(p ^ r : ℕ) *
              Real.sqrt ((p ^ r).gcd k)) * Real.sq_sqrt (Nat.cast_nonneg p)
          _ ≤ _ := by gcongr; omega
      · apply hu
        rw [swapKS]
        exact powerKSUnit r ψ hψ _ _ ((ZMod.isUnit_natCast_iff_not_dvd_pow hp (by omega)).mpr hk)
    · exact hu (powerKSUnit r ψ hψ _ _
        ((ZMod.isUnit_natCast_iff_not_dvd_pow hp (by omega)).mpr hl))

private lemma crtKS {m : ℕ} [NeZero m] (h : m.Coprime n)
    (ψ : AddChar (ZMod (m * n)) ℂ) (hψ : ψ.IsPrimitive) (k l : ℕ) :
    ∃ χ : AddChar (ZMod m) ℂ, ∃ θ : AddChar (ZMod n) ℂ,
      χ.IsPrimitive ∧ θ.IsPrimitive ∧ ks ψ k l = ks χ k l * ks θ k l := by
  let e := ZMod.chineseRemainder h
  let f : ZMod m →+ ZMod (m * n) :=
    { toFun := fun x ↦ e.symm (x, 0)
      map_zero' := map_zero e.symm
      map_add' := fun x y ↦ by rw [← map_add]; simp }
  let g : ZMod n →+ ZMod (m * n) :=
    { toFun := fun y ↦ e.symm (0, y)
      map_zero' := map_zero e.symm
      map_add' := fun x y ↦ by rw [← map_add]; simp }
  let χ := ψ.compAddMonoidHom f
  let θ := ψ.compAddMonoidHom g
  refine ⟨χ,θ, AddChar.zmod_char_primitive_of_eq_one_only_at_zero _ _ ?_,
    AddChar.zmod_char_primitive_of_eq_one_only_at_zero _ _ ?_, ?_⟩
  · intro x hx
    have hz : e.symm (x, 0) = 0 := (hψ.zmod_char_eq_one_iff _ _).mp hx
    simpa using congrArg (fun z ↦ (e z).1) hz
  · intro y hy
    have hz : e.symm (0, y) = 0 := (hψ.zmod_char_eq_one_iff _ _).mp hy
    simpa using congrArg (fun z ↦ (e z).2) hz
  have splitψ (x : ZMod (m * n)) : ψ x = χ (e x).1 * θ (e x).2 := by
    change ψ x = ψ (e.symm ((e x).1, 0)) * ψ (e.symm (0, (e x).2))
    rw [← AddChar.map_add_eq_mul, ← map_add]
    simp
  let E := (Units.mapEquiv e.toMulEquiv).trans MulEquiv.prodUnits
  rw [ks, ks, ks, sum_mul_sum, ← Fintype.sum_prod_type', ← E.toEquiv.sum_comp]
  refine sum_congr rfl fun u _ ↦ ?_
  rw [splitψ, map_add, map_mul, map_mul, map_natCast, map_natCast]
  have hv (v : (ZMod (m * n))ˣ) : e (v : ZMod (m * n)) =
      ((E v).1.val, (E v).2.val) := rfl
  rw [hv, hv, map_inv]
  rfl

private lemma allKS (n : ℕ) [hn : NeZero n] (ψ : AddChar (ZMod n) ℂ)
    (hψ : ψ.IsPrimitive) (k l : ℕ) :
    ‖ks ψ k l‖ ≤ (n.divisors.card : ℝ) ^ 2 * Real.sqrt n * Real.sqrt (n.gcd k) := by
  revert hn
  induction n using Nat.recOnPrimeCoprime with
  | zero =>
    intro h
    exact (h.out rfl).elim
  | prime_pow p r hp =>
    intro _
    let instLocalAuto9 : Fact p.Prime := ⟨hp⟩
    have hcard : (p ^ r).divisors.card = r + 1 := by
      by_cases h : r = 0
      · simp [h]
      rw [Nat.card_divisors (pow_ne_zero _ hp.ne_zero), Nat.primeFactors_prime_pow h hp,
        prod_singleton, Nat.factorization_pow_self hp]
    rw [hcard, Nat.cast_add, Nat.cast_one]
    exact powerKS r ψ hψ k l
  | coprime a b ha hb h ih₁ ih₂ =>
    intro _
    let instLocalAuto10 : NeZero a := ⟨by omega⟩
    let instLocalAuto11 : NeZero b := ⟨by omega⟩
    obtain ⟨χ,θ,hχ,hθ,he⟩ := crtKS h ψ hψ k l
    have hc : (a.gcd k).Coprime (b.gcd k) := by
      rw [Nat.gcd_comm a, Nat.gcd_comm b]
      exact h.gcd_both k k
    have hg : a.gcd k * b.gcd k ∣ (a * b).gcd k :=
      Nat.dvd_gcd (Nat.mul_dvd_mul (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_left ..))
        (hc.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_right ..) (Nat.gcd_dvd_right ..))
    have hle := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left k (by positivity : 0 < a * b)) hg
    rw [he, norm_mul, h.card_divisors_mul]
    refine (mul_le_mul (ih₁ χ hχ) (ih₂ θ hθ) (norm_nonneg _) (by positivity)).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (Nat.cast_le.mpr hle)) (by positivity))
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg a),
      Real.sqrt_mul (Nat.cast_nonneg (a.gcd k))]
    exact le_of_eq (by ring)

@[expose] public section

/-- **Explicit estimate for the modular product sum $S_2(n, m)$.** Let $\varphi$ be Euler's
totient function, $\tau(n)$ the number of divisors of $n$,
$\sigma_{1/2}(n) = \sum_{d \mid n} \sqrt{d}$ and $S_2(n, m)$ the modular product sum. For all
natural numbers $n \ge 2$ and $m$ with $\gcd(m, n) = 1$,

$$\left| S_2(n, m) - \frac{n^2 \varphi(n)}{4} \right| \le
n^2 \sigma_{1/2}(n) \bigl(\tau(n) \log(en)\bigr)^2 + \frac{n \varphi(n)}{4}.$$

Source: O. Bordellès and L. Tóth, *Mean Values of the Product of an Integer and Its Modular
Inverse*, INTEGERS 24 (2024), Article A33, Theorem 3. -/
public theorem modularProductSum_two_explicit_estimate {n m : ℕ} (hn : 2 ≤ n)
    (hmn : Nat.Coprime m n) :
    |(modularProductSum 2 n m : ℝ) - (n : ℝ) ^ 2 * n.totient / 4| ≤
      (n : ℝ) ^ 2 * (∑ d ∈ n.divisors, Real.sqrt d) *
          ((n.divisors.card : ℝ) * Real.log (Real.exp 1 * n)) ^ 2 +
        n * n.totient / 4
    := by
  apply estimateOfBound hn hmn
  intro _ k b
  have h := allKS n ZMod.stdAddChar (ZMod.isPrimitive_stdAddChar n) k b.val
  rw [ZMod.natCast_zmod_val] at h
  exact h.trans (by
    rw [mul_assoc (4 : ℝ), mul_assoc (4 : ℝ)]
    exact le_mul_of_one_le_left (by positivity) (by norm_num))

end

end MetaMathlibExt
