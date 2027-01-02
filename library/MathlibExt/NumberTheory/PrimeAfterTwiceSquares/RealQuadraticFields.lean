/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.NumberTheory.NumberField.Norm
public import Mathlib.NumberTheory.NumberField.Units.Regulator
public import MathlibExt.NumberTheory.NumberField.QuadraticRingOfIntegers
public import MathlibExt.NumberTheory.PrimeAfterTwiceSquares.IdealClasses
import Mathlib.Algebra.QuadraticAlgebra.NormDeterminant
import Mathlib.Algebra.QuadraticAlgebra.Rat
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The field bounds for prime shifts by twice a square

If `n > 2` and `n - 2*x^2` is prime for every `x : ℕ` with `2*x^2 < n`, there is a real
quadratic field of discriminant `8n` with class number `h ≤ 2` and regulator `R ≤ log(4n + 2)`.
-/

namespace MathlibExt.NumberTheory.TwiceSquareShifts

section

open NumberField QuadraticAlgebra Module
open scoped NumberField Real

private theorem squarefree_twice {n : ℕ} (hp : n.Prime) (ho : n ≠ 2) :
    Squarefree (2 * (n : ℤ)) := by
  have hco : Nat.Coprime 2 n := Nat.prime_two.coprime_iff_not_dvd.mpr
    (fun hd => ho ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1 hd).symm)
  rw [← Int.squarefree_natAbs]
  simpa [Int.natAbs_mul] using Nat.squarefree_mul_iff.mpr
    ⟨hco, Nat.prime_two.squarefree, hp.squarefree⟩

private theorem field_model {n : ℕ} (hp : n.Prime) (ho : n ≠ 2) :
    ∃ (K : Type) (_field : Field K) (_nf : NumberField K) (θ : 𝓞 K) (σ : K →+* ℝ),
      finrank ℚ K = 2 ∧ discr K = 8 * n ∧ θ ^ 2 = 2 * n ∧ σ (θ : K) = √(2 * n) ∧
      ∀ a : ℤ, Algebra.norm ℤ ((a : 𝓞 K) + θ) = a ^ 2 - 2 * n := by
  have hsf := squarefree_twice hp ho
  have hns : ¬ IsSquare (2 * (n : ℚ)) := by
    intro h
    have hz := Rat.isSquare_intCast_iff.mp
      (show IsSquare (((2 * (n : ℤ) : ℤ) : ℚ)) by exact_mod_cast h)
    obtain ⟨z, e⟩ := hz
    have hu : IsUnit z := hsf z (e ▸ dvd_rfl)
    rcases Int.isUnit_iff.mp hu with h | h <;> rw [h] at e <;> nlinarith [hp.two_le]
  let d : ℚ := 2 * n
  let f : Fact (∀ t : ℚ, t ^ 2 ≠ d + 0 * t) := ⟨fun t h => hns ⟨t, by simpa [d, sq] using h.symm⟩⟩
  let K := QuadraticAlgebra ℚ d 0
  let nf : NumberField K := {}
  let w : K := QuadraticAlgebra.omega
  have hK : finrank ℚ K = 2 := QuadraticAlgebra.finrank_eq_two d 0
  have hw : w ^ 2 = 2 * n := by
    change (QuadraticAlgebra.omega : QuadraticAlgebra ℚ d 0) ^ 2 = _
    rw [omega_pow_two_eq_add, zero_smul, add_zero, ← Algebra.algebraMap_eq_smul_one]; simp [d]
  have hi : IsIntegral ℤ w := by
    apply IsIntegral.of_pow (n := 2) (by decide)
    rw [hw]
    exact (isIntegral_natCast 2).mul (isIntegral_natCast n)
  let θ : 𝓞 K := ⟨w, hi⟩
  have ht : θ ^ 2 = 2 * n := by
    apply RingOfIntegers.ext
    change (algebraMap (𝓞 K) K) (θ ^ 2) = (algebraMap (𝓞 K) K) (2 * (n : 𝓞 K))
    rw [map_pow, map_mul, map_ofNat, map_natCast]
    exact hw
  have hd : discr K = 8 * n := by
    have hm : (2 * (n : ℤ)) % 4 ≠ 1 := by omega
    have h := discr_eq_of_sq_eq hK (m := 2 * n) (by simpa using hw) hsf (by omega)
    rw [ite_eq_right hm] at h; rw [h]; ring
  let s := √(2 * (n : ℝ))
  have hs : s * s = d • (1 : ℝ) + (0 : ℚ) • s := by
    rw [← sq, Real.sq_sqrt (by positivity)]; simp [d, Algebra.smul_def]
  let σ : K →ₐ[ℚ] ℝ := QuadraticAlgebra.lift ⟨s, hs⟩
  refine ⟨K, inferInstance, nf, θ, σ.toRingHom, hK, hd, ht, ?_, ?_⟩
  · change σ w = s
    rw [show σ w = (w.re : ℚ) • (1 : ℝ) + (w.im : ℚ) • s from
      QuadraticAlgebra.lift_apply_apply (a := d) (b := 0) ⟨s, hs⟩ w]
    change (0 : ℚ) • (1 : ℝ) + (1 : ℚ) • s = s
    simp
  · intro a
    apply Int.cast_injective (α := ℚ)
    rw [Algebra.coe_norm_int]
    change Algebra.norm ℚ ((a : K) + w) = _
    rw [Algebra.norm_apply]
    change LinearMap.det (DistribSMul.toLinearMap ℚ K ((a : K) + w)) = _
    rw [QuadraticAlgebra.det_toLinearMap_eq_norm, QuadraticAlgebra.norm_def]
    have hzre : ((a : K) + w).re = (a : ℚ) := by
      change ((a : ℚ) + 0) = _
      rw [add_zero]
    have hzim : ((a : K) + w).im = (1 : ℚ) := by
      change (0 : ℚ) + 1 = 1
      rw [zero_add]
    rw [hzre, hzim]
    push_cast; dsimp [d]; ring

end

section

open NumberField NumberField.InfinitePlace NumberField.Units
open scoped NumberField

private theorem regulator_le_log {K : Type*} [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) (hr : ∀ w : InfinitePlace K, w.IsReal)
    (u : (𝓞 K)ˣ) (w : InfinitePlace K) (hu : 1 < w (u : K)) :
    regulator K ≤ Real.log (w (u : K)) := by
  classical
  let noComplex : IsEmpty {v : InfinitePlace K // v.IsComplex} :=
    ⟨fun v => (not_isReal_iff_isComplex.mpr v.2) (hr v)⟩
  have hc : nrComplexPlaces K = 0 := Fintype.card_eq_zero
  have hn : Fintype.card (InfinitePlace K) = 2 := by
    rw [card_eq_nrRealPlaces_add_nrComplexPlaces, hc, add_zero]
    simpa [hc] using (card_add_two_mul_card_eq_rank K).trans hK
  have hk : rank K = 1 := by simp [rank, hn]
  let many : Nontrivial (InfinitePlace K) := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨v, hv⟩ := exists_ne w
  have hcard : Fintype.card {z : InfinitePlace K // z ≠ v} = 1 := by
    rw [Fintype.card_subtype_compl (· = v), hn]; simp
  let remaining : Unique {z : InfinitePlace K // z ≠ v} :=
    { default := ⟨w, hv.symm⟩,
      uniq := fun z => (Fintype.card_le_one_iff_subsingleton.mp hcard.le).elim z _ }
  let U : Fin (rank K) → (𝓞 K)ˣ := fun _ => u
  let e := Fintype.equivOfCardEq (α := {z : InfinitePlace K // z ≠ v}) (β := Fin (rank K))
    (by rw [hcard, Fintype.card_fin, hk])
  have hd := regOfFamily_eq_det U v e
  rw [Matrix.det_unique] at hd
  change regOfFamily U = |(mult w : ℝ) * Real.log (w (u : K))| at hd
  rw [(hr w).mult_eq_one, Nat.cast_one, one_mul, abs_of_pos (Real.log_pos hu)] at hd
  have hindex := regOfFamily_div_regulator U
  rw [hd] at hindex
  let i := (Subgroup.closure (Set.range U) ⊔ torsion K).index
  have hi : 0 < (i : ℝ) := hindex ▸ div_pos (Real.log_pos hu) (regulator_pos K)
  have hin : 1 ≤ i := Nat.one_le_iff_ne_zero.mpr (by exact_mod_cast hi.ne')
  have hlow : 1 ≤ Real.log (w (u : K)) / regulator K := hindex ▸ (by exact_mod_cast hin)
  simpa using (le_div_iff₀ (regulator_pos K)).mp hlow

end

section

private theorem unit_size {n t : ℝ} (hn : 0 < n) (ht : 0 ≤ t) (h : t ^ 2 = 2 * n + 2) :
    4 * n + 1 < (t ^ 2 - 1) + t * √(2 * n) ∧
      (t ^ 2 - 1) + t * √(2 * n) < 4 * n + 2 := by
  have hs := Real.sq_sqrt (show 0 ≤ 2 * n by linarith)
  have hs' := Real.sqrt_nonneg (2 * n)
  have H : (t * √(2 * n)) ^ 2 = (2 * n + 2) * (2 * n) := by rw [mul_pow, h, hs]
  have hpos := mul_nonneg ht hs'
  constructor
  · have hL : 2 * n < t * √(2 * n) := by
      by_contra! hc
      nlinarith [mul_nonneg (sub_nonneg.mpr hc) (show 0 ≤ 2 * n + t * √(2 * n) by linarith)]
    linarith
  · have hU : t * √(2 * n) < 2 * n + 1 := by
      by_contra! hc
      nlinarith [mul_nonneg (sub_nonneg.mpr hc) (show 0 ≤ 2 * n + 1 + t * √(2 * n) by linarith)]
    linarith

end

section

open NumberField InfinitePlace Units
open scoped NumberField Real

variable {K : Type*} [Field K] [NumberField K]

private theorem real_signature {n : ℕ} (hn : 0 < n) (hk : Module.finrank ℚ K = 2)
    (hd : discr K = 8 * n) : nrComplexPlaces K = 0 := by
  have h := card_add_two_mul_card_eq_rank K
  rw [hk] at h
  by_contra! hc
  have hone : nrComplexPlaces K = 1 := by omega
  have he := sign_discr K
  rw [hd, hone, pow_one, Int.sign_eq_one_of_pos (by positivity)] at he
  norm_num at he

private theorem unit_witness {n : ℕ} (hn : 2 < n) (θ : 𝓞 K) (hθ : θ ^ 2 = 2 * n)
    (σ : K →+* ℝ) (hσ : σ (θ : K) = √(2 * n))
    (hs : ∀ x : ℕ, 2 * x ^ 2 < n → (n - 2 * x ^ 2).Prime) :
    ∃ u : (𝓞 K)ˣ, 1 < σ (u : K) ∧ σ (u : K) ≤ 4 * n + 2 := by
  let ι := σ.comp (algebraMap (𝓞 K) K)
  have he : ι θ = √(2 * n) := hσ
  have hn' : (2 : ℝ) < n := by exact_mod_cast hn
  rcases near_square_of_prime_shifts hn hs with ⟨t, ht⟩ | ⟨t, ht⟩
  · let a := (t : 𝓞 K)
    have h : θ ^ 2 = a ^ 2 + 1 := by rw [hθ]; dsimp [a]; exact_mod_cast ht
    have hm : (a + θ) * (θ - a) = 1 := by linear_combination h
    let u : (𝓞 K)ˣ := ⟨a + θ, θ - a, hm, (mul_comm _ _).trans hm⟩
    have hu : σ (u : K) = t + √(2 * n) := by
      change ι (a + θ) = _
      rw [map_add, he]; simp [a]
    have ht' : 2 * (n : ℝ) = (t : ℝ) ^ 2 + 1 := by exact_mod_cast ht
    have hsqr := Real.sq_sqrt (by positivity : 0 ≤ 2 * (n : ℝ))
    have hspos : 1 < √(2 * (n : ℝ)) := (Real.lt_sqrt (by norm_num)).2 (by nlinarith)
    refine ⟨u, ?_, ?_⟩ <;> rw [hu]
    · linarith [Nat.cast_nonneg (α := ℝ) t]
    · nlinarith [sq_nonneg ((t : ℝ) - 1), sq_nonneg (√(2 * (n : ℝ)) - 1)]
  · let a := (t : 𝓞 K)
    have ht' : a ^ 2 = 2 * (n : 𝓞 K) + 2 := by dsimp [a]; exact_mod_cast ht.symm
    have hh : θ ^ 2 = a ^ 2 - 2 := by rw [ht', hθ]; ring
    have hm : ((a ^ 2 - 1) + a * θ) * ((a ^ 2 - 1) - a * θ) = 1 := by
      calc _ = (a ^ 2 - 1) ^ 2 - a ^ 2 * θ ^ 2 := by ring
           _ = 1 := by rw [hh]; ring
    let u : (𝓞 K)ˣ := ⟨_, _, hm, (mul_comm _ _).trans hm⟩
    have hu : σ (u : K) = ((t : ℝ) ^ 2 - 1) + t * √(2 * n) := by
      change ι ((a ^ 2 - 1) + a * θ) = _
      simp [map_add, map_sub, map_mul, map_pow, he, a]
    have htR : (t : ℝ) ^ 2 = 2 * n + 2 := by exact_mod_cast ht.symm
    have h := unit_size (n := (n : ℝ)) (by linarith) (Nat.cast_nonneg t) htR
    rw [← hu] at h
    exact ⟨u, by linarith [h.1], h.2.le⟩

/-- If `n > 2` and every positive `n - 2*x^2` is prime for natural `x`, there is a real
quadratic field of discriminant `8*n`, class number at most two, and regulator at most
`log (4*n + 2)`. -/
public theorem exists_quadratic_field_of_prime_shifts {n : ℕ} (hn : 2 < n)
    (hs : ∀ x : ℕ, 2 * x ^ 2 < n → (n - 2 * x ^ 2).Prime) :
    ∃ (K : Type) (_field : Field K) (_nf : NumberField K), Module.finrank ℚ K = 2 ∧
      discr K = 8 * n ∧ nrComplexPlaces K = 0 ∧ classNumber K ≤ 2 ∧
      regulator K ≤ Real.log (4 * n + 2) := by
  have hp : n.Prime := by simpa using hs 0 (by simpa using (show 0 < n by omega))
  obtain ⟨K, fieldK, nf, θ, σ, hk, hd, ht, he, hN⟩ := field_model hp (by omega)
  have hc := real_signature hp.pos hk hd
  have hr := (nrComplexPlaces_eq_zero_iff.mp hc).isReal
  obtain ⟨u, hu, hb⟩ := unit_witness hn θ ht σ he hs
  let w := InfinitePlace.mk (Complex.ofRealHom.comp σ)
  have hw : w (u : K) = σ (u : K) := by
    change ‖((σ (u : K) : ℝ) : ℂ)‖ = _
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  refine ⟨K, fieldK, nf, hk, hd, hc, classNumber_le_two_of_prime_shifts hk hd hc θ ht hN hs, ?_⟩
  have hh := regulator_le_log hk hr u w (hw ▸ hu)
  rw [hw] at hh
  exact hh.trans (Real.log_le_log (by linarith) hb)

end

end MathlibExt.NumberTheory.TwiceSquareShifts
