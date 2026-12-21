/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Protocols.LatticeFolding.StrongSamplingSet
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Relaxed binding of Ajtai commitments

For a prime modulus `q > 2`, a finite strong sampling set, and a bound `B > 0`, two relaxed
openings with distinct cross-products yield a nonzero modular kernel vector with the stated
strict norm bound. Centering a modular reduction cannot increase the integral coefficient norm;
this comparison and the multiplication operator bound control extraction. Event inclusion then
transfers the supplied Module-SIS success bound under the caller's admissibility closure.

Sources: Dan Boneh and Binyi Chen, *LatticeFold: A Lattice-Based Folding Scheme and Its
Applications to Succinct Proof Systems*, ASIACRYPT 2025, IACR ePrint 2024/257; and
*LatticeFold+: Faster, Simpler, Shorter Lattice-Based Folding for Succinct Proof Systems*,
CRYPTO 2025, IACR ePrint 2025/247.
-/

@[expose] public section

open Polynomial
open scoped NNReal ENNReal

namespace Cslib.Crypto.Protocols.LatticeFolding

/-- The modular power-of-two cyclotomic ring used by the commitment. -/
abbrev AjtaiRing (q j : ℕ) := AdjoinRoot (X ^ (2 ^ j) + 1 : (ZMod q)[X])

/-- The integer cyclotomic polynomial is monic. -/
theorem ajtaiMonic (j : ℕ) : (X ^ (2 ^ j) + 1 : ℤ[X]).Monic := by
  simpa using monic_X_pow_add_C (1 : ℤ) (by positivity : 2 ^ j ≠ 0)

/-- Centered coefficient representative of a modular ring element. -/
noncomputable def ajtaiLift {q j : ℕ} (a : AjtaiRing q j) :
    AdjoinRoot (X ^ (2 ^ j) + 1 : ℤ[X]) :=
  AdjoinRoot.centeredLift (q := q) (ajtaiMonic j)
    (by simpa only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_one] using a)

/-- Maximum centered coefficient norm of a vector, with value zero for an empty vector. -/
noncomputable def ajtaiVectorNorm {q j m : ℕ} (w : Fin m → AjtaiRing q j) : ℝ :=
  (Finset.univ.sup fun i =>
    (AdjoinRoot.coeffSupNorm (ajtaiMonic j) (ajtaiLift (w i))).toNNReal : ℝ≥0)

/-- Maximum operator norm of centered modular challenge differences, including zero differences.
The maximum is zero for an empty challenge set. -/
noncomputable def ajtaiChallengeBound {q j : ℕ} (𝒞 : Finset (AjtaiRing q j)) : ℝ :=
  (𝒞.sup fun a => 𝒞.sup fun b =>
    (AdjoinRoot.mulCoeffOpNorm (ajtaiMonic j) (ajtaiLift (a - b))).toNNReal : ℝ≥0)

/-- A relaxed opening uses a difference of distinct challenges, satisfies the scaled commitment
 equation, and has centered coefficient norm strictly below the bound. -/
def IsAjtaiRelaxedOpening {q j κ m : ℕ} (𝒞 : Finset (AjtaiRing q j))
    (A : Matrix (Fin κ) (Fin m) (AjtaiRing q j)) (B : ℝ)
    (C : Fin κ → AjtaiRing q j) (w : Fin m → AjtaiRing q j) (c : AjtaiRing q j) : Prop :=
  (∃ a ∈ 𝒞, ∃ b ∈ 𝒞, a ≠ b ∧ c = a - b) ∧
    A.mulVec w = c • C ∧ ajtaiVectorNorm w < B

/-- A commitment C ∈ R_q^κ together with two candidate openings (w, c) and (w', c'), where
w, w' ∈ R_q^m and c, c' ∈ R_q. -/
structure AjtaiOpeningPair (q j κ m : ℕ) where
  commitment : Fin κ → AjtaiRing q j
  witness : Fin m → AjtaiRing q j
  challenge : AjtaiRing q j
  witness' : Fin m → AjtaiRing q j
  challenge' : AjtaiRing q j

/-- Cross-product difference extracted from two openings, with arithmetic in the modular ring. -/
noncomputable def ajtaiExtract {q j κ m : ℕ} (o : AjtaiOpeningPair q j κ m) :
    Fin m → AjtaiRing q j :=
  o.challenge' • o.witness - o.challenge • o.witness'

/-- Both (w, c) and (w', c') are relaxed openings of the same commitment C, for the challenge
set 𝒞, the matrix A and the bound B, and c'·w ≠ c·w'. -/
def IsAjtaiBindingViolation {q j κ m : ℕ} (𝒞 : Finset (AjtaiRing q j))
    (B : ℝ) (A : Matrix (Fin κ) (Fin m) (AjtaiRing q j))
    (o : AjtaiOpeningPair q j κ m) : Prop :=
  IsAjtaiRelaxedOpening 𝒞 A B o.commitment o.witness o.challenge ∧
    IsAjtaiRelaxedOpening 𝒞 A B o.commitment o.witness' o.challenge' ∧
    o.challenge' • o.witness ≠ o.challenge • o.witness'

/-- A Module-SIS solution is a nonzero modular kernel vector with the given strict norm bound. -/
def IsAjtaiModuleSIS {q j κ m : ℕ} (β : ℝ)
    (A : Matrix (Fin κ) (Fin m) (AjtaiRing q j)) (z : Fin m → AjtaiRing q j) : Prop :=
  z ≠ 0 ∧ A.mulVec z = 0 ∧ ajtaiVectorNorm z < β

/-- Success probability with a uniform matrix and the algorithm's conditional output law.
`toOuterMeasure` measures every event of a probability mass function. -/
noncomputable def ajtaiSuccess {q j κ m : ℕ} [Fintype (AjtaiRing q j)] {O : Type*}
    (run : Matrix (Fin κ) (Fin m) (AjtaiRing q j) → PMF O)
    (wins : Matrix (Fin κ) (Fin m) (AjtaiRing q j) → O → Prop) : ℝ≥0∞ :=
  ((PMF.ofFintype
      (fun _ : Matrix (Fin κ) (Fin m) (AjtaiRing q j) =>
        (Fintype.card (Matrix (Fin κ) (Fin m) (AjtaiRing q j)) : ℝ≥0∞)⁻¹)
      (by simp [Finset.sum_const, nsmul_eq_mul, ENNReal.mul_inv_cancel,
        Fintype.card_ne_zero])).bind fun A =>
    (run A).map fun o => (A, o)).toOuterMeasure {p | wins p.1 p.2}

private lemma coeff_norm_nonneg {f : ℤ[X]} (hf : f.Monic) (a : AdjoinRoot f) :
    0 ≤ AdjoinRoot.coeffSupNorm hf a := by
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective a
  rw [AdjoinRoot.coeffSupNorm_mk]
  exact norm_nonneg _

private lemma coeff_norm_zero {f : ℤ[X]} (hf : f.Monic) :
    AdjoinRoot.coeffSupNorm hf 0 = 0 := by
  rw [← (AdjoinRoot.mk f).map_zero, AdjoinRoot.coeffSupNorm_mk]
  simp only [zero_modByMonic, coeff_zero]
  exact norm_zero

private lemma coeff_norm_sub_le {f : ℤ[X]} (hf : f.Monic) (a b : AdjoinRoot f) :
    AdjoinRoot.coeffSupNorm hf (a - b) ≤
      AdjoinRoot.coeffSupNorm hf a + AdjoinRoot.coeffSupNorm hf b := by
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective a
  obtain ⟨r, rfl⟩ := AdjoinRoot.mk_surjective b
  rw [← map_sub, AdjoinRoot.coeffSupNorm_mk, AdjoinRoot.coeffSupNorm_mk,
    AdjoinRoot.coeffSupNorm_mk, sub_modByMonic]
  simpa only [coeff_sub, Pi.sub_def] using
    norm_sub_le (fun i : Fin f.natDegree => (p %ₘ f).coeff i)
      (fun i : Fin f.natDegree => (r %ₘ f).coeff i)

private lemma centered_coeff {q : ℕ} (p : (ZMod q)[X]) (i : ℕ) :
    (p.sum fun k c => monomial k c.valMinAbs).coeff i = (p.coeff i).valMinAbs := by
  classical
  rw [coeff_sum]
  simp only [sum_def, coeff_monomial, Finsupp.single_apply]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · simp only [mem_support_iff, not_not] at h
    simp [h]

private lemma centered_cast_norm_le {q : ℕ} [NeZero q] (z : ℤ) :
    ‖(z : ZMod q).valMinAbs‖ ≤ ‖z‖ := by
  have h := ZMod.natAbs_min_of_le_div_two q (z : ZMod q).valMinAbs z
    (ZMod.coe_valMinAbs _) (ZMod.natAbs_valMinAbs_le _)
  rw [Int.norm_eq_abs, Int.norm_eq_abs, ← Int.cast_abs, ← Int.cast_abs]
  exact_mod_cast (show |(z : ZMod q).valMinAbs| ≤ |z| from by
    simpa only [Int.abs_eq_natAbs, Nat.cast_le] using h)

private lemma centered_map_norm_le {q : ℕ} [NeZero q] {f : ℤ[X]} (hf : f.Monic)
    (a : AdjoinRoot f) :
    AdjoinRoot.coeffSupNorm hf
        (AdjoinRoot.centeredLift hf (AdjoinRoot.map (Int.castRingHom (ZMod q)) f _ dvd_rfl a)) ≤
      AdjoinRoot.coeffSupNorm hf a := by
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective a
  have hm : AdjoinRoot.map (Int.castRingHom (ZMod q)) f _ dvd_rfl (AdjoinRoot.mk f p) =
      AdjoinRoot.mk (f.map (Int.castRingHom (ZMod q))) (p.map (Int.castRingHom (ZMod q))) := by
    simp only [AdjoinRoot.map, AdjoinRoot.lift_mk, ← Polynomial.eval₂_map,
      ← AdjoinRoot.algebraMap_eq, ← Polynomial.aeval_def, AdjoinRoot.aeval_eq]
  rw [hm, AdjoinRoot.centeredLift_mk, ← map_modByMonic _ hf]
  let r := p %ₘ f
  let s := (r.map (Int.castRingHom (ZMod q))).sum fun k c => monomial k c.valMinAbs
  have hs : s.degree < f.degree := by
    rw [degree_eq_natDegree hf.ne_zero, degree_lt_iff_coeff_zero]
    intro i hi
    rw [centered_coeff, coeff_map]
    have hr : r.coeff i = 0 := by
      apply coeff_eq_zero_of_degree_lt
      exact (degree_modByMonic_lt p hf).trans_le (by
        rw [degree_eq_natDegree hf.ne_zero]
        exact_mod_cast hi)
    simp [hr]
  rw [AdjoinRoot.coeffSupNorm_mk, AdjoinRoot.coeffSupNorm_mk,
    (modByMonic_eq_self_iff hf).2 hs]
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
  intro i
  rw [centered_coeff, coeff_map]
  exact (centered_cast_norm_le _).trans
    (norm_le_pi_norm (fun i : Fin f.natDegree => (p %ₘ f).coeff i) i)

private noncomputable def ajtaiReduce {q j : ℕ} :
    AdjoinRoot (X ^ (2 ^ j) + 1 : ℤ[X]) →+* AjtaiRing q j :=
  AdjoinRoot.map (Int.castRingHom (ZMod q)) (X ^ (2 ^ j) + 1)
    (X ^ (2 ^ j) + 1) (by
      simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one]
      exact dvd_rfl)

private lemma centered_roundtrip {q : ℕ} {f : ℤ[X]} (hf : f.Monic)
    {g : (ZMod q)[X]} (hfg : f.map (Int.castRingHom (ZMod q)) = g) (a : AdjoinRoot g) :
    AdjoinRoot.map (Int.castRingHom (ZMod q)) f g (by rw [hfg])
      (AdjoinRoot.centeredLift hf (Eq.mp (congrArg AdjoinRoot hfg.symm) a)) = a := by
  subst g
  exact AdjoinRoot.map_centeredLift hf a

private lemma centered_map_norm_le' {q : ℕ} [NeZero q] {f : ℤ[X]} (hf : f.Monic)
    {g : (ZMod q)[X]} (hfg : f.map (Int.castRingHom (ZMod q)) = g) (a : AdjoinRoot f) :
    AdjoinRoot.coeffSupNorm hf (AdjoinRoot.centeredLift hf
      (Eq.mp (congrArg AdjoinRoot hfg.symm)
        (AdjoinRoot.map (Int.castRingHom (ZMod q)) f g (by rw [hfg]) a))) ≤
      AdjoinRoot.coeffSupNorm hf a := by
  subst g
  exact centered_map_norm_le hf a

set_option backward.isDefEq.respectTransparency false in
private lemma reduce_lift {q j : ℕ} (a : AjtaiRing q j) :
    ajtaiReduce (ajtaiLift a) = a := by
  unfold ajtaiReduce ajtaiLift
  exact centered_roundtrip (q := q) (f := (X ^ (2 ^ j) + 1 : ℤ[X]))
    (g := (X ^ (2 ^ j) + 1 : (ZMod q)[X])) (ajtaiMonic j)
    (by simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_one]) a

set_option backward.isDefEq.respectTransparency false in
private lemma lift_reduce_norm_le {q j : ℕ} [NeZero q]
    (a : AdjoinRoot (X ^ (2 ^ j) + 1 : ℤ[X])) :
    AdjoinRoot.coeffSupNorm (ajtaiMonic j) (ajtaiLift (ajtaiReduce (q := q) a)) ≤
      AdjoinRoot.coeffSupNorm (ajtaiMonic j) a := by
  have hfg : (X ^ (2 ^ j) + 1 : ℤ[X]).map (Int.castRingHom (ZMod q)) =
      (X ^ (2 ^ j) + 1 : (ZMod q)[X]) := by
    simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one]
  have h := centered_map_norm_le' (q := q) (ajtaiMonic j) hfg a
  exact h

private lemma coordinate_norm_le {q j m : ℕ} (w : Fin m → AjtaiRing q j) (i : Fin m) :
    AdjoinRoot.coeffSupNorm (ajtaiMonic j) (ajtaiLift (w i)) ≤ ajtaiVectorNorm w := by
  apply (Real.le_coe_toNNReal _).trans
  exact_mod_cast (Finset.le_sup (f := fun i =>
    (AdjoinRoot.coeffSupNorm (ajtaiMonic j) (ajtaiLift (w i))).toNNReal) (Finset.mem_univ i))

private lemma vector_norm_le {q j m : ℕ} (w : Fin m → AjtaiRing q j) (K : ℝ) (hK : 0 ≤ K)
    (h : ∀ i, AdjoinRoot.coeffSupNorm (ajtaiMonic j) (ajtaiLift (w i)) ≤ K) :
    ajtaiVectorNorm w ≤ K := by
  rw [ajtaiVectorNorm, ← Real.coe_toNNReal K hK]
  exact_mod_cast (Finset.sup_le fun i _ => Real.toNNReal_le_toNNReal (h i))

private lemma challenge_norm_le {q j : ℕ} (𝒞 : Finset (AjtaiRing q j))
    {c : AjtaiRing q j} (hc : ∃ a ∈ 𝒞, ∃ b ∈ 𝒞, a ≠ b ∧ c = a - b) :
    AdjoinRoot.mulCoeffOpNorm (ajtaiMonic j) (ajtaiLift c) ≤ ajtaiChallengeBound 𝒞 := by
  obtain ⟨a, ha, b, hb, _, rfl⟩ := hc
  apply (Real.le_coe_toNNReal _).trans
  exact_mod_cast ((Finset.le_sup (s := 𝒞) (f := fun b =>
      (AdjoinRoot.mulCoeffOpNorm (ajtaiMonic j) (ajtaiLift (a - b))).toNNReal) hb).trans
    (Finset.le_sup (s := 𝒞) (f := fun a => 𝒞.sup fun b =>
      (AdjoinRoot.mulCoeffOpNorm (ajtaiMonic j) (ajtaiLift (a - b))).toNNReal) ha) :
    (AdjoinRoot.mulCoeffOpNorm (ajtaiMonic j) (ajtaiLift (a - b))).toNNReal ≤
      𝒞.sup fun a => 𝒞.sup fun b =>
        (AdjoinRoot.mulCoeffOpNorm (ajtaiMonic j) (ajtaiLift (a - b))).toNNReal)

private lemma vector_norm_pos {q j m : ℕ} (w : Fin m → AjtaiRing q j) (hw : w ≠ 0) :
    0 < ajtaiVectorNorm w := by
  obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by
    by_contra h
    apply hw
    ext i
    exact (not_not.mp (not_exists.mp h i))
  have hl : ajtaiLift (w i) ≠ 0 := by
    intro h
    have := reduce_lift (w i)
    rw [h, map_zero] at this
    exact hi this.symm
  have hp : 0 < AdjoinRoot.coeffSupNorm (ajtaiMonic j) (ajtaiLift (w i)) := by
    obtain ⟨p, hp⟩ := AdjoinRoot.mk_surjective (ajtaiLift (w i))
    rw [← hp, AdjoinRoot.coeffSupNorm_mk, norm_pos_iff]
    intro hn
    have he : (AdjoinRoot.powerBasis' (ajtaiMonic j)).basis.equivFun (ajtaiLift (w i)) = 0 := by
      ext k
      rw [← hp, Module.Basis.equivFun_apply]
      exact congrFun hn k
    exact hl ((LinearEquiv.map_eq_zero_iff _).mp he)
  exact hp.trans_le (coordinate_norm_le w i)

private lemma extract_norm_le {q j κ m : ℕ} [NeZero q] (𝒞 : Finset (AjtaiRing q j))
    (o : AjtaiOpeningPair q j κ m)
    (hc : ∃ a ∈ 𝒞, ∃ b ∈ 𝒞, a ≠ b ∧ o.challenge = a - b)
    (hc' : ∃ a ∈ 𝒞, ∃ b ∈ 𝒞, a ≠ b ∧ o.challenge' = a - b) :
    ajtaiVectorNorm (ajtaiExtract o) ≤
      ajtaiChallengeBound 𝒞 * (ajtaiVectorNorm o.witness + ajtaiVectorNorm o.witness') := by
  have hK : 0 ≤ ajtaiChallengeBound 𝒞 := NNReal.coe_nonneg _
  have hw : 0 ≤ ajtaiVectorNorm o.witness := NNReal.coe_nonneg _
  have hw' : 0 ≤ ajtaiVectorNorm o.witness' := NNReal.coe_nonneg _
  apply vector_norm_le _ _ (mul_nonneg hK (add_nonneg hw hw'))
  intro i
  let a := ajtaiLift o.challenge' * ajtaiLift (o.witness i)
  let b := ajtaiLift o.challenge * ajtaiLift (o.witness' i)
  have hr : ajtaiReduce (a - b) = ajtaiExtract o i := by
    simp only [a, b, map_sub, map_mul, reduce_lift, ajtaiExtract, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul]
  have ha : AdjoinRoot.coeffSupNorm (ajtaiMonic j) a ≤
      ajtaiChallengeBound 𝒞 * ajtaiVectorNorm o.witness := by
    have h := AdjoinRoot.coeffSupNorm_add_mul_le (ajtaiMonic j) 0
      (ajtaiLift o.challenge') (ajtaiLift (o.witness i))
    simp only [zero_add, coeff_norm_zero] at h
    exact h.trans (mul_le_mul (challenge_norm_le 𝒞 hc')
      (coordinate_norm_le o.witness i) (coeff_norm_nonneg _ _) hK)
  have hb : AdjoinRoot.coeffSupNorm (ajtaiMonic j) b ≤
      ajtaiChallengeBound 𝒞 * ajtaiVectorNorm o.witness' := by
    have h := AdjoinRoot.coeffSupNorm_add_mul_le (ajtaiMonic j) 0
      (ajtaiLift o.challenge) (ajtaiLift (o.witness' i))
    simp only [zero_add, coeff_norm_zero] at h
    exact h.trans (mul_le_mul (challenge_norm_le 𝒞 hc)
      (coordinate_norm_le o.witness' i) (coeff_norm_nonneg _ _) hK)
  calc
    _ ≤ AdjoinRoot.coeffSupNorm (ajtaiMonic j) (a - b) := by
      rw [← hr]
      exact lift_reduce_norm_le _
    _ ≤ AdjoinRoot.coeffSupNorm (ajtaiMonic j) a +
        AdjoinRoot.coeffSupNorm (ajtaiMonic j) b := coeff_norm_sub_le _ _ _
    _ ≤ _ := by simpa only [mul_add] using add_le_add ha hb

private lemma extraction_correct {q j κ m : ℕ} [NeZero q]
    (𝒞 : Finset (AjtaiRing q j)) (B : ℝ)
    (A : Matrix (Fin κ) (Fin m) (AjtaiRing q j)) (o : AjtaiOpeningPair q j κ m)
    (hViolation : IsAjtaiBindingViolation 𝒞 B A o) :
    IsAjtaiModuleSIS (2 * B * ajtaiChallengeBound 𝒞) A (ajtaiExtract o) := by
  obtain ⟨⟨hc, hA, hw⟩, ⟨hc', hA', hw'⟩, hne⟩ := hViolation
  have hz : ajtaiExtract o ≠ 0 := sub_ne_zero.mpr hne
  refine ⟨hz, ?_, ?_⟩
  · simp only [ajtaiExtract, Matrix.mulVec_sub, Matrix.mulVec_smul, hA, hA',
      smul_smul, mul_comm, sub_self]
  · have hbound := extract_norm_le 𝒞 o hc hc'
    have hK : 0 < ajtaiChallengeBound 𝒞 := by
      by_contra h
      have hzero : ajtaiChallengeBound 𝒞 = 0 :=
        le_antisymm (le_of_not_gt h) (NNReal.coe_nonneg _)
      rw [hzero, zero_mul] at hbound
      exact (not_le_of_gt (vector_norm_pos _ hz)) hbound
    calc
      _ ≤ _ := hbound
      _ < ajtaiChallengeBound 𝒞 * (2 * B) :=
        mul_lt_mul_of_pos_left (by linarith) hK
      _ = _ := by ring

private lemma success_extract_le {q j κ m : ℕ} [Fintype (AjtaiRing q j)]
    (𝒞 : Finset (AjtaiRing q j)) (B β : ℝ)
    (h : ∀ (A : Matrix (Fin κ) (Fin m) (AjtaiRing q j)) (o : AjtaiOpeningPair q j κ m),
      IsAjtaiBindingViolation 𝒞 B A o → IsAjtaiModuleSIS β A (ajtaiExtract o))
    (run : Matrix (Fin κ) (Fin m) (AjtaiRing q j) → PMF (AjtaiOpeningPair q j κ m)) :
    ajtaiSuccess run (IsAjtaiBindingViolation 𝒞 B) ≤
      ajtaiSuccess (fun A => (run A).map ajtaiExtract) (IsAjtaiModuleSIS β) := by
  unfold ajtaiSuccess
  generalize PMF.ofFintype (α := Matrix (Fin κ) (Fin m) (AjtaiRing q j)) _ _ = u
  have hm : (u.bind fun A => ((run A).map ajtaiExtract).map fun o => (A, o)) =
      (u.bind fun A => (run A).map fun o => (A, o)).map
        (fun p => (p.1, ajtaiExtract p.2)) := by
    rw [PMF.map_bind]
    congr 1
    funext A
    rw [PMF.map_comp, PMF.map_comp]
    rfl
  rw [hm, PMF.toOuterMeasure_map_apply]
  exact MeasureTheory.OuterMeasure.mono _ (fun p hp => h p.1 p.2 hp)

/-- **Relaxed binding of Ajtai commitments.** For a prime modulus `q > 2`, a finite strong
sampling set `𝒞`, and `B > 0`, two relaxed openings of `C` satisfying `c' • w ≠ c • w'`
yield the nonzero vector `z = c' • w - c • w'` with `Az = 0` and
`‖z‖∞ < β = 2 * B * max_{c ∈ 𝒞 - 𝒞} ‖c‖op`.

Norms use centered coefficient representatives in the integral cyclotomic quotient. Challenge
subtraction and extraction take place modulo `q` before centering; no multiplicativity of the
centered lift is assumed. The finite maximum includes diagonal differences of norm zero.
The source's prime `q > 2` hypothesis is explicit, as is the finite-ring instance needed to
sample the matrix uniformly.

The computational consequence is stated quantitatively: if all admissible Module-SIS solvers
have success at most `ε`, and admissible binding adversaries remain admissible solvers under
`ajtaiExtract`, then every admissible binding adversary has success at most `ε`. The caller
supplies the algorithm classes (in particular, probabilistic polynomial time) and their closure
under this deterministic reduction. Applying the bound at each security parameter transfers
negligible Module-SIS success to negligible relaxed-binding violation probability.

Sources: Dan Boneh and Binyi Chen, *LatticeFold: A Lattice-Based Folding Scheme and Its
Applications to Succinct Proof Systems*, ASIACRYPT 2025, IACR ePrint 2024/257; and
*LatticeFold+: Faster, Simpler, Shorter Lattice-Based Folding for Succinct Proof Systems*,
CRYPTO 2025, IACR ePrint 2025/247. -/
public theorem ajtaiRelaxedBinding {q j κ m : ℕ} [Fintype (AjtaiRing q j)]
    (hq : q.Prime) (hq₂ : 2 < q) (𝒞 : Finset (AjtaiRing q j))
    (h𝒞 : IsStrongSamplingSet 𝒞) (B : ℝ) (hB : 0 < B) :
    let β := 2 * B * ajtaiChallengeBound 𝒞
    (∀ (A : Matrix (Fin κ) (Fin m) (AjtaiRing q j)) (o : AjtaiOpeningPair q j κ m)
      (hViolation : IsAjtaiBindingViolation 𝒞 B A o),
      IsAjtaiModuleSIS β A (ajtaiExtract o)) ∧
    (∀ (AdmissibleBinding :
          (Matrix (Fin κ) (Fin m) (AjtaiRing q j) → PMF (AjtaiOpeningPair q j κ m)) → Prop)
        (AdmissibleSIS :
          (Matrix (Fin κ) (Fin m) (AjtaiRing q j) → PMF (Fin m → AjtaiRing q j)) → Prop)
        (ε : ℝ≥0∞)
        (hClosed : ∀ run, AdmissibleBinding run →
          AdmissibleSIS (fun A => (run A).map ajtaiExtract))
        (hSIS : ∀ solve, AdmissibleSIS solve →
          ajtaiSuccess solve (IsAjtaiModuleSIS β) ≤ ε),
      ∀ run (hRun : AdmissibleBinding run),
        ajtaiSuccess run (IsAjtaiBindingViolation 𝒞 B) ≤ ε)
    := by
  have : NeZero q := ⟨hq.ne_zero⟩
  obtain ⟨_, _, _⟩ := And.intro hq₂ (And.intro h𝒞 hB)
  exact ⟨fun A o hViolation => extraction_correct 𝒞 B A o hViolation,
    fun AdmissibleBinding AdmissibleSIS ε hClosed hSIS run hRun =>
      (success_extract_le 𝒞 B _ (extraction_correct 𝒞 B) run).trans
        (hSIS _ (hClosed run hRun))⟩

end Cslib.Crypto.Protocols.LatticeFolding

end
