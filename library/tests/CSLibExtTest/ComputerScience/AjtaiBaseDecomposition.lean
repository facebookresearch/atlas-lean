/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.ComputerScience.AjtaiBaseDecomposition

/-!
# Tests for base-b decomposition with Ajtai commitments

The instances have modulus 17, degree parameter 1, two witness coordinates,
one commitment coordinate, two base-5 digits, and an all-ones matrix. The all-ones witness
has norm one. A second witness has constant value three and balanced digits minus two and one.

## Main results

* `CSLibExtTest.ComputerScience.AjtaiBaseDecomposition.ajtaiRecombineAcceptsTrueDigits`
  derives witness reconstruction and acceptance of the true digit commitments.
* `CSLibExtTest.ComputerScience.AjtaiBaseDecomposition.ajtaiSmallDigitClaims`
  checks reduced norms, commitment reconstruction and a Boolean-cube evaluation.
* `CSLibExtTest.ComputerScience.AjtaiBaseDecomposition.ajtaiCancellingErrors`
  checks that nonzero errors can cancel while Horner counts two operations.
* `CSLibExtTest.ComputerScience.AjtaiBaseDecomposition.ajtaiIntegralDigitsUnique`
  proves every balanced length-two base-5 decomposition of the constant-three witness
  equals the integral family `(-2, 1)`.
* `CSLibExtTest.ComputerScience.AjtaiBaseDecomposition.ajtaiThreeDigitClaims`
  checks the explicit reduced digits `(-2, 1)`, reconstruction, norms, commitments,
  Boolean-cube evaluations and counted Horner acceptance for the constant-three witness.
* `CSLibExtTest.ComputerScience.AjtaiBaseDecomposition.ajtaiNonzeroErrorRejected`
  checks rejection when the weighted error is nonzero.

`CSLibExtTest.ComputerScience.AjtaiBaseDecomposition.w_ex` and
`CSLibExtTest.ComputerScience.AjtaiBaseDecomposition.A_ex` define the concrete instance.
-/

@[expose] public section

open Polynomial

namespace CSLibExtTest.ComputerScience.AjtaiBaseDecomposition

/-- The all-ones witness on two coordinates over `R_17` with `j = 1`. -/
public noncomputable abbrev w_ex :
    Fin 2 → Cslib.Crypto.Protocols.LatticeFolding.AjtaiRing 17 1 :=
  fun _ => 1

/-- The all-ones `1 × 2` commitment matrix over `R_17` with `j = 1`. -/
public noncomputable abbrev A_ex :
    Matrix (Fin 1) (Fin 2) (Cslib.Crypto.Protocols.LatticeFolding.AjtaiRing 17 1) :=
  fun _ _ => 1

open Cslib.Crypto.Protocols.LatticeFolding

private lemma lift_nat (c : ℕ) (hc : c ≤ 8) :
    ajtaiLift (c : AjtaiRing 17 1) =
      (c : AdjoinRoot (X ^ (2 ^ 1) + 1 : ℤ[X])) := by
  let : Fact (1 < 17) := ⟨by decide⟩
  have hfg : (X ^ (2 ^ 1) + 1 : ℤ[X]).map (Int.castRingHom (ZMod 17)) =
      (X ^ (2 ^ 1) + 1 : (ZMod 17)[X]) := by simp
  unfold ajtaiLift
  change AdjoinRoot.centeredLift (ajtaiMonic 1)
    (Eq.mp (congrArg AdjoinRoot hfg.symm) (c : AjtaiRing 17 1)) = _
  have hcast : Eq.mp (congrArg AdjoinRoot hfg.symm) (c : AjtaiRing 17 1) =
      (c : AdjoinRoot ((X ^ (2 ^ 1) + 1 : ℤ[X]).map (Int.castRingHom (ZMod 17)))) := by
    unfold AjtaiRing
    generalize hg : (X ^ (2 ^ 1) + 1 : (ZMod 17)[X]) = g at hfg ⊢
    clear hg
    subst g
    rfl
  rw [hcast, ← map_natCast (AdjoinRoot.mk _) c, AdjoinRoot.centeredLift_mk]
  have hrem : (c : (ZMod 17)[X]) %ₘ
      (X ^ (2 ^ 1) + 1 : ℤ[X]).map (Int.castRingHom (ZMod 17)) = c := by
    apply (Polynomial.modByMonic_eq_self_iff ((ajtaiMonic 1).map _)).mpr
    simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_one]
    have hdeg : (X ^ (2 ^ 1) + 1 : (ZMod 17)[X]).degree = 2 := by
      simpa using Polynomial.degree_X_pow_add_C (by decide : 0 < 2) (1 : ZMod 17)
    exact (Polynomial.degree_natCast_le c).trans_lt (by rw [hdeg]; norm_num)
  rw [hrem]
  have hval : (c : ZMod 17).valMinAbs = c :=
    ZMod.valMinAbs_natCast_of_le_half (by omega)
  rw [← Polynomial.C_eq_natCast, Polynomial.sum_C_index]
  · simp only [hval, Polynomial.monomial_zero_left, map_natCast]
  · simp

private lemma coeff_norm_int (c : ℤ) :
    AdjoinRoot.coeffSupNorm (ajtaiMonic 1)
      (c : AdjoinRoot (X ^ (2 ^ 1) + 1 : ℤ[X])) = ‖c‖ := by
  rw [← map_intCast (AdjoinRoot.mk _) c, AdjoinRoot.coeffSupNorm_mk]
  have hrem : (c : ℤ[X]) %ₘ (X ^ (2 ^ 1) + 1 : ℤ[X]) = c := by
    apply (Polynomial.modByMonic_eq_self_iff (ajtaiMonic 1)).mpr
    have hdeg : (X ^ (2 ^ 1) + 1 : ℤ[X]).degree = 2 := by
      simpa using Polynomial.degree_X_pow_add_C (by decide : 0 < 2) (1 : ℤ)
    exact (Polynomial.degree_intCast_le c).trans_lt (by rw [hdeg]; norm_num)
  rw [hrem]
  rw [← Polynomial.C_eq_intCast]
  simp only [Polynomial.coeff_C]
  change ‖fun i : Fin (X ^ (2 ^ 1) + 1 : ℤ[X]).natDegree =>
    if i.val = 0 then c else 0‖ = ‖c‖
  have hdeg : (X ^ (2 ^ 1) + 1 : ℤ[X]).natDegree = 2 := by simp
  rw [hdeg]
  simp [Pi.norm_def, Finset.univ_fin2]

private lemma w_ex_norm : ajtaiVectorNorm w_ex = 1 := by
  have hlift : ajtaiLift (1 : AjtaiRing 17 1) = 1 := lift_nat 1 (by decide)
  have hnorm : AdjoinRoot.coeffSupNorm (ajtaiMonic 1)
      (1 : AdjoinRoot (X ^ (2 ^ 1) + 1 : ℤ[X])) = 1 := by
    simpa using coeff_norm_int 1
  simp [ajtaiVectorNorm, w_ex, hlift, hnorm, Finset.sup_const]

private lemma w_ex_bound : ajtaiVectorNorm w_ex < (5 : ℝ) ^ 2 / 2 := by
  rw [w_ex_norm]
  norm_num

private noncomputable abbrev w_three : Fin 2 → AjtaiRing 17 1 := fun _ => 3

private noncomputable abbrev d_three :
    Fin 2 → Fin 2 → AdjoinRoot (X ^ (2 ^ 1) + 1 : ℤ[X]) :=
  fun i _ => if i = 0 then -2 else 1

private lemma w_three_bound : ajtaiVectorNorm w_three < (5 : ℝ) ^ 2 / 2 := by
  have hlift : ajtaiLift (3 : AjtaiRing 17 1) = 3 := lift_nat 3 (by decide)
  have hnorm : AdjoinRoot.coeffSupNorm (ajtaiMonic 1)
      (3 : AdjoinRoot (X ^ (2 ^ 1) + 1 : ℤ[X])) = 3 := by
    convert coeff_norm_int 3 using 1 <;> norm_num [Int.norm_eq_abs]
  norm_num [ajtaiVectorNorm, w_three, hlift, hnorm, Finset.sup_const]

private lemma d_three_balanced : IsAjtaiBalancedDecomposition 5 w_three d_three := by
  constructor
  · intro i a
    have hneg : AdjoinRoot.coeffSupNorm (ajtaiMonic 1)
        (-2 : AdjoinRoot (X ^ (2 ^ 1) + 1 : ℤ[X])) = 2 := by
      convert coeff_norm_int (-2) using 1 <;> norm_num [Int.norm_eq_abs]
    have hone : AdjoinRoot.coeffSupNorm (ajtaiMonic 1)
        (1 : AdjoinRoot (X ^ (2 ^ 1) + 1 : ℤ[X])) = 1 := by
      simpa using coeff_norm_int 1
    fin_cases i <;> norm_num [d_three, hneg, hone]
  · ext a
    have hlift : ajtaiLift (3 : AjtaiRing 17 1) = 3 := lift_nat 3 (by decide)
    simp [w_three, d_three, hlift, Fin.sum_univ_two]
    ring

/-- On the `(q, j, m, n, k, b) = (17, 1, 2, 1, 2, 5)` instance with all-ones witness and
commitment matrix, there is a balanced decomposition whose reduced digits reconstruct the witness and whose true digit commitments pass the Horner check. -/
public theorem ajtaiRecombineAcceptsTrueDigits :
    ∃ d : Fin 2 → Fin 2 → AdjoinRoot (X ^ (2 ^ 1) + 1 : ℤ[X]),
      Cslib.Crypto.Protocols.LatticeFolding.IsAjtaiBalancedDecomposition 5 w_ex d ∧
      w_ex = ∑ i, (5 : Cslib.Crypto.Protocols.LatticeFolding.AjtaiRing 17 1) ^ i.val •
        (fun a => Cslib.Crypto.Protocols.LatticeFolding.ajtaiDigitReduction 17 1 (d i a)) ∧
      (Cslib.Crypto.Protocols.LatticeFolding.ajtaiRecombineWithCost 5
        (List.ofFn (fun i => Matrix.mulVec A_ex
          (fun a => Cslib.Crypto.Protocols.LatticeFolding.ajtaiDigitReduction 17 1
            (d i a))))).1
        = Matrix.mulVec A_ex w_ex := by
  obtain ⟨hex, hcon⟩ :=
    Cslib.Crypto.Protocols.LatticeFolding.ajtaiBaseDecomposition 5 ⟨2, rfl⟩ (by decide)
      w_ex w_ex_bound A_ex
  obtain ⟨d, hd, _huniq⟩ := hex
  refine ⟨d, hd, ?_, ?_⟩
  · exact (hcon d hd).1
  · set C_true : Fin 2 → Fin 1 → Cslib.Crypto.Protocols.LatticeFolding.AjtaiRing 17 1 :=
      fun i => Matrix.mulVec A_ex
        (fun a => Cslib.Crypto.Protocols.LatticeFolding.ajtaiDigitReduction 17 1
          (d i a)) with hC
    have hterm : ∀ i : Fin 2,
        (5 : Cslib.Crypto.Protocols.LatticeFolding.AjtaiRing 17 1) ^ i.val •
          (C_true i - Matrix.mulVec A_ex
            (fun a => Cslib.Crypto.Protocols.LatticeFolding.ajtaiDigitReduction 17 1
              (d i a))) = 0 := by
      intro i
      simp only [hC, sub_self, smul_zero]
    have hsum : (∑ i : Fin 2,
        (5 : Cslib.Crypto.Protocols.LatticeFolding.AjtaiRing 17 1) ^ i.val •
          (C_true i - Matrix.mulVec A_ex
            (fun a => Cslib.Crypto.Protocols.LatticeFolding.ajtaiDigitReduction 17 1
              (d i a)))) = 0 :=
      Finset.sum_eq_zero (fun i _ => hterm i)
    exact ((hcon d hd).2.2.2.2 C_true).2.mpr hsum

/-- The reduced digits for
`CSLibExtTest.ComputerScience.AjtaiBaseDecomposition.w_ex` have norm at most two;
their commitments and every one-dimensional Boolean-cube evaluation reconstruct. -/
public theorem ajtaiSmallDigitClaims :
    ∃ d : Fin 2 → Fin 2 → AdjoinRoot (X ^ (2 ^ 1) + 1 : ℤ[X]),
      IsAjtaiBalancedDecomposition 5 w_ex d ∧
      let v : Fin 2 → Fin 2 → AjtaiRing 17 1 :=
        fun i a => ajtaiDigitReduction 17 1 (d i a)
      (∀ i, ajtaiVectorNorm (v i) ≤ 2) ∧
      A_ex.mulVec w_ex = A_ex.mulVec (v 0) + (5 : AjtaiRing 17 1) • A_ex.mulVec (v 1) ∧
      (∀ (ι : Fin 2 ↪ (Fin 1 → Bool)) (r : Fin 1 → AjtaiRing 17 1),
        MvPolynomial.eval₂Hom (RingHom.id (AjtaiRing 17 1)) r
          (ajtaiMultilinearExtension ι w_ex) =
        MvPolynomial.eval₂Hom (RingHom.id (AjtaiRing 17 1)) r
          (ajtaiMultilinearExtension ι (v 0)) +
        5 * MvPolynomial.eval₂Hom (RingHom.id (AjtaiRing 17 1)) r
          (ajtaiMultilinearExtension ι (v 1))) := by
  obtain ⟨⟨d, hd, _⟩, hcon⟩ :=
    ajtaiBaseDecomposition 5 ⟨2, rfl⟩ (by decide) w_ex w_ex_bound A_ex
  refine ⟨d, hd, ?_, ?_, ?_⟩
  · intro i
    convert (hcon d hd).2.1 i using 1; norm_num
  · simpa [Fin.sum_univ_two] using (hcon d hd).2.2.1
  · intro ι r
    simpa [Fin.sum_univ_two] using (hcon d hd).2.2.2.1 1 ι r

/-- For `CSLibExtTest.ComputerScience.AjtaiBaseDecomposition.w_ex`, the errors `5 • E` and `-E`
with nonzero `E` cancel in the weighted consistency check, which counts two operations. -/
public theorem ajtaiCancellingErrors
    (E : Fin 1 → AjtaiRing 17 1) (hE : E ≠ 0) :
    ∃ d : Fin 2 → Fin 2 → AdjoinRoot (X ^ (2 ^ 1) + 1 : ℤ[X]),
      IsAjtaiBalancedDecomposition 5 w_ex d ∧
      let T : Fin 2 → Fin 1 → AjtaiRing 17 1 :=
        fun i => A_ex.mulVec (fun a => ajtaiDigitReduction 17 1 (d i a))
      let C : Fin 2 → Fin 1 → AjtaiRing 17 1 :=
        fun i => if i = 0 then T i + (5 : AjtaiRing 17 1) • E else T i - E
      C 1 ≠ T 1 ∧
      ajtaiRecombineWithCost 5 (List.ofFn C) = (A_ex.mulVec w_ex, 2) := by
  obtain ⟨⟨d, hd, _⟩, hcon⟩ :=
    ajtaiBaseDecomposition 5 ⟨2, rfl⟩ (by decide) w_ex w_ex_bound A_ex
  refine ⟨d, hd, ?_, ?_⟩
  · simpa using hE
  · dsimp only
    let T : Fin 2 → Fin 1 → AjtaiRing 17 1 :=
      fun i => A_ex.mulVec (fun a => ajtaiDigitReduction 17 1 (d i a))
    let C : Fin 2 → Fin 1 → AjtaiRing 17 1 :=
      fun i => if i = 0 then T i + (5 : AjtaiRing 17 1) • E else T i - E
    have herr : (∑ i : Fin 2, (5 : AjtaiRing 17 1) ^ i.val • (C i - T i)) = 0 := by
      simp [C, Fin.sum_univ_two, smul_neg]
    have h := (hcon d hd).2.2.2.2 C
    have haccept := h.2.mpr herr
    have hcost : (ajtaiRecombineWithCost 5 (List.ofFn C)).2 = 2 := by
      simpa only [Prod.snd] using congrArg Prod.snd h.1
    exact Prod.ext haccept hcost

/-- Every balanced length-two base-5 decomposition of the constant-three witness equals
the integral digit family `(-2, 1)` before reduction. -/
public theorem ajtaiIntegralDigitsUnique :
    ∀ d : Fin 2 → Fin 2 → AdjoinRoot (X ^ (2 ^ 1) + 1 : ℤ[X]),
      IsAjtaiBalancedDecomposition 5 (fun _ => 3 : Fin 2 → AjtaiRing 17 1) d →
        d = (fun i _ => if i = 0 then -2 else 1) := by
  obtain ⟨hex, _⟩ :=
    ajtaiBaseDecomposition 5 ⟨2, rfl⟩ (by decide) w_three w_three_bound A_ex
  intro d hd
  exact hex.unique hd d_three_balanced

/-- The constant-three witness has reduced digits `(-2, 1)` that reconstruct with weight
five in the witness, commitment and every one-dimensional Boolean-cube evaluation.
Their norms are at most two and their true commitments pass Horner with two counted steps. -/
public theorem ajtaiThreeDigitClaims :
    let w : Fin 2 → AjtaiRing 17 1 := fun _ => 3
    let v : Fin 2 → Fin 2 → AjtaiRing 17 1 :=
      fun i _ => ajtaiDigitReduction 17 1
        (if i = 0 then -2 else 1 : AdjoinRoot (X ^ (2 ^ 1) + 1 : ℤ[X]))
    v 0 = (fun _ => -2) ∧ v 1 = (fun _ => 1) ∧
    w = v 0 + (5 : AjtaiRing 17 1) • v 1 ∧
    (∀ i, ajtaiVectorNorm (v i) ≤ 2) ∧
    A_ex.mulVec w = A_ex.mulVec (v 0) +
      (5 : AjtaiRing 17 1) • A_ex.mulVec (v 1) ∧
    (∀ (ι : Fin 2 ↪ (Fin 1 → Bool)) (r : Fin 1 → AjtaiRing 17 1),
      MvPolynomial.eval₂Hom (RingHom.id (AjtaiRing 17 1)) r
        (ajtaiMultilinearExtension ι w) =
      MvPolynomial.eval₂Hom (RingHom.id (AjtaiRing 17 1)) r
        (ajtaiMultilinearExtension ι (v 0)) +
      5 * MvPolynomial.eval₂Hom (RingHom.id (AjtaiRing 17 1)) r
        (ajtaiMultilinearExtension ι (v 1))) ∧
    ajtaiRecombineWithCost 5 (List.ofFn fun i => A_ex.mulVec (v i)) =
      (A_ex.mulVec w, 2) := by
  obtain ⟨_, hcon⟩ :=
    ajtaiBaseDecomposition 5 ⟨2, rfl⟩ (by decide) w_three w_three_bound A_ex
  have h := hcon d_three d_three_balanced
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext a
    simp only [ite_true, map_neg]
    exact congrArg Neg.neg (map_ofNat (ajtaiDigitReduction 17 1) 2)
  · ext a
    simp
  · simpa [Fin.sum_univ_two, w_three, d_three] using h.1
  · intro i
    convert h.2.1 i using 1; norm_num
  · simpa [Fin.sum_univ_two, w_three, d_three] using h.2.2.1
  · intro ι r
    simpa [Fin.sum_univ_two, w_three, d_three] using h.2.2.2.1 1 ι r
  · simpa only [← h.2.2.1] using
      (h.2.2.2.2 (fun i => A_ex.mulVec
        (fun a => ajtaiDigitReduction 17 1 (d_three i a)))).1

/-- For the constant-three witness, a nonzero error in the first
claim alone makes the consistency check reject. -/
public theorem ajtaiNonzeroErrorRejected
    (E : Fin 1 → AjtaiRing 17 1) (hE : E ≠ 0) :
    ∃ d : Fin 2 → Fin 2 → AdjoinRoot (X ^ (2 ^ 1) + 1 : ℤ[X]),
      IsAjtaiBalancedDecomposition 5 (fun _ => 3 : Fin 2 → AjtaiRing 17 1) d ∧
      let T : Fin 2 → Fin 1 → AjtaiRing 17 1 :=
        fun i => A_ex.mulVec (fun a => ajtaiDigitReduction 17 1 (d i a))
      let C : Fin 2 → Fin 1 → AjtaiRing 17 1 :=
        fun i => if i = 0 then T i + E else T i
      (ajtaiRecombineWithCost 5 (List.ofFn C)).1 ≠
        A_ex.mulVec (fun _ => 3 : Fin 2 → AjtaiRing 17 1) := by
  obtain ⟨⟨d, hd, _⟩, hcon⟩ :=
    ajtaiBaseDecomposition 5 ⟨2, rfl⟩ (by decide) w_three w_three_bound A_ex
  refine ⟨d, hd, ?_⟩
  dsimp only
  let T : Fin 2 → Fin 1 → AjtaiRing 17 1 :=
    fun i => A_ex.mulVec (fun a => ajtaiDigitReduction 17 1 (d i a))
  let C : Fin 2 → Fin 1 → AjtaiRing 17 1 :=
    fun i => if i = 0 then T i + E else T i
  intro haccept
  have herr := ((hcon d hd).2.2.2.2 C).2.mp haccept
  exact hE (by simpa [C, T, Fin.sum_univ_two] using herr)

end CSLibExtTest.ComputerScience.AjtaiBaseDecomposition

end
