/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.ModelTheory.ResidueFieldGuard
import all MathlibExt.ModelTheory.ResidueFieldGuard
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.RingTheory.Polynomial.GaussLemma

/-!
# Ground-field and unramified-quadratic tests for the residue guard

The false matrix makes the guarded sentence distinguish the two fields in opposite directions.
-/

namespace ValuedFieldGuard.Tests

/-- **False test sentence.** Both quantifier blocks are empty and the matrix is $\bot$. -/
public abbrev absurdSentence : Sentence := ⟨[], [], .falsum, trivial⟩

private theorem not_absurdSentence (M : TypedFirstOrder.Interpretation language) :
    ¬absurdSentence.Holds M := by
  rintro ⟨_, h⟩
  exact h (fun i ↦ nomatch i)

/-- **The ground field.** With $s(n)=p^n$, $v_{\mathbb Q_p}(p)=[\mathbb Q_p:\mathbb Q_p]=1$,
so $G_p$ holds and the guarded false sentence fails. -/
public theorem groundField (p : ℕ) [Fact p.Prime] :
    let π : Uniformizer p ℚ_[p] := ⟨p, normalizedValuation_self p⟩
    (residueGuard p).Holds (model p ℚ_[p] π) ∧ ¬(guardImpl p absurdSentence).Holds
      (model p ℚ_[p] π) := by
  intro π
  have hg := (holds_residueGuard_iff π).2 (by simp [normalizedValuation_self])
  exact ⟨hg, fun h ↦ not_absurdSentence _ (holds_guardImpl.1 h hg)⟩

/-- **Unramified quadratic extensions.** In every quadratic $K/\mathbb Q_p$ with ramification
index $v_K(p)=1$, the guarded false sentence is true for every choice of cross-section. -/
public theorem unramifiedQuadratic (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Algebra ℚ_[p] K]
    [FiniteDimensional ℚ_[p] K] (π : Uniformizer p K) (h₂ : Module.finrank ℚ_[p] K = 2)
    (hunr : normalizedValuation p K (p : K) = 1) :
    (guardImpl p absurdSentence).Holds (model p K π) := by
  apply holds_guardImpl.2
  intro hg
  have he := (holds_residueGuard_iff π).1 hg
  rw [hunr, h₂] at he
  norm_num at he

open Polynomial IntermediateField IsLocalRing
open scoped IntermediateField

private theorem noResidueRoot : ∀ a : ZMod 3, a ^ 2 + 1 ≠ 0 := by decide

private theorem gaussianIrreducible : Irreducible (X ^ 2 + 1 : ℚ_[3][X]) := by
  let P : ℤ_[3][X] := X ^ 2 + 1
  have hm : P.Monic := by simpa [P] using (monic_X_pow_add_C (1 : ℤ_[3]) (by decide : 2 ≠ 0))
  have hirr : Irreducible (X ^ 2 + 1 : (ZMod 3)[X]) := by
    apply irreducible_of_degree_le_three_of_not_isRoot
    · simp
    · intro a
      simpa [IsRoot] using noResidueRoot a
  have hP := hm.irreducible_of_irreducible_map PadicInt.toZMod P (by simpa [P] using hirr)
  simpa [P] using (hm.irreducible_iff_irreducible_map_fraction_map (K := ℚ_[3])).mp hP

private theorem gaussianResidueDegree {K : Type} [Field K] [Algebra ℚ_[3] K]
    [FiniteDimensional ℚ_[3] K] (j : K) (hj : j ^ 2 + 1 = 0) : f 3 K ≠ 1 := by
  let base := intAlgebra 3 K
  let dvr := intDVR 3 K
  let localMap := intLocal 3 K
  let B := O 3 K
  let j₀ : B := ⟨j, X ^ 2 + 1, by simpa using monic_X_pow_add_C (1 : ℤ_[3]) (by decide : 2 ≠ 0),
    by simpa using hj⟩
  have eqB : j₀ ^ 2 + 1 = 0 := Subtype.ext hj
  let ρ := IsLocalRing.residue B
  have eqk : (ρ j₀) ^ 2 + 1 = 0 := by
    simpa only [map_add, map_pow, map_one, map_zero] using congrArg ρ eqB
  intro hf
  let ι := algebraMap (ResidueField ℤ_[3]) (ResidueField B)
  obtain ⟨a, ha⟩ := (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp hf).2 (ρ j₀)
  have eq₀ : a ^ 2 + 1 = 0 := ι.injective (by rw [map_add, map_pow, map_one, map_zero, ha, eqk])
  apply noResidueRoot (PadicInt.residueField a)
  simpa only [map_add, map_pow, map_one, map_zero] using congrArg PadicInt.residueField eq₀

/-- **The Gaussian extension at three.** Choose $i^2=-1$ in an algebraic closure of $\mathbb Q_3$
and put $K=\mathbb Q_3(i)$. Then $[K:\mathbb Q_3]=2$ and $v_K(3)=1$. For each choice of
cross-section, $K\not\models G_3$ and $K\models G_3\to\bot$ in guarded prenex form. -/
public theorem threeAdicGaussian :
    let i := (IsAlgClosed.exists_pow_nat_eq (-1 : AlgebraicClosure ℚ_[3]) Nat.zero_lt_two).choose
    let K := ℚ_[3]⟮i⟯
    Module.finrank ℚ_[3] K = 2 ∧ normalizedValuation 3 K 3 = 1 ∧ ∀ π : Uniformizer 3 K,
      ¬(residueGuard 3).Holds (model 3 K π) ∧ (guardImpl 3 absurdSentence).Holds (model 3 K π) := by
  intro i K
  have hi : i ^ 2 = -1 :=
    (IsAlgClosed.exists_pow_nat_eq (-1 : AlgebraicClosure ℚ_[3]) Nat.zero_lt_two).choose_spec
  have hroot : aeval i (X ^ 2 + 1 : ℚ_[3][X]) = 0 := by simp [hi]
  have hm : (X ^ 2 + 1 : ℚ_[3][X]).Monic := by
    simpa using monic_X_pow_add_C (1 : ℚ_[3]) (by decide : 2 ≠ 0)
  have hmin := minpoly.eq_of_irreducible_of_monic gaussianIrreducible hroot hm
  have hdeg : Module.finrank ℚ_[3] K = 2 := by
    rw [adjoin.finrank ⟨_, hm, hroot⟩, ← hmin]
    simp
  have hnr := gaussianResidueDegree (K := K) (AdjoinSimple.gen ℚ_[3] i)
    (Subtype.ext (show i ^ 2 + 1 = 0 by rw [hi, neg_add_cancel]))
  have hef := fundamental 3 K
  rw [hdeg] at hef
  have hf : f 3 K = 2 := ((Nat.dvd_prime Nat.prime_two).1
    (hef ▸ Nat.dvd_mul_left (f 3 K) (e 3 K))).resolve_left hnr
  rw [hf] at hef
  have he : e 3 K = 1 := by omega
  have hv := valuation_prime 3 K
  rw [he, Nat.cast_one] at hv
  refine ⟨hdeg, by simpa only [Nat.cast_ofNat] using hv, fun π ↦
    ⟨?_, unramifiedQuadratic 3 K π hdeg hv⟩⟩
  intro hg
  have hbad := (holds_residueGuard_iff π).1 hg
  rw [hv, hdeg] at hbad
  norm_num at hbad

end ValuedFieldGuard.Tests
