/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.Curve.WeilReciprocity
import MathlibExt.AlgebraicGeometry.Curve.RationalWeilReciprocity
import MathlibExt.AlgebraicGeometry.Curve.PlaceEvaluationLemmas
import Mathlib.Tactic

/-!
# A Weil divisor ratio on admissible representatives

All evaluations below are residues at the actual places of the function field. Weil
reciprocity compares the evaluations on the two principal divisors. The same comparison
with a moving function proves invariance; constants disappear on divisors of degree zero.
-/

namespace MathlibExt.NumberTheory
open AlgebraicCurve
noncomputable section
variable {K F : Type*} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
  [Algebra K F] [Algebra (RatFunc K) F] [IsScalarTower K (RatFunc K) F]
  [FiniteDimensional (RatFunc K) F]

/-- Evaluate a function on a divisor. All places in this function field are rational. -/
public def weilResidueProduct (f : F) (D : Divisor K F) : K :=
  CurveDivisor.evalFun f D (fun v _ ↦ v.isRational_of_isAlgClosed_of_finiteDimensional)
local notation "ev" => weilResidueProduct (K := K) (F := F)
omit [CharZero K] in
private lemma reg {f : F} {D : Divisor K F} (hf : f ≠ 0) (h : ∀ v ∈ D.support, v.ord f = 0) :
    ev f D ≠ 0 := by
  unfold weilResidueProduct; rw [CurveDivisor.evalFun_def]
  exact Finset.prod_ne_zero_iff.mpr fun v _ ↦ zpow_ne_zero _ (v.1.evalAt_ne_zero _ hf (h _ v.2))
omit [CharZero K] in
private lemma prodPow (f : F) (D : Divisor K F) (n : ℕ) : ev f (n • D) = ev f D ^ n := by
  simpa only [weilResidueProduct,natCast_zsmul, zpow_natCast] using
    CurveDivisor.evalFun_zsmul f D (n:ℤ)
    (fun v _ ↦ v.isRational_of_isAlgClosed_of_finiteDimensional)
    (fun v _ ↦ v.isRational_of_isAlgClosed_of_finiteDimensional)
omit [CharZero K] in
private lemma prodFunPow {f : F} (hf : f ≠ 0) (D : Divisor K F) (n : ℕ)
    (h : ∀ v ∈ D.support, v.ord f = 0) : ev (f^n) D = ev f D ^ n := by
  simpa only [weilResidueProduct,zpow_natCast] using
    CurveDivisor.evalFun_zpow_left hf (D := D) (n:ℤ)
    (fun v _ ↦ v.isRational_of_isAlgClosed_of_finiteDimensional) h
private lemma leftMove {D E B : Divisor K F} {f t g : F} {n : ℕ} (ht : t ≠ 0) (hg : g ≠ 0)
    (hE : ∀ v, (n • E) v = v.ord t) (hB : ∀ v, B v = v.ord g)
    (hfE : ∀ v ∈ E.support, v.ord f = 0) (hf : f ≠ 0)
    (htD : ∀ v ∈ D.support, v.ord t = 0) (hgE : ∀ v ∈ E.support, v.ord g = 0) :
    ev (f*g^n) E / ev t (D+B) = ev f E / ev t D := by
  classical
  have htB (v) (hv : v ∈ B.support) : v.ord t = 0 := by
    have hnz := Finsupp.mem_support_iff.mp hv; rw [hB] at hnz
    have he : v ∉ E.support := fun he ↦ hnz (hgE _ he)
    rw [← hE, Finsupp.smul_apply, Finsupp.notMem_support_iff.mp he,smul_zero]
  have dis (v : Place K F) : v.ord g = 0 ∨ v.ord t = 0 := by
    by_cases h : v ∈ B.support
    · exact Or.inr (htB _ h)
    · exact Or.inl ((hB _).symm.trans (Finsupp.notMem_support_iff.mp h))
  have recip : ev g (n • E) = ev t B := weilReciprocity K F g t B (n • E) hg ht hB hE dis _ _
  rw [prodPow] at recip
  unfold weilResidueProduct
  rw [CurveDivisor.evalFun_mul _ (fun v hv ↦ v.mem_of_ord_nonneg hf (hfE _ hv).ge)
      (fun v hv ↦ pow_mem (v.mem_of_ord_nonneg hg (hgE _ hv).ge) _),
    CurveDivisor.evalFun_add t (fun v _ ↦ v.isRational_of_isAlgClosed_of_finiteDimensional)
      (fun v _ ↦ v.isRational_of_isAlgClosed_of_finiteDimensional) _
      (fun v h hv ↦ v.evalAt_ne_zero h ht (htD _ hv))
      (fun v h hv ↦ v.evalAt_ne_zero h ht (htB _ hv))]
  change ev f E * ev (g^n) E / (ev t D*ev t B) = _
  rw [prodFunPow hg _ _ hgE,recip]; field_simp [reg ht htB]; rfl

/-- **The Weil divisor ratio is an nth root of unity and survives principal moves.**
For disjoint degree-zero representatives whose $n$-multiples are principal, the formula
is unchanged by a principal move admissible in either argument. It is unchanged under
rescaling either function by a nonzero constant. The hypothesis `0 < n` is the source's
standing assumption on `n` and is not used in the proof.

Source: Andrew V. Sutherland, MIT 18.783 *Elliptic Curves*, Spring 2019, Lecture 24,
Definition 24.19 and Lemma 24.21, p. 9,
<https://math.mit.edu/classes/18.783/2019/LectureNotes24.pdf>.
This is the characteristic-zero case, proved using Weil reciprocity. -/
public theorem weil_divisor_ratio_invariant_under_principal_moves (n : ℕ) (_hn : 0 < n)
    (D E : Divisor K F) (dD : D.degree = 0) (dE : E.degree = 0)
    (h : Disjoint D.support E.support) (f t : F) (hf : f ≠ 0) (ht : t ≠ 0)
    (hD : ∀ v, (n • D) v = v.ord f) (hE : ∀ v, (n • E) v = v.ord t) :
    let e := weilResidueProduct f E / weilResidueProduct t D
    e^n = 1 ∧ (∀ (B : Divisor K F) (g : F), g ≠ 0 → (∀ v, B v = v.ord g) →
      (Disjoint B.support E.support →
        weilResidueProduct (f*g^n) E / weilResidueProduct t (D+B) = e) ∧
      (Disjoint B.support D.support →
        weilResidueProduct f (E+B) / weilResidueProduct (t*g^n) D = e)) ∧
    ∀ c d : Kˣ, weilResidueProduct (algebraMap K F c * f) E /
      weilResidueProduct (algebraMap K F d * t) D = e := by
  classical
  intro e
  have away {A B : Divisor K F} {g : F} (H : Disjoint A.support B.support)
      (hg : ∀ v, (n • A) v = v.ord g) (v) (hv : v ∈ B.support) : v.ord g = 0 := by
    rw [← hg,Finsupp.smul_apply,
      Finsupp.notMem_support_iff.mp (Finset.disjoint_left.mp H.symm hv),smul_zero]
  have fE := away h hD; have tD := away h.symm hE
  have rr : ev f (n • E) = ev t (n • D) := weilReciprocity K F f t _ _ hf ht hD hE (fun v ↦ by
    by_cases hv : v ∈ D.support
    · exact Or.inr (tD _ hv)
    · exact Or.inl (by rw [← hD,Finsupp.smul_apply,Finsupp.notMem_support_iff.mp hv,smul_zero])) _ _
  rw [prodPow,prodPow] at rr
  refine ⟨?_,?_,?_⟩
  · dsimp [e]; rw [div_pow,← rr,div_self (pow_ne_zero _ (reg hf fE))]
  · intro B g hg Bdiv
    have gAway {A : Divisor K F} (H : Disjoint B.support A.support) (v) (hv : v ∈ A.support) :
        v.ord g = 0 :=
      (Bdiv _).symm.trans (Finsupp.notMem_support_iff.mp (Finset.disjoint_left.mp H.symm hv))
    refine ⟨fun H ↦ leftMove ht hg hE Bdiv fE hf tD (gAway H),fun H ↦ ?_⟩
    simpa only [inv_div] using congrArg Inv.inv (leftMove hf hg hD Bdiv tD ht fE (gAway H))
  · intro c d
    have con (A : Divisor K F) (ha : A.degree = 0) (u : Kˣ) (g : F) (hg : g ≠ 0)
        (gu : ∀ v ∈ A.support, v.ord g = 0) : ev (algebraMap K F u*g) A = ev g A := by
      have dz : A.sum (fun _ n ↦ n) = 0 := by
        rw [← ha]; unfold Divisor.degree; rw [Finsupp.liftAddHom_apply]
        apply Finsupp.sum_congr; intro v hv
        rw [AddMonoidHom.mulRight_apply,(Place.isRational_iff_deg_eq_one v).mp
          (v.isRational_of_isAlgClosed_of_finiteDimensional),Nat.cast_one,mul_one]
      unfold weilResidueProduct
      rw [CurveDivisor.evalFun_mul _ (fun v _ ↦ v.algebraMap_mem _)
        (fun v hv ↦ v.mem_of_ord_nonneg hg (gu _ hv).ge)]
      rw [CurveDivisor.evalFun_eq_prod _ _ _ (fun _ ↦ (u:K))
        (fun v hv _ ↦ v.evalAt_algebraMap hv _)]
      have powSum : A.prod (fun _ n ↦ (u:K)^n) = u ^ (A.sum fun _ n ↦ n) := by
        exact RationalFunctionField.zpow_sum_eq_prod u.ne_zero _ _
      rw [powSum,dz]; simp
    rw [con E dE c f hf fE,con D dD d t ht tD]

end
end MathlibExt.NumberTheory
