/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Martinet's asymptotically-good totally real towers

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

Attribution and modification notice (Apache License 2.0, Section 4):
taken from leanprover/lean-eval at commit
38361be884302c7edce1908c4aef8296eb2cb27e, module `LeanEval.NumberTheory.MartinetTotallyRealTowers` — martinet_totally_real_towers (manifest `manifests/problems/martinet_totally_real_towers.toml`, rev 1, submitter Kim Morrison, status active) —
distributed under the Apache License, Version 2.0. lean-eval ships no
`NOTICE` file. Changes made: converted each `@[eval_problem]` theorem
into a Batteries `theorem_wanted` (data/instance holes into
`def_wanted`), replaced `EvalTools.Markers` with
`Batteries.Util.ProofWanted`, inlined any `LeanEval` helper modules,
and placed the declarations in the `MathlibExt.NumberTheory.MartinetTotallyRealTowersWanted` namespace. Mathematical
statements are unchanged. Source: Theorem 3.2 of T. F. Bloom, W. Sawin, C. Schildkraut, D. Zhelezov, *The sum-product conjecture is false for real numbers*, arXiv:2605.28781. Lean axiom: https://github.com/mathlib-initiative/sum_product (SumProduct.exists_totallyReal_discr_le). Underlying result: J. Martinet, *Tours de corps de classes et estimations de discriminants*, Invent. Math. 44 (1978), 65–73.
-/

/-
This module moves the statement and docstring of `exists_totallyReal_discr_le` from
`WantedExt/NumberTheory/MartinetTotallyRealTowersWanted.lean` and supplies a proof.
-/
module

public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import MathlibExt.NumberTheory.NumberField.MartinetTowers.Internal.ClassGroupLSeries
import MathlibExt.NumberTheory.NumberField.MartinetTowers.Internal.LocalTests
import MathlibExt.NumberTheory.NumberField.MartinetTowers.Internal.OcticField
import MathlibExt.NumberTheory.NumberField.MartinetTowers.Internal.TwoGroupBounds

/-!
# Martinet's totally real towers

`MathlibExt.NumberTheory.MartinetTotallyRealTowers.exists_isTotallyReal_abs_discr_le_1156_pow`:
for every `N` there is a totally real number field `K` of some degree `d ≥ N` with
`|Δ_K| ≤ 1156 ^ d`. The statement `exists_totallyReal_discr_le`, with an unspecified constant,
follows.
-/

public section

namespace MathlibExt.NumberTheory.MartinetTotallyRealTowers.Internal

open NumberField NumberField.InfinitePlace Polynomial
open scoped NumberField

noncomputable section

private def Tower : Prop := ∀ N : ℕ, ∃ d ≥ N,
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : IsTotallyReal K),
      Module.finrank ℚ K = d ∧ |(NumberField.discr K : ℝ)| ≤ 1156 ^ d

private def UnramifiedTower : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : NumberField K),
    (discr K).natAbs ≤ 1156 ^ Module.finrank ℚ K ∧
    ∀ M : ℕ, ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : IsTotallyReal L)
      (_ : Algebra K L), M ≤ Module.finrank K L ∧
        ∀ P : Ideal (𝓞 L), ∀ [P.IsMaximal], Algebra.IsUnramifiedAt (𝓞 K) P

attribute [local instance] FractionRing.liftAlgebra in
private theorem tower_of_unramified (h : UnramifiedTower) : Tower := by
  obtain ⟨K, _, _, hK, h⟩ := h
  intro N
  obtain ⟨L, _, _, _, _, hL, hun⟩ := h N
  have hdiff : differentIdeal (𝓞 K) (𝓞 L) = ⊤ := by
    by_contra hne
    obtain ⟨P, hP, hdiv⟩ := Ideal.exists_le_maximal _ hne
    exact not_dvd_differentIdeal_iff.mpr (hun P) (Ideal.dvd_iff_le.mpr hdiv)
  have he := Module.finrank_mul_finrank ℚ K L
  have hdeg : N ≤ Module.finrank ℚ L := by
    rw [← he]
    exact hL.trans (Nat.le_mul_of_pos_left _ Module.finrank_pos)
  refine ⟨_, hdeg, L, inferInstance, inferInstance, inferInstance, rfl, ?_⟩
  have hb : (discr L).natAbs ≤ 1156 ^ Module.finrank ℚ L := by
    rw [natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow K (𝓞 K) L (𝓞 L),
      hdiff, Ideal.absNorm_top, one_mul, ← he, pow_mul]
    exact Nat.pow_le_pow_left hK _
  rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  exact_mod_cast hb

open Polynomial in
private def QuadStep (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] (c : ℕ) : Prop :=
  ∃ (a b : 𝓞 K) (x : 𝓞 L), Algebra.adjoin K {(x : L)} = ⊤ ∧
    x ^ 2 = algebraMap (𝓞 K) (𝓞 L) a * x + algebraMap (𝓞 K) (𝓞 L) b ∧
    a ^ 2 + 4 * b = (c : 𝓞 K)

open Polynomial in
attribute [local instance] FractionRing.liftAlgebra in
private theorem discr_step {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] {m c : ℕ} (h : QuadStep K L c) (hc : 0 < c)
    (hk : (discr K).natAbs ^ 2 ≤ m ^ Module.finrank ℚ K) :
    (discr L).natAbs ^ 2 ≤ (m * c) ^ Module.finrank ℚ L := by
  obtain ⟨a, b, x, hgen, hx, hab⟩ := h
  let p : (𝓞 K)[X] := X ^ 2 - C a * X - C b
  have hp : aeval x p = 0 := by simp [p, hx]
  have hmem : aeval x (derivative p) ∈ differentIdeal (𝓞 K) (𝓞 L) := by
    obtain ⟨q, hq⟩ := minpoly.isIntegrallyClosed_dvd (Algebra.IsIntegral.isIntegral x) hp
    rw [hq, derivative_mul, map_add, map_mul, map_mul, minpoly.aeval, zero_mul, add_zero]
    exact Ideal.mul_mem_right _ _ (aeval_derivative_mem_differentIdeal (𝓞 K) K L x hgen)
  have he : (aeval x (derivative p)) ^ 2 = (c : 𝓞 L) := by
    have h' := congrArg (algebraMap (𝓞 K) (𝓞 L)) hab
    simp only [map_add, map_mul, map_ofNat, map_pow, map_natCast] at h'
    simp [p, derivative_pow, map_ofNat]
    linear_combination 4 * hx + h'
  have hle : Ideal.absNorm (differentIdeal (𝓞 K) (𝓞 L)) ^ 2 ≤ c ^ Module.finrank ℚ L := by
    have hs : (c : 𝓞 L) ∈ (differentIdeal (𝓞 K) (𝓞 L)) ^ 2 := by
      rw [← he, sq, sq]
      exact Ideal.mul_mem_mul hmem hmem
    have hh := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).mpr hs)
    rw [map_pow, Ideal.absNorm_span_natCast, RingOfIntegers.rank] at hh
    exact Nat.le_of_dvd (by positivity) hh
  rw [natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow K (𝓞 K) L (𝓞 L),
    mul_pow, mul_pow, mul_comm (m ^ _), ← pow_mul, mul_comm (Module.finrank K L), pow_mul]
  apply Nat.mul_le_mul hle
  rw [← Module.finrank_mul_finrank ℚ K L, pow_mul]
  exact Nat.pow_le_pow_left hk _

private theorem tower_of_steps {F G K : Type} [Field F] [NumberField F] [Field G]
    [NumberField G] [Field K] [NumberField K] [Algebra F G] [Algebra G K]
    (hF : QuadStep ℚ F 8) (hG : QuadStep F G 29) (hK : QuadStep G K 4830)
    (h : ∀ M : ℕ, ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : IsTotallyReal L)
      (_ : Algebra K L), M ≤ Module.finrank K L ∧
        ∀ P : Ideal (𝓞 L), ∀ [P.IsMaximal], Algebra.IsUnramifiedAt (𝓞 K) P) : Tower := by
  apply tower_of_unramified
  refine ⟨K, inferInstance, inferInstance, ?_, h⟩
  have h₁ := discr_step hF (by decide) (m := 1) (by simp)
  have h₂ := discr_step hG (by decide) h₁
  have h₃ := discr_step hK (by decide) h₂
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  rw [← pow_mul, mul_comm (Module.finrank ℚ K), pow_mul]
  exact h₃.trans (Nat.pow_le_pow_left (by decide) _)

private theorem realStep (K : Type) [Field K] [NumberField K] [Algebra K ℝ]
    (t : ℝ) (a b : 𝓞 K) (c : ℕ)
    (ht : t ^ 2 = ((algebraMap K ℝ).comp (algebraMap (𝓞 K) K)) a * t +
      ((algebraMap K ℝ).comp (algebraMap (𝓞 K) K)) b)
    (hab : a ^ 2 + 4 * b = c) : ∃ _ : NumberField (adj K t), QuadStep K (adj K t) c := by
  have ht' := isIntegral_of_sq_eq (a : K) (b : K) t ht
  have : Module.Finite K (adj K t) := IntermediateField.adjoin.finiteDimensional ht'
  let _ := NumberField.of_module_finite K (adj K t)
  have : IsScalarTower ℤ (𝓞 K) (adj K t) := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  let y := IntermediateField.AdjoinSimple.gen K t
  have hy : y ^ 2 = algebraMap (𝓞 K) (adj K t) a * y + algebraMap (𝓞 K) (adj K t) b := by
    apply (algebraMap (adj K t) ℝ).injective
    rw [map_pow, map_add, map_mul]
    exact ht
  have hy' : IsIntegral ℤ y := isIntegral_trans y (isIntegral_of_sq_eq a b y hy)
  let x : 𝓞 (adj K t) := ⟨y, hy'⟩
  refine ⟨inferInstance, a, b, x, ?_, ?_, hab⟩
  · exact (IntermediateField.adjoin.powerBasis ht').adjoin_gen_eq_top
  · apply Subtype.ext
    exact hy

private def HasLargeUnramified (K : Type) [Field K] [NumberField K] : Prop :=
  ∀ M : ℕ, ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : IsTotallyReal L)
      (_ : Algebra K L), M ≤ Module.finrank K L ∧
        ∀ P : Ideal (𝓞 L), ∀ [P.IsMaximal], Algebra.IsUnramifiedAt (𝓞 K) P

private def Layer (K L : Type) [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra K L] : Prop :=
  IsTotallyReal L ∧ IsGalois K L ∧ IsPGroup 2 (L ≃ₐ[K] L) ∧
    ∀ P : Ideal (𝓞 L), ∀ [P.IsMaximal], Algebra.IsUnramifiedAt (𝓞 K) P

private def MaxLayer (K L : Type) [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra K L] : Prop := Layer K L ∧
    ∀ (E : Type) [Field E] [NumberField E] [Algebra K E], Layer K E →
      Module.finrank K E ≤ Module.finrank K L

private theorem maximal_of_bounded (K : Type) [Field K] [NumberField K] [IsTotallyReal K]
    (h : ¬ HasLargeUnramified K) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L), MaxLayer K L := by
  classical
  unfold HasLargeUnramified at h
  push Not at h
  obtain ⟨M, hm⟩ := h
  let P : ℕ → Prop := fun n => ∃ (L : Type) (_ : Field L) (_ : NumberField L)
    (_ : Algebra K L), Layer K L ∧ Module.finrank K L = n
  have hub (n) (hn : P n) : n ≤ M := by
    obtain ⟨L, f, nf, a, hl, rfl⟩ := hn
    by_contra! hgt
    obtain ⟨P, hP, hbad⟩ := hm L f nf hl.1 a hgt.le
    exact hbad (hl.2.2.2 P)
  have hp : P (Module.finrank K K) := by
    refine ⟨K, inferInstance, inferInstance, inferInstance, ⟨inferInstance, IsGalois.self K,
      IsPGroup.of_subsingleton _ _, ?_⟩, rfl⟩
    intro P hP
    exact (Algebra.formallyUnramified_iff_forall (R := 𝓞 K) (A := 𝓞 K)).mp
      (by infer_instance) ⟨P, hP.isPrime⟩
  obtain ⟨L, f, nf, a, hL, he⟩ := Nat.findGreatest_spec (hub _ hp) hp
  refine ⟨L, f, nf, a, hL, ?_⟩
  intro E f' ne ae he'
  rw [he]
  have hE : P (Module.finrank K E) := ⟨E, f', ne, ae, he', rfl⟩
  exact Nat.le_findGreatest (hub _ hE) hE

private theorem maximal_square {K L : Type} [Field K] [Field L] [NumberField K]
    [NumberField L] [Algebra K L] (h : MaxLayer K L) {a : L} (ha : a ≠ 0)
    (hg : ∀ g : L ≃ₐ[K] L, ∃ y, g a = a * y ^ 2) (hc : UnramifiedRadicand a) :
    ∃ z : L, a = z ^ 2 := by
  have _ := h.1.1
  have _ := h.1.2.1
  by_contra hs
  obtain ⟨M, m, nm, am, hm, hl⟩ := exists_larger_layer h.1.2.2.1 h.1.2.2.2 ha hg hc
    fun ⟨b, hb⟩ => hs ⟨b, hb⟩
  exact (hl.not_ge (h.2 M hm)).elim

open NumberField.QuadraticTower.Internal (PrimeAt translate act ord_translate) in
private theorem infiniteExtensions (nK : NumberField fieldK) : HasLargeUnramified fieldK := by
  have := isTotallyReal_fieldK
  by_contra hn
  obtain ⟨L, f, nl, a, hl⟩ := maximal_of_bounded fieldK hn
  have _ := hl.1.1
  have _ := hl.1.2.1
  have hu (Q : IsDedekindDomain.HeightOneSpectrum (𝓞 L)) :
      Algebra.IsUnramifiedAt (𝓞 fieldK) Q.asIdeal := hl.1.2.2.2 Q.asIdeal
  refine false_of_radicands_of_norms_of_classes hl.1.2.2.1 ?_ ?_ ?_
  · obtain ⟨s, hs, hc⟩ := exists_unramifiedRadicand_classes
    refine ⟨s, hs, fun i => ?_⟩
    obtain ⟨z, hz⟩ := maximal_square hl ((_root_.map_ne_zero _).mpr (s i).ne_zero)
      (fun g => ⟨1, by rw [AlgEquiv.commutes, one_pow, mul_one]⟩) (hc i).map
    exact ⟨z, hz⟩
  · refine ⟨Set.range fun P : PrimeAt L => P.valuationOfNeZero, ?_⟩
    intro H J hH hi t ht nt a ha he
    obtain ⟨z, hz, haz⟩ := SUnits.global_norm (K := fieldK) (E := L) SUnits.firstAll hu H J hH hi
      t ht nt a (fun g hg => congrArg Units.val (ha g hg)) (by
        intro P x hx nx hm
        rw [SUnits.ord_eq_valuationOfNeZero]
        refine (he _ ⟨P, rfl⟩ x hx nx fun b => ?_).neg
        have e := ord_translate x P b
        rw [show translate x P = P from IsDedekindDomain.HeightOneSpectrum.ext hm,
          show act x b = x • b from Units.ext rfl, SUnits.ord_eq_valuationOfNeZero,
          SUnits.ord_eq_valuationOfNeZero, neg_inj] at e
        exact Multiplicative.toAdd.injective e)
    exact ⟨z, fun g hg => Units.ext (hz g hg), Units.ext haz⟩
  · intro I _ x hx
    obtain ⟨n, s, hs, r, hr⟩ := localTests (K := fieldK) (L := L) hu finrank_fieldK_le I x hx
    refine ⟨n, s, hs, r, fun p q hpq => ?_⟩
    have h1 := (x q.1).ne_zero
    have h2 : algebraMap fieldK L (s q.2) ≠ 0 := (_root_.map_ne_zero _).mpr (s q.2).ne_zero
    have h3 : algebraMap fieldK L (s p.2) ≠ 0 := (_root_.map_ne_zero _).mpr (s p.2).ne_zero
    refine maximal_square hl (div_ne_zero (mul_ne_zero (x p.1).ne_zero h3) (mul_ne_zero h1 h2))
      (fun g => ?_) (hr p q hpq)
    obtain ⟨y, hy⟩ := hx p.1 g
    obtain ⟨u, hu⟩ := hx q.1 g
    have hu0 : u ≠ 0 := by
      rintro rfl
      rw [zero_pow two_ne_zero, mul_zero] at hu
      exact h1 ((map_eq_zero_iff g g.injective).mp hu)
    refine ⟨y / u, ?_⟩
    rw [map_div₀, map_mul, map_mul, AlgEquiv.commutes, AlgEquiv.commutes, hy, hu]
    field_simp

private theorem martinet : Tower := by
  obtain ⟨nF, hF⟩ := realStep ℚ (Real.sqrt 2) 0 2 8 (by rw [map_zero, map_ofNat]; norm_num)
    (by norm_num)
  obtain ⟨nG, hG⟩ := realStep fieldF ((1 + Real.sqrt 29) / 2) 1 7 29 (by
    rw [map_one, map_ofNat]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 29)]) (by norm_num)
  let y : fieldF := IntermediateField.AdjoinSimple.gen ℚ (Real.sqrt 2)
  let z := algebraMap fieldF fieldG y
  have hz : algebraMap fieldG ℝ z = Real.sqrt 2 := rfl
  have hs : z ^ 2 = 2 := by
    apply (algebraMap fieldG ℝ).injective
    rw [map_pow, hz, map_ofNat, Real.sq_sqrt (by norm_num)]
  have hi : IsIntegral ℤ z := isIntegral_of_sq_eq (0 : ℤ) 2 z (by simpa using hs)
  let a : 𝓞 fieldG := ⟨z, hi⟩
  have ha : a ^ 2 = 2 := Subtype.ext hs
  obtain ⟨nK, hK⟩ := realStep fieldG ((Real.sqrt 2 + Real.sqrt 4830) / 2) a 1207 4830 (by
    rw [show ((algebraMap fieldG ℝ).comp (algebraMap (𝓞 fieldG) fieldG)) a = Real.sqrt 2 from hz,
      map_ofNat]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 4830),
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]) (by rw [ha]; norm_num)
  exact tower_of_steps hF hG hK (infiniteExtensions nK)

end

end MathlibExt.NumberTheory.MartinetTotallyRealTowers.Internal

namespace MathlibExt.NumberTheory.MartinetTotallyRealTowers

/-- **Totally real number fields of large degree with root discriminant at most $1156$.** For
every $N \in \mathbb{N}$ there exist a natural number $d \ge N$ and a totally real number field
$K$ of degree $[K : \mathbb{Q}] = d$ whose discriminant $\Delta_K$ satisfies
$|\Delta_K| \le 1156^d$.

Source: formalized here. With an unspecified constant in place of $1156$, this is Theorem 3.2 of
T. F. Bloom, W. Sawin, C. Schildkraut, D. Zhelezov, *The sum-product conjecture is false for real
numbers*, arXiv:2605.28781; J. Martinet, *Tours de corps de classes et estimations de
discriminants*, Invent. Math. 44 (1978), 65–73. -/
theorem exists_isTotallyReal_abs_discr_le_1156_pow (N : ℕ) :
    ∃ d : ℕ, N ≤ d ∧
      ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : NumberField.IsTotallyReal K),
        Module.finrank ℚ K = d ∧ |(NumberField.discr K : ℝ)| ≤ 1156 ^ d :=
  Internal.martinet N

end MathlibExt.NumberTheory.MartinetTotallyRealTowers

namespace MathlibExt.NumberTheory.MartinetTotallyRealTowersWanted
namespace NumberTheory

open NumberField

/-- **Martinet's totally real towers.** There is a real constant $C > 0$ such that for every
$N \in \mathbb{N}$ there exist a natural number $d \ge N$ and a totally real number field $K$ of
degree $[K : \mathbb{Q}] = d$ whose discriminant $\Delta_K$ satisfies $|\Delta_K| \le C^d$.

Source: Theorem 3.2 of T. F. Bloom, W. Sawin, C. Schildkraut, D. Zhelezov, *The sum-product
conjecture is false for real numbers*, arXiv:2605.28781. Lean axiom:
https://github.com/mathlib-initiative/sum_product (SumProduct.exists_totallyReal_discr_le).
Underlying result: J. Martinet, *Tours de corps de classes et estimations de discriminants*, Invent.
Math. 44 (1978), 65–73. Via leanprover/lean-eval@38361be, problem `martinet_totally_real_towers`. -/
theorem exists_totallyReal_discr_le :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, ∃ d : ℕ, N ≤ d ∧
      ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : NumberField.IsTotallyReal K),
        Module.finrank ℚ K = d ∧ |(NumberField.discr K : ℝ)| ≤ C ^ d :=
  ⟨1156, by norm_num, MartinetTotallyRealTowers.Internal.martinet⟩

end NumberTheory

end MathlibExt.NumberTheory.MartinetTotallyRealTowersWanted
