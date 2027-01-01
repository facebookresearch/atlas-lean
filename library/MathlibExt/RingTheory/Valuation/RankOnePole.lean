/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Order.Archimedean.Defs
public import Mathlib.RingTheory.Algebraic.Defs
public import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Valuation.Algebraic
import Mathlib.RingTheory.Valuation.Integers
import Mathlib.RingTheory.Valuation.IsTrivialOn
import Mathlib.RingTheory.Valuation.LocalSubring

/-!
# A valuation of rank one with a pole at a given transcendental element

Let `L / k` be a field extension and `z` an element of `L` transcendental over `k`. There is a
valuation subring of `L` that contains `k`, does not contain `z`, and has an archimedean value
group, that is, rank one (`Transcendental.exists_valuationSubring_mulArchimedean`). The extension
`L / k` may have any transcendence degree.
-/

public section

open Polynomial IntermediateField

section Pole

variable {K F : Type*} [Field K] [Field F] [Algebra K F] (V : ValuationSubring F) {x : F}
  (hK : ∀ c : K, algebraMap K F c ∈ V) (hx : 1 < V.valuation x)

include hK hx in
private theorem exists_valuation_pow_eq_div [Algebra.IsAlgebraic K⟮x⟯ F] {a : F} (ha : a ≠ 0) :
    ∃ n i j : ℕ, 0 < n ∧ V.valuation a ^ n = V.valuation x ^ i / V.valuation x ^ j := by
  obtain ⟨n, z, hn, -, he⟩ := V.valuation.exists_map_pow_eq_map_algebraMap_of_isAlgebraic
    (Algebra.IsAlgebraic.isAlgebraic (R := K⟮x⟯) a)
  obtain ⟨p, q, hpq⟩ := (mem_adjoin_simple_iff K z.val).mp z.property
  change V.valuation a ^ n = V.valuation z.val at he
  rw [hpq, Valuation.map_div] at he
  have hnz : V.valuation a ^ n ≠ 0 := pow_ne_zero _ (mt (map_eq_zero V.valuation).mp ha)
  have hp : p ≠ 0 := fun h ↦ hnz (by rw [he, h, _root_.map_zero, _root_.map_zero, zero_div])
  have hq : q ≠ 0 := fun h ↦ hnz (by rw [he, h, _root_.map_zero, _root_.map_zero, div_zero])
  have : V.valuation.IsTrivialOn K :=
    .of_le_one _ fun c ↦ (V.valuation_le_one_iff _).mpr (hK c)
  rw [valuation_aeval_eq_valuation_X_pow_natDegree_of_one_lt_valuation_X x hx hp,
    valuation_aeval_eq_valuation_X_pow_natDegree_of_one_lt_valuation_X x hx hq] at he
  exact ⟨_, _, _, hn, he⟩

include hK hx in
private theorem mulArchimedean_valueGroup_of_isAlgebraic [Algebra.IsAlgebraic K⟮x⟯ F] :
    MulArchimedean V.ValueGroup := by
  let v := V.valuation
  have hp : 0 < v x := zero_lt_one.trans hx
  refine ⟨fun a {b} hb ↦ ?_⟩
  obtain ⟨c, rfl⟩ := V.valuation_surjective a
  obtain ⟨d, rfl⟩ := V.valuation_surjective b
  rcases le_or_gt (v c) 1 with h | h
  · exact ⟨0, by rw [pow_zero]; exact h⟩
  have hc0 : c ≠ 0 := fun h' ↦ by rw [h', _root_.map_zero] at h; exact not_lt_zero h
  have hd0 : d ≠ 0 := fun h' ↦ by rw [h', _root_.map_zero] at hb; exact not_lt_zero hb
  obtain ⟨n, i, j, hn, he⟩ := exists_valuation_pow_eq_div V hK hx hc0
  obtain ⟨m, s, t, hm, hf⟩ := exists_valuation_pow_eq_div V hK hx hd0
  have hst : t < s := by
    have hlt := one_lt_pow₀ hb hm.ne'
    rw [hf, one_lt_div₀ (pow_pos hp _)] at hlt
    exact lt_of_not_ge fun h ↦ hlt.not_ge (pow_le_pow_right₀ hx.le h)
  have hge : v x ≤ v d ^ m := by
    rw [hf, le_div_iff₀ (pow_pos hp _), ← pow_succ']
    exact pow_le_pow_right₀ hx.le hst
  refine ⟨m * i, ?_⟩
  calc
    v c ≤ v c ^ n := by simpa using pow_le_pow_right₀ h.le hn
    _ ≤ v x ^ i := by
      rw [he]
      exact (div_le_iff₀ (pow_pos hp _)).mpr
        (le_mul_of_one_le_right zero_le (one_le_pow₀ hx.le))
    _ ≤ (v d ^ m) ^ i := pow_le_pow_left₀ zero_le hge _
    _ = v d ^ (m * i) := (pow_mul ..).symm

end Pole

variable {k L : Type*} [Field k] [Field L] [Algebra k L]

-- The other elements of a transcendence basis containing `z` generate the field `M`.
private theorem Transcendental.exists_intermediateField {z : L} (hz : Transcendental k z) :
    ∃ M : IntermediateField k L, Transcendental M z ∧ Algebra.IsAlgebraic M⟮z⟯ L := by
  have hi : AlgebraicIndepOn k id ({z} : Set L) :=
    (algebraicIndependent_singleton_iff (⟨z, rfl⟩ : ({z} : Set L))).mpr hz
  obtain ⟨s, hs, hbas⟩ := exists_isTranscendenceBasis_superset hi
  let i : s := ⟨z, hs rfl⟩
  let T := (Subtype.val : s → L) '' ({i}ᶜ : Set s)
  let M := IntermediateField.adjoin k T
  have ht : Transcendental M z := IntermediateField.transcendental_adjoin_iff.mpr
    (hbas.1.transcendental_adjoin (i := i) (s := {i}ᶜ) (by simp))
  have hun : T ∪ {z} = s := by
    ext y
    constructor
    · rintro (⟨a, -, rfl⟩ | rfl)
      · exact a.property
      · exact i.property
    · intro hy
      by_cases h : y = z
      · exact Or.inr h
      · exact Or.inl ⟨⟨y, hy⟩, fun he ↦ h (congrArg Subtype.val he), rfl⟩
  have he : M⟮z⟯.restrictScalars k = IntermediateField.adjoin k s := by
    unfold M
    rw [IntermediateField.adjoin_adjoin_left, hun]
  have h := hbas.isAlgebraic_field
  rw [Subtype.range_coe, ← he] at h
  exact ⟨M, ht, h⟩

/-- **A rank-one valuation with a pole at a transcendental element.** Let `L` be an extension of a
field `k` and `z` an element of `L` transcendental over `k`. There is a valuation subring of `L`
that contains `k`, does not contain `z`, and has an archimedean value group. -/
theorem Transcendental.exists_valuationSubring_mulArchimedean {z : L} (hz : Transcendental k z) :
    ∃ W : ValuationSubring L, (∀ c, algebraMap k L c ∈ W) ∧ z ∉ W ∧
      MulArchimedean W.ValueGroup := by
  obtain ⟨M, ht, hM⟩ := hz.exists_intermediateField
  let S := (integralClosure M L).toSubring
  have hS : IsIntegrallyClosedIn S L := by
    rw [Subring.isIntegrallyClosedIn_iff]
    intro b hb
    have hb' : IsIntegral (integralClosure M L) b := hb
    exact isIntegral_trans b hb'
  have hnot : z ∉ S := fun h ↦ ht (show IsIntegral M z from h).isAlgebraic
  obtain ⟨W, hw, ho⟩ := S.exists_le_valuationSubring_of_isIntegrallyClosedIn hnot
  have hc (c : M) : algebraMap M L c ∈ W := hw ((integralClosure M L).algebraMap_mem c)
  exact ⟨W, fun c ↦ hc (algebraMap k M c), ho, mulArchimedean_valueGroup_of_isAlgebraic W hc
    (lt_of_not_ge (mt (W.valuation_le_one_iff z).mp ho))⟩
