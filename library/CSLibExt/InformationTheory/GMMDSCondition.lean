/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.GMMDSZeroPatterns
public import CSLibExt.Coding.LinearCode
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.RingTheory.Localization.FractionRing

import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Zero patterns and the GM-MDS condition

Over a field, for `1 ≤ k ≤ n`, an MDS generator attaining prescribed zeros
satisfies the common-zero bound. Conversely, admissibility makes the generic
matrix an MDS generator over its rational function field.

## References

* Son Hoang Dau, Wentu Song, Zheng Dong, Chau Yuen, "Balanced sparsest generator
  matrices for MDS codes", ISIT (2013).
* Shachar Lovett, "MDS matrices over small fields: a proof of the GM-MDS conjecture",
  FOCS (2018); arXiv:1803.02523.
-/

@[expose] public section

namespace Cslib.CodingTheory.GMMDS

/-- A `k × n` matrix over a field `F` is an MDS generator if its row span has dimension `k`
over `F` and minimum Hamming distance `n − k + 1`. -/
def IsMDSGenerator {F : Type*} [Field F] {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) F) : Prop := by
  classical
  exact Module.finrank F (LinearCode.ofGenerator G) = k ∧
    (LinearCode.ofGenerator G).minDist = ((n - k + 1 : ℕ) : ℕ∞)

/-- **Generic matrix with prescribed zeros.** The generic matrix attaining `Z`: prescribed entries
are zero, and every other entry is an independent indeterminate in the field of rational functions
over `F`. -/
noncomputable def genericMatrix (F : Type*) [Field F] {k n : ℕ}
    (Z : Fin k → Finset (Fin n)) :
    Matrix (Fin k) (Fin n) (FractionRing (MvPolynomial (Fin k × Fin n) F)) :=
  fun i j ↦ if j ∈ Z i then 0 else
    algebraMap (MvPolynomial (Fin k × Fin n) F)
      (FractionRing (MvPolynomial (Fin k × Fin n) F)) (MvPolynomial.X (i, j))

open scoped Matrix

private theorem generic_restrict_injective (F : Type*) [Field F] {k n : ℕ}
    (Z : Fin k → Finset (Fin n)) (hZ : IsAdmissible Z)
    (S : Finset (Fin n)) (hS : S.card = k) :
    Function.Injective (Matrix.vecMulLinear
      (fun i (s : S) ↦ genericMatrix F Z i s)) := by
  classical
  have hHall : ∀ I : Finset (Fin k), I.card ≤
      (Finset.univ.filter fun s : S ↦ ∃ i ∈ I, s.val ∉ Z i).card := by
    intro I
    by_cases hI : I.Nonempty
    · let T := Finset.univ.filter fun s : S ↦ ∀ i ∈ I, s.val ∈ Z i
      have hT : T.card ≤ (Finset.univ.filter fun j ↦ ∀ i ∈ I, j ∈ Z i).card := by
        apply Finset.card_le_card_of_injOn Subtype.val
        · intro s hs
          simpa [T] using hs
        · intro a _ b _ h
          exact Subtype.ext h
      have hpart := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset S)) (p := fun s ↦ ∀ i ∈ I, s.val ∈ Z i)
      have hz := hZ I hI
      simp only [Finset.card_univ, Fintype.card_coe, hS] at hpart
      have hnot : (Finset.univ.filter fun s : S ↦ ¬ ∀ i ∈ I, s.val ∈ Z i) =
          (Finset.univ.filter fun s : S ↦ ∃ i ∈ I, s.val ∉ Z i) := by
        ext s
        simp
      rw [hnot] at hpart
      change (Finset.univ.filter fun s : S ↦ ∀ i ∈ I, s.val ∈ Z i).card ≤ _ at hT
      omega
    · have : I = ∅ := Finset.not_nonempty_iff_eq_empty.mp hI
      simp [this]
  obtain ⟨f, hf, hfree⟩ :=
    (Fintype.all_card_le_filter_rel_iff_exists_injective
      (fun (i : Fin k) (s : S) ↦ s.val ∉ Z i)).mp (by
        intro I
        convert hHall I using 1
        congr 1
        ext s
        simp)
  let P : Matrix (Fin k) (Fin k) (MvPolynomial (Fin k × Fin n) F) :=
    fun i j ↦ if (f j).val ∈ Z i then 0 else MvPolynomial.X (i, (f j).val)
  let ev := MvPolynomial.eval (fun p : Fin k × Fin n ↦
    if p.2 = (f p.1).val then (1 : F) else 0)
  have heval : ev.mapMatrix P = 1 := by
    ext i j
    change ev (P i j) = (1 : Matrix (Fin k) (Fin k) F) i j
    by_cases hij : i = j
    · subst j
      simp [P, ev, hfree]
    · have hne : (f j).val ≠ (f i).val := by
        intro h
        exact hij (hf (Subtype.ext h)).symm
      by_cases hz : (f j).val ∈ Z i <;>
        simp [P, ev, hz, hij, hne]
  have hP : P.det ≠ 0 := by
    intro h
    have : ev P.det = 0 := by rw [h, map_zero]
    rw [RingHom.map_det, heval, Matrix.det_one] at this
    exact one_ne_zero this
  let R := FractionRing (MvPolynomial (Fin k × Fin n) F)
  let A : Matrix (Fin k) (Fin k) R := fun i j ↦ genericMatrix F Z i (f j)
  have hA : A.det ≠ 0 := by
    have hmap : A = (algebraMap (MvPolynomial (Fin k × Fin n) F) R).mapMatrix P := by
      ext i j
      change genericMatrix F Z i (f j) =
        algebraMap (MvPolynomial (Fin k × Fin n) F) R (P i j)
      by_cases hz : (f j).val ∈ Z i <;> simp [P, genericMatrix, hz, R]
    rw [hmap, ← RingHom.map_det]
    exact fun h ↦ hP ((IsFractionRing.injective
      (MvPolynomial (Fin k × Fin n) F) R) (h.trans (map_zero _).symm))
  have hinj : Function.Injective (fun m : Fin k → R ↦ m ᵥ* A) :=
    Matrix.vecMul_injective_of_isUnit
      ((Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr hA))
  intro m m' h
  apply hinj
  ext j
  exact congrFun h (f j)

private theorem restrict_injective_of_mds (F : Type*) [Field F] {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) F) (hG : IsMDSGenerator G)
    (S : Finset (Fin n)) (hS : S.card = k) :
    Function.Injective (Matrix.vecMulLinear (fun i (s : S) ↦ G i s)) := by
  classical
  have hfull : Function.Injective G.vecMulLinear := by
    apply LinearMap.ker_eq_bot.mp
    apply (Submodule.finrank_eq_zero).mp
    have h := LinearMap.finrank_range_add_finrank_ker G.vecMulLinear
    have hdim : Module.finrank F (LinearMap.range G.vecMulLinear) = k := hG.1
    rw [hdim, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
    omega
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro m hm
  by_contra hm0
  have hc0 : m ᵥ* G ≠ 0 := by
    intro h
    exact hm0 (hfull (h.trans (map_zero G.vecMulLinear).symm))
  have hz : ∀ j ∈ S, (m ᵥ* G) j = 0 := by
    intro j hj
    exact congrFun (LinearMap.mem_ker.mp hm) ⟨j, hj⟩
  have hw : hammingNorm (m ᵥ* G) ≤ n - k := by
    have hs : (Finset.univ.filter fun j ↦ (m ᵥ* G) j ≠ 0) ⊆ Sᶜ := by
      intro j hj
      exact Finset.mem_compl.mpr (fun h ↦ (Finset.mem_filter.mp hj).2 (hz j h))
    have h := Finset.card_le_card hs
    simpa only [hammingNorm, Finset.card_compl, Fintype.card_fin, hS] using h
  have hd := LinearCode.minWeight_le (LinearCode.encode_mem_ofGenerator G m) hc0
  rw [← LinearCode.minDist_eq_minWeight, hG.2] at hd
  simp only [LinearCode.encode] at hd
  have hd' := ENat.natCast_le_natCast.mp hd
  omega

private theorem mds_of_restrict_injective (F : Type*) [Field F] {k n : ℕ}
    (hk : 1 ≤ k) (hkn : k ≤ n) (G : Matrix (Fin k) (Fin n) F)
    (hG : ∀ S : Finset (Fin n), S.card = k →
      Function.Injective (Matrix.vecMulLinear (fun i (s : S) ↦ G i s))) :
    IsMDSGenerator G := by
  classical
  obtain ⟨S, _, hS⟩ := Finset.exists_subset_card_eq
    (show k ≤ (Finset.univ : Finset (Fin n)).card by simpa using hkn)
  have hfull : Function.Injective G.vecMulLinear := by
    intro m m' h
    apply hG S hS
    ext s
    exact congrFun h s.val
  refine ⟨?_, le_antisymm ?_ ?_⟩
  · change Module.finrank F (LinearMap.range G.vecMulLinear) = k
    rw [LinearMap.finrank_range_of_inj hfull, Module.finrank_fintype_fun_eq_card,
      Fintype.card_fin]
  · let L := Matrix.vecMulLinear (fun i (s : S) ↦ G i s)
    have hdim : Module.finrank F (Fin k → F) = Module.finrank F (S → F) := by
      simp [Module.finrank_fintype_fun_eq_card, hS]
    have hsurj : Function.Surjective L :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp (hG S hS)
    obtain ⟨j, hj⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
    let t : S := ⟨j, hj⟩
    obtain ⟨m, hm⟩ := hsurj (Pi.single t 1)
    have hc : m ᵥ* G ≠ 0 := by
      intro h
      have he := congrFun hm t
      have hz := congrFun h j
      simp [L] at he
      exact one_ne_zero (he.symm.trans hz)
    have hw : hammingNorm (m ᵥ* G) ≤ n - k + 1 := by
      have hsub : (Finset.univ.filter fun j ↦ (m ᵥ* G) j ≠ 0) ⊆ (S.erase j)ᶜ := by
        intro l hl
        apply Finset.mem_compl.mpr
        intro he
        obtain ⟨hne, hlS⟩ := Finset.mem_erase.mp he
        have hz := congrFun hm ⟨l, hlS⟩
        have hne' : (⟨l, hlS⟩ : S) ≠ t := fun h ↦ hne (congrArg Subtype.val h)
        simp only [Pi.single_eq_of_ne hne', L] at hz
        exact (Finset.mem_filter.mp hl).2 hz
      have h := Finset.card_le_card hsub
      have he : (S.erase j).card = k - 1 := by simp [hj, hS]
      rw [Finset.card_compl, Fintype.card_fin, he] at h
      have hle : n - (k - 1) ≤ n - k + 1 := by omega
      simpa only [hammingNorm] using h.trans hle
    have hd := LinearCode.minWeight_le (LinearCode.encode_mem_ofGenerator G m) hc
    rw [← LinearCode.minDist_eq_minWeight] at hd
    exact hd.trans (ENat.natCast_le_natCast.mpr hw)
  · rw [LinearCode.minDist_eq_minWeight, LinearCode.le_minWeight_iff]
    intro c hc hc0
    obtain ⟨m, rfl⟩ := LinearCode.mem_ofGenerator.mp hc
    apply ENat.natCast_le_natCast.mpr
    by_contra! hw
    let T := Finset.univ.filter fun j ↦ LinearCode.encode G m j = 0
    have hT : k ≤ T.card := by
      have h := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin n)))
        (p := fun j ↦ LinearCode.encode G m j = 0)
      change (Finset.univ.filter fun j ↦ LinearCode.encode G m j ≠ 0).card < _ at hw
      simp only [Finset.card_univ, Fintype.card_fin] at h
      change (Finset.univ.filter fun j ↦ LinearCode.encode G m j = 0).card ≥ k
      have he : (Finset.univ.filter fun j ↦ ¬LinearCode.encode G m j = 0).card =
          (Finset.univ.filter fun j ↦ LinearCode.encode G m j ≠ 0).card := rfl
      rw [he] at h
      omega
    obtain ⟨U, hUT, hU⟩ := Finset.exists_subset_card_eq hT
    have hm : Matrix.vecMulLinear (fun i (s : U) ↦ G i s) m = 0 := by
      ext s
      exact (Finset.mem_filter.mp (hUT s.property)).2
    have hm0 := (hG U hU) (hm.trans (map_zero _).symm)
    exact hc0 (by simp [hm0, LinearCode.encode])

private theorem admissible_of_mds (F : Type*) [Field F] {k n : ℕ}
    (hkn : k ≤ n) (Z : Fin k → Finset (Fin n))
    (G : Matrix (Fin k) (Fin n) F) (hz : ∀ i, ∀ j ∈ Z i, G i j = 0)
    (hG : IsMDSGenerator G) : IsAdmissible Z := by
  classical
  intro I hI
  let J := Finset.univ.filter fun j ↦ ∀ i ∈ I, j ∈ Z i
  by_contra! hbad
  have hIk : I.card ≤ k := (Finset.card_le_univ I).trans_eq (Fintype.card_fin k)
  have hIpos : 1 ≤ I.card := Finset.card_pos.mpr hI
  have hJ : k - I.card + 1 ≤ J.card := by
    change k < J.card + I.card at hbad
    omega
  obtain ⟨T, hTJ, hT⟩ := Finset.exists_subset_card_eq hJ
  obtain ⟨S, hTS, hS⟩ := Finset.exists_superset_card_eq
    (show T.card ≤ k by omega) (show k ≤ Fintype.card (Fin n) by simpa using hkn)
  let L := Matrix.vecMulLinear (fun (i : I) (s : ↥(S \ T)) ↦ G i s)
  have hker : LinearMap.ker L ≠ ⊥ := by
    intro h
    have hle := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp h)
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at hle
    have hST : (S \ T).card = S.card - T.card := Finset.card_sdiff_of_subset hTS
    omega
  obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have hLa : L a = 0 := LinearMap.mem_ker.mp ha
  let m : Fin k → F := fun i ↦ if hi : i ∈ I then a ⟨i, hi⟩ else 0
  have hm0 : m ≠ 0 := by
    intro h
    apply ha0
    ext i
    have he := congrFun h i.val
    simpa [m, i.property] using he
  have hsum (j : Fin n) : (m ᵥ* G) j = ∑ i : I, a i * G i j := by
    change (∑ i : Fin k, m i * G i j) = _
    calc
      _ = ∑ i ∈ I, m i * G i j :=
        (Finset.sum_subset (Finset.subset_univ I) (by
          intro i _ hi
          simp [m, hi])).symm
      _ = ∑ i : I, a i * G i j := by
        rw [← Finset.sum_coe_sort I (fun i ↦ m i * G i j)]
        apply Finset.sum_congr rfl
        intro i _
        simp [m, i.property]
  have hzero : Matrix.vecMulLinear (fun i (s : S) ↦ G i s) m = 0 := by
    ext s
    change (m ᵥ* G) s = 0
    rw [hsum]
    by_cases hs : s.val ∈ T
    · apply Finset.sum_eq_zero
      intro i _
      have hJmem := (Finset.mem_filter.mp (hTJ hs)).2 i.val i.property
      rw [hz i.val s.val hJmem, mul_zero]
    · exact congrFun hLa ⟨s.val, Finset.mem_sdiff.mpr ⟨s.property, hs⟩⟩
  exact hm0 ((restrict_injective_of_mds F G hG S hS)
    (hzero.trans (map_zero _).symm))

/-- **Zero patterns and the GM-MDS condition.** Let `1 ≤ k ≤ n` and prescribe a set `Z i` of
zero columns in each row. Any matrix over a field `F` attaining these prescribed zeros and
generating an MDS code of dimension exactly `k` satisfies `IsAdmissible Z`, namely
`|⋂ i ∈ I, Z i| + |I| ≤ k` for every nonempty row set `I`. Conversely, this condition makes
the generic matrix attaining `Z` an MDS generator of dimension `k` and distance `n - k + 1`.
Attainment permits additional zeros. Genericity is interpreted algebraically: unprescribed
entries are independent indeterminates over `F`, embedded in their rational function field.

Sources: S. H. Dau, W. Song, Z. Dong and C. Yuen, *Balanced sparsest generator matrices for
MDS codes*, ISIT (2013); S. Lovett, *MDS matrices over small fields: a proof of the GM-MDS
conjecture*, FOCS (2018), §1, arXiv:1803.02523. -/
public theorem zero_pattern_criterion (F : Type*) [Field F] {k n : ℕ}
    (hk : 1 ≤ k) (hkn : k ≤ n) (Z : Fin k → Finset (Fin n)) :
    (∀ G : Matrix (Fin k) (Fin n) F,
      (∀ i, ∀ j ∈ Z i, G i j = 0) → IsMDSGenerator G → IsAdmissible Z) ∧
    (IsAdmissible Z → IsMDSGenerator (genericMatrix F Z))
    := by
  classical
  constructor
  · intro G hz hG
    exact admissible_of_mds F hkn Z G hz hG
  · intro hZ
    exact mds_of_restrict_injective _ hk hkn (genericMatrix F Z)
      (generic_restrict_injective F Z hZ)

end Cslib.CodingTheory.GMMDS
