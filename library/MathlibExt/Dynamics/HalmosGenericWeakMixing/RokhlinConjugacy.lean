/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Dynamics.HalmosGenericWeakMixing.Defs
public import MathlibExt.Dynamics.RokhlinLemma
public import MathlibExt.MeasureTheory.Measure.StandardIsomorphismPartition

/-!
# Conjugates of an aperiodic automorphism approximate permutations of a partition

Halmos's conjugacy lemma in the form used for genericity: a conjugate of an aperiodic
automorphism moves the cells of a partition into equal cells, up to small error, as any given
permutation does. The proof lays a Rokhlin tower along the permutation.
-/

@[expose] public section

-- The frozen namespace of the wanted statement repeats `Dynamics`.
set_option linter.dupNamespace false

namespace MathlibExt.Dynamics.HalmosGenericWeakMixingWanted
namespace Dynamics
namespace HalmosGenericWeakMixingProblem

open MeasureTheory Filter Topology
open scoped symmDiff ENNReal

variable {X : Type*} [MeasurableSpace X]

-- Images under iterates unfold one step at a time.
omit [MeasurableSpace X] in
private lemma image_iterate_succ (f : X → X) (k : ℕ) (s : Set X) :
    f^[k + 1] '' s = f '' (f^[k] '' s) := by
  rw [Function.iterate_succ', Set.image_comp]

-- Images of measurable sets under iterates of a measurable equivalence are measurable.
private lemma measurableSet_image_iterate (e : X ≃ᵐ X) {s : Set X} (hs : MeasurableSet s) :
    ∀ k : ℕ, MeasurableSet ((e : X → X)^[k] '' s)
  | 0 => by simpa using hs
  | k + 1 => by
    rw [image_iterate_succ]
    exact e.measurableSet_image.2 (measurableSet_image_iterate e hs k)

-- Iterates of an automorphism preserve the measure of images.
private lemma measure_image_iterate {m : Measure X} (W : Automorphism m) (s : Set X) :
    ∀ k : ℕ, m ((W.toEquiv : X → X)^[k] '' s) = m s
  | 0 => by simp
  | k + 1 => by rw [image_iterate_succ, W.measure_image, measure_image_iterate W s k]

-- A family of sets completed by the complement of its union.
private def withRest {ι : Type*} (F : ι → Set X) : Option ι → Set X
  | none => (⋃ i, F i)ᶜ
  | some i => F i

private lemma measurableSet_withRest {ι : Type*} [Countable ι] {F : ι → Set X}
    (hF : ∀ i, MeasurableSet (F i)) : ∀ o, MeasurableSet (withRest F o)
  | none => (MeasurableSet.iUnion hF).compl
  | some i => hF i

omit [MeasurableSpace X] in
private lemma disjoint_withRest {ι : Type*} {F : ι → Set X}
    (hF : Pairwise (Function.onFun Disjoint F)) :
    Pairwise (Function.onFun Disjoint (withRest F)) := by
  intro o o' h
  cases o with
  | none =>
    cases o' with
    | none => exact absurd rfl h
    | some j => exact disjoint_compl_left.mono_right (Set.subset_iUnion F j)
  | some i =>
    cases o' with
    | none => exact (disjoint_compl_left.mono_right (Set.subset_iUnion F i)).symm
    | some j => exact hF fun hij => h (congrArg some hij)

omit [MeasurableSpace X] in
private lemma iUnion_withRest {ι : Type*} (F : ι → Set X) : ⋃ o, withRest F o = Set.univ := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  by_cases hx : x ∈ ⋃ i, F i
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hx
    exact ⟨some i, hi⟩
  · exact ⟨none, hx⟩

private lemma measure_withRest_none {m : Measure X} [IsProbabilityMeasure m] {ι : Type*}
    [Fintype ι] {F : ι → Set X} (hF : ∀ i, MeasurableSet (F i))
    (hd : Pairwise (Function.onFun Disjoint F)) : m (withRest F none) = 1 - ∑ i, m (F i) := by
  rw [withRest, prob_compl_eq_one_sub (MeasurableSet.iUnion hF), measure_iUnion hd hF,
    tsum_fintype]

-- If a bijection carries every cell to the permuted cell outside a set `Bad`, then images of
-- unions of cells differ from the permuted unions only inside the image of `Bad`.
omit [MeasurableSpace X] in
private lemma symmDiff_subset_image {L : ℕ} (G : Fin L → Set X)
    (hGd : Pairwise (Function.onFun Disjoint G)) (hGu : (⋃ t, G t) = Set.univ)
    (σ : Equiv.Perm (Fin L)) {f : X → X} (hf : Function.Surjective f) {Bad : Set X}
    (hgood : ∀ x ∉ Bad, ∀ t, x ∈ G t → f x ∈ G (σ t)) (J : Finset (Fin L)) :
    (f '' ⋃ t ∈ J, G t) ∆ (⋃ t ∈ J, G (σ t)) ⊆ f '' Bad := by
  intro y hy
  rcases Set.mem_symmDiff.1 hy with ⟨⟨x, hx, rfl⟩, hyQ⟩ | ⟨hyQ, hyP⟩
  · refine ⟨x, ?_, rfl⟩
    by_contra hxB
    obtain ⟨t, ht, hxt⟩ := Set.mem_iUnion₂.1 hx
    exact hyQ (Set.mem_iUnion₂.2 ⟨t, ht, hgood x hxB t hxt⟩)
  · obtain ⟨x, rfl⟩ := hf y
    refine ⟨x, ?_, rfl⟩
    by_contra hxB
    obtain ⟨t, ht, hyt⟩ := Set.mem_iUnion₂.1 hyQ
    have hxu : x ∈ ⋃ t, G t := hGu ▸ Set.mem_univ x
    obtain ⟨t', hxt'⟩ := Set.mem_iUnion.1 hxu
    have hfx := hgood x hxB t' hxt'
    have htt : t' = t := by
      by_contra hne
      exact Set.disjoint_left.1 (hGd (σ.injective.ne hne)) hfx hyt
    subst htt
    exact hyP ⟨x, Set.mem_iUnion₂.2 ⟨t', ht, hxt'⟩, rfl⟩

/-- **Conjugates of an aperiodic automorphism approximate permutations.** Let $X$ be a standard
Borel space, $m$ a probability measure on $X$ under which every singleton has measure $0$, and
$W$ an aperiodic automorphism of $(X, m)$. Let $G_0, \dots, G_{L-1}$ be a partition of $X$ into
measurable cells of measure $1/L$, $\sigma$ a permutation of the cells and $\varepsilon > 0$.
Then there is an automorphism $R$ of $(X, m)$ such that for every set $J$ of indices,
$m\bigl(R W R^{-1}\bigl(\bigcup_{t \in J} G_t\bigr) \mathbin{\triangle}
\bigcup_{t \in J} G_{\sigma(t)}\bigr) < \varepsilon$. -/
theorem exists_conj_approx [StandardBorelSpace X] {m : Measure X} [IsProbabilityMeasure m]
    [NullSingletonClass m] (W : Automorphism m)
    (hW : RokhlinLemmaWanted.Dynamics.IsAperiodic (W.toEquiv : X → X) m) {L : ℕ} (hL : 0 < L)
    (G : Fin L → Set X) (hGm : ∀ t, MeasurableSet (G t))
    (hGd : Pairwise (Function.onFun Disjoint G)) (hGu : (⋃ t, G t) = Set.univ)
    (hGmeas : ∀ t, m (G t) = (L : ℝ≥0∞)⁻¹) (σ : Equiv.Perm (Fin L)) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : Automorphism m, ∀ J : Finset (Fin L),
      m ((((Automorphism.conj R W).toEquiv : X → X) '' (⋃ t ∈ J, G t)) ∆
        (⋃ t ∈ J, G (σ t))) < ENNReal.ofReal ε := by
  classical
  have hA : IsAtomless m := MathlibExt.StandardProbabilitySpace.isAtomless_of_nullSingletonClass m
  set T : X → X := (W.toEquiv : X → X) with hTdef
  have hTinj : Function.Injective T := W.toEquiv.injective
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL
  -- The error budget: `r ≤ ε / 4`, tower height `N` with `1 / N < r`, piece measure `c`.
  obtain ⟨r, hr0, hr1, hrε⟩ : ∃ r : ℝ, 0 < r ∧ r ≤ 1 / 4 ∧ r ≤ ε / 4 :=
    ⟨min ε 1 / 4, div_pos (lt_min hε one_pos) (by norm_num),
      by linarith [min_le_right ε 1], by linarith [min_le_left ε 1]⟩
  obtain ⟨N, hN1, hNr⟩ : ∃ N : ℕ, 1 ≤ N ∧ 1 / (N : ℝ) < r := by
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hr0
    exact ⟨n + 1, by omega, by exact_mod_cast hn⟩
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  obtain ⟨c, hc0, hLc, hNc, hLNc⟩ : ∃ c : ℝ, 0 < c ∧ L * c = (1 - 2 * r) / N ∧
      N * c = (1 - 2 * r) / L ∧ L * N * c = 1 - 2 * r := by
    refine ⟨(1 - 2 * r) / (N * L), div_pos (by linarith) (by positivity), ?_, ?_, ?_⟩ <;>
      field_simp
  -- A Rokhlin tower of height `N` covering all but `r`.
  obtain ⟨B, ⟨hBm, hdisj⟩, hcov⟩ := RokhlinLemmaWanted.Dynamics.rokhlin_lemma m T
    W.measurePreserving hW N hN1 (ENNReal.ofReal_pos.2 hr0)
  have hroomB : (L : ℝ≥0∞) * ENNReal.ofReal c ≤ m B := by
    have h1 : 1 - ENNReal.ofReal r ≤ (N : ℝ≥0∞) * m B := by
      have h := hcov
      simp only [ge_iff_le, RokhlinLemmaWanted.Dynamics.towerUnion] at h
      refine h.trans ((measure_biUnion_finset_le _ _).trans (le_of_eq ?_))
      simp only [RokhlinLemmaWanted.Dynamics.towerFloor, hTdef, measure_image_iterate W,
        Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hb : m B = ENNReal.ofReal (m B).toReal :=
      (ENNReal.ofReal_toReal (measure_ne_top m B)).symm
    rw [hb, ← ENNReal.ofReal_natCast N, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ hr0.le,
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
    rw [hb, ← ENNReal.ofReal_natCast L, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg, hLc, div_le_iff₀ hNpos]
    nlinarith
  have hroomG : ∀ t, (N : ℝ≥0∞) * ENNReal.ofReal c ≤ m (G t) := by
    intro t
    rw [hGmeas, ← ENNReal.ofReal_natCast N, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ← ENNReal.ofReal_natCast L, ← ENNReal.ofReal_inv_of_pos hLpos,
      ENNReal.ofReal_le_ofReal_iff (by positivity), hNc, inv_eq_one_div]
    exact div_le_div_of_nonneg_right (by linarith) hLpos.le
  -- `L` disjoint bases inside `B` and `N` disjoint pieces inside every cell.
  obtain ⟨V, hVB, hVm, hVmeas, hVd⟩ := isAtomless_exists_disjoint_subsets hA L hBm hroomB
  choose U hUG hUm hUmeas hUd using fun t =>
    isAtomless_exists_disjoint_subsets hA N (hGm t) (hroomG t)
  -- The level `j` of the tower over the base `V g` goes to a piece of the cell `σ^j g`.
  let P0 : Fin L × Fin N → Set X := fun p => T^[p.2] '' V p.1
  let H : Fin L × Fin N → Set X := fun p => U ((σ ^ (p.2 : ℕ)) p.1) p.2
  have hHG : ∀ p, H p ⊆ G ((σ ^ (p.2 : ℕ)) p.1) := fun p => hUG _ _
  have hP0m : ∀ p, MeasurableSet (P0 p) := fun p => measurableSet_image_iterate _ (hVm _) _
  have hHm : ∀ p, MeasurableSet (H p) := fun p => hUm _ _
  have hP0meas : ∀ p, m (P0 p) = ENNReal.ofReal c := fun p => by
    simp only [P0, hTdef]
    rw [measure_image_iterate W, hVmeas]
  have hHmeas : ∀ p, m (H p) = ENNReal.ofReal c := fun p => hUmeas _ _
  have hP0d : Pairwise (Function.onFun Disjoint P0) := by
    rintro ⟨g, j⟩ ⟨g', j'⟩ hne
    simp only [Function.onFun, P0]
    by_cases hj : j = j'
    · subst hj
      have hg : g ≠ g' := fun h => hne (by rw [h])
      exact (Set.disjoint_image_iff (hTinj.iterate _)).2 (hVd hg)
    · have h : Disjoint (RokhlinLemmaWanted.Dynamics.towerFloor T B j)
          (RokhlinLemmaWanted.Dynamics.towerFloor T B j') :=
        hdisj (Finset.mem_coe.2 (Finset.mem_range.2 j.2))
          (Finset.mem_coe.2 (Finset.mem_range.2 j'.2)) (Fin.val_injective.ne hj)
      exact h.mono (Set.image_mono (hVB g)) (Set.image_mono (hVB g'))
  have hHd : Pairwise (Function.onFun Disjoint H) := by
    rintro ⟨g, j⟩ ⟨g', j'⟩ hne
    simp only [Function.onFun, H]
    by_cases hcell : (σ ^ (j : ℕ)) g = (σ ^ (j' : ℕ)) g'
    · have hj : j ≠ j' := by
        rintro rfl
        exact hne (by rw [(σ ^ (j : ℕ)).injective hcell])
      rw [hcell]
      exact hUd _ hj
    · exact (hGd hcell).mono (hUG _ _) (hUG _ _)
  have hsum : ∑ p, m (H p) = ENNReal.ofReal (1 - 2 * r) := by
    simp only [hHmeas, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      nsmul_eq_mul]
    rw [← hLNc, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
    push_cast
    ring
  have hnone : m (withRest H none) = ENNReal.ofReal (2 * r) := by
    rw [measure_withRest_none hHm hHd, hsum, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_sub _ (by linarith : (0 : ℝ) ≤ 1 - 2 * r)]
    congr 1
    ring
  have hnoneP : m (withRest P0 none) = m (withRest H none) := by
    rw [measure_withRest_none hP0m hP0d, measure_withRest_none hHm hHd]
    simp only [hP0meas, hHmeas]
  have hμ : ∀ o, m (withRest P0 o) = m (withRest H o)
    | none => hnoneP
    | some p => (hP0meas p).trans (hHmeas p).symm
  have hpos : ∀ o, 0 < m (withRest P0 o)
    | none => by rw [hnoneP, hnone]; exact ENNReal.ofReal_pos.2 (by linarith)
    | some p => by rw [hμ]; exact (hHmeas p).symm ▸ ENNReal.ofReal_pos.2 hc0
  -- Match the tower with the pieces.
  obtain ⟨R, hRmp, hR⟩ := MathlibExt.StandardProbabilitySpace.exists_measurableEquiv_of_partition
    m (withRest P0) (withRest H) (measurableSet_withRest hP0m) (measurableSet_withRest hHm)
    (disjoint_withRest hP0d) (disjoint_withRest hHd) (iUnion_withRest P0) (iUnion_withRest H)
    hμ hpos
  refine ⟨⟨R, hRmp⟩, fun J => ?_⟩
  -- The conjugate moves every piece below the top level onto the next piece.
  have key : ∀ p : Fin L × Fin N, ∀ h : (p.2 : ℕ) + 1 < N, ∀ x ∈ H p,
      R (T (R.symm x)) ∈ H (p.1, ⟨p.2 + 1, h⟩) := by
    intro p h x hx
    have hx' : x ∈ R '' withRest P0 (some p) := by rw [hR]; exact hx
    obtain ⟨y, ⟨z, hz, rfl⟩, rfl⟩ := hx'
    have hmem : R (T (T^[p.2] z)) ∈ R '' withRest P0 (some (p.1, ⟨p.2 + 1, h⟩)) :=
      ⟨_, ⟨z, hz, Function.iterate_succ_apply' T _ z⟩, rfl⟩
    rw [hR] at hmem
    rw [MeasurableEquiv.symm_apply_apply]
    exact hmem
  set Bad : Set X := (⋃ p : Fin L × Fin N, ⋃ (_ : (p.2 : ℕ) + 1 < N), H p)ᶜ with hBad
  have hgood : ∀ x ∉ Bad, ∀ t, x ∈ G t →
      (Automorphism.conj ⟨R, hRmp⟩ W).toEquiv x ∈ G (σ t) := by
    intro x hx t hxt
    rw [hBad, Set.notMem_compl_iff] at hx
    obtain ⟨p, h, hxp⟩ := Set.mem_iUnion₂.1 hx
    have ht : t = (σ ^ (p.2 : ℕ)) p.1 := by
      by_contra hne
      exact Set.disjoint_left.1 (hGd hne) hxt (hHG p hxp)
    have hnext := hHG _ (key p h x hxp)
    simp only [pow_succ', Equiv.Perm.mul_apply, ← ht] at hnext
    exact hnext
  have hlast : N - 1 < N := by omega
  have hBadsub : Bad ⊆ withRest H none ∪ ⋃ g, H (g, ⟨N - 1, hlast⟩) := by
    intro x hx
    by_cases hU : x ∈ ⋃ p, H p
    · right
      obtain ⟨p, hp⟩ := Set.mem_iUnion.1 hU
      have hp2 : ¬ ((p.2 : ℕ) + 1 < N) := fun h => hx (Set.mem_iUnion₂.2 ⟨p, h, hp⟩)
      have hpe : p = (p.1, ⟨N - 1, hlast⟩) := Prod.ext rfl (Fin.ext (by
        have := p.2.2
        simp only
        omega))
      exact Set.mem_iUnion.2 ⟨p.1, by rw [← hpe]; exact hp⟩
    · left
      exact hU
  have htop : ∑ g : Fin L, m (H (g, ⟨N - 1, hlast⟩)) = ENNReal.ofReal ((1 - 2 * r) / N) := by
    simp only [hHmeas, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← hLc, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
  have hreal : 2 * r + (1 - 2 * r) / N < ε := by
    have : (1 - 2 * r) / N ≤ 1 / N := div_le_div_of_nonneg_right (by linarith) hNpos.le
    linarith
  calc m ((((Automorphism.conj ⟨R, hRmp⟩ W).toEquiv : X → X) '' (⋃ t ∈ J, G t)) ∆
        (⋃ t ∈ J, G (σ t)))
      ≤ m (((Automorphism.conj ⟨R, hRmp⟩ W).toEquiv : X → X) '' Bad) :=
        measure_mono (symmDiff_subset_image G hGd hGu σ
          (Automorphism.conj ⟨R, hRmp⟩ W).toEquiv.surjective hgood J)
    _ = m Bad := Automorphism.measure_image _ _
    _ ≤ m (withRest H none ∪ ⋃ g, H (g, ⟨N - 1, hlast⟩)) := measure_mono hBadsub
    _ ≤ m (withRest H none) + ∑ g : Fin L, m (H (g, ⟨N - 1, hlast⟩)) :=
        (measure_union_le _ _).trans (add_le_add le_rfl (measure_iUnion_fintype_le _ _))
    _ = ENNReal.ofReal (2 * r + (1 - 2 * r) / N) := by
        rw [hnone, htop, ENNReal.ofReal_add (by linarith) (by
          exact div_nonneg (by linarith) hNpos.le)]
    _ < ENNReal.ofReal ε := (ENNReal.ofReal_lt_ofReal_iff hε).2 hreal

end HalmosGenericWeakMixingProblem
end Dynamics

end MathlibExt.Dynamics.HalmosGenericWeakMixingWanted
