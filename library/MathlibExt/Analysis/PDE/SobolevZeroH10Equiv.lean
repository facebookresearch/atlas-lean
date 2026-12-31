/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.PDE.ZeroBoundarySobolev

import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! # Agreement with the first-order Hilbert-space definition

On any open set `U ⊆ ℝⁿ`, membership in `W^{1,2}_0(U)` with respect to the sum Sobolev norm
(`MemSobolevZeroOn 1 2 U ...`) is equivalent to membership in `H¹₀(U)` (`MemH10On U`), defined by
simultaneous `L²(U)` approximation of the function and each first weak partial derivative by test
functions in `C_c^∞(U)`.

Both norms are computed from the same unique (a.e.) weak partial derivatives on `U`:
when `u ∈ L²(U)` and each first weak partial derivative `Dᵢ u ∈ L²(U)`, every test function
`φ ∈ C_c^∞(U)` satisfies
`sobolevNorm 1 2 U (u - φ) = ‖u - φ‖_{L²(U)} + ∑ i, ‖Dᵢ u - ∂ᵢ φ‖_{L²(U)}`.
-/

@[expose] public section

namespace MathlibExt.Analysis.PDE.ZeroBoundarySobolev

open Filter MeasureTheory Set
open scoped ENNReal Topology
open MathlibExt.Analysis.PDE.CylinderSobolev
open MathlibExt.Analysis.PDE.EllipticRegularityWanted
  (IsTestFunctionOn IsWeakPartialDerivOn MemH10On)
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem
  (E mixedDeriv partialDeriv)

variable {n : ℕ}

private theorem mixedDeriv_zero_eq (φ : E n → ℝ) :
    mixedDeriv (0 : Fin n → ℕ) φ = φ := by
  rw [mixedDeriv]
  induction List.finRange n with
  | nil => simp
  | cons _ _ ih => simp

private theorem foldr_single_eq (i : Fin n) (φ : E n → ℝ) (l : List (Fin n)) (hl : l.Nodup) :
    l.foldr (fun j ψ => (partialDeriv j)^[(Pi.single i 1 : Fin n → ℕ) j] ψ) φ =
      if i ∈ l then partialDeriv i φ else φ := by
  induction l with
  | nil => simp
  | cons j l ih =>
    rw [List.nodup_cons] at hl
    simp only [List.foldr_cons, ih hl.2, List.mem_cons]
    by_cases hji : j = i
    · subst hji; simp [hl.1]
    · rw [Pi.single_eq_of_ne hji]
      simp [Ne.symm hji]

private theorem mixedDeriv_single_eq (i : Fin n) (φ : E n → ℝ) :
    mixedDeriv (Pi.single i 1) φ = partialDeriv i φ := by
  rw [mixedDeriv, foldr_single_eq i φ _ (List.nodup_finRange n)]
  simp

private theorem eq_zero_or_single_of_sum_le_one (m : Fin n → ℕ) (hm : ∑ i, m i ≤ 1) :
    m = 0 ∨ ∃ i, m = Pi.single i 1 := by
  by_cases h0 : ∑ i, m i = 0
  · left
    funext j
    exact (Finset.sum_eq_zero_iff.mp h0) j (Finset.mem_univ j)
  · right
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero h0
    have hle : ∀ j, m j ≤ 1 := fun j =>
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans hm
    have hi1 : m i = 1 := le_antisymm (hle i) (Nat.one_le_iff_ne_zero.mpr hi)
    refine ⟨i, funext fun j => ?_⟩
    by_cases hj : j = i
    · subst hj; simp [hi1]
    · rw [Pi.single_eq_of_ne hj]
      have h2 : m i + m j ≤ ∑ k, m k := by
        rw [← Finset.sum_pair (Ne.symm hj)]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun _ _ _ => Nat.zero_le _)
      omega

private theorem multiIndices_one_eq (n : ℕ) :
    multiIndices n 1 =
      insert 0 (Finset.univ.image fun i : Fin n => (Pi.single i 1 : Fin n → ℕ)) := by
  ext m
  simp only [multiIndices, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨-, hsum⟩
    rcases eq_zero_or_single_of_sum_le_one m hsum with rfl | ⟨i, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨i, rfl⟩
  · rintro (rfl | ⟨i, rfl⟩)
    · simp
    · refine ⟨fun j => ?_, by simp [Finset.sum_pi_single']⟩
      by_cases hj : j = i
      · subst hj; simp
      · simp [Pi.single_eq_of_ne hj]

private theorem partialDeriv_isTestFunctionOn {U : Set (E n)} {φ : E n → ℝ}
    (hφ : IsTestFunctionOn U φ) (i : Fin n) : IsTestFunctionOn U (partialDeriv i φ) := by
  have hsub : tsupport (partialDeriv i φ) ⊆ tsupport φ := by
    refine (closure_mono (t := Function.support (fderiv ℝ φ)) ?_).trans
      (tsupport_fderiv_subset ℝ)
    intro x hx
    by_contra hx'
    exact hx (by simp [partialDeriv, Function.notMem_support.mp hx'])
  exact ⟨(hφ.1.fderiv_right (by simp)).clm_apply contDiff_const,
    hφ.2.1.of_isClosed_subset isClosed_closure hsub, hsub.trans hφ.2.2⟩

private theorem test_memLp_two {U : Set (E n)} {φ : E n → ℝ} (hφ : IsTestFunctionOn U φ) :
    MemLp φ 2 (volume.restrict U) :=
  hφ.1.continuous.memLp_of_hasCompactSupport hφ.2.1

private theorem integrable_mul_test_two {U : Set (E n)} {u φ : E n → ℝ}
    (hu : LocallyIntegrableOn u U) (hφ : IsTestFunctionOn U φ) :
    Integrable (fun x => u x * φ x) (volume.restrict U) := by
  have hsub : Function.support (fun x => u x * φ x) ⊆ tsupport φ :=
    fun _ hx => subset_tsupport φ (fun h => hx (by simp [h]))
  exact ((integrableOn_iff_integrable_of_support_subset hsub).mp
    ((hu.integrableOn_compact_subset hφ.2.2 hφ.2.1).mul_continuousOn
      hφ.1.continuous.continuousOn hφ.2.1)).restrict

private theorem weakDeriv_ae_eq_local {U : Set (E n)} (hU : IsOpen U) {m : Fin n → ℕ}
    {u g h : E n → ℝ} (hg : IsWeakDerivOn U m u g) (hh : IsWeakDerivOn U m u h) :
    g =ᵐ[volume.restrict U] h := by
  apply (ae_restrict_iff' hU.measurableSet).2
  have hz := hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hg.2.1.sub hh.2.1) ?_
  · filter_upwards [hz] with x hx hxU
    exact sub_eq_zero.mp (hx hxU)
  · intro φ hφ hφc hφU
    have ht : IsTestFunctionOn U φ := ⟨hφ, hφc, hφU⟩
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := U) (fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hφU h)), zero_smul])]
    simp only [smul_eq_mul, mul_comm (φ _), Pi.sub_apply, sub_mul]
    rw [integral_sub (integrable_mul_test_two hg.2.1 ht) (integrable_mul_test_two hh.2.1 ht)]
    have hsign : (-1 : ℝ) ^ (∑ i, m i) ≠ 0 := pow_ne_zero _ (by norm_num)
    exact sub_eq_zero.mpr (mul_left_cancel₀ hsign ((hg.2.2 φ ht).symm.trans (hh.2.2 φ ht)))

private theorem weakDerivNorm_eq_local {U : Set (E n)} (hU : IsOpen U) {m : Fin n → ℕ}
    {u g : E n → ℝ} (hg : IsWeakDerivOn U m u g)
    (hmeas : AEStronglyMeasurable g (volume.restrict U)) (p : ℝ≥0∞) :
    weakDerivNorm U p m u = eLpNorm g p (volume.restrict U) := by
  refine le_antisymm (iInf₂_le g ⟨hmeas, hg⟩) (le_iInf fun h => le_iInf fun hh => ?_)
  exact (eLpNorm_congr_ae (weakDeriv_ae_eq_local hU hg hh.2)).le

private theorem isWeakDerivOn_single_iff {U : Set (E n)} {i : Fin n} {u g : E n → ℝ}
    (hu : MemLp u 2 (volume.restrict U)) (hg : MemLp g 2 (volume.restrict U)) :
    IsWeakDerivOn U (Pi.single i 1) u g ↔ IsWeakPartialDerivOn U i u g := by
  have hu_loc := locallyIntegrableOn_of_locallyIntegrable_restrict (hu.locallyIntegrable one_le_two)
  have hg_loc := locallyIntegrableOn_of_locallyIntegrable_restrict (hg.locallyIntegrable one_le_two)
  simp only [IsWeakDerivOn, IsWeakPartialDerivOn, mixedDeriv_single_eq, Finset.sum_pi_single',
    Finset.mem_univ, ↓reduceIte, pow_one, neg_one_mul, hu_loc, hg_loc, true_and]

private theorem test_isWeakDerivOn_single {U : Set (E n)} {φ : E n → ℝ}
    (hφ : IsTestFunctionOn U φ) (i : Fin n) :
    IsWeakDerivOn U (Pi.single i 1) φ (partialDeriv i φ) := by
  have hφ' : IsTestFunctionOn U (partialDeriv i φ) := partialDeriv_isTestFunctionOn hφ i
  rw [isWeakDerivOn_single_iff (test_memLp_two hφ) (test_memLp_two hφ')]
  intro ψ hψ
  have hψ' : IsTestFunctionOn U (partialDeriv i ψ) := partialDeriv_isTestFunctionOn hψ i
  have h₁ : (∫ x in U, φ x * partialDeriv i ψ x) = ∫ x, φ x * partialDeriv i ψ x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hφ.2.2 h)), zero_mul]
  have h₂ : (∫ x in U, partialDeriv i φ x * ψ x) = ∫ x, partialDeriv i φ x * ψ x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hφ'.2.2 h)), zero_mul]
  rw [h₁, h₂]
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    ((hφ'.1.continuous.mul hψ.1.continuous).integrable_of_hasCompactSupport hψ.2.1.mul_left)
    ((hφ.1.continuous.mul hψ'.1.continuous).integrable_of_hasCompactSupport hφ.2.1.mul_right)
    ((hφ.1.continuous.mul hψ.1.continuous).integrable_of_hasCompactSupport hφ.2.1.mul_right)
    (fun x _ => (hφ.1.differentiable (by simp)) x)
    (fun x _ => (hψ.1.differentiable (by simp)) x)

private theorem weakDerivOn_sub {U : Set (E n)} {m : Fin n → ℕ} {u v g h : E n → ℝ}
    (hg : IsWeakDerivOn U m u g) (hh : IsWeakDerivOn U m v h) :
    IsWeakDerivOn U m (u - v) (g - h) := by
  refine ⟨hg.1.sub hh.1, hg.2.1.sub hh.2.1, fun φ hφ => ?_⟩
  have hD : IsTestFunctionOn U (mixedDeriv m φ) := by
    unfold mixedDeriv
    induction List.finRange n with
    | nil => exact hφ
    | cons i _ ih =>
      exact (show Set.MapsTo (partialDeriv i) {ψ | IsTestFunctionOn U ψ}
        {ψ | IsTestFunctionOn U ψ} from fun _ hψ => partialDeriv_isTestFunctionOn hψ i).iterate
        (m i) ih
  simp only [Pi.sub_apply, sub_mul]
  rw [integral_sub (integrable_mul_test_two hg.1 hD) (integrable_mul_test_two hh.1 hD),
    integral_sub (integrable_mul_test_two hg.2.1 hφ) (integrable_mul_test_two hh.2.1 hφ),
    hg.2.2 φ hφ, hh.2.2 φ hφ, mul_sub]

private theorem sobolevNorm_one_two_eq {U : TopologicalSpace.Opens (E n)} {u : E n → ℝ}
    {Du : Fin n → E n → ℝ} (hu : MemLp u 2 (volume.restrict (U : Set (E n))))
    (hDu : ∀ i, MemLp (Du i) 2 (volume.restrict (U : Set (E n))) ∧
      IsWeakPartialDerivOn (U : Set (E n)) i u (Du i)) :
    sobolevNorm 1 2 (U : Set (E n)) u =
      eLpNorm u 2 (volume.restrict (U : Set (E n))) +
        ∑ i : Fin n, eLpNorm (Du i) 2 (volume.restrict (U : Set (E n))) := by
  unfold sobolevNorm
  rw [multiIndices_one_eq n]
  have hnotmem : (0 : Fin n → ℕ) ∉
      Finset.univ.image (fun i : Fin n => (Pi.single i 1 : Fin n → ℕ)) := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro i hi
    have := congrFun hi i
    simp at this
  have hinj : Function.Injective (fun i : Fin n => (Pi.single i 1 : Fin n → ℕ)) := by
    intro i j hij
    by_contra hne
    have := congrFun hij i
    simp [Pi.single_eq_of_ne hne] at this
  rw [Finset.sum_insert hnotmem, Finset.sum_image (fun i _ j _ hij => hinj hij)]
  congr 1
  · have hu_loc :=
      locallyIntegrableOn_of_locallyIntegrable_restrict (hu.locallyIntegrable one_le_two)
    exact weakDerivNorm_eq_local U.isOpen (isWeakDerivOn_zero_self hu_loc)
      hu.aestronglyMeasurable 2
  · refine Finset.sum_congr rfl fun i _ => ?_
    have hw := (isWeakDerivOn_single_iff hu (hDu i).1).mpr (hDu i).2
    exact weakDerivNorm_eq_local U.isOpen hw (hDu i).1.aestronglyMeasurable 2

private theorem exists_weakDeriv_of_memSobolev {U : Set (E n)} {u : E n → ℝ}
    (hu : MemSobolevOn 1 2 U u) (i : Fin n) :
    ∃ g : E n → ℝ, MemLp g 2 (volume.restrict U) ∧ IsWeakPartialDerivOn U i u g := by
  have hm : (Pi.single i 1 : Fin n → ℕ) ∈ multiIndices n 1 := by
    rw [multiIndices_one_eq]
    exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have hlt : weakDerivNorm U 2 (Pi.single i 1) u < ⊤ :=
    (Finset.single_le_sum (fun _ _ => zero_le) hm).trans_lt hu.2
  obtain ⟨g, hg⟩ := iInf_lt_iff.mp hlt
  obtain ⟨hcond, hfin⟩ := iInf_lt_iff.mp hg
  exact ⟨g, hfin, (isWeakDerivOn_single_iff hu.1 hfin).mp hcond.2⟩

/-- For every open `U ⊆ ℝⁿ`, a representative belongs to `W^{1,2}_0(U)` in the sum Sobolev
norm exactly when it belongs to `H¹₀(U)` in the sense of `MemH10On` (approximation in `L²(U)`
of the function and each first weak partial derivative). Evans uses `H¹₀(U)` as notation for
`W^{1,2}_0(U)` in his norm; the equivalence with `MemH10On` is proved here from uniqueness of
weak derivatives and the resulting expansion of the order-one sum norm.

Source: [L. C. Evans, *Partial Differential Equations* (§5.2.2, p. 259)][evans2010pde]
(for the notation). -/
theorem memSobolevZeroOn_one_two_iff {n : ℕ} (U : TopologicalSpace.Opens (E n))
    (u : E n → ℝ) :
    MemSobolevZeroOn 1 2 U le_rfl (by norm_num) (by simp) u ↔ MemH10On U u := by
  let μ := volume.restrict (U : Set (E n))
  constructor
  · rintro ⟨hu, happrox⟩
    have hDu_ex : ∀ i : Fin n, ∃ g : E n → ℝ, MemLp g 2 μ ∧
        IsWeakPartialDerivOn (U : Set (E n)) i u g :=
      fun i => exists_weakDeriv_of_memSobolev hu i
    choose Du hDu using hDu_ex
    have hε_pos : ∀ k : ℕ, (0 : ℝ≥0∞) < ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ :=
      fun k => ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top (k + 1))
    have hφ_ex : ∀ k : ℕ, ∃ φ : E n → ℝ, IsTestFunctionOn (U : Set (E n)) φ ∧
        sobolevNorm 1 2 (U : Set (E n)) (u - φ) < ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ :=
      fun k => happrox _ (hε_pos k)
    choose φ hφ hnorm using hφ_ex
    have hexpand (k : ℕ) :
        sobolevNorm 1 2 (U : Set (E n)) (u - φ k) =
          eLpNorm (u - φ k) 2 μ + ∑ i : Fin n, eLpNorm (Du i - partialDeriv i (φ k)) 2 μ := by
      refine sobolevNorm_one_two_eq (hu.1.sub (test_memLp_two (hφ k))) fun i => ?_
      have hφ' := partialDeriv_isTestFunctionOn (hφ k) i
      refine ⟨(hDu i).1.sub (test_memLp_two hφ'), ?_⟩
      exact (isWeakDerivOn_single_iff (hu.1.sub (test_memLp_two (hφ k)))
        ((hDu i).1.sub (test_memLp_two hφ'))).mp
        (weakDerivOn_sub ((isWeakDerivOn_single_iff hu.1 (hDu i).1).mpr (hDu i).2)
          (test_isWeakDerivOn_single (hφ k) i))
    have htend_inv : Tendsto (fun k : ℕ => ((k + 1 : ℕ) : ℝ≥0∞)⁻¹) atTop (𝓝 0) :=
      ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
    refine ⟨hu.1, Du, hDu, φ, hφ, ?_, fun i => ?_⟩
    · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend_inv
        (fun _ => zero_le) (fun k => ?_)
      rw [show φ k - u = -(u - φ k) by abel, eLpNorm_neg]
      calc eLpNorm (u - φ k) 2 μ
          ≤ eLpNorm (u - φ k) 2 μ +
              ∑ i : Fin n, eLpNorm (Du i - partialDeriv i (φ k)) 2 μ := le_self_add
        _ = sobolevNorm 1 2 (U : Set (E n)) (u - φ k) := (hexpand k).symm
        _ ≤ ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ := (hnorm k).le
    · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend_inv
        (fun _ => zero_le) (fun k => ?_)
      rw [show partialDeriv i (φ k) - Du i = -(Du i - partialDeriv i (φ k)) by abel, eLpNorm_neg]
      calc eLpNorm (Du i - partialDeriv i (φ k)) 2 μ
          ≤ ∑ j : Fin n, eLpNorm (Du j - partialDeriv j (φ k)) 2 μ :=
            Finset.single_le_sum (f := fun j => eLpNorm (Du j - partialDeriv j (φ k)) 2 μ)
              (fun _ _ => zero_le) (Finset.mem_univ i)
        _ ≤ eLpNorm (u - φ k) 2 μ +
              ∑ j : Fin n, eLpNorm (Du j - partialDeriv j (φ k)) 2 μ := le_add_self
        _ = sobolevNorm 1 2 (U : Set (E n)) (u - φ k) := (hexpand k).symm
        _ ≤ ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ := (hnorm k).le
  · rintro ⟨hu, Du, hDu, φ, hφ, hφ_tend, hDφ_tend⟩
    have hsob_lt : sobolevNorm 1 2 (U : Set (E n)) u < ⊤ := by
      rw [sobolevNorm_one_two_eq hu hDu]
      exact ENNReal.add_lt_top.mpr ⟨hu.eLpNorm_lt_top,
        ENNReal.sum_lt_top.mpr fun i _ => (hDu i).1.eLpNorm_lt_top⟩
    refine ⟨⟨hu, hsob_lt⟩, fun ε hε => ?_⟩
    by_cases hεtop : ε = ⊤
    · subst hεtop
      obtain ⟨k, -⟩ :=
        (hφ_tend.eventually (Iio_mem_nhds (zero_lt_one (α := ℝ≥0∞)))).exists
      refine ⟨φ k, hφ k, ?_⟩
      have hexpand :
          sobolevNorm 1 2 (U : Set (E n)) (u - φ k) =
            eLpNorm (u - φ k) 2 μ +
              ∑ i : Fin n, eLpNorm (Du i - partialDeriv i (φ k)) 2 μ := by
        refine sobolevNorm_one_two_eq (hu.sub (test_memLp_two (hφ k))) fun i => ?_
        have hφ' := partialDeriv_isTestFunctionOn (hφ k) i
        refine ⟨(hDu i).1.sub (test_memLp_two hφ'), ?_⟩
        exact (isWeakDerivOn_single_iff (hu.sub (test_memLp_two (hφ k)))
          ((hDu i).1.sub (test_memLp_two hφ'))).mp
          (weakDerivOn_sub ((isWeakDerivOn_single_iff hu (hDu i).1).mpr (hDu i).2)
            (test_isWeakDerivOn_single (hφ k) i))
      rw [hexpand]
      refine ENNReal.add_lt_top.mpr ⟨(hu.sub (test_memLp_two (hφ k))).eLpNorm_lt_top,
        ENNReal.sum_lt_top.mpr fun i _ => ?_⟩
      have hφ' := partialDeriv_isTestFunctionOn (hφ k) i
      exact ((hDu i).1.sub (test_memLp_two hφ')).eLpNorm_lt_top
    have hn_pos : (0 : ℝ≥0∞) < ((n + 1 : ℕ) : ℝ≥0∞) := by positivity
    have hn_ne_top : ((n + 1 : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top (n + 1)
    set δ : ℝ≥0∞ := ε / ((n + 1 : ℕ) : ℝ≥0∞) with hδ_def
    have hδ_pos : 0 < δ := ENNReal.div_pos hε.ne' hn_ne_top
    have hδ_ne_top : δ ≠ ⊤ := ENNReal.div_ne_top hεtop hn_pos.ne'
    have hev0 : ∀ᶠ k in atTop, eLpNorm (φ k - u) 2 μ < δ :=
      hφ_tend.eventually (Iio_mem_nhds hδ_pos)
    have hevD : ∀ᶠ k in atTop,
        ∀ i : Fin n, eLpNorm (partialDeriv i (φ k) - Du i) 2 μ < δ :=
      eventually_all.mpr fun i => (hDφ_tend i).eventually (Iio_mem_nhds hδ_pos)
    obtain ⟨k, hk0, hkD⟩ := (hev0.and hevD).exists
    refine ⟨φ k, hφ k, ?_⟩
    have hexpand :
        sobolevNorm 1 2 (U : Set (E n)) (u - φ k) =
          eLpNorm (u - φ k) 2 μ + ∑ i : Fin n, eLpNorm (Du i - partialDeriv i (φ k)) 2 μ := by
      refine sobolevNorm_one_two_eq (hu.sub (test_memLp_two (hφ k))) fun i => ?_
      have hφ' := partialDeriv_isTestFunctionOn (hφ k) i
      refine ⟨(hDu i).1.sub (test_memLp_two hφ'), ?_⟩
      exact (isWeakDerivOn_single_iff (hu.sub (test_memLp_two (hφ k)))
        ((hDu i).1.sub (test_memLp_two hφ'))).mp
        (weakDerivOn_sub ((isWeakDerivOn_single_iff hu (hDu i).1).mpr (hDu i).2)
          (test_isWeakDerivOn_single (hφ k) i))
    rw [hexpand]
    have h0' : eLpNorm (u - φ k) 2 μ < δ := by
      rwa [show u - φ k = -(φ k - u) by abel, eLpNorm_neg]
    have hsum_le : ∑ i : Fin n, eLpNorm (Du i - partialDeriv i (φ k)) 2 μ ≤ n • δ := by
      calc ∑ i : Fin n, eLpNorm (Du i - partialDeriv i (φ k)) 2 μ
          ≤ ∑ _i : Fin n, δ := Finset.sum_le_sum fun i _ => by
            have := (hkD i).le
            rwa [show Du i - partialDeriv i (φ k) = -(partialDeriv i (φ k) - Du i) by abel,
              eLpNorm_neg]
        _ = n • δ := by simp
    have hnd_ne_top : n • δ ≠ ⊤ := by
      rw [nsmul_eq_mul]
      exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top n) hδ_ne_top
    calc eLpNorm (u - φ k) 2 μ + ∑ i : Fin n, eLpNorm (Du i - partialDeriv i (φ k)) 2 μ
        < δ + n • δ :=
          ENNReal.add_lt_add_of_lt_of_le (ne_top_of_le_ne_top hnd_ne_top hsum_le) h0' hsum_le
      _ = ((n + 1 : ℕ) : ℝ≥0∞) * δ := by
          rw [nsmul_eq_mul, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]
      _ = ε := ENNReal.mul_div_cancel hn_pos.ne' hn_ne_top

end MathlibExt.Analysis.PDE.ZeroBoundarySobolev
