/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.NefPositiveVolume.Internal.LocalMassBound

/-!
# Nearly maximal subsolutions nearly solve the Monge-Ampère equation

On a nonempty compact Hausdorff complex manifold of dimension `n = k + 1`, take a closed positive
(1,1)-form `χ` and a top form `μ` of positive density. Assume `orientConst R k hk > 0` and a common
upper bound for all smooth subsolutions at a fixed `lam > 0`. For every `δ > 0` there are `κ` with
`0 < κ ≤ δ` and a smooth subsolution `v` such that `∫ χ ^ n` is at most
`orientConst R k hk * n * ∫ exp (lam * (v + 2 * κ)) μ + δ` (`global_mass`). The factor
`orientConst R k hk * n` is the one between the density of the top power of a positive form and its
determinant `formDet` (`formAt_wedgePower_top`, `mixedTop_orientConst`).
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.NefPositiveVolume.Internal

local notation "En" => KahlerClassGeometry.Coordinates

open KahlerClassGeometry ManifoldDifferentialForms CoordinateFormIntegrals
open Complex Set Filter MeasureTheory
open scoped Manifold ContDiff Topology

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (En n) M]
  [IsManifold 𝓘(ℝ, En n) ∞ M] [IsManifold 𝓘(ℂ, En n) ∞ M] [ExteriorTheory ℝ (En n) M]
  [WedgeTheory n M] (𝒞 : ChartCover n M)

-- The numerators of the partition of unity.
private def bumpNumerator (a x : M) : ℝ := Real.smoothTransition (4 * 𝒞.θ a x - 2)

omit [ExteriorTheory ℝ (En n) M] [WedgeTheory n M] [IsManifold 𝓘(ℝ, En n) ∞ M]
  [IsManifold 𝓘(ℂ, En n) ∞ M] in
private theorem bumpNumerator_smooth (a : M) : Smooth n (bumpNumerator 𝒞 a) := by
  have h1 : Smooth n fun x ↦ 4 * 𝒞.θ a x - 2 :=
    ContMDiff.sub_const 2 (contMDiff_const.mul (𝒞.smooth a))
  exact (Real.smoothTransition.contDiff (n := ⊤)).contMDiff.comp h1

omit [IsManifold 𝓘(ℝ, En n) ∞ M] [IsManifold 𝓘(ℂ, En n) ∞ M] [ExteriorTheory ℝ (En n) M]
  [WedgeTheory n M] in
private theorem bumpNumerator_nonneg (a x : M) : 0 ≤ bumpNumerator 𝒞 a x :=
    Real.smoothTransition.nonneg _

-- The denominator of the partition of unity.
private def bumpSum (x : M) : ℝ := ∑ a ∈ 𝒞.t, bumpNumerator 𝒞 a x

omit [IsManifold 𝓘(ℝ, En n) ∞ M] [IsManifold 𝓘(ℂ, En n) ∞ M] [ExteriorTheory ℝ (En n) M]
  [WedgeTheory n M] in
private theorem bumpSum_pos (x : M) : 0 < bumpSum 𝒞 x := by
  obtain ⟨a, ha, hax⟩ := 𝒞.cover x
  have h1 : bumpNumerator 𝒞 a x = 1 := Real.smoothTransition.one_of_one_le (by rw [hax]; norm_num)
  have h2 := Finset.single_le_sum (f := fun a ↦ bumpNumerator 𝒞 a x)
    (fun a _ ↦ bumpNumerator_nonneg 𝒞 a x) ha
  rw [h1] at h2
  exact one_pos.trans_le h2

-- A partition of unity subordinate to the cover.
private def partitionFn (a x : M) : ℝ := bumpNumerator 𝒞 a x * (bumpSum 𝒞 x)⁻¹

omit [IsManifold 𝓘(ℝ, En n) ∞ M] [IsManifold 𝓘(ℂ, En n) ∞ M] [ExteriorTheory ℝ (En n) M]
  [WedgeTheory n M] in
private theorem partitionFn_smooth (a : M) : Smooth n (partitionFn 𝒞 a) := by
  have h1 : Smooth n (bumpSum 𝒞) := contMDiff_finsetSum fun a _ ↦ bumpNumerator_smooth 𝒞 a
  have h2 : Smooth n fun x ↦ (bumpSum 𝒞 x)⁻¹ := fun x ↦
    ((contDiffAt_inv ℝ (bumpSum_pos 𝒞 x).ne').contMDiffAt).comp x (h1 x)
  exact (bumpNumerator_smooth 𝒞 a).mul h2

omit [IsManifold 𝓘(ℝ, En n) ∞ M] [IsManifold 𝓘(ℂ, En n) ∞ M] [ExteriorTheory ℝ (En n) M]
  [WedgeTheory n M] in
private theorem partitionFn_nonneg (a x : M) : 0 ≤ partitionFn 𝒞 a x :=
  mul_nonneg (bumpNumerator_nonneg 𝒞 a x) (inv_pos.mpr (bumpSum_pos 𝒞 x)).le

omit [IsManifold 𝓘(ℝ, En n) ∞ M] [IsManifold 𝓘(ℂ, En n) ∞ M] [ExteriorTheory ℝ (En n) M]
  [WedgeTheory n M] in
private theorem partitionFn_supp (a x : M) (h : partitionFn 𝒞 a x ≠ 0) : 1 / 2 ≤ 𝒞.θ a x := by
  by_contra h1
  push Not at h1
  exact h (by rw [partitionFn, bumpNumerator, Real.smoothTransition.zero_of_nonpos (by linarith),
    zero_mul])

omit [IsManifold 𝓘(ℝ, En n) ∞ M] [IsManifold 𝓘(ℂ, En n) ∞ M] [ExteriorTheory ℝ (En n) M]
  [WedgeTheory n M] in
private theorem partitionFn_sum (x : M) : ∑ a ∈ 𝒞.t, partitionFn 𝒞 a x = 1 := by
  simp only [partitionFn]
  rw [← Finset.sum_mul]
  exact mul_inv_cancel₀ (bumpSum_pos 𝒞 x).ne'

variable (R : RealCoordinateMap n) (A : IntegrationAtlas n M) [IntegrationTheory n M R A]

omit [WedgeTheory n M] in
private theorem topIntegral_partitionFn {p : ℕ} (h : p = n * 2) (α : Forms n M p) :
    ∑ a ∈ 𝒞.t, topIntegral R A h (mulForm (partitionFn 𝒞 a) (partitionFn_smooth 𝒞 a) α) =
      topIntegral R A h α := by
  rw [← topIntegral_sum]
  refine topIntegral_eq R A h h _ _ fun x ↦ ?_
  have h2 : ∀ t : Finset M, formAt (∑ a ∈ t, mulForm (partitionFn 𝒞 a) (partitionFn_smooth 𝒞 a)
    α).val x (topFrame h) =
      (∑ a ∈ t, partitionFn 𝒞 a x) * formAt α.val x (topFrame h) := by
    classical
    intro t
    induction t using Finset.induction_on with
    | empty => simpa using formAt_zero x (topFrame h)
    | insert i t hi iht => rw [Finset.sum_insert hi, Finset.sum_insert hi, add_mul, ← iht]; rfl
  rw [h2, partitionFn_sum, one_mul]

private theorem Pos.convex {A B : TwoForm n} (hA : Pos A) (hB : Pos B) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : Pos ((1 - s) • A + s • B) := by
  rcases eq_or_lt_of_le hs.1 with h0 | h0
  · rw [← h0]; simpa using hA
  · have h1 := (hB.smul h0).add_psd (hA.psd.smul (sub_nonneg.mpr hs.2))
    rwa [add_comm] at h1

variable (χ : Forms n M 2) (hχ : ∀ x, Pos (formAt χ.val x)) (hχc : d ℝ (En n) M 2 χ = 0) {p : ℕ}
  (h : p = n * 2) (μ : Forms n M p) (hμ : ∀ x, 0 < topDensity h μ x)

include hχ hχc hμ in
private theorem chart_mass [T2Space M] [CompactSpace M] {k : ℕ} (hk : 2 * k + 2 = n * 2)
    (hor : 0 < orientConst R k hk) {lam : ℝ} (hlam : 0 < lam) {C0 : ℝ} (hC0 : 0 ≤ C0) (a : M)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ, 0 < κ → κ ≤ κ₀ → ∀ (v : M → ℝ) (hv : IsSubsolution χ h μ lam v),
      (∀ x, |v x| ≤ C0) →
      (∀ w, IsSubsolution χ h μ lam w → ∀ x, w x ≤ v x + κ / 2) →
      topIntegral R A (p := 2 * (k + 1)) hk (mulForm (partitionFn 𝒞 a) (partitionFn_smooth 𝒞 a)
          (wedgePower n M (χ + ddcForm v hv.1) (k + 1))) ≤ orientConst R k hk * n *
          topIntegral R A h (mulForm (partitionFn 𝒞 a) (partitionFn_smooth 𝒞 a)
              (mulForm (fun x ↦ Real.exp (lam * (v x + 2 * κ))) (smooth_exp_mul_add hv.1 lam _) μ))
            + δ := by
  have hψ := partitionFn_smooth 𝒞 a
  obtain ⟨K', hK', hloc⟩ := local_mass 𝒞 R A χ hχ h μ hμ hk hor hlam hC0 a hψ
    (partitionFn_nonneg 𝒞 a) (partitionFn_supp 𝒞 a)
  obtain ⟨C, hC, hCb⟩ := exists_ddcAt_bound χ hχ hψ
  set W := topIntegral R A hk (mixedPower k ((1 + K') • χ) χ) with hW
  set δ' := δ / (2 * (1 + n * C * |W|)) with hδ'
  have hD : 0 < 1 + n * C * |W| := by positivity
  have hδ0 : 0 < δ' := by positivity
  have hδ1 : δ' ≤ δ / 2 := by
    rw [hδ', div_le_div_iff₀ (by positivity) (by norm_num)]
    have : 0 ≤ n * C * |W| := by positivity
    nlinarith
  have hδ2 : n * (δ' * C) * W ≤ δ / 2 := by
    have h1 : n * (δ' * C) * W ≤ n * (δ' * C) * |W| :=
      mul_le_mul_of_nonneg_left (le_abs_self W) (by positivity)
    refine h1.trans ?_
    rw [hδ']
    have h2 : n * (δ / (2 * (1 + n * C * |W|)) * C) * |W| =
        δ / 2 * (n * C * |W| / (1 + n * C * |W|)) := by field_simp
    rw [h2]
    refine mul_le_of_le_one_right (by positivity) ?_
    rw [div_le_one hD]; linarith
  obtain ⟨κ₀, hκ₀, -, hκb⟩ := hloc δ' hδ0
  refine ⟨κ₀, hκ₀, fun κ hκ hκ1 v hv hvb hmax ↦ ?_⟩
  obtain ⟨b, hb, h1, h2, h3, h4⟩ := hκb κ hκ hκ1 v hv hvb hmax
  have hu : Smooth n fun x ↦ v x - b x := hv.1.sub hb
  have hdu : ∀ x, ddcAt (n := n) (fun x ↦ v x - b x) x =
      ddcAt (n := n) v x - ddcAt (n := n) b x := fun x ↦ by
    have c1 : ContDiffAt ℝ 2 (inChart n v x) (realChart n x x) :=
      (hv.1.inChart_contDiffAt (mem_extChartAt_target x)).of_le (by simp)
    have c2 : ContDiffAt ℝ 2 (inChart n b x) (realChart n x x) :=
      (hb.inChart_contDiffAt (mem_extChartAt_target x)).of_le (by simp)
    have c3 : ContDiffAt ℝ 2 ((-1 : ℝ) • inChart n b x) (realChart n x x) :=
      contDiffAt_const.smul c2
    have e1 : inChart n (fun x ↦ v x - b x) x = inChart n v x + (-1 : ℝ) • inChart n b x := by
      funext y; simp [inChart]; ring
    rw [ddcAt, e1, ddcEuclid_add c1 c3, ddcEuclid_const_smul (-1) c2, ddcAt, ddcAt]
    module
  have hα : ∀ x, formAt (χ + ddcForm b hb).val x = formAt χ.val x + ddcAt (n := n) b x := fun x ↦ by
    rw [← formAt_ddcForm hb]; rfl
  have hvp : ∀ x, Pos (formAt χ.val x + ddcAt (n := n) v x) :=
    fun x ↦ mem_mongeAmpereSet_pos (hv.2 x)
  have hseg : ∀ (s : ℝ) x,
      formAt (χ + ddcForm b hb).val x + s • ddcAt (n := n) (fun x ↦ v x - b x) x =
        (1 - s) • (formAt χ.val x + ddcAt (n := n) b x) +
          s • (formAt χ.val x + ddcAt (n := n) v x) :=
    fun s x ↦ by rw [hα, hdu]; module
  have hEv : ∀ x, formAt (K' • χ).val x = K' • formAt χ.val x := fun x ↦ rfl
  have hsum : χ + ddcForm b hb + ddcForm (fun x ↦ v x - b x) hu = χ + ddcForm v hv.1 := by
    refine forms_ext fun x w ↦ ?_
    have e1 : formAt (χ + ddcForm b hb + ddcForm (fun x ↦ v x - b x) hu).val x =
        formAt χ.val x + formAt (ddcForm b hb).val x +
          formAt (ddcForm (fun x ↦ v x - b x) hu).val x := rfl
    have e2 : formAt (χ + ddcForm v hv.1).val x = formAt χ.val x + formAt (ddcForm v hv.1).val x :=
      rfl
    rw [e1, e2, formAt_ddcForm, formAt_ddcForm, formAt_ddcForm, hdu]
    congr 1; abel
  have hcmp := mass_compare R A k hk hor (α := χ + ddcForm b hb) (E := K' • χ) (χ := χ)
    (by rw [map_add, hχc, d_ddcForm hb, add_zero]) (by rw [map_smul, hχc, smul_zero]) hχc
    (fun x ↦ by rw [hα]; exact (hχ x).1.add (ddcAt_oneOne hb x))
    (fun x ↦ (hχ x).psd.smul hK') hχ hu hψ
    (fun s hs x hx ↦ by rw [hseg]; exact (h2 x hx).convex (hvp x) hs)
    (fun s hs x ↦ by
      rw [hseg, hEv]
      have k1 := (h3 x).smul (sub_nonneg.mpr hs.2)
      have k2 := (hχ x).psd.smul (c := s * K') (mul_nonneg hs.1 hK')
      have k3 := ((hχ x).convex (hvp x) hs).add_psd (k1.add k2)
      convert k3 using 1
      module)
    hδ0.le hC h1 hCb
  have hcoh : topIntegral R A hk (mixedPower k (χ + ddcForm b hb + K' • χ) χ) = W := by
    have e1 : χ + ddcForm b hb + K' • χ = (1 + K') • χ + d ℝ (En n) M 1 (dcForm b hb) := by
      change χ + ddcForm b hb + K' • χ = (1 + K') • χ + ddcForm b hb
      module
    rw [e1, topIntegral_mixedPower_add_exact R A (by rw [map_smul, hχc, smul_zero]) hχc]
  rw [hsum, hcoh] at hcmp
  linarith

include hχ hχc hμ in
theorem global_mass [T2Space M] [CompactSpace M] [Nonempty M] {k : ℕ} (hk : 2 * k + 2 = n * 2)
    (hor : 0 < orientConst R k hk) {lam : ℝ} (hlam : 0 < lam) {B : ℝ}
    (hB : ∀ w, IsSubsolution χ h μ lam w → ∀ x, w x ≤ B) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (κ : ℝ) (v : M → ℝ) (hv : IsSubsolution χ h μ lam v), 0 < κ ∧ κ ≤ δ ∧
      topIntegral R A (p := 2 * (k + 1)) hk (wedgePower n M χ (k + 1)) ≤
        orientConst R k hk * n * topIntegral R A h
            (mulForm (fun x ↦ Real.exp (lam * (v x + 2 * κ))) (smooth_exp_mul_add hv.1 lam _) μ) +
          δ := by
  obtain ⟨𝒞⟩ := exists_chartCover (n := n) (M := M)
  obtain ⟨C, hC, hCs⟩ := exists_isSubsolution_const R χ hχ h μ hμ hlam
  set C0 := |B| + C + 1 with hC0
  have hC00 : 0 ≤ C0 := by positivity
  set N : ℝ := ((𝒞.t.card : ℕ) : ℝ) with hN
  have hδN : 0 < δ / (N + 1) := by positivity
  choose κ₀ hκ₀ hκb using fun a ↦
    chart_mass 𝒞 R A χ hχ hχc h μ hμ hk hor hlam hC00 a hδN
  obtain ⟨κ, hκ, hκ1, hκ2, hκ3⟩ : ∃ κ, 0 < κ ∧ κ ≤ δ ∧ κ ≤ 1 ∧ ∀ a ∈ 𝒞.t, κ ≤ κ₀ a := by
    have hne : 𝒞.t.Nonempty := by
      obtain ⟨x⟩ := ‹Nonempty M›
      obtain ⟨a, ha, -⟩ := 𝒞.cover x
      exact ⟨a, ha⟩
    refine ⟨min (min δ 1) (𝒞.t.inf' hne κ₀), lt_min (lt_min hδ one_pos)
      ((Finset.lt_inf'_iff hne).mpr fun a _ ↦ hκ₀ a), (min_le_left _ _).trans (min_le_left _ _),
      (min_le_left _ _).trans (min_le_right _ _), fun a ha ↦
        (min_le_right _ _).trans (Finset.inf'_le _ ha)⟩
  obtain ⟨v, hv, hvm⟩ := exists_near_max 𝒞 R χ hχ h μ hμ hlam hB (half_pos hκ)
  have hvb : ∀ x, |v x| ≤ C0 := fun x ↦ by
    have h1 := hB v hv x
    have h2 := hvm _ hCs x
    have h3 := le_abs_self B
    have h4 := abs_nonneg B
    rw [abs_le]
    constructor <;> linarith
  refine ⟨κ, v, hv, hκ, hκ1, ?_⟩
  have h1 : topIntegral R A (p := 2 * (k + 1)) hk (wedgePower n M χ (k + 1)) =
      topIntegral R A (p := 2 * (k + 1)) hk (wedgePower n M (χ + ddcForm v hv.1) (k + 1)) :=
    (topIntegral_wedgePower_add_exact R A hχc (dcForm v hv.1) hk).symm
  rw [h1, ← topIntegral_partitionFn 𝒞 R A (p := 2 * (k + 1)) hk, ← topIntegral_partitionFn 𝒞 R A h,
    Finset.mul_sum]
  have h2 : ∀ a ∈ 𝒞.t, topIntegral R A (p := 2 * (k + 1)) hk
    (mulForm (partitionFn 𝒞 a) (partitionFn_smooth 𝒞 a)
      (wedgePower n M (χ + ddcForm v hv.1) (k + 1))) ≤
      orientConst R k hk * n * topIntegral R A h (mulForm (partitionFn 𝒞 a) (partitionFn_smooth 𝒞 a)
        (mulForm (fun x ↦ Real.exp (lam * (v x + 2 * κ))) (smooth_exp_mul_add hv.1 lam _) μ)) +
          δ / (N + 1) := fun a ha ↦ hκb a κ hκ (hκ3 a ha) v hv hvb hvm
  refine (Finset.sum_le_sum h2).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← hN]
  have h3 : N * (δ / (N + 1)) ≤ δ := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith [hδ.le, (Nat.cast_nonneg _ : (0 : ℝ) ≤ 𝒞.t.card)]
  linarith

end MathlibExt.AlgebraicGeometry.NefPositiveVolume.Internal
