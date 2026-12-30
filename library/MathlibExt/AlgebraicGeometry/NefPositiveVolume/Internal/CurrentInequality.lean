/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.NefPositiveVolume.Internal.Normalization
public import MathlibExt.AlgebraicGeometry.NefPositiveVolume.Internal.ComplexDual

/-!
# The lower bound for a Kähler form against nonnegative forms of complementary degree

On a compact connected Hausdorff complex manifold of dimension `n = k + 1`, let `χ, η` be closed
positive (1,1)-forms with `∫ χ ^ n > 0` and assume `orientConst R k hk > 0`. For each top form `μ₀`
of positive density there is `C ≥ 0` such that whenever `IsWedgeNonneg` holds for `β` of
complementary degree and `|ddcAdjoint β| ≤ s μ₀` pointwise,
`∫ χ ∧ β ≥ (∫ χ ^ n / (n ∫ χ ^ (n - 1) ∧ η)) ∫ η ∧ β - s C` (`kahler_lower`).

For `ddcAdjoint β = 0` this is the inequality of D. Popovici, *Sufficient bigness criterion for
differences of two nef classes*, Math. Ann. 364 (2016), arXiv:1405.2518v2, Lemmas 3.1 and 3.2. It is
proved there with a solution of a Monge–Ampère equation, and here with approximate solutions.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.NefPositiveVolume.Internal

local notation "En" => KahlerClassGeometry.Coordinates

open KahlerClassGeometry ManifoldDifferentialForms CoordinateFormIntegrals
open Complex Set Filter MeasureTheory
open scoped Manifold ContDiff Topology

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (En n) M]
  [IsManifold 𝓘(ℝ, En n) ∞ M] [IsManifold 𝓘(ℂ, En n) ∞ M] [ExteriorTheory ℝ (En n) M]
  [WedgeTheory n M]

-- A form `β` of degree `q = 2 * n - 2` on a manifold of complex dimension `n` is nonnegative
-- against nonnegative forms if at every point the value of `B ∧ β` on the standard real frame is
-- nonnegative for every nonnegative form `B` of type (1,1).
def IsWedgeNonneg {q : ℕ} (h : 2 + q = n * 2) (β : Forms n M q) : Prop :=
  ∀ (x : M) (B : TwoForm n), Psd B → 0 ≤ wedgeVal 2 q B (formAt β.val x) (topFrame h)

private theorem formTrace_pos (hn : 0 < n) {A B : TwoForm n} (hA : Pos A) (hB : Pos B) :
    0 < formTrace A B := by
  obtain ⟨c, d, hc, -, -, -, hpos, htr⟩ := hA.normal hB.1
  have hd : ∀ i, 0 < d i := by simpa using hpos 0 1 (by simpa using hB)
  rw [htr]
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact Finset.sum_pos (fun i _ ↦ hd i) Finset.univ_nonempty

private theorem wedge_lower {q : ℕ} (h : 2 + q = n * 2) {A B : TwoForm n} (hA : Pos A) (hB : Pos B)
    {b : (Fin q → En n) → ℝ} (hb : ∀ C : TwoForm n, Psd C → 0 ≤ wedgeVal 2 q C b (topFrame h))
    (c : ℝ) :
    (2 * c - c ^ 2 * formTrace A B) * wedgeVal 2 q B b (topFrame h) ≤
      wedgeVal 2 q A b (topFrame h) := by
  have hn : 0 < n := by omega
  have ht := formTrace_pos hn hA hB
  have h1 := hb _ (psd_formTrace_smul_sub hA hB.psd)
  have h2 : ⇑(formTrace A B • A - B) = fun w ↦ formTrace A B * A w + -1 * B w := by
    funext w
    rw [ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    ring
  rw [h2, wedgeVal_add_left, wedgeVal_smul_left, wedgeVal_smul_left] at h1
  have h3 := hb _ hB.psd
  set t := formTrace A B
  set y := wedgeVal 2 q B b (topFrame h)
  set z := wedgeVal 2 q A b (topFrame h)
  have h4 : 0 ≤ (1 - c * t) ^ 2 * y := by positivity
  have h5 : t * ((2 * c - c ^ 2 * t) * y) ≤ t * z := by nlinarith
  exact le_of_mul_le_mul_left h5 ht

private theorem lower_arith {c0 E Em t y z g g0 ε D : ℝ} (hc0 : 0 ≤ c0) (hE : 0 < E) (hEm : E ≤ Em)
    (ht : 0 ≤ t) (hy : 0 ≤ y) (hg : g = y + ε * g0) (hg0 : 0 ≤ g0) (hε : 0 ≤ ε) (hD : E * g ≤ D)
    (hz : (2 * (c0 * E) - (c0 * E) ^ 2 * t) * y ≤ z) :
    2 * c0 * (E * g) - 2 * c0 * ε * Em * g0 - c0 ^ 2 * Em * (D * t) ≤ z := by
  have a0 : 0 ≤ ε * g0 := by positivity
  have hg' : 0 ≤ g := by rw [hg]; positivity
  have hD0 : 0 ≤ D := le_trans (by positivity) hD
  have a1 : 0 ≤ c0 * ε * g0 * (Em - E) := mul_nonneg (by positivity) (by linarith)
  have a2 : (c0 * E) ^ 2 * t * y ≤ (c0 * E) ^ 2 * t * g :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have a3 : c0 ^ 2 * E * t * (E * g) ≤ c0 ^ 2 * E * t * D :=
    mul_le_mul_of_nonneg_left hD (by positivity)
  have a4 : c0 ^ 2 * t * D * E ≤ c0 ^ 2 * t * D * Em :=
    mul_le_mul_of_nonneg_left hEm (by positivity)
  have a5 : y = g - ε * g0 := by linarith
  have a6 : 2 * (c0 * E) * y = 2 * c0 * (E * g) - 2 * c0 * E * (ε * g0) := by rw [a5]; ring
  nlinarith

variable (R : RealCoordinateMap n) (A : IntegrationAtlas n M) [IntegrationTheory n M R A]

omit [WedgeTheory n M] in
theorem topIntegral_cast {p q : ℕ} (h : p = n * 2) (h' : q = n * 2) (α : Forms n M p) :
    topIntegral R A h' (castForm n M (h.trans h'.symm) α) = topIntegral R A h α :=
  topIntegral_eq R A h' h _ _ fun x ↦ by rw [formAt_castForm]; rfl

omit [IsManifold 𝓘(ℝ, En n) ∞ M] [IsManifold 𝓘(ℂ, En n) ∞ M] [ExteriorTheory ℝ (En n) M]
  [WedgeTheory n M] in
theorem topDensity_cast {p q : ℕ} (h : p = n * 2) (h' : q = n * 2) (α : Forms n M p) (x : M) :
    formAt (castForm n M (h.trans h'.symm) α).val x (topFrame h') =
      formAt α.val x (topFrame h) := by
  rw [formAt_castForm]; rfl

theorem mixedPower_pos [CompactSpace M] {k : ℕ} (hk : 2 * k + 2 = n * 2)
    (hor : 0 < orientConst R k hk)
    (χ η : Forms n M 2) (hχ : ∀ x, Pos (formAt χ.val x)) (hη : ∀ x, Pos (formAt η.val x))
    (hV : 0 < topIntegral R A (p := 2 * (k + 1)) hk (wedgePower n M χ (k + 1))) :
    0 < topIntegral R A hk (mixedPower k χ η) :=
  topIntegral_pos R A χ hχ hk (mixedPower k χ η) (fun x ↦ by
    rw [topDensity, formAt_mixedPower_topFrame, mixedTop_orientConst R k hk (hχ x) (hη x).1]
    exact mul_pos hor (mul_pos (hχ x).formDet_pos (formTrace_pos (by omega) (hχ x) (hη x))))
      hk hor hV

theorem kahler_lower [T2Space M] [CompactSpace M] [ConnectedSpace M] {k : ℕ}
    (hk : 2 * k + 2 = n * 2) (hor : 0 < orientConst R k hk) (χ η : Forms n M 2)
    (hχ : ∀ x, Pos (formAt χ.val x)) (hχc : d ℝ (En n) M 2 χ = 0) (hη : ∀ x, Pos (formAt η.val x))
    (hηc : d ℝ (En n) M 2 η = 0)
    (hV : 0 < topIntegral R A (p := 2 * (k + 1)) hk (wedgePower n M χ (k + 1))) {p : ℕ}
    (h : p = n * 2) (μ₀ : Forms n M p) (hμ₀ : ∀ x, 0 < topDensity h μ₀ x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {q : ℕ} (hq : 2 + q = n * 2) (hq' : q + 1 + 1 = n * 2) (β : Forms n M q),
      IsWedgeNonneg hq β → ∀ s : ℝ,
      (∀ x, |topDensity hq' (ddcAdjoint β) x| ≤ s * topDensity h μ₀ x) →
      topIntegral R A (p := 2 * (k + 1)) hk (wedgePower n M χ (k + 1)) /
        (n * topIntegral R A hk (mixedPower k χ η)) *
        topIntegral R A hq (WedgeTheory.wedge 2 q η β) ≤
        topIntegral R A hq (WedgeTheory.wedge 2 q χ β) + s * C := by
  have hn0 : 0 < n := by omega
  have hn : (0 : ℝ) < n := by exact_mod_cast hn0
  have hkn : 0 < orientConst R k hk * n := by positivity
  set V := topIntegral R A (p := 2 * (k + 1)) hk (wedgePower n M χ (k + 1)) with hVd
  set W := topIntegral R A hk (mixedPower k χ η) with hW
  have hW0 : 0 < W := mixedPower_pos R A hk hor χ η hχ hη hV
  set I0 := topIntegral R A h μ₀ with hI0
  have hI : 0 < I0 := topIntegral_pos R A χ hχ h μ₀ hμ₀ hk hor hV
  obtain ⟨C, hC, hCb⟩ := exists_sup_bound R A χ h μ₀ hμ₀
  refine ⟨C, hC, fun {q} hq hq' β hβ s hs ↦ ?_⟩
  set V1 := V / (orientConst R k hk * n) with hV1
  have hV1V : V = orientConst R k hk * n * V1 := by rw [hV1]; field_simp
  have hV10 : 0 < V1 := by positivity
  set I1 := topIntegral R A hq (WedgeTheory.wedge 2 q η β) with hI1
  have hI1n : 0 ≤ I1 := by
    have h1 : topIntegral R A h ((0 : ℝ) • μ₀) ≤ I1 := topIntegral_mono R A h hq _ _ fun x ↦ by
      rw [formAt_smul, zero_mul, formAt_wedge]; exact hβ x _ (hη x).psd
    rwa [topIntegral_smul, zero_mul] at h1
  set X := topIntegral R A hq (WedgeTheory.wedge 2 q χ β) with hX
  -- the estimate for a fixed error
  have key : ∀ ε : ℝ, 0 < ε → ε < 1 →
      orientConst R k hk * V1 / W * ((I1 + ε * I0) * (1 - 3 * ε) - 2 * ε * I0 * (1 + ε)) ≤
        X + s * C := by
    intro ε hε hε1
    set μ : Forms n M p := castForm n M (hq.trans h.symm) (WedgeTheory.wedge 2 q η β) + ε • μ₀
      with hμd
    have hμe : ∀ x, topDensity h μ x = wedgeVal 2 q (formAt η.val x) (formAt β.val x) (topFrame hq)
      + ε * topDensity h μ₀ x :=
      fun x ↦ by
        have e1 := topDensity_cast hq h (WedgeTheory.wedge 2 q η β) x
        rw [formAt_wedge] at e1
        rw [topDensity, hμd, formAt_add, formAt_smul, e1]
    have hy0 : ∀ x, 0 ≤ wedgeVal 2 q (formAt η.val x) (formAt β.val x) (topFrame hq) :=
      fun x ↦ hβ x _ (hη x).psd
    have hμ : ∀ x, 0 < topDensity h μ x := fun x ↦ by
      rw [hμe]; have := mul_pos hε (hμ₀ x); linarith [hy0 x]
    have hμI : topIntegral R A h μ = I1 + ε * I0 := by
      rw [hμd, topIntegral_add, topIntegral_smul, topIntegral_cast]
    obtain ⟨lam, v, hv, m, hlam, hm, hmx, h1, h2⟩ :=
      exists_normalized R A χ hχ hχc h μ hμ hk hor hV1V hV10 hε
    rw [hμI] at h2
    set I' := I1 + ε * I0 with hI'
    have hI'0 : 0 < I' := by positivity
    set Em := Real.exp (lam * m) with hEm
    have hEm0 : 0 < Em := Real.exp_pos _
    set χv := χ + d ℝ (En n) M 1 (dcForm v hv.1) with hχv
    have hev : ∀ x, formAt χv.val x = formAt χ.val x + ddcAt (n := n) v x := fun x ↦ by
      rw [← formAt_ddcForm hv.1]; rfl
    have hpos : ∀ x, Pos (formAt χv.val x) :=
      fun x ↦ by rw [hev]; exact mem_mongeAmpereSet_pos (hv.2 x)
    -- the upper bound
    have hs0 : 0 ≤ s := by
      obtain ⟨x, -⟩ := hmx
      have h3 := (abs_nonneg _).trans (hs x)
      exact nonneg_of_mul_nonneg_left h3 (hμ₀ x)
    have hup : topIntegral R A hq (WedgeTheory.wedge 2 q χv β) ≤ X + s * C := by
      have e1 : topIntegral R A hq (WedgeTheory.wedge 2 q χv β) =
          X + topIntegral R A hq (WedgeTheory.wedge 2 q (ddcForm v hv.1) β) := by
        rw [hX, ← topIntegral_add]
        refine topIntegral_eq R A hq hq _ _ fun x ↦ ?_
        rw [formAt_add, formAt_wedge, formAt_wedge, formAt_wedge, ← wedgeVal_add_left]
        rfl
      have e2 := topIntegral_ddc_wedge R A hq hq' hv.1 β
      have e3 : topIntegral R A hq' ((-1 : ℝ) • mulForm v hv.1 (ddcAdjoint β) + m • ddcAdjoint β) ≤
          topIntegral R A h ((s * m) • μ₀ + (-s) • mulForm v hv.1 μ₀) := by
        refine topIntegral_mono R A hq' h _ _ fun x ↦ ?_
        rw [formAt_add, formAt_smul, formAt_smul, formAt_mulForm, formAt_add, formAt_smul,
          formAt_smul, formAt_mulForm]
        have h3 := (abs_le.mp (hs x)).2
        have h4 := mul_le_mul_of_nonneg_left h3 (sub_nonneg.mpr (hm x))
        have h5 : topDensity hq' (ddcAdjoint β) x = formAt (ddcAdjoint β).val x (topFrame hq') :=
          rfl
        have h6 : topDensity h μ₀ x = formAt μ₀.val x (topFrame h) := rfl
        rw [h5, h6] at h4
        linarith
      have e4 : topIntegral R A hq' (ddcAdjoint β) = 0 := topIntegral_d R A hq' _
      rw [topIntegral_add, topIntegral_smul, topIntegral_smul, topIntegral_add, topIntegral_smul,
        topIntegral_smul, e4] at e3
      have e5 := mul_le_mul_of_nonneg_left (hCb v hv.adm m hm hmx) hs0
      rw [e1, e2]
      linarith
    -- the lower bound
    set c0 := I' * orientConst R k hk / W with hc0
    have hc00 : 0 ≤ c0 := by positivity
    have hlow : 2 * c0 * topIntegral R A h
      (mulForm (fun x ↦ Real.exp (lam * v x)) (smooth_exp_mul hv.1 lam) μ) +
        (-(2 * c0 * ε * Em)) * I0 + (-(c0 ^ 2 * Em / orientConst R k hk)) * W ≤
        topIntegral R A hq (WedgeTheory.wedge 2 q χv β) := by
      have e1 : topIntegral R A h (castForm n M (hk.trans h.symm) (mixedPower k χv η)) = W := by
        rw [topIntegral_cast, hχv, topIntegral_mixedPower_add_exact R A hχc hηc]
      rw [← e1, hI0, ← topIntegral_smul, ← topIntegral_smul, ← topIntegral_smul, ← topIntegral_add,
        ← topIntegral_add]
      refine topIntegral_mono R A h hq _ _ fun x ↦ ?_
      have e2 := topDensity_cast hk h (mixedPower k χv η) x
      rw [formAt_mixedPower_topFrame, mixedTop_orientConst R k hk (hpos x) (hη x).1] at e2
      rw [formAt_add, formAt_add, formAt_smul, formAt_smul, formAt_smul, formAt_mulForm, e2,
        formAt_wedge]
      have h3 := wedge_lower hq (hpos x) (hη x) (hβ x) (c0 * Real.exp (lam * v x))
      have h4 : Real.exp (lam * v x) * topDensity h μ x ≤ formDet (formAt χv.val x) := by
        have h5 := (hv.2 x).2
        simp only at h5
        rwa [Real.exp_add, Real.exp_log (hμ x), ← hev] at h5
      have h5 := lower_arith hc00 (Real.exp_pos (lam * v x))
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hm x) hlam.le))
        (formTrace_pos hn0 (hpos x) (hη x)).le (hy0 x) (hμe x) (hμ₀ x).le hε.le h4 h3
      have h6 : topDensity h μ x = formAt μ.val x (topFrame h) := rfl
      have h7 : topDensity h μ₀ x = formAt μ₀.val x (topFrame h) := rfl
      rw [h6, h7] at h5
      refine le_trans (le_of_eq ?_) h5
      field_simp
      ring
    have h3 := hlow.trans hup
    refine le_trans ?_ h3
    have h4 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * c0)
    have h5 : c0 ^ 2 * Em / orientConst R k hk * W = c0 * (Em * I') := by
      rw [hc0]; field_simp
    have h6 := mul_le_mul_of_nonneg_left h2 hc00
    have h7 : 2 * c0 * ε * Em * I0 = orientConst R k hk / W * (2 * ε * I0) * (Em * I') := by
      rw [hc0]; field_simp
    have h8 := mul_le_mul_of_nonneg_left h2
      (by positivity : 0 ≤ orientConst R k hk / W * (2 * ε * I0))
    have h9 : orientConst R k hk * V1 / W * (I' * (1 - 3 * ε) - 2 * ε * I0 * (1 + ε)) =
        2 * c0 * ((1 - ε) * V1) - orientConst R k hk / W * (2 * ε * I0) * ((1 + ε) * V1) -
          c0 * ((1 + ε) * V1) := by
      rw [hc0]; field_simp; ring
    rw [h9]
    linarith
  have hcont : ContinuousAt (fun ε : ℝ ↦ orientConst R k hk * V1 / W *
      ((I1 + ε * I0) * (1 - 3 * ε) - 2 * ε * I0 * (1 + ε))) 0 := by fun_prop
  have hlim : Tendsto (fun ε : ℝ ↦
      orientConst R k hk * V1 / W * ((I1 + ε * I0) * (1 - 3 * ε) - 2 * ε * I0 * (1 + ε)))
      (𝓝[>] 0) (𝓝 (V / (n * W) * I1)) := by
    have h1 := hcont.tendsto
    have h2 : orientConst R k hk * V1 / W * ((I1 + 0 * I0) * (1 - 3 * 0) - 2 * 0 * I0 * (1 + 0)) =
        V / (n * W) * I1 := by rw [hV1]; field_simp; ring
    rw [h2] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto hlim ?_
  have h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < 1 :=
    (eventually_lt_nhds one_pos).filter_mono nhdsWithin_le_nhds
  filter_upwards [h1, self_mem_nhdsWithin] with ε h2 h3 using key ε h3 h2

end MathlibExt.AlgebraicGeometry.NefPositiveVolume.Internal
