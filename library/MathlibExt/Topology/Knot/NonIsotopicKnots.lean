/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
The statement of `exists_nonisotopic_knots` is adapted from the module
`LeanEval.KnotTheory.NonIsotopicKnots` (leanprover/lean-eval, commit
38361be884302c7edce1908c4aef8296eb2cb27e), problem `exists_nonisotopic_knots`,
revision 1, submitted by Kim Morrison.
Copyright 2026 Lean FRO, LLC.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
The statement retains the ATLAS namespace and shared knot definitions.
The proof is new. lean-eval ships no `NOTICE` file.
-/

module

public import MathlibExt.Topology.ConwayKnotShared
import MathlibExt.Topology.Knot.NonIsotopicTwoLinks
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-!
# Non-isotopic smooth knots

The round unit circle and the smooth $(2,3)$-torus knot in $\mathbb{R}^3$ are not
ambient-isotopic as oriented knots.
-/

namespace MathlibExt.Topology.NonIsotopicKnotsWanted.KnotTheory

open MathlibExt.Topology.ConwayKnotShared.KnotTheory
open Set

noncomputable section

/-! ## A covering over the complement of the cubic discriminant -/

private def coeff (z : ℂ × ℂ) : ℂ × ℂ := (z.1 ^ 3 + z.2 ^ 3, z.1 * z.2)

private def regular : Set (ℂ × ℂ) := {p | p.1 ^ 2 ≠ 4 * p.2 ^ 3}

private lemma coord_bound (u v : ℂ) : ‖u‖ ≤ max ‖u ^ 3 + v ^ 3‖ ‖u * v‖ + 1 := by
  rcases le_total 1 ‖v‖ with hv | hv
  · have h : ‖u‖ ≤ ‖u * v‖ := by
      rw [norm_mul]
      exact le_mul_of_one_le_right (norm_nonneg _) hv
    exact h.trans ((le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one))
  rcases le_total 1 ‖u‖ with hu | hu
  · have h := norm_sub_le (u ^ 3 + v ^ 3) (v ^ 3)
    rw [add_sub_cancel_right, norm_pow, norm_pow] at h
    exact (le_self_pow₀ hu (by decide : 3 ≠ 0)).trans <| h.trans <|
      add_le_add (le_max_left _ _) (pow_le_one₀ (norm_nonneg _) hv)
  · exact hu.trans (le_add_of_nonneg_left ((norm_nonneg _).trans (le_max_left _ _)))

private lemma coeff_proper : IsProperMap coeff := by
  have hc : Continuous coeff := by unfold coeff; fun_prop
  refine isProperMap_iff_isCompact_preimage.mpr ⟨hc, fun K hK => ?_⟩
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn continuousOn_id
  refine Metric.isCompact_iff_isClosed_bounded.mpr ⟨hK.isClosed.preimage hc,
    isBounded_iff_forall_norm_le.mpr ⟨C + 1, ?_⟩⟩
  rintro ⟨u, v⟩ h
  refine le_trans ?_ (add_le_add_left (hC (coeff (u, v)) h) 1)
  rw [Prod.norm_def, Prod.norm_def]
  refine max_le (coord_bound u v) ?_
  simpa only [id_eq, coeff, add_comm (v ^ 3), mul_comm v u] using coord_bound v u

private lemma coeff_local (z : ℂ × ℂ) (hz : coeff z ∈ regular) :
    ∃ φ : OpenPartialHomeomorph (ℂ × ℂ) (ℂ × ℂ), z ∈ φ.source ∧ ⇑φ = coeff := by
  have hne : z.1 ^ 3 - z.2 ^ 3 ≠ 0 := by
    intro he
    apply hz
    change (z.1 ^ 3 + z.2 ^ 3) ^ 2 = 4 * (z.1 * z.2) ^ 3
    linear_combination (z.1 ^ 3 - z.2 ^ 3) * he
  have hd : ∃ L : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ), HasFDerivAt coeff L z ∧
      ∀ w, L w = (3 * z.1 ^ 2 * w.1 + 3 * z.2 ^ 2 * w.2, z.1 * w.2 + z.2 * w.1) := by
    have h₁ := hasFDerivAt_fst (𝕜 := ℂ) (p := z)
    have h₂ := hasFDerivAt_snd (𝕜 := ℂ) (p := z)
    refine ⟨_, ((h₁.pow 3).add (h₂.pow 3)).prodMk (h₁.mul h₂), fun w => ?_⟩
    norm_num [nsmul_eq_mul]
  obtain ⟨L, hL, hform⟩ := hd
  have hk : LinearMap.ker L.toLinearMap = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro w hw
    change L w = 0 at hw
    rw [hform, Prod.mk_eq_zero] at hw
    apply Prod.ext
    · apply mul_left_cancel₀ hne
      change _ = _ * (0 : ℂ)
      linear_combination z.1 / 3 * hw.1 - z.2 ^ 2 * hw.2
    · apply mul_left_cancel₀ hne
      change _ = _ * (0 : ℂ)
      linear_combination z.1 ^ 2 * hw.2 - z.2 / 3 * hw.1
  let e : (ℂ × ℂ) ≃L[ℂ] (ℂ × ℂ) := ContinuousLinearEquiv.ofBijective L hk
    (LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp
      (LinearMap.ker_eq_bot.mp hk)))
  have he : HasFDerivAt coeff (e : _ →L[ℂ] _) z := hL
  have hc : ContDiffAt ℂ 1 coeff z := by unfold coeff; fun_prop
  exact ⟨_, hc.mem_toOpenPartialHomeomorph_source he one_ne_zero, rfl⟩

private lemma coeff_cover : IsCoveringMapOn coeff regular := by
  intro p hp
  have hloc : ∀ z ∈ coeff ⁻¹' {p},
      ∃ φ : OpenPartialHomeomorph (ℂ × ℂ) (ℂ × ℂ), z ∈ φ.source ∧ ⇑φ = coeff :=
    fun z (hz : coeff z = p) => coeff_local z (hz.symm ▸ hp)
  exact coeff_proper.isClosedMap.isEvenlyCovered_of_openPartialHomeomorph
    ((coeff_proper.isCompact_preimage isCompact_singleton).finite
      (.of_openPartialHomeomorph coeff Subset.rfl hloc)) hloc

private lemma coeff_surjective : Function.Surjective coeff := by
  rintro ⟨x, y⟩
  by_cases hy : y = 0
  · subst y
    obtain ⟨u, hu⟩ : ∃ u : ℂ, u ^ 3 = x := ⟨_, Complex.cpow_nat_inv_pow _ (by decide)⟩
    exact ⟨(u, 0), by simp [coeff, hu]⟩
  obtain ⟨d, hd⟩ : ∃ d : ℂ, d ^ 2 = x ^ 2 - 4 * y ^ 3 :=
    ⟨_, Complex.cpow_nat_inv_pow _ (by decide)⟩
  obtain ⟨u, hu⟩ : ∃ u : ℂ, u ^ 3 = (x + d) / 2 :=
    ⟨_, Complex.cpow_nat_inv_pow _ (by decide)⟩
  have h : u ^ 3 * ((x - d) / 2) = y ^ 3 := by rw [hu]; linear_combination -hd / 4
  have hn : u ≠ 0 := by
    intro h0
    exact pow_ne_zero 3 hy (by simpa [h0] using h.symm)
  have hv : (y / u) ^ 3 = (x - d) / 2 := by
    rw [div_pow, div_eq_iff (pow_ne_zero _ hn), mul_comm]
    exact h.symm
  refine ⟨(u, y / u), Prod.ext ?_ (mul_div_cancel₀ _ hn)⟩
  change u ^ 3 + (y / u) ^ 3 = x
  rw [hu, hv]
  ring

private lemma same_cubes {u v a b : ℂ} (hu : a ^ 3 = u ^ 3) (hv : b ^ 3 = v ^ 3)
    (hm : a * b = u * v) : ∃ c : ℂ, c ^ 3 = 1 ∧ a = c * u ∧ b = c ^ 2 * v := by
  by_cases h : u = 0
  · subst u
    have ha : a = 0 := by simpa using hu
    subst a
    by_cases h : v = 0
    · subst v
      exact ⟨1, by simp, by simp, by simpa using hv⟩
    have hc : (b / v) ^ 3 = 1 := by rw [div_pow, hv, div_self (pow_ne_zero _ h)]
    refine ⟨(b / v) ^ 2, by rw [← pow_mul, mul_comm, pow_mul, hc, one_pow], by simp, ?_⟩
    calc
      b = b / v * v := (div_mul_cancel₀ _ h).symm
      _ = ((b / v) ^ 2) ^ 2 * v := by linear_combination -(b / v) * v * hc
  let c := a / u
  have hc : c ^ 3 = 1 := by unfold c; rw [div_pow, hu, div_self (pow_ne_zero _ h)]
  have ha : a = c * u := (div_mul_cancel₀ _ h).symm
  have hb : c * b = v := by
    apply mul_left_cancel₀ h
    rw [← mul_assoc, mul_comm u, ← ha, hm]
  exact ⟨c, hc, ha, by rw [← hb]; linear_combination -b * hc⟩

-- Each change of sheet preserves either the difference of the two cubes or a linear form.
private def Detects (t : ℂ × ℂ → ℂ) : Prop :=
  (∀ w, (t w) ^ 2 = (coeff w).1 ^ 2 - 4 * (coeff w).2 ^ 3) ∨
  (∀ w, (coeff w).2 = 0 → (t w) ^ 3 = (coeff w).1)

private lemma sheet_change (z z' : ℂ × ℂ) (h : coeff z' = coeff z) :
    ∃ (D : ℂ × ℂ → ℂ × ℂ) (t : ℂ × ℂ → ℂ), Continuous D ∧ Continuous t ∧ D z = z' ∧
      (∀ w, coeff (D w) = coeff w) ∧ (∀ w, t (D w) = t w) ∧ Detects t := by
  obtain ⟨u, v⟩ := z
  obtain ⟨a, b⟩ := z'
  obtain ⟨hs, hm⟩ := Prod.mk.inj h
  have he : (a ^ 3 - u ^ 3) * (a ^ 3 - v ^ 3) = 0 := by
    have hc := congrArg (fun x : ℂ => x ^ 3) hm
    dsimp at hc hs
    linear_combination a ^ 3 * hs - hc
  have hD (c : ℂ) (hc : c ^ 3 = 1) (x y : ℂ) : coeff (c * x, c ^ 2 * y) = coeff (x, y) := by
    have h2 : (c ^ 2) ^ 3 = 1 := by rw [← pow_mul, mul_comm, pow_mul, hc, one_pow]
    simp only [coeff, mul_pow, hc, h2, one_mul, Prod.mk.injEq, true_and]
    linear_combination x * y * hc
  rcases mul_eq_zero.mp he with h | h <;> replace h := sub_eq_zero.mp h
  · obtain ⟨c, hc, ha, hb⟩ := same_cubes h (show b ^ 3 = v ^ 3 by linear_combination hs - h) hm
    refine ⟨fun w => (c * w.1, c ^ 2 * w.2), fun w => w.1 ^ 3 - w.2 ^ 3, by fun_prop,
      by fun_prop, Prod.ext ha.symm hb.symm, fun w => hD c hc _ _, fun w => ?_,
      Or.inl fun w => ?_⟩
    · dsimp
      rw [mul_pow, mul_pow, ← pow_mul c, show 2 * 3 = 3 * 2 by decide, pow_mul, hc]
      ring
    · dsimp [coeff]; ring
  · obtain ⟨c, hc, ha, hb⟩ := same_cubes h (show b ^ 3 = u ^ 3 by linear_combination hs - h)
      (hm.trans (mul_comm u v))
    refine ⟨fun w => (c * w.2, c ^ 2 * w.1), fun w => w.1 + c * w.2, by fun_prop,
      by fun_prop, Prod.ext ha.symm hb.symm, fun w => ?_, fun w => ?_, Or.inr fun w hw => ?_⟩
    · rw [hD c hc]; simp only [coeff, add_comm, mul_comm]
    · dsimp; linear_combination w.1 * hc
    · dsimp [coeff] at hw ⊢
      rcases mul_eq_zero.mp hw with hw | hw <;> simp [hw, mul_pow, hc]

/-! ## Lifts on the complement of a round circle -/

private def outside : Set (ℂ × ℝ) := {p | p.2 = 0 → ‖p.1‖ ≠ 1}

-- Thicken each half of the complement to an open star-shaped set.
private lemma half_lift (f : ℂ × ℝ → ℂ × ℂ) (hf : Continuous f) (hreg : MapsTo f outside regular)
    (e : ℂ × ℂ) (he : coeff e = f 0) (a : ℝ) (ha : a ^ 2 = 1) :
    ∃ g : ℂ × ℝ → ℂ × ℂ, g 0 = e ∧ ContinuousOn g (outside ∩ {p | 0 ≤ a * p.2}) ∧
      EqOn (coeff ∘ g) f (outside ∩ {p | 0 ≤ a * p.2}) := by
  let U : Set (ℂ × ℝ) := {p | 0 < |‖p.1‖ - 1| + a * p.2}
  have h0 : (0 : ℂ × ℝ) ∈ U := by simp [U]
  have hopen : IsOpen U := isOpen_lt continuous_const (by fun_prop)
  have hstar : StarConvex ℝ ((0 : ℂ), a) U := by
    intro p hp b c hb hc hbc
    change 0 < |‖p.1‖ - 1| + a * p.2 at hp
    simp only [U, mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, smul_zero, zero_add, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg hc, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    rcases hc.eq_or_lt with h | h
    · subst c
      simp at hbc
      simp [hbc, ← sq, ha]
    have hmul := mul_pos h hp
    have habs : c * |‖p.1‖ - 1| ≤ |c * ‖p.1‖ - 1| + b := by
      rw [← abs_of_nonneg hc, ← abs_mul]
      rw [abs_of_nonneg hc]
      apply abs_le.mpr
      constructor <;> linarith [le_abs_self (c * ‖p.1‖ - 1), neg_le_abs (c * ‖p.1‖ - 1)]
    linarith [congrArg (b * ·) ha]
  have hsub : U ⊆ outside := by
    intro p hp hz heq
    simp [U, hz, heq] at hp
  have hhalf : outside ∩ {p | 0 ≤ a * p.2} ⊆ U := by
    rintro p ⟨hp, (hn : 0 ≤ a * p.2)⟩
    rcases hn.eq_or_lt with h | h
    · have hz := (mul_eq_zero.mp h.symm).resolve_left (by intro he; simp [he] at ha)
      exact add_pos_of_pos_of_nonneg (abs_pos.mpr (sub_ne_zero.mpr (hp hz))) hn
    exact add_pos_of_nonneg_of_pos (abs_nonneg _) h
  have := hstar.contractibleSpace ⟨0, h0⟩
  have := hopen.locallyPathConnectedSpace
  obtain ⟨G, ⟨hG0, hG⟩, -⟩ := coeff_cover.existsUnique_continuousMap_lifts
    ⟨fun p : U => f p, hf.comp continuous_subtype_val⟩ (a₀ := ⟨0, h0⟩) (e₀ := e) he
    (fun p => hreg (hsub p.property))
  let g := Function.extend (Subtype.val : U → ℂ × ℝ) G (fun _ => e)
  have hg (p : U) : g p = G p := Subtype.val_injective.extend_apply _ _ _
  have hc : ContinuousOn g U := continuousOn_iff_continuous_domRestrict.mpr
    (G.continuous.congr fun p => (hg p).symm)
  refine ⟨g, (hg ⟨0, h0⟩).trans hG0, hc.mono hhalf, fun p hp => ?_⟩
  exact (congrArg coeff (hg ⟨p, hhalf hp⟩)).trans (congrFun hG ⟨p, hhalf hp⟩)

private lemma lift_eq {s : Set (ℂ × ℝ)} (hs : IsPreconnected s)
    {g g' : ℂ × ℝ → ℂ × ℂ} (hg : ContinuousOn g s) (hg' : ContinuousOn g' s)
    (hr : MapsTo (coeff ∘ g) s regular) (he : EqOn (coeff ∘ g) (coeff ∘ g') s)
    {p : ℂ × ℝ} (hp : p ∈ s) (hp' : g p = g' p) : EqOn g g' s := by
  have := isPreconnected_iff_preconnectedSpace.mp hs
  let G : s → coeff ⁻¹' regular := fun q => ⟨g q, hr q.property⟩
  let G' : s → coeff ⁻¹' regular := fun q =>
    ⟨g' q, show (coeff ∘ g') q ∈ regular from he q.property ▸ hr q.property⟩
  have hc : Continuous G := (continuousOn_iff_continuous_domRestrict.mp hg).subtype_mk _
  have hc' : Continuous G' := (continuousOn_iff_continuous_domRestrict.mp hg').subtype_mk _
  have H := (coeff_cover.isCoveringMap_restrictPreimage regular).eq_of_comp_eq hc hc'
    (funext fun q => Subtype.ext (he q.property)) ⟨p, hp⟩ (Subtype.ext hp')
  exact fun q hq => congrArg Subtype.val (congrFun H ⟨q, hq⟩)

private def annulus (s : Set ℝ) : Set (ℂ × ℝ) := {p | p.2 = 0 ∧ ‖p.1‖ ∈ s}

private lemma annulus_preconnected (s : Set ℝ) (hs : IsPreconnected s) (hn : ∀ r ∈ s, 0 ≤ r) :
    IsPreconnected (annulus s) := by
  let polar : ℝ × ℝ → ℂ × ℝ := fun p => (circleMap 0 p.1 p.2, 0)
  have him : annulus s = polar '' (s ×ˢ univ) := by
    ext p
    constructor
    · rintro ⟨hz, hr⟩
      exact ⟨(‖p.1‖, p.1.arg), ⟨hr, mem_univ _⟩, Prod.ext (circleMap_zero_norm_arg _) hz.symm⟩
    · rintro ⟨⟨r, t⟩, ⟨hr, -⟩, rfl⟩
      exact ⟨rfl, by simpa [polar, norm_circleMap_zero, abs_of_nonneg (hn r hr)] using hr⟩
  rw [him]
  exact (hs.prod isPreconnected_univ).image polar (by unfold polar circleMap; fun_prop)

private lemma round_obstruction (f : ℂ × ℝ → ℂ × ℂ) (hf : Continuous f)
    (hreg : MapsTo f outside regular) :
    ∃ r : ℂ × ℝ → ℂ, ContinuousOn r outside ∧
      ((∀ p ∈ outside, r p ^ 2 = (f p).1 ^ 2 - 4 * (f p).2 ^ 3) ∨
       (∀ p ∈ outside, (f p).2 = 0 → r p ^ 3 = (f p).1)) := by
  obtain ⟨e, he⟩ := coeff_surjective (f 0)
  obtain ⟨g, hg0, hg, hgf⟩ := half_lift f hf hreg e he 1 (by norm_num)
  obtain ⟨k, hk0, hk, hkf⟩ := half_lift f hf hreg e he (-1) (by norm_num)
  simp only [one_mul, neg_one_mul, neg_nonneg] at hg hgf hk hkf
  let A := annulus (Ico 0 1)
  let B := annulus (Ioi 1)
  have hA : IsPreconnected A := annulus_preconnected _ isPreconnected_Ico (fun _ h => h.1)
  have hB : IsPreconnected B := annulus_preconnected _ isPreconnected_Ioi
    (fun _ h => zero_le_one.trans (le_of_lt h))
  have hU : A ∪ B ⊆ outside ∩ {p | 0 ≤ p.2} := by
    rintro p (⟨hz, -, hr⟩ | ⟨hz, hr⟩)
    · exact ⟨fun _ => hr.ne, hz.ge⟩
    · exact ⟨fun _ => (ne_of_gt hr), hz.ge⟩
  have hL : A ∪ B ⊆ outside ∩ {p | p.2 ≤ 0} := by
    intro p hp
    exact ⟨(hU hp).1, (hp.elim And.left And.left).le⟩
  have hkc := hk.mono hL
  have hgc := hg.mono hU
  have heq : EqOn (coeff ∘ k) (coeff ∘ g) (A ∪ B) := (hkf.mono hL).trans (hgf.mono hU).symm
  have hr : MapsTo (coeff ∘ k) (A ∪ B) regular := fun p hp => by
    rw [hkf (hL hp)]; exact hreg (hL hp).1
  have h0 : (0 : ℂ × ℝ) ∈ A := by simp [A, annulus]
  have hinner := lift_eq hA (hkc.mono subset_union_left) (hgc.mono subset_union_left)
    (hr.mono_left subset_union_left) (heq.mono subset_union_left) h0 (hk0.trans hg0.symm)
  have h2 : ((2 : ℂ), (0 : ℝ)) ∈ B := by norm_num [B, annulus]
  obtain ⟨D, t, hD, ht, hbase, hd, hinv, htest⟩ := sheet_change _ _ (heq (.inr h2))
  have houter : EqOn k (D ∘ g) B := lift_eq hB (hkc.mono subset_union_right)
    ((hD.comp_continuousOn hgc).mono subset_union_right) (hr.mono_left subset_union_right)
    (fun p hp => (heq (.inr hp)).trans (hd (g p)).symm) h2 hbase.symm
  let G := fun p : ℂ × ℝ => if 0 ≤ p.2 then g p else k p
  have hG (p) (hp : p ∈ outside) : coeff (G p) = f p := by
    unfold G
    split
    · exact hgf ⟨hp, by assumption⟩
    · exact hkf ⟨hp, le_of_not_ge (by assumption)⟩
  refine ⟨t ∘ G, continuousOn_iff_continuous_domRestrict.mpr ?_, ?_⟩
  · change Continuous (fun p : outside => t (if 0 ≤ p.val.2 then g p else k p))
    simp only [apply_ite t]
    apply continuous_if_le continuous_const (continuous_snd.comp continuous_subtype_val)
    · exact (ht.comp_continuousOn hg).comp continuous_subtype_val.continuousOn
        (fun p hp => ⟨p.property, hp⟩)
    · exact (ht.comp_continuousOn hk).comp continuous_subtype_val.continuousOn
        (fun p hp => ⟨p.property, hp⟩)
    · intro p hz
      rcases lt_or_gt_of_ne (p.property hz.symm) with h | h
      · rw [hinner (show p.val ∈ A from ⟨hz.symm, norm_nonneg _, h⟩)]
      · rw [houter (show p.val ∈ B from ⟨hz.symm, h⟩), Function.comp_apply, hinv]
  · rcases htest with h | h
    · exact Or.inl fun p hp => by rw [← hG p hp]; exact h _
    · exact Or.inr fun p hp => by rw [← hG p hp]; exact h _

/-! ## A smooth trefoil and its complement -/

private def space (p : ℂ × ℝ) : R3 := !₂[p.1.re, p.1.im, p.2]

private def coords (p : R3) : ℂ × ℝ := (Complex.equivRealProdCLM.symm (p 0, p 1), p 2)

private lemma coords_space (p : ℂ × ℝ) : coords (space p) = p := rfl

private lemma space_coords (p : R3) : space (coords p) = p := by
  ext i
  fin_cases i <;> rfl

private lemma space_smooth : ContDiff ℝ (⊤ : ℕ∞) space := by
  apply (contDiff_piLp 2).2
  intro i
  fin_cases i
  · exact Complex.reCLM.contDiff.comp contDiff_fst
  · exact Complex.imCLM.contDiff.comp contDiff_fst
  · exact contDiff_snd

private lemma coords_smooth : ContDiff ℝ (⊤ : ℕ∞) coords := by
  have h (i : Fin 3) : ContDiff ℝ (⊤ : ℕ∞) (fun p : R3 => p i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  exact (Complex.equivRealProdCLM.symm.contDiff.comp ((h 0).prodMk (h 1))).prodMk (h 2)

private def tube (x y : ℂ) : ℂ × ℝ := (((2 + x.re : ℝ) : ℂ) * y, x.im)

private def radial (p : ℂ × ℝ) : ℂ := Complex.equivRealProdCLM.symm (‖p.1‖ - 2, p.2)

private lemma tube_norm {x y : ℂ} (hx : ‖x‖ ≤ 2) (hy : ‖y‖ = 1) :
    ‖(tube x y).1‖ = 2 + x.re := by
  change ‖((2 + x.re : ℝ) : ℂ) * y‖ = _
  rw [norm_mul, hy, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
  linarith [neg_le_abs x.re, Complex.abs_re_le_norm x]

private lemma radial_tube {x y : ℂ} (hx : ‖x‖ ≤ 2) (hy : ‖y‖ = 1) :
    radial (tube x y) = x := by
  unfold radial
  rw [tube_norm hx hy, add_sub_cancel_left]
  rfl

-- The angular coordinate is cut off near the axis and outside the tube of radius two.
private def angular (p : ℂ × ℝ) : ℂ :=
  p.1 / (max ‖p.1‖ 1 : ℝ) * (min 1 (max 0 (2 - ‖radial p‖)) : ℝ)

private def family (p : ℂ × ℝ) : ℂ × ℂ := (2 * radial p, angular p)

private lemma family_continuous : Continuous family := by
  have h : Continuous radial := Complex.equivRealProdCLM.symm.continuous.comp
    ((continuous_fst.norm.sub continuous_const).prodMk continuous_snd)
  have hn (p : ℂ × ℝ) : (↑(max ‖p.1‖ 1) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by positivity)
  unfold family angular
  fun_prop

private lemma angular_norm (p : ℂ × ℝ) : ‖angular p‖ ≤ 1 := by
  rw [angular, norm_mul, norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
  exact (mul_le_of_le_one_left (by positivity)
    ((div_le_one (by positivity)).mpr (le_max_left _ _))).trans (min_le_left _ _)

private lemma angular_inner (p : ℂ × ℝ) (h : ‖radial p‖ ≤ 1) :
    1 ≤ ‖p.1‖ ∧ angular p = p.1 / (‖p.1‖ : ℂ) ∧ ‖angular p‖ = 1 := by
  have hl : 1 ≤ ‖p.1‖ := by
    have hr : |‖p.1‖ - 2| ≤ 1 := (Complex.abs_re_le_norm (radial p)).trans h
    linarith [neg_le_abs (‖p.1‖ - 2)]
  have he : angular p = p.1 / (‖p.1‖ : ℂ) := by
    have ht : 1 ≤ max 0 (2 - ‖radial p‖) := le_trans (by linarith) (le_max_right _ _)
    simp [angular, max_eq_left hl, min_eq_left ht]
  refine ⟨hl, he, ?_⟩
  rw [he, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
    div_self (by linarith)]

private lemma family_tube {x y : ℂ} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ = 1) :
    family (tube x y) = (2 * x, y) := by
  have hx' : ‖x‖ ≤ 2 := by linarith
  have hr := radial_tube hx' hy
  obtain ⟨hl, he, -⟩ := angular_inner (tube x y) (hr.symm ▸ hx)
  rw [tube_norm hx' hy] at he hl
  unfold family
  rw [hr, he]
  exact Prod.ext rfl (mul_div_cancel_left₀ y (by exact_mod_cast (show 2 + x.re ≠ 0 by linarith)))

private def trefoilCurve (t : ℝ) :=
  tube (circleMap 0 1 t ^ 3) (circleMap 0 1 t ^ 2)

private lemma family_trefoil (t : ℝ) :
    family (trefoilCurve t) = (2 * circleMap 0 1 t ^ 3, circleMap 0 1 t ^ 2) :=
  family_tube (by simp) (by simp)

private lemma family_regular_iff (p : ℂ × ℝ) :
    family p ∈ regular ↔ p ∉ range trefoilCurve := by
  constructor
  · rintro hp ⟨t, rfl⟩
    rw [family_trefoil] at hp
    apply hp
    dsimp; ring
  intro hp he
  change (2 * radial p) ^ 2 = 4 * angular p ^ 3 at he
  have hxy : radial p ^ 2 = angular p ^ 3 := by linear_combination he / 4
  have hr : ‖radial p‖ ≤ 1 := by
    have h := congrArg norm hxy
    rw [norm_pow, norm_pow] at h
    nlinarith [pow_le_one₀ (norm_nonneg _) (angular_norm p) (n := 3)]
  obtain ⟨hl, heq, hn⟩ := angular_inner p hr
  have hy : angular p ≠ 0 := norm_ne_zero_iff.mp (hn ▸ one_ne_zero)
  let u := radial p / angular p
  have hu : u ^ 2 = angular p := by
    unfold u
    rw [div_pow, hxy, div_eq_iff (pow_ne_zero _ hy)]; ring
  have hu' : u ^ 3 = radial p := by rw [pow_succ, hu]; exact mul_div_cancel₀ _ hy
  have hu1 : ‖u‖ = 1 := by
    have h := congrArg norm hu
    rw [norm_pow, hn] at h
    nlinarith [norm_nonneg u]
  have huarg : circleMap 0 1 u.arg = u := by simpa [hu1] using circleMap_zero_norm_arg u
  apply hp
  refine ⟨u.arg, ?_⟩
  rw [trefoilCurve, huarg, hu, hu', heq]
  apply Prod.ext
  · change ((2 + (‖p.1‖ - 2) : ℝ) : ℂ) * (p.1 / (‖p.1‖ : ℂ)) = p.1
    rw [add_sub_cancel, mul_div_cancel₀ _ (by exact_mod_cast (show ‖p.1‖ ≠ 0 by linarith))]
  · rfl

private lemma trefoil_smooth : ContDiff ℝ (⊤ : ℕ∞) (space ∘ trefoilCurve) := by
  apply space_smooth.comp
  have hc : ContDiff ℝ (⊤ : ℕ∞) (circleMap 0 1) := by
    simp only [funext (circleMap_zero 1), Complex.ofReal_one, one_mul]
    exact (Complex.ofRealCLM.contDiff.mul (contDiff_const (c := Complex.I))).cexp
  exact ((Complex.ofRealCLM.contDiff.comp
    (contDiff_const.add (Complex.reCLM.contDiff.comp (hc.pow 3)))).mul (hc.pow 2)).prodMk
      (Complex.imCLM.contDiff.comp (hc.pow 3))

private lemma trefoil_immersion (t : ℝ) : deriv (space ∘ trefoilCurve) t ≠ 0 := by
  have hn : (trefoilCurve t).1 ≠ 0 := by
    have hr : ‖radial (trefoilCurve t)‖ ≤ 1 := by
      rw [trefoilCurve, radial_tube (by norm_num) (by simp)]
      simp
    exact norm_ne_zero_iff.mp (ne_of_gt (zero_lt_one.trans_le (angular_inner _ hr).1))
  have hd : DifferentiableAt ℝ radial (trefoilCurve t) := by
    apply Complex.equivRealProdCLM.symm.differentiableAt.comp
    exact ((differentiableAt_fst.norm ℝ hn).sub_const _).prodMk differentiableAt_snd
  have he : (radial ∘ coords) ∘ (space ∘ trefoilCurve) =
      fun s : ℝ => Complex.exp (s * Complex.I) ^ 3 := by
    funext s
    simp only [Function.comp_apply, coords_space, trefoilCurve]
    rw [radial_tube (by norm_num) (by simp), circleMap_zero, Complex.ofReal_one, one_mul]
  intro hz
  have h := fderiv_comp_deriv t (f := space ∘ trefoilCurve) (l := radial ∘ coords)
    (hd.comp (space (trefoilCurve t)) (f := coords) (coords_smooth.differentiable (by simp) _))
    (trefoil_smooth.differentiable (by simp) t)
  rw [hz, map_zero, he, (((hasDerivAt_id' t).ofReal_comp.mul_const Complex.I).cexp.fun_pow 3).deriv]
    at h
  simp [Complex.exp_ne_zero, Complex.I_ne_zero] at h

private def trefoil : Knot where
  curve := space ∘ trefoilCurve
  smooth := trefoil_smooth
  periodic t := by simp only [Function.comp_apply, trefoilCurve, periodic_circleMap 0 1 t]
  injOn := by
    intro s hs t ht h
    have he := congrArg (family ∘ coords) h
    simp only [Function.comp_apply, coords_space, family_trefoil, Prod.mk.injEq] at he
    have hc : circleMap 0 1 s ^ 3 = circleMap 0 1 t ^ 3 := mul_left_cancel₀ (by norm_num) he.1
    rw [pow_succ, pow_succ _ 2, he.2] at hc
    exact injOn_circleMap_of_abs_sub_le' (c := 0) (R := 1) one_ne_zero (by simp) hs ht
      (mul_left_cancel₀ (pow_ne_zero 2 (circleMap_ne_center one_ne_zero)) hc)
  immersion := trefoil_immersion

/-! ## The two test loops -/

private lemma winding_divisible (n m : ℕ) (hn : n ≠ 0) (C : ℂ) (hC : C ≠ 0)
    (r : ℝ → ℂ) (hr : Continuous r) (hp : r (2 * Real.pi) = r 0)
    (hpow : ∀ t, r t ^ n = C * circleMap 0 1 t ^ m) : (n : ℤ) ∣ m := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have h0 : r 0 ^ n = C := by simpa [circleMap] using hpow 0
  have hne (t) : r t ≠ 0 := by
    intro h
    have h' := hpow t
    rw [h, zero_pow hn] at h'
    exact mul_ne_zero hC (pow_ne_zero _ (circleMap_ne_center one_ne_zero)) h'.symm
  let root := fun t : ℝ => r 0 * circleMap 0 1 (m * t / n)
  have hrn (t : ℝ) : root t ≠ 0 := mul_ne_zero (hne 0) (circleMap_ne_center one_ne_zero)
  have he : (fun t => (⟨r t, hne t⟩ : {z : ℂ // z ≠ 0})) =
      (fun t => (⟨root t, hrn t⟩ : {z : ℂ // z ≠ 0})) := by
    refine (isCoveringMap_npow n (by exact_mod_cast hn : (n : ℂ) ≠ 0)).eq_of_comp_eq
      (hr.subtype_mk _) (by unfold root circleMap; fun_prop) ?_ 0 (Subtype.ext ?_)
    · funext t
      apply Subtype.ext
      change r t ^ n = root t ^ n
      unfold root
      rw [hpow, mul_pow, h0, circleMap_zero_pow, circleMap_zero_pow,
        one_pow, one_pow, mul_div_cancel₀ _ hn']
    · simp [root, circleMap]
  have hend : r 0 = root (2 * Real.pi) := hp.symm.trans (congrArg Subtype.val (congrFun he _))
  have heq : circleMap 0 1 (m * (2 * Real.pi) / n) = circleMap 0 1 0 := by
    apply mul_left_cancel₀ (hne 0)
    exact hend.symm.trans (by simp [circleMap])
  obtain ⟨k, hk⟩ := (circleMap_eq_circleMap_iff 0 one_ne_zero).mp heq
  have hk' : (m : ℝ) * (2 * Real.pi) / n = k * (2 * Real.pi) := by
    simpa using congrArg Complex.im hk
  have hm : (m : ℝ) = n * (k : ℝ) := by
    apply mul_right_cancel₀ (show 2 * Real.pi ≠ 0 by positivity)
    rw [(div_eq_iff hn').mp hk']; ring
  exact ⟨k, by exact_mod_cast hm⟩

private lemma family_outer (u : ℂ) (hu : ‖u‖ = 1) :
    family (tube (2 * u) 1) = (4 * u, 0) := by
  have hx : ‖2 * u‖ = 2 := by rw [norm_mul, hu, mul_one, Complex.norm_two]
  have hr := radial_tube hx.le (norm_one (α := ℂ))
  unfold family angular
  rw [hr, hx]
  simp
  ring

private lemma trefoil_obstruction (r : ℂ × ℝ → ℂ)
    (hr : ContinuousOn r (family ⁻¹' regular))
    (ht : (∀ p, family p ∈ regular → r p ^ 2 = (family p).1 ^ 2 - 4 * (family p).2 ^ 3) ∨
      (∀ p, family p ∈ regular → (family p).2 = 0 → r p ^ 3 = (family p).1)) : False := by
  have hp : circleMap 0 1 (2 * Real.pi) = circleMap 0 1 0 := by
    simpa only [zero_add] using periodic_circleMap 0 1 0
  rcases ht with h | h
  · let γ := fun t => tube 0 (circleMap 0 1 t)
    have he (t) : family (γ t) = (0, circleMap 0 1 t) := by
      simpa [γ] using family_tube (x := 0) (y := circleMap 0 1 t) (by simp) (by simp)
    have hγ (t) : family (γ t) ∈ regular := by
      rw [he]
      simp [regular, circleMap_ne_center one_ne_zero]
    have hd := winding_divisible 2 3 (by decide) (-4) (by norm_num) (r ∘ γ)
      (hr.comp_continuous (by unfold γ tube circleMap; fun_prop) hγ)
      (by simp only [γ, Function.comp_apply, hp]) (fun t => by
        rw [Function.comp_apply, h _ (hγ t), he]; simp)
    exact (by decide : ¬(2 : ℤ) ∣ 3) hd
  · let γ := fun t => tube (2 * circleMap 0 1 t) 1
    have he (t) : family (γ t) = (4 * circleMap 0 1 t, 0) := family_outer _ (by simp)
    have hγ (t) : family (γ t) ∈ regular := by
      rw [he]
      simp [regular, circleMap_ne_center one_ne_zero]
    have hd := winding_divisible 3 1 (by decide) 4 (by norm_num) (r ∘ γ)
      (hr.comp_continuous (by unfold γ tube circleMap; fun_prop) hγ)
      (by simp only [γ, Function.comp_apply, hp]) (fun t => by
        rw [Function.comp_apply, h _ (hγ t) (by rw [he]), he, pow_one])
    exact (by decide : ¬(3 : ℤ) ∣ 1) hd

open MathlibExt.Topology.LinkingWanted.KnotTheory

private lemma round_param (t : ℝ) : unlink.K.curve t = space (circleMap 0 1 t, 0) := by
  rw [show unlink.K.curve t = !₂[Real.cos t, Real.sin t, 0] from
    congrArg Prod.fst (unlink_curves t)]
  simp [space, circleMap_zero_re, circleMap_zero_im]

private lemma round_complement (p : ℂ × ℝ) : p ∈ outside ↔ space p ∉ range unlink.K.curve := by
  constructor
  · rintro h ⟨t, ht⟩
    rw [round_param] at ht
    have hp := congrArg coords ht
    rw [coords_space, coords_space] at hp
    rw [← hp] at h
    exact h rfl (by simp)
  · intro h hz hr
    apply h
    refine ⟨p.1.arg, ?_⟩
    rw [round_param, ← hr, circleMap_zero_norm_arg, ← hz]

private lemma round_not_isotopic_trefoil : ¬ unlink.K.Isotopic trefoil := by
  rintro ⟨Φ, σ, h⟩
  let F := coords ∘ Φ.H 1 ∘ space
  let G := coords ∘ Φ.Hinv 1 ∘ space
  have hF : Continuous F := coords_smooth.continuous.comp
    (Φ.smooth.continuous.comp (continuous_const.prodMk space_smooth.continuous))
  have hG : Continuous G := coords_smooth.continuous.comp
    (Φ.smooth_inv.continuous.comp (continuous_const.prodMk space_smooth.continuous))
  have hFG (p) : F (G p) = p := by simp only [F, G, Function.comp_apply, space_coords,
    Φ.inv_right, coords_space]
  have hmap (p) : p ∈ outside ↔ family (F p) ∈ regular := by
    rw [round_complement, family_regular_iff]
    apply not_congr
    constructor
    · rintro ⟨t, ht⟩
      refine ⟨σ.f t, ?_⟩
      change trefoilCurve (σ.f t) = coords (Φ.H 1 (space p))
      rw [← ht, h]
      rfl
    · rintro ⟨t, ht⟩
      refine ⟨σ.finv t, (Function.LeftInverse.injective (Φ.inv_left 1)) ?_⟩
      rw [h, σ.right_inv]
      change space (trefoilCurve t) = _
      rw [ht]
      exact space_coords _
  have hback (p) (hp : family p ∈ regular) : G p ∈ outside := (hmap _).mpr (by rwa [hFG])
  obtain ⟨r, hr, ht⟩ := round_obstruction (family ∘ F) (family_continuous.comp hF)
    (fun p hp => (hmap p).mp hp)
  apply trefoil_obstruction (r ∘ G) (hr.comp hG.continuousOn (fun p hp => hback p hp))
  rcases ht with ht | ht
  · exact Or.inl fun p hp => by simpa only [Function.comp_apply, hFG] using ht _ (hback p hp)
  · exact Or.inr fun p hp => by simpa only [Function.comp_apply, hFG] using ht _ (hback p hp)

/-- **Existence of non-isotopic knots.** There are two oriented smooth knots $K_1$ and $K_2$ in
$\mathbb{R}^3$ that are not ambient-isotopic.

Source: Classical; see https://en.wikipedia.org/wiki/Knot_invariant. Via
leanprover/lean-eval@38361be, problem `exists_nonisotopic_knots`. -/
public theorem exists_nonisotopic_knots : ∃ K₁ K₂ : Knot, ¬ K₁.Isotopic K₂ :=
  ⟨unlink.K, trefoil, round_not_isotopic_trefoil⟩

end

end MathlibExt.Topology.NonIsotopicKnotsWanted.KnotTheory
