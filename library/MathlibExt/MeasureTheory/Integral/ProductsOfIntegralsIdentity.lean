/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Set.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Order.Interval.Set.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# An integral identity for products of integrals

The difference `(∫ f g)(∫ z h) - (∫ f h)(∫ g z)` of products of integrals over `[a, b]` is the
integral over the triangle `{s < t}` of `(f(s) z(t) - f(t) z(s)) (g(s) h(t) - g(t) h(s))`. The
integrand is symmetric under swapping `s` and `t`, its integral over the square is twice the
difference, and the diagonal is null.
-/

@[expose] public section

namespace MathlibExt.Economics.IntegralIdentityWanted

open MeasureTheory Set

/- The diagonal of the plane is null. -/
private theorem volume_diagonal : (volume : Measure (ℝ × ℝ)) {p | p.1 = p.2} = 0 := by
  rw [Measure.volume_eq_prod]
  change (volume.prod volume) (diagonal ℝ) = 0
  rw [Measure.prod_apply (measurableSet_diagonal (α := ℝ))]
  have : ∀ x : ℝ, Prod.mk x ⁻¹' diagonal ℝ = {x} := fun x => by
    ext y
    simp [diagonal, eq_comm]
  simp [this]

/- Over a square, the integral of `F(s) G(t)` is the product of the integrals. -/
private theorem setIntegral_square_mul {S : Set ℝ} {F G : ℝ → ℝ} (hF : IntegrableOn F S)
    (hG : IntegrableOn G S) :
    IntegrableOn (fun p : ℝ × ℝ => F p.1 * G p.2) (S ×ˢ S) ∧
      ∫ p in S ×ˢ S, F p.1 * G p.2 = (∫ x in S, F x) * ∫ x in S, G x := by
  refine ⟨?_, ?_⟩
  · rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact Integrable.mul_prod (μ := volume.restrict S) (ν := volume.restrict S) hF hG
  · rw [Measure.volume_eq_prod]
    exact setIntegral_prod_mul F G S S

-- The integrability of `f`, `g`, `h` and `z` is not used by the proof; it is kept because the
-- source assumes it.
/--
**A difference of products of integrals equals an integral over the ordered triangle.** Let `f`,
`g`, `h` and `z` be real-valued Lebesgue integrable functions on `[a, b]` such that the products
`fg`, `zh`, `fh` and `gz` are integrable. Then the product of the integrals of `fg` and `zh` minus
the product of the integrals of `fh` and `gz` equals the double integral over
`{(s, t) ∈ [a, b]² : s < t}` of `(f(s) z(t) - f(t) z(s)) (g(s) h(t) - g(t) h(s))`. The double
integral is against product Lebesgue measure (`volume` on `ℝ × ℝ`, definitionally the product of
`volume` with itself). No ordering on `a` and `b` is assumed; all integrals are set integrals over
`Set.Icc a b`.

This formulation explicitly assumes Lebesgue integrability of `fg`, `zh`, `fh` and `gz`.

Source: H. Chade, "Matching with noise and the acceptance curse", Journal of Economic Theory
129(1):81–113, 2006, https://doi.org/10.1016/j.jet.2005.01.008 (version read: the typeset journal
article): Section 3.2, Lemma 1 (p. 92), and its proof in the Appendix.
-/
theorem integral_identity_products_of_integrals
    (a b : ℝ) (f g h z : ℝ → ℝ)
    (_hf : MeasureTheory.IntegrableOn f (Set.Icc a b) MeasureTheory.volume)
    (_hg : MeasureTheory.IntegrableOn g (Set.Icc a b) MeasureTheory.volume)
    (_hh : MeasureTheory.IntegrableOn h (Set.Icc a b) MeasureTheory.volume)
    (_hz : MeasureTheory.IntegrableOn z (Set.Icc a b) MeasureTheory.volume)
    (hfg : MeasureTheory.IntegrableOn (fun x => f x * g x) (Set.Icc a b)
      MeasureTheory.volume)
    (hzh : MeasureTheory.IntegrableOn (fun x => z x * h x) (Set.Icc a b)
      MeasureTheory.volume)
    (hfh : MeasureTheory.IntegrableOn (fun x => f x * h x) (Set.Icc a b)
      MeasureTheory.volume)
    (hgz : MeasureTheory.IntegrableOn (fun x => g x * z x) (Set.Icc a b)
      MeasureTheory.volume) :
    (∫ x in Set.Icc a b, f x * g x ∂MeasureTheory.volume) *
        (∫ x in Set.Icc a b, z x * h x ∂MeasureTheory.volume)
      - (∫ x in Set.Icc a b, f x * h x ∂MeasureTheory.volume) *
        (∫ x in Set.Icc a b, g x * z x ∂MeasureTheory.volume)
      = ∫ p in {p : ℝ × ℝ | p ∈ Set.Icc a b ×ˢ Set.Icc a b ∧ p.1 < p.2},
        (f p.1 * z p.2 - f p.2 * z p.1) * (g p.1 * h p.2 - g p.2 * h p.1)
        ∂MeasureTheory.volume := by
  set S := Set.Icc a b with hS
  set Φ : ℝ × ℝ → ℝ := fun p => (f p.1 * z p.2 - f p.2 * z p.1) * (g p.1 * h p.2 - g p.2 * h p.1)
    with hΦ
  have hzg' : IntegrableOn (fun x => z x * g x) S :=
    hgz.congr_fun (fun x _ => mul_comm _ _) measurableSet_Icc
  have i1 : IntegrableOn (fun p : ℝ × ℝ => f p.1 * g p.1 * (z p.2 * h p.2)) (S ×ˢ S) :=
    (setIntegral_square_mul hfg hzh).1
  have i2 : IntegrableOn (fun p : ℝ × ℝ => f p.1 * h p.1 * (z p.2 * g p.2)) (S ×ˢ S) :=
    (setIntegral_square_mul hfh hzg').1
  have i3 : IntegrableOn (fun p : ℝ × ℝ => g p.1 * z p.1 * (f p.2 * h p.2)) (S ×ˢ S) :=
    (setIntegral_square_mul hgz hfh).1
  have i4 : IntegrableOn (fun p : ℝ × ℝ => z p.1 * h p.1 * (f p.2 * g p.2)) (S ×ˢ S) :=
    (setIntegral_square_mul hzh hfg).1
  have e1 : ∫ p in S ×ˢ S, f p.1 * g p.1 * (z p.2 * h p.2) =
      (∫ x in S, f x * g x) * ∫ x in S, z x * h x := (setIntegral_square_mul hfg hzh).2
  have e2 : ∫ p in S ×ˢ S, f p.1 * h p.1 * (z p.2 * g p.2) =
      (∫ x in S, f x * h x) * ∫ x in S, z x * g x := (setIntegral_square_mul hfh hzg').2
  have e3 : ∫ p in S ×ˢ S, g p.1 * z p.1 * (f p.2 * h p.2) =
      (∫ x in S, g x * z x) * ∫ x in S, f x * h x := (setIntegral_square_mul hgz hfh).2
  have e4 : ∫ p in S ×ˢ S, z p.1 * h p.1 * (f p.2 * g p.2) =
      (∫ x in S, z x * h x) * ∫ x in S, f x * g x := (setIntegral_square_mul hzh hfg).2
  have hexp : ∀ p : ℝ × ℝ, Φ p = f p.1 * g p.1 * (z p.2 * h p.2) -
      f p.1 * h p.1 * (z p.2 * g p.2) - g p.1 * z p.1 * (f p.2 * h p.2) +
      z p.1 * h p.1 * (f p.2 * g p.2) := fun p => by
    simp only [hΦ]
    ring
  have i12 := i1.sub i2
  have i123 := i12.sub i3
  have hΦi : IntegrableOn Φ (S ×ˢ S) :=
    (i123.add i4).congr_fun (fun p _ => (hexp p).symm)
      (measurableSet_Icc.prod measurableSet_Icc)
  have hsq : ∫ p in S ×ˢ S, Φ p = 2 * ((∫ x in S, f x * g x) * (∫ x in S, z x * h x) -
      (∫ x in S, f x * h x) * ∫ x in S, g x * z x) := by
    have hzg : ∫ x in S, z x * g x = ∫ x in S, g x * z x := by
      congr 1
      funext x
      ring
    rw [integral_congr_ae (Filter.Eventually.of_forall hexp)]
    rw [integral_add (f := fun p : ℝ × ℝ => f p.1 * g p.1 * (z p.2 * h p.2) -
        f p.1 * h p.1 * (z p.2 * g p.2) - g p.1 * z p.1 * (f p.2 * h p.2))
        (g := fun p : ℝ × ℝ => z p.1 * h p.1 * (f p.2 * g p.2)) i123 i4,
      integral_sub (f := fun p : ℝ × ℝ => f p.1 * g p.1 * (z p.2 * h p.2) -
        f p.1 * h p.1 * (z p.2 * g p.2))
        (g := fun p : ℝ × ℝ => g p.1 * z p.1 * (f p.2 * h p.2)) i12 i3,
      integral_sub (f := fun p : ℝ × ℝ => f p.1 * g p.1 * (z p.2 * h p.2))
        (g := fun p : ℝ × ℝ => f p.1 * h p.1 * (z p.2 * g p.2)) i1 i2]
    rw [e1, e2, e3, e4, hzg]
    ring
  -- The square is, up to the null diagonal, the union of the two triangles.
  set T := {p : ℝ × ℝ | p ∈ S ×ˢ S ∧ p.1 < p.2} with hT
  set T' := {p : ℝ × ℝ | p ∈ S ×ˢ S ∧ p.2 < p.1} with hT'
  have hTm : MeasurableSet T :=
    (measurableSet_Icc.prod measurableSet_Icc).inter
      (measurableSet_lt measurable_fst measurable_snd)
  have hT'm : MeasurableSet T' :=
    (measurableSet_Icc.prod measurableSet_Icc).inter
      (measurableSet_lt measurable_snd measurable_fst)
  have hdisj : Disjoint T T' := Set.disjoint_left.2 fun p hp hp' => lt_asymm hp.2 hp'.2
  have hae : (S ×ˢ S : Set (ℝ × ℝ)) =ᵐ[volume] (T ∪ T' : Set (ℝ × ℝ)) := by
    refine (ae_eq_of_subset_of_measure_ge (fun p hp => ?_) ?_ ?_ ?_).symm
    · rcases hp with hp | hp
      · exact hp.1
      · exact hp.1
    · refine (measure_mono (t := (T ∪ T') ∪ {p : ℝ × ℝ | p.1 = p.2}) fun p hp => ?_).trans
        ((measure_union_le _ _).trans (by rw [volume_diagonal, add_zero]))
      rcases lt_trichotomy p.1 p.2 with h | h | h
      · exact Or.inl (Or.inl ⟨hp, h⟩)
      · exact Or.inr h
      · exact Or.inl (Or.inr ⟨hp, h⟩)
    · exact (hTm.union hT'm).nullMeasurableSet
    · rw [Measure.volume_eq_prod, Measure.prod_prod]
      simp only [hS, Real.volume_Icc]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  -- The integral over the lower triangle equals that over the upper one, by symmetry.
  have hswap : ∫ p in T', Φ p = ∫ p in T, Φ p := by
    have hpre : T' = Prod.swap ⁻¹' T := by
      ext p
      simp only [hT, hT', mem_preimage, mem_prod]
      change (_ ∧ _) ∧ _ ↔ (_ ∧ _) ∧ _
      tauto
    have hsym : ∀ p, Φ (Prod.swap p) = Φ p := fun p => by
      simp only [hΦ, Prod.fst_swap, Prod.snd_swap]
      ring
    rw [hpre, ← integral_congr_ae (Filter.Eventually.of_forall fun p => hsym p)]
    have := (Measure.measurePreserving_swap (μ := (volume : Measure ℝ))
      (ν := (volume : Measure ℝ))).setIntegral_preimage_emb
      MeasurableEquiv.prodComm.measurableEmbedding Φ T
    rw [Measure.volume_eq_prod]
    exact this
  have hsplit : ∫ p in S ×ˢ S, Φ p = (∫ p in T, Φ p) + ∫ p in T', Φ p := by
    rw [setIntegral_congr_set hae, setIntegral_union hdisj hT'm
      (hΦi.mono_set fun p hp => hp.1) (hΦi.mono_set fun p hp => hp.1)]
  have hfinal : ∫ p in T, Φ p = (∫ x in S, f x * g x) * (∫ x in S, z x * h x) -
      (∫ x in S, f x * h x) * ∫ x in S, g x * z x := by
    rw [hswap] at hsplit
    linarith [hsq, hsplit]
  simpa [hT, hS, hΦ] using hfinal.symm

end MathlibExt.Economics.IntegralIdentityWanted
