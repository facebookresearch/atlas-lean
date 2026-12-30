/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.PathSignature.Basic
public import MathlibExt.Analysis.PathSignature.TreeLike
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.UrysohnsLemma

/-!
# Trivial signatures and tree-like paths

For the forward direction, call `[a,b]` an excursion if the height takes its minimum at both
ends. Both the path and, by induction, every prefix signature coordinate agree at these ends.
The induction step splits an excursion at a minimum on `[a + δ, b - δ]`. This leaves two
shorter excursions and two end pieces of length at most `δ`. On the end pieces the constant
parts of the integrand cancel, so uniform continuity gives an error bounded by the oscillation
times the variation. The argument needs no variation bound on the height itself.

Conversely, let `S(t)` be the prefix signature. Integrating `f(S(t))` against any velocity
component gives a primitive determined by `S(t)` alone, first for linear combinations of
coordinates, then for all continuous tests by Stone-Weierstrass. For each component take the
supremum of these primitives over `|f| ≤ 1`, and add the suprema to get a height `H`.

To bound the increment over `[s,t]`, take the earliest time `r` when `S` hits `S([s,t])`,
say `S(r) = S(u)` with `u ∈ [s,t]`. Thus the tested primitives agree at `r` and `u`. A test
on the trajectory up to any `q < r` can be joined to a constant sign on `S([s,t])` using
a continuous cutoff. Passing to the limit bounds the distances from `X(u)` to `X(s)` and `X(t)`
by the corresponding height difference from `H(u)`. The triangle inequality finishes.
-/

open MeasureTheory Set Filter
open scoped Topology

namespace MathlibExt.Analysis.PathSignature.TreeLikeWanted

noncomputable section

private def prim (v : ℝ → ℝ) (t : ℝ) := ∫ x in (0 : ℝ)..t, v x

private abbrev Local (v : ℝ → ℝ) := ∀ a b, IntervalIntegrable v volume a b

private theorem continuous_prim {v : ℝ → ℝ} (hv : Local v) : Continuous (prim v) :=
  intervalIntegral.continuous_primitive hv 0

private theorem prim_sub {v : ℝ → ℝ} (hv : Local v) (a b : ℝ) :
    prim v b - prim v a = ∫ x in a..b, v x := by
  unfold prim
  rw [← intervalIntegral.integral_add_adjacent_intervals (hv 0 a) (hv a b)]
  ring

private theorem local_mul {f v : ℝ → ℝ} (hf : Continuous f) (hv : Local v) :
    Local (fun x => f x * v x) := fun a b => (hv a b).continuousOn_mul hf.continuousOn

private theorem prim_error {v f : ℝ → ℝ} (hv : Local v) (hf : Continuous f)
    {a b ε c : ℝ} (hab : a ≤ b) (he : ∀ x ∈ Icc a b, |f x - c| ≤ ε) :
    |prim (fun x => f x * v x) b - prim (fun x => f x * v x) a -
      c * (prim v b - prim v a)| ≤ ε * (prim (fun x => ‖v x‖) b - prim (fun x => ‖v x‖) a) := by
  rw [prim_sub (local_mul hf hv), prim_sub hv, prim_sub (fun a b => (hv a b).norm),
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub (local_mul hf hv a b) ((hv a b).const_mul c),
    ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_integral_norm hab).trans
    (intervalIntegral.integral_mono_on hab
      (((local_mul hf hv a b).sub ((hv a b).const_mul c)).norm)
      ((hv a b).norm.const_mul ε) fun x hx => ?_)
  rw [← sub_mul, norm_mul, Real.norm_eq_abs (f x - c)]
  exact mul_le_mul_of_nonneg_right (he x hx) (norm_nonneg _)

-- Two times represent the same vertex of the tree if the intervening height never dips
-- below their common height.
private def Exc (h : ℝ → ℝ) (T a b : ℝ) : Prop :=
  0 ≤ a ∧ a ≤ b ∧ b ≤ T ∧ h a = h b ∧ ∀ x ∈ Icc a b, h a ≤ h x

private theorem trim_left {h : ℝ → ℝ} {a p : ℝ} (hap : a ≤ p)
    (hc : ContinuousOn h (Icc a p)) {m : ℝ} (ha : h a ≤ m) (hp : m ≤ h p) :
    ∃ r ∈ Icc a p, h r = m ∧ ∀ x ∈ Icc r p, m ≤ h x := by
  obtain ⟨y, hy, hmy⟩ := intermediate_value_Icc hap hc (show m ∈ Icc (h a) (h p) from ⟨ha, hp⟩)
  have hk := isCompact_Icc.of_isClosed_subset
    (hc.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_singleton (x := m))) inter_subset_left
  obtain ⟨r, ⟨hr, hrm⟩, hmax⟩ := hk.exists_isGreatest ⟨y, hy, hmy⟩
  change h r = m at hrm
  refine ⟨r, hr, hrm, fun x hx => ?_⟩
  by_contra! hlt
  obtain ⟨z, hz, he⟩ := intermediate_value_Icc hx.2
    (hc.mono (Icc_subset_Icc (hr.1.trans hx.1) le_rfl))
    (show m ∈ Icc (h x) (h p) from ⟨hlt.le, hp⟩)
  have hzr := hmax (show z ∈ Icc a p ∩ h ⁻¹' {m} from
    ⟨⟨(hr.1.trans hx.1).trans hz.1, hz.2⟩, he⟩)
  have := le_antisymm hx.1 (hz.1.trans hzr)
  exact hlt.ne (this ▸ hrm)

private theorem trim_right {h : ℝ → ℝ} {q b : ℝ} (hqb : q ≤ b)
    (hc : ContinuousOn h (Icc q b)) {m : ℝ} (hb : h b ≤ m) (hq : m ≤ h q) :
    ∃ r ∈ Icc q b, h r = m ∧ ∀ x ∈ Icc q r, m ≤ h x := by
  obtain ⟨y, hy, hmy⟩ := intermediate_value_Icc' hqb hc (show m ∈ Icc (h b) (h q) from ⟨hb, hq⟩)
  have hk := isCompact_Icc.of_isClosed_subset
    (hc.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_singleton (x := m))) inter_subset_left
  obtain ⟨r, ⟨hr, hrm⟩, hmin⟩ := hk.exists_isLeast ⟨y, hy, hmy⟩
  change h r = m at hrm
  refine ⟨r, hr, hrm, fun x hx => ?_⟩
  by_contra! hlt
  obtain ⟨z, hz, he⟩ := intermediate_value_Icc' hx.1
    (hc.mono (Icc_subset_Icc le_rfl (hx.2.trans hr.2)))
    (show m ∈ Icc (h x) (h q) from ⟨hlt.le, hq⟩)
  have hrz := hmin (show z ∈ Icc q b ∩ h ⁻¹' {m} from
    ⟨⟨hz.1, hz.2.trans (hx.2.trans hr.2)⟩, he⟩)
  have := le_antisymm hx.2 (hrz.trans hz.2)
  exact hlt.ne (this.symm ▸ hrm)

private theorem split_exc {h : ℝ → ℝ} {T a b δ : ℝ} (hc : ContinuousOn h (Icc 0 T))
    (e : Exc h T a b) (hd : 0 ≤ δ) (hδ : 2 * δ ≤ b - a) :
    ∃ r c s, r - a ≤ δ ∧ b - s ≤ δ ∧ a + δ ≤ c ∧ c ≤ b - δ ∧
      a ≤ r ∧ s ≤ b ∧ Exc h T r c ∧ Exc h T c s := by
  obtain ⟨ha, hab, hb, he, hm⟩ := e
  have hp : a ≤ a + δ := by linarith
  have hq : b - δ ≤ b := by linarith
  have hpq : a + δ ≤ b - δ := by linarith
  obtain ⟨c, hcc, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hpq)
    (hc.mono (Icc_subset_Icc (ha.trans hp) (hq.trans hb)))
  have hmc := hm c ⟨hp.trans hcc.1, hcc.2.trans hq⟩
  obtain ⟨r, hr, her, hmr⟩ := trim_left hp
    (hc.mono (Icc_subset_Icc ha (hpq.trans (hq.trans hb)))) hmc (hmin (left_mem_Icc.mpr hpq))
  obtain ⟨s, hs, hes, hms⟩ := trim_right hq
    (hc.mono (Icc_subset_Icc ((ha.trans hp).trans hpq) hb)) (he ▸ hmc : h b ≤ h c)
    (hmin (right_mem_Icc.mpr hpq))
  refine ⟨r, c, s, by linarith [hr.2], by linarith [hs.1], hcc.1, hcc.2, hr.1, hs.2,
    ⟨ha.trans hr.1, hr.2.trans hcc.1, hcc.2.trans (hq.trans hb), her, ?_⟩,
    ⟨(ha.trans hp).trans hcc.1, hcc.2.trans hs.1, hs.2.trans hb, hes.symm, ?_⟩⟩
  · intro x hx
    rw [her]
    exact (le_total x (a + δ)).elim (fun l => hmr x ⟨hx.1, l⟩)
      (fun l => hmin ⟨l, hx.2.trans hcc.2⟩)
  · intro x hx
    exact (le_total x (b - δ)).elim (fun l => hmin ⟨hcc.1.trans hx.1, l⟩)
      (fun l => hms x ⟨l, hx.2⟩)

private theorem integral_exc {h f v : ℝ → ℝ} {T : ℝ} (hc : ContinuousOn h (Icc 0 T))
    (hf : Continuous f) (hv : Local v) (hfe : ∀ a b, Exc h T a b → f a = f b)
    (hve : ∀ a b, Exc h T a b → prim v a = prim v b) {a b : ℝ} (e : Exc h T a b) :
    prim (fun x => f x * v x) a = prim (fun x => f x * v x) b := by
  let G := prim (fun x => f x * v x)
  let V := prim (fun x => ‖v x‖)
  suffices hbound : ∀ ε : ℝ, 0 < ε → |G b - G a| ≤ ε * (V b - V a) by
    have hid : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_right nhdsWithin_le_nhds
    have := ge_of_tendsto (hid.mul_const (V b - V a))
      (mem_of_superset self_mem_nhdsWithin fun ε hε => hbound ε hε)
    exact (sub_eq_zero.mp (abs_nonpos_iff.mp (by simpa using this))).symm
  intro ε hε
  obtain ⟨η, hη, hu⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous (s := Icc (0 : ℝ) T) hf.continuousOn) ε hε
  let δ := η / 3
  have hd : 0 < δ := by unfold δ; positivity
  have near (x y : ℝ) (hx : x ∈ Icc 0 T) (hy : y ∈ Icc 0 T) (h : |x - y| ≤ 2 * δ) :
      |f x - f y| ≤ ε := by
    rw [← Real.dist_eq]
    exact (hu x hx y hy (by rw [Real.dist_eq]; unfold δ at h; linarith)).le
  obtain ⟨n, hn⟩ := exists_nat_gt ((b - a) / δ)
  suffices aux : ∀ n : ℕ, ∀ a b, Exc h T a b → b - a ≤ n * δ →
      |G b - G a| ≤ ε * (V b - V a) from aux n a b e ((div_lt_iff₀ hd).mp hn).le
  intro n
  induction n with
  | zero =>
    intro a b e hl
    have : a = b := by simp at hl; linarith [e.2.1]
    simp [this]
  | succ n ih =>
    intro a b e hl
    push_cast at hl
    have ha := e.1
    have hab := e.2.1
    have hb := e.2.2.1
    by_cases hsmall : b - a ≤ 2 * δ
    · have H := prim_error hv hf hab (c := f a) (ε := ε) (fun x hx =>
        near x a ⟨ha.trans hx.1, hx.2.trans hb⟩ ⟨ha, hab.trans hb⟩
          (by rw [abs_of_nonneg (sub_nonneg.mpr hx.1)]; linarith [hx.2]))
      rw [hve a b e, sub_self, mul_zero, sub_zero] at H
      exact H
    obtain ⟨r, c, s, hr, hs, hcl, hcr, har, hsb, er, es⟩ := split_exc hc e hd.le (by linarith)
    have L := prim_error hv hf har (c := f a) (ε := ε) (fun x hx =>
      near x a ⟨ha.trans hx.1, hx.2.trans (er.2.1.trans er.2.2.1)⟩ ⟨ha, hab.trans hb⟩
        (by rw [abs_of_nonneg (sub_nonneg.mpr hx.1)]; linarith [hx.2]))
    have R := prim_error hv hf hsb (c := f b) (ε := ε) (fun x hx =>
      near x b ⟨(es.1.trans es.2.1).trans hx.1, hx.2.trans hb⟩ ⟨ha.trans hab, hb⟩
        (by rw [abs_of_nonpos (sub_nonpos.mpr hx.2)]; linarith [hx.1]))
    rw [hve a b e, hve r c er, hfe a b e] at L
    rw [← hve c s es] at R
    have l := ih r c er (by linarith)
    have r' := ih c s es (by linarith)
    unfold G V at *
    rw [abs_le] at L R l r' ⊢
    constructor <;> linarith

variable {d : ℕ} {v : Fin d → ℝ → ℝ}

private abbrev Sig (v : Fin d → ℝ → ℝ) (t : ℝ) := signature v 0 t

private theorem cont_sig (hv : ∀ i, Local (v i)) : Continuous (Sig v) :=
  continuous_pi fun w => continuous_signature hv 0 w

private theorem forward (hv : ∀ i, Local (v i)) {T : ℝ} (hT : 0 ≤ T)
    (hx : IsTreeLike (fun t => WithLp.toLp 2 (fun i => prim (v i) t) :
      ℝ → EuclideanSpace ℝ (Fin d)) T) : Sig v T = tensorOne := by
  obtain ⟨h, hc, hn, h0, ht, hle⟩ := hx
  have same (i : Fin d) (a b : ℝ) (e : Exc h T a b) : prim (v i) a = prim (v i) b := by
    obtain ⟨ha, hab, hb, he, hm⟩ := e
    have hinf : h a ≤ sInf (h '' Icc a b) :=
      le_csInf ((nonempty_Icc.mpr hab).image _) (by rintro _ ⟨x, hx, rfl⟩; exact hm x hx)
    have H := sub_eq_zero.mp (norm_le_zero_iff.mp
      ((hle a ⟨ha, hab.trans hb⟩ b ⟨hab, hb⟩).trans (by linarith)))
    exact congrArg (fun z : EuclideanSpace ℝ (Fin d) => z i) H.symm
  have hs (w : List (Fin d)) : ∀ a b, Exc h T a b → Sig v a w = Sig v b w := by
    induction w using List.reverseRecOn with
    | nil => simp [Sig]
    | append_singleton w i ih =>
      intro a b e
      unfold Sig
      rw [signature_concat, signature_concat]
      exact integral_exc hc (continuous_signature hv 0 w) (hv i) ih (same i) e
  funext w
  have e : Exc h T 0 T := ⟨le_rfl, hT, le_rfl, h0.trans ht.symm, by simpa [h0] using hn⟩
  rw [← hs w 0 T e]
  exact signature_self v 0 w

-- Linear combinations of coordinates along the trajectory are closed under taking a
-- primitive against any velocity component. Integration by parts also gives multiplication.
private inductive Lin (v : Fin d → ℝ → ℝ) : (ℝ → ℝ) → Prop
  | coord (w : List (Fin d)) : Lin v (fun x => Sig v x w)
  | add {f g} : Lin v f → Lin v g → Lin v (fun x => f x + g x)
  | scale (c : ℝ) {f} : Lin v f → Lin v (fun x => c * f x)

private theorem Lin.cont {f : ℝ → ℝ} (h : Lin v f) (hv : ∀ i, Local (v i)) : Continuous f := by
  induction h with
  | coord w => exact continuous_signature hv 0 w
  | add _ _ ih jh => exact ih.add jh
  | scale _ _ ih => exact continuous_const.mul ih

private theorem Lin.integrate {f : ℝ → ℝ} (h : Lin v f) (hv : ∀ i, Local (v i)) (i : Fin d) :
    Lin v (prim (fun x => f x * v i x)) := by
  induction h with
  | coord w =>
    convert Lin.coord (v := v) (w ++ [i]) using 1
    funext t
    exact (signature_concat v 0 t w i).symm
  | @add f g hf hg ih jh =>
    convert ih.add jh using 1
    funext t
    simp only [prim, add_mul]
    exact intervalIntegral.integral_add (local_mul (hf.cont hv) (hv i) 0 t)
      (local_mul (hg.cont hv) (hv i) 0 t)
  | scale c _ ih =>
    convert Lin.scale c ih using 1
    funext t
    simp only [prim, mul_assoc, intervalIntegral.integral_const_mul]

private theorem product_prim {f g : ℝ → ℝ} (hf : Local f) (hg : Local g) (t : ℝ) :
    prim f t * prim g t = prim (fun x => prim g x * f x) t +
      prim (fun x => prim f x * g x) t := by
  have acf := (hf 0 t).absolutelyContinuousOnInterval_intervalIntegral (c := 0) left_mem_uIcc
  have acg := (hg 0 t).absolutelyContinuousOnInterval_intervalIntegral (c := 0) left_mem_uIcc
  have h := acf.integral_deriv_mul_eq_sub acg
  simp only [intervalIntegral.integral_same, zero_mul, sub_zero] at h
  change _ = (∫ x in (0 : ℝ)..t, prim g x * f x) + ∫ x in (0 : ℝ)..t, prim f x * g x
  rw [← intervalIntegral.integral_add (local_mul (continuous_prim hg) hf 0 t)
    (local_mul (continuous_prim hf) hg 0 t)]
  unfold prim
  rw [← h]
  apply intervalIntegral.integral_congr_ae
  filter_upwards [(hf 0 t).ae_hasDerivAt_integral, (hg 0 t).ae_hasDerivAt_integral] with x hx hy hxt
  rw [(hx (uIoc_subset_uIcc hxt) 0 left_mem_uIcc).deriv,
    (hy (uIoc_subset_uIcc hxt) 0 left_mem_uIcc).deriv, mul_comm (f x)]

private theorem lin_pair (hv : ∀ i, Local (v i)) (w z : List (Fin d)) :
    Lin v (fun x => Sig v x w * Sig v x z) := by
  induction w using List.reverseRecOn generalizing z with
  | nil => simpa [Sig] using Lin.coord (v := v) z
  | append_singleton w i ih =>
    induction z using List.reverseRecOn with
    | nil => simpa [Sig] using Lin.coord (v := v) (w ++ [i])
    | append_singleton z j jh =>
      convert ((ih (z ++ [j])).integrate hv i).add (jh.integrate hv j) using 1
      funext t
      let f := fun x => Sig v x w * v i x
      let g := fun x => Sig v x z * v j x
      have he (x) : Sig v x (w ++ [i]) = prim f x := signature_concat v 0 x w i
      have he' (x) : Sig v x (z ++ [j]) = prim g x := signature_concat v 0 x z j
      simp_rw [he, he']
      rw [product_prim (local_mul (continuous_signature hv 0 w) (hv i))
        (local_mul (continuous_signature hv 0 z) (hv j))]
      congr 2 <;> funext x <;> simp only [f, g, Sig] <;> ring

private theorem Lin.mul {f g : ℝ → ℝ} (hf : Lin v f) (hg : Lin v g) (hv : ∀ i, Local (v i)) :
    Lin v (fun x => f x * g x) := by
  induction hf with
  | add _ _ ih jh => simp_rw [add_mul]; exact ih.add jh
  | scale c _ ih => simp_rw [mul_assoc]; exact Lin.scale c ih
  | coord w =>
    induction hg with
    | coord z => exact lin_pair hv w z
    | add _ _ ih jh => simp_rw [mul_add]; exact ih.add jh
    | scale c _ ih => simp_rw [mul_left_comm _ c]; exact Lin.scale c ih

private abbrev Series (d : ℕ) := List (Fin d) → ℝ

private def tests (hv : ∀ i, Local (v i)) : Subalgebra ℝ C(Series d, ℝ) where
  carrier := {f | Lin v (fun x => f (Sig v x))}
  one_mem' := by simpa [Sig] using (Lin.coord (v := v) [])
  zero_mem' := by simpa using (Lin.scale 0 (Lin.coord (v := v) []))
  add_mem' := fun hf hg => Lin.add hf hg
  mul_mem' := fun hf hg => Lin.mul hf hg hv
  algebraMap_mem' := fun c => by simpa [Sig] using (Lin.scale c (Lin.coord (v := v) []))

private def testPrim {α : Type} [TopologicalSpace α] (S : ℝ → α) (w : ℝ → ℝ)
    (f : C(α, ℝ)) := prim (fun x => f (S x) * w x)

private theorem testPrim_eq (hv : ∀ i, Local (v i)) {a b : ℝ} (he : Sig v a = Sig v b)
    (i : Fin d) (f : C(Series d, ℝ)) : testPrim (Sig v) (v i) f a = testPrim (Sig v) (v i) f b := by
  wlog hab : a ≤ b generalizing a b
  · exact (this he.symm (le_of_not_ge hab)).symm
  have sep : (tests hv).SeparatesPoints := by
    intro x y hxy
    obtain ⟨w, hw⟩ := Function.ne_iff.mp hxy
    let g : C(Series d, ℝ) := ⟨fun x => x w, continuous_apply w⟩
    exact ⟨_, ⟨g, Lin.coord w, rfl⟩, hw⟩
  have ident {g : ℝ → ℝ} (hg : Lin v g) : g a = g b := by
    induction hg with
    | coord w => exact congrFun he w
    | add _ _ ih jh => exact congrArg₂ (· + ·) ih jh
    | scale c _ ih => exact congrArg (c * ·) ih
  let V := prim (fun x => ‖v i x‖)
  suffices bd : ∀ ε : ℝ, 0 < ε → |testPrim (Sig v) (v i) f a - testPrim (Sig v) (v i) f b| ≤
      ε * (V b - V a) by
    have hid : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_right nhdsWithin_le_nhds
    have := ge_of_tendsto (hid.mul_const (V b - V a))
      (mem_of_superset self_mem_nhdsWithin fun ε hε => bd ε hε)
    exact sub_eq_zero.mp (abs_nonpos_iff.mp (by simpa using this))
  intro ε hε
  obtain ⟨g, hg, hg'⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuous_of_isCompact_of_separatesPoints
      sep f ((isCompact_Icc (a := a) (b := b)).image (cont_sig hv)) hε
  have hzero := ident (Lin.integrate (f := fun x => g (Sig v x)) hg hv i)
  have G : Continuous (fun x => g (Sig v x)) := g.continuous.comp (cont_sig hv)
  have F : Continuous (fun x => f (Sig v x)) := f.continuous.comp (cont_sig hv)
  have H := prim_error (hv i) (G.sub F) hab (c := 0) (ε := ε) (fun x hx => by
    simpa [Real.norm_eq_abs] using (hg' _ (mem_image_of_mem _ hx)).le)
  simp only [Pi.sub_apply, prim, sub_mul, zero_mul, sub_zero,
    intervalIntegral.integral_sub (local_mul G (hv i) 0 a) (local_mul F (hv i) 0 a),
    intervalIntegral.integral_sub (local_mul G (hv i) 0 b) (local_mul F (hv i) 0 b)] at H
  simp only [prim] at hzero
  rw [hzero, sub_sub_sub_cancel_left] at H
  exact H

section Height

variable {α : Type} [TopologicalSpace α] {S : ℝ → α} {w : ℝ → ℝ}

private abbrev Test (α : Type) [TopologicalSpace α] := {f : C(α, ℝ) // ∀ z, |f z| ≤ 1}

private def constTest (α : Type) [TopologicalSpace α] (c : ℝ) (hc : |c| ≤ 1) : Test α :=
  ⟨ContinuousMap.const _ c, fun _ => hc⟩

private instance testNonempty : Nonempty (Test α) := ⟨constTest α 0 (by simp)⟩

private def height (S : ℝ → α) (w : ℝ → ℝ) (t : ℝ) :=
  ⨆ f : Test α, testPrim S w f.val t

private def speed (w : ℝ → ℝ) := prim (fun x => ‖w x‖)

private theorem test_diff (hS : Continuous S) (hw : Local w) (f : Test α) (a b : ℝ) :
    |testPrim S w f.val b - testPrim S w f.val a| ≤ |speed w b - speed w a| := by
  wlog hab : a ≤ b generalizing a b
  · rw [abs_sub_comm, abs_sub_comm (speed w b)]
    exact this b a (le_of_not_ge hab)
  refine le_trans ?_ (le_abs_self _)
  simpa [testPrim, speed] using prim_error hw (f.val.continuous.comp hS) hab
    (c := 0) (ε := 1) (fun x _ => by simpa using f.property (S x))

private theorem test_le (hS : Continuous S) (hw : Local w) (f : Test α) (t : ℝ) :
    testPrim S w f.val t ≤ height S w t := by
  apply le_ciSup _ f
  refine ⟨|speed w t - speed w 0|, ?_⟩
  rintro _ ⟨g, rfl⟩
  have h := (abs_le.mp (test_diff hS hw g 0 t)).2
  simpa [testPrim, prim] using h

private theorem height_nonneg (hS : Continuous S) (hw : Local w) (t : ℝ) : 0 ≤ height S w t := by
  simpa [testPrim, prim, constTest] using test_le hS hw (constTest α 0 (by simp)) t

private theorem height_zero (hS : Continuous S) (hw : Local w) : height S w 0 = 0 := by
  refine le_antisymm (ciSup_le fun f => ?_) (height_nonneg hS hw 0)
  simp [testPrim, prim]

private theorem height_cont (hS : Continuous S) (hw : Local w) : Continuous (height S w) := by
  have aux (x y : ℝ) : height S w x ≤ height S w y + |speed w x - speed w y| := by
    refine ciSup_le fun f => ?_
    linarith [(abs_le.mp (test_diff hS hw f y x)).2, test_le hS hw f y]
  have hc : Continuous (speed w) := continuous_prim (fun a b => (hw a b).norm)
  refine Metric.continuous_iff.mpr fun x ε he => ?_
  obtain ⟨δ, hd, hh⟩ := Metric.continuous_iff.mp hc x ε he
  refine ⟨δ, hd, fun y hy => lt_of_le_of_lt ?_ (hh y hy)⟩
  rw [Real.dist_eq, Real.dist_eq, abs_le]
  have := aux x y
  rw [abs_sub_comm (speed w x)] at this
  constructor <;> linarith [aux y x]

private theorem patch_test [NormalSpace α] {A B : Set α} (ha : IsClosed A) (hb : IsClosed B)
    (hd : Disjoint A B) (f : Test α) {c : ℝ} (hc : |c| ≤ 1) :
    ∃ g : Test α, EqOn g.val f.val A ∧ ∀ z ∈ B, g.val z = c := by
  obtain ⟨p, hp, hp', h01⟩ := exists_continuous_zero_one_of_isClosed ha hb hd
  let g : C(α, ℝ) := ⟨fun z => (1 - p z) * f.val z + p z * c, by fun_prop⟩
  have hg (z) : |g z| ≤ 1 := by
    have h := h01 z
    change |(1 - p z) * f.val z + p z * c| ≤ 1
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr h.2), abs_of_nonneg h.1]
    nlinarith [mul_le_mul_of_nonneg_left (f.property z) (sub_nonneg.mpr h.2),
      mul_le_mul_of_nonneg_left hc h.1]
  refine ⟨⟨g, hg⟩, fun z hz => ?_, fun z hz => ?_⟩
  · simp [g, show p z = 0 from hp hz]
  · simp [g, show p z = 1 from hp' hz]

-- Suppose r is the first contact with the compact set B, with S u = S r. A test on the
-- prefix ending just before r can be kept there and prescribed independently on B.
private theorem height_gain [NormalSpace α] [T2Space α] (hS : Continuous S) (hw : Local w)
    {B : Set α} (hB : IsCompact B) {r u y : ℝ} (hr : 0 ≤ r)
    (hfirst : ∀ x, 0 ≤ x → S x ∈ B → r ≤ x)
    (he : ∀ f : C(α, ℝ), testPrim S w f r = testPrim S w f u)
    (hy : ∀ x ∈ uIcc u y, S x ∈ B) :
    height S w u + |prim w y - prim w u| ≤ height S w y := by
  have ht : height S w u = height S w r := by
    unfold height
    exact iSup_congr fun f => (he f.val).symm
  rw [ht]
  obtain ⟨c, hc, hsign⟩ : ∃ c : ℝ, |c| ≤ 1 ∧ c * (prim w y - prim w u) = |prim w y - prim w u| := by
    rcases le_total (prim w u) (prim w y) with h | h
    · exact ⟨1, by simp, by rw [one_mul, abs_of_nonneg (sub_nonneg.mpr h)]⟩
    · exact ⟨-1, by simp, by rw [neg_one_mul, abs_of_nonpos (sub_nonpos.mpr h)]⟩
  refine le_sub_iff_add_le.mp (ciSup_le fun f => ?_)
  let P := fun q => testPrim S w f.val q - |speed w r - speed w q|
  have bound (q : ℝ) (hq : 0 ≤ q) (hq' : q < r ∨ q = 0) :
      P q ≤ height S w y - |prim w y - prim w u| := by
    obtain ⟨g, hqg, hgc⟩ : ∃ g : Test α, testPrim S w g.val q = testPrim S w f.val q ∧
        ∀ z ∈ B, g.val z = c := by
      rcases hq' with hlt | rfl
      · have hd : Disjoint (S '' Icc 0 q) B := by
          rw [Set.disjoint_left]
          rintro _ ⟨x, hx, rfl⟩ hxB
          exact hlt.not_ge ((hfirst x hx.1 hxB).trans hx.2)
        obtain ⟨g, hg, hgc⟩ := patch_test (isCompact_Icc.image hS).isClosed hB.isClosed hd f hc
        refine ⟨g, intervalIntegral.integral_congr fun x hx => ?_, hgc⟩
        rw [uIcc_of_le hq] at hx
        rw [hg (mem_image_of_mem S hx)]
      · exact ⟨constTest α c hc, by simp [testPrim, prim], fun _ _ => rfl⟩
    have hinc : testPrim S w g.val y - testPrim S w g.val u = |prim w y - prim w u| := by
      unfold testPrim
      have hcont : Continuous (fun x => g.val (S x)) := g.val.continuous.comp hS
      rw [prim_sub (local_mul hcont hw), ← hsign, prim_sub hw,
        ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun x hx => by rw [hgc _ (hy x hx)]
    have hd := (abs_le.mp (test_diff hS hw g q r)).1
    unfold P
    linarith [he g.val, test_le hS hw g y]
  have hpr : P r ≤ height S w y - |prim w y - prim w u| := by
    rcases hr.eq_or_lt with h | h
    · exact bound r hr (.inr h.symm)
    have hc : Continuous (speed w) := continuous_prim (fun a b => (hw a b).norm)
    have hp : Continuous P := (continuous_prim (local_mul (f.val.continuous.comp hS) hw)).sub
      (continuous_const.sub hc).abs
    have hs : Ico 0 r ⊆ {q | P q ≤ height S w y - |prim w y - prim w u|} :=
      fun q hq => bound q hq.1 (.inl hq.2)
    exact closure_minimal hs (isClosed_le hp continuous_const)
      (show r ∈ closure (Ico 0 r) by rw [closure_Ico h.ne]; exact right_mem_Icc.mpr hr)
  simpa [P] using hpr

end Height

private theorem norm_le_coords (x : EuclideanSpace ℝ (Fin d)) : ‖x‖ ≤ ∑ i, |x i| := by
  have he : x = ∑ i, EuclideanSpace.single i (x i) := by
    ext i
    simp
  exact calc
    ‖x‖ = ‖∑ i, EuclideanSpace.single i (x i)‖ := congrArg norm he
    _ ≤ ∑ i, ‖EuclideanSpace.single i (x i)‖ := norm_sum_le _ _
    _ = _ := by simp [Real.norm_eq_abs]

private theorem backward (hv : ∀ i, Local (v i)) {T : ℝ} (he : Sig v T = tensorOne) :
    IsTreeLike (fun t => WithLp.toLp 2 (fun i => prim (v i) t) :
      ℝ → EuclideanSpace ℝ (Fin d)) T := by
  let S := Sig v
  have hS : Continuous S := cont_sig hv
  let H := fun t => ∑ i, height S (v i) t
  have h0 : H 0 = 0 := Finset.sum_eq_zero fun i _ => height_zero hS (hv i)
  have ht : H T = H 0 := by
    have he' : Sig v T = Sig v 0 := he.trans (funext fun w => (signature_self v 0 w).symm)
    refine Finset.sum_congr rfl fun i _ => ?_
    exact iSup_congr fun f => testPrim_eq hv he' i f.val
  have hn (x) : 0 ≤ H x := Finset.sum_nonneg fun i _ => height_nonneg hS (hv i) x
  refine ⟨H, (continuous_finsetSum _ fun i _ => height_cont hS (hv i)).continuousOn,
    fun x _ => hn x, h0, ht.trans h0, fun s hs t ht' => ?_⟩
  let B := S '' Icc s t
  have hB : IsCompact B := isCompact_Icc.image hS
  have hk : IsCompact (Icc 0 s ∩ S ⁻¹' B) :=
    isCompact_Icc.inter_right (hB.isClosed.preimage hS)
  obtain ⟨r, ⟨hr, u, hu, her⟩, hmin⟩ := hk.exists_isLeast
    ⟨s, right_mem_Icc.mpr hs.1, s, left_mem_Icc.mpr ht'.1, rfl⟩
  have first (x) (hx : 0 ≤ x) (hxB : S x ∈ B) : r ≤ x := by
    rcases le_total x s with l | l
    · exact hmin ⟨⟨hx, l⟩, hxB⟩
    · exact hr.2.trans l
  have gain (y : ℝ) (hy : y ∈ Icc s t) (i : Fin d) :
      height S (v i) u + |prim (v i) y - prim (v i) u| ≤ height S (v i) y :=
    height_gain hS (hv i) hB hr.1 first (testPrim_eq hv her.symm i)
      (fun x hx => mem_image_of_mem S (uIcc_subset_Icc hu hy hx))
  have hinf : sInf (H '' Icc s t) ≤ H u :=
    csInf_le ⟨0, by rintro _ ⟨x, _, rfl⟩; exact hn x⟩ ⟨u, hu, rfl⟩
  refine (norm_le_coords _).trans ?_
  apply le_trans _ (show H s + H t - 2 * H u ≤ H s + H t - 2 * sInf (H '' Icc s t) by linarith)
  unfold H
  rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  change |prim (v i) t - prim (v i) s| ≤ _
  linarith [gain s (left_mem_Icc.mpr ht'.1) i, gain t (right_mem_Icc.mpr ht'.1) i,
    abs_sub_le (prim (v i) t) (prim (v i) u) (prim (v i) s),
    abs_sub_comm (prim (v i) u) (prim (v i) s)]

private theorem tree_congr {E : Type*} [NormedAddCommGroup E] {X Y : ℝ → E} {T : ℝ}
    (he : EqOn X Y (Icc 0 T)) (hx : IsTreeLike X T) : IsTreeLike Y T := by
  obtain ⟨h, hc, hn, h0, ht, hle⟩ := hx
  refine ⟨h, hc, hn, h0, ht, fun s hs t ht => ?_⟩
  rw [← he hs, ← he (show t ∈ Icc 0 T from ⟨hs.1.trans ht.1, ht.2⟩)]
  exact hle s hs t ht

end

/-- **Hambly–Lyons uniqueness theorem: trivial signature iff tree-like.** Let `T ≥ 0` and let
`X : [0, T] → ℝ^d` (Euclidean norm) be the absolutely continuous path `X_t = ∫_0^t v` with velocity
`v` integrable on `[0, T]`. Then `X` is tree-like (`IsTreeLike`) if and only if its signature over
`[0, T]` is trivial, `S(X)_{0,T} = 1 = (1, 0, 0, …)` (B. Hambly and T. Lyons, *Uniqueness for the
signature of a path of bounded variation and the reduced path group*, Ann. of Math. 171 (2010),
arXiv:math/0507536, Theorem 1, there for all paths of bounded variation). Their Corollary 1.5
deduces that two paths of bounded variation have the same signature iff the concatenation of one
with the other run backwards is a Lipschitz tree-like path. -/
public theorem isTreeLike_iff_signature_eq_tensorOne {d : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (v : Fin d → ℝ → ℝ) (hv : ∀ i, IntervalIntegrable (v i) volume 0 T) :
    IsTreeLike (fun t => WithLp.toLp 2 (fun i => ∫ u in (0 : ℝ)..t, v i u) :
        ℝ → EuclideanSpace ℝ (Fin d)) T ↔
      signature v 0 T = tensorOne := by
  let w := fun i => (Icc 0 T).indicator (v i)
  have hw (i) : Local (w i) := by
    have hint : IntegrableOn (v i) (Icc 0 T) := by
      rw [integrableOn_Icc_iff_integrableOn_Ioc]
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp (hv i)
    exact fun _ _ => (hint.integrable_indicator measurableSet_Icc).intervalIntegrable
  have he (x) (hx : x ∈ Icc 0 T) (i) : w i x = v i x := indicator_of_mem hx _
  have sub {t : ℝ} (ht : t ∈ Icc 0 T) : uIcc 0 t ⊆ Icc 0 T := by
    rw [uIcc_of_le ht.1]
    exact Icc_subset_Icc le_rfl ht.2
  have hp : EqOn (fun t => WithLp.toLp 2 (fun i => prim (w i) t) :
      ℝ → EuclideanSpace ℝ (Fin d)) (fun t => WithLp.toLp 2 (fun i => prim (v i) t)) (Icc 0 T) := by
    intro t ht
    ext i
    exact intervalIntegral.integral_congr fun x hx => he x (sub ht hx) i
  have hs (l : List (Fin d)) : ∀ t ∈ Icc 0 T, signature w 0 t l = signature v 0 t l := by
    induction l using List.reverseRecOn with
    | nil => simp
    | append_singleton l i ih =>
      intro t ht
      rw [signature_concat, signature_concat]
      exact intervalIntegral.integral_congr fun x hx => by rw [ih x (sub ht hx), he x (sub ht hx) i]
  rw [← show signature w 0 T = signature v 0 T from funext fun l => hs l T (right_mem_Icc.mpr hT)]
  exact ⟨fun hx => forward hw hT (tree_congr hp.symm hx), fun h => tree_congr hp (backward hw h)⟩

end MathlibExt.Analysis.PathSignature.TreeLikeWanted
