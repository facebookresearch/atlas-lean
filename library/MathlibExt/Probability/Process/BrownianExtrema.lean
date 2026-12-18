/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Topology.Order.LocalExtr
import MathlibExt.Probability.BrownianOscillation
import Mathlib.Topology.Order.IsLUB
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith

/-!
# Local maxima of real Brownian motion

For two separated intervals the increment across their gap is a nondegenerate Gaussian.
The deterministic Markov property, applied at each end of the gap, rules out a tie between
the two maximum heights. Countably many interval comparisons suffice even though the local
maximizers themselves are random times.
-/

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal ProbabilityTheory

namespace ProbabilityTheory.BrownianExtrema

variable {Ω : Type*} [MeasurableSpace Ω] {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}

private lemma no_tie {X Y : Ω → ℝ} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hi : IndepFun X Y P)
    (hn : ∀ a, P {ω | Y ω = a} = 0) : ∀ᵐ ω ∂P, X ω ≠ Y ω := by
  have h := hi.hasLaw_prod (hasLaw_map hX) (hasLaw_map hY)
  have hm : MeasurableSet {z : ℝ × ℝ | z.1 = z.2} :=
    measurableSet_eq_fun measurable_fst measurable_snd
  rw [ae_iff]; simp only [not_not]; rw [h.measure_eq hm, Measure.prod_apply hm]
  have he (x : ℝ) : Prod.mk x ⁻¹' {z : ℝ × ℝ | z.1 = z.2} = {x} := by ext; simp [eq_comm]
  simp only [he, Measure.map_apply_of_aemeasurable hY (measurableSet_singleton _)]
  simp only [preimage, mem_singleton_iff, hn, lintegral_zero]

private noncomputable def sample (a b : ℝ≥0) (h : a ≤ b) : ℕ → Icc a b :=
  have : Nonempty (Icc a b) := ⟨⟨a, le_rfl, h⟩⟩
  TopologicalSpace.denseSeq _

private lemma sample_max {f : ℝ≥0 → ℝ} (hf : Continuous f) {a b x : ℝ≥0}
    (hx : x ∈ Icc a b) (hm : IsMaxOn f (Icc a b) x) :
    (⨆ n : ℕ, f (sample a b (hx.1.trans hx.2) n)) = f x := by
  let d := sample a b (hx.1.trans hx.2)
  have : Nonempty (Icc a b) := ⟨⟨x, hx⟩⟩
  have hd : DenseRange d := TopologicalSpace.denseRange_denseSeq _
  let F (t : Icc a b) := f t
  calc
    (⨆ n : ℕ, F (d n)) = ⨆ t : range d, F t := (iSup_range' F d).symm
    _ = ⨆ t : Icc a b, F t := hd.ciSup' (hf.comp continuous_subtype_val)
    _ = f x := hm.iSup_eq hx

private lemma separated (hB : IsBrownianReal B P) {a b c d : ℝ≥0} (hab : a ≤ b)
    (hbc : b < c) (hcd : c ≤ d) : ∀ᵐ ω ∂P, ∀ x ∈ Icc a b, ∀ y ∈ Icc c d,
      IsMaxOn (B · ω) (Icc a b) x → IsMaxOn (B · ω) (Icc c d) y → B x ω ≠ B y ω := by
  have : IsProbabilityMeasure P := (hB.hasLaw_eval 0).isProbabilityMeasure
  let p := sample a b hab
  let q := sample c d hcd
  let L (ω : Ω) := ⨆ n : ℕ, B (p n) ω
  let V (ω : Ω) := B c ω - B b ω
  let X (ω : Ω) := L ω - B b ω
  let Z (ω : Ω) := L ω - B c ω
  let R (ω : Ω) := ⨆ n : ℕ, B (q n) ω - B c ω
  have hL : AEMeasurable L P := .iSup fun i ↦ hB.aemeasurable _
  have hX := hL.sub (hB.aemeasurable b)
  have hZ := hL.sub (hB.aemeasurable c)
  have hR : AEMeasurable R P := .iSup fun i ↦ (hB.aemeasurable _).sub (hB.aemeasurable _)
  have hV := hB.hasLaw_sub c b
  have hn (u : ℝ) : P {ω | V ω = u} = 0 := by
    have hv : nndist c.val b.val ≠ 0 :=
      fun he ↦ (show b.val < c.val from hbc).ne' (nndist_eq_zero.mp he)
    have := nullSingletonClass_gaussianReal (μ := 0) hv
    exact (hV.measure_eq (measurableSet_singleton u)).trans (measure_singleton _)
  have hPast (u : ℝ≥0) (hu : b ≤ u) :
      Measurable (fun z : Iic u → ℝ ↦ (⨆ n, z ⟨p n, (p n).2.2.trans hu⟩) - z ⟨u, le_rfl⟩) :=
    (Measurable.iSup fun n : ℕ ↦ measurable_pi_apply (⟨p n, (p n).2.2.trans hu⟩ : Iic u)).sub
      (measurable_pi_apply (⟨u, le_rfl⟩ : Iic u))
  have hi : IndepFun X V P := by
    have h := (hB.indepFun_shift b).symm.comp (hPast b le_rfl) (measurable_pi_apply (c - b))
    simpa only [Function.comp_def, add_tsub_cancel_of_le hbc.le] using h
  have hna (u : ℝ) : P {ω | Z ω = u} = 0 := by
    have h := no_tie (hX.sub_const u) hV.aemeasurable
      (hi.comp (measurable_id.sub_const u) measurable_id) hn
    have hh : ∀ᵐ ω ∂P, Z ω ≠ u := by
      filter_upwards [h] with ω hne he; apply hne
      change X ω - u = V ω; dsimp [Z] at he; dsimp [X, V]; linarith
    simpa only [ae_iff, not_not] using hh
  have hind : IndepFun Z R P := by
    have hi' := (hB.indepFun_shift c).symm.comp (hPast c hbc.le)
      (Measurable.iSup (f := fun (n : ℕ) (z : ℝ≥0 → ℝ) ↦ z ((q n).1 - c))
        (fun n ↦ measurable_pi_apply _))
    simpa only [Function.comp_def, add_tsub_cancel_of_le (q _).2.1] using hi'
  filter_upwards [hB.cont, no_tie hR hZ hind.symm hna] with ω hc hne x hx y hy hmx hmy he
  apply hne; change (⨆ n, B (q n) ω - B c ω) = (⨆ n, B (p n) ω) - B c ω
  rw [show (⨆ n, B (p n) ω) = B x ω from sample_max hc hx hmx, he]
  apply sample_max (hc.sub continuous_const) hy
  exact fun z hz ↦ sub_le_sub_right (hmy hz) _

private noncomputable abbrev rat (q : ℚ) : ℝ≥0 := (q : ℝ).toNNReal
private lemma between {x y : ℝ≥0} (h : x < y) : ∃ q : ℚ, x < rat q ∧ rat q < y := by
  obtain ⟨q, _, hq⟩ := (NNReal.lt_iff_exists_rat_btwn x y).1 h
  exact ⟨q, hq⟩

private lemma unique_on (hB : IsBrownianReal B P) (a b : ℝ≥0) (hab : a ≤ b) :
    ∀ᵐ ω ∂P, ∃! x, x ∈ Icc a b ∧ IsMaxOn (B · ω) (Icc a b) x := by
  have hsep : ∀ᵐ ω ∂P, ∀ q r : ℚ, a ≤ rat q → rat q < rat r → rat r ≤ b →
      ∀ x ∈ Icc a (rat q), ∀ y ∈ Icc (rat r) b, IsMaxOn (B · ω) (Icc a (rat q)) x →
        IsMaxOn (B · ω) (Icc (rat r) b) y → B x ω ≠ B y ω := by
    apply ae_all_iff.2; intro q; apply ae_all_iff.2; intro r
    by_cases h : a ≤ rat q ∧ rat q < rat r ∧ rat r ≤ b
    · exact (separated hB h.1 h.2.1 h.2.2).mono fun ω hw _ _ _ ↦ hw
    · exact ae_of_all _ fun ω h1 h2 h3 ↦ (h ⟨h1, h2, h3⟩).elim
  filter_upwards [hB.cont, hsep] with ω hc hs
  obtain ⟨x, hx, hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hab) hc.continuousOn
  refine ⟨x, ⟨hx, hm⟩, fun y ⟨hy, hn⟩ ↦ ?_⟩
  have no (u v : ℝ≥0) (hu : u ∈ Icc a b) (hv : v ∈ Icc a b)
      (hmu : IsMaxOn (B · ω) (Icc a b) u) (hmv : IsMaxOn (B · ω) (Icc a b) v)
      (h : u < v) : False := by
    obtain ⟨q, huq, hqv⟩ := between h
    obtain ⟨r, hqr, hrv⟩ := between hqv
    exact hs q r (hu.1.trans huq.le) hqr (hrv.le.trans hv.2) u ⟨hu.1, huq.le⟩ v ⟨hrv.le, hv.2⟩
      (hmu.of_subset (Icc_subset_Icc_right (hqv.le.trans hv.2)))
      (hmv.of_subset (Icc_subset_Icc_left (hu.1.trans (huq.trans hqr).le)))
      (le_antisymm (hmv hu) (hmu hv))
  exact le_antisymm (le_of_not_gt (no x y hx hy hm hn)) (le_of_not_gt (no y x hy hx hn hm))

private lemma rational_box {x : ℝ≥0} (hx : 0 < x) {U : Set ℝ≥0} (hU : U ∈ 𝓝 x) :
    ∃ q r : ℚ, x ∈ Ioo (rat q) (rat r) ∧ Icc (rat q) (rat r) ⊆ U := by
  obtain ⟨a, b, hx', hab⟩ := (mem_nhds_iff_exists_Ioo_subset' ⟨0, hx⟩ (exists_gt x)).1 hU
  obtain ⟨q, ha, hq⟩ := between hx'.1
  obtain ⟨r, hr, hb⟩ := between hx'.2
  exact ⟨q, r, ⟨hq, hr⟩, fun _ ht ↦ hab ⟨ha.trans_le ht.1, ht.2.trans_lt hb⟩⟩

private lemma local_structure {w : ℝ≥0 → ℝ} (h0 : ¬ IsLocalMax w 0)
    (hu : ∀ q r : ℚ, rat q ≤ rat r → ∃! x, x ∈ Icc (rat q) (rat r) ∧
      IsMaxOn w (Icc (rat q) (rat r)) x) :
    {x | IsLocalMax w x}.Countable ∧ ∀ x, IsLocalMax w x → ∀ᶠ y in 𝓝[≠] x, w y < w x := by
  let M (q r : ℚ) := {x | x ∈ Icc (rat q) (rat r) ∧ IsMaxOn w (Icc (rat q) (rat r)) x}
  have hsub (q r : ℚ) : (M q r).Subsingleton := by
    intro x hx y hy
    exact (hu q r (hx.1.1.trans hx.1.2)).unique hx hy
  have hbox (x : ℝ≥0) (hx : IsLocalMax w x) : ∃ q r, x ∈ M q r ∧ Icc (rat q) (rat r) ∈ 𝓝 x := by
    have hx' : 0 < x := pos_of_ne_zero fun he ↦ h0 (he ▸ hx)
    obtain ⟨q, r, hm, hb⟩ := rational_box hx' (show {y | w y ≤ w x} ∈ 𝓝 x from hx)
    exact ⟨q, r, ⟨⟨hm.1.le, hm.2.le⟩, fun y hy ↦ hb hy⟩, Icc_mem_nhds hm.1 hm.2⟩
  constructor
  · apply (countable_iUnion (fun q : ℚ ↦ countable_iUnion (fun r : ℚ ↦ (hsub q r).countable))).mono
    intro x hx; obtain ⟨q, r, hm, _⟩ := hbox x hx; exact mem_iUnion.2 ⟨q, mem_iUnion.2 ⟨r, hm⟩⟩
  · intro x hx; obtain ⟨q, r, hxm, hn⟩ := hbox x hx
    filter_upwards [nhdsWithin_le_nhds hn, self_mem_nhdsWithin] with y hy hne
    refine lt_of_le_of_ne (hxm.2 hy) ?_
    intro he; exact hne (hsub q r (show y ∈ M q r from ⟨hy, fun z hz ↦ he ▸ hxm.2 hz⟩) hxm)

private lemma oscillations (hB : IsBrownianReal B P) : ∀ᵐ ω ∂P, ∀ q : ℚ, ∀ b > rat q,
    (∃ u ∈ Ioo (rat q) b, B (rat q) ω < B u ω) ∧
      (∃ v ∈ Ioo (rat q) b, B v ω < B (rat q) ω) := by
  let W (t : ℝ≥0) (ω : NullMeasurableSpace Ω P) := B t ω
  have hm (t) : Measurable (W t) := (hB.aemeasurable t).nullMeasurable.measurable'
  have hW : IsBrownianReal W P.completion := by
    refine ⟨⟨fun I ↦ ?_⟩, hB.cont⟩
    have h := hB.hasLaw I
    have hi : Measurable (fun ω : NullMeasurableSpace Ω P ↦ I.restrict (W · ω)) :=
      h.aemeasurable.nullMeasurable.measurable'
    refine ⟨hi.aemeasurable, Measure.ext fun U hU ↦ ?_⟩
    rw [Measure.map_apply hi hU, ← h.map_eq, Measure.map_apply_of_aemeasurable h.aemeasurable hU]
    rfl
  apply ae_all_iff.2; intro q
  have h := (hW.shift (rat q)).ae_exists_pos_and_neg (fun t ↦ (hm _).sub (hm _))
  filter_upwards [show ∀ᵐ ω ∂P, ∀ ε : ℝ≥0, 0 < ε →
      (∃ s ∈ Ioc 0 ε, 0 < B (rat q + s) ω - B (rat q) ω) ∧
      (∃ s ∈ Ioc 0 ε, B (rat q + s) ω - B (rat q) ω < 0) from h] with ω hω b hb
  obtain ⟨u, hu, hb'⟩ := exists_between hb
  obtain ⟨⟨s, hs, hp⟩, ⟨t, ht, hn⟩⟩ := hω (u - rat q) (tsub_pos_of_lt hu)
  have hle : rat q + (u - rat q) = u := add_tsub_cancel_of_le hu.le
  have hbefore (v : ℝ≥0) (hv : v ≤ u - rat q) : rat q + v < b := calc
    rat q + v ≤ rat q + (u - rat q) := by gcongr
    _ = u := hle
    _ < b := hb'
  exact ⟨⟨rat q + s, ⟨lt_add_of_pos_right _ hs.1, hbefore s hs.2⟩, sub_pos.1 hp⟩,
    ⟨rat q + t, ⟨lt_add_of_pos_right _ ht.1, hbefore t ht.2⟩, sub_neg.1 hn⟩⟩

private lemma local_dense {w : ℝ≥0 → ℝ} (hc : Continuous w) (ho : ∀ q : ℚ, ∀ b > rat q,
    (∃ u ∈ Ioo (rat q) b, w (rat q) < w u) ∧ (∃ v ∈ Ioo (rat q) b, w v < w (rat q))) :
    Dense {x | IsLocalMax w x} ∧ ¬ IsLocalMax w 0 := by
  constructor
  · apply dense_iff_inter_open.2; intro U hU hne
    obtain ⟨a, b, hab, hsub⟩ := hU.exists_Ioo_subset hne
    obtain ⟨q, haq, hqb⟩ := between hab
    obtain ⟨u, hu, hhigh⟩ := (ho q b hqb).1
    let V := Ioo (rat q) b ∩ w ⁻¹' Ioi (w (rat q))
    have hopen : IsOpen V := isOpen_Ioo.inter (isOpen_Ioi.preimage hc)
    obtain ⟨l, r, hlr, hV⟩ := hopen.exists_Ioo_subset ⟨u, hu, hhigh⟩
    obtain ⟨p, hp⟩ := between hlr
    have hp' : rat p ∈ V := hV hp
    obtain ⟨v, hv, hlow⟩ := (ho p b hp'.1.2).2
    obtain ⟨x, hx, hm⟩ := isCompact_Icc.exists_isMaxOn
      (nonempty_Icc.2 (hp'.1.1.trans hv.1).le) hc.continuousOn
    have hmid := hm (show rat p ∈ Icc (rat q) v from ⟨hp'.1.1.le, hv.1.le⟩)
    have hl : rat q < x := lt_of_le_of_ne hx.1 (fun h ↦ (not_lt_of_ge hmid) (h ▸ hp'.2))
    have hr : x < v := lt_of_le_of_ne hx.2 (fun h ↦ (not_lt_of_ge hmid) (h.symm ▸ hlow))
    exact ⟨x, hsub ⟨haq.trans hl, hr.trans hv.2⟩, hm.isLocalMax (Icc_mem_nhds hl hr)⟩
  · intro hm
    obtain ⟨e, he, hs⟩ := Metric.mem_nhds_iff.1 (show {x | w x ≤ w 0} ∈ 𝓝 0 from hm)
    obtain ⟨u, hu, hp⟩ := (ho 0 e.toNNReal (by simpa [rat] using Real.toNNReal_pos.2 he)).1
    have huu : dist u 0 < e := by simpa [NNReal.dist_eq, Real.coe_toNNReal _ he.le] using
      (show (u : ℝ) < (e.toNNReal : ℝ) from hu.2)
    exact (not_lt_of_ge (hs huu)) (by simpa [rat] using hp)

private lemma distinct_heights (hB : IsBrownianReal B P) : ∀ᵐ ω ∂P,
    ¬ IsLocalMax (B · ω) 0 → InjOn (B · ω) {x | IsLocalMax (B · ω) x} := by
  have hall : ∀ᵐ ω ∂P, ∀ a b c d : ℚ, rat a ≤ rat b → rat b < rat c → rat c ≤ rat d →
      ∀ x ∈ Icc (rat a) (rat b), ∀ y ∈ Icc (rat c) (rat d),
        IsMaxOn (B · ω) (Icc (rat a) (rat b)) x → IsMaxOn (B · ω) (Icc (rat c) (rat d)) y →
          B x ω ≠ B y ω := by
    apply ae_all_iff.2; intro a; apply ae_all_iff.2; intro b
    apply ae_all_iff.2; intro c; apply ae_all_iff.2; intro d
    by_cases h : rat a ≤ rat b ∧ rat b < rat c ∧ rat c ≤ rat d
    · exact (separated hB h.1 h.2.1 h.2.2).mono fun _ hs _ _ _ ↦ hs
    · exact ae_of_all _ fun _ ha hb hc ↦ (h ⟨ha, hb, hc⟩).elim
  filter_upwards [hall] with ω hs h0
  have ne {x y : ℝ≥0} (hx : IsLocalMax (B · ω) x) (hy : IsLocalMax (B · ω) y) (hxy : x < y) :
      B x ω ≠ B y ω := by
    obtain ⟨u, hxu, huy⟩ := exists_between hxy
    obtain ⟨a, b, h1, hleft⟩ := rational_box (pos_of_ne_zero (fun he ↦ h0 (he ▸ hx)))
      (inter_mem (show {v | B v ω ≤ B x ω} ∈ 𝓝 x from hx) (Iio_mem_nhds hxu))
    obtain ⟨c, d, h2, hright⟩ := rational_box (pos_of_ne_zero (fun he ↦ h0 (he ▸ hy)))
      (inter_mem (show {v | B v ω ≤ B y ω} ∈ 𝓝 y from hy) (Ioi_mem_nhds huy))
    have hbu : rat b < u := (hleft (right_mem_Icc.2 (h1.1.trans h1.2).le)).2
    have huc : u < rat c := (hright (left_mem_Icc.2 (h2.1.trans h2.2).le)).2
    exact hs a b c d (h1.1.trans h1.2).le (hbu.trans huc) (h2.1.trans h2.2).le
      x ⟨h1.1.le, h1.2.le⟩ y ⟨h2.1.le, h2.2.le⟩
      (fun _ hz ↦ (hleft hz).1) (fun _ hz ↦ (hright hz).1)
  intro x hx y hy he; exact le_antisymm (le_of_not_gt (fun h ↦ ne hy hx h he.symm))
    (le_of_not_gt (fun h ↦ ne hx hy h he))

/-- **Strict, countable and dense Brownian local maxima.** Almost surely the local maximizing
times of a standard real Brownian motion are countable and dense in $[0,\infty)$. Each is a
strict local maximum: all sufficiently close distinct times have strictly smaller values.
Different local maximizers have different heights.

Source: R. Peled (lecturer), J. Chen (scribe), *Random Walks and Brownian Motion*,
[Lecture 11, Proposition 4(1)–(2), p. 11-2](https://www.tau.ac.il/~peledron/Teaching/RW_and_BM_2011/scribe11.pdf#page=2).
The proof separates the maximum heights on two deterministic intervals with a positive gap.
Injectivity on the full set of local maximizers is a consequence proved here. -/
public theorem _root_.ProbabilityTheory.IsBrownianReal.localMaxima (hB : IsBrownianReal B P) :
    ∀ᵐ ω ∂P, let M := {t : ℝ≥0 | IsLocalMax (B · ω) t}
      M.Countable ∧ Dense M ∧ InjOn (B · ω) M ∧ ∀ t ∈ M, ∀ᶠ s in 𝓝[≠] t, B s ω < B t ω := by
  have hq : ∀ᵐ ω ∂P, ∀ q r : ℚ, rat q ≤ rat r → ∃! t, t ∈ Icc (rat q) (rat r) ∧
      IsMaxOn (B · ω) (Icc (rat q) (rat r)) t := by
    apply ae_all_iff.2; intro q; apply ae_all_iff.2; intro r
    by_cases h : rat q ≤ rat r
    · exact (unique_on hB _ _ h).mono fun ω hω _ ↦ hω
    · exact ae_of_all _ fun ω h' ↦ (h h').elim
  filter_upwards [hB.cont, oscillations hB, hq, distinct_heights hB] with ω hc ho hu hinj
  have hd := local_dense hc ho
  have hs := local_structure hd.2 hu
  exact ⟨hs.1, hd.1, hinj hd.2, hs.2⟩

/-- **Unique Brownian maximizer on a compact interval.** Let $B$ be standard real Brownian motion.
For each fixed $0\le a\le b$, almost surely $B$ attains its maximum on $[a,b]$ at exactly one
time.

Source: R. Peled (lecturer), J. Chen (scribe), *Random Walks and Brownian Motion*,
[Lecture 11, Proposition 4(3), p. 11-2](https://www.tau.ac.il/~peledron/Teaching/RW_and_BM_2011/scribe11.pdf#page=2),
which gives $[0,1]$ as its example; the statement here treats any fixed compact interval,
including a singleton. -/
public theorem _root_.ProbabilityTheory.IsBrownianReal.uniqueMaximizer (hB : IsBrownianReal B P)
    {a b : ℝ≥0} (hab : a ≤ b) :
    ∀ᵐ ω ∂P, ∃! t, t ∈ Icc a b ∧ IsMaxOn (B · ω) (Icc a b) t := unique_on hB a b hab

end ProbabilityTheory.BrownianExtrema
