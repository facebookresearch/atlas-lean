/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.StreamNetwork
public import Mathlib.Analysis.ODE.Basic
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.Order.MonotoneConvergence
import MathlibExt.Analysis.ODE.InvariantRegions
import MathlibExt.Analysis.ODE.RectangularInvariant
import MathlibExt.Analysis.ODE.ScalarAutonomous

/-!
# Stability of the stream network equilibrium

Order intervals between small and large multiples of the equilibrium are invariant.
The two trajectories from the corners are monotone, so each converges to a positive
equilibrium. Uniqueness then identifies both limits and squeezes every trajectory
from positive data. Connectivity makes a nonnegative trajectory strictly positive
at every positive time when its state is nonzero.
-/

@[expose] public noncomputable section

namespace MathlibExt.Biology.Ecology.StreamNetwork

open Set Filter MathlibExt.Analysis.ODE
open scoped Topology

variable {V : Type*} [Fintype V] (N : StreamNetwork V) {r e : V → ℝ} {k : ℝ}

private lemma smooth (r : V → ℝ) (k : ℝ) : ContDiff ℝ 1 (N.field r k) := by
  refine contDiff_pi.mpr fun i => ?_
  unfold field movement
  fun_prop

private lemma inward (hr : ∀ i, 0 ≤ r i) (hk : 0 < k) (he : N.field r k e = 0)
    {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : 1 ≤ b)
    (x : V → ℝ) (hx : x ∈ Icc (a • e) (b • e)) (i : V) :
    (x i = (a • e) i → 0 ≤ N.field r k x i) ∧ (x i = (b • e) i → N.field r k x i ≤ 0) := by
  constructor
  · intro hi
    apply le_trans _ (N.field_contact hx.1 hi.symm)
    change 0 ≤ N.field r k (fun j => a * e j) i
    rw [field_scale, he, Pi.zero_apply, mul_zero, zero_sub, neg_nonneg]
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hr i) ha.1) (sub_nonpos.mpr ha.2))
      (sq_nonneg _)) hk.le
  · intro hi
    apply le_trans (N.field_contact hx.2 hi) _
    change N.field r k (fun j => b * e j) i ≤ 0
    rw [field_scale, he, Pi.zero_apply, mul_zero, zero_sub, neg_nonpos]
    exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hr i) (zero_le_one.trans hb))
      (sub_nonneg.mpr hb)) (sq_nonneg _)) hk.le

private abbrev Sol (r : V → ℝ) (k : ℝ) (x : ℝ → V → ℝ) : Prop :=
  ∀ t ∈ Ici (0 : ℝ), HasDerivAt x (N.field r k (x t)) t

private lemma solve_box (hr : ∀ i, 0 ≤ r i) (hk : 0 < k) (he : N.field r k e = 0)
    {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : 1 ≤ b)
    {p : V → ℝ} (hp : p ∈ Icc (a • e) (b • e)) :
    ∃ x : ℝ → V → ℝ, x 0 = p ∧ (∀ t ∈ Ici (0 : ℝ), x t ∈ Icc (a • e) (b • e)) ∧ N.Sol r k x := by
  obtain ⟨_, hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_Icc : IsCompact (Icc (a • e) (b • e)))
    (N.smooth r k).locallyLipschitz.locallyLipschitzOn
  exact exists_forward_solution_in_Icc (hp.1.trans hp.2) hK (N.inward hr hk he ha hb) 0 hp

-- Apply orthant invariance to the pair consisting of the lower solution and the gap.
private lemma compare_sol {x y : ℝ → V → ℝ} (hx : N.Sol r k x) (hy : N.Sol r k y)
    (hx₀ : 0 ≤ x 0) (hxy : x 0 ≤ y 0) (t : ℝ) (ht : 0 ≤ t) : x t ≤ y t := by
  let G := fun (z : V ⊕ V → ℝ) =>
    let u := fun i => z (.inl i)
    let v := fun i => z (.inl i) + z (.inr i)
    Sum.elim (N.field r k u) (N.field r k v - N.field r k u)
  have hG : ContDiff ℝ 1 G := by
    refine contDiff_pi.mpr ?_
    rintro (i | i) <;> simp only [G, Sum.elim_inl, Sum.elim_inr, Pi.sub_apply, field, movement]
      <;> fun_prop
  have hbd : ∀ z, (∀ i, 0 ≤ z i) → ∀ i, z i = 0 → 0 ≤ G z i := by
    intro z hz
    rintro (i | i) hi
    · have h := N.field_contact (r := r) (k := k) (u := 0) (v := fun j => z (.inl j))
        (fun j => hz _) hi.symm
      simpa [G, field, movement] using h
    · exact sub_nonneg.mpr (N.field_contact (u := fun j => z (.inl j))
        (v := fun j => z (.inl j) + z (.inr j)) (fun j => le_add_of_nonneg_right (hz _))
        (by simp [hi]))
  let w := fun s => Sum.elim (x s) (y s - x s)
  have hw : ∀ s ∈ Ici (0 : ℝ), HasDerivAt w (G (w s)) s := by
    intro s hs
    have heq : (fun i => w s (.inl i) + w s (.inr i)) = y s := by
      funext i
      simp [w]
    apply hasDerivAt_pi.mpr
    rintro (i | i)
    · exact hasDerivAt_pi.mp (hx s hs) i
    · simp only [G, heq, Sum.elim_inr, Pi.sub_apply]
      exact hasDerivAt_pi.mp ((hy s hs).sub (hx s hs)) i
  have hw₀ : ∀ i, 0 ≤ w 0 i := by
    rintro (i | i)
    · exact hx₀ i
    · exact sub_nonneg.mpr (hxy i)
  exact fun i => sub_nonneg.mp (MetaMathlibExt.orthant_invariant_of_boundary_nonneg
    hG.locallyLipschitz hbd (convex_Ici 0) hw self_mem_Ici hw₀ t ht ht (.inr i))

private lemma corner_limit (hr : ∀ i, 0 ≤ r i) (hr' : 0 < ∑ i, r i) (hk : 0 < k)
    (hp : ∀ i, 0 < e i) (he : N.field r k e = 0) {l h : V → ℝ} (hl : ∀ i, 0 < l i)
    {x : ℝ → V → ℝ} (hx : N.Sol r k x) (hb : ∀ t ∈ Ici (0 : ℝ), x t ∈ Icc l h)
    (hc : x 0 = l ∨ x 0 = h) : Tendsto x atTop (𝓝 e) := by
  have hpos (t : ℝ) (ht : 0 ≤ t) : 0 ≤ x t := fun i => (hl i).le.trans ((hb t ht).1 i)
  have shift (d : ℝ) (hd : 0 ≤ d) : N.Sol r k (fun t => x (t + d)) :=
    fun t ht => (hx (t + d) (add_nonneg ht hd)).comp_add_const t d
  have hlim (i : V) : ∃ z, Tendsto (fun t => x t i) atTop (𝓝 z) := by
    let f := fun t => x (max t 0) i
    have eq : f =ᶠ[atTop] fun t => x t i := by
      filter_upwards [eventually_ge_atTop 0] with t ht using by simp [f, ht]
    rcases hc with hc | hc
    · have hm : Monotone f := by
        intro s t hst
        have hd := sub_nonneg.mpr (max_le_max hst (le_refl (0 : ℝ)))
        have hi : x 0 ≤ x (0 + (max t 0 - max s 0)) := by
          rw [hc, zero_add]
          exact (hb _ hd).1
        have hst' := N.compare_sol hx (shift _ hd) (hpos 0 le_rfl) hi _ (le_max_right s 0) i
        simpa [f] using hst'
      exact ⟨_, (tendsto_atTop_ciSup hm ⟨h i, forall_mem_range.mpr fun t =>
        (hb _ (le_max_right t 0)).2 i⟩).congr' eq⟩
    · have hm : Antitone f := by
        intro s t hst
        have hd := sub_nonneg.mpr (max_le_max hst (le_refl (0 : ℝ)))
        have hi : x (0 + (max t 0 - max s 0)) ≤ x 0 := by
          rw [hc, zero_add]
          exact (hb _ hd).2
        have hst' := N.compare_sol (shift _ hd) hx (hpos _ (add_nonneg le_rfl hd)) hi _
          (le_max_right s 0) i
        simpa [f] using hst'
      exact ⟨_, (tendsto_atTop_ciInf hm ⟨l i, forall_mem_range.mpr fun t =>
        (hb _ (le_max_right t 0)).1 i⟩).congr' eq⟩
  choose z hz using hlim
  have hzt := tendsto_pi_nhds.mpr hz
  have hzpos (i) : 0 < z i := (hl i).trans_le (ge_of_tendsto (hz i)
    ((eventually_ge_atTop 0).mono fun t ht => (hb t ht).1 i))
  have hze := apply_eq_zero_of_tendsto (F := N.field r k)
    (fun t ht => (hx t ht).hasDerivWithinAt) (N.smooth r k).continuous.continuousAt hzt
  rwa [(N.existsUnique_positive_equilibrium hr hr' hk).unique ⟨hp, he⟩ ⟨hzpos, hze⟩]

private lemma squeeze_positive (hr : ∀ i, 0 ≤ r i) (hr' : 0 < ∑ i, r i) (hk : 0 < k)
    (hp : ∀ i, 0 < e i) (he : N.field r k e = 0) {x : ℝ → V → ℝ}
    (hx : N.Sol r k x) (hx₀ : ∀ i, 0 < x 0 i) : Tendsto x atTop (𝓝 e) := by
  let := N.connected.nonempty
  obtain ⟨i, _, hi⟩ := Finset.univ.exists_min_image (fun j => x 0 j / e j) Finset.univ_nonempty
  obtain ⟨j, _, hj⟩ := Finset.univ.exists_max_image (fun j => x 0 j / e j) Finset.univ_nonempty
  let a := min (x 0 i / e i) 1
  let b := max (x 0 j / e j) 1
  have ha : 0 < a := lt_min (div_pos (hx₀ _) (hp _)) zero_lt_one
  have ha' : a ∈ Icc (0 : ℝ) 1 := ⟨ha.le, min_le_right _ _⟩
  have hb : 1 ≤ b := le_max_right _ _
  have hl : a • e ≤ x 0 := fun m => (le_div_iff₀ (hp m)).mp
    ((min_le_left _ _).trans (hi m (Finset.mem_univ _)))
  have hu : x 0 ≤ b • e := fun m => (div_le_iff₀ (hp m)).mp
    ((hj m (Finset.mem_univ _)).trans (le_max_left _ _))
  have hpos (m) : 0 < (a • e) m := mul_pos ha (hp m)
  obtain ⟨y, hy, hyb, hys⟩ := N.solve_box hr hk he ha' hb (left_mem_Icc.mpr (hl.trans hu))
  obtain ⟨z, hz, hzb, hzs⟩ := N.solve_box hr hk he ha' hb (right_mem_Icc.mpr (hl.trans hu))
  have hy' := N.corner_limit hr hr' hk hp he hpos hys hyb (.inl hy)
  have hz' := N.corner_limit hr hr' hk hp he hpos hzs hzb (.inr hz)
  refine tendsto_pi_nhds.mpr fun m => (tendsto_pi_nhds.mp hy' m).squeeze'
    (tendsto_pi_nhds.mp hz' m) ?_ ?_
  · filter_upwards [eventually_ge_atTop 0] with t ht
    exact N.compare_sol hys hx (by rw [hy]; exact fun l => (hpos l).le) (hy.le.trans hl) t ht m
  · filter_upwards [eventually_ge_atTop 0] with t ht
    exact N.compare_sol hx hzs (fun l => (hx₀ l).le) (hu.trans hz.ge) t ht m

omit [Fintype V] in
private lemma upper_box [Finite V] (N : StreamNetwork V) (hp : ∀ i, 0 < e i)
    {p : V → ℝ} (hp₀ : 0 ≤ p) :
    ∃ b : ℝ, 1 ≤ b ∧ p ∈ Icc ((0 : ℝ) • e) (b • e) := by
  let := Fintype.ofFinite V
  let := N.connected.nonempty
  obtain ⟨i, _, hi⟩ := Finset.univ.exists_max_image (fun j => p j / e j) Finset.univ_nonempty
  exact ⟨max (p i / e i) 1, le_max_right _ _, by simpa using hp₀,
    fun j => (div_le_iff₀ (hp j)).mp ((hi j (Finset.mem_univ _)).trans (le_max_left _ _))⟩

private lemma attract (hr : ∀ i, 0 ≤ r i) (hr' : 0 < ∑ i, r i) (hk : 0 < k)
    (hp : ∀ i, 0 < e i) (he : N.field r k e = 0) {x : ℝ → V → ℝ}
    (hx : IsIntegralCurveOn x (fun _ => N.field r k) (Ici 0)) (hx₀ : 0 ≤ x 0) (hne : x 0 ≠ 0) :
    Tendsto x atTop (𝓝 e) := by
  obtain ⟨b, hb, hxbox⟩ := N.upper_box hp hx₀
  have hnn (t : ℝ) (ht : 0 ≤ t) : 0 ≤ x t := by
    have hmem := mapsTo_Icc_of_inward (hxbox.1.trans hxbox.2) (N.smooth r k).locallyLipschitz
      (N.inward hr hk he ⟨le_rfl, zero_le_one⟩ hb) (hx.mono Icc_subset_Ici_self) hxbox
      (right_mem_Icc.mpr ht)
    simpa using hmem.1
  -- At an interior zero the derivative vanishes. Thus a zero spreads across the graph.
  -- Continuity supplies a positive time before the whole state could vanish.
  have hnear : ∀ᶠ t in 𝓝[>] (0 : ℝ), x t ≠ 0 :=
    ((hx.continuousOn 0 self_mem_Ici).mono Ioi_subset_Ici_self).eventually (eventually_ne_nhds hne)
  have hright : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨s, hs, hxs⟩ := (hright.and hnear).exists
  have hd (t : ℝ) (ht : 0 < t) : HasDerivAt x (N.field r k (x t)) t :=
    (hx t ht.le).hasDerivAt (Ici_mem_nhds ht)
  have hpos (i) : 0 < x s i := by
    refine (hnn s (le_of_lt hs) i).lt_of_ne ?_
    intro hi
    apply hxs
    symm
    refine N.propagate (hnn s (le_of_lt hs)) hi fun j hj => ?_
    have hm : IsLocalMin (fun t => x t j) s := by
      filter_upwards [Ici_mem_nhds hs] with t ht using hj.ge.trans (hnn t ht j)
    have hz := hm.hasDerivAt_eq_zero (hasDerivAt_pi.mp (hd s hs) j)
    have hj' : x s j = 0 := hj.symm
    have hmj : N.movement (x s) j = 0 := by simpa [field, hj'] using hz
    rw [hmj]
    simp [movement]
  have hshift : N.Sol r k (fun t => x (t + s)) :=
    fun t ht => (hd _ (add_pos_of_nonneg_of_pos ht hs)).comp_add_const t s
  have ht := N.squeeze_positive hr hr' hk hp he hshift (by simpa using hpos)
  simpa [Function.comp_def] using ht.comp (tendsto_atTop_add_const_right atTop (-s) tendsto_id)

private lemma stable (hr : ∀ i, 0 ≤ r i) (hk : 0 < k) (hp : ∀ i, 0 < e i)
    (he : N.field r k e = 0) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ (t : ℝ), 0 ≤ t → ∀ x : ℝ → V → ℝ,
      IsIntegralCurveOn x (fun _ => N.field r k) (Icc 0 t) →
      dist (x 0) e < δ → dist (x t) e < ε := by
  have hsmall : ∀ᶠ d : ℝ in 𝓝[>] 0, dist (d • e) 0 < ε := by
    have hc : Continuous (fun d : ℝ => dist (d • e) 0) := by fun_prop
    exact (hc.continuousWithinAt.eventually (gt_mem_nhds (by simpa using hε)))
  obtain ⟨d, hd, hd', hsmall'⟩ := ((show ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t from self_mem_nhdsWithin).and
    ((eventually_lt_nhds (zero_lt_one' ℝ) |>.filter_mono nhdsWithin_le_nhds).and hsmall)).exists
  have hl (i) : ((1 - d) • e) i < e i := mul_lt_of_lt_one_left (hp i) (sub_lt_self _ hd)
  have hu (i) : e i < ((1 + d) • e) i := lt_mul_of_one_lt_left (hp i) (lt_add_of_pos_right _ hd)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (pi_Icc_mem_nhds hl hu)
  refine ⟨δ, hδ, fun t ht x hx h₀ => ?_⟩
  have hmem := hball (show x 0 ∈ Metric.ball e δ from h₀)
  have hxt := mapsTo_Icc_of_inward (hmem.1.trans hmem.2) (N.smooth r k).locallyLipschitz
    (N.inward hr hk he ⟨sub_nonneg.mpr hd'.le, sub_le_self _ (le_of_lt hd)⟩
      (le_add_of_nonneg_right (le_of_lt hd))) hx hmem (right_mem_Icc.mpr ht)
  refine (dist_pi_lt_iff hε).mpr fun i => ?_
  have hdi := (dist_pi_lt_iff hε).mp hsmall' i
  have hli := hxt.1 i
  have hui := hxt.2 i
  simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Real.dist_eq, sub_zero, abs_lt] at *
  constructor <;> linarith

/-- On a stream network with finitely many patches, nonnegative growth rates of positive
sum and positive common carrying capacity, the positive equilibrium is globally
asymptotically stable on the nonnegative orthant minus zero. Global solutions exist from
every nonnegative state, every forward solution from a nonzero such state converges,
and Lyapunov stability holds on finite segments.

Source: [T. D. Nguyen et al., *Impact of resource distributions on the competition of species
in stream environment* (Lemma 2.1, numbering of
arXiv:2306.05555) (not read; unverified)][nguyen2023stream]. -/
theorem globallyAsymptoticallyStable (hr : ∀ i, 0 ≤ r i) (hr' : 0 < ∑ i, r i) (hk : 0 < k)
    (hp : ∀ i, 0 < e i) (he : N.field r k e = 0) :
    (∀ p : V → ℝ, 0 ≤ p → ∃ x : ℝ → V → ℝ, x 0 = p ∧
      IsIntegralCurveOn x (fun _ => N.field r k) (Ici 0)) ∧
    (∀ x : ℝ → V → ℝ, IsIntegralCurveOn x (fun _ => N.field r k) (Ici 0) →
      0 ≤ x 0 → x 0 ≠ 0 → Tendsto x atTop (𝓝 e)) ∧
    ∀ ε > 0, ∃ δ > 0, ∀ (t : ℝ), 0 ≤ t → ∀ x : ℝ → V → ℝ,
      IsIntegralCurveOn x (fun _ => N.field r k) (Icc 0 t) →
      dist (x 0) e < δ → dist (x t) e < ε := by
  refine ⟨?_, fun _ => N.attract hr hr' hk hp he, N.stable hr hk hp he⟩
  intro p h
  obtain ⟨b, hb, hbox⟩ := N.upper_box hp h
  obtain ⟨x, hx₀, _, hx⟩ := N.solve_box hr hk he ⟨le_rfl, zero_le_one⟩ hb hbox
  exact ⟨x, hx₀, fun t ht => (hx t ht).hasDerivWithinAt⟩

end MathlibExt.Biology.Ecology.StreamNetwork
