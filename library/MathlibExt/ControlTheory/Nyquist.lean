/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.Topology.MetricSpace.UniformConvergence
public import MathlibExt.Topology.Inside
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.Topology.Algebra.Polynomial

/-!
# The arcs of the Nyquist contour

The trace suffices for enclosure. For the change in argument we parametrize a right
semicircle from bottom to top, factoring off the pole before choosing an argument.
-/

@[expose] public section

open Bornology Complex Filter Polynomial Set Topology
open scoped Real

namespace ControlTheory.Nyquist

/-- Trace of the Nyquist contour with centres `P` on the imaginary axis. The right half of
`‖z‖ = R` closes the vertical segment with each open radius-`r` interval about a centre
replaced by a right semicircle. The formula takes the union of these pieces even for
radii where the semicircles overlap.

Source: [K. J. Åström and R. M. Murray, *Feedback Systems: An Introduction for Scientists
and Engineers* (§10.2, Fig. 10.4) (not read; unverified)][astrom2021feedback]. -/
def contour (P : Set ℂ) (R r : ℝ) : Set ℂ :=
  {z | 0 ≤ z.re ∧ (‖z‖ = R ∨ (∃ p ∈ P, dist z p = r) ∨
    (z.re = 0 ∧ ‖z‖ ≤ R ∧ ∀ p ∈ P, r ≤ dist z p))}

private theorem inside_of_strict {P : Set ℂ} (hP : P.Finite) {R r : ℝ} {z : ℂ}
    (hz : 0 < z.re) (hR : ‖z‖ < R) (hr : ∀ p ∈ P, r < dist z p) :
    z ∈ (contour P R r).inside := by
  let U := {w : ℂ | 0 < w.re ∧ ‖w‖ < R ∧ ∀ p ∈ P, r < dist w p}
  have ho : IsOpen U := by
    refine isOpen_iff_mem_nhds.mpr ?_
    rintro w ⟨hw, hR', hr'⟩
    have hh : ∀ᶠ y in 𝓝 w, ∀ p ∈ P, r < dist y p :=
      (eventually_all_finite hP).mpr fun p hp =>
        (continuousAt_id.dist continuousAt_const).eventually (lt_mem_nhds (hr' p hp))
    exact (continuous_re.continuousAt.eventually (lt_mem_nhds hw)).and
      ((continuous_norm.continuousAt.eventually (gt_mem_nhds hR')).and hh)
  have hz' : z ∉ contour P R r := by
    rintro ⟨-, h | ⟨p, hp, he⟩ | ⟨he, -⟩⟩
    · exact hR.ne h
    · exact (hr p hp).ne' he
    · exact hz.ne' he
  refine ⟨hz', (Metric.isBounded_ball (x := (0 : ℂ)) (r := R)).subset ?_⟩
  have hu : U ⊆ Metric.ball 0 R := fun w hw => mem_ball_zero_iff.mpr hw.2.1
  refine Subset.trans (isPreconnected_connectedComponentIn.subset_of_closure_inter_subset ho
    ⟨z, mem_connectedComponentIn hz', hz, hR, hr⟩ ?_) hu
  rintro w ⟨hw, hc⟩
  have hn : w ∉ contour P R r := connectedComponentIn_subset _ _ hc
  have ha : 0 ≤ w.re := le_on_closure (s := U) (fun _ h => h.1.le) continuousOn_const
    continuous_re.continuousOn hw
  have hb : ‖w‖ ≤ R := le_on_closure (s := U) (fun _ h => h.2.1.le) continuous_norm.continuousOn
    continuousOn_const hw
  have hd (p) (hp : p ∈ P) : r ≤ dist w p :=
    le_on_closure (s := U) (fun _ h => (h.2.2 p hp).le) continuousOn_const
      (continuous_id.dist continuous_const).continuousOn hw
  exact ⟨ha.lt_of_ne (fun e => hn ⟨ha, .inr (.inr ⟨e.symm, hb, hd⟩)⟩),
    hb.lt_of_ne (fun e => hn ⟨ha, .inl e⟩), fun p hp =>
      (hd p hp).lt_of_ne (fun e => hn ⟨ha, .inr (.inl ⟨p, hp, e.symm⟩)⟩)⟩

private theorem re_pos_of_inside {P : Set ℂ} {R r : ℝ} {z : ℂ}
    (hz : z ∈ (contour P R r).inside) : 0 < z.re := by
  by_contra! h
  -- The ray to the left would lie in the same complementary component as `z`.
  let f : ℝ → ℂ := fun t => z - t
  have hs : f '' Ici 0 ⊆ (contour P R r)ᶜ := by
    rintro _ ⟨t, ht, rfl⟩ hc
    have hle : 0 ≤ z.re - t := by simpa [f] using hc.1
    have : t = 0 := le_antisymm (by linarith) ht
    exact hz.1 (by simpa [this, f] using hc)
  have hc : IsPreconnected (f '' Ici 0) :=
    isPreconnected_Ici.image f (by fun_prop : Continuous f).continuousOn
  have hm : z ∈ f '' Ici 0 := ⟨0, le_rfl, by simp [f]⟩
  obtain ⟨B, hB⟩ := (hz.2.subset (hc.subset_connectedComponentIn hm hs)).exists_norm_le
  have hle := (abs_re_le_norm (f (|B| + 1))).trans
    (hB _ ⟨|B| + 1, show 0 ≤ |B| + 1 by positivity, rfl⟩)
  simp only [f, sub_re, ofReal_re] at hle
  linarith [(abs_le.mp hle).1, le_abs_self B]

/-- A limit at infinity gives uniform convergence on the large arc, in fact for every
angle. In particular, a zero limit sends the whole arc uniformly to the origin. -/
theorem tendstoUniformly_largeArc {L : ℂ → ℂ} {l : ℂ} (h : Tendsto L (cobounded ℂ) (𝓝 l)) :
    TendstoUniformly (fun R θ => L (circleMap 0 R θ)) (fun _ => l) atTop := by
  refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
  obtain ⟨B, -, hB⟩ := hasBasis_cobounded_norm.eventually_iff.mp (Metric.tendsto_nhds.mp h ε hε)
  filter_upwards [eventually_ge_atTop B] with R hR θ
  rw [dist_comm]
  exact hB (by simpa only [mem_ofPred_eq, norm_circleMap_zero] using hR.trans (le_abs_self R))

private theorem exists_limit {n d : ℂ[X]} (h : n.degree ≤ d.degree) :
    ∃ l, Tendsto (fun z => n.eval z / d.eval z) (cobounded ℂ) (𝓝 l) := by
  rcases h.eq_or_lt with he | hl
  · refine ⟨n.leadingCoeff / d.leadingCoeff, ?_⟩
    have hdiv := (isEquivalent_cobounded_leading_monomial (P := n)).div
      (isEquivalent_cobounded_leading_monomial (P := d))
    apply hdiv.tendsto_nhds_iff.mpr
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ne_cobounded (0 : ℂ)] with z hz
    simp only [Pi.div_apply, natDegree_eq_of_degree_eq he, mul_div_mul_right _ _ (pow_ne_zero _ hz)]
  · exact ⟨0, (isLittleO_cobounded_of_degree_lt hl).tendsto_div_nhds_zero⟩

private theorem smallArc {n d : ℂ[X]} {p : ℂ} (hd : d ≠ 0) (hn : n.eval p ≠ 0) :
    let L := fun z => n.eval z / d.eval z
    let k := d.rootMultiplicity p
    ∃ A : ℝ → ℝ → ℝ, (∀ᶠ r in 𝓝[>] 0, Continuous (A r) ∧ ∀ θ,
      L (circleMap p r θ) ≠ 0 ∧
      circleMap 0 ‖L (circleMap p r θ)‖ (A r θ) = L (circleMap p r θ)) ∧
      Tendsto (fun r => A r (π / 2) - A r (-(π / 2))) (𝓝[>] 0) (𝓝 (-(k : ℝ) * π)) := by
  intro L k
  obtain ⟨q, hq, hnd⟩ := d.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hd p
  have hq0 : q.eval p ≠ 0 := fun h => hnd (dvd_iff_isRoot.mpr h)
  -- Normalize the regular factor to 1 at the pole to avoid the branch cut.
  let c := n.eval p / q.eval p
  let u := fun z => n.eval z / q.eval z / c
  have hc : c ≠ 0 := div_ne_zero hn hq0
  have hu : u p = 1 := div_self hc
  have hcont (z) (hz : q.eval z ≠ 0) : ContinuousAt u z :=
    (n.continuous.continuousAt.div q.continuous.continuousAt hz).div_const c
  have hslit : u p ∈ slitPlane := hu ▸ one_mem_slitPlane
  have hlocal : ∀ᶠ z in 𝓝 p, ContinuousAt u z ∧ u z ∈ slitPlane :=
    ((q.continuous.continuousAt.eventually_ne hq0).mono hcont).and
      ((hcont p hq0).eventually (isOpen_slitPlane.mem_nhds hslit))
  let A := fun (r θ : ℝ) => (u (circleMap p r θ)).arg + c.arg - k * θ
  refine ⟨A, ?_, ?_⟩
  · obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hlocal
    refine (nhdsGT_basis (0 : ℝ)).eventually_iff.mpr ⟨δ, hδ, ?_⟩
    intro r hr
    have hall (θ : ℝ) : ContinuousAt u (circleMap p r θ) ∧ u (circleMap p r θ) ∈ slitPlane :=
      hball ((Metric.mem_sphere.mp (circleMap_mem_sphere p hr.1.le θ)).trans_lt hr.2)
    constructor
    · refine continuous_iff_continuousAt.mpr fun θ => ?_
      have ha : ContinuousAt (fun t => arg (u (circleMap p r t))) θ :=
        ((continuousAt_arg (hall θ).2).comp (hall θ).1).comp (continuous_circleMap p r).continuousAt
      exact (ha.add continuousAt_const).sub (continuousAt_const.mul continuousAt_id)
    · intro θ
      have hL : L (circleMap p r θ) = u (circleMap p r θ) * c / circleMap 0 r θ ^ k := by
        have he : d.eval (circleMap p r θ) = circleMap 0 r θ ^ k * q.eval (circleMap p r θ) := by
          conv_lhs => rw [hq, eval_mul, eval_pow, eval_sub, eval_X, eval_C, circleMap_sub_center]
        dsimp only [L, u]
        rw [div_mul_cancel₀ _ hc, div_div, he, mul_comm]
      constructor
      · rw [hL]
        exact div_ne_zero (mul_ne_zero (slitPlane_ne_zero (hall θ).2) hc)
          (pow_ne_zero _ (circleMap_ne_center hr.1.ne'))
      · dsimp only [A]
        rw [hL, norm_div, norm_mul, norm_pow, norm_circleMap_zero, abs_of_pos hr.1,
          ← circleMap_zero_div, ← circleMap_zero_mul, circleMap_zero_norm_arg,
          circleMap_zero_norm_arg, ← circleMap_zero_pow]
  · have ht (θ : ℝ) : Tendsto (fun r => A r θ) (𝓝[>] 0) (𝓝 (arg (u p) + c.arg - k * θ)) := by
      have hm : Tendsto (fun r => circleMap p r θ) (𝓝[>] 0) (𝓝 p) := by
        have h : Continuous (fun r => circleMap p r θ) := by unfold circleMap; fun_prop
        simpa using (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      exact (((continuousAt_arg hslit).tendsto.comp ((hcont p hq0).tendsto.comp hm)).add_const
        c.arg).sub_const _
    convert (ht (π / 2)).sub (ht (-(π / 2))) using 2
    ring

private theorem eventually_separated {S P : Set ℂ} (hS : S.Finite) (hP : P.Finite) :
    ∀ᶠ t in (atTop : Filter ℝ) ×ˢ 𝓝[>] (0 : ℝ), ∀ z ∈ S,
      ‖z‖ + t.2 < t.1 ∧ ∀ p ∈ P, z ≠ p → 2 * t.2 < dist z p := by
  refine (eventually_all_finite hS).mpr fun z _ => ?_
  have hsmall : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ p ∈ P, z ≠ p → 2 * r < dist z p := by
    refine (eventually_all_finite hP).mpr fun p _ => ?_
    by_cases he : z = p
    · exact .of_forall fun _ h => (h he).elim
    have hpos := dist_pos.mpr he
    filter_upwards [(eventually_lt_nhds (half_pos hpos)).filter_mono nhdsWithin_le_nhds]
      with r hr _
    linarith
  filter_upwards [(eventually_gt_atTop (‖z‖ + 1)).prod_mk
    (((eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds).and hsmall)] with t ht
  exact ⟨(add_lt_add_right ht.2.1 _).trans ht.1, ht.2.2⟩

/-- **Nyquist arcs and enclosure.** Let `L = n/d` be proper and in lowest terms over `ℝ`,
with `d + n ≠ 0`. Write `N,D` for the complexifications and `P` for the imaginary-axis
roots of `D`. The limit of `L` at infinity exists and is approached uniformly in angle
on the closing arc (indeed on the full circle). In particular, if the limit is zero the
image of the arc converges uniformly to the origin.
At each `p ∈ P` of multiplicity `k`, the image of a sufficiently small circle is nonzero
and admits a continuous argument in the angular parameter. Its increment from `-π/2` to
`π/2` along the right indentation tends to `-kπ` as the radius tends to zero from above.
For all sufficiently large outer and sufficiently small positive inner radii the indentations
are separated and lie within the outer circle. Among the poles of `L` and the zeros of
`1 + L`, exactly the points of positive real part are inside the contour.

Source: the contour, zero-limit case and enclosure of right half-plane poles are credited
by the roadmap to [K. J. Åström and R. M. Murray, *Feedback Systems: An Introduction for
Scientists and Engineers* (§10.2, pp. 10-5, 10-14) (not read; unverified)][astrom2021feedback].
The uniform limit, argument increment and exact enclosure are derived here. -/
theorem arcs_and_enclosure {n d : ℝ[X]} (hproper : n.degree ≤ d.degree)
    (hcop : IsCoprime n d) (hsum : d + n ≠ 0) :
    let N := n.map (algebraMap ℝ ℂ)
    let D := d.map (algebraMap ℝ ℂ)
    let L := fun z => N.eval z / D.eval z
    let P := {p : ℂ | p.re = 0 ∧ D.IsRoot p}
    (∃ l, Tendsto L (cobounded ℂ) (𝓝 l) ∧
      TendstoUniformly (fun R θ => L (circleMap 0 R θ)) (fun _ => l) atTop) ∧
    (∀ p ∈ P, ∃ A : ℝ → ℝ → ℝ, (∀ᶠ r in 𝓝[>] 0, Continuous (A r) ∧ ∀ θ,
      L (circleMap p r θ) ≠ 0 ∧
      circleMap 0 ‖L (circleMap p r θ)‖ (A r θ) = L (circleMap p r θ)) ∧
      Tendsto (fun r => A r (π / 2) - A r (-(π / 2))) (𝓝[>] 0)
        (𝓝 (-(D.rootMultiplicity p : ℝ) * π))) ∧
    ∀ᶠ t in (atTop : Filter ℝ) ×ˢ 𝓝[>] (0 : ℝ),
      (∀ p ∈ P, ‖p‖ + t.2 < t.1 ∧ ∀ q ∈ P, p ≠ q → 2 * t.2 < dist p q) ∧
      ∀ z, D.IsRoot z ∨ 1 + L z = 0 → (z ∈ (contour P t.1 t.2).inside ↔ 0 < z.re) := by
  intro N D L P
  have hd : d ≠ 0 := by
    rintro rfl
    rw [degree_zero, le_bot_iff, degree_eq_bot] at hproper
    exact hsum (by simp [hproper])
  have hD : D ≠ 0 := Polynomial.map_ne_zero hd
  have hDN : D + N ≠ 0 := by
    rw [← Polynomial.map_add]
    exact Polynomial.map_ne_zero hsum
  have hp : N.degree ≤ D.degree := by simpa only [N, D, degree_map] using hproper
  obtain ⟨l, hl⟩ := exists_limit hp
  refine ⟨⟨l, hl, tendstoUniformly_largeArc hl⟩, ?_, ?_⟩
  · intro p h
    have hn : N.eval p ≠ 0 ∨ D.eval p ≠ 0 := by
      simpa only [N, D, eval_map, aeval_def] using aeval_ne_zero_of_isCoprime hcop p
    exact smallArc hD (hn.resolve_right (not_not.mpr h.2))
  · let S := {z | D.IsRoot z} ∪ {z | (D + N).IsRoot z}
    have hS : S.Finite := (finite_setOfPred_isRoot hD).union (finite_setOfPred_isRoot hDN)
    have hP : P.Finite := (finite_setOfPred_isRoot hD).subset fun _ h => h.2
    filter_upwards [eventually_separated hS hP, tendsto_snd.eventually
      (eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0))] with t ht hr
    refine ⟨fun p hp => ht p (.inl hp.2), fun z hz => ⟨re_pos_of_inside, fun hpos => ?_⟩⟩
    have hzS : z ∈ S := by
      rcases hz with h | h
      · exact .inl h
      by_cases he : D.eval z = 0
      · exact .inl he
      right
      rw [mem_ofPred_eq, IsRoot.def, eval_add]
      dsimp only [L] at h
      rwa [← div_self he, ← add_div, div_eq_zero_iff, or_iff_left he] at h
    obtain ⟨hR, hsep⟩ := ht z hzS
    have hr' : 0 < t.2 := hr
    apply inside_of_strict hP hpos (by linarith)
    intro p hp
    have hne : z ≠ p := fun he => hpos.ne' (he ▸ hp.1)
    linarith [hsep p hp hne]

end ControlTheory.Nyquist
