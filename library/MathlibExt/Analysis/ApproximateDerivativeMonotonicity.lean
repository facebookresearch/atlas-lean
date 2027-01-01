/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Order.Monotone.Basic
public import Mathlib.Topology.Order.Basic

import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Approximate increase on the right

Suppose that a function drops between two endpoints. At any intermediate level, tilt the
cumulative mass of its superlevel set by subtracting a linear function of slope strictly
between zero and one. A maximum of the tilted function is an interior point at that level:
approximate continuity would give too much mass on the right at a higher value, and too
little on the left at a lower value.

Starting from this point, `cut_thin` reserves a short interval and bounds the density beyond
its right endpoint. A strict increase within the interval lets `refine_interval` repeat the
construction at a higher level and a smaller slope. At the common point of the nested
intervals, approximate continuity puts the function above all the preceding levels.
Adding the bounds on consecutive intervals then contradicts positive upper right density
of strict increases. The superlevel sets need not be assumed measurable: each cut splits
outer measure along a measurable half-line.

## References

- [K. Beanland, P. D. Humke and T. Richards, *On Scottish Book Problem 157*][beanland2016scottish].
-/

@[expose] public section

namespace MathlibExt.Analysis.ScottishBook157Wanted

/-- **Right density zero at the origin.** A set $S \subseteq \mathbb{R}$ has right-hand density
$0$ at $0$ if the Lebesgue outer measure of $S \cap (0, \delta]$, divided by $\delta$, tends to
$0$ as $\delta \to 0^+$. -/
def HasZeroDensityAtRight (S : Set ℝ) : Prop :=
  Filter.Tendsto (fun δ => (MeasureTheory.volume (S ∩ Set.Ioc 0 δ)).toReal / δ)
    (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)

/-- **Approximate continuity.** A function $f \colon \mathbb{R} \to \mathbb{R}$ is approximately
continuous at $x$ if, for every $\varepsilon > 0$, the exceptional set
$S_\varepsilon = \{y : \varepsilon \le |f(y) - f(x)|\}$ has density $0$ at $x$. The Lebesgue
outer measure of $S_\varepsilon \cap (x - \delta, x + \delta)$, divided by $2\delta$, tends to
$0$ as $\delta \to 0^+$. -/
def ApproxContinuousAt (f : ℝ → ℝ) (x : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    Filter.Tendsto
      (fun δ => (MeasureTheory.volume ({y | ε ≤ |f y - f x|} ∩ Set.Ioo (x - δ) (x + δ))).toReal /
        (2 * δ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)

/-- **Positive upper right approximate derivative.** The upper right-hand approximate derivative
of $f \colon \mathbb{R} \to \mathbb{R}$ at $x$ is positive: there are $a > 0$ and $\varepsilon > 0$
such that for every $\delta > 0$ there is $\delta' \in (0, \delta]$ for which the Lebesgue outer
measure of $\{h \in (0, \delta'] : (f(x + h) - f(x))/h > a\}$ is at least $\varepsilon \delta'$.

Equivalently, the approximate upper limit of the difference quotient $(f(x + h) - f(x))/h$ as
$h \to 0^+$, which neglects sets of $h$ of right density $0$ at $0$, is positive. -/
def HasPositiveUpperRightApproxDeriv (f : ℝ → ℝ) (x : ℝ) : Prop :=
  ∃ a : ℝ, 0 < a ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ δ : ℝ, 0 < δ →
    ∃ δ' : ℝ, 0 < δ' ∧ δ' ≤ δ ∧
      ε ≤ (MeasureTheory.volume {h | h ∈ Set.Ioc 0 δ' ∧
        a < (f (x + h) - f x) / h}).toReal / δ'

open Set Filter MeasureTheory
open scoped Topology

private noncomputable def mass (s : Set ℝ) (a b : ℝ) : ℝ := volume.real (s ∩ Ioc a b)

private lemma mass_add (s : Set ℝ) {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    mass s a b + mass s b c = mass s a c := by
  have hleft : (s ∩ Ioc a c) ∩ Iic b = s ∩ Ioc a b := by
    ext x
    simp only [mem_inter_iff, mem_Ioc, mem_Iic]
    grind
  have hright : (s ∩ Ioc a c) \ Iic b = s ∩ Ioc b c := by
    ext x
    simp only [Set.mem_sdiff, mem_inter_iff, mem_Ioc, mem_Iic]
    grind
  simpa only [mass, hleft, hright] using
    (measureReal_inter_add_sdiff (μ := volume) (s := s ∩ Ioc a c) (measurableSet_Iic (a := b))
      (measure_ne_top_of_subset inter_subset_right (by simp)))

private lemma mass_nonneg (s : Set ℝ) (a b : ℝ) : 0 ≤ mass s a b := measureReal_nonneg

private lemma mass_le_length (s : Set ℝ) {a b : ℝ} (hab : a ≤ b) : mass s a b ≤ b - a := by
  rw [← Real.volume_real_Ioc_of_le hab]
  exact measureReal_mono inter_subset_right (by simp)

private lemma mass_mono {s t : Set ℝ} (hst : s ⊆ t) (a b : ℝ) : mass s a b ≤ mass t a b :=
  measureReal_mono (inter_subset_inter_left _ hst)
    (measure_ne_top_of_subset inter_subset_right (by simp))

private lemma continuousOn_mass (s : Set ℝ) (a : ℝ) : ContinuousOn (mass s a) (Ici a) := by
  apply (LipschitzOnWith.of_dist_le' (K := 1) ?_).continuousOn
  intro x hx y hy
  simp only [one_mul, Real.dist_eq]
  obtain hxy | hyx := le_total x y
  · have hadd := mass_add s hx hxy
    rw [abs_of_nonpos (sub_nonpos.mpr hxy)]
    rw [abs_le]
    constructor <;> linarith [mass_nonneg s x y, mass_le_length s hxy]
  · have hadd := mass_add s hy hyx
    rw [abs_of_nonneg (sub_nonneg.mpr hyx), abs_le]
    constructor <;> linarith [mass_nonneg s y x, mass_le_length s hyx]

-- A short interval touching x lies in the symmetric neighborhood of twice its length.
private lemma small_exception {f : ℝ → ℝ} {x e q : ℝ} (hc : ApproxContinuousAt f x)
    (he : 0 < e) (hq : 0 < q) : ∃ r > 0, ∀ a b, x ∈ Icc a b → a < b → b - a < r →
      mass {z | e ≤ |f z - f x|} a b < q * (b - a) := by
  obtain ⟨d, hd, hsmall⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    ((hc e he).eventually_lt_const (show 0 < q / 4 by positivity))
  change 0 < d at hd
  refine ⟨d / 2, by positivity, ?_⟩
  intro a b hx hab hlen
  let δ := 2 * (b - a)
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hratio := hsmall (show δ ∈ Ioo 0 d from ⟨hδ, by dsimp [δ]; linarith⟩)
  let s := {z | e ≤ |f z - f x|}
  change volume.real (s ∩ Ioo (x - δ) (x + δ)) / (2 * δ) < q / 4 at hratio
  have hsub : Ioc a b ⊆ Ioo (x - δ) (x + δ) := by
    intro z hz
    obtain ⟨hax, hxb⟩ := hx
    obtain ⟨haz, hzb⟩ := hz
    constructor <;> dsimp [δ] <;> linarith
  have hm := measureReal_mono (inter_subset_inter_right s hsub)
    (μ := volume) (measure_ne_top_of_subset inter_subset_right (by simp))
  apply hm.trans_lt
  have hnum := (div_lt_iff₀ (by positivity : 0 < 2 * δ)).mp hratio
  dsimp [δ] at hnum
  linarith

private def above (f : ℝ → ℝ) (t : ℝ) : Set ℝ := {z | t < f z}

private lemma low_mass {f : ℝ → ℝ} {x t q : ℝ} (hc : ApproxContinuousAt f x)
    (hxt : f x < t) (hq : 0 < q) : ∃ r > 0, ∀ a b, x ∈ Icc a b → a < b → b - a < r →
      mass (above f t) a b < q * (b - a) := by
  obtain ⟨r, hr, h⟩ := small_exception hc (sub_pos.mpr hxt) hq
  refine ⟨r, hr, fun a b hx hab hlen ↦ (mass_mono ?_ a b).trans_lt (h a b hx hab hlen)⟩
  intro z hz
  change t < f z at hz
  exact (sub_le_sub_right hz.le _).trans (le_abs_self _)

private lemma high_mass {f : ℝ → ℝ} {x t q : ℝ} (hc : ApproxContinuousAt f x)
    (htx : t < f x) (hq : q < 1) : ∃ r > 0, ∀ a b, x ∈ Icc a b → a < b → b - a < r →
      q * (b - a) < mass (above f t) a b := by
  obtain ⟨r, hr, h⟩ := small_exception hc (sub_pos.mpr htx) (sub_pos.mpr hq)
  refine ⟨r, hr, ?_⟩
  intro a b hx hab hlen
  let bad := {z | f x - t ≤ |f z - f x|}
  have hcover : Ioc a b ⊆ (above f t ∩ Ioc a b) ∪ (bad ∩ Ioc a b) := by
    intro z hz
    by_cases ht : t < f z
    · exact Or.inl ⟨ht, hz⟩
    · exact Or.inr ⟨by simpa only [bad, mem_ofPred_eq, abs_sub_comm (f z)] using
                        (sub_le_sub_left (le_of_not_gt ht) _).trans (le_abs_self _), hz⟩
  have hfinite : volume ((above f t ∩ Ioc a b) ∪ (bad ∩ Ioc a b)) ≠ ⊤ :=
    measure_ne_top_of_subset (union_subset inter_subset_right inter_subset_right)
      (by simp : volume (Ioc a b) ≠ ⊤)
  have htotal := (measureReal_mono hcover hfinite).trans (measureReal_union_le _ _)
  rw [Real.volume_real_Ioc_of_le hab.le] at htotal
  change b - a ≤ mass (above f t) a b + mass bad a b at htotal
  have hbad : mass bad a b < (1 - q) * (b - a) := h a b hx hab hlen
  linarith

private def thin (s : Set ℝ) (q x b : ℝ) : Prop :=
  ∀ y ∈ Icc x b, mass s x y ≤ q * (y - x)

private lemma thin_level {f : ℝ → ℝ} {x b t q : ℝ} (hc : ApproxContinuousAt f x)
    (hxb : x < b) (hq : q < 1) (h : thin (above f t) q x b) : f x ≤ t := by
  by_contra! ht
  obtain ⟨r, hr, hhigh⟩ := high_mass hc ht hq
  obtain ⟨d, hd, hdr⟩ := exists_between (lt_min hr (sub_pos.mpr hxb))
  have hlen : (x + d) - x < r := by linarith [hdr.trans_le (min_le_left _ _)]
  have hxb' : x + d ≤ b := by linarith [hdr.trans_le (min_le_right _ _)]
  exact (hhigh x (x + d) ⟨le_rfl, by linarith⟩ (by linarith) hlen).not_ge
    (h (x + d) ⟨by linarith, hxb'⟩)

-- A maximum of the tilted cumulative mass controls intervals on both sides.
private lemma contact (s : Set ℝ) {a b q : ℝ} (hab : a ≤ b) : ∃ x ∈ Icc a b,
    (∀ y ∈ Icc a x, q * (x - y) ≤ mass s y x) ∧ thin s q x b := by
  have hcont := ((continuousOn_mass s a).mono (show Icc a b ⊆ Ici a from Icc_subset_Ici_self)).sub
    ((continuous_const.mul continuous_id : Continuous (fun z : ℝ ↦ q * z)).continuousOn)
  obtain ⟨x, hx, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab) hcont
  have hbound (z : ℝ) (hz : z ∈ Icc a b) : mass s a z - q * z ≤ mass s a x - q * x :=
    hmax hz
  refine ⟨x, hx, ?_, ?_⟩
  · intro y hy
    linarith [hbound y ⟨hy.1, hy.2.trans hx.2⟩, mass_add s hy.1 hy.2]
  · intro y hy
    linarith [hbound y ⟨hx.1.trans hy.1, hy.2⟩, mass_add s hx.1 hy.1]

private lemma level_contact {f : ℝ → ℝ} (hc : ∀ x, ApproxContinuousAt f x)
    {a b t q : ℝ} (hab : a < b) (ha : t < f a) (hb : f b < t) (hq : 0 < q) (hq' : q < 1) :
    ∃ x ∈ Ioo a b, f x = t ∧ thin (above f t) q x b := by
  obtain ⟨x, hx, hleft, hright⟩ := contact (above f t) (q := q) hab.le
  have hlower (hax : a < x) : t ≤ f x := by
    by_contra! hsmall
    obtain ⟨r, hr, hm⟩ := low_mass (hc x) hsmall hq
    obtain ⟨d, hd, hdr⟩ := exists_between (lt_min hr (sub_pos.mpr hax))
    have hlen : x - (x - d) < r := by linarith [hdr.trans_le (min_le_left _ _)]
    have had : a ≤ x - d := by linarith [hdr.trans_le (min_le_right _ _)]
    exact (hm (x - d) x ⟨by linarith, le_rfl⟩ (by linarith) hlen).not_ge
      (hleft (x - d) ⟨had, by linarith⟩)
  have hxb : x < b := hx.2.lt_of_ne fun h ↦ by subst b; exact hb.not_ge (hlower hab)
  have hupper := thin_level (hc x) hxb hq' hright
  have hax : a < x := hx.1.lt_of_ne fun h ↦ by subst x; exact ha.not_ge hupper
  exact ⟨x, ⟨hax, hxb⟩, le_antisymm hupper (hlower hax), hright⟩

-- With a slightly larger slope we can start the same right-hand bound arbitrarily near x.
private lemma cut_thin {s : Set ℝ} {x b q Q r : ℝ} (h : thin s q x b) (hxb : x < b)
    (hq : q < Q) (hQ : 0 < Q) (hr : 0 < r) :
    ∃ d ∈ Ioc x b, d - x < r ∧ thin s Q d b := by
  have hpos : 0 < r * (Q - q) / Q := by positivity
  obtain ⟨e, he, he'⟩ := exists_between (lt_min (sub_pos.mpr hxb) hpos)
  have heb : x + e ≤ b := by linarith [he'.trans_le (min_le_left _ _)]
  have heQ := (lt_div_iff₀ hQ).mp (he'.trans_le (min_le_right _ _))
  obtain ⟨d, hd, hleft, hright⟩ := contact s (q := Q) heb
  have hxe : x ≤ x + e := by linarith
  have hxd := hxe.trans hd.1
  refine ⟨d, ⟨lt_of_lt_of_le (by linarith : x < x + e) hd.1, hd.2⟩, ?_, hright⟩
  apply (lt_of_mul_lt_mul_left (a := Q - q) _ (sub_nonneg.mpr hq.le))
  nlinarith [h d ⟨hxd, hd.2⟩, hleft (x + e) ⟨le_rfl, hd.1⟩,
    mass_add s hxe hd.1, mass_nonneg s x (x + e)]

private lemma right_mass {f : ℝ → ℝ} {x : ℝ} (hp : HasPositiveUpperRightApproxDeriv f x) :
    ∃ e > 0, ∀ r > 0, ∃ d ∈ Ioc 0 r, e * d ≤ mass (above f (f x)) x (x + d) := by
  obtain ⟨a, ha, e, he, h⟩ := hp
  refine ⟨e, he, ?_⟩
  intro r hr
  obtain ⟨d, hd, hdr, hm⟩ := h r hr
  let s := above f (f x) ∩ Ioc x (x + d)
  have hsub : {v | v ∈ Ioc 0 d ∧ a < (f (x + v) - f x) / v} ⊆ (fun v ↦ x + v) ⁻¹' s := by
    rintro v ⟨hv, hv'⟩
    have hincr := (lt_div_iff₀ hv.1).mp hv'
    exact ⟨by dsimp [above]; linarith [mul_pos ha hv.1],
      by simpa using hv.1, add_le_add_right hv.2 x⟩
  have hfinite : volume s ≠ ⊤ := measure_ne_top_of_subset inter_subset_right (by simp)
  have hbound := measureReal_mono hsub (by rwa [measure_preimage_add volume x s])
  simp only [measureReal_def, measure_preimage_add] at hbound
  exact ⟨d, ⟨hd, hdr⟩, ((le_div_iff₀ hd).mp hm).trans hbound⟩

private lemma higher_point {f : ℝ → ℝ} {x b : ℝ} (hp : HasPositiveUpperRightApproxDeriv f x)
    (hxb : x < b) : ∃ u ∈ Ioo x b, f x < f u := by
  obtain ⟨e, he, h⟩ := right_mass hp
  obtain ⟨r, hr, hrb⟩ := exists_between (sub_pos.mpr hxb)
  obtain ⟨d, hd, hm⟩ := h r hr
  obtain ⟨u, hu, hxu, hud⟩ := nonempty_of_measureReal_ne_zero ((mul_pos he hd.1).trans_le hm).ne'
  exact ⟨u, ⟨hxu, by linarith [hd.2]⟩, hu⟩

private noncomputable def scale (n : ℕ) : ℝ := 1 / ((n : ℝ) + 2)

private lemma scale_pos (n : ℕ) : 0 < scale n := by unfold scale; positivity

private lemma scale_lt_one (n : ℕ) : scale n < 1 := by
  rw [scale, div_lt_one (by positivity)]
  linarith [Nat.cast_nonneg (α := ℝ) n]

private lemma scale_anti : Antitone scale := by
  intro m n hmn
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 2)

private lemma scale_small {r : ℝ} (hr : 0 < r) : ∃ n, scale n < r := by
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hr
  have hden : (n : ℝ) + 1 ≤ n + 2 := by linarith
  exact ⟨n, (one_div_le_one_div_of_le (by positivity) hden).trans_lt hn⟩

-- At the left endpoint we have a density bound up to the right endpoint.
private def admissible (f : ℝ → ℝ) (n : ℕ) (p : ℝ × ℝ) : Prop :=
  p.1 < p.2 ∧ thin (above f (f p.1)) (scale n / 2) p.1 p.2

private def refines (f : ℝ → ℝ) (n : ℕ) (p v : ℝ × ℝ) : Prop :=
  p.1 < v.1 ∧ v.2 < p.2 ∧ v.2 - p.1 < scale n ∧ f p.1 < f v.1 ∧
    (1 / 2) * (v.2 - p.1) < mass (above f (f p.1 - scale n)) p.1 v.2 ∧
    thin (above f (f p.1)) (scale n) v.2 p.2

private lemma refine_interval {f : ℝ → ℝ} (hc : ∀ x, ApproxContinuousAt f x)
    (hp : ∀ x, HasPositiveUpperRightApproxDeriv f x) {n : ℕ} {p : ℝ × ℝ}
    (h : admissible f n p) : ∃ v, admissible f (n + 1) v ∧ refines f n p v := by
  obtain ⟨x, b⟩ := p
  obtain ⟨hxb, hthin⟩ := h
  change x < b at hxb
  have hpos := scale_pos n
  obtain ⟨r, hr, hhigh⟩ := high_mass (hc x) (sub_lt_self (f x) hpos) (by norm_num : 1 / 2 < (1 : ℝ))
  have hmin := lt_min hr (lt_min hpos (sub_pos.mpr hxb))
  obtain ⟨d, hd, hlen, htail⟩ :=
    cut_thin hthin hxb (show scale n / 2 < scale n by linarith) hpos hmin
  have hdr := hlen.trans_le (min_le_left _ _)
  have hds := hlen.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hdb : d < b := by linarith [hlen.trans_le ((min_le_right _ _).trans (min_le_right _ _))]
  have hfd := thin_level (hc d) hdb (scale_lt_one n) htail
  obtain ⟨u, hu, hfu⟩ := higher_point (hp x) hd.1
  obtain ⟨t, ht, htu⟩ := exists_between hfu
  have hpos' := scale_pos (n + 1)
  obtain ⟨v, hv, hfv, hvthin⟩ := level_contact hc hu.2 htu (hfd.trans_lt ht)
    (half_pos hpos') (by linarith [scale_lt_one (n + 1)] : scale (n + 1) / 2 < 1)
  refine ⟨(v, d), ⟨hv.2, hfv.symm ▸ hvthin⟩, hu.1.trans hv.1, hdb, hds,
    ht.trans_eq hfv.symm, ?_, htail⟩
  exact hhigh x d ⟨le_rfl, hd.1.le⟩ hd.1 hdr

private lemma interval_sequence {f : ℝ → ℝ} (hc : ∀ x, ApproxContinuousAt f x)
    (hp : ∀ x, HasPositiveUpperRightApproxDeriv f x) {a b : ℝ} (hab : a < b) (hba : f b < f a) :
    ∃ p : ℕ → ℝ × ℝ, (∀ n, admissible f n (p n)) ∧ ∀ n, refines f n (p n) (p (n + 1)) := by
  obtain ⟨t, hbt, hta⟩ := exists_between hba
  obtain ⟨x, hx, hfx, hthin⟩ := level_contact hc hab hta hbt (half_pos (scale_pos 0))
    (by linarith [scale_lt_one 0] : scale 0 / 2 < 1)
  let state (n : ℕ) := {p : ℝ × ℝ // admissible f n p}
  have hstep (n : ℕ) (v : state n) : ∃ w : state (n + 1), refines f n v.val w.val := by
    obtain ⟨w, hw, hrel⟩ := refine_interval hc hp v.property
    exact ⟨⟨w, hw⟩, hrel⟩
  choose next hnext using hstep
  let seq : (n : ℕ) → state n := Nat.rec (motive := state) ⟨(x, b), hx.2, hfx.symm ▸ hthin⟩ next
  exact ⟨fun n ↦ (seq n).val, fun n ↦ (seq n).property, fun n ↦ hnext n (seq n)⟩

private lemma nested_point {x b : ℕ → ℝ} (hx : Monotone x) (hb : Antitone b)
    (hxb : ∀ n, x n < b n) : ∃ z, ∀ n, z ∈ Icc (x n) (b n) := by
  have hout (k n : ℕ) : x k ≤ b n :=
    (hx (le_max_left k n)).trans ((hxb _).le.trans (hb (le_max_right k n)))
  have hbdd : BddAbove (range x) := ⟨b 0, fun _ ⟨k, hk⟩ ↦ hk ▸ hout k 0⟩
  exact ⟨⨆ k, x k, fun n ↦ ⟨le_ciSup hbdd n, ciSup_le fun k ↦ hout k n⟩⟩

private lemma above_anti (f : ℝ → ℝ) {s t : ℝ} (hst : s ≤ t) : above f t ⊆ above f s :=
  fun _ hz ↦ hst.trans_lt hz

-- The dense lower levels in the nested intervals force the value at their common point.
private lemma limit_level {f : ℝ → ℝ} {p : ℕ → ℝ × ℝ} {z : ℝ} (hc : ApproxContinuousAt f z)
    (hs : ∀ n, refines f n (p n) (p (n + 1))) (hz : ∀ n, z ∈ Icc (p n).1 (p n).2) (n : ℕ) :
    f (p n).1 ≤ f z := by
  by_contra! hgt
  obtain ⟨t, hzt, htn⟩ := exists_between hgt
  obtain ⟨r, hr, hlow⟩ := low_mass hc hzt (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨j, hj⟩ := scale_small (lt_min hr (sub_pos.mpr htn))
  let k := max n j
  have hscale := (scale_anti (le_max_right n j)).trans_lt hj
  have hmon : Monotone fun i ↦ f (p i).1 := monotone_nat_of_le_succ fun i ↦ (hs i).2.2.2.1.le
  have hvalue : t ≤ f (p k).1 - scale k := by
    linarith [hmon (le_max_left n j), hscale.trans_le (min_le_right _ _)]
  have hm := mass_mono (above_anti f hvalue) (p k).1 (p (k + 1)).2
  have hlength := (hs k).2.2.1.trans (hscale.trans_le (min_le_left _ _))
  have hxb := (hs k).1.trans_le ((hz (k + 1)).1.trans (hz (k + 1)).2)
  exact (hlow _ _ ⟨(hz k).1, (hz (k + 1)).2⟩ hxb hlength).not_ge
    (((hs k).2.2.2.2.1.trans_le hm).le)

private lemma thin_mono {s t : Set ℝ} {x b q Q : ℝ} (hst : s ⊆ t) (hq : q ≤ Q)
    (h : thin t q x b) : thin s Q x b := by
  intro y hy
  exact (mass_mono hst x y).trans
    ((h y hy).trans (mul_le_mul_of_nonneg_right hq (sub_nonneg.mpr hy.1)))

private lemma thin_join {s : Set ℝ} {x b c q : ℝ} (hxb : x ≤ b) (h : thin s q x b)
    (h' : thin s q b c) : thin s q x c := by
  intro y hy
  obtain hyb | hby := le_total y b
  · exact h y ⟨hy.1, hyb⟩
  · linarith [mass_add s hxb hby, h b ⟨hxb, le_rfl⟩, h' y ⟨hby, hy.2⟩]

private lemma bounds_across_intervals {f : ℝ → ℝ} {p : ℕ → ℝ × ℝ} {z : ℝ}
    (ha : ∀ n, admissible f n (p n)) (hs : ∀ n, refines f n (p n) (p (n + 1)))
    (hlevel : ∀ n, f (p n).1 ≤ f z) {n k : ℕ} (hnk : n ≤ k) :
    thin (above f (f z)) (scale n) (p k).1 (p n).2 := by
  have htail : thin (above f (f z)) (scale n) (p k).2 (p n).2 := by
    induction k, hnk using Nat.le_induction with
    | base =>
      intro y hy
      obtain rfl := le_antisymm hy.2 hy.1
      simp [mass]
    | succ j hnj ih =>
      exact thin_join (hs j).2.1.le
        (thin_mono (above_anti f (hlevel j)) (scale_anti hnj) (hs j).2.2.2.2.2) ih
  have hq : scale k / 2 ≤ scale n := by linarith [scale_anti hnk, scale_pos k]
  exact thin_join (ha k).1.le (thin_mono (above_anti f (hlevel k)) hq (ha k).2) htail

private lemma exclude_sequence {f : ℝ → ℝ} (hc : ∀ x, ApproxContinuousAt f x)
    (hp : ∀ x, HasPositiveUpperRightApproxDeriv f x) {p : ℕ → ℝ × ℝ}
    (ha : ∀ n, admissible f n (p n)) (hs : ∀ n, refines f n (p n) (p (n + 1))) : False := by
  have hx : Monotone fun n ↦ (p n).1 := monotone_nat_of_le_succ fun n ↦ (hs n).1.le
  have hb : Antitone fun n ↦ (p n).2 := antitone_nat_of_succ_le fun n ↦ (hs n).2.1.le
  obtain ⟨z, hz⟩ := nested_point hx hb fun n ↦ (ha n).1
  obtain ⟨e, he, hpos⟩ := right_mass (hp z)
  obtain ⟨n, hn⟩ := scale_small (half_pos he)
  have hzb : z < (p n).2 := (hz (n + 1)).2.trans_lt (hs n).2.1
  obtain ⟨d, hd, hmass⟩ := hpos ((p n).2 - z) (sub_pos.mpr hzb)
  obtain ⟨j, hj⟩ := scale_small hd.1
  let k := max n j
  have hthin := bounds_across_intervals ha hs (limit_level (hc z) hs hz) (le_max_left n j)
  have hzd : z ≤ z + d := by linarith [hd.1]
  have hbd : z + d ≤ (p n).2 := by linarith [hd.2]
  have hlen : z - (p k).1 < d := by
    linarith [(hz (k + 1)).2, (hs k).2.2.1, (scale_anti (le_max_right n j)).trans_lt hj]
  have hbound := hthin (z + d) ⟨(hz k).1.trans hzd, hbd⟩
  have hadd := mass_add (above f (f z)) (hz k).1 hzd
  nlinarith [mass_nonneg (above f (f z)) (p k).1 z,
    mul_lt_mul_of_pos_left hlen (scale_pos n), mul_lt_mul_of_pos_right hn hd.1]

/--
**Approximate derivative test for monotonicity (Scottish Book Problem 157).** Let
$f \colon \mathbb{R} \to \mathbb{R}$ be approximately continuous at every point, and suppose that
at every point $x$ the upper right-hand approximate derivative of $f$ is positive. Then $f$ is
monotone nondecreasing.

Source: A. J. (Gus) Ward, Problem 157 of the Scottish Book; solved
affirmatively by D. Ornstein, "A characterization of monotone functions",
Illinois J. Math. 15 (1971), 73-76, and by R. O'Malley (1975), whose theorem
on approximate maxima yields an immediate positive solution; see
K. Beanland, P. Humke, T. Richards, "On Scottish Book Problem 157",
Real Anal. Exchange 41(2) (2016), 331-346.
-/
theorem wardApproximatelyContinuousPositiveDerivMonotone :
    ∀ f : ℝ → ℝ, (∀ x, ApproxContinuousAt f x) →
      (∀ x, HasPositiveUpperRightApproxDeriv f x) → Monotone f := by
  intro f hc hp a b hab
  by_contra! hba
  have hlt := hab.lt_of_ne fun h ↦ by subst b; exact hba.false
  obtain ⟨p, ha, hs⟩ := interval_sequence hc hp hlt hba
  exact exclude_sequence hc hp ha hs

end MathlibExt.Analysis.ScottishBook157Wanted
