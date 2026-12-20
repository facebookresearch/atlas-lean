/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.ContinuousTuranGrid
public import MathlibExt.Combinatorics.ContinuousTuranMonotonicity
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.Computability.Ackermann
public import MathlibExt.Combinatorics.ContinuousTuranRectangleAlteration
public import MathlibExt.Combinatorics.ContinuousTuranDiscreteLowerBound

public import MathlibExt.Combinatorics.ContinuousTuranPlanarIncrement
public import MathlibExt.Combinatorics.ContinuousTuranProjection
public import MathlibExt.Combinatorics.ContinuousTuranStaircase
public import MathlibExt.Combinatorics.ContinuousTuranSuperadditivity
public import MathlibExt.Combinatorics.ContinuousTuran
public import MathlibExt.Combinatorics.ContinuousTuranOpxUnionSegmentLe
public import MathlibExt.Combinatorics.ContinuousTuranOpxDDilateLe
public import MathlibExt.Combinatorics.ContinuousTuranOpxGridTwoColumnsIsTheta
public import MathlibExt.Combinatorics.ContinuousTuranOpxDRationalPointsEmbedIsTheta
public import MathlibExt.Combinatorics.ContinuousTuranOpxDilateLe
public import MathlibExt.Combinatorics.ContinuousTuranOpxGridIsBigO
public import MathlibExt.Combinatorics.ContinuousTuranExistsOpxIsBigORpow
public import MathlibExt.Combinatorics.ContinuousTuranOpxRationalPointsIsTheta

/-!
# Stacked graphs of increasing functions

`MetaMathlibExt.opxD_graph_stack_isTheta` gives the growth rates for two and three layers.
-/

namespace MetaMathlibExt

@[expose] public section

section Helpers

open MeasureTheory Set Filter Asymptotics

private abbrev graphStack (a c : ℝ) (f : ℝ → ℝ) (k : ℕ) : Set (Fin 3 → ℝ) :=
  {v | (∃ t ∈ Icc 0 a, v 0 = t ∧ v 1 = f t) ∧
    ∃ i : ℕ, 1 ≤ i ∧ i ≤ k ∧ v 2 = i * c}

private abbrev plusStack (r c : ℝ) (k : ℕ) : Set (Fin 3 → ℝ) :=
  {v | |v 0| ≤ r ∧ |v 1| ≤ r ∧ (v 0 = 0 ∨ v 1 = 0) ∧
    ∃ i : ℕ, 1 ≤ i ∧ i ≤ k ∧ v 2 = i * c}

private theorem measurePreserving_vec3 :
    MeasurePreserving (fun q : (ℝ × ℝ) × ℝ => ![q.1.1, q.1.2, q.2]) volume volume := by
  have hm : Measurable (fun q : (ℝ × ℝ) × ℝ => ![q.1.1, q.1.2, q.2]) := by
    refine measurable_pi_iff.2 fun i => ?_
    fin_cases i
    · exact measurable_fst.fst
    · exact measurable_fst.snd
    · exact measurable_snd
  refine ⟨hm, ?_⟩
  rw [volume_pi]
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have : (fun q : (ℝ × ℝ) × ℝ => ![q.1.1, q.1.2, q.2]) ⁻¹' univ.pi s = (s 0 ×ˢ s 1) ×ˢ s 2 := by
    ext q
    simp [Fin.forall_fin_succ, and_assoc]
  rw [this, Measure.volume_eq_prod, Measure.prod_prod, Measure.volume_eq_prod, Measure.prod_prod,
    Fin.prod_univ_three]

private noncomputable def shear (n : ℝ) (v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![v 0, (v 0 - n) + v 1, v 2]

private theorem shear_preserving (n : ℝ) : MeasurePreserving (shear n) volume volume := by
  have h : MeasurePreserving (fun p : ℝ × ℝ => (p.1, (p.1 - n) + p.2)) volume volume := by
    rw [Measure.volume_eq_prod]
    exact (MeasurePreserving.id (volume : Measure ℝ)).skew_product
      (g := fun x y : ℝ => (x - n) + y) (by fun_prop)
      (Eventually.of_forall fun x => (measurePreserving_add_left volume (x - n)).map_eq)
  have h' : MeasurePreserving (fun p : (ℝ × ℝ) × ℝ => ((p.1.1, (p.1.1 - n) + p.1.2), p.2))
      volume volume := h.prod (MeasurePreserving.id (volume : Measure ℝ))
  refine ⟨by unfold shear; fun_prop, ?_⟩
  conv_lhs => arg 2; rw [← measurePreserving_vec3.map_eq]
  rw [Measure.map_map (by unfold shear; fun_prop) measurePreserving_vec3.measurable]
  exact (measurePreserving_vec3.comp h').map_eq

variable {a b c n : ℝ} {f : ℝ → ℝ} {k : ℕ}

-- On a horizontal arm the shear adds the full horizontal increment to the ordinate.
private theorem shear_contains (hb : 0 < b)
    (hf : StrictMonoOn f (Icc 0 a))
    (hs : ∀ s ∈ Icc 0 a, ∀ t ∈ Icc 0 a, s < t → (f t - f s) / (t - s) ≤ b)
    {S : Set (Fin 3 → ℝ)}
    (h : ContainsPatternD (shear n ⁻¹' S) (plusStack ((1 + b) * a) c k)) :
    ContainsPatternD S (graphStack a c f k) := by
  obtain ⟨g, hg, hmem⟩ := h
  let x (t : ℝ) := (1 + b) * t
  let w (v : Fin 3 → ℝ) := ![x (v 0), (0 : ℝ), v 2]
  have hw {v} (hv : v ∈ graphStack a c f k) : w v ∈ plusStack ((1 + b) * a) c k := by
    obtain ⟨⟨t, ht, he, _⟩, hz⟩ := hv
    have h0 : 0 ≤ 1 + b := by linarith
    refine ⟨?_, ?_, Or.inr rfl, hz⟩
    · change |x (v 0)| ≤ _
      rw [he, abs_of_nonneg (mul_nonneg h0 ht.1)]
      exact mul_le_mul_of_nonneg_left ht.2 h0
    · simpa [w] using mul_nonneg h0 (ht.1.trans ht.2)
  have hx {p q} (hp : p ∈ graphStack a c f k) (hq : q ∈ graphStack a c f k)
      (hlt : q 0 < p 0) : (1 + b) * (p 0 - q 0) ≤ g 0 (x (p 0)) - g 0 (x (q 0)) := by
    rw [mul_sub]
    exact hg 0 _ (hw hp) _ (hw hq) (mul_lt_mul_of_pos_left hlt (by linarith : 0 < 1 + b))
  let u := Function.invFunOn f (Icc 0 a)
  have hu : LeftInvOn u f (Icc 0 a) := hf.injOn.leftInvOn_invFunOn
  refine ⟨![fun t => g 0 (x t), fun y => (g 0 (x (u y)) - n) + g 1 0, g 2], ?_, ?_⟩
  · intro i p hp q hq hlt
    fin_cases i
    · change q 0 < p 0 at hlt
      exact le_trans (by nlinarith : p 0 - q 0 ≤ (1 + b) * (p 0 - q 0)) (hx hp hq hlt)
    · obtain ⟨t, ht, hpt, hpy⟩ := hp.1
      obtain ⟨s, hs', hqs, hqy⟩ := hq.1
      change q 1 < p 1 at hlt
      rw [hpy, hqy] at hlt
      have hst := (hf.lt_iff_lt hs' ht).mp hlt
      have hh := hx hp hq (by rwa [hpt, hqs])
      rw [hpt, hqs] at hh
      change p 1 - q 1 ≤ (g 0 (x (u (p 1))) - n + g 1 0) - (g 0 (x (u (q 1))) - n + g 1 0)
      rw [hpy, hqy, hu ht, hu hs']
      nlinarith [(div_le_iff₀ (sub_pos.mpr hst)).mp (hs s hs' t ht hst)]
    · exact hg 2 (w p) (hw hp) (w q) (hw hq) hlt
  · intro p hp
    obtain ⟨t, ht, he, hy⟩ := hp.1
    have heq : u (p 1) = p 0 := by rw [hy, hu ht, he]
    have hm := hmem _ (hw hp)
    rw [mem_preimage] at hm
    refine Eq.mpr (congrArg (fun v => v ∈ S) ?_) hm
    funext i
    fin_cases i <;> simp [shear, w, heq]

private theorem shear_bound (hn : 0 ≤ n) (hb : 0 < b)
    (hf : StrictMonoOn f (Icc 0 a))
    (hs : ∀ s ∈ Icc 0 a, ∀ t ∈ Icc 0 a, s < t → (f t - f s) / (t - s) ≤ b) :
    opxD 3 n (graphStack a c f k) ≤ opxD 3 (2 * n) (plusStack ((1 + b) * a) c k) := by
  apply (opxD_le_iff (opxD_nonneg ..)).2
  intro S hS hSn hfree
  have ho : IsOpen (shear n ⁻¹' S) := hS.preimage (by unfold shear; fun_prop)
  rw [Measure.real, ← (shear_preserving n).measure_preimage hS.measurableSet.nullMeasurableSet]
  apply volumeReal_le_opxD ho _ (fun h => hfree (shear_contains hb hf hs h))
  intro v hv
  have h (i : Fin 3) : 0 ≤ shear n v i ∧ shear n v i ≤ n :=
    ⟨(hSn hv).1 i, (hSn hv).2 i⟩
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  simp [shear] at h0 h1 h2
  constructor <;> intro i <;> fin_cases i <;> simp <;> linarith

private noncomputable def levels (c : ℝ) (k : ℕ) : Finset ℝ :=
  (Finset.Icc 1 k).image fun i : ℕ => (i : ℝ) * c

private theorem levels_card (hc : 0 < c) (k : ℕ) : (levels c k).card = k := by
  unfold levels
  rw [Finset.card_image_of_injective, Nat.card_Icc]
  · omega
  · intro i j hij
    exact_mod_cast mul_right_cancel₀ hc.ne' hij

private noncomputable def samples (a : ℝ) : Finset ℝ := {0, a / 2, a}

private theorem samples_card (ha : 0 < a) : (samples a).card = 3 := by
  simp [samples, show (0 : ℝ) ≠ a / 2 by linarith, ha.ne, show a / 2 ≠ a by linarith]

private noncomputable abbrev grid (a c : ℝ) (k : ℕ) : Set (ℝ × ℝ) :=
  (levels c k : Set ℝ) ×ˢ (samples a : Set ℝ)

-- Projection onto the height and abscissa of a copy contains the sampled grid.
private theorem cylinder_bound (ha : 0 < a) (hn : 0 < n) :
    opx n (grid a c k) * n ≤ opxD 3 n (graphStack a c f k) := by
  rw [← le_div_iff₀ hn]
  apply (opx_le_iff (div_nonneg (opxD_nonneg ..) hn.le)).2
  intro S hS hSn hfree
  let T := {v : Fin 3 → ℝ | (v 2, v 0) ∈ S ∧ v 1 ∈ Ioo 0 n}
  have hT : IsOpen T := (hS.preimage (by fun_prop)).inter (isOpen_Ioo.preimage (by fun_prop))
  have hTn : T ⊆ Icc 0 (fun _ => n) := by
    intro v hv
    obtain ⟨h2, h0⟩ := hSn hv.1
    have h1 := hv.2
    exact ⟨fun i => by fin_cases i <;> first | exact h0.1 | exact h1.1.le | exact h2.1,
      fun i => by fin_cases i <;> first | exact h0.2 | exact h1.2.le | exact h2.2⟩
  have hrot : MeasurePreserving (fun q : (ℝ × ℝ) × ℝ => ![q.1.2, q.2, q.1.1]) volume volume :=
    measurePreserving_vec3.comp (Measure.measurePreserving_swap.comp
      (volume_preserving_prodAssoc (α₁ := ℝ) (β₁ := ℝ) (γ₁ := ℝ)))
  have hvol : volume.real T = volume.real S * n := by
    rw [Measure.real, ← hrot.measure_preimage hT.measurableSet.nullMeasurableSet]
    change (volume (S ×ˢ Ioo 0 n)).toReal = _
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, sub_zero, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hn.le]
    rfl
  rw [le_div_iff₀ hn, ← hvol]
  apply volumeReal_le_opxD hT hTn
  rintro ⟨g, hg, hm⟩
  let v (p : ℝ × ℝ) := ![p.2, f p.2, p.1]
  have hv {p} (hp : p ∈ grid a c k) : v p ∈ graphStack a c f k := by
    have hy : p.2 ∈ samples a := hp.2
    simp only [samples, Finset.mem_insert, Finset.mem_singleton] at hy
    obtain ⟨i, hi, he⟩ := Finset.mem_image.mp (show p.1 ∈ levels c k from hp.1)
    exact ⟨⟨p.2, by rcases hy with h | h | h <;> rw [h] <;> constructor <;> linarith, rfl, rfl⟩,
      i, (Finset.mem_Icc.mp hi).1, (Finset.mem_Icc.mp hi).2, he.symm⟩
  exact hfree ⟨g 2, g 0, fun p hp q hq h => hg 2 (v p) (hv hp) (v q) (hv hq) h,
    fun p hp q hq h => hg 0 (v p) (hv hp) (v q) (hv hq) h, fun p hp => (hm _ (hv hp)).1⟩

private theorem stack_estimate {d e : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hf : StrictMonoOn f (Icc 0 a))
    (hs : ∀ s ∈ Icc 0 a, ∀ t ∈ Icc 0 a, s < t → (f t - f s) / (t - s) ≤ b)
    (he : 0 ≤ e) (hed : e = d + 1)
    (hu : (fun n : ℝ => opxD 3 n (plusStack ((1 + b) * a) c k)) =O[atTop]
      (fun n : ℝ => n ^ e))
    (hl : (fun n : ℕ => (n : ℝ) ^ d) =O[atTop] (fun n : ℕ => opx n (grid a c k))) :
    (fun n : ℝ => opxD 3 n (graphStack a c f k)) =Θ[atTop] (fun n : ℝ => n ^ e) := by
  constructor
  · obtain ⟨C, _, hC⟩ := hu.exists_pos
    refine IsBigO.of_bound (C * 2 ^ e) ?_
    obtain ⟨N, hN⟩ := eventually_atTop.1 hC.bound
    filter_upwards [eventually_ge_atTop N, eventually_ge_atTop 0] with n hn hn0
    have h := hN (2 * n) (by linarith)
    rw [Real.norm_of_nonneg (opxD_nonneg ..), Real.norm_of_nonneg (by positivity),
      Real.mul_rpow (by norm_num) hn0, ← mul_assoc] at h
    rw [Real.norm_of_nonneg (opxD_nonneg ..), Real.norm_of_nonneg (by positivity)]
    exact (shear_bound hn0 hb hf hs).trans h
  · obtain ⟨C, hC0, hC⟩ := hl.exists_pos
    refine IsBigO.of_bound (2 ^ e * C) ?_
    obtain ⟨N, hN⟩ := eventually_atTop.1 hC.bound
    filter_upwards [eventually_ge_atTop (N : ℝ), eventually_ge_atTop 2] with n hn hn2
    have hn0 : 0 ≤ n := by linarith
    let m := ⌊n⌋₊
    have hm : (m : ℝ) ≤ n := Nat.floor_le hn0
    have hlt : n < (m : ℝ) + 1 := Nat.lt_floor_add_one n
    have hm0 : 0 < (m : ℝ) := by linarith
    have h := hN m (Nat.le_floor hn)
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (opx_nonneg ..)] at h
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (opxD_nonneg ..)]
    calc
      n ^ e ≤ (2 * (m : ℝ)) ^ e := Real.rpow_le_rpow hn0 (by linarith) he
      _ = 2 ^ e * ((m : ℝ) ^ d * m) := by
        rw [Real.mul_rpow (by norm_num) hm0.le, ← Real.rpow_add_one hm0.ne', hed]
      _ ≤ 2 ^ e * (C * opx m (grid a c k) * m) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h hm0.le) (by positivity)
      _ ≤ 2 ^ e * C * opxD 3 n (graphStack a c f k) := by
        rw [mul_assoc C, mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          ((cylinder_bound ha hm0).trans (opxD_mono_left _ hm)) hC0.le) (by positivity)

end Helpers

/-- **Stacked graphs of increasing functions in three dimensions.** Let $a > 0$, $b$ and $c > 0$
be real numbers and let $f : \mathbb{R} \to \mathbb{R}$ be strictly increasing on $[0, a]$ with
$(f(t) - f(s)) / (t - s) \le b$ whenever $0 \le s < t \le a$. Let
$P = \{(t, f(t)) : t \in [0, a]\}$ be the graph of $f$ over $[0, a]$ and, for $k \ge 1$, let
$Q_{P,k,c} = \{(x, y, ic) : (x, y) \in P,\ i \in \{1, \dots, k\}\} \subseteq \mathbb{R}^3$. Then,
as the real number $n \to \infty$, $\mathrm{opx}(n, Q_{P,2,c}, 3) = \Theta(n^{5/2})$ and
$\mathrm{opx}(n, Q_{P,3,c}, 3) = \Theta(n^{8/3})$.

The hypothesis $a > 0$ excludes the degenerate cases where the graph $P$ is a single point
($a = 0$) or empty ($a < 0$).

Source: Jesse Geneson, *Continuous Turán Numbers*, INTEGERS 24 (2024), Article A1, Corollary 5.18
(`integers-2024-A1-cor-5-18`). -/
public theorem opxD_graph_stack_isTheta {a b c : ℝ} (ha : 0 < a) (hc : 0 < c)
    {f : ℝ → ℝ} (hf : StrictMonoOn f (Set.Icc 0 a))
    (hb : ∀ s ∈ Set.Icc 0 a, ∀ t ∈ Set.Icc 0 a, s < t → (f t - f s) / (t - s) ≤ b) :
    (fun n : ℝ => opxD 3 n {v | (∃ t ∈ Set.Icc 0 a, v 0 = t ∧ v 1 = f t) ∧
        ∃ i : ℕ, 1 ≤ i ∧ i ≤ 2 ∧ v 2 = i * c}) =Θ[Filter.atTop] (fun n : ℝ => n ^ (5 / 2 : ℝ)) ∧
      (fun n : ℝ => opxD 3 n {v | (∃ t ∈ Set.Icc 0 a, v 0 = t ∧ v 1 = f t) ∧
        ∃ i : ℕ, 1 ≤ i ∧ i ≤ 3 ∧ v 2 = i * c}) =Θ[Filter.atTop] (fun n : ℝ => n ^ (8 / 3 : ℝ))
    := by
  have h0 : (0 : ℝ) ∈ Set.Icc 0 a := ⟨le_rfl, ha.le⟩
  have h1 : a ∈ Set.Icc 0 a := ⟨ha.le, le_rfl⟩
  have hpos : 0 < b :=
    (div_pos (sub_pos.mpr (hf h0 h1 ha)) (sub_pos.mpr ha)).trans_le (hb 0 h0 a h1 ha)
  have hu := opxD_plus_stack_isTheta (show 0 < (1 + b) * a by positivity) hc
  have hY := samples_card ha
  exact ⟨stack_estimate (d := 3 / 2) ha hpos hf hb (by norm_num) (by norm_num) hu.1.isBigO
      (opx_grid_two_columns_isTheta (levels_card hc 2) (show 2 ≤ (samples a).card by omega)).2,
    stack_estimate (d := 5 / 3) ha hpos hf hb (by norm_num) (by norm_num) hu.2.isBigO
      (opx_grid_three_columns_isTheta (levels_card hc 3) hY.ge).2⟩

end

end MetaMathlibExt
