/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.MetricSpace.PinchedFan
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Topology.MetricSpace.Completion
import Mathlib.Tactic

/-! # Completing a fan by closing its individual arms

For totally disconnected labels $D\subseteq[0,1]$, `spike_metric` and `completion_model`
identify the completion of the punctured fan in its inner-diameter distance with the
closed-arm model: each label adds exactly one
endpoint, and sequences that change arms indefinitely add no further points. Under the
planar comparison `draw`, at any strictly interior height there is one lift for a label in
$D$ and none for a missing limit label, and if $D$ is nonempty the retained tip has one
lift. With `ends`, the intrinsic completion of the punctured fan with totally disconnected
labels in the unit interval is compact exactly when the label set is finite.
-/

public noncomputable section

open Set Function Topology Metric UniformSpace

open scoped ENNReal

namespace PinchedFan

local notation "L(" ι ")" => lp (fun _ : ι ↦ ℝ) ∞

/-- **Coordinate model of the open and closed arms.**

In the space of bounded real families indexed by the arm labels, take all the coordinate
spikes of depth $r\in J$. A spike is zero off one coordinate and takes value $r$ on it.
Depth is $1-t$ when the planar height is $t$. Thus all the depth-zero representatives
coincide at the retained tip; the missing ends have depth one.

Source: Coordinate model derived here. A. Björn, J. Björn and N. Shanmugalingam,
[*The Mazurkiewicz distance and sets that are finitely connected at the boundary*](https://arxiv.org/abs/1311.5122),
abstract only, gives context on completions of bounded domains. -/
@[expose] def axes (ι : Type*) (J : Set ℝ) : Set L(ι) :=
  {f | ∃ i : ι, ∃ r ∈ J, (∀ j, j ≠ i → f j = 0) ∧ f i = r}

variable {ι : Type*}
local notation "opn(" ι ")" => axes ι (Ico 0 1)
local notation "cls(" ι ")" => axes ι (Icc 0 1)

private lemma single_mem [DecidableEq ι] {J : Set ℝ} (i : ι) {r : ℝ} (hr : r ∈ J) :
    lp.single (E := fun _ : ι ↦ ℝ) ∞ i r ∈ axes ι J :=
  ⟨i, r, hr, fun _ h ↦ lp.single_apply_ne _ _ _ h, lp.single_apply_self _ _ _⟩

private lemma represent [DecidableEq ι] {J : Set ℝ} (v : axes ι J) :
    ∃ i : ι, ∃ r ∈ J, v.val = lp.single ∞ i r := by
  obtain ⟨i, r, hr, h, e⟩ := v.prop; refine ⟨i, r, hr, ?_⟩; ext j
  by_cases eq : j = i
  · subst j; rw [lp.single_apply_self]; exact e
  · rw [lp.single_apply_ne _ _ _ eq]; exact h _ eq

private lemma closed_axes : IsClosed cls(ι) := by
  rcases isEmpty_or_nonempty ι with h | h
  · have e : cls(ι) = ∅ := eq_empty_iff_forall_notMem.mpr fun _ ⟨i, _⟩ ↦ isEmptyElim i
    rw [e]; exact isClosed_empty
  let ev (i : ι) : L(ι) → ℝ := fun x ↦ x i
  have cont (i : ι) : Continuous (ev i) := (lp.evalCLM ℝ (fun _ : ι ↦ ℝ) ∞ i).continuous
  have eq : cls(ι) = {f : L(ι) | (∀ i, ev i f ∈ Icc 0 1) ∧
      ∀ i j, i ≠ j → ev i f = 0 ∨ ev j f = 0} := by
    ext f; constructor
    · rintro ⟨i, r, hr, h, e⟩; refine ⟨fun j ↦ ?_, fun j k ne ↦ ?_⟩
      · change f j ∈ Icc 0 1; by_cases eq : j = i
        · subst j; rwa [e]
        · rw [h _ eq]; exact ⟨le_rfl, zero_le_one⟩
      · by_cases eq : j = i
        · subst j; exact Or.inr (h _ (Ne.symm ne))
        · exact Or.inl (h _ eq)
    · rintro ⟨bounds, n⟩; by_cases all : ∀ i, ev i f = 0
      · let i := Classical.arbitrary ι; exact ⟨i, 0, ⟨le_rfl, zero_le_one⟩, fun j _ ↦ all j, all i⟩
      push Not at all; obtain ⟨i, hi⟩ := all
      exact ⟨i, f i, bounds i, fun j ne ↦ (n i j (Ne.symm ne)).resolve_left hi, rfl⟩
  rw [eq]; simp only [ofPred_and, ofPred_forall]
  exact (isClosed_iInter fun i ↦ isClosed_Icc.preimage (cont i)).inter
    (isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
      (isClosed_eq (cont i) continuous_const).union (isClosed_eq (cont j) continuous_const))

private lemma side_distance [DecidableEq ι] {i j : ι} (ne : i ≠ j) {r s : ℝ} (hr : 0 ≤ r)
    (hs : 0 ≤ s) : dist (lp.single (E := fun _ : ι ↦ ℝ) ∞ i r) (lp.single ∞ j s) = max r s := by
  let x : L(ι) := lp.single ∞ i r - lp.single ∞ j s
  have xi : x i = r := by simp only [x, lp.coeFn_sub, Pi.sub_apply, lp.single_apply_self,
    lp.single_apply_ne _ _ _ ne, sub_zero]
  have xj : x j = -s := by simp only [x, lp.coeFn_sub, Pi.sub_apply, lp.single_apply_self,
    lp.single_apply_ne _ _ _ (Ne.symm ne), zero_sub]
  rw [dist_eq_norm]; change ‖x‖ = _
  apply le_antisymm
  · apply lp.norm_le_of_forall_le (le_max_of_le_left hr); intro k
    by_cases hi : k = i; · subst k; simp [xi, Real.norm_eq_abs, abs_of_nonneg hr]
    by_cases hj : k = j; · subst k; simp [xj, Real.norm_eq_abs, abs_of_nonneg hs]
    simp only [x, lp.coeFn_sub, Pi.sub_apply, lp.single_apply_ne _ _ _ hi,
      lp.single_apply_ne _ _ _ hj, sub_self,
      norm_zero]; exact le_max_of_le_left hr
  · apply max_le
    · simpa only [xi, Real.norm_eq_abs, abs_of_nonneg hr] using
        lp.norm_apply_le_norm ENNReal.top_ne_zero x i
    · simpa only [xj, Real.norm_eq_abs, abs_neg, abs_of_nonneg hs] using
        lp.norm_apply_le_norm ENNReal.top_ne_zero x j

/-- **Coordinate spikes realize the inner-diameter metric.**

For totally disconnected labels in $[0,1]$, the planar point $(t,a\min(t,1-t))$ with
$0<t\le1$ corresponds to the spike of depth $1-t$ at label $a$. The distance of two
such spikes in the supremum norm is exactly the least
ambient diameter of a connected subset of the punctured fan containing their planar
points. This supplies an actual metric model of the fan, not just two estimates.

Source: Metric realization derived here. A. Björn, J. Björn and N. Shanmugalingam,
[*The Mazurkiewicz distance and sets that are finitely connected at the boundary*](https://arxiv.org/abs/1311.5122),
abstract only, discusses the general boundary-connectivity context. -/
theorem spike_metric {D : Set ℝ} (hd : D ⊆ Icc 0 1) (tot : IsTotallyDisconnected D)
    (a b : D) {t s : ℝ} (ht : t ∈ Ioc 0 1) (hs : s ∈ Ioc 0 1) :
    IsLeast {d | ∃ K ⊆ image2 arm D (Ioc 0 1), IsPreconnected K ∧
      arm a t ∈ K ∧ arm b s ∈ K ∧ diam K = d}
      (dist (lp.single (E := fun _ : D ↦ ℝ) ∞ a (1-t)) (lp.single ∞ b (1-s))) := by
  have h := least_diameter hd tot a.prop b.prop ht hs
  by_cases e : a = b
  · subst b; rw [(lp.isometry_single _).dist_eq, Real.dist_eq]
    convert h using 1; simp; grind [abs_le]
  · rw [side_distance e (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hs.2)]
    rw [show max (1-t) (1-s) = 1-min t s by grind]
    simpa [Subtype.coe_ne_coe.mpr e] using h

/-- **Completing the half-open spikes gives the closed spikes.**

For any index type, the metric completion of the spikes with depths in $[0,1)$ is isometric
to the spikes with depths in $[0,1]$, by an isometry that fixes each original spike.

Source: Marked completion derived here; the only literature context used is the abstract of
A. Björn, J. Björn and N. Shanmugalingam,
[*The Mazurkiewicz distance and sets that are finitely connected at the boundary*](https://arxiv.org/abs/1311.5122),
which discusses completions of bounded domains rather than this fan. -/
theorem completion_model (ι : Type*) :
    ∃ e : Completion opn(ι) ≃ᵢ cls(ι), ∀ x : opn(ι), (e x).val = x.val := by
  classical
  let inc (x : opn(ι)) : cls(ι) := ⟨x.val, by
    obtain ⟨i, r, hr, hs, h⟩ := x.prop; exact ⟨i, r, ⟨hr.1, hr.2.le⟩, hs, h⟩⟩
  let := (closed_axes (ι := ι)).completeSpace_coe
  have iso : Isometry inc := Isometry.of_dist_eq fun _ _ ↦ rfl
  let g := Completion.extension inc
  have ig : Isometry g := iso.completion_extension
  have at_coe (x : opn(ι)) : g x = inc x := Completion.extension_coe iso.uniformContinuous _
  have sur : Surjective g := by
    intro v; obtain ⟨i, r, hr, e⟩ := represent v
    have cc := ig.isClosedEmbedding.isClosed_range
    have closed := (closed_axes (ι := ι)).isClosedEmbedding_subtypeVal.isClosedMap _ cc
    have pre := closed.preimage (lp.isometry_single (p := ∞) (E := fun _ : ι ↦ ℝ) i).continuous
    have lo : Ico (0:ℝ) 1 ⊆ lp.single (E := fun _ : ι ↦ ℝ) ∞ i ⁻¹' (Subtype.val '' range g) := by
      intro u hu; let x : opn(ι) := ⟨lp.single ∞ i u, single_mem i hu⟩
      exact ⟨inc x, ⟨x, at_coe x⟩, rfl⟩
    have hi := closure_minimal lo pre; rw [closure_Ico zero_ne_one] at hi
    obtain ⟨w, ⟨y, hy⟩, hw⟩ := hi hr
    exact ⟨y, hy.trans (Subtype.ext (hw.trans e.symm))⟩
  exact ⟨⟨Equiv.ofBijective g ⟨ig.injective, sur⟩, ig⟩, fun x ↦ congrArg Subtype.val (at_coe x)⟩

/-- **Comparison from completed arms to the plane.**

A spike at label $a$ of depth $r$ is sent to the planar arm point at height $1-r$.
At the zero spike the arm label does not matter: the image is the common retained tip.
For totally disconnected labels in the unit interval this compares the intrinsic
completion with the ordinary planar closure.

Source: Comparison map derived here. A. Björn, J. Björn and N. Shanmugalingam,
[*The Mazurkiewicz distance and sets that are finitely connected at the boundary*](https://arxiv.org/abs/1311.5122),
abstract only, gives the bounded-domain completion context, not this comparison. -/
@[expose] def draw {D : Set ℝ} (v : cls(D)) : ℝ × ℝ :=
  arm v.prop.choose.val (1 - ‖v.val‖)

private lemma mark {D : Set ℝ} (v : cls(D)) (i : D) {r : ℝ} (hr : 0 ≤ r)
    (eq : v.val = lp.single ∞ i r) : draw v = arm i (1-r) := by
  have depth : ‖v.val‖ = r := by
    rw [eq, lp.norm_single ENNReal.zero_lt_top, Real.norm_eq_abs, abs_of_nonneg hr]
  unfold draw; rw [depth]
  by_cases e : i = v.prop.choose; · rw [e]
  obtain ⟨_, _, off, _⟩ := v.prop.choose_spec
  have z := off i e; rw [eq, lp.single_apply_self] at z; simp [z, arm]

private lemma slope_unique {a b u v : ℝ} (hu : u ∈ Ioo 0 1) (e : arm a u = arm b v) :
    a = b ∧ u = v := by
  have h : u = v := congrArg Prod.fst e; subst v
  exact ⟨(mul_left_inj' (lt_min hu.1 (sub_pos.mpr hu.2)).ne').mp (congrArg Prod.snd e), rfl⟩

private lemma planar_closure {D : Set ℝ} (hd : D ⊆ Icc 0 1) :
    closure (image2 arm D (Ioc 0 1)) = image2 arm (closure D) (Icc 0 1) := by
  let f : ℝ × ℝ → ℝ × ℝ := fun p ↦ arm p.1 p.2
  have cf : Continuous f := by unfold f arm; fun_prop
  have compact := (isCompact_Icc.of_isClosed_subset isClosed_closure
    (closure_minimal hd isClosed_Icc)).prod (isCompact_Icc (a := (0:ℝ)) (b := 1))
  have e (A T : Set ℝ) : image2 arm A T = f '' (A ×ˢ T) := by ext p; simp [f, mem_image2]
  rw [e, e]; apply subset_antisymm (closure_minimal (image_mono
    (prod_mono subset_closure Ioc_subset_Icc_self)) (compact.image cf).isClosed)
  have lower := image_closure_subset_closure_image (s := D ×ˢ Ioc (0:ℝ) 1) cf
  rwa [closure_prod_eq, closure_Ioc zero_ne_one] at lower

private lemma draw_lip {D : Set ℝ} (hd : D ⊆ Icc 0 1) : LipschitzWith 1 (draw (D := D)) := by
  apply LipschitzWith.of_dist_le_mul; intro x y
  obtain ⟨i, r, hr, er⟩ := represent x; obtain ⟨j, s, hs, es⟩ := represent y
  rw [NNReal.coe_one, one_mul, mark x i hr.1 er, mark y j hs.1 es, Subtype.dist_eq, er, es]
  obtain ⟨li, ui⟩ := hd i.prop; obtain ⟨lj, uj⟩ := hd j.prop
  by_cases eq : i = j
  · subst j; rw [(lp.isometry_single _).dist_eq, Prod.dist_eq, Real.dist_eq]
    apply max_le
    · change |(1-r)-(1-s)| ≤ |r-s|; grind [abs_le]
    · change |i.val * min (1-r) (1-(1-r)) - i.val * min (1-s) (1-(1-s))| ≤ |r-s|
      rw [← mul_sub, abs_mul, abs_of_nonneg li]
      apply (mul_le_of_le_one_left (abs_nonneg _) ui).trans; grind [abs_le]
  · rw [side_distance eq hr.1 hs.1, Prod.dist_eq]; apply max_le
    · change |(1-r)-(1-s)| ≤ max r s; grind [abs_le, hr.1, hs.1]
    · let v (i r : ℝ) := i * min (1-r) r
      have bound {a u : ℝ} (ha : a ∈ Icc 0 1) (hu : u ∈ Icc 0 1) :
          0 ≤ v a u ∧ v a u ≤ u := by
        have nn := le_min (sub_nonneg.mpr hu.2) hu.1
        exact ⟨mul_nonneg ha.1 nn, (mul_le_of_le_one_left nn ha.2).trans (min_le_right ..)⟩
      have h₁ := bound (hd i.prop) hr; have h₂ := bound (hd j.prop) hs
      change |i.val * min (1-r) (1-(1-r)) - j.val * min (1-s) (1-(1-s))| ≤ max r s
      rw [sub_sub_cancel, sub_sub_cancel]; change |v i r - v j s| ≤ max r s; grind [abs_le]

/-- **Range and missing fibers of the planar comparison.**

For any label set $D\subseteq[0,1]$, the closed-arm comparison is $1$-Lipschitz. It sends
the spike of depth $r\ge0$ at label $a$ to the arm point at height $1-r$, and a point of the
closed-arm model is an original point (depth in $[0,1)$) exactly when its image is not the
origin. It is bijective from the original half-open arms onto the punctured planar fan. Its
range is the union of the arms with labels in $D$ and heights in $[0,1]$, whereas the planar
closure of the punctured fan is the union of the arms with labels in the closure of $D$ and
heights in $[0,1]$. Thus the range equals that closure exactly when $D$ is closed.

Source: Range and fiber tests derived here. A. Björn, J. Björn and N. Shanmugalingam,
[*The Mazurkiewicz distance and sets that are finitely connected at the boundary*](https://arxiv.org/abs/1311.5122),
abstract only, gives context about completion and boundary connectivity of bounded domains. -/
theorem comparison {D : Set ℝ} (hd : D ⊆ Icc 0 1) :
    LipschitzWith 1 (draw (D := D)) ∧
    (∀ (x : cls(D)) (a : D) (r : ℝ), 0 ≤ r → x.val = lp.single ∞ a r → draw x = arm a (1-r)) ∧
    (∀ x : cls(D), x.val ∈ opn(D) ↔ draw x ≠ (0, 0)) ∧
    BijOn draw {x : cls(D) | x.val ∈ opn(D)} (image2 arm D (Ioc 0 1)) ∧
    range (draw (D := D)) = image2 arm D (Icc 0 1) ∧
    closure (image2 arm D (Ioc 0 1)) = image2 arm (closure D) (Icc 0 1) ∧
    (range (draw (D := D)) = closure (image2 arm D (Ioc 0 1)) ↔ IsClosed D) := by
  have in_range (a : D) {t : ℝ} (ht : t ∈ Icc 0 1) :
      ∃ v : cls(D), draw v = arm a t ∧ v.val = lp.single ∞ a (1-t) := by
    have r : 1-t ∈ Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩
    let v : cls(D) := ⟨lp.single ∞ a (1-t), single_mem a r⟩
    exact ⟨v, by simpa using mark v a r.1 rfl, rfl⟩
  have ran : range (draw (D := D)) = image2 arm D (Icc 0 1) := by
    ext p; constructor
    · rintro ⟨v, rfl⟩; obtain ⟨a, r, hr, e⟩ := represent v
      exact ⟨a, a.prop, 1-r, ⟨sub_nonneg.mpr hr.2, sub_le_self _ hr.1⟩, (mark v a hr.1 e).symm⟩
    · rintro ⟨a, ha, t, ht, rfl⟩; obtain ⟨v, e, _⟩ := in_range ⟨a, ha⟩ ht; exact ⟨v, e⟩
  have original (x : cls(D)) : x.val ∈ opn(D) ↔ draw x ≠ (0, 0) := by
    constructor
    · intro h e; obtain ⟨a, r, hr, er⟩ := represent (⟨x.val, h⟩ : opn(D))
      have z : 1-r = 0 := congrArg Prod.fst ((mark x a hr.1 er).symm.trans e)
      linarith [hr.2]
    · intro ne; obtain ⟨a, r, hr, er⟩ := represent x
      have h : r ≠ 1 := fun e ↦ ne (by simpa [e, arm] using mark x a hr.1 er)
      rw [er]; exact single_mem a ⟨hr.1, hr.2.lt_of_ne h⟩
  refine ⟨draw_lip hd,fun x a _ hr e ↦ mark x a hr e,original,⟨?_,?_,?_⟩,ran,planar_closure hd,?_⟩
  · intro x hx; obtain ⟨a, r, hr, e⟩ := represent (⟨x.val, hx⟩ : opn(D))
    exact ⟨a, a.prop, 1-r, ⟨sub_pos.mpr hr.2, sub_le_self _ hr.1⟩, (mark x a hr.1 e).symm⟩
  · intro x hx y hy eq; obtain ⟨a, r, hr, er⟩ := represent (⟨x.val, hx⟩ : opn(D))
    obtain ⟨b, s, hs, es⟩ := represent (⟨y.val, hy⟩ : opn(D))
    rw [mark x a hr.1 er, mark y b hs.1 es] at eq
    have time : 1-r = 1-s := congrArg Prod.fst eq; have rs : r = s := by linarith
    subst s; apply Subtype.ext; change x.val = lp.single ∞ a r at er
    change y.val = lp.single ∞ b r at es; rw [er, es]
    by_cases z : r = 0; · simp [z]
    have ab := (slope_unique ⟨sub_pos.mpr hr.2, by grind [hr.1]⟩ eq).1
    exact congrArg (fun i : D ↦ lp.single (E := fun _ : D ↦ ℝ) ∞ i r) (Subtype.ext ab)
  · rintro _ ⟨a, ha, t, ht, rfl⟩; obtain ⟨v, e, raw⟩ := in_range ⟨a, ha⟩ ⟨ht.1.le, ht.2⟩
    refine ⟨v, ?_, e⟩; change v.val ∈ opn(D); rw [raw]
    exact single_mem _ ⟨sub_nonneg.mpr ht.2, sub_lt_self _ ht.1⟩
  · rw [ran, planar_closure hd]; constructor
    · intro e; apply isClosed_of_closure_subset; intro a ha
      have mid : (1/2 : ℝ) ∈ Ioo 0 1 := by constructor <;> norm_num
      have m : arm a (1/2) ∈ image2 arm D (Icc 0 1) := e.symm ▸
        (show arm a (1/2) ∈ image2 arm (closure D) (Icc 0 1) from
          ⟨a, ha, 1/2, ⟨mid.1.le, mid.2.le⟩, rfl⟩)
      obtain ⟨b, hb, t, ht, e⟩ := m; exact (slope_unique mid e.symm).1 ▸ hb
    · intro h; rw [h.closure_eq]

private lemma compact_axes (ι : Type*) : CompactSpace cls(ι) ↔ Finite ι := by
  classical
  let tip (i : ι) : L(ι) := lp.single ∞ i 1
  have apart {i j : ι} (ne : i ≠ j) : dist (tip i) (tip j) = 1 :=
    (side_distance ne zero_le_one zero_le_one).trans (max_self _)
  have inj : Injective tip := fun i j e ↦ by
    by_contra ne; have h := apart ne; rw [e, dist_self] at h; norm_num at h
  constructor
  · intro c
    have ends : range tip = cls(ι) ∩ {f : L(ι) | ‖f‖ = 1} := by
      ext f; constructor
      · rintro ⟨i, rfl⟩; refine ⟨single_mem i ⟨zero_le_one, le_rfl⟩, ?_⟩
        change ‖lp.single (E := fun _ : ι ↦ ℝ) ∞ i 1‖ = 1; simp
      · rintro ⟨mem, norm⟩; obtain ⟨i, r, hr, e⟩ := represent (⟨f, mem⟩ : cls(ι))
        change f = _ at e; change ‖f‖ = 1 at norm
        rw [e, lp.norm_single ENNReal.zero_lt_top, Real.norm_eq_abs, abs_of_nonneg hr.1] at norm
        subst r; exact ⟨i, e.symm⟩
    have compact : IsCompact (range tip) := by
      rw [ends]; exact (isCompact_iff_compactSpace.mpr c).inter_right
        (isClosed_eq continuous_norm continuous_const)
    apply (finite_range_iff inj).mp; apply compact.finite
    apply isDiscrete_iff_forall_mem_exists_isOpen.mpr; rintro _ ⟨i, rfl⟩
    refine ⟨ball (tip i) 1, isOpen_ball, ?_⟩; ext v; constructor
    · rintro ⟨near, ⟨j, rfl⟩⟩; by_contra neq
      have ne : j ≠ i := fun e ↦ neq (congrArg tip e)
      exact (apart ne).not_lt near
    · rintro rfl; exact ⟨mem_ball_self zero_lt_one, mem_range_self _⟩
  · intro fin; apply isCompact_iff_compactSpace.mp
    have eq : cls(ι) = ⋃ i : ι, lp.single (E := fun _ : ι ↦ ℝ) ∞ i '' Icc 0 1 := by
      ext v; constructor
      · intro h; obtain ⟨i, r, hr, e⟩ := represent (⟨v, h⟩ : cls(ι))
        exact mem_iUnion.mpr ⟨i, r, hr, e.symm⟩
      · intro h; obtain ⟨i, r, hr, rfl⟩ := mem_iUnion.mp h; exact single_mem i hr
    rw [eq]; exact isCompact_iUnion fun i ↦ isCompact_Icc.image (lp.isometry_single i).continuous

/-- **Equilateral ends over the origin and the compactness test.**

Let $D$ be any set of reals. For each label $a\in D$ there is an isometry from $[0,1]$ into
the closed-arm model whose point at height $t$ is drawn at the arm point at height $t$. Its
points at heights $t$ and $s$ are at distance $|t-s|$, and points at heights $t$ and $s$ on
different arms are at distance $1-\min(t,s)$. The points drawn at the origin correspond
bijectively to the labels, the point for $a$ being the spike of depth one at $a$, and
different such points are at distance one. The completion of the spikes with depths in
$[0,1)$ indexed by $D$ is compact if and only if $D$ is finite.

Source: Endpoint and compactness calculations derived here. A. Björn, J. Björn and
N. Shanmugalingam, [*The Mazurkiewicz distance and sets that are finitely connected at the boundary*](https://arxiv.org/abs/1311.5122),
abstract only, discusses compactness for bounded domains and is not a source for these tests. -/
theorem ends (D : Set ℝ) :
    (∃ seg : D → Icc (0:ℝ) 1 → cls(D), (∀ a, Isometry (seg a)) ∧
      (∀ a t, draw (seg a t) = arm a t) ∧
      ∀ a b t s, dist (seg a t) (seg b s) =
        if a = b then |t.val-s.val| else 1-min t.val s.val) ∧
    (∃ e : D ≃ {x : cls(D) // draw x = (0, 0)},
      (∀ a, (e a).val.val = lp.single ∞ a 1) ∧
      ∀ a b, a ≠ b → dist (e a).val (e b).val = 1) ∧
    (CompactSpace (Completion opn(D)) ↔ D.Finite) := by
  let seg (a : D) (t : Icc (0:ℝ) 1) : cls(D) := ⟨lp.single ∞ a (1-t.val),
    single_mem a ⟨sub_nonneg.mpr t.prop.2, sub_le_self _ t.prop.1⟩⟩
  have eq (a : D) (t : Icc (0:ℝ) 1) : draw (seg a t) = arm a t := by
    simpa using mark (seg a t) a (sub_nonneg.mpr t.prop.2) rfl
  have ds (a b : D) (t s : Icc (0:ℝ) 1) : dist (seg a t) (seg b s) =
      if a = b then |t.val-s.val| else 1-min t.val s.val := by
    change dist (lp.single ∞ a (1-t.val) : L(D)) (lp.single ∞ b (1-s.val)) = _
    by_cases e : a = b
    · subst b; rw [ite_eq_left rfl, (lp.isometry_single _).dist_eq, Real.dist_eq]; grind [abs_le]
    · rw [ite_eq_right e,side_distance e (sub_nonneg.mpr t.prop.2) (sub_nonneg.mpr s.prop.2)]; grind
  let tip (a : D) : cls(D) := ⟨lp.single ∞ a 1, single_mem a ⟨zero_le_one, le_rfl⟩⟩
  have origin (a : D) : draw (tip a) = (0, 0) := by simpa [arm] using mark (tip a) a zero_le_one rfl
  let f (a : D) : {x : cls(D) // draw x = (0, 0)} := ⟨tip a, origin a⟩
  have apart {a b : D} (ne : a ≠ b) : dist (tip a) (tip b) = 1 :=
    (side_distance ne zero_le_one zero_le_one).trans (max_self _)
  refine ⟨⟨seg, fun a ↦ Isometry.of_dist_eq (fun t s ↦ by
      simpa [Subtype.dist_eq, Real.dist_eq] using ds a a t s),
    eq, ds⟩, ?_, ?_⟩
  · have inj : Injective f := fun a b e ↦ by
      by_contra ne; have h := apart ne
      rw [show tip a = tip b from congrArg Subtype.val e, dist_self] at h
      norm_num at h
    have onto : Surjective f := by
      rintro ⟨v, h⟩; obtain ⟨a, r, hr, e⟩ := represent v; have m := mark v a hr.1 e
      have height : 1-r = 0 := congrArg Prod.fst (m.symm.trans h)
      have one : r = 1 := by linarith
      subst r; exact ⟨a, Subtype.ext (Subtype.ext e.symm)⟩
    exact ⟨Equiv.ofBijective f ⟨inj, onto⟩, fun _ ↦ rfl, fun _ _ ne ↦ apart ne⟩
  · obtain ⟨e, _⟩ := completion_model D
    exact ⟨fun _ ↦ finite_coe_iff.mp ((compact_axes D).mp e.toHomeomorph.compactSpace), fun h ↦ by
      let := (compact_axes D).mpr (finite_coe_iff.mpr h); exact e.symm.toHomeomorph.compactSpace⟩

end PinchedFan
