/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousMap.Ordered
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Tactic.Linarith

/-!
# Finite closed-ball covers of order intervals in continuous functions

The radius is measured in the supremum norm. If $\{x : w(x)>r\}$ is infinite, a finite list of
proposed centers can be challenged at distinct points of that set; Urysohn separation realizes
all the required signs at once. Conversely, a finite open superlevel set permits finite
coordinate approximation without changing the function chosen as center outside that set.
-/

public section

open Set Metric

namespace ContinuousMap

variable {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K]

omit [CompactSpace K] [T2Space K] in
private lemma mem_box {w f : C(K, ℝ)} : f ∈ Icc (-w) w ↔ ∀ x, |f x| ≤ w x :=
  ⟨fun h x ↦ abs_le.mpr ⟨h.1 x, h.2 x⟩, fun h ↦ ⟨fun x ↦ (abs_le.mp (h x)).1,
    fun x ↦ (abs_le.mp (h x)).2⟩⟩

private lemma finite_superlevel {w : C(K, ℝ)} (hw : ∀ x, 0 ≤ w x) {r : ℝ} {A : Set C(K, ℝ)}
    (hA : A.Finite) (hc : Icc (-w) w ⊆ ⋃ g ∈ A, closedBall g r) : {x | r < w x}.Finite := by
  classical
  by_contra hinf
  let E := {x | r < w x}
  let : Infinite E := (show E.Infinite from hinf).to_subtype
  let : Finite A := hA.to_subtype
  obtain ⟨n, hn⟩ := Countable.exists_injective_nat A
  let p (g : A) : K := (Infinite.natEmbedding E (n g)).val
  have hi : Function.Injective p :=
    Subtype.val_injective.comp ((Infinite.natEmbedding E).injective.comp hn)
  have hp (g : A) : r < w (p g) := (Infinite.natEmbedding E (n g)).property
  let S := {g : A | 0 ≤ g.val (p g)}
  have hd : Disjoint (p '' S) (p '' Sᶜ) := by
    apply disjoint_left.mpr; rintro _ ⟨i, hiS, rfl⟩ ⟨j, hjS, he⟩
    exact hjS (hi he ▸ hiS)
  obtain ⟨u, hz, ho, hunit⟩ := exists_continuous_zero_one_of_isClosed
    (((S.toFinite).image p).isClosed) ((((Sᶜ).toFinite).image p).isClosed) hd
  let f : C(K, ℝ) := w * (const K 2 * u - 1)
  have hf (x : K) : f x = w x * (2 * u x - 1) := rfl
  have hm : f ∈ Icc (-w) w := mem_box.mpr (fun x ↦ by
    rw [hf, abs_mul, abs_of_nonneg (hw x)]
    have h : |2 * u x - 1| ≤ 1 := abs_le.mpr ⟨by linarith [(hunit x).1], by linarith [(hunit x).2]⟩
    simpa only [mul_one] using mul_le_mul_of_nonneg_left h (hw x))
  obtain ⟨g, hg, hball⟩ := mem_iUnion₂.mp (hc hm)
  let i : A := ⟨g, hg⟩
  have ht := (dist_apply_le_dist (f := f) (g := g) (p i)).trans (mem_closedBall.mp hball)
  rw [Real.dist_eq, hf, abs_le] at ht
  by_cases h : i ∈ S
  · have hh : u (p i) = 0 := hz (mem_image_of_mem p h)
    change 0 ≤ g (p i) at h
    rw [hh] at ht
    linarith [(hp i), ht.1]
  · have hh : u (p i) = 1 := ho (mem_image_of_mem p (show i ∈ Sᶜ from h))
    change ¬ 0 ≤ g (p i) at h
    rw [hh] at ht
    linarith [(hp i), ht.2]

private noncomputable def extendFinite {E : Set K} (hF : E.Finite) (hO : IsOpen E) (v : E → ℝ) :
    C(K, ℝ) := by
  classical
  let g (x : K) := if h : x ∈ E then v ⟨x, h⟩ else 0
  refine ⟨g, continuousOn_univ.mp ?_⟩
  have hc : ContinuousOn g Eᶜ := (continuousOn_const (c := (0 : ℝ))).congr (fun x hx ↦ by
    change x ∉ E at hx
    simp only [g, dite_eq_right hx])
  simpa using (hF.continuousOn g).union_of_isClosed hc hF.isClosed hO.isClosed_compl

/-- **Closed-ball covering radius test for a continuous order interval.**
Let $K$ be compact Hausdorff, let $w:K\to\mathbb R$ be continuous and nonnegative, and fix
$r>0$. The functions $f\in C(K,\mathbb R)$ with $-w\le f\le w$ can be covered by finitely
many closed supremum-norm balls of radius $r$, with arbitrary continuous centers, exactly
when $\{x:w(x)>r\}$ is finite.

Source: proved here. -/
theorem finite_closedBall_cover_orderInterval_iff (w : C(K, ℝ)) (hw : ∀ x, 0 ≤ w x) {r : ℝ}
    (hr : 0 < r) :
    (∃ A : Set C(K, ℝ), A.Finite ∧ Icc (-w) w ⊆ ⋃ g ∈ A, closedBall g r) ↔
      {x | r < w x}.Finite := by
  classical
  constructor
  · rintro ⟨A, hA, hcov⟩; exact finite_superlevel hw hA hcov
  · intro hF
    let E := {x | r < w x}
    have hE : IsOpen E := isOpen_lt continuous_const w.continuous
    let : Finite E := hF.to_subtype
    obtain ⟨A, hA, hcov⟩ := totallyBounded_iff.mp
      (isCompact_Icc (a := -‖w‖) (b := ‖w‖)).totallyBounded r hr
    let : Finite A := hA.to_subtype
    let ext (v : E → A) := extendFinite hF hE (fun x ↦ (v x).val)
    refine ⟨range ext, finite_range _, fun f hf ↦ ?_⟩
    have hbox := mem_box.mp hf
    have choose_val (x : E) : ∃ a : A, dist (f x) a.val ≤ r := by
      have hval := (hbox x).trans ((le_abs_self (w x)).trans (w.norm_coe_le_norm x))
      obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.mp (hcov (abs_le.mp hval))
      exact ⟨⟨a, ha⟩, (mem_ball.mp hxa).le⟩
    choose v hv using choose_val
    refine mem_iUnion₂.mpr ⟨ext v, mem_range_self v, (dist_le hr.le).mpr ?_⟩
    intro x
    by_cases hx : x ∈ E
    · change r < w x at hx
      simpa [ext, extendFinite, hx] using hv ⟨x, hx⟩
    · change ¬ r < w x at hx
      simpa [ext, extendFinite, hx, Real.dist_eq] using (hbox x).trans (le_of_not_gt hx)

/-- **Compactness of a continuous order interval is decided at the nonisolated points.**
Let $K$ be a compact Hausdorff space and $w:K\to\mathbb R$ continuous and nonnegative.
The supremum-norm order interval $[-w,w]$ is compact exactly when $w$ vanishes at every
point of $K$ whose singleton is not open.

Source: proved here. -/
theorem isCompact_orderInterval_iff_vanish_nonisolated (w : C(K, ℝ)) (hw : ∀ x, 0 ≤ w x) :
    IsCompact (Icc (-w) w) ↔ ∀ x : K, ¬ IsOpen ({x} : Set K) → w x = 0 := by
  constructor
  · intro h x hx
    by_contra hn
    have hp : 0 < w x := (hw x).lt_of_ne' hn
    let r := w x / 2
    have hr : 0 < r := half_pos hp
    obtain ⟨A, hA, hcov⟩ := totallyBounded_iff.mp h.totallyBounded r hr
    have hF := (finite_closedBall_cover_orderInterval_iff w hw hr).mp ⟨A, hA, fun f hf ↦ by
      obtain ⟨g, hg, hfg⟩ := mem_iUnion₂.mp (hcov hf)
      exact mem_iUnion₂.mpr ⟨g, hg, (mem_ball.mp hfg).le⟩⟩
    exact hx (isOpen_singleton_of_finite_mem_nhds x ((isOpen_lt continuous_const w.continuous
      ).mem_nhds (show r < w x from half_lt_self hp)) hF)
  · intro h
    have hc : IsClosed (Icc (-w) w) := by
      have he : Icc (-w) w = ⋂ x, {f : C(K, ℝ) | |f x| ≤ w x} := by
        ext f; simp only [mem_box, mem_iInter, mem_ofPred_eq]
      rw [he]
      exact isClosed_iInter (fun x ↦ isClosed_le (continuous_eval_const x).abs continuous_const)
    apply TotallyBounded.isCompact_of_isClosed _ hc
    apply totallyBounded_iff.mpr; intro r hr
    let s := r / 2
    have hs : 0 < s := half_pos hr
    let D := {x | s ≤ w x}
    have hD : IsCompact D := (isClosed_le continuous_const w.continuous).isCompact
    have hO (x : K) (hx : x ∈ D) : IsOpen ({x} : Set K) := by
      by_contra hn
      exact (hs.trans_le hx).ne' (h x hn)
    have hf : D.Finite := by
      obtain ⟨F, _, hF, hf⟩ := hD.elim_finite_subcover_image (c := fun x : K ↦ ({x} : Set K)) hO
        (fun x hx ↦ mem_iUnion₂.mpr ⟨x, hx, mem_singleton x⟩)
      apply hF.subset; simpa using hf
    have hsub : {x | s < w x} ⊆ D := by
      intro x hx; change s ≤ w x; exact (show s < w x from hx).le
    obtain ⟨A, hA, hcov⟩ := (finite_closedBall_cover_orderInterval_iff w hw hs).mpr (hf.subset hsub)
    refine ⟨A, hA, fun f hbox ↦ ?_⟩
    obtain ⟨g, hg, hfg⟩ := mem_iUnion₂.mp (hcov hbox)
    exact mem_iUnion₂.mpr ⟨g, hg, lt_of_le_of_lt hfg (half_lt_self hr)⟩

/-- **Exact sup-norm recovery criterion for point samples in a continuous order interval.**
Fix a finite sample set $T$ in a compact Hausdorff space $K$, a continuous envelope $w\ge0$,
and $r\ge0$. There is a rule taking the values of $f$ on $T$ to a continuous function within
supremum distance $r$ of every $f\in[-w,w]$ exactly when $T$ contains every $x$ with
$w(x)>r$. No linearity or continuity of the recovery rule is assumed.

Source: proved here. -/
theorem exists_orderInterval_recovery_iff (w : C(K, ℝ)) (hw : ∀ x, 0 ≤ w x) {T : Set K}
    (hT : T.Finite) {r : ℝ} (hr : 0 ≤ r) :
    (∃ R : (T → ℝ) → C(K, ℝ), ∀ f ∈ Icc (-w) w, dist f (R (fun t ↦ f t)) ≤ r) ↔
      {x | r < w x} ⊆ T := by
  classical
  constructor
  · rintro ⟨R, hR⟩ x hx
    by_contra hn
    obtain ⟨u, hu, hx', hunit⟩ := exists_continuous_zero_one_of_isClosed hT.isClosed
      isClosed_singleton (disjoint_singleton_right.mpr hn)
    let f := w * u
    have hf : f ∈ Icc (-w) w := mem_box.mpr fun t ↦ by
      change |w t * u t| ≤ w t
      rw [abs_mul, abs_of_nonneg (hw t), abs_of_nonneg (hunit t).1]
      simpa using mul_le_mul_of_nonneg_left (hunit t).2 (hw t)
    have hneg : -f ∈ Icc (-w) w := mem_box.mpr fun t ↦ by simpa using mem_box.mp hf t
    have eqdata : (fun t : T ↦ (-f) t) = (fun t : T ↦ f t) := by
      funext t; change -(w t * u t) = w t * u t; rw [hu t.property]; simp
    have h₁ := (dist_le hr).mp (hR f hf) x
    have hn' := hR (-f) hneg
    rw [eqdata] at hn'
    have h₂ := (dist_le hr).mp hn' x
    have he : f x = w x := by change w x * u x = _; rw [hx' (mem_singleton x)]; simp
    rw [Real.dist_eq, he, abs_le] at h₁
    rw [Real.dist_eq, neg_apply, he, abs_le] at h₂
    change r < w x at hx
    linarith [h₁.2, h₂.1]
  · intro hsub
    let E := {x | r < w x}
    have hF := hT.subset hsub
    have hO : IsOpen E := isOpen_lt continuous_const w.continuous
    refine ⟨fun v ↦ extendFinite hF hO (fun t ↦ v ⟨t, hsub t.property⟩), fun f hf ↦
      (dist_le hr).mpr (fun x ↦ ?_)⟩
    by_cases hx : r < w x
    · simp [extendFinite, hx, hr]
    · simpa [extendFinite, hx, Real.dist_eq] using (mem_box.mp hf x).trans (le_of_not_gt hx)

end ContinuousMap
