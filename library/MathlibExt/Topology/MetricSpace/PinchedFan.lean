/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic

/-! # Inner diameters in a planar fan with one pinched end missing

For a label $a\in[0,1]$, the arm `arm a` traces heights $t\in[0,1]$. All arms meet at both
ends, and their interior points determine their labels. The punctured fan retains heights
$0<t\le1$, deleting the common origin. Between points on different arms, the inner-diameter
distance computed here is in general not the length of a shortest path.
-/

public noncomputable section

open Set Function Metric Bornology Topology

namespace PinchedFan

/-- **Planar arms of a fan.**

For real numbers $a$ and $t$, `arm a t` is the point $(t,a\min(t,1-t))$ of $\mathbb R^2$,
whose distance is the maximum of the two coordinate distances. For a label $a\in[0,1]$, the
heights $t\in[0,1]$ trace the arm with that label.

Source: Planar model derived here. A. Björn, J. Björn and N. Shanmugalingam,
[*The Mazurkiewicz distance and sets that are finitely connected at the boundary*](https://arxiv.org/abs/1311.5122),
abstract only, gives context on metric completions of bounded domains, not this fan. -/
@[expose] def arm (a t : ℝ) : ℝ × ℝ := (t, a * min t (1 - t))

local notation "fan(" D ")" => image2 arm D (Ioc 0 1)
local notation "line(" a "," T ")" => arm a '' T

private lemma arm_cont (a : ℝ) : Continuous (arm a) := by unfold arm; fun_prop
private lemma root (a : ℝ) : arm a 1 = (1, 0) := by simp [arm]

private lemma level_bounds {a t : ℝ} (ha : a ∈ Icc 0 1) (ht : t ∈ Icc 0 1) :
    0 ≤ (arm a t).2 ∧ (arm a t).2 ≤ 1 - t := by
  have pos : 0 ≤ min t (1 - t) := le_min ht.1 (sub_nonneg.mpr ht.2)
  exact ⟨mul_nonneg ha.1 pos, (mul_le_of_le_one_left pos ha.2).trans (min_le_right ..)⟩

private lemma arm_dist {a : ℝ} (ha : a ∈ Icc 0 1) (t s : ℝ) : dist (arm a t) (arm a s) = |t-s| := by
  simp only [Prod.dist_eq, arm, Real.dist_eq, max_eq_left_iff]
  rw [← mul_sub, abs_mul, abs_of_nonneg ha.1]
  apply (mul_le_of_le_one_left (abs_nonneg _) ha.2).trans
  grind [abs_le, le_abs_self, neg_le_abs]

private lemma tip_mem {D : Set ℝ} (tot : IsTotallyDisconnected D) {K : Set (ℝ × ℝ)}
    (sub : K ⊆ fan(D)) (con : IsPreconnected K) {a b t s : ℝ} (ha : arm a t ∈ K)
    (hb : arm b s ∈ K) (ne : a ≠ b) : (1, 0) ∈ K := by
  by_contra no
  let label (z : ℝ × ℝ) := z.2 / min z.1 (1-z.1)
  have pos (z : ℝ × ℝ) (hz : z ∈ K) : 0 < min z.1 (1-z.1) := by
    obtain ⟨i, _, u, hu, rfl⟩ := sub hz; apply lt_min hu.1; change 0 < 1-u
    exact sub_pos.mpr (lt_of_le_of_ne hu.2 (fun eq ↦ no (by simpa [eq, root] using hz)))
  have val {i u : ℝ} (h : arm i u ∈ K) : label (arm i u) = i :=
    mul_div_cancel_right₀ _ (pos _ h).ne'
  have cont : ContinuousOn label K := continuous_snd.continuousOn.div
    (continuous_fst.min (continuous_const.sub continuous_fst)).continuousOn
    (fun z hz ↦ (pos z hz).ne')
  have inside : label '' K ⊆ D := by
    rintro _ ⟨z, hz, rfl⟩; obtain ⟨i, hi, u, hu, rfl⟩ := sub hz; simpa only [val hz] using hi
  have eq := tot _ inside (con.image _ cont) (mem_image_of_mem label ha) (mem_image_of_mem label hb)
  exact ne ((val ha).symm.trans (eq.trans (val hb)))

private lemma bounded_fan {D : Set ℝ} (hd : D ⊆ Icc 0 1) : IsBounded fan(D) := by
  apply (isBounded_Icc (a := ((0, 0) : ℝ × ℝ)) (b := (1, 1))).subset
  rintro _ ⟨a, ha, t, ht, rfl⟩; obtain ⟨lo, hi⟩ := level_bounds (hd ha) ⟨ht.1.le, ht.2⟩
  exact ⟨⟨ht.1.le, lo⟩, ht.2, hi.trans (by linarith [ht.1])⟩

private lemma rectangle_bound {D : Set ℝ} (hd : D ⊆ Icc 0 1) {a b t s : ℝ}
    (ha : a ∈ D) (hb : b ∈ D) (ht : t ∈ Ioc 0 1) (hs : s ∈ Ioc 0 1) :
    dist (arm a t) (arm b s) ≤ 1 - min t s := by
  obtain ⟨la, ua⟩ := level_bounds (hd ha) ⟨ht.1.le, ht.2⟩
  obtain ⟨lb, ub⟩ := level_bounds (hd hb) ⟨hs.1.le, hs.2⟩
  rw [Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq]; change |t-s| ≤ _ ∧ _
  grind [abs_le]

/-- **The inner-diameter distance on the punctured fan.**

Take nonempty totally disconnected labels $D\subseteq[0,1]$ and planar arms
$p_a(t)=(t,a\min(t,1-t))$ for $0<t\le1$. Among connected subsets of their union
containing $p_a(t)$ and $p_b(s)$, the least diameter in the maximum product metric
is $|t-s|$ when the labels agree, and $1-\min(t,s)$ otherwise. Thus these formulas
compute the classical Mazurkiewicz distance (the infimum of those diameters). Heights equal
to one are allowed in both formulas.

Source: Fan formulas and attainment derived here. The Mazurkiewicz distance is classical;
A. Björn, J. Björn and N. Shanmugalingam,
[*The Mazurkiewicz distance and sets that are finitely connected at the boundary*](https://arxiv.org/abs/1311.5122),
abstract only, discusses bounded domains and their completions, not this calculation. -/
theorem least_diameter {D : Set ℝ} (hd : D ⊆ Icc 0 1) (tot : IsTotallyDisconnected D)
    {a b t s : ℝ} (ha : a ∈ D) (hb : b ∈ D) (ht : t ∈ Ioc 0 1) (hs : s ∈ Ioc 0 1) :
    IsLeast {d | ∃ K ⊆ fan(D), IsPreconnected K ∧ arm a t ∈ K ∧ arm b s ∈ K ∧ diam K = d}
      (if a = b then |t-s| else 1 - min t s) := by
  have arc {i : ℝ} (hi : i ∈ D) {T : Set ℝ} (sub : T ⊆ Ioc 0 1) : line(i,T) ⊆ fan(D) :=
    fun _ ⟨u, hu, e⟩ ↦ ⟨i, hi, u, sub hu, e⟩
  have bd := bounded_fan hd
  by_cases e : a = b
  · subst b; rw [ite_eq_left rfl]; let K := line(a,uIcc t s)
    have sub : K ⊆ fan(D) := arc ha (fun _ hu ↦
      ⟨(lt_min ht.1 hs.1).trans_le hu.1, hu.2.trans (max_le ht.2 hs.2)⟩)
    have h₁ : arm a t ∈ K := mem_image_of_mem _ left_mem_uIcc
    have h₂ : arm a s ∈ K := mem_image_of_mem _ right_mem_uIcc
    have lower {K : Set (ℝ × ℝ)} (hK : K ⊆ fan(D)) (p : arm a t ∈ K) (q : arm a s ∈ K) :
        |t-s| ≤ diam K := arm_dist (hd ha) t s ▸ dist_le_diam_of_mem (bd.subset hK) p q
    refine ⟨⟨K, sub, isPreconnected_uIcc.image _ (arm_cont _).continuousOn, h₁, h₂, ?_⟩, ?_⟩
    · apply le_antisymm _ (lower sub h₁ h₂); apply diam_le_of_forall_dist_le (abs_nonneg _)
      rintro _ ⟨v, hv, rfl⟩ _ ⟨w, hw, rfl⟩; rw [arm_dist (hd ha)]
      change min t s ≤ v ∧ v ≤ max t s at hv; change min t s ≤ w ∧ w ≤ max t s at hw
      grind [abs_le, le_abs_self, neg_le_abs]
    · rintro _ ⟨K, sub, _, p, q, rfl⟩; exact lower sub p q
  · rw [ite_eq_right e]; let K := line(a,Icc t 1) ∪ line(b,Icc s 1)
    have tail_sub {u : ℝ} (hu : u ∈ Ioc 0 1) : Icc u 1 ⊆ Ioc 0 1 :=
      fun _ h ↦ ⟨hu.1.trans_le h.1, h.2⟩
    have sub : K ⊆ fan(D) := union_subset (arc ha (tail_sub ht)) (arc hb (tail_sub hs))
    have in_t : arm a t ∈ K := Or.inl (mem_image_of_mem _ (left_mem_Icc.mpr ht.2))
    have in_s : arm b s ∈ K := Or.inr (mem_image_of_mem _ (left_mem_Icc.mpr hs.2))
    have con : IsPreconnected K := (isPreconnected_Icc.image _ (arm_cont _).continuousOn).union
      (x := (1, 0)) (root a ▸ mem_image_of_mem _ (right_mem_Icc.mpr ht.2))
      (root b ▸ mem_image_of_mem _ (right_mem_Icc.mpr hs.2))
      (isPreconnected_Icc.image _ (arm_cont _).continuousOn)
    have lower {K : Set (ℝ × ℝ)} (hK : K ⊆ fan(D)) (c : IsPreconnected K)
        (p : arm a t ∈ K) (q : arm b s ∈ K) : 1-min t s ≤ diam K := by
      have v := tip_mem tot hK c p q e
      have at₁ (i u : ℝ) (hu : arm i u ∈ K) := (le_max_left (dist u 1)
        (dist (arm i u).2 0)).trans (dist_le_diam_of_mem (bd.subset hK) hu v)
      have u := at₁ a t p; have w := at₁ b s q; rw [Real.dist_eq] at u w; grind [abs_le]
    refine ⟨⟨K, sub, con, in_t, in_s, le_antisymm ?_ (lower sub con in_t in_s)⟩, ?_⟩
    · apply diam_le_of_forall_dist_le (by grind [ht.2, hs.2])
      have repr {z : ℝ × ℝ} (hz : z ∈ K) :
          ∃ i ∈ D, ∃ u ∈ Ioc (0:ℝ) 1, z = arm i u ∧ min t s ≤ u := by
        rcases hz with ⟨u, h, rfl⟩ | ⟨u, h, rfl⟩
        · exact ⟨a, ha, u, tail_sub ht h, rfl, (min_le_left ..).trans h.1⟩
        · exact ⟨b, hb, u, tail_sub hs h, rfl, (min_le_right ..).trans h.1⟩
      intro z hz v hv; obtain ⟨i, hi, u, hu, rfl, lu⟩ := repr hz
      obtain ⟨j, hj, w, hw, rfl, lw⟩ := repr hv
      exact (rectangle_bound hd hi hj hu hw).trans (by grind)
    · rintro _ ⟨K, sub, c, p, q, rfl⟩; exact lower sub c p q

end PinchedFan
