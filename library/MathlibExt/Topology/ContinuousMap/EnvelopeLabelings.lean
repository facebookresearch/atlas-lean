/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.Connected.LocallyConnected
public import Mathlib.SetTheory.Cardinal.Basic
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.Piecewise
import Mathlib.Tactic.Linarith

/-!
# Recovering continuous labels from a minimum and maximum

Sorting a pair loses its ordering wherever the two entries differ. On this open locus the
missing information is a continuous Boolean choice. At a collision both choices have the
same limit, so no compatibility condition on the labels is needed there.
-/

public section

open Set Topology Cardinal

namespace ContinuousMap

variable {X : Type*} [TopologicalSpace X]

/-- **Continuous labelings of a given lower and upper envelope.**
For continuous real functions $l,u$ on $X$, a labeling is an ordered pair of continuous
real functions whose pointwise minimum is $l$ and whose pointwise maximum is $u$.

Source: proved here. -/
abbrev EnvelopeLabelings (l u : C(X, ℝ)) := {p : C(X, ℝ) × C(X, ℝ) //
  ∀ x, min (p.1 x) (p.2 x) = l x ∧ max (p.1 x) (p.2 x) = u x}

private lemma cases_at {l u : C(X, ℝ)} (p : EnvelopeLabelings l u) (x : X) :
    (p.val.1 x = l x ∧ p.val.2 x = u x) ∨ (p.val.1 x = u x ∧ p.val.2 x = l x) := by
  rcases le_total (p.val.1 x) (p.val.2 x) with h | h
  · exact Or.inl (by simpa only [min_eq_left h, max_eq_right h] using p.property x)
  · exact Or.inr (by simpa only [min_eq_right h, max_eq_left h, and_comm] using p.property x)

private noncomputable def flag {l u : C(X, ℝ)} (p : EnvelopeLabelings l u) :
    C(↥{x | l x < u x}, Bool) := by
  let U := {x | l x < u x}
  let a (x : U) := p.val.1 x
  let b (x : U) := p.val.2 x
  have ha : Continuous a := p.val.1.continuous.comp continuous_subtype_val
  have hb : Continuous b := p.val.2.continuous.comp continuous_subtype_val
  refine ⟨fun x ↦ decide (a x < b x), (continuous_bool_rng true).mpr ?_⟩
  have he : (fun x : U ↦ decide (a x < b x)) ⁻¹' {true} = {x | a x < b x} := by ext; simp
  rw [he]
  refine ⟨?_, isOpen_lt ha hb⟩
  have hs : {x | a x < b x} = {x | a x ≤ b x} := by
    ext x
    have hn : a x ≠ b x := by
      change p.val.1 x ≠ p.val.2 x
      rcases cases_at p x with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h, h']
      · exact (show l x < u x from x.property).ne
      · exact (show l x < u x from x.property).ne'
    exact lt_iff_le_and_ne.trans (and_iff_left hn)
  rw [hs]; exact isClosed_le ha hb

private noncomputable def pick (l u : C(X, ℝ)) (hle : ∀ x, l x ≤ u x)
    (d : C(↥{x | l x < u x}, Bool)) : C(X, ℝ) := by
  classical
  let U := {x | l x < u x}
  let f (x : X) := if h : x ∈ U then if d ⟨x,h⟩ then l x else u x else l x
  have hb (x : X) : f x = l x ∨ f x = u x := by dsimp [f]; split_ifs <;> simp
  have hU : IsOpen U := isOpen_lt l.continuous u.continuous
  have hc : ContinuousOn f U := by
    rw [continuousOn_iff_continuous_domRestrict]
    have he : U.domRestrict f = fun x : U ↦ if d x then l x else u x := by
      funext x; exact dite_eq_left x.property
    rw [he]
    have hcl := (continuous_bool_rng true).mp d.continuous
    apply Continuous.if _ (l.continuous.comp continuous_subtype_val)
      (u.continuous.comp continuous_subtype_val)
    rw [show {x : U | d x = true} = d ⁻¹' {true} from rfl, hcl.frontier_eq]
    exact fun _ hx ↦ hx.elim
  refine ⟨f, continuous_iff_continuousAt.mpr (fun x ↦ ?_)⟩
  by_cases hx : x ∈ U
  · exact hc.continuousAt (hU.mem_nhds hx)
  · have he : l x = u x := (hle x).antisymm (le_of_not_gt hx)
    change Filter.Tendsto f (𝓝 x) (𝓝 (f x))
    rw [show f x = l x from dite_eq_right hx]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le l.continuous.continuousAt
      (by rw [he]; exact u.continuous.continuousAt) (fun t ↦ (hb t).elim (fun h ↦ h.ge)
        (fun h ↦ (hle t).trans_eq h.symm)) (fun t ↦ (hb t).elim (fun h ↦ h.trans_le (hle t)) Eq.le)

/-- **Continuous labelings correspond to clopen choices on the strict gap.**
Let $l\le u$ be continuous real functions on a topological space $X$. Their continuous
labelings are in bijection with continuous Boolean functions on $U=\{x:l(x)<u(x)\}$.
The Boolean for a labeling $(f,g)$ is true exactly where $f(x)<g(x)$ on $U$. Thus one may
choose any clopen subset of $U$ for this order, even if its boundary in $X$ meets $\{l=u\}$.

Source: proved here. -/
theorem exists_envelope_labeling_equiv (l u : C(X, ℝ)) (hle : ∀ x, l x ≤ u x) :
    ∃ e : EnvelopeLabelings l u ≃ C(↥{x | l x < u x}, Bool),
      ∀ p x, e p x = decide (p.val.1 x < p.val.2 x) := by
  classical
  let U := {x | l x < u x}
  have hp (d : C(U, Bool)) (x : X) : pick l u hle d x =
      if h : x ∈ U then if d ⟨x,h⟩ then l x else u x else l x := rfl
  let G (d : C(U, Bool)) : EnvelopeLabelings l u := ⟨(pick l u hle d, l + u - pick l u hle d), by
    intro x
    change min (pick l u hle d x) (l x + u x - pick l u hle d x) = l x ∧
      max (pick l u hle d x) (l x + u x - pick l u hle d x) = u x
    rw [hp]; split_ifs <;> simp [min_eq_left (hle x), min_eq_right (hle x), max_eq_left (hle x),
      max_eq_right (hle x)]⟩
  have gf (p : EnvelopeLabelings l u) : G (flag p) = p := by
    apply Subtype.ext; apply Prod.ext <;> ext x
    all_goals
      simp only [G, add_apply, sub_apply, hp, flag, ContinuousMap.coe_mk]
      rcases cases_at p x with ⟨h, h'⟩ | ⟨h, h'⟩ <;> simp only [h, h']
      all_goals by_cases hx : x ∈ U
      all_goals first | (have hlt : l x < u x := hx; simp [hx, hlt, hlt.not_gt]) |
        (have he := (hle x).antisymm (le_of_not_gt hx); simp [hx, he])
  have fg (d : C(U, Bool)) : flag (G d) = d := by
    ext x
    change decide (pick l u hle d x < l x + u x - pick l u hle d x) = d x
    rw [hp, dite_eq_left x.property]; have hx : l x < u x := x.property
    cases d x <;> simp [hx, hx.not_gt]
  exact ⟨⟨flag, G, gf, fg⟩, fun _ _ ↦ rfl⟩

/-- **Counting continuous labelings by the connected components of the strict gap.**
Let $l\le u$ be continuous real functions on a locally connected space. If the set where
$l<u$ has $\kappa$ connected components, then exactly $2^\kappa$ ordered pairs of continuous
functions have pointwise minimum $l$ and maximum $u$. The exponent may be infinite.

Source: proved here. -/
theorem mk_envelopeLabelings [LocallyConnectedSpace X] (l u : C(X, ℝ)) (hle : ∀ x, l x ≤ u x) :
    #(EnvelopeLabelings l u) = 2 ^ #(ConnectedComponents ↥{x | l x < u x}) := by
  let U := {x | l x < u x}
  let : LocallyConnectedSpace U := (isOpen_lt l.continuous u.continuous).locallyConnectedSpace
  obtain ⟨e, _⟩ := exists_envelope_labeling_equiv l u hle
  let G (d : ConnectedComponents U → Bool) : C(U, Bool) := ⟨d ∘ ConnectedComponents.mk,
    continuous_of_discreteTopology.comp ConnectedComponents.continuous_coe⟩
  let e' : C(U, Bool) ≃ (ConnectedComponents U → Bool) := {
    toFun := fun d ↦ d.continuous.connectedComponentsLift
    invFun := G
    left_inv := fun _ ↦ rfl
    right_inv := fun d ↦ connectedComponents_lift_unique' (by rfl) }
  simpa only [mk_arrow, mk_bool, lift_ofNat, lift_uzero] using mk_congr (e.trans e')

/-- **Uniform distance between two labelings is controlled exactly by gaps at swapped points.**
On a compact space let $(f,g)$ and $(f',g')$ have the same continuous lower and upper
envelopes $l,u$. In the maximum of the two supremum distances the pairs are within $r\ge0$
of each other exactly when their two orders agree at every point with $u(x)-l(x)>r$.
Agreement of order means $f(x)<g(x)$ if and only if $f'(x)<g'(x)$.

Source: proved here. -/
theorem envelopeLabelings_dist_le_iff [CompactSpace X] {l u : C(X, ℝ)}
    (p q : EnvelopeLabelings l u) {r : ℝ} (hr : 0 ≤ r) : dist p.val q.val ≤ r ↔
      ∀ x, r < u x - l x → (p.val.1 x < p.val.2 x ↔ q.val.1 x < q.val.2 x) := by
  rw [Prod.dist_eq, max_le_iff, ContinuousMap.dist_le hr, ContinuousMap.dist_le hr]
  constructor
  · rintro ⟨hf, _⟩ x hx
    have H := hf x; rw [Real.dist_eq] at H
    rcases cases_at p x with ⟨a,b⟩ | ⟨a,b⟩ <;> rcases cases_at q x with ⟨c,d⟩ | ⟨c,d⟩ <;>
      rw [a,b,c,d] <;> (exfalso; rw [a,c, abs_le] at H; grind)
  · intro h
    have point (x : X) : dist (p.val.1 x) (q.val.1 x) ≤ r ∧ dist (p.val.2 x) (q.val.2 x) ≤ r := by
      have hh := h x
      have hle : l x ≤ u x := (p.property x).1 ▸ (p.property x).2 ▸ min_le_max
      rcases cases_at p x with ⟨a,b⟩ | ⟨a,b⟩ <;> rcases cases_at q x with ⟨c,d⟩ | ⟨c,d⟩ <;>
        simp only [a,b,c,d, Real.dist_eq, abs_le] at hh ⊢ <;> grind
    exact ⟨fun x ↦ (point x).1, fun x ↦ (point x).2⟩

end ContinuousMap
