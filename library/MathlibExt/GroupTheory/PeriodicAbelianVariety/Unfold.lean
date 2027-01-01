/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.PeriodicAbelianVariety.Sharp
public import MathlibExt.GroupTheory.PeriodicAbelianVariety.Factor
import Mathlib.Tactic.Linarith

/-! # Closing quadrilaterals in the quotient by large rotations -/

namespace MathlibExt.GroupTheory.PeriodicAbelianVariety.Internal.Spin

open Metric Subgroup QuotientGroup

variable {G X : Type} [Group G] [MetricSpace X] [MulAction G X] [IsIsometricSMul G X]
  {δ : ℝ} {F : Family G X δ} {a s : X} {g r : G}

omit [IsIsometricSMul G X] in
private theorem incoming {V : Region F} {q : Option X} (c : V.Chain g q)
    (ha : a ∈ V.W) (hs : s ∈ V.front) (hq : q ≠ some s) :
    100 * δ ≤ gromovProduct s a (g • a) := by
  have hd := F.pos
  cases q with
  | none =>
    cases c with
    | base _ hg => linarith [V.exterior s a _ hs.1 hs.2.1 ha (V.action g a hg ha)]
  | some t =>
    have ht := c.first
    have ne : t ≠ s := fun e => hq (congrArg some e)
    have hn : a ≠ s := fun e => hs.2.1 (e ▸ ha)
    have hp := c.depart ha t rfl s (Or.inr hs) ne.symm
    have hx : 998 * δ ≤ gromovProduct s t (g • a) := by
      linarith [F.apart s t hs.1 ht.1 ne.symm, gromovProduct_add_gromovProduct₁₂ s t (g • a)]
    linarith [fork F.hyp (Region.sector hs (Or.inl ha) (Or.inr ht) hn ne) hx]

private theorem initial_region (F : Family G X δ) (a : X) :
    ∃ V : Region F, a ∈ V.W ∧ ∀ u ∈ V.H, u = 1 ∨ ∃ s ∈ F.poles, u ∈ F.rot s := by
  by_cases h : ∃ s ∈ F.poles, dist s a ≤ 1000 * δ
  · obtain ⟨p, hp, hpa⟩ := h
    let V : Region F := {
      W := {x | dist p x ≤ 1000 * δ}
      H := F.rot p
      action := by
        intro u x hu hx
        change dist p (u • x) ≤ _
        have he := dist_smul u p x
        rw [F.fixed _ _ hp hu] at he
        exact he.le.trans hx
      included := by
        intro x hx he
        have h : p = x := by
          by_contra hne
          linarith [F.apart p x hp hx hne, F.pos, show dist p x ≤ 1000 * δ from he]
        rw [h]
      exterior := by
        intro s x y hs hn hx hy
        have he : s ≠ p := fun e => hn (by change dist p s ≤ _; rw [e, dist_self]; linarith [F.pos])
        rw [gromovProduct_eq]
        change dist p x ≤ 1000 * δ at hx
        change dist p y ≤ 1000 * δ at hy
        linarith [F.apart s p hs hp he, F.pos, dist_triangle s x p, dist_triangle s y p,
          dist_triangle x p y, dist_comm x p, dist_comm y p] }
    exact ⟨V, hpa, fun u hu => Or.inr ⟨p, hp, hu⟩⟩
  · push Not at h
    let V : Region F := {
      W := {a}
      H := ⊥
      action := by intro u x hu hx; rw [mem_bot.mp hu, one_smul]; exact hx
      included := by
        intro x hx he
        have H := h x hx
        rw [show x = a from he, dist_self] at H
        exfalso; linarith [F.pos]
      exterior := by
        intro s x y hs _ hx hy
        rw [show x = a from hx, show y = a from hy, gromovProduct_self]
        exact (h s hs).le }
    exact ⟨V, rfl, fun u hu => Or.inl (mem_bot.mp hu)⟩

private theorem Family.peel (F : Family G X δ) (v : VertexMetric X) (a : X) (P : G → Prop)
    (one : P 1) (add : ∀ s ∈ F.poles, ∀ r ∈ F.rot s, r ≠ 1 → ∀ u, P u →
      (a = u • a ∨ 100 * δ ≤ gromovProduct s a (u • a)) → P (r * u))
    (hg : g ∈ F.kernel) : P g := by
  obtain ⟨U, ha, hU⟩ := initial_region F a
  refine U.induction_expansion v ha P ?_ ?_ hg
  · intro u hu
    by_cases he : u = 1
    · rwa [he]
    obtain ⟨p, hp, hr⟩ := (hU u hu).resolve_left he
    simpa using add p hp u hr he 1 one (Or.inl (one_smul G a).symm)
  · intro V hx ih u hu
    obtain ⟨q, c⟩ := V.reduced hu
    clear hu
    induction c with
    | base g hg => exact ih g hg
    | add hs hr hn hq tail ht => exact add _ hs.1 _ hr hn _ ht (Or.inr (incoming tail hx hs hq))

private def Cross {Y : Type} [MetricSpace Y] (δ : ℝ) (π : X → Y) (a : X) (u : G) : Prop :=
  ∀ b c d, dist (π a) (π c) + dist (π b) (π d) ≤
    max (dist a b + dist c d) (dist d (u • a) + dist b c) + 2 * δ

private theorem shorten {x y : X} (hf : r • s = s) (h : dist x y = dist x s + dist s y) :
    dist x (r⁻¹ • y) ≤ dist x y := by
  have e : dist s (r⁻¹ • y) = dist s y := by rw [← dist_smul r, smul_inv_smul, hf]
  exact (dist_triangle x s (r⁻¹ • y)).trans_eq (by rw [e, ← h])

private theorem cross_rotation {Y : Type} [MetricSpace Y] {π : X → Y}
    (sharp : F.Sharp) (keep : ∀ r ∈ F.kernel, ∀ x, π (r • x) = π x)
    (hs : s ∈ F.poles) (hr : r ∈ F.rot s) (hn : r ≠ 1) (ih : Cross δ π a g)
    (he : a = g • a ∨ 100 * δ ≤ gromovProduct s a (g • a)) : Cross δ π a (r*g) := by
  intro b c d
  rw [mul_smul]
  have hf := F.fixed _ _ hs hr
  have hi := keep r⁻¹ (inv_mem (show r ∈ F.kernel from subset_closure ⟨s, hs, hr⟩))
  have hd : dist (r⁻¹ • d) (g • a) = dist d (r • g • a) := by
    rw [← dist_smul r, smul_inv_smul]
  rcases sharp s hs r hr hn a b c d _ he with h | h | h | h
  · have H := ih (r⁻¹ • b) (r⁻¹ • c) (r⁻¹ • d)
    rw [hi, hi, hi, dist_smul, hd, dist_smul] at H
    exact H.trans (by gcongr; exact shorten hf h)
  · have H := ih b (r⁻¹ • c) (r⁻¹ • d)
    rw [hi, hi, dist_smul, hd] at H
    exact H.trans (by gcongr; exact shorten hf h)
  · have H := ih b c (r⁻¹ • d)
    rw [hi, hd] at H
    exact H.trans (by gcongr; exact shorten hf h)
  · have H := shorten hf h
    rw [inv_smul_smul] at H
    exact (ih b c d).trans (by gcongr)

/-- Four-point estimate for a lifted chain ending at a kernel translate, for a short
kernel-invariant map under the vertex and four-chord hypotheses. -/
private theorem Family.cross {Y : Type} [MetricSpace Y] {π : X → Y}
    (sharp : F.Sharp) (v : VertexMetric X) (short : ∀ x y, dist (π x) (π y) ≤ dist x y)
    (keep : ∀ r ∈ F.kernel, ∀ x, π (r • x) = π x) (a b c d : X) (hg : g ∈ F.kernel) :
    dist (π a) (π c) + dist (π b) (π d) ≤
      max (dist a b + dist c d) (dist d (g • a) + dist b c) + 2 * δ := by
  suffices Cross δ π a g from this b c d
  refine F.peel v a (Cross δ π a) ?_ (fun _ hs _ hr hn _ => cross_rotation sharp keep hs hr hn) hg
  intro x y z
  rw [one_smul, dist_comm z a]
  exact (add_le_add (short _ _) (short _ _)).trans (cross_le F.hyp _ _ _ _)

/-- For a vertex metric and a rotation family with the four-chord property, the factor by the
rotation kernel has the original hyperbolicity bound. -/
public theorem Family.quotient_hyp (sharp : F.Sharp) (v : VertexMetric X) {f : X → ℝ} {B : ℝ}
    (D : Factor F.kernel f B) : IsDeltaHyperbolic D.Y δ := by
  have keep (r : G) (hr : r ∈ F.kernel) (x : X) : D.π (r • x) = D.π x := by
    have e : mk' F.kernel r = 1 := (QuotientGroup.eq_one_iff _).mpr hr
    rw [D.projection.equivariant, e, one_smul]
  refine ⟨F.hyp.nonneg, fun w x y z => ?_⟩
  obtain ⟨a, rfl⟩ := D.onto w
  obtain ⟨b, rfl, hab⟩ := D.projection.lift a x
  obtain ⟨c, rfl, hbc⟩ := D.projection.lift b y
  obtain ⟨d, rfl, hcd⟩ := D.projection.lift c z
  obtain ⟨e, he, hde⟩ := D.projection.lift d (D.π a)
  obtain ⟨g, hg, rfl⟩ := D.projection.fibre _ _ he.symm
  have H := Family.cross sharp v D.projection.short keep a b c d
    ((QuotientGroup.eq_one_iff _).mp hg)
  rw [hab, hbc, hcd, hde, dist_comm (D.π d) (D.π a)] at H
  rw [gromovProduct_eq, gromovProduct_eq, gromovProduct_eq]
  rcases max_choice (dist (D.π a) (D.π b) + dist (D.π c) (D.π d))
      (dist (D.π a) (D.π d) + dist (D.π b) (D.π c)) with e | e
  · rw [e] at H
    rw [sub_le_iff_le_add]
    exact min_le_of_right_le (by linarith)
  · rw [e] at H
    rw [sub_le_iff_le_add]
    exact min_le_of_left_le (by linarith)

end MathlibExt.GroupTheory.PeriodicAbelianVariety.Internal.Spin
