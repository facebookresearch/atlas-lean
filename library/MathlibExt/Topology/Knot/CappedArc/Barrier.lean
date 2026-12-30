/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.MetricSpace.ProperSpace.Real
import Mathlib.Topology.UrysohnsLemma
import MathlibExt.Analysis.Convex.BrouwerFixedPoint

/-!
# Separating the good parameters of a rectangle

A compact relation records the bad parameters and their real witnesses. Separate
the two sign projections by a continuous horizontal displacement. On its compact
zero set a locally constant predicate gives two compact pieces. A second separation
and Brouwer's theorem force the predicate to reach the top if it holds at the bottom.
-/

public section

namespace MathlibExt.Topology.Knot.CappedArc

open Set Filter _root_.Topology

private theorem switchSides (π : ℝ × ℝ → ℝ) (hπ : Continuous π) {a b : ℝ} (hab : a < b)
    {A B : Set (ℝ × ℝ)} (ha : IsClosed A) (hb : IsClosed B) (hd : Disjoint A B)
    (hl : ∀ p ∈ B, π p ≠ a) (hr : ∀ p ∈ A, π p ≠ b) :
    ∃ f : ℝ × ℝ → ℝ, Continuous f ∧ (∀ p, f p ∈ Icc a b) ∧
      ∀ p, f p = π p → p ∉ A ∧ p ∉ B := by
  have dis : Disjoint (A ∪ {p | π p = a}) (B ∪ {p | π p = b}) := by
    rw [disjoint_left]
    rintro p (hp | hp) (hq | hq)
    · exact disjoint_left.mp hd hp hq
    · exact hr p hp hq
    · exact hl p hq hp
    · exact hab.ne ((show π p = a from hp).symm.trans hq)
  obtain ⟨u, hu, hv, h⟩ := exists_continuous_zero_one_of_isClosed
    (ha.union (isClosed_eq hπ continuous_const)) (hb.union (isClosed_eq hπ continuous_const)) dis
  refine ⟨fun p => AffineMap.lineMap b a (u p), ?_, fun p =>
    (convex_Icc a b).lineMap_mem (right_mem_Icc.mpr hab.le) (left_mem_Icc.mpr hab.le) (h p), ?_⟩
  · simp only [AffineMap.lineMap_apply_module]
    fun_prop
  intro p he
  dsimp only at he
  constructor
  · intro hp
    apply hr p hp
    rw [← he, show u p = 0 from hu (Or.inl hp), AffineMap.lineMap_apply_zero]
  · intro hp
    apply hl p hp
    rw [← he, show u p = 1 from hv (Or.inl hp), AffineMap.lineMap_apply_one]

/-- Let a compact relation attach real witnesses to points in the plane. Fix a rectangle
`[l,r] × [a,b]` with `l < r` and `a < b`. At each point there cannot be both a
nonpositive and a nonnegative witness. Witnesses on the line `x = l` must be negative
and those on `x = r` positive. If a predicate is locally constant relative
to the rectangle at every point without witnesses and holds at all such points
on the bottom, then it holds at some point without witnesses on the top. -/
theorem rectangle_barrier {l r a b : ℝ} (h₁ : l < r) (h₂ : a < b)
    {S : Set ((ℝ × ℝ) × ℝ)} (hc : IsCompact S)
    (sign : ∀ p x y, (p, x) ∈ S → (p, y) ∈ S → x ≤ 0 → 0 ≤ y → False)
    (left : ∀ p c, (p, c) ∈ S → p.1 = l → c < 0)
    (right : ∀ p c, (p, c) ∈ S → p.1 = r → 0 < c)
    (P : ℝ × ℝ → Prop)
    (loc : ∀ p ∈ Icc (l, a) (r, b), (∀ c, (p, c) ∉ S) →
      ∀ᶠ q in 𝓝[Icc (l, a) (r, b)] p, P q ↔ P p)
    (bot : ∀ p ∈ Icc (l, a) (r, b), (∀ c, (p, c) ∉ S) → p.2 = a → P p) :
    ∃ p ∈ Icc (l, a) (r, b), (∀ c, (p, c) ∉ S) ∧ p.2 = b ∧ P p := by
  let A := Prod.fst '' (S ∩ {z | z.2 ≤ 0})
  let B := Prod.fst '' (S ∩ {z | 0 ≤ z.2})
  have ha : IsCompact A :=
    (hc.inter_right (isClosed_le continuous_snd continuous_const)).image continuous_fst
  have hb : IsCompact B :=
    (hc.inter_right (isClosed_le continuous_const continuous_snd)).image continuous_fst
  have hd : Disjoint A B := by
    rw [disjoint_left]
    rintro _ ⟨⟨p, x⟩, ⟨hx, hx'⟩, rfl⟩ ⟨⟨q, y⟩, ⟨hy, hy'⟩, e⟩
    change q = p at e
    subst q
    exact sign p x y hx hy hx' hy'
  have hl : ∀ p ∈ B, p.1 ≠ l := by
    rintro _ ⟨⟨p, c⟩, ⟨h, h'⟩, rfl⟩ e
    exact (left p c h e).not_ge h'
  have hr : ∀ p ∈ A, p.1 ≠ r := by
    rintro _ ⟨⟨p, c⟩, ⟨h, h'⟩, rfl⟩ e
    exact (right p c h e).not_ge h'
  obtain ⟨f, cf, hf, fix⟩ := switchSides Prod.fst continuous_fst h₁ ha.isClosed hb.isClosed hd hl hr
  let Z := Icc (l, a) (r, b) ∩ {p | f p = p.1}
  have hz : IsCompact Z := isCompact_Icc.inter_right (isClosed_eq cf continuous_fst)
  have good (p) (hp : p ∈ Z) : ∀ c, (p, c) ∉ S := by
    intro c h
    rcases le_total c 0 with h' | h'
    · exact (fix p hp.2).1 ⟨(p, c), ⟨h, h'⟩, rfl⟩
    · exact (fix p hp.2).2 ⟨(p, c), ⟨h, h'⟩, rfl⟩
  have piece (v : Prop) : IsCompact (Z ∩ {p | P p ↔ v}) := by
    refine hz.of_isClosed_subset (isClosed_iff_frequently.mpr ?_) inter_subset_left
    intro p hp
    have h : p ∈ Z := isClosed_iff_frequently.mp hz.isClosed p (hp.mono fun _ h => h.1)
    obtain ⟨q, hq, he⟩ := (hp.and_eventually
      (eventually_nhdsWithin_iff.mp (loc p h.1 (good p h)))).exists
    exact ⟨h, (he hq.1.1).symm.trans hq.2⟩
  by_contra top
  have dis : Disjoint (Z ∩ {p | P p}) (Z ∩ {p | ¬ P p}) :=
    disjoint_left.mpr fun _ h k => k.2 h.2
  have hbot : ∀ p ∈ Z ∩ {p | ¬ P p}, p.2 ≠ a :=
    fun p h e => h.2 (bot p h.1.1 (good p h.1) e)
  have htop : ∀ p ∈ Z ∩ {p | P p}, p.2 ≠ b :=
    fun p h e => top ⟨p, h.1.1, good p h.1, e, h.2⟩
  obtain ⟨g, cg, hg, fix'⟩ := switchSides Prod.snd continuous_snd h₂
    (by simpa using (piece True).isClosed) (by simpa using (piece False).isClosed) dis hbot htop
  have hne : (Icc (l, a) (r, b)).Nonempty := nonempty_Icc.mpr ⟨h₁.le, h₂.le⟩
  obtain ⟨p, hp, he⟩ := MathlibExt.Analysis.Convex.BrouwerFixedPoint.exists_fixedPoint
    isCompact_Icc (by rw [Icc_prod_eq]; exact (convex_Icc _ _).prod (convex_Icc _ _))
    hne (cf.prodMk cg).continuousOn
    (fun p _ => ⟨⟨(hf p).1, (hg p).1⟩, ⟨(hf p).2, (hg p).2⟩⟩)
  have hz' : p ∈ Z := ⟨hp, congrArg Prod.fst he⟩
  obtain ⟨h, k⟩ := fix' p (congrArg Prod.snd he)
  exact k ⟨hz', fun h' => h ⟨hz', h'⟩⟩

end MathlibExt.Topology.Knot.CappedArc
