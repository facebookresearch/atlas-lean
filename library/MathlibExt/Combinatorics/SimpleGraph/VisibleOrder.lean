/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.SimpleGraph.Planarity
public import Mathlib.Combinatorics.SimpleGraph.Finite
import MathlibExt.Combinatorics.Graph.FiveColorDrawing
import MathlibExt.Combinatorics.Graph.FiveColorTheorem
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two orders for straight-line planarity of cubic graphs

Think of inserting the vertices in increasing order of height, placing each new vertex so
high that it can see every exposed vertex. A vertex is exposed if no edge spanning it in the
horizontal order has a higher endpoint. We derive the two orders from an arbitrary drawing by
removing vertices in reverse order. Only comparisons of ranks enter the certificate.
-/

open Finset MetaMathlibExt.FiveColor

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- A horizontal order and an insertion order, given by injective ranks. For every edge, each
vertex strictly between its ends horizontally and inserted before the later endpoint has no
neighbour inserted after that endpoint. -/
@[expose] public def VisibleOrder (G : SimpleGraph V) (x y : V → ℕ) : Prop :=
  Function.Injective x ∧ Function.Injective y ∧
  ∀ ⦃a b c d⦄, G.Adj a b → G.Adj c d → x a < x c → x c < x b →
    y c < max (y a) (y b) → y d ≤ max (y a) (y b)

namespace VisibleOrder

/-! ### Sweeping a drawing

For a remaining edge `ab`, write `R a b u` for its signed crossing count with the upward
ray from `u`. At each exposed vertex `u` we keep a potential `P u` on remaining vertices whose
difference across each edge not incident to `u` equals `R a b u`. It starts at zero for the
leftmost vertex. Moving the ray's origin from `v` along `vc` updates the potential by a
correction `jump v c`, by the signed sweep identity in the five-colour theorem.
-/

variable (D : Drawing G)

private noncomputable def R (a b u : V) := rayEdge D a b (D.x u) (D.y u)
private noncomputable def ltX (a b : V) := tick (D.x a < D.x b)
private noncomputable def jump (v c a : V) := R D v c a - ltX D v a + ltX D c a

private lemma ltX_add {a b : V} (hne : a ≠ b) : ltX D a b + ltX D b a = 1 := by
  rcases lt_or_gt_of_ne (D.xinj.ne hne) with h | h <;> simp [ltX, tick, h, h.not_gt]

private lemma jump_eq {v c a : V} (h : D.x v < D.x c) (ha : a ≠ c)
    (hn : Span D v c (D.x a) → D.y a ≠ D.height v c (D.x a)) :
    jump D v c a = -cut D v c (D.x v) (D.x c) a := by
  have hac := D.xinj.ne ha
  by_cases hv : D.x v < D.x a
  · rcases lt_or_gt_of_ne hac with hc | hc
    · have ht := hn ⟨(min_le_left ..).trans hv.le, hc.le.trans (le_max_right ..)⟩
      rcases lt_or_gt_of_ne ht with hy | hy <;>
        simp [jump, R, rayEdge, cut, ltX, tick, hv, hv.le, hc.le, hc.not_ge, hc.not_gt,
          hy, hy.not_gt]
    · simp [jump, R, rayEdge, cut, ltX, tick, hv, hv.le, hc, hc.le, hc.not_ge]
  · have hv' : D.x a < D.x v := lt_of_le_of_ne (not_lt.mp hv) (D.xinj.ne (by
      intro e; subst a; exact hn ⟨min_le_left .., le_max_left ..⟩ (D.height_left ..).symm))
    simp [jump, R, rayEdge, cut, ltX, tick, hv, hv'.not_ge, (hv'.trans h).not_ge,
      (hv'.trans h).not_gt]

private lemma sweep_right {a b v c : V} (hab : G.Adj a b) (hvc : G.Adj v c)
    (hav : a ≠ v) (hbv : b ≠ v) (hac : a ≠ c) (hbc : b ≠ c) (h : D.x v < D.x c) :
    R D a b c - R D a b v = jump D v c b - jump D v c a := by
  have sep (z : ℝ) (hz : Span D v c z) (ht : Span D a b z) :
      D.height v c z ≠ D.height a b z := by
    intro he
    obtain ⟨w, hw, hw', -⟩ := shared_of_equal D hab hvc
      (pair_ne_of_mem_notMem (Set.mem_insert a _) ⟨hav, hac⟩) ht hz he.symm
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw hw'
    grind
  have hs := edge_diff D (p := v) (q := c) hab.ne h.le (fun z hz ht =>
    sep z ⟨(min_le_left ..).trans hz, ht.trans (le_max_right ..)⟩)
  rw [D.height_left, D.height_right hvc.ne] at hs
  rw [jump_eq D h hbc (fun ht he => sep _ ht (span_last D a b)
    (he.symm.trans (D.height_right hab.ne).symm)), jump_eq D h hac (fun ht he =>
      sep _ ht (span_first D a b) (he.symm.trans (D.height_left ..).symm))]
  unfold R
  omega

private lemma sweep {a b v c : V} (hab : G.Adj a b) (hvc : G.Adj v c)
    (hav : a ≠ v) (hbv : b ≠ v) (hac : a ≠ c) (hbc : b ≠ c) :
    R D a b c - R D a b v = jump D v c b - jump D v c a := by
  rcases lt_or_gt_of_ne (D.xinj.ne hvc.ne) with h | h
  · exact sweep_right D hab hvc hav hbv hac hbc h
  have hs := sweep_right D hab hvc.symm hac hbc hav hbv h
  unfold jump R at *
  rw [rayEdge_rev D hvc.ne, rayEdge_rev D hvc.ne] at hs
  omega

/-! ### The exposed vertices

Comparing two exposed vertices uses their original horizontal order, reversed when the sum of
mutual potentials is odd. When a vertex is removed its previously unexposed neighbours take its
place as a block. Chords between exposed vertices cannot alternate, by `sweep`.
-/

private def before (P : V → V → ℤ) (a b : V) : Prop :=
  (ltX D a b - P a b + P b a) % 2 = 1

private lemma reverse (P : V → V → ℤ) {a b : V} (hne : a ≠ b) :
    before D P a b ↔ ¬before D P b a := by
  have := ltX_add D hne
  unfold before
  omega

private lemma irrefl (P : V → V → ℤ) (a : V) : ¬before D P a a := by
  simp [before, ltX, tick]

private structure Rim (r s : Finset V) (P : V → V → ℤ) : Prop where
  sub : s ⊆ r
  outer : ∀ v ∈ s, (∃ u ∉ r, G.Adj v u) ∨ (P v = 0 ∧ ∀ u ∈ r, D.x v ≤ D.x u)
  pot : ∀ v ∈ s, ∀ a ∈ r, ∀ b ∈ r, G.Adj a b → a ≠ v → b ≠ v → R D a b v = P v b - P v a
  trans : ∀ a ∈ s, ∀ b ∈ s, ∀ c ∈ s, before D P a b → before D P b c → before D P a c

variable {D} {r s : Finset V} {P : V → V → ℤ}

private lemma no_alternate (H : Rim D r s P) {a b c d : V} (ha : a ∈ s) (hb : b ∈ s)
    (hc : c ∈ s) (hd : d ∈ s) (hac : G.Adj a c) (hbd : G.Adj b d)
    (hab : before D P a b) (hbc : before D P b c) (hcd : before D P c d) : False := by
  have hbd' := H.trans _ hb _ hc _ hd hbc hcd
  have had := H.trans _ ha _ hb _ hd hab hbd'
  have n {x y : V} (h : before D P x y) : x ≠ y := fun he => irrefl D P y (he ▸ h)
  have hcb := (reverse D P (n hbc)).mp hbc
  have hs := sweep D hac hbd (n hab) (n hbc).symm (n had) (n hcd)
  rw [H.pot d hd _ (H.sub ha) _ (H.sub hc) hac (n had) (n hcd),
    H.pot b hb _ (H.sub ha) _ (H.sub hc) hac (n hab) (n hbc).symm] at hs
  unfold jump at hs
  rw [H.pot c hc _ (H.sub hb) _ (H.sub hd) hbd (n hbc) (n hcd).symm,
    H.pot a ha _ (H.sub hb) _ (H.sub hd) hbd (n hab).symm (n had).symm] at hs
  have h₁ := ltX_add D (n hab)
  have h₂ := ltX_add D (n had)
  have h₃ := ltX_add D (n hbc)
  have h₄ := ltX_add D (n hcd)
  unfold before at hab hcd had hcb
  omega

private noncomputable def pos (D : Drawing G) (s : Finset V) (P : V → V → ℤ) (a : V) := by
  classical
  exact (s.filter fun b => before D P b a).card

private lemma pos_lt (H : Rim D r s P) {a b : V} (ha : a ∈ s) (hb : b ∈ s) :
    pos D s P a < pos D s P b ↔ before D P a b := by
  classical
  have go {u v : V} (hu : u ∈ s) (hv : v ∈ s) (h : before D P u v) :
      pos D s P u < pos D s P v := by
    apply card_lt_card
    refine ⟨monotone_filter_right _ (fun w hw hw' => H.trans w hw u hu v hv hw' h), ?_⟩
    intro hsub
    exact irrefl D P u (mem_filter.mp (hsub (mem_filter.mpr ⟨hu, h⟩))).2
  refine ⟨fun h => ?_, go ha hb⟩
  have hne : a ≠ b := by rintro rfl; exact lt_irrefl _ h
  rw [reverse D P hne]
  exact fun hb' => h.not_ge (go hb ha hb').le

-- Take a vertex in the shortest nonempty gap of a chord. Any chord skipping another
-- exposed vertex from there either has a shorter gap or alternates with the first one.
private lemma pick (H : Rim D r s P) (hs : s.Nonempty) :
    ∃ v ∈ s, ∀ a ∈ s, G.Adj v a → ∀ b ∈ s,
      ¬(before D P v b ∧ before D P b a) ∧ ¬(before D P a b ∧ before D P b v) := by
  classical
  let x := pos D s P
  have lt {a b : V} (ha : a ∈ s) (hb : b ∈ s) : x a < x b ↔ before D P a b := pos_lt H ha hb
  let T := (s ×ˢ s).filter fun p => G.Adj p.1 p.2 ∧ ∃ v ∈ s, x p.1 < x v ∧ x v < x p.2
  by_cases h : T.Nonempty
  · obtain ⟨⟨a, c⟩, hm, hmin⟩ := exists_min_image T (fun p => x p.2 - x p.1) h
    obtain ⟨hmem, hac, v, hv, hav, hvc⟩ := mem_filter.mp hm
    obtain ⟨ha, hc⟩ := mem_product.mp hmem
    change x a < x v at hav
    change x v < x c at hvc
    refine ⟨v, hv, fun d hd hvd b hb => ?_⟩
    constructor
    · rintro ⟨hv', hd'⟩
      have hvb := (lt hv hb).mpr hv'
      have hbd := (lt hb hd).mpr hd'
      have hle : x d ≤ x c := le_of_not_gt fun hcd => no_alternate H ha hv hc hd hac hvd
        ((lt ha hv).mp hav) ((lt hv hc).mp hvc) ((lt hc hd).mp hcd)
      have hm : x c - x a ≤ x d - x v := hmin (v, d) (mem_filter.mpr
        ⟨mem_product.mpr ⟨hv, hd⟩, hvd, b, hb, hvb, hbd⟩)
      omega
    · rintro ⟨hd', hv'⟩
      have hdb := (lt hd hb).mpr hd'
      have hbv := (lt hb hv).mpr hv'
      have hle : x a ≤ x d := le_of_not_gt fun hda => no_alternate H hd ha hv hc hvd.symm hac
        ((lt hd ha).mp hda) ((lt ha hv).mp hav) ((lt hv hc).mp hvc)
      have hm : x c - x a ≤ x v - x d := hmin (d, v) (mem_filter.mpr
        ⟨mem_product.mpr ⟨hd, hv⟩, hvd.symm, b, hb, hdb, hbv⟩)
      omega
  · obtain ⟨v, hv⟩ := hs
    refine ⟨v, hv, fun a ha hadj b hb => ⟨fun h₁ => h ⟨(v, a), mem_filter.mpr
      ⟨mem_product.mpr ⟨hv, ha⟩, hadj, b, hb, (lt hv hb).mpr h₁.1, (lt hb ha).mpr h₁.2⟩⟩,
      fun h₂ => h ⟨(a, v), mem_filter.mpr ⟨mem_product.mpr ⟨ha, hv⟩, hadj.symm, b, hb,
        (lt ha hb).mpr h₂.1, (lt hb hv).mpr h₂.2⟩⟩⟩⟩

private lemma root_lt (D : Drawing G) (Q : V → V → ℤ) {v a b : V}
    (hva : D.x v < D.x a) (hvb : D.x v < D.x b) (hab : D.x a < D.x b)
    (ha : Q a = jump D v a) (hb : Q b = jump D v b) :
    before D Q a b ↔ D.slope v a < D.slope v b := by
  have he : D.y a < D.height v b (D.x a) ↔ D.slope v a < D.slope v b := by
    simpa only [D.height_right (ne_of_apply_ne D.x hva.ne)] using
      D.height_lt_iff_slope (b := a) (c := b) hva
  simp only [before, ha, hb, jump, R, rayEdge, ltX, tick, hva, hvb, hva.le, hvb.le, hab,
    hab.le, hab.not_ge, hab.not_gt, he]
  by_cases h : D.slope v a < D.slope v b <;> simp [h]

variable [DecidableEq V]

private noncomputable def advance (D : Drawing G) (s : Finset V) (P : V → V → ℤ) (v a : V) :
    V → ℤ := if a ∈ s then P a else fun w => P v w + jump D v a w

private noncomputable def frontier (G : SimpleGraph V) (r s : Finset V) (v : V) : Finset V := by
  classical
  exact (r.erase v).filter fun a => a ∈ s ∨ G.Adj v a

private lemma at_front {a v : V} : a ∈ frontier G r s v ↔
    a ≠ v ∧ a ∈ r ∧ (a ∈ s ∨ G.Adj v a) := by
  simp [frontier, and_assoc]

private lemma old_order (H : Rim D r s P) {v a b : V} (hv : v ∈ s)
    (ha : a ∈ frontier G r s v) (hb : b ∈ s) (hbv : b ≠ v) :
    before D (advance D s P v) a b ↔ before D P (if a ∈ s then a else v) b := by
  obtain ⟨-, har, ha'⟩ := at_front.mp ha
  by_cases h : a ∈ s
  · simp [before, advance, h, hb]
  have hab : a ≠ b := fun he => h (he ▸ hb)
  have he := H.pot b hb v (H.sub hv) a har (ha'.resolve_left h) hbv.symm hab
  simp only [before, advance, ite_eq_right h, ite_eq_left hb, jump, he]
  ring_nf

-- This is where cubicity matters. Away from the start of a component, one edge already
-- leads out of `r`, so at most two neighbours join the frontier. At the start, all three
-- can join, but their order is the slope order at the leftmost vertex.
private lemma new_order [Fintype V] [DecidableRel G.Adj] (hg : G.IsRegularOfDegree 3)
    (H : Rim D r s P) {v a b c : V} (hv : v ∈ s) (ha : a ∈ frontier G r s v)
    (hb : b ∈ frontier G r s v) (hc : c ∈ frontier G r s v)
    (ha' : a ∉ s) (hb' : b ∉ s) (hc' : c ∉ s) (hab : before D (advance D s P v) a b)
    (hbc : before D (advance D s P v) b c) (hca : before D (advance D s P v) c a) : False := by
  let Q := advance D s P v
  have ne {x y : V} (h : before D Q x y) : x ≠ y := by rintro rfl; exact irrefl D Q _ h
  have nab := ne hab
  have nbc := ne hbc
  have nca := ne hca
  obtain ⟨-, har, hvA⟩ := at_front.mp ha
  obtain ⟨-, hbr, hvB⟩ := at_front.mp hb
  obtain ⟨-, hcr, hvC⟩ := at_front.mp hc
  have hva := hvA.resolve_left ha'
  have hvb := hvB.resolve_left hb'
  have hvc := hvC.resolve_left hc'
  rcases H.outer v hv with ⟨u, hu, hvu⟩ | ⟨hp, hx⟩
  · have hua : u ≠ a := fun h => hu (h ▸ har)
    have hub : u ≠ b := fun h => hu (h ▸ hbr)
    have huc : u ≠ c := fun h => hu (h ▸ hcr)
    have hsub : ({u, a, b, c} : Finset V) ⊆ G.neighborFinset v := by
      simp [Finset.insert_subset_iff, hva, hvb, hvc, hvu]
    have := card_le_card hsub
    simp [G.card_neighborFinset_eq_degree, hg v, hua, hub, huc, nab, nca.symm, nbc] at this
  · have go {p q : V} (hvp : G.Adj v p) (hvq : G.Adj v q) (hpr : p ∈ r) (hqr : q ∈ r)
        (hp' : p ∉ s) (hq' : q ∉ s) (h : before D Q p q) : D.slope v p < D.slope v q := by
      have hxp := (hx p hpr).lt_of_ne (D.xinj.ne hvp.ne)
      have hxq := (hx q hqr).lt_of_ne (D.xinj.ne hvq.ne)
      have ep : Q p = jump D v p := by ext; simp [Q, advance, hp', hp]
      have eq : Q q = jump D v q := by ext; simp [Q, advance, hq', hp]
      rcases lt_or_gt_of_ne (D.xinj.ne (ne h)) with h' | h'
      · exact (root_lt D Q hxp hxq h' ep eq).mp h
      · exact lt_of_le_of_ne (not_lt.mp (fun ht => (reverse D Q (ne h)).mp h
          ((root_lt D Q hxq hxp h' eq ep).mpr ht))) (D.slope_ne hvp hvq hxp hxq (ne h))
    exact lt_asymm (go hvc hva hcr har hc' ha' hca)
      ((go hva hvb har hbr ha' hb' hab).trans (go hvb hvc hbr hcr hb' hc' hbc))

private lemma advance_rim [Fintype V] [DecidableRel G.Adj] (hg : G.IsRegularOfDegree 3)
    (H : Rim D r s P) {v : V} (hv : v ∈ s) :
    Rim D (r.erase v) (frontier G r s v) (advance D s P v) := by
  let T := frontier G r s v
  let Q := advance D s P v
  refine ⟨fun a ha => mem_erase.mpr ⟨(at_front.mp ha).1, (at_front.mp ha).2.1⟩, ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨-, -, ha'⟩ := at_front.mp ha
    by_cases has : a ∈ s
    · rw [advance, ite_eq_left has]
      rcases H.outer a has with ⟨u, hu, hadj⟩ | ⟨hp, hx⟩
      · exact Or.inl ⟨u, fun h => hu (mem_of_mem_erase h), hadj⟩
      · exact Or.inr ⟨hp, fun w hw => hx w (mem_of_mem_erase hw)⟩
    · exact Or.inl ⟨v, by simp, (ha'.resolve_left has).symm⟩
  · intro u hu a ha b hb hab hau hbu
    obtain ⟨hav, ha⟩ := mem_erase.mp ha
    obtain ⟨hbv, hb⟩ := mem_erase.mp hb
    by_cases h : u ∈ s
    · simpa only [advance, ite_eq_left h] using H.pot u h a ha b hb hab hau hbu
    have hs := sweep D hab ((at_front.mp hu).2.2.resolve_left h) hav hbv hau hbu
    simp only [advance, ite_eq_right h]
    rw [H.pot v hv a ha b hb hab hav hbv] at hs
    omega
  · let f (a : V) := if a ∈ s then a else v
    have hf (a : V) : f a ∈ s := by unfold f; split <;> assumption
    have lift {a b : V} (ha : a ∈ T) (hb : b ∈ T) (h : before D P (f a) (f b)) :
        before D Q a b := by
      by_cases hs : b ∈ s
      · simpa only [f, ite_eq_left hs] using
          (old_order H hv ha hs (at_front.mp hb).1).mpr (by simpa [f, hs] using h)
      have has : a ∈ s := by
        by_contra hna
        exact irrefl D P v (by simpa [f, hna, hs] using h)
      rw [reverse D Q (show a ≠ b by grind), old_order H hv hb has (at_front.mp ha).1]
      rw [reverse D P (show f a ≠ f b by
        intro e; rw [e] at h; exact irrefl D P _ h)] at h
      simpa [f, has] using h
    have cycle {a b c : V} (ha : a ∈ T) (hb : b ∈ T) (hc : c ∈ T) (hab : before D Q a b)
        (hbc : before D Q b c) (hca : before D Q c a) (cs : c ∈ s) : False := by
      have ne {x y : V} (h : before D Q x y) : x ≠ y := by rintro rfl; exact irrefl D Q _ h
      have h₁ : before D P (f b) c := (old_order H hv hb cs (at_front.mp hc).1).mp hbc
      have h₂ : before D P c (f a) := by
        rw [reverse D P (show c ≠ f a by
          have := ne hca; have := (at_front.mp hc).1; unfold f; split <;> assumption)]
        exact fun h => (reverse D Q (ne hca)).mp hca
          ((old_order H hv ha cs (at_front.mp hc).1).mpr h)
      exact (reverse D Q (ne hab)).mp hab
        (lift hb ha (H.trans _ (hf b) c cs _ (hf a) h₁ h₂))
    intro a ha b hb c hc hab hbc
    have nac : a ≠ c := by
      rintro rfl
      have nab : a ≠ b := by rintro rfl; exact irrefl D Q _ hab
      exact (reverse D Q nab).mp hab hbc
    rw [reverse D Q nac]
    intro hca
    exact new_order hg H hv ha hb hc (cycle hb hc ha hbc hca hab)
      (cycle hc ha hb hca hab hbc) (cycle ha hb hc hab hbc hca) hab hbc hca

/-! ### Reinsertion -/

-- In the layout of `r`, every vertex of `s` is exposed. The order on `s` is prescribed,
-- whereas the order of the remaining vertices is chosen by the recursion.
private structure Layout (D : Drawing G) (r s : Finset V) (P : V → V → ℤ) (x y : V → ℕ) : Prop where
  xi : Set.InjOn x ↑r
  yi : Set.InjOn y ↑r
  order : ∀ a ∈ s, ∀ b ∈ s, x a < x b ↔ before D P a b
  clear : ∀ a ∈ r, ∀ b ∈ r, ∀ c ∈ r, G.Adj a b → x a < x c → x c < x b →
    y c < max (y a) (y b) → c ∉ s ∧ ∀ d ∈ r, G.Adj c d → y d ≤ max (y a) (y b)

private lemma insert_x (H : Rim D r s P) {v : V} (hv : v ∈ s) {x y : V → ℕ}
    (L : Layout D (r.erase v) (frontier G r s v) (advance D s P v) x y) :
    ∃ X : V → ℕ, Set.InjOn X ↑r ∧ (∀ a ≠ v, X a = 2 * (x a + 1)) ∧
      ∀ a ∈ s, ∀ b ∈ s, X a < X b ↔ before D P a b := by
  classical
  let S := s.filter fun a => before D P a v
  let m := S.sup fun a => x a + 1
  let X (a : V) := if a = v then 2 * m + 1 else 2 * (x a + 1)
  have ex (a : V) (ha : a ≠ v) : X a = 2 * (x a + 1) := by simp [X, ha]
  have old {a b : V} (ha : a ∈ s) (hb : b ∈ s) (hav : a ≠ v) (hbv : b ≠ v) :
      x a < x b ↔ before D P a b := by
    have ha' := (at_front (G := G)).mpr ⟨hav, H.sub ha, Or.inl ha⟩
    have hb' := (at_front (G := G)).mpr ⟨hbv, H.sub hb, Or.inl hb⟩
    rw [L.order _ ha' _ hb', old_order H hv ha' hb hbv, ite_eq_left ha]
  have cut {a : V} (ha : a ∈ s) (hav : a ≠ v) : X a < X v ↔ before D P a v := by
    rw [ex a hav, show X v = 2 * m + 1 by simp [X]]
    constructor
    · intro hx
      by_contra h
      have h' := (reverse D P hav.symm).mpr h
      have hm : m ≤ x a := Finset.sup_le fun b hb => by
        obtain ⟨hb, hbefore⟩ := mem_filter.mp hb
        have hbv : b ≠ v := by rintro rfl; exact irrefl D P b hbefore
        exact (old hb ha hbv hav).mpr (H.trans b hb v hv a ha hbefore h')
      omega
    · intro h
      have hle : x a + 1 ≤ m := Finset.le_sup (f := fun u => x u + 1) (mem_filter.mpr ⟨ha, h⟩)
      omega
  have hxi : Set.InjOn X ↑r := by
    intro a ha b hb he
    by_cases av : a = v <;> by_cases bv : b = v <;>
      simp only [X, av, bv, ↓reduceIte] at he ⊢
    · omega
    · omega
    · exact L.xi (mem_erase.mpr ⟨av, ha⟩) (mem_erase.mpr ⟨bv, hb⟩) (by omega)
  refine ⟨X, hxi, ex, fun a ha b hb => ?_⟩
  by_cases bv : b = v
  · subst b
    by_cases av : a = v
    · subst a; simp [irrefl]
    exact cut ha av
  by_cases av : a = v
  · subst a
    rw [reverse D P (Ne.symm bv), ← cut hb bv, not_lt, lt_iff_le_and_ne]
    simp [show X v ≠ X b from fun h => bv (hxi (H.sub hb) (H.sub hv) h.symm)]
  rw [ex _ av, ex _ bv, ← old ha hb av bv]
  omega

private lemma reinsert (H : Rim D r s P) {v : V} (hv : v ∈ s) (hgap :
    ∀ a ∈ s, G.Adj v a → ∀ b ∈ s, ¬(before D P v b ∧ before D P b a) ∧
      ¬(before D P a b ∧ before D P b v)) {x y : V → ℕ}
    (L : Layout D (r.erase v) (frontier G r s v) (advance D s P v) x y) :
    ∃ X Y, Layout D r s P X Y := by
  obtain ⟨X, hxi, ex, ord⟩ := insert_x H hv L
  let Y (a : V) := if a = v then r.sup y + 1 else y a
  have ey (a : V) (ha : a ≠ v) : Y a = y a := by simp [Y, ha]
  have high (a : V) (ha : a ∈ r) (hne : a ≠ v) : Y a < Y v := by
    simpa [Y, hne] using (le_sup (f := y) ha : y a ≤ r.sup y)
  have top (a : V) (ha : a ∈ r) : Y a ≤ Y v := by
    by_cases h : a = v
    · exact le_of_eq (congrArg Y h)
    exact (high a ha h).le
  have clear (a : V) (ha : a ∈ r) (hadj : G.Adj v a) (b : V) (hb : b ∈ s) :
      ¬(X v < X b ∧ X b < X a) ∧ ¬(X a < X b ∧ X b < X v) := by
    by_cases has : a ∈ s
    · simp only [ord v hv b hb, ord b hb a has, ord a has b hb, ord b hb v hv]
      exact hgap a has hadj b hb
    by_cases hbv : b = v
    · subst b; simp
    have ha' : a ∈ frontier G r s v := at_front.mpr ⟨hadj.ne', ha, Or.inr hadj⟩
    have hb' : b ∈ frontier G r s v := at_front.mpr ⟨hbv, H.sub hb, Or.inl hb⟩
    have he : x a < x b ↔ X v < X b := by
      rw [L.order _ ha' _ hb', old_order H hv ha' hb hbv, ite_eq_right has, ord v hv b hb]
    rw [ex a hadj.ne', ex b hbv]
    rw [ex b hbv] at he
    omega
  refine ⟨X, Y, hxi, ?_, ord, ?_⟩
  · intro a ha b hb he
    by_cases av : a = v
    · subst a; by_contra h; exact (high b hb (Ne.symm h)).ne he.symm
    by_cases bv : b = v
    · subst b; exact ((high a ha av).ne he).elim
    rw [ey a av, ey b bv] at he
    exact L.yi (mem_erase.mpr ⟨av, ha⟩) (mem_erase.mpr ⟨bv, hb⟩) he
  · intro a ha b hb c hc hab hac hcb hy
    by_cases av : a = v
    · subst a
      exact ⟨fun hs => (clear b hb hab c hs).1 ⟨hac, hcb⟩,
        fun d hd _ => (top d hd).trans (le_max_left ..)⟩
    by_cases bv : b = v
    · subst b
      exact ⟨fun hs => (clear a ha hab.symm c hs).2 ⟨hac, hcb⟩,
        fun d hd _ => (top d hd).trans (le_max_right ..)⟩
    have cv : c ≠ v := by
      rintro rfl
      exact hy.not_ge (max_le (top a ha) (top b hb))
    rw [ex a av, ex c cv] at hac
    rw [ex c cv, ex b bv] at hcb
    rw [ey c cv, ey a av, ey b bv] at hy
    obtain ⟨hn, hd⟩ := L.clear a (mem_erase.mpr ⟨av, ha⟩) b (mem_erase.mpr ⟨bv, hb⟩)
      c (mem_erase.mpr ⟨cv, hc⟩) hab (by omega) (by omega) hy
    have h : ¬(c ∈ s ∨ G.Adj v c) := fun h => hn (at_front.mpr ⟨cv, hc, h⟩)
    refine ⟨fun hs => h (Or.inl hs), fun d hmem hadj => ?_⟩
    have dv : d ≠ v := by rintro rfl; exact h (Or.inr hadj.symm)
    rw [ey d dv, ey a av, ey b bv]
    exact hd d (mem_erase.mpr ⟨dv, hmem⟩) hadj

omit [DecidableEq V] in
private lemma layout_exists [Fintype V] [DecidableRel G.Adj] (hg : G.IsRegularOfDegree 3)
    (H : Rim D r s P) : ∃ x y, Layout D r s P x y := by
  classical
  induction r using Finset.strongInductionOn generalizing s P with
  | _ r ih =>
    by_cases hr : r.Nonempty
    · have step {t : Finset V} {Q : V → V → ℤ} (K : Rim D r t Q) (ht : t.Nonempty) :
          ∃ x y, Layout D r t Q x y := by
        obtain ⟨v, hv, hgap⟩ := pick K ht
        obtain ⟨x, y, L⟩ := ih _ (erase_ssubset (K.sub hv)) (advance_rim hg K hv)
        exact reinsert K hv hgap L
      by_cases hs : s.Nonempty
      · exact step H hs
      -- A new component starts with its leftmost vertex exposed.
      obtain ⟨v, hv, hmin⟩ := exists_min_image r D.x hr
      have K : Rim D r {v} 0 := by
        refine ⟨singleton_subset_iff.mpr hv, ?_, ?_, ?_⟩
        · simp only [mem_singleton, forall_eq]; exact Or.inr ⟨rfl, hmin⟩
        · intro u hu a ha b hb _ hau hbu
          obtain rfl := mem_singleton.mp hu
          have hxa := (hmin a ha).lt_of_ne (D.xinj.ne hau.symm)
          have hxb := (hmin b hb).lt_of_ne (D.xinj.ne hbu.symm)
          simp [R, rayEdge, tick, hxa.not_ge, hxb.not_ge]
        · simp [irrefl]
      obtain ⟨x, y, L⟩ := step K (singleton_nonempty _)
      refine ⟨x, y, L.xi, L.yi, fun a ha => (hs ⟨a, ha⟩).elim,
        fun a ha b hb c hc hadj h₁ h₂ hy => ⟨fun h => hs ⟨c, h⟩,
          (L.clear a ha b hb c hc hadj h₁ h₂ hy).2⟩⟩
    · rw [not_nonempty_iff_eq_empty.mp hr] at H ⊢
      have hs : s = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun a ha => notMem_empty a (H.sub ha)
      subst s
      exact ⟨0, 0, by constructor <;> simp⟩

omit [DecidableEq V] in
private lemma compress [Fintype V] (x : V → ℕ) (hx : Function.Injective x) :
    ∃ X : V → ℕ, Function.Injective X ∧ (∀ a, X a ≤ Fintype.card V) ∧
      ∀ a b, X a < X b ↔ x a < x b := by
  let X (a : V) := (univ.filter fun b => x b < x a).card
  have h {a b : V} (hab : x a < x b) : X a < X b := by
    apply card_lt_card
    refine ⟨monotone_filter_right _ (fun _ _ h => h.trans hab), fun hs => ?_⟩
    exact lt_irrefl _ (mem_filter.mp (hs (mem_filter.mpr ⟨mem_univ a, hab⟩))).2
  refine ⟨X, fun a b he => hx ?_, fun _ => card_le_univ _, fun a b => ⟨fun he => ?_, h⟩⟩
  · exact le_antisymm (le_of_not_gt fun h' => (h h').ne he.symm)
      (le_of_not_gt fun h' => (h h').ne he)
  · rcases lt_trichotomy (x a) (x b) with h' | h' | h'
    · exact h'
    · exact (he.ne (congrArg X (hx h'))).elim
    · exact (lt_asymm he (h h')).elim

omit [DecidableEq V] in
/-- Every finite cubic graph with a straight-line planar drawing has a visible order with
both ranks bounded by the number of vertices. -/
public theorem of_planar [Fintype V] [DecidableRel G.Adj] (hg : G.IsRegularOfDegree 3)
    (hp : G.IsPlanar) : ∃ x y, G.VisibleOrder x y ∧
      ∀ a, x a ≤ Fintype.card V ∧ y a ≤ Fintype.card V := by
  classical
  cases isEmpty_or_nonempty V with
  | inl h =>
    exact ⟨0, 0, ⟨Function.injective_of_subsingleton _, Function.injective_of_subsingleton _,
      fun a => isEmptyElim a⟩, fun a => isEmptyElim a⟩
  | inr h =>
    obtain ⟨D⟩ := drawing_of_planar hp
    have H : Rim D univ ∅ 0 := by constructor <;> simp
    obtain ⟨x, y, L⟩ := layout_exists hg H
    obtain ⟨X, hX, bx, ex⟩ := compress x (fun a b => L.xi (mem_univ a) (mem_univ b))
    obtain ⟨Y, hY, by', ey⟩ := compress y (fun a b => L.yi (mem_univ a) (mem_univ b))
    refine ⟨X, Y, ⟨hX, hY, ?_⟩, fun a => ⟨bx a, by' a⟩⟩
    intro a b c d hab hcd hac hcb hy
    have e (u : V) : Y u < max (Y a) (Y b) ↔ y u < max (y a) (y b) := by
      simp only [lt_max_iff, ey]
    have hle := (L.clear a (mem_univ _) b (mem_univ _) c (mem_univ _) hab
      ((ex ..).mp hac) ((ex ..).mp hcb) ((e c).mp hy)).2 d (mem_univ _) hcd
    simpa only [← not_lt, max_lt_iff, ey] using hle

end VisibleOrder

namespace VisibleOrder

/-! ### Recovering a drawing

The actual heights can grow exponentially: only their order is certified. Choose the base
large enough that a new point is above every line through two older points, even extrapolated
across the entire horizontal range. -/

private noncomputable def orient (a b c : ℝ × ℝ) :=
  (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

private lemma flip (a b c : ℝ × ℝ) : orient a b c = -orient a c b := by unfold orient; ring

private lemma swap (a b c : ℝ × ℝ) : orient a b c = -orient b a c := by unfold orient; ring

private lemma above {m : ℕ} {x y : V → ℕ} (hx : ∀ u, x u ≤ m) {a b c : V}
    (hab : x a < x b) (ha : y a < y c) (hb : y b < y c) :
    let f (i : V) : ℝ × ℝ := (x i, ((m : ℝ) + 2) ^ y i)
    0 < orient (f a) (f b) (f c) := by
  let B := (m : ℝ) + 2
  let k := max (y a) (y b)
  have hB : 1 ≤ B := by unfold B; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hA : B ^ y a ≤ B ^ k := pow_le_pow_right₀ hB (le_max_left ..)
  have hD : B ^ y b ≤ B ^ k := pow_le_pow_right₀ hB (le_max_right ..)
  have hC : B ^ (k + 1) ≤ B ^ y c := pow_le_pow_right₀ hB (max_lt ha hb)
  rw [pow_succ] at hC
  have hB' : 0 < B := lt_of_lt_of_le zero_lt_one hB
  have hgap : (m : ℝ) * B ^ k < B ^ y c - B ^ y a := by
    have h : B ^ k * B = B ^ k * (m + 2 : ℝ) := rfl
    linarith [pow_pos hB' k]
  have hdx : (1 : ℝ) ≤ (x b : ℝ) - x a := by
    rw [le_sub_iff_add_le]; exact_mod_cast (show 1 + x a ≤ x b by omega)
  have hbound : |(x c : ℝ) - x a| ≤ m := by
    rw [abs_le]
    have h₁ : (x a : ℝ) ≤ m := by exact_mod_cast hx a
    have h₂ : (x c : ℝ) ≤ m := by exact_mod_cast hx c
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (x c), Nat.cast_nonneg (α := ℝ) (x a)]
  have hy : |B ^ y b - B ^ y a| ≤ B ^ k := by
    rw [abs_le]; constructor <;> linarith [pow_pos hB' (y a), pow_pos hB' (y b)]
  apply sub_pos.mpr
  calc
    _ ≤ |(B ^ y b - B ^ y a) * ((x c : ℝ) - x a)| := le_abs_self _
    _ ≤ B ^ k * m := by rw [abs_mul]; exact mul_le_mul hy hbound (abs_nonneg _) (pow_pos hB' _).le
    _ < B ^ y c - B ^ y a := by rw [mul_comm]; exact hgap
    _ ≤ _ := le_mul_of_one_le_left
      ((mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (pow_pos hB' k).le).trans hgap.le) hdx

private lemma on_line {a b p : ℝ × ℝ} (hp : p ∈ Segment a b) : orient a b p = 0 := by
  obtain ⟨t, -, -, hx, hy⟩ := hp
  unfold orient; rw [hx, hy]; ring

private lemma disjoint_side {a b c d p : ℝ × ℝ} (hp : p ∈ Segment a b) (hq : p ∈ Segment c d)
    (hc : 0 < orient a b c) (hd : 0 < orient a b d) : False := by
  obtain ⟨t, ht, ht', hx, hy⟩ := hq
  have h : orient a b p = (1 - t) * orient a b c + t * orient a b d := by
    unfold orient; rw [hx, hy]; ring
  rw [on_line hp] at h
  rcases lt_or_eq_of_le ht with ht | ht
  · exact (add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht') hc.le) (mul_pos ht hd)).ne h
  · rw [← ht] at h; linarith

private lemma common {a b c p : ℝ × ℝ} (hp : p ∈ Segment a b) (hq : p ∈ Segment a c)
    (hne : orient a b c ≠ 0) : p = a := by
  obtain ⟨t, -, -, hx, hy⟩ := hq
  have he : orient a b p = t * orient a b c := by unfold orient; rw [hx, hy]; ring
  rw [on_line hp] at he
  have ht := (mul_eq_zero.mp he.symm).resolve_right hne
  exact Prod.ext (by simpa [ht] using hx) (by simpa [ht] using hy)

-- For disjoint edges `ab` and `cd` with `b` highest, either `a` is between `c` and `d`
-- horizontally (so both endpoints of `cd` are below `a` by visibility), or the endpoints
-- of `cd` are strictly on the same side of the line through `ab`.
private lemma separate {x y : V → ℕ} (H : G.VisibleOrder x y) (f : V → ℝ × ℝ)
    (hy : ∀ a b, y a < y b → (f a).2 < (f b).2)
    (ho : ∀ a b c, x a < x b → y a < y c → y b < y c → 0 < orient (f a) (f b) (f c))
    {a b c d : V} (hab : G.Adj a b) (hcd : G.Adj c d) (ac : a ≠ c) (ad : a ≠ d)
    (ha : y a < y b) (hc : y c < y b) (hd : y d < y b) {p : ℝ × ℝ}
    (hp : p ∈ Segment (f a) (f b)) (hq : p ∈ Segment (f c) (f d)) : False := by
  have between {u w : V} (huw : G.Adj u w) (h₁ : x u < x a) (h₂ : x a < x w)
      (hu : y u < y b) (hw : y w < y b) (h : p ∈ Segment (f u) (f w)) : False := by
    have hle : max (y u) (y w) ≤ y a := le_of_not_gt fun h' =>
      (max_lt hu hw).not_ge (H.2.2 huw hab h₁ h₂ h')
    have h₃ := hy u a ((le_max_left ..).trans hle |>.lt_of_ne (H.2.1.ne (ne_of_apply_ne x h₁.ne)))
    have h₄ := hy w a ((le_max_right ..).trans hle |>.lt_of_ne (H.2.1.ne (ne_of_apply_ne x h₂.ne')))
    obtain ⟨s, hs, -, -, es⟩ := hp
    obtain ⟨t, ht, ht', -, et⟩ := h
    have he := mul_nonneg hs (sub_nonneg.mpr (hy a b ha).le)
    rcases lt_or_eq_of_le ht with ht | ht
    · linarith only [es, et, he, mul_pos ht (sub_pos.mpr h₄),
        mul_nonneg (sub_nonneg.mpr ht') (sub_nonneg.mpr h₃.le)]
    · rw [← ht] at et
      linarith
  rcases lt_or_gt_of_ne (H.1.ne ac) with h₁ | h₁ <;>
    rcases lt_or_gt_of_ne (H.1.ne ad) with h₂ | h₂
  · rw [segment_swap] at hp
    have eq (u : V) : orient (f b) (f a) (f u) = orient (f a) (f u) (f b) := by
      rw [swap, flip, neg_neg]
    exact disjoint_side hp hq ((eq c).symm ▸ ho a c b h₁ ha hc) ((eq d).symm ▸ ho a d b h₂ ha hd)
  · exact between hcd.symm h₂ h₁ hd hc (by rwa [segment_swap])
  · exact between hcd h₁ h₂ hc hd hq
  · have eq (u : V) : orient (f a) (f b) (f u) = orient (f u) (f a) (f b) := by
      rw [flip, swap, neg_neg]
    exact disjoint_side hp hq ((eq c).symm ▸ ho c a b h₁ hc ha) ((eq d).symm ▸ ho d a b h₂ hd ha)

/-- Any finite graph with a visible order admits a crossing-free straight-line drawing. -/
public theorem planar [Finite V] {x y : V → ℕ} (H : G.VisibleOrder x y) : G.IsPlanar := by
  classical
  let _ := Fintype.ofFinite V
  let m := univ.sup x
  let f (i : V) : ℝ × ℝ := (x i, ((m : ℝ) + 2) ^ y i)
  have inj : Function.Injective f := fun i j h => H.1 (Nat.cast_injective (R := ℝ)
    (show (x i : ℝ) = x j from congrArg Prod.fst h))
  have hy (a b : V) (h : y a < y b) : (f a).2 < (f b).2 :=
    pow_lt_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) m]) h
  have ho (a b c : V) (hab : x a < x b) (ha : y a < y c) (hb : y b < y c) :
      0 < orient (f a) (f b) (f c) := above (fun u => le_sup (mem_univ u)) hab ha hb
  have nz {a b c : V} (hab : a ≠ b) (ha : y a < y c) (hb : y b < y c) :
      orient (f a) (f b) (f c) ≠ 0 := by
    rcases lt_or_gt_of_ne (H.1.ne hab) with h | h
    · exact (ho a b c h ha hb).ne'
    · rw [swap]; exact neg_ne_zero.mpr (ho b a c h hb ha).ne'
  have nc {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
      orient (f a) (f b) (f c) ≠ 0 := by
    have h₁ := H.2.1.ne hab
    have h₂ := H.2.1.ne hac
    have h₃ := H.2.1.ne hbc
    by_cases h : y a < y c ∧ y b < y c
    · exact nz hab h.1 h.2
    by_cases h' : y a < y b ∧ y c < y b
    · rw [flip]; exact neg_ne_zero.mpr (nz hac h'.1 h'.2)
    rw [swap, flip, neg_neg]; exact nz hbc (by omega) (by omega)
  have below {a b c d : V} (hab : G.Adj a b) (hcd : G.Adj c d)
      (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d)
      (h : max (y c) (y d) < max (y a) (y b)) {p : ℝ × ℝ}
      (hp : p ∈ Segment (f a) (f b)) (hq : p ∈ Segment (f c) (f d)) : False := by
    rcases lt_or_gt_of_ne (H.2.1.ne hab.ne) with h' | h'
    · exact separate H f hy ho hab hcd ac ad h' (by omega) (by omega) hp hq
    · exact separate H f hy ho hab.symm hcd bc bd h' (by omega) (by omega)
        (by rwa [segment_swap]) hq
  refine Or.inr ⟨f, inj, fun _ _ h => inj.ne h.ne, ?_⟩
  rintro a b c d hab hcd hne p ⟨hp, hq⟩
  simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  by_cases ac : a = c
  · subst c
    have bd : b ≠ d := by rintro rfl; exact hne rfl
    have e := common hp hq (nc hab.ne hcd.ne bd)
    exact ⟨Or.inl e, Or.inl e⟩
  by_cases ad : a = d
  · subst d
    have bc : b ≠ c := by rintro rfl; exact hne (Set.pair_comm ..)
    rw [segment_swap] at hq
    have e := common hp hq (nc hab.ne ac bc)
    exact ⟨Or.inl e, Or.inr e⟩
  by_cases bc : b = c
  · subst c
    rw [segment_swap] at hp
    have e := common hp hq (nc hab.ne' hcd.ne ad)
    exact ⟨Or.inr e, Or.inl e⟩
  by_cases bd : b = d
  · subst d
    rw [segment_swap] at hp hq
    have e := common hp hq (nc hab.ne' hcd.ne' ac)
    exact ⟨Or.inr e, Or.inr e⟩
  exfalso
  have h : max (y a) (y b) ≠ max (y c) (y d) := by
    have := H.2.1.ne ac
    have := H.2.1.ne ad
    have := H.2.1.ne bc
    have := H.2.1.ne bd
    omega
  rcases lt_or_gt_of_ne h with h | h
  · exact below hcd hab (Ne.symm ac) (Ne.symm bc) (Ne.symm ad) (Ne.symm bd) h hq hp
  · exact below hab hcd ac ad bc bd h hp hq

end VisibleOrder
end SimpleGraph
