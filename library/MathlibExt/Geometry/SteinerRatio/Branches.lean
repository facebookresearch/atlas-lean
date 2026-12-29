/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SteinerRatio.Minimum
public import MathlibExt.Geometry.SteinerRatio.Fork
public import MathlibExt.Geometry.SteinerRatio.Barrier
import Mathlib.Tactic.Linarith

/-!
# Junctions of minimum rooted branches

View the tree from any junction as a union of three branches. Moving the
viewpoint to an adjacent junction preserves cost. A terminal at a junction
allows a split into smaller problems. In its absence, a collapsed link between
junctions would expose four positive incident links, contradicting minimality.
-/

@[expose] public section

namespace MathlibExt.Geometry.SteinerRatio

variable {V U : Finset Plane} {L M : ℝ} {p q x y : Plane} {a b c d : Branch}

/-- The inductive network bound for all proper subsets of V. -/
def Smaller (V : Finset Plane) : Prop :=
  ∀ U ⊂ V, ∀ es : Links, Spans es U → Paid U (linkCost es)

/-- The length L is a lower bound for every link network spanning V. -/
def Lower (V : Finset Plane) (L : ℝ) : Prop :=
  ∀ es : Links, Spans es V → L ≤ linkCost es

/-- Two paid networks meeting at a common terminal combine at the sum of their budgets. -/
theorem Paid.glue (ha : Paid V L) (hb : Paid U M) (hp : p ∈ V) (hq : p ∈ U) :
    Paid (V ∪ U) (L + M) := by
  obtain ⟨es, hs, hi, hl⟩ := ha
  obtain ⟨fs, ht, hj, hm⟩ := hb
  refine ⟨es ++ fs, ?_, internal_append.mpr ⟨?_, ?_⟩, by rw [linkCost_append]; linarith⟩
  · intro P hP
    obtain ⟨he, hf⟩ := stable_append.mp hP
    have eq (x : Plane) (hx : x ∈ V ∪ U) : P x ↔ P p :=
      (Finset.mem_union.mp hx).elim (fun h => hs P he x h p hp) (fun h => ht P hf x h p hq)
    exact fun x hx y hy => (eq x hx).trans (eq y hy).symm
  · exact fun e he => ⟨Finset.mem_union_left _ (hi e he).1, Finset.mem_union_left _ (hi e he).2⟩
  · exact fun e he => ⟨Finset.mem_union_right _ (hj e he).1, Finset.mem_union_right _ (hj e he).2⟩

/-- Three clean branches attached at p, partitioning V into their tip sets
and costing L in total. -/
structure Hub (V : Finset Plane) (L : ℝ) (p : Plane) (a b c : Branch) : Prop where
  first : a.Clean
  second : b.Clean
  third : c.Clean
  ab : Disjoint a.leaves b.leaves
  ac : Disjoint a.leaves c.leaves
  bc : Disjoint b.leaves c.leaves
  parts : V = a.leaves ∪ (b.leaves ∪ c.leaves)
  cost : L = a.cost p + b.cost p + c.cost p

namespace Hub

/-- Interchanging the first two branches of a hub preserves its center, terminals and cost. -/
theorem swap (h : Hub V L p a b c) : Hub V L p b a c :=
  ⟨h.second, h.first, h.third, h.ab.symm, h.bc, h.ac,
    by rw [h.parts, Finset.union_left_comm], by rw [h.cost, add_comm (a.cost p)]⟩

/-- Moving the first branch of a hub to the end preserves its center, terminals and cost. -/
theorem rotate (h : Hub V L p a b c) : Hub V L p b c a :=
  ⟨h.second, h.third, h.first, h.bc, h.ab.symm, h.ac.symm,
    by rw [h.parts, Finset.union_comm, Finset.union_assoc], by linarith [h.cost]⟩

/-- If the first branch at `p` forks at `q`, moving the hub to `q` and joining the other
two branches at `p` preserves the terminal set and total cost. -/
theorem reroot (h : Hub V L p (.fork q a b) c d) : Hub V L q a b (.fork p c d) := by
  obtain ⟨ha, hb, hab⟩ := h.first
  have hc := h.ab
  have hd := h.ac
  rw [Branch.leaves, Finset.disjoint_union_left] at hc hd
  refine ⟨ha, hb, ⟨h.second, h.third, h.bc⟩, hab, ?_, ?_, ?_, ?_⟩
  · exact Finset.disjoint_union_right.mpr ⟨hc.1, hd.1⟩
  · exact Finset.disjoint_union_right.mpr ⟨hc.2, hd.2⟩
  · rw [h.parts, Branch.leaves, Branch.leaves, Finset.union_assoc]
  · rw [h.cost, Branch.cost_fork, Branch.cost_fork, norm_sub_rev p q]
    ring

private theorem less (h : Hub V L p a b c) (hp : p ∈ V) : insert p a.leaves ⊂ V := by
  apply (Finset.ssubset_iff_of_subset (Finset.insert_subset hp
    (show a.leaves ⊆ V by rw [h.parts]; exact Finset.subset_union_left))).mpr
  obtain ⟨x, hx⟩ := b.leaves_nonempty
  obtain ⟨y, hy⟩ := c.leaves_nonempty
  rw [h.parts]
  by_cases he : x = p
  · have ne : y ≠ p := fun h' => Finset.disjoint_left.mp h.bc hx (by rwa [he, ← h'])
    exact ⟨y, by simp [hy], by simp [ne, Finset.disjoint_left.mp h.ac.symm hy]⟩
  · exact ⟨x, by simp [hx], by simp [he, Finset.disjoint_left.mp h.ab.symm hx]⟩

private theorem pay_one (h : Hub V L p a b c) (ih : Smaller V) (hp : p ∈ V) :
    Paid (insert p a.leaves) (a.cost p) := by
  apply ih _ (h.less hp) (a.links p)
  intro P hP
  have eq (x : Plane) (hx : x ∈ insert p a.leaves) : P x ↔ P p := by
    rcases Finset.mem_insert.mp hx with rfl | h
    · rfl
    · exact a.connected p hP x h
  exact fun x hx y hy => (eq x hx).trans (eq y hy).symm

/-- If the network bound holds on every proper subset of `V` but `V` cannot be paid for
at the cost of a hub spanning `V`, the center of that hub is not a terminal. -/
theorem nonterminal (h : Hub V L p a b c) (ih : Smaller V) (bad : ¬ Paid V L) : p ∉ V := by
  intro hp
  have g := (h.pay_one ih hp).glue (h.rotate.pay_one ih hp) (Finset.mem_insert_self p _)
    (Finset.mem_insert_self p _)
  have g' := g.glue (h.rotate.rotate.pay_one ih hp) (Finset.mem_union_left _
    (Finset.mem_insert_self p _)) (Finset.mem_insert_self p _)
  apply bad
  rw [h.cost]
  have e : (insert p a.leaves ∪ insert p b.leaves) ∪ insert p c.leaves = V := by
    rw [h.parts] at hp ⊢
    ext z
    simp only [Finset.mem_union, Finset.mem_insert] at hp ⊢
    by_cases he : z = p
    · subst z; tauto
    · tauto
  rwa [e] at g'

end Hub

private def Exposed (a : Branch) (p q : Plane) : Prop :=
  p ≠ q ∧ ∃ s : Links, a.cost p = ‖p - q‖ + linkCost s ∧
    ∀ P, Stable s P → (P p ↔ P q) → ∀ z ∈ a.leaves, P z ↔ P p

private theorem exposed_head (h : p ≠ a.head) : Exposed a p a.head := by
  refine ⟨h, ?_⟩
  cases a with
  | tip x =>
    exact ⟨[], by simp [Branch.head],
      fun _ _ e => by simpa [Branch.leaves, Branch.head] using e.symm⟩
  | fork x l r =>
    exact ⟨l.links x ++ r.links x, by simp [Branch.head, Branch.cost, Branch.links],
      fun P hs e => Branch.connected _ _ (stable_cons.mpr ⟨e, hs⟩)⟩

private theorem Exposed.left (h : Exposed a p q) (b : Branch) : Exposed (.fork p a b) p q := by
  obtain ⟨hn, s, hs, he⟩ := h
  refine ⟨hn, s ++ b.links p, by simp [hs, ← add_assoc]; rfl, ?_⟩
  intro P hP hq z hz
  obtain ⟨hp, hb⟩ := stable_append.mp hP
  exact (Finset.mem_union.mp hz).elim (he P hp hq z) (b.connected p hb z)

private theorem Exposed.right (h : Exposed b p q) (a : Branch) : Exposed (.fork p a b) p q := by
  obtain ⟨hn, s, hs, he⟩ := h
  refine ⟨hn, s ++ a.links p, ?_, ?_⟩
  · rw [Branch.cost_fork, hs, linkCost_append, sub_self, norm_zero, zero_add]
    unfold Branch.cost
    ring
  intro P hP hq z hz
  obtain ⟨hp, ha⟩ := stable_append.mp hP
  exact (Finset.mem_union.mp hz).elim (a.connected p ha z) (he P hp hq z)

private theorem expose (a : Branch) (hp : p ∉ a.leaves) : ∃ q, Exposed a p q := by
  induction a with
  | tip x => exact ⟨x, exposed_head (by simpa [Branch.leaves, Branch.head] using hp)⟩
  | fork x a b ha _ =>
    by_cases he : p = x
    · subst x
      obtain ⟨q, hq⟩ := ha (fun h => hp (Finset.mem_union_left _ h))
      exact ⟨q, hq.left b⟩
    · exact ⟨_, exposed_head he⟩

namespace Hub

private theorem bound (h : Hub V L p a b c) (hl : Lower V L)
    (ha : Exposed a p x) (hb : Exposed b p y) :
    inner ℝ (bearing p x) (bearing p y) ≤ -(1 / 2 : ℝ) := by
  obtain ⟨hx, es, he, h₁⟩ := ha
  obtain ⟨hy, fs, hf, h₂⟩ := hb
  apply no_shortening hx hy
  intro z
  let s : Links := (p, z) :: (z, x) :: (z, y) :: (es ++ fs ++ c.links p)
  have hc : Spans s V := by
    intro P hP
    simp only [s, stable_cons, stable_append] at hP
    obtain ⟨hp, hu, hv, ⟨h₃, h₄⟩, h₅⟩ := hP
    have eq (i : Plane) (hi : i ∈ V) : P i ↔ P p := by
      rw [h.parts, Finset.mem_union, Finset.mem_union] at hi
      rcases hi with hi | hi | hi
      · exact h₁ P h₃ (hp.trans hu) _ hi
      · exact h₂ P h₄ (hp.trans hv) _ hi
      · exact c.connected p h₅ _ hi
    exact fun i hi j hj => (eq i hi).trans (eq j hj).symm
  have hb := hl _ hc
  simp only [s, linkCost_cons, linkCost_append] at hb
  have hs := h.cost
  rw [he, hf, Branch.cost] at hs
  linarith

/-- If a hub costs no more than any network spanning its terminals and its center is not a
terminal, the head of its first branch differs from the center. -/
theorem separated (h : Hub V L p a b c) (hl : Lower V L) (hn : p ∉ V) :
    p ≠ a.head := by
  intro he
  rw [h.parts] at hn
  cases a with
  | tip x =>
    change p = x at he
    exact hn (Finset.mem_union_left _ (by simp [Branch.leaves, he]))
  | fork x s t =>
    change p = x at he
    subst x
    simp only [Branch.leaves, Finset.mem_union, not_or] at hn
    obtain ⟨u, hu⟩ := expose s hn.1.1
    obtain ⟨v, hv⟩ := expose t hn.1.2
    obtain ⟨w, hw⟩ := expose b hn.2.1
    obtain ⟨z, hz⟩ := expose c hn.2.2
    have hf := fork_of_bounds (bearing_unit hu.1) (bearing_unit hv.1) (bearing_unit hw.1)
      (h.reroot.bound hl hu hv) (h.bound hl (hu.left t) hw) (h.bound hl (hv.right s) hw)
    exact hf.no_fourth (h.rotate.rotate.swap.bound hl (hu.left t) hz)
      (h.rotate.rotate.swap.bound hl (hv.right s) hz) (h.rotate.bound hl hw hz)

/-- At a nonterminal hub of globally minimum length, all three initial links
have positive length and their unit directions form a fork. -/
theorem directions (h : Hub V L p a b c) (hl : Lower V L) (hn : p ∉ V) :
    Fork (bearing p a.head) (bearing p b.head) (bearing p c.head) := by
  have ha := h.separated hl hn
  have hb := h.rotate.separated hl hn
  have hc := h.rotate.rotate.separated hl hn
  exact fork_of_bounds (bearing_unit ha) (bearing_unit hb) (bearing_unit hc)
    (h.bound hl (exposed_head ha) (exposed_head hb))
    (h.rotate.rotate.swap.bound hl (exposed_head ha) (exposed_head hc))
    (h.rotate.bound hl (exposed_head hb) (exposed_head hc))

end Hub

/-- The links beyond the first vertex. -/
def Branch.rest : Branch → Links
  | .tip _ => []
  | .fork x l r => l.links x ++ r.links x

/-- The links of a branch attached at `p` start with the link from `p` to its head,
followed by the links in `rest`. -/
theorem Branch.links_eq (a : Branch) (p : Plane) :
    a.links p = (p, a.head) :: a.rest := by cases a <;> rfl

/-- A branch costs the distance from its attachment point to its head plus the total
length of the remaining links. -/
theorem Branch.cost_eq (a : Branch) (p : Plane) :
    a.cost p = ‖p - a.head‖ + linkCost a.rest := by rw [Branch.cost, Branch.links_eq, linkCost_cons]

/-- A predicate stable across the links beyond the head of a branch takes the same truth
value at every tip as at the head. -/
theorem Branch.rest_connected (a : Branch) {P : Plane → Prop} (h : Stable a.rest P) :
    ∀ x ∈ a.leaves, P x ↔ P a.head :=
  a.connected a.head (by rw [Branch.links_eq]; exact stable_cons.mpr ⟨Iff.rfl, h⟩)

private theorem Branch.rest_endpoints (a : Branch) {P : Plane → Prop} (h : Stable a.rest P) :
    ∀ e ∈ a.rest, P e.1 ↔ P a.head := by
  have g := a.endpoints_connected a.head (P := P)
  rw [a.links_eq, stable_cons] at g
  exact fun e he => g ⟨Iff.rfl, h⟩ e (List.mem_cons_of_mem _ he)

private theorem along_step {outside : Bool → Plane → Prop} {u v : Plane}
    (hn : p ≠ a.head) (hu : u = bearing p a.head)
    (hf : ∀ x, OnLinks (a.links p) x → outside true x)
    (hnxt : Alternating outside a.head v u) :
    Alternating outside p u v := by
  have ht : 0 < ‖p - a.head‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hn)
  have he : ‖p - a.head‖ • u = a.head - p := hu.symm ▸ bearing_scale _ _
  refine .step ht ?_ ?_
  · intro s hs hle
    apply hf
    rw [a.links_eq]
    refine ⟨(p, a.head), List.mem_cons_self, s / ‖p - a.head‖,
      ⟨div_nonneg hs ht.le, (div_le_one ht).mpr hle⟩, ?_⟩
    change AffineMap.lineMap p a.head (s / ‖p - a.head‖) = p + s • u
    rw [AffineMap.lineMap_apply_module', ← he, smul_smul, div_mul_cancel₀ _ ht.ne', add_comm]
  · rwa [he, add_sub_cancel]

private theorem Hub.walk (h : Hub V L p a b c) (hl : Lower V L) (ih : Smaller V)
    (bad : ¬ Paid V L) {outside : Bool → Plane → Prop}
    (hf : ∀ z, OnLinks c.rest z → outside true z)
    (ht : ∀ z ∈ c.leaves, outside false z) (u v : Plane)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : inner ℝ u v = 1 / 2)
    (he : inner ℝ (-bearing p c.head) u = -(1 / 2 : ℝ)) :
    Alternating outside c.head u v := by
  induction c generalizing p a b u v with
  | tip x => exact .terminal (ht x (by simp [Branch.leaves]))
  | fork q s t is' it =>
    have g := h.rotate.rotate.reroot
    have hn := g.nonterminal ih bad
    have hg := g.directions hl hn
    have hq : inner ℝ (bearing q (Branch.fork p a b).head) u = -(1 / 2 : ℝ) := by
      rw [Branch.head, bearing_rev]
      exact he
    change Alternating outside q u v
    rcases hg.exits hu hq with hs | hs
    · have sub : s.links q ⊆ (Branch.fork q s t).rest := List.subset_append_left ..
      have ext : ∀ z, OnLinks (s.links q) z → outside true z :=
        fun z ⟨e, hm, hw⟩ => hf z ⟨e, sub hm, hw⟩
      apply along_step (g.separated hl hn) hs ext
      apply is' g.rotate _ (fun z hz => ht z (Finset.mem_union_left _ hz))
        v u hv hu (by rwa [real_inner_comm])
      · rw [← hs, inner_neg_left, huv]
      · intro z hz
        apply ext
        rw [Branch.links_eq]
        obtain ⟨e, hm, hw⟩ := hz
        exact ⟨e, List.mem_cons_of_mem _ hm, hw⟩
    · have sub : t.links q ⊆ (Branch.fork q s t).rest := List.subset_append_right ..
      have ext : ∀ z, OnLinks (t.links q) z → outside true z :=
        fun z ⟨e, hm, hw⟩ => hf z ⟨e, sub hm, hw⟩
      apply along_step (g.rotate.separated hl hn) hs ext
      apply it g.rotate.rotate _ (fun z hz => ht z (Finset.mem_union_right _ hz))
        v u hv hu (by rwa [real_inner_comm])
      · rw [← hs, inner_neg_left, huv]
      · intro z hz
        apply ext
        rw [Branch.links_eq]
        obtain ⟨e, hm, hw⟩ := hz
        exact ⟨e, List.mem_cons_of_mem _ hm, hw⟩

/-- Outside attachment points, expressed relative to o. A full-price link
may end at the head or on any remaining link. A deferred link must end at a tip. -/
def Branch.outside (a : Branch) (o : Plane) (hit : Bool) (z : Plane) : Prop :=
  if hit then z + o = a.head ∨ OnLinks a.rest (z + o) else z + o ∈ a.leaves

private theorem shift_walk {outside : Bool → Plane → Prop} {u v : Plane} (o : Plane)
    (h : Alternating (fun hit z => outside hit (z - o)) p u v) :
    Alternating outside (p - o) u v := by
  induction h with
  | terminal ht => exact .terminal ht
  | @step x d e t ht hs _ ih =>
    rw [add_sub_right_comm] at ih
    exact .step ht (fun s ha hb => by rw [← add_sub_right_comm]; exact hs s ha hb) ih

/-- In a minimum hub where induction on proper subsets holds and the terminal
bound fails, the third branch supplies outside attachments for a fork frame
whose first arm points back from the third head to the hub. -/
theorem Hub.offers {u v w : Plane} (h : Hub V L p a b c) (hl : Lower V L)
    (ih : Smaller V) (bad : ¬ Paid V L) (g : Fork u v w)
    (hu : -bearing p c.head = u) (o : Plane) :
    Offers g.frame (c.head - o) (c.outside o) := by
  apply offers_of_walks
  · simp [Branch.outside]
  intro side
  have hw (d e : Plane) (hd : ‖d‖ = 1) (he : ‖e‖ = 1) (hde : inner ℝ d e = 1 / 2)
      (hud : inner ℝ u d = -(1 / 2 : ℝ)) :
      Alternating (c.outside o) (c.head - o) d e := by
    refine shift_walk o (h.walk hl ih bad ?_ ?_ d e hd he hde (by rwa [hu]))
    · intro z hz
      simp [Branch.outside, hz]
    · intro z hz
      simp [Branch.outside, hz]
  obtain ⟨h₁, h₂, h₃, h₄⟩ := g.rays
  cases side
  · rw [h₁, h₂]
    exact hw _ _ g.right (by rw [norm_neg, g.stem])
      (by rw [inner_neg_right, g.rotate.angle, neg_neg]) g.angle
  · rw [h₃, h₄]
    exact hw _ _ g.stem (by rw [norm_neg, g.right])
      (by rw [inner_neg_right, g.rotate.swap.angle, neg_neg]) g.rotate.rotate.swap.angle

end MathlibExt.Geometry.SteinerRatio
