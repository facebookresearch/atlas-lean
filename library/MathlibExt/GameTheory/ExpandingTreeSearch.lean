/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Topology.UnitInterval
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Expanding search on a finite binary tree

Whole edges are inspected at unit speed in parent-before-child order. The payoff counts all
edges completed up to the target leaf, not just the edges on its path. Arbitrary interleaving
between the two branches is allowed. We do not model continuous allocations of search effort.

Source: Steve Alpern and Thomas Lidbetter, [*Constant Factor Approximate Solutions for Expanding Search on General Networks*](https://arxiv.org/abs/1608.05390v1),
v1, 18 August 2016, §4, Definitions 6–8 and Theorem 9, pp. 7–8, citing their 2013 results.
-/

@[expose] public section

namespace MathlibExt.GameTheory.ExpandingTreeSearch

open Finset

/-- **Finite mixed actions.**
For an action type $X$, a lottery either returns a single action or chooses between two finite
lotteries with complementary probabilities $p$ and $1-p$, where $0\le p\le1$.

Source: Alpern and Lidbetter, [arXiv:1608.05390v1](https://arxiv.org/abs/1608.05390v1),
18 August 2016, §4, Definitions 6 and 8 (finite random choices in the tree strategies). -/
inductive Draw (X : Type*) where
  | pure (x : X)
  | mix (p : unitInterval) (a b : Draw X)

/-- **Expectation over a finite lottery.**
For a finite lottery on any type and a real payoff on its outcomes, take the payoff at a pure
outcome and the probability-weighted average at every binary choice.

Source: Alpern and Lidbetter, [arXiv:1608.05390v1](https://arxiv.org/abs/1608.05390v1),
18 August 2016, §4 (mixed search time). -/
noncomputable def Draw.mean {X : Type*} : Draw X → (X → ℝ) → ℝ
  | .pure x, f => f x
  | .mix p a b, f => p.val * a.mean f + (1 - p.val) * b.mean f

/-- **Sequential sampling from finite lotteries.**
For action types $X,Y$, sample a finite lottery on $X$, then sample the finite lottery on $Y$
assigned to the realized action. The result is again a finite lottery on actual outcomes.

Source: Alpern and Lidbetter, [arXiv:1608.05390v1](https://arxiv.org/abs/1608.05390v1),
18 August 2016, §4, Definition 8 (recursive randomization). -/
def Draw.bind {X Y : Type*} : Draw X → (X → Draw Y) → Draw Y
  | .pure x, f => f x
  | .mix p a b, f => .mix p (a.bind f) (b.bind f)

private theorem bind_mean {X Y : Type*} (a : Draw X) (f : X → Draw Y) (g : Y → ℝ) :
    (a.bind f).mean g = a.mean (fun x => (f x).mean g) := by
  induction a <;> simp [Draw.bind, Draw.mean, *]

private theorem mean_const {X : Type*} (a : Draw X) (c : ℝ) : a.mean (fun _ => c) = c := by
  induction a <;> simp [Draw.mean, *]; ring

private theorem mean_add {X : Type*} (a : Draw X) (f g : X → ℝ) :
    a.mean (fun x => f x + g x) = a.mean f + a.mean g := by
  induction a <;> simp [Draw.mean, *]; ring

private theorem mean_mono {X : Type*} (a : Draw X) {f g : X → ℝ} (h : ∀ x, f x ≤ g x) :
    a.mean f ≤ a.mean g := by
  induction a with
  | pure x => exact h x
  | mix p a b ha hb =>
    exact add_le_add (mul_le_mul_of_nonneg_left ha p.property.1)
      (mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr p.property.2))

/-- **Finite binary search trees with positive edge lengths.**
An arc ends at a leaf, a stem adds an edge before a smaller tree, and a fork joins two branches
at their roots. The Boolean index marks whether the tree begins with an edge: both fork arms
must do so. The tree has at least one edge, all lengths are strictly positive reals, and unary
vertices are permitted.

Source: Alpern and Lidbetter, [arXiv:1608.05390v1](https://arxiv.org/abs/1608.05390v1),
18 August 2016, §4, pp. 7–8, finite binary tree setting. -/
inductive Tree : Bool → Type where
  | arc (w : {x : ℝ // 0 < x}) : Tree true
  | stem {k} (w : {x : ℝ // 0 < x}) (t : Tree k) : Tree true
  | fork (l r : Tree true) : Tree false

namespace Tree

variable {k : Bool}

/-- **Edge identities.**
In a nonempty finite rooted binary tree, distinguish each edge by its position: a new stem
has its own edge, and the two arms of a fork have disjoint edge sets.

Source: Alpern and Lidbetter, [arXiv:1608.05390v1](https://arxiv.org/abs/1608.05390v1),
18 August 2016, §§1–2 (arc-by-arc searches). -/
abbrev Edge : {k : Bool} → Tree k → Type
  | _, .arc _ => Unit
  | _, .stem _ t => Option t.Edge
  | _, .fork l r => l.Edge ⊕ r.Edge

instance edgeFintype : {k : Bool} → (t : Tree k) → Fintype t.Edge
  | _, .arc _ => inferInstanceAs (Fintype Unit)
  | _, .stem _ t => letI := edgeFintype t; inferInstanceAs (Fintype (Option t.Edge))
  | _, .fork l r =>
    letI := edgeFintype l
    letI := edgeFintype r
    inferInstanceAs (Fintype (l.Edge ⊕ r.Edge))

/-- **Target leaves.**
A nonempty finite rooted binary tree has one target at each terminal endpoint. Adding an
initial stem preserves the targets, and at a fork each target belongs to exactly one arm.

Source: Alpern and Lidbetter, [arXiv:1608.05390v1](https://arxiv.org/abs/1608.05390v1),
18 August 2016, §4, Definition 6, p. 7. -/
abbrev Leaf : {k : Bool} → Tree k → Type
  | _, .arc _ => Unit
  | _, .stem _ t => t.Leaf
  | _, .fork l r => l.Leaf ⊕ r.Leaf

/-- **Edge length.**
For any edge of a finite rooted binary tree with positive real lengths, its length is the time
needed to inspect it completely, with no travel charge on already searched edges.

Source: Alpern and Lidbetter, [arXiv:1608.05390v1](https://arxiv.org/abs/1608.05390v1),
18 August 2016, §2, Definition 1. -/
def weight : {k : Bool} → (t : Tree k) → t.Edge → ℝ
  | _, .arc w, _ => w.val
  | _, .stem w t, e => Option.elim e w.val t.weight
  | _, .fork l r, e => Sum.elim l.weight r.weight e

/-- **Terminal edge of a leaf.**
On a nonempty finite rooted binary tree the target at a terminal endpoint is discovered upon
completion of its incident edge. This map identifies that edge in the whole tree.

Source: Alpern and Lidbetter, [arXiv:1608.05390v1](https://arxiv.org/abs/1608.05390v1),
18 August 2016, §§2, 4, leaf targets. -/
def last : {k : Bool} → (t : Tree k) → t.Leaf → t.Edge
  | _, .arc _, _ => ()
  | _, .stem _ t, y => some (t.last y)
  | _, .fork l r, y => Sum.elim (fun z => Sum.inl (l.last z)) (fun z => Sum.inr (r.last z)) y

/-- **Total branch length.**
For a finite nonempty rooted binary tree, add the positive lengths of all its edges, counting
each edge once. Denote this quantity by $\mu$.

Source: Alpern and Lidbetter, [arXiv:1608.05390v1](https://arxiv.org/abs/1608.05390v1),
18 August 2016, §§2, 4, pp. 7–8. -/
def mass : {k : Bool} → Tree k → ℝ
  | _, .arc w => w.val
  | _, .stem w t => w.val + t.mass
  | _, .fork l r => l.mass + r.mass

/-- **Strictly positive tree length.**
Every finite rooted binary tree in the model has a nonempty set of positive-length edges,
so its total length is positive.

Source: Alpern and Lidbetter, [arXiv:1608.05390v1](https://arxiv.org/abs/1608.05390v1),
18 August 2016, §4, Definitions 6–8; positivity for this encoding is proved here. -/
theorem mpos (t : Tree k) : 0 < t.mass := by
  induction t with
  | arc w => exact w.property
  | stem w _ h => exact add_pos w.property h
  | fork _ _ hl hr => exact add_pos hl hr

private theorem wpos (t : Tree k) (e : t.Edge) : 0 < t.weight e := by
  induction t with
  | arc w => exact w.property
  | stem w t ih => cases e with | none => exact w.property | some a => exact ih a
  | fork l r hl hr => cases e with | inl a => exact hl a | inr a => exact hr a

private theorem total (t : Tree k) : (∑ e, t.weight e) = t.mass := by
  induction t with
  | arc w => change (∑ _ : Unit, w.val) = _; simp [mass]
  | stem w t ih => exact (Fintype.sum_option _).trans (congrArg (w.val + ·) ih)
  | fork l r hl hr => exact (Fintype.sum_sum_type _).trans (congrArg₂ (· + ·) hl hr)

/-- **Root-to-leaf distance.**
For a leaf of a finite nonempty rooted binary tree with positive edge lengths, its distance
from the root sums precisely the lengths on its unique route, excluding the opposite arm at
every fork.

Source: Alpern and Lidbetter, [arXiv:1608.05390v1](https://arxiv.org/abs/1608.05390v1),
18 August 2016, §4, Definition 7, p. 7. -/
def depth : {k : Bool} → (t : Tree k) → t.Leaf → ℝ
  | _, .arc w, _ => w.val
  | _, .stem w t, y => w.val + t.depth y
  | _, .fork l r, y => Sum.elim l.depth r.depth y

/-- **Equal branch density law.**
On a finite nonempty positive-length binary tree, sample a target leaf by selecting each fork
arm with probability equal to its total length divided by the combined length of both arms.
Follow stems deterministically. Thus the two conditional arm masses per unit length coincide.

Source: Alpern and Lidbetter, [arXiv:1608.05390v1](https://arxiv.org/abs/1608.05390v1),
18 August 2016, §4, Definition 6, p. 7. -/
noncomputable def ebd : {k : Bool} → (t : Tree k) → Draw t.Leaf
  | _, .arc _ => .pure ()
  | _, .stem _ t => t.ebd
  | _, .fork l r => .mix ⟨l.mass / (l.mass + r.mass),
      div_nonneg l.mpos.le (add_pos l.mpos r.mpos).le,
      (div_le_one₀ (add_pos l.mpos r.mpos)).mpr (by linarith [r.mpos])⟩
      (l.ebd.bind (fun x => .pure (Sum.inl x))) (r.ebd.bind (fun x => .pure (Sum.inr x)))

/-- **Mean leaf distance.**
On a finite nonempty positive-length binary tree, $D$ is the expected distance from the root
of a leaf sampled with the equal-branch-density probabilities.

Source: Alpern and Lidbetter, [arXiv:1608.05390v1](https://arxiv.org/abs/1608.05390v1),
18 August 2016, §4, Definition 7, p. 7. -/
noncomputable def D (t : Tree k) := t.ebd.mean t.depth

private theorem fork_mean (l r : Tree true) (f : (fork l r).Leaf → ℝ) :
    (fork l r).ebd.mean f =
      (l.mass * l.ebd.mean (fun y => f (Sum.inl y)) +
        r.mass * r.ebd.mean (fun y => f (Sum.inr y))) / (l.mass + r.mass) := by
  simp only [ebd, Draw.mean, bind_mean]
  have h := add_pos l.mpos r.mpos
  field_simp; ring

private theorem D_stem (w) (t : Tree k) : (stem w t).D = w.val + t.D := by
  change t.ebd.mean (fun y => w.val + t.depth y) = _
  rw [mean_add, mean_const]; rfl

private theorem D_bounds (t : Tree k) : 0 ≤ t.D ∧ t.D ≤ t.mass := by
  induction t with
  | arc w => exact ⟨w.property.le, le_rfl⟩
  | stem w t ih => rw [D_stem]; exact ⟨add_nonneg w.property.le ih.1, add_le_add_right ih.2 _⟩
  | fork l r hl hr =>
    change 0 ≤ (fork l r).ebd.mean _ ∧ _
    have hD : (fork l r).D = (l.mass * l.D + r.mass * r.D) / (l.mass + r.mass) :=
      fork_mean l r (fork l r).depth
    change 0 ≤ (fork l r).D ∧ (fork l r).D ≤ l.mass + r.mass
    rw [hD]; have h := add_pos l.mpos r.mpos
    refine ⟨div_nonneg (add_nonneg (mul_nonneg l.mpos.le hl.1) (mul_nonneg r.mpos.le hr.1)) h.le,
      (div_le_iff₀ h).mpr ?_⟩
    nlinarith [mul_le_mul_of_nonneg_left hl.2 l.mpos.le, mul_le_mul_of_nonneg_left hr.2 r.mpos.le,
      mul_pos l.mpos r.mpos]

/-- **Ancestor precedence for edge ranks.**
Natural-number ranks on the distinct edges of a finite positive-length rooted binary tree
respect precedence when each incoming stem precedes every edge below it. At a fork the
condition applies separately to each arm, with no constraint between arms.

Source: Alpern and Lidbetter, [arXiv:1608.05390v1](https://arxiv.org/abs/1608.05390v1),
18 August 2016, §§1–2, whole-edge specialization of expanding search. -/
def Precedes : {k : Bool} → (t : Tree k) → (t.Edge → ℕ) → Prop
  | _, .arc _, _ => True
  | _, .stem _ t, f => (∀ e : t.Edge, f none < f (some e)) ∧ t.Precedes (f ∘ some)
  | _, .fork l r, f => l.Precedes (f ∘ Sum.inl) ∧ r.Precedes (f ∘ Sum.inr)

/-- **Legal discrete expanding orders.**
For a finite nonempty positive-length rooted binary tree, assign distinct natural ranks to
all edges, with each ancestor preceding its descendants. Reading edges in increasing rank
then searches each edge once from its already reached endpoint. Gaps in ranks take no time;
incomparable edges from different branches may interleave arbitrarily.

Source: Alpern and Lidbetter, [arXiv:1608.05390v1](https://arxiv.org/abs/1608.05390v1),
18 August 2016, §§1–2, discrete arc-order model. -/
abbrev Order (t : Tree k) := {f : t.Edge → ℕ // Function.Injective f ∧ t.Precedes f}

/-- **Length searched up to a rank.**
For natural edge ranks on a finite nonempty positive-length rooted binary tree, sum the lengths
of the edges whose ranks do not exceed the given cutoff. With a legal order this is elapsed
inspection time at that cutoff; it includes any completed edges in other branches.

Source: Alpern and Lidbetter, [arXiv:1608.05390v1](https://arxiv.org/abs/1608.05390v1),
18 August 2016, §§1–2, unit-speed inspection. -/
noncomputable def spent (t : Tree k) (f : t.Edge → ℕ) (n : ℕ) : ℝ :=
  ∑ e, if f e ≤ n then t.weight e else 0

/-- **Time to complete a target leaf.**
For a legal discrete expanding order $s$ on a finite nonempty positive-length rooted binary
tree $t$ and a target leaf $y$, charge the lengths of all edges ranked no later than its
terminal edge. Both players use the same known tree and edge lengths.

Source: Alpern and Lidbetter, [arXiv:1608.05390v1](https://arxiv.org/abs/1608.05390v1),
18 August 2016, §2, capture time and §4, leaf game. -/
noncomputable def time (t : Tree k) (s : t.Order) (y : t.Leaf) := t.spent s.val (s.val (t.last y))

private theorem spent_stem (w) (t : Tree k) (f : (stem w t).Edge → ℕ) (n : ℕ) :
    (stem w t).spent f n = (if f none ≤ n then w.val else 0) + t.spent (f ∘ some) n :=
  Fintype.sum_option _

private theorem spent_fork (l r : Tree true) (f : (fork l r).Edge → ℕ) (n : ℕ) :
    (fork l r).spent f n = l.spent (f ∘ Sum.inl) n + r.spent (f ∘ Sum.inr) n :=
  Fintype.sum_sum_type _

private theorem spent_mono (t : Tree k) (f : t.Edge → ℕ) : Monotone (t.spent f) := by
  intro a b hab
  apply sum_le_sum; intro e _; split_ifs <;> first | rfl | exact (wpos t e).le | omega

-- A leaf reached by a cutoff cannot have more EBD mass than the inspected length fraction.
-- Equivalently, nondecreasing tests of leaf arrival dominate those of a length - sampled edge.
private theorem dominates (t : Tree k) (f : t.Edge → ℕ) (h : t.Precedes f) (g : ℕ → ℝ)
    (hg : Monotone g) :
    (∑ e, t.weight e * g (f e)) ≤ t.mass * t.ebd.mean (fun y => g (f (t.last y))) := by
  induction t with
  | arc w => change (∑ e : Unit, w.val * g (f e)) ≤ w.val * g (f ()); simp
  | stem w t ih =>
    have H := ih (f ∘ some) h.2
    have M := mean_mono t.ebd (f := fun _ => g (f none))
      (g := fun y => g (f (some (t.last y)))) (fun y => hg (h.1 (t.last y)).le)
    rw [mean_const] at M
    rw [show (∑ e, (stem w t).weight e * g (f e)) = _ from Fintype.sum_option _]
    change w.val * g (f none) + (∑ e, t.weight e * g (f (some e))) ≤
      (w.val + t.mass) * t.ebd.mean (fun y => g (f (some (t.last y))))
    rw [add_mul]; exact add_le_add (mul_le_mul_of_nonneg_left M w.property.le) H
  | fork l r hl hr =>
    have hsum := add_pos l.mpos r.mpos
    rw [fork_mean, show (∑ e, (fork l r).weight e * g (f e)) = _ from Fintype.sum_sum_type _]
    change _ ≤ (l.mass + r.mass) * (_ / (l.mass + r.mass))
    rw [mul_div_cancel₀ _ hsum.ne']
    exact add_le_add (hl _ h.1) (hr _ h.2)

private theorem cross (l r : Tree true) (a : l.Edge → ℕ) (b : r.Edge → ℕ)
    (dis : ∀ i j, a i ≠ b j) :
    (∑ i, l.weight i * r.spent b (a i)) + (∑ j, r.weight j * l.spent a (b j)) =
      l.mass * r.mass := by
  simp only [spent, mul_sum]
  rw [sum_comm (s := (univ : Finset r.Edge)), ← sum_add_distrib]
  simp_rw [← sum_add_distrib]
  have pair (i j) : l.weight i * (if b j ≤ a i then r.weight j else 0) +
      r.weight j * (if a i ≤ b j then l.weight i else 0) = l.weight i * r.weight j := by
    rcases lt_or_gt_of_ne (dis i j) with hh | hh <;> simp [hh.le, hh.not_ge, mul_comm]
  simp_rw [pair, ← mul_sum, total, ← sum_mul, total]

private theorem lower (t : Tree k) (f : t.Edge → ℕ) (hi : Function.Injective f)
    (hp : t.Precedes f) :
    (t.mass + t.D) / 2 ≤ t.ebd.mean (fun y => t.spent f (f (t.last y))) := by
  induction t with
  | arc w => change (w.val + w.val) / 2 ≤ ∑ e : Unit, if f e ≤ f () then w.val else 0
             simp
  | stem w t ih =>
    change ((w.val + t.mass) + (stem w t).D) / 2 ≤ t.ebd.mean _
    rw [D_stem]
    simp_rw [spent_stem]; change _ ≤ t.ebd.mean (fun y => (if f none ≤ f (some (t.last y))
      then w.val else 0) + t.spent (f ∘ some) (f (some (t.last y))))
    simp only [(hp.1 _).le, ite_true, mean_add, mean_const]
    rw [show (w.val + t.mass + (w.val + t.D)) / 2 = w.val + (t.mass + t.D) / 2 by ring]
    exact add_le_add_right (ih (f ∘ some) (hi.comp (Option.some_injective _)) hp.2) _
  | fork l r hl hr =>
    let a := f ∘ Sum.inl; let b := f ∘ Sum.inr
    let L := fun y => a (l.last y); let R := fun y => b (r.last y)
    have hL : (l.mass + l.D) / 2 ≤ l.ebd.mean (fun y => l.spent a (L y)) :=
      hl a (hi.comp Sum.inl_injective) hp.1
    have hR : (r.mass + r.D) / 2 ≤ r.ebd.mean (fun y => r.spent b (R y)) :=
      hr b (hi.comp Sum.inr_injective) hp.2
    have cL := dominates l a hp.1 _ (spent_mono r b)
    have cR := dominates r b hp.2 _ (spent_mono l a)
    have hc := cross l r a b (fun i j he => by
      cases (hi he : (Sum.inl i : l.Edge ⊕ r.Edge) = Sum.inr j))
    have hD : (fork l r).D = (l.mass * l.D + r.mass * r.D) / (l.mass + r.mass) :=
      fork_mean l r (fork l r).depth
    rw [hD, fork_mean, le_div_iff₀ (add_pos l.mpos r.mpos)]
    change ((l.mass + r.mass) + (l.mass * l.D + r.mass * r.D) / (l.mass + r.mass)) / 2 *
      (l.mass + r.mass) ≤ l.mass * l.ebd.mean (fun y => (fork l r).spent f (L y)) +
      r.mass * r.ebd.mean (fun y => (fork l r).spent f (R y))
    simp_rw [spent_fork, mean_add]
    change _ ≤
      l.mass * (l.ebd.mean (fun y => l.spent a (L y)) + l.ebd.mean (fun y => r.spent b (L y))) +
      r.mass * (r.ebd.mean (fun y => l.spent a (R y)) + r.ebd.mean (fun y => r.spent b (R y)))
    have hcancel := div_mul_cancel₀ (l.mass * l.D + r.mass * r.D) (add_pos l.mpos r.mpos).ne'
    change _ ≤ l.mass * l.ebd.mean (fun y => r.spent b (L y)) at cL
    change _ ≤ r.mass * r.ebd.mean (fun y => l.spent a (R y)) at cR
    nlinarith only [hcancel, hc, cL, cR, mul_le_mul_of_nonneg_left hL l.mpos.le,
      mul_le_mul_of_nonneg_left hR r.mpos.le]

/-- **EBD lower bound against every precedence-respecting edge order.**
In a finite nonempty positive-length rooted binary tree with leaf targets, let $\mu$ sum the
edge lengths and $D$ average root-to-leaf distance under equal branch density. Against any
expanding order of whole edges, including interleavings between arms, this hider distribution
has expected completion time at least $(\mu+D)/2$.

Source: Alpern and Lidbetter, [arXiv:1608.05390v1](https://arxiv.org/abs/1608.05390v1),
18 August 2016, §4, Definitions 6–7 and Theorem 9, pp. 7–8. The discrete-order bound is proved here.
-/
theorem ebd_guarantee (t : Tree k) (s : t.Order) : (t.mass + t.D) / 2 ≤ t.ebd.mean (t.time s) :=
  lower t s.val s.property.1 s.property.2

/-- **Offsetting ranks preserves ancestry.**
For a finite nonempty rooted binary tree, adding one common natural offset to edge ranks
preserves every required ancestor-before-descendant comparison.

Source: Alpern and Lidbetter, [arXiv:1608.05390v1](https://arxiv.org/abs/1608.05390v1),
18 August 2016, §§1–2; the rank-offset property for discrete searches is proved here. -/
theorem precedes_offset (t : Tree k) {f : t.Edge → ℕ} (hf : t.Precedes f) (d : ℕ) :
    t.Precedes (fun e => d + f e) := by
  induction t with
  | arc => trivial
  | stem w t ih => exact ⟨fun e => Nat.add_lt_add_left (hf.1 e) _, ih hf.2⟩
  | fork l r hl hr => exact ⟨hl hf.1, hr hf.2⟩

/-- **Prepending a compulsory stem.**
Given any legal expanding order on a finite nonempty positive-length binary tree, a new
initial edge of positive real length is searched before everything in the original order.

Source: Alpern and Lidbetter, [arXiv:1608.05390v1](https://arxiv.org/abs/1608.05390v1),
18 August 2016, §§2, 4. Legality of this operation on ranks is proved here. -/
def prepend {t : Tree k} (w : {x : ℝ // 0 < x}) (s : t.Order) : (stem w t).Order :=
  ⟨fun e => Option.elim e 0 (fun i => 1 + s.val i), by
    intro x y h
    cases x with
    | none => cases y with
      | none => rfl
      | some j => exact False.elim ((by omega : ¬ 0 = 1 + s.val j) h)
    | some i => cases y with
      | none => exact False.elim ((by omega : ¬ 1 + s.val i = 0) h)
      | some j => exact congrArg some (s.property.1 (Nat.add_left_cancel h)),
    fun i => (show 0 < 1 + s.val i by omega), t.precedes_offset s.property.2 1⟩

/-- **Placing a second order after the first.**
On a finite nonempty positive-length binary tree, one plus the largest assigned rank is a
strict upper bound on all edge ranks. Rank offsets are indices, not elapsed times.

Source: Alpern and Lidbetter, [arXiv:1608.05390v1](https://arxiv.org/abs/1608.05390v1),
18 August 2016, §4, Definition 8; this indexing convention is used here. -/
def offset {t : Tree k} (s : t.Order) := univ.sup s.val + 1

/-- **Serial search of the two arms of a fork.**
For two finite positive-length branches beginning with edges, take a legal order in each.
Choose the left arm first if the flag is true and the right arm otherwise; inspect its entire
order before beginning the other. This is a legal choice among all expanding edge orders.

Source: Alpern and Lidbetter, [arXiv:1608.05390v1](https://arxiv.org/abs/1608.05390v1),
18 August 2016, §4, Definition 8, p. 8. The serial rank construction is proved legal here. -/
noncomputable def blocks {l r : Tree true} (left : Bool) (s : l.Order) (u : r.Order) :
    (fork l r).Order :=
  let a := if left then 0 else offset u
  let b := if left then offset s else 0
  ⟨Sum.elim (fun e => a + s.val e) (fun e => b + u.val e), by
    have hs (i : l.Edge) : s.val i < offset s := Nat.lt_succ_of_le (le_sup (mem_univ i))
    have hu (j : r.Edge) : u.val j < offset u := Nat.lt_succ_of_le (le_sup (mem_univ j))
    have dis (i j) : a + s.val i ≠ b + u.val j := by
      have := hs i; have := hu j; cases left <;> simp [a, b] <;> omega
    intro i j h; cases i <;> cases j <;> simp_all [s.property.1.eq_iff, u.property.1.eq_iff,
      Ne.symm (dis _ _)],
    l.precedes_offset s.property.2 a, r.precedes_offset u.property.2 b⟩

private theorem prepend_time (w) (t : Tree k) (s : t.Order) (y : t.Leaf) :
    (stem w t).time (prepend w s) y = w.val + t.time s y := by
  unfold time; rw [spent_stem]
  change (if 0 ≤ 1 + s.val (t.last y) then _ else _) +
    (∑ e, if 1 + s.val e ≤ 1 + s.val (t.last y) then t.weight e else 0) = _
  simp [spent]

private theorem before_offset {t : Tree k} (s : t.Order) (i : t.Edge) : s.val i < offset s :=
  Nat.lt_succ_of_le (le_sup (mem_univ i))

private theorem block_left {l r : Tree true} (v : Bool) (s : l.Order) (u : r.Order) (y : l.Leaf) :
    (fork l r).time (blocks v s u) (Sum.inl y) = l.time s y + if v then 0 else r.mass := by
  unfold time; rw [spent_fork]; cases v <;>
    simp only [blocks, Bool.false_eq_true, ite_false, ite_true, Function.comp_def, Sum.elim_inl,
      Sum.elim_inr, last, zero_add, spent, Nat.add_le_add_iff_left]
  · have h (e : r.Edge) : u.val e ≤ offset u + s.val (l.last y) := by
      have := before_offset u e; omega
    simp [h, total]
  · have h (e : r.Edge) : ¬ offset s + u.val e ≤ s.val (l.last y) := by
      have := before_offset s (l.last y); omega
    simp [h]

private theorem block_right {l r : Tree true} (v : Bool) (s : l.Order) (u : r.Order) (y : r.Leaf) :
    (fork l r).time (blocks v s u) (Sum.inr y) = r.time u y + if v then l.mass else 0 := by
  unfold time; rw [spent_fork]; cases v <;>
    simp only [blocks, Bool.false_eq_true, ite_false, ite_true, Function.comp_def, Sum.elim_inl,
      Sum.elim_inr, last, zero_add, spent, Nat.add_le_add_iff_left]
  · have h (e : l.Edge) : ¬ offset u + s.val e ≤ u.val (r.last y) := by
      have := before_offset u (r.last y); omega
    simp [h]
  · have h (e : l.Edge) : s.val e ≤ offset s + u.val (r.last y) := by
      have := before_offset s e; omega
    simp [h, total, add_comm]

/-- **Left-first probability in biased depth-first search.**
At a fork with positive branch lengths $a,b$ and EBD mean depths $D_L,D_R$ measured from the
fork, finish the left arm first with probability $(a+b+D_L-D_R)/(2(a+b))$.

Source: Alpern and Lidbetter, [arXiv:1608.05390v1](https://arxiv.org/abs/1608.05390v1),
18 August 2016, §4, Definition 8, p. 8. -/
noncomputable def bias (l r : Tree true) : unitInterval :=
  ⟨(l.mass + r.mass + l.D - r.D) / (2 * (l.mass + r.mass)), by
    have h := l.D_bounds; have h' := r.D_bounds; have := l.mpos; have := r.mpos
    exact ⟨div_nonneg (by linarith) (by positivity),
      (div_le_one₀ (by positivity)).mpr (by linarith)⟩⟩

/-- **Biased depth-first lottery on legal orders.**
On a finite nonempty binary tree with positive real edge lengths, inspect a stem before its
subtree. At every fork draw the two subtree orders independently and select which whole arm
to finish first. With arm lengths $a,b$ and EBD mean distances $D_L,D_R$ measured from the
fork, choose left first with probability $(a+b+D_L-D_R)/(2(a+b))$. Every outcome is a legal
expanding order on all edges.

Source: Alpern and Lidbetter, [arXiv:1608.05390v1](https://arxiv.org/abs/1608.05390v1),
18 August 2016, §4, Definition 8, p. 8. -/
noncomputable def dfs : {k : Bool} → (t : Tree k) → Draw t.Order
  | _, .arc _ => .pure ⟨fun _ => 0, fun i j _ => Subsingleton.elim (α := Unit) i j, trivial⟩
  | _, .stem w t => t.dfs.bind (fun s => .pure (prepend w s))
  | _, .fork l r => l.dfs.bind fun s => r.dfs.bind fun u =>
      .mix (bias l r) (.pure (blocks true s u)) (.pure (blocks false s u))

/-- **Biased depth-first search equalizes all terminal targets.**
In a finite nonempty binary tree with strictly positive lengths, every fixed leaf has expected
completion time $(\mu+D)/2$ under the biased depth-first lottery on legal expanding orders.
Here $\mu$ is total length and $D$ is root-to-leaf distance averaged with equal branch density.

Source: Alpern and Lidbetter, [arXiv:1608.05390v1](https://arxiv.org/abs/1608.05390v1),
18 August 2016, §4, Definitions 6–8 and Theorem 9, pp. 7–8. The leafwise equality for discrete
orders is proved here. -/
theorem dfs_equalizes (t : Tree k) (y : t.Leaf) :
    t.dfs.mean (fun s => t.time s y) = (t.mass + t.D) / 2 := by
  induction t with
  | arc w => change (∑ _ : Unit, if 0 ≤ 0 then w.val else 0) = (w.val + w.val) / 2; simp
  | stem w t ih =>
    simp only [dfs, bind_mean, Draw.mean, prepend_time, mean_add, mean_const, ih, D_stem, mass]
    ring
  | fork l r hl hr =>
    have hD : (fork l r).D = (l.mass * l.D + r.mass * r.D) / (l.mass + r.mass) :=
      fork_mean l r (fork l r).depth
    have hsum := add_pos l.mpos r.mpos
    rw [hD]; cases y with
    | inl y =>
      simp only [dfs, bind_mean, Draw.mean, block_left, ite_true, Bool.false_eq_true, ite_false,
        add_zero]
      have step (z : ℝ) : (bias l r).val * z + (1 - (bias l r).val) * (z + r.mass) =
          z + (1 - (bias l r).val) * r.mass := by ring
      simp_rw [step, mean_const, mean_add, mean_const, hl]
      change _ + (1 - (l.mass + r.mass + l.D - r.D) / (2 * (l.mass + r.mass))) * r.mass =
        (l.mass + r.mass + (l.mass * l.D + r.mass * r.D) / (l.mass + r.mass)) / 2
      field_simp; ring
    | inr y =>
      simp only [dfs, bind_mean, Draw.mean, block_right, ite_true, Bool.false_eq_true, ite_false,
        add_zero]
      have step (z : ℝ) : (bias l r).val * (z + l.mass) + (1 - (bias l r).val) * z =
          z + (bias l r).val * l.mass := by ring
      simp only [step, mean_add, mean_const, hr]
      change _ + (l.mass + r.mass + l.D - r.D) / (2 * (l.mass + r.mass)) * l.mass =
        (l.mass + r.mass + (l.mass * l.D + r.mass * r.D) / (l.mass + r.mass)) / 2
      field_simp; ring

private theorem mean_mul {X : Type*} (a : Draw X) (c : ℝ) (f : X → ℝ) :
    a.mean (fun x => c * f x) = c * a.mean f := by
  induction a <;> simp [Draw.mean, *]; ring

private theorem exchange {X Y : Type*} (a : Draw X) (b : Draw Y) (f : X → Y → ℝ) :
    a.mean (fun x => b.mean (f x)) = b.mean (fun y => a.mean (fun x => f x y)) := by
  induction a with
  | pure x => rfl
  | mix p l r hl hr => simp only [Draw.mean, mean_add, mean_mul, hl, hr]

/-- **Saddle value for the discrete expanding-search game.**
On a finite rooted binary tree with at least one edge and positive known real lengths, the
hider chooses a leaf to maximize time and the searcher chooses an ancestor-respecting order
of all edges to minimize it. With independent finite mixed actions, the equal-branch-density
leaf law guarantees at least $(\mu+D)/2$ against arbitrary edge orders, including interleaved
ones. Biased depth-first search gives exactly that time against every leaf law. Here $\mu$ is
total length and $D$ is EBD mean root-to-leaf distance. This concerns whole-edge inspections,
not simultaneous partial traversal of several edges.

Source: Alpern and Lidbetter, [arXiv:1608.05390v1](https://arxiv.org/abs/1608.05390v1),
18 August 2016, §4, Theorem 9, p. 8 (restating their 2013 Theorems 18–19). The discrete
interleaving and mixed-deviation guarantees are proved here. -/
theorem saddle_value (t : Tree k) :
    (∀ s : Draw t.Order, (t.mass + t.D) / 2 ≤ s.mean (fun q => t.ebd.mean (t.time q))) ∧
      ∀ h : Draw t.Leaf, t.dfs.mean (fun q => h.mean (t.time q)) = (t.mass + t.D) / 2 := by
  constructor
  · intro s
    exact (mean_const s _).symm.le.trans (mean_mono s (ebd_guarantee t))
  · intro h; rw [exchange]; simp only [dfs_equalizes, mean_const]

end Tree
end MathlibExt.GameTheory.ExpandingTreeSearch
