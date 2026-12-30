/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Mathlib.Topology.MetricSpace.Isometry
public import Mathlib.Topology.MetricSpace.Pseudo.Real
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Normed.Affine.MazurUlam
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Basic.Countable.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Geometry.Group.WordProd
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Independent restrictions of interval isometries

`Metric.IntervalPartialIsometry.exists_independent_restrictions` concerns finite systems
with finite orbits at every positive window radius. Edges are indexed by occurrences,
not by unordered pairs of points: a loop or two parallel edges already form a cycle.
-/

noncomputable section

open Set Relation AffineMap

namespace Metric

@[expose] public section

/-- An isometry of the line restricted to `[lo, hi]`, empty when `hi < lo`. -/
structure IntervalPartialIsometry where
  /-- Lower bound of the source interval. -/
  lo : ℝ
  /-- Upper bound of the source interval. -/
  hi : ℝ
  /-- The isometry on the whole line, of either orientation. -/
  map : ℝ ≃ᵢ ℝ

namespace IntervalPartialIsometry

namespace Internal

variable {E X Y : Type*} {s t : E → X} {P Q : E → Prop} {x y z : X}

/-- An unoriented traversal of an allowed edge. -/
def Step (s t : E → X) (P : E → Prop) (x y : X) : Prop :=
  ∃ e, P e ∧ (s e = x ∧ t e = y ∨ s e = y ∧ t e = x)

/-- Connectivity using only allowed edges. -/
def Path (s t : E → X) (P : E → Prop) := ReflTransGen (Step s t P)

/-- A single allowed edge is a path. -/
private theorem single (s t : E → X) {e : E} (h : P e) : Path s t P (s e) (t e) :=
  ReflTransGen.single ⟨e, h, Or.inl ⟨rfl, rfl⟩⟩

/-- Undirected paths can be reversed. -/
private theorem Path.symm (h : Path s t P x y) : Path s t P y x := by
  let : Std.Symm (Step s t P) := ⟨fun _ _ ⟨e, he, h⟩ => ⟨e, he, h.symm⟩⟩
  unfold Path at h ⊢
  exact _root_.symm h

/-- Concatenation of two paths. -/
private theorem Path.trans (h : Path s t P x y) (h' : Path s t P y z) : Path s t P x z :=
  ReflTransGen.trans h h'

/-- Replace edges reachable from the start by paths on a new vertex set. -/
private theorem Path.replace {F : Type*} {s' t' : F → Y} {R : F → Prop} (h : Path s t P x y)
    (f : X → Y) (hs : ∀ e, P e → Path s t P x (s e) → Path s' t' R (f (s e)) (f (t e))) :
    Path s' t' R (f x) (f y) := by
  unfold Path at h
  induction h with
  | refl => exact ReflTransGen.refl
  | tail h he ih =>
    obtain ⟨e, hp, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := he
    · exact ih.trans (hs e hp h)
    · exact ih.trans (hs e hp (ReflTransGen.trans h (single s t hp).symm)).symm

/-- Widening the allowed edge set preserves paths. -/
private theorem Path.mono (h : Path s t P x y) (hp : ∀ e, P e → Q e) : Path s t Q x y :=
  h.replace id fun e he _ => single s t (hp e he)

/-- Every nonempty finite part of the graph has a separating edge. -/
def Forest (s t : E → X) (P : E → Prop) : Prop := ∀ D : Set E, D.Finite → D.Nonempty →
  (∀ e ∈ D, P e) → ∃ e ∈ D, ¬ Path s t (fun d => d ∈ D ∧ d ≠ e) (s e) (t e)

end Internal

variable {I : Type*} {R : I → IntervalPartialIsometry}

/-- The smaller of `x - b.lo` and `b.hi - x`. For `r > 0` it is at least `r` exactly when
`[x - r, x + r]` lies in `[b.lo, b.hi]`. -/
def slack (b : IntervalPartialIsometry) (x : ℝ) : ℝ := min (x - b.lo) (b.hi - x)

namespace Internal

/-- A generator paired with a point in the interior of its original domain. -/
def Occurrence (R : I → IntervalPartialIsometry) := {e : I × ℝ // 0 < (R e.1).slack e.2}

/-- The source of an occurrence. -/
def source (e : Occurrence R) : ℝ := e.val.2

/-- The image of its source under the generator. -/
def target (e : Occurrence R) : ℝ := (R e.val.1).map e.val.2

/-- Membership in the interior of the restricted domain. -/
def OpenAt (l u : I → ℝ) (e : Occurrence R) : Prop := e.val.2 ∈ Ioo (l e.val.1) (u e.val.1)

/-- Points reachable along open occurrences with slack at least `r`. -/
def windowOrbit (R : I → IntervalPartialIsometry) (x r : ℝ) : Set ℝ :=
  {y | Path source target (fun e : Occurrence R => r ≤ (R e.val.1).slack e.val.2) x y}

/-- Two coordinates transported together by restricted maps and their inverses. -/
def Pairs (R : I → IntervalPartialIsometry) (l u : I → ℝ) :=
  Path (fun p : I × ℝ × ℝ => p.2)
    (fun p => ((R p.1).map p.2.1, (R p.1).map p.2.2))
    (fun p => p.2.1 ∈ Icc (l p.1) (u p.1) ∧ p.2.2 ∈ Icc (l p.1) (u p.1))

end Internal

open Internal

/-- For every `x` and `r > 0`, only finitely many points are reachable from `x` by steps, in
either direction, between `t` and `(R i).map t` with `[t - r, t + r]` inside the source
interval of `i`. -/
def FiniteWindowOrbits (R : I → IntervalPartialIsometry) : Prop :=
  ∀ (x r : ℝ), 0 < r → (windowOrbit R x r).Finite

/-- Each pair of new bounds cuts out a possibly empty subinterval of the original domain. -/
structure IsRestriction (R : I → IntervalPartialIsometry) (l u : I → ℝ) : Prop where
  /-- Lower bounds do not move left. -/
  lo : ∀ i, (R i).lo ≤ l i
  /-- Upper bounds do not move right. -/
  hi : ∀ i, u i ≤ (R i).hi

/-- The original occurrences interior to the new bounds form an undirected forest. -/
def IsIndependent (R : I → IntervalPartialIsometry) (l u : I → ℝ) : Prop :=
  Forest source target (OpenAt (R := R) l u)

/-- For some `0 < d ≤ 1`, one finite path carries `(p.1, p.1 + d * (p.2 - p.1))` to
`(q.1, q.1 + d * (q.2 - q.1))`. Each step applies one `(R i).map` to both coordinates in
`[l i, u i]`, or reverses such an application. -/
def Germ (R : I → IntervalPartialIsometry) (l u : I → ℝ) (p q : ℝ × ℝ) : Prop :=
  ∃ d ∈ Ioc (0 : ℝ) 1, Pairs R l u (p.1, lineMap p.1 p.2 d) (q.1, lineMap q.1 q.2 d)

end IntervalPartialIsometry

end

namespace IntervalPartialIsometry

/-! ## Weighted paths in a multigraph -/

namespace Internal

variable {E X W G : Type*} {s t : E → X} {P : E → Prop} {D : Set E}

section

variable [LinearOrder W] {w : E → W}

/-- Select an edge if no better path joins its endpoints. -/
private def Keep (s t : E → X) (w : E → W) (e : E) : Prop :=
  ¬ Path s t (fun d => w e < w d) (s e) (t e)

/-- At each edge the graph reached through edges of at least that weight has finite size. -/
private def FiniteAbove (s t : E → X) (w : E → W) : Prop :=
  ∀ e, {d | w e ≤ w d ∧ Path s t (fun a => w e ≤ w a) (s e) (s d)}.Finite

/-- The selected subgraph still connects both ends of any edge without using an edge
of smaller weight. -/
private theorem span (hf : FiniteAbove s t w) (e : E) :
    Path s t (fun d => Keep s t w d ∧ w e ≤ w d) (s e) (t e) := by
  let R (d) := Keep s t w d ∧ w e ≤ w d
  let H (d) := w e ≤ w d
  let D := {d | (H d ∧ Path s t H (s e) (s d)) ∧ ¬ Path s t R (s d) (t d)}
  by_contra h
  have hd : e ∈ D := ⟨⟨le_rfl, ReflTransGen.refl⟩, h⟩
  obtain ⟨d, ⟨⟨hle, hp⟩, hn⟩, hm⟩ := Set.exists_max_image D w ((hf e).sep _) ⟨e, hd⟩
  have hk : ¬ Keep s t w d := fun hk => hn (single s t ⟨hk, hle⟩)
  have hpath : Path s t (fun a => w d < w a) (s d) (t d) := not_not.mp hk
  apply hn
  refine hpath.replace id ?_
  intro a ha hh
  by_contra h'
  have hac : Path s t H (s e) (s a) := hp.trans (hh.mono fun _ hl => le_trans hle hl.le)
  exact ha.not_ge (hm a ⟨⟨le_trans hle ha.le, hac⟩, h'⟩)

end

/-- Distinct weights rule out cycles in the greedy selection. -/
private theorem forest [LinearOrder W] (s t : E → X) {w : E → W} (hi : Function.Injective w) :
    Forest s t (Keep s t w) := by
  intro D hf hd hk
  obtain ⟨e, he, hm⟩ := Set.exists_min_image D w hf hd
  exact ⟨e, he, fun hp => hk e he (hp.mono fun d h =>
    (hm d h.1).lt_of_ne fun heq => h.2 (hi heq.symm))⟩

variable [Group G]

private theorem integrate_edge {e : E} (h : ¬ Path s t (fun d => d ∈ D) (s e) (t e))
    (u : E → G) (f : X → G) (hf : ∀ d ∈ D, f (t d) = u d * f (s d)) :
    ∃ p : X → G, ∀ d ∈ insert e D, p (t d) = u d * p (s d) := by
  classical
  let R (x) := Path s t (fun d => d ∈ D) (s e) x
  let c := (u e * f (s e))⁻¹ * f (t e)
  refine ⟨fun x => if R x then f x * c else f x, ?_⟩
  rintro d (rfl | hd) <;> dsimp only
  · have hs : R (s d) := ReflTransGen.refl
    have ht : ¬ R (t d) := h
    rw [ite_eq_left hs, ite_eq_right ht, ← mul_assoc, show u d * f (s d) * c = f (t d) from
      mul_inv_cancel_left _ _]
  · have hh : R (s d) ↔ R (t d) :=
      ⟨fun p => Path.trans p (single s t hd), fun p => Path.trans p (single s t hd).symm⟩
    by_cases ha : R (s d)
    · rw [ite_eq_left ha, ite_eq_left (hh.mp ha), hf d hd, mul_assoc]
    · rw [ite_eq_right ha, ite_eq_right (mt hh.mpr ha), hf d hd]

/-- Arbitrary group labels on a finite part of a forest are potential differences. -/
private theorem Forest.integrate (h : Forest s t P) (hf : D.Finite) (hp : ∀ e ∈ D, P e)
    (u : E → G) :
    ∃ p : X → G, ∀ e ∈ D, p (t e) = u e * p (s e) := by
  suffices ∀ n : ℕ, ∀ S : Set E, S.Finite → S.ncard ≤ n → (∀ e ∈ S, P e) →
      ∃ p : X → G, ∀ e ∈ S, p (t e) = u e * p (s e) from this _ D hf le_rfl hp
  intro n
  induction n with
  | zero =>
    intro S hs hle _
    have h₀ : S = ∅ := (ncard_eq_zero hs).mp (Nat.eq_zero_of_le_zero hle)
    exact ⟨fun _ => 1, by simp [h₀]⟩
  | succ n ih =>
    intro S hs hle hP
    rcases S.eq_empty_or_nonempty with rfl | hn
    · exact ⟨fun _ => 1, by simp⟩
    obtain ⟨e, he, hcut⟩ := h S hs hn hP
    let R := S \ {e}
    have hr : R.Finite := hs.sdiff
    have he' : insert e R = S := insert_sdiff_self_of_mem he
    have hc : R.ncard ≤ n := by
      have h' := ncard_insert_of_notMem (show e ∉ R by simp [R]) hr
      rw [he'] at h'; omega
    obtain ⟨f, hf⟩ := ih R hr hc (fun d hd => hP d hd.1)
    rw [← he']
    exact integrate_edge (D := R) hcut u f hf

end Internal

open Internal

variable {I : Type*} {R : I → IntervalPartialIsometry} {b : IntervalPartialIsometry}
  {l u : I → ℝ} {i : I} {x y z r δ : ℝ}

/-! ## Priorities on open occurrences -/

/-- Positive slack means that the occurrence is in the open domain. -/
private theorem slack_pos : 0 < b.slack x ↔ x ∈ Ioo b.lo b.hi := by
  simp only [slack, lt_min_iff, sub_pos, mem_Ioo]

/-- Moving by at most `r` decreases the available radius by at most `r`. -/
private theorem slack_move (b : IntervalPartialIsometry) (h : |y - x| ≤ r) :
    b.slack x - r ≤ b.slack y := by
  obtain ⟨hl, hu⟩ := abs_le.mp h
  have h₁ : b.slack x ≤ x - b.lo := min_le_left _ _
  have h₂ : b.slack x ≤ b.hi - x := min_le_right _ _
  exact le_min (by linarith) (by linarith)

/-- Of two movements away from a given coordinate, in opposite directions, at least one
reduces the available radius by the full distance moved. -/
private theorem outward (b : IntervalPartialIsometry) (hx : x < y) (hz : y < z) :
    b.slack x = b.slack y - |x - y| ∨ b.slack z = b.slack y - |z - y| := by
  unfold slack
  rcases le_total (y - b.lo) (b.hi - y) with h | h
  · left
    rw [min_eq_left h, min_eq_left (by linarith : x - b.lo ≤ b.hi - x),
      abs_of_nonpos (sub_nonpos.mpr hx.le)]; ring
  · right
    rw [min_eq_right h, min_eq_right (by linarith : b.hi - z ≤ z - b.lo),
      abs_of_nonneg (sub_nonneg.mpr hz.le)]; ring

private theorem separated {x' y' : ℝ} (he : b.slack x = b.slack y) (hxy : x < y)
    (h₁ : b.slack x' = b.slack x - |x' - x|) (h₂ : |y' - y| ≤ |x' - x|) : x' < y' := by
  obtain ⟨-, hu⟩ := abs_le.mp h₂
  have hl := (abs_le.mp h₂).1
  unfold slack at he h₁
  rcases le_total (x - b.lo) (b.hi - x) with hx | hx
  · rw [min_eq_left hx] at he h₁
    have hstrict : x - b.lo < b.hi - x := lt_of_le_of_lt
      (he.le.trans (min_le_right _ _)) (by linarith)
    rcases min_choice (x' - b.lo) (b.hi - x') with hm | hm <;> rw [hm] at h₁ <;>
      linarith [le_abs_self (x' - x)]
  · rw [min_eq_right hx] at he
    linarith [he.le.trans (min_le_right _ _)]

section

/-- The total priority order on occurrences. -/
private def priority (e : Occurrence R) : ℝ ×ₗ I ×ₗ ℝ :=
  toLex ((R e.val.1).slack e.val.2, toLex e.val)

/-- Distinct occurrences have distinct priorities. -/
private theorem priority_injective (R : I → IntervalPartialIsometry) :
    Function.Injective (priority (R := R)) := by
  intro e f he
  exact Subtype.ext (toLex_inj.mp (Prod.mk.inj (toLex_inj.mp he)).2)

variable [LinearOrder I]

/-- Decreasing greedy selection of occurrences gives an acyclic graph. -/
private theorem forest (R : I → IntervalPartialIsometry) : Internal.Forest source target
    (Internal.Keep source target (priority (R := R))) :=
  Internal.forest _ _ (priority_injective R)

/-- If the lower-priority occurrence moves towards its nearer end, its priority remains
strictly lower than that of any competing occurrence moved by the same distance. -/
private theorem priority_move {e f e' f' : Occurrence R} (h : priority e < priority f)
    (he : e'.val.1 = e.val.1) (hf : f'.val.1 = f.val.1)
    (ho : (R e.val.1).slack e'.val.2 = (R e.val.1).slack e.val.2 - |e'.val.2 - e.val.2|)
    (hd : |f'.val.2 - f.val.2| ≤ |e'.val.2 - e.val.2|) : priority e' < priority f' := by
  simp only [priority, Prod.Lex.lt_iff, ofLex_toLex, he, hf] at h ⊢
  have hl := (R f.val.1).slack_move hd
  rcases h with h | ⟨h, h'⟩
  · exact Or.inl (by linarith)
  rcases (show (R e.val.1).slack e'.val.2 ≤ (R f.val.1).slack f'.val.2 by linarith).eq_or_lt
    with hh | hh
  · refine Or.inr ⟨hh, ?_⟩
    rcases h' with h' | ⟨hi, h'⟩
    · exact Or.inl h'
    · rw [← hi] at h
      exact Or.inr ⟨hi, separated h h' ho hd⟩
  · exact Or.inl hh

end

/-! ## Regular points and displacement of paths -/

/-- The subgroup of full-line isometries obtained by ignoring domain restrictions. -/
private def motions (R : I → IntervalPartialIsometry) : Subgroup (ℝ ≃ᵢ ℝ) :=
  Subgroup.closure (range fun i => (R i).map)

/-- A regular point has trivial stabilizer under the full isometries. -/
private def Regular (R : I → IntervalPartialIsometry) (x : ℝ) : Prop :=
  Function.Injective (fun g : motions R => g.val x)

private theorem map_lineMap (m : ℝ ≃ᵢ ℝ) (x y r : ℝ) :
    m (lineMap x y r) = lineMap (m x) (m y) r :=
  m.toRealAffineIsometryEquiv.toAffineEquiv.toAffineMap.apply_lineMap x y r

private theorem determined {g h : ℝ ≃ᵢ ℝ} (hne : x ≠ y) (hx : g x = h x) (hy : g y = h y) :
    g = h := by
  apply IsometryEquiv.ext
  intro z
  have hz : lineMap x y ((z - x) / (y - x)) = z := by
    rw [lineMap_apply_ring', div_mul_cancel₀ _ (sub_ne_zero.mpr hne.symm), sub_add_cancel]
  rw [← hz, map_lineMap, map_lineMap, hx, hy]

/-- For a finite system, only countably many points of the line are not regular. -/
private theorem exceptional [Finite I] (R : I → IntervalPartialIsometry) :
    {x | ¬ Regular R x}.Countable := by
  have hf : (motions R).FG := (Subgroup.fg_iff _).mpr ⟨_, rfl, finite_range _⟩
  obtain ⟨_, ⟨P⟩⟩ := Group.fg_iff_nonempty_finite_generators.mp
    ((Group.fg_iff_subgroup_fg _).mpr hf)
  have : Countable (motions R) := P.wordProd_surjective.countable
  let U (g h : motions R) := {x : ℝ | g ≠ h ∧ g.val x = h.val x}
  have hs (g h) : (U g h).Subsingleton := fun _ hx _ hy =>
    Classical.byContradiction fun hne => hx.1 (Subtype.ext (determined hne hx.2 hy.2))
  refine (countable_iUnion fun g => countable_iUnion fun h => (hs g h).countable).mono ?_
  intro x hx
  by_contra h
  apply hx
  intro g k he
  by_contra hn
  exact h (mem_iUnion.mpr ⟨g, mem_iUnion.mpr ⟨k, hn, he⟩⟩)

/-- Any path of the system is induced by a full isometry in the generated group. -/
private theorem reaches {P : Occurrence R → Prop} (h : Internal.Path source target P x y) :
    ∃ g : motions R, g.val x = y := by
  unfold Internal.Path at h
  induction h with
  | refl => exact ⟨1, rfl⟩
  | tail _ he ih =>
    obtain ⟨g, hg⟩ := ih
    obtain ⟨e, -, h⟩ := he
    let k : motions R := ⟨(R e.val.1).map, Subgroup.subset_closure (mem_range_self _)⟩
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨k * g, by change k.val (g.val x) = _; rw [hg]; rfl⟩
    · refine ⟨k⁻¹ * g, ?_⟩
      change k.val⁻¹ (g.val x) = source e
      rw [hg]; exact k.val.inv_apply_self _

/-- At a regular point any displacement defines an unambiguous displacement on its orbit.
The displacement has constant size and respects the complete isometries. -/
private theorem Regular.move (h : Regular R x) (z : ℝ) : ∃ f : ℝ → ℝ, f x = z ∧
    ∀ y, (∃ g : motions R, g.val x = y) → |f y - y| = |z - x| ∧
      ∀ i, f ((R i).map y) = (R i).map (f y) := by
  let u (g : motions R) := g.val x
  let f (y : ℝ) := (Function.invFun u y).val z
  have hf (g : motions R) : f (g.val x) = g.val z := by
    unfold f
    rw [show Function.invFun u (g.val x) = g from Function.leftInverse_invFun h g]
  refine ⟨f, hf 1, ?_⟩
  rintro _ ⟨g, rfl⟩
  rw [hf]
  refine ⟨by rw [← Real.dist_eq, g.val.dist_eq, Real.dist_eq], ?_⟩
  intro i
  let k : motions R := ⟨(R i).map, Subgroup.subset_closure (mem_range_self _)⟩
  exact hf (k * g)

variable {S : Set ℝ}

/-- Avoiding a countable set of forbidden displacements in any open interval. -/
private theorem avoid (hs : S.Countable) (h : x < y) : ∃ t ∈ Ioo x y, t ∉ S := by
  by_contra! hn
  have hh : (Ioo x y).Countable := hs.mono (fun _ ht => hn _ ht)
  exact h.not_ge (by simpa using hh)

/-- An isometry of the line takes the two points at a given positive distance from `x` to those at
the same distance from `m x`. -/
private theorem shift_pair (m : ℝ ≃ᵢ ℝ) (x : ℝ) (hr : 0 < r) :
    m (x + r) = m x + r ∧ m (x - r) = m x - r ∨
    m (x + r) = m x - r ∧ m (x - r) = m x + r := by
  have aux (y : ℝ) (hy : |y - x| = r) : m y = m x + r ∨ m y = m x - r := by
    have h := m.dist_eq y x
    rw [Real.dist_eq, Real.dist_eq, hy, abs_eq hr.le] at h
    exact h.imp (fun he => by linarith) (fun he => by linarith)
  have hn : m (x + r) ≠ m (x - r) := m.injective.ne (by linarith)
  rcases aux (x + r) (by rw [add_sub_cancel_left, abs_of_pos hr]) with h | h <;>
    rcases aux (x - r) (by rw [show x - r - x = -r by ring, abs_neg, abs_of_pos hr]) with k | k
  · exact (hn (h.trans k.symm)).elim
  · exact Or.inl ⟨h, k⟩
  · exact Or.inr ⟨h, k⟩
  · exact (hn (h.trans k.symm)).elim

/-! ## Closed intervals containing the selected occurrences -/

section

variable [LinearOrder I]

/-- Positions selected in a given interval by the greedy algorithm. -/
private def selected (R : I → IntervalPartialIsometry) (i : I) : Set ℝ :=
  {x | ∃ h : 0 < (R i).slack x, Internal.Keep source target priority (⟨(i, x), h⟩ : Occurrence R)}

/-- Every selected position lies in the open domain. -/
private theorem selected_mem (h : x ∈ selected R i) : x ∈ Ioo (R i).lo (R i).hi :=
  slack_pos.mp h.choose

private theorem bypass_move (hr : Regular R x) (hx : 0 < (R i).slack x)
    (hz : 0 < (R i).slack z) (ho : (R i).slack z = (R i).slack x - |z - x|)
    (hp : Internal.Path source target (fun d : Occurrence R =>
      priority (⟨(i, x), hx⟩ : Occurrence R) < priority d) x ((R i).map x)) :
    Internal.Path source target (fun d : Occurrence R =>
      priority (⟨(i, z), hz⟩ : Occurrence R) < priority d) z ((R i).map z) := by
  obtain ⟨f, hf, hm⟩ := hr.move z
  have h₀ := (hm x ⟨1, rfl⟩).2 i
  rw [hf] at h₀
  suffices hh : Internal.Path source target (fun d : Occurrence R =>
      priority (⟨(i, z), hz⟩ : Occurrence R) < priority d) (f x) (f ((R i).map x)) by
    rwa [hf, h₀] at hh
  refine hp.replace f ?_
  intro e he hpath
  obtain ⟨hd, hh⟩ := hm _ (reaches hpath)
  have hle : (R i).slack x ≤ (R e.val.1).slack e.val.2 :=
    Prod.Lex.monotone_fst _ _ he.le
  have hl := (R e.val.1).slack_move hd.le
  change (R e.val.1).slack e.val.2 - |z - x| ≤ (R e.val.1).slack (f e.val.2) at hl
  let e' : Occurrence R := ⟨(e.val.1, f e.val.2), by dsimp only; linarith⟩
  have he' : priority (⟨(i, z), hz⟩ : Occurrence R) < priority e' :=
    priority_move he rfl rfl ho hd.le
  have htarget : f (target e) = target e' := hh _
  rw [htarget]
  exact Internal.single source target (e := e') (P := fun d : Occurrence R =>
    priority (⟨(i, z), hz⟩ : Occurrence R) < priority d) he'

/-- Dropping an occurrence at a regular point forces every occurrence farther towards
that endpoint to be dropped too. -/
private theorem selected_inward (hr : Regular R x) (hx : 0 < (R i).slack x)
    (ho : (R i).slack z = (R i).slack x - |z - x|) (hz : z ∈ selected R i) :
    x ∈ selected R i := by
  obtain ⟨hz, hk⟩ := hz
  exact ⟨hx, fun hp => hk (bypass_move hr hx hz ho hp)⟩

/-- A regular point strictly between two selected occurrences must be selected. -/
private theorem selected_between (hy : Regular R y) (hx : x ∈ selected R i) (hz : z ∈ selected R i)
    (hl : x < y) (hu : y < z) : y ∈ selected R i := by
  have hp := slack_pos.mpr (show y ∈ Ioo (R i).lo (R i).hi from
    ⟨(selected_mem hx).1.trans hl, hu.trans (selected_mem hz).2⟩)
  rcases (R i).outward hl hu with h | h
  · exact selected_inward hy hp h hx
  · exact selected_inward hy hp h hz

/-- The closed hull adds no regular point in its interior. -/
private theorem hull (R : I → IntervalPartialIsometry) (i : I) (hn : (selected R i).Nonempty) :
    ∃ l u, (R i).lo ≤ l ∧ l ≤ u ∧ u ≤ (R i).hi ∧ selected R i ⊆ Icc l u ∧
      ∀ t ∈ Ioo l u, Regular R t → t ∈ selected R i := by
  have hl : (R i).lo ∈ lowerBounds (selected R i) := fun _ h => (selected_mem h).1.le
  have hu : (R i).hi ∈ upperBounds (selected R i) := fun _ h => (selected_mem h).2.le
  let l := sInf (selected R i)
  let u := sSup (selected R i)
  have hm (t) (ht : t ∈ selected R i) : t ∈ Icc l u :=
    ⟨csInf_le ⟨_, hl⟩ ht, le_csSup ⟨_, hu⟩ ht⟩
  obtain ⟨p, hp⟩ := hn
  have hne : (selected R i).Nonempty := ⟨p, hp⟩
  refine ⟨l, u, le_csInf hne hl, (hm p hp).1.trans (hm p hp).2, csSup_le hne hu,
    fun _ h => hm _ h, ?_⟩
  intro t ht hr
  obtain ⟨x, hx, hx'⟩ := exists_lt_of_csInf_lt hne ht.1
  obtain ⟨y, hy, hy'⟩ := exists_lt_of_lt_csSup hne ht.2
  exact selected_between hr hx hy hx' hy'

/-- The interval hull retains all selected positions and introduces no regular interior point. -/
private structure Trim (R : I → IntervalPartialIsometry) (l u : I → ℝ) : Prop
    extends IsRestriction R l u where
  retains : ∀ i, selected R i ⊆ Icc (l i) (u i)
  regular : ∀ i t, t ∈ Ioo (l i) (u i) → Regular R t → t ∈ selected R i

/-- Every system of partial isometries with linearly ordered indices admits a trimming. -/
private theorem trim (R : I → IntervalPartialIsometry) : ∃ l u, Trim R l u := by
  have go (i) : ∃ l u, (R i).lo ≤ l ∧ u ≤ (R i).hi ∧ selected R i ⊆ Icc l u ∧
      ∀ t ∈ Ioo l u, Regular R t → t ∈ selected R i := by
    rcases (selected R i).eq_empty_or_nonempty with he | hn
    · exact ⟨max (R i).lo (R i).hi, (R i).hi, le_max_left _ _, le_rfl,
        by simp [he], fun _ h => (h.2.not_ge ((le_max_right _ _).trans h.1.le)).elim⟩
    obtain ⟨l, u, h₁, -, h₂, h₃, h₄⟩ := hull R i hn
    exact ⟨l, u, h₁, h₂, h₃, h₄⟩
  choose l u hl hu hs hr using go
  exact ⟨l, u, ⟨hl, hu⟩, hs, hr⟩

/-! ## Independence, including at points fixed by a reflection -/

omit [LinearOrder I] in
private theorem radius {D : Set (Occurrence R)} (hd : D.Finite) (ho : ∀ e ∈ D, OpenAt l u e) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ e ∈ D, ∀ r ∈ Ioo 0 ε, e.val.2 + r ∈ Ioo (l e.val.1) (u e.val.1) ∧
      e.val.2 - r ∈ Ioo (l e.val.1) (u e.val.1) := by
  let d (e : Occurrence R) := min (e.val.2 - l e.val.1) (u e.val.1 - e.val.2)
  obtain ⟨ε, hε, hm⟩ := Set.exists_min_image _ id ((hd.image d).insert 1) (insert_nonempty _ _)
  have he : 0 < ε := by
    rcases hε with rfl | ⟨e, he, rfl⟩
    · exact one_pos
    · exact lt_min (sub_pos.mpr (ho e he).1) (sub_pos.mpr (ho e he).2)
  refine ⟨ε, he, ?_⟩
  intro e he r hr
  have hh : ε ≤ d e := hm _ (Or.inr (mem_image_of_mem _ he))
  obtain ⟨h₁, h₂⟩ := le_min_iff.mp hh
  exact ⟨⟨by linarith [hr.1], by linarith [hr.2]⟩, ⟨by linarith [hr.2], by linarith [hr.1]⟩⟩

/-- For a trimming of a finite ordered system, the coordinates of any finite set of open
occurrences can be shifted both ways by a common positive amount to selected positions. No
positively shifted coordinate equals a negatively shifted one. -/
private theorem Trim.perturb [Finite I] (h : Trim R l u) {D : Set (Occurrence R)} (hd : D.Finite)
    (ho : ∀ e ∈ D, OpenAt l u e) : ∃ r : ℝ, 0 < r ∧
      (∀ e ∈ D, e.val.2 + r ∈ selected R e.val.1 ∧ e.val.2 - r ∈ selected R e.val.1) ∧
      ∀ e ∈ D, ∀ f ∈ D, e.val.2 + r ≠ f.val.2 - r := by
  obtain ⟨ε, he, hm⟩ := radius hd ho
  let L := {t | ¬ Regular R t}
  have hl : L.Countable := exceptional R
  let S := ⋃ e ∈ D, ((fun t => t - e.val.2) '' L ∪ (fun t => e.val.2 - t) '' L)
  have hs : S.Countable := hd.countable.biUnion fun e _ => (hl.image _).union (hl.image _)
  let F := (fun p : Occurrence R × Occurrence R => (p.2.val.2 - p.1.val.2) / 2) '' (D ×ˢ D)
  have hf : F.Finite := (hd.prod hd).image _
  obtain ⟨r, hr, hn⟩ := avoid (hs.union hf.countable) he
  refine ⟨r, hr.1, ?_, ?_⟩
  · intro e he
    refine ⟨h.regular _ _ (hm e he r hr).1 ?_, h.regular _ _ (hm e he r hr).2 ?_⟩
    · by_contra hno
      exact hn (Or.inl (mem_iUnion₂.mpr ⟨e, he, Or.inl ⟨_, hno, by ring⟩⟩))
    · by_contra hno
      exact hn (Or.inl (mem_iUnion₂.mpr ⟨e, he, Or.inr ⟨_, hno, by ring⟩⟩))
  · intro e he f hf heq
    exact hn (Or.inr ⟨(e, f), ⟨he, hf⟩, by dsimp; linarith⟩)

variable {D : Set (Occurrence R)}

open Classical in
private theorem two_lifts (hd : D.Finite) (hr : 0 < r)
    (hm : ∀ e ∈ D, e.val.2 + r ∈ selected R e.val.1 ∧ e.val.2 - r ∈ selected R e.val.1)
    (hn : ∀ e ∈ D, ∀ f ∈ D, e.val.2 + r ≠ f.val.2 - r) (e₀ : D) :
    ∃ c : ℝ → ℤ, ∀ e : D, c (target e.val) = c (source e.val) +
      if e.val = e₀.val then 1 else 0 := by
  classical
  have := hd.to_subtype
  let a (e : D) : Occurrence R := ⟨(e.val.val.1, e.val.val.2 + r), (hm _ e.2).1.choose⟩
  let b (e : D) : Occurrence R := ⟨(e.val.val.1, e.val.val.2 - r), (hm _ e.2).2.choose⟩
  have ha : Function.Injective a := by
    intro e f h
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj (congrArg (fun v : Occurrence R => v.val) h :
      (e.val.val.1, e.val.val.2 + r) = (f.val.val.1, f.val.val.2 + r))
    exact Subtype.ext (Subtype.ext (Prod.ext h₁ (add_right_cancel h₂)))
  have hb (e : D) : b e ≠ a e₀ := fun he => hn _ e₀.2 _ e.2 (congrArg source he.symm)
  let w (e : Occurrence R) : Multiplicative ℤ := Multiplicative.ofAdd (if e = a e₀ then 1 else 0)
  have hk : ∀ e ∈ range a ∪ range b, Internal.Keep source target priority e := by
    rintro _ (⟨e, rfl⟩ | ⟨e, rfl⟩)
    · exact (hm _ e.2).1.choose_spec
    · exact (hm _ e.2).2.choose_spec
  obtain ⟨p, hp⟩ := (forest R).integrate ((finite_range a).union (finite_range b)) hk w
  let f (x) := (p x).toAdd
  refine ⟨fun x => f (x + r) + f (x - r), ?_⟩
  intro e
  have h₁ := congrArg Multiplicative.toAdd (hp (a e) (Or.inl (mem_range_self _)))
  have h₂ := congrArg Multiplicative.toAdd (hp (b e) (Or.inr (mem_range_self _)))
  change f (target (a e)) = (if a e = a e₀ then 1 else 0) + f (source (a e)) at h₁
  change f (target (b e)) = (if b e = a e₀ then 1 else 0) + f (source (b e)) at h₂
  rw [ite_eq_right (hb e)] at h₂
  rw [ha.eq_iff, Subtype.ext_iff] at h₁
  dsimp only [a, b, source, target] at h₁ h₂ ⊢
  rcases shift_pair (R e.val.val.1).map e.val.val.2 hr with ⟨h, h'⟩ | ⟨h, h'⟩ <;>
    rw [h] at h₁ <;> rw [h'] at h₂ <;> omega

/-- The shortened intervals have independent generators: the graph on open occurrences has no
cycle, including at exceptional points where a reversal could fix the central point. -/
private theorem Trim.independent [Finite I] (h : Trim R l u) :
    Internal.Forest source target (OpenAt (R := R) l u) := by
  classical
  intro D hd hne ho
  obtain ⟨r, hr, hm, hn⟩ := h.perturb hd ho
  obtain ⟨e, he⟩ := hne
  let e₀ : D := ⟨e, he⟩
  obtain ⟨c, hc⟩ := two_lifts hd hr hm hn e₀
  have aux {x y} (hp : Internal.Path source target (fun d => d ∈ D ∧ d ≠ e) x y) : c x = c y := by
    unfold Internal.Path at hp
    induction hp with
    | refl => rfl
    | tail _ h ih =>
      obtain ⟨d, ⟨hd, hn⟩, hh⟩ := h
      have heq : c (target d) = c (source d) := by simpa [e₀, hn] using hc ⟨d, hd⟩
      rcases hh with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ih.trans heq.symm
      · exact ih.trans heq
  refine ⟨e, he, fun hp => ?_⟩
  have hh : c (target e) = c (source e) + 1 := by simpa [e₀] using hc e₀
  have := aux hp
  omega

end

/-! ## Transport of nearby pairs through finite window orbits -/

/-- For a finite system with discrete window orbits the greedy search has finite upper
components. -/
private theorem FiniteWindowOrbits.finite_above [LinearOrder I] [Finite I]
    (h : FiniteWindowOrbits R) :
    Internal.FiniteAbove source target (priority (R := R)) := by
  intro e
  have hf := h (source e) _ e.2
  have hh := (finite_univ (α := I)).prod hf
  have hi : Function.Injective (fun e : Occurrence R => e.val) := Subtype.val_injective
  refine (hh.preimage hi.injOn).subset ?_
  rintro f ⟨-, hp⟩
  exact ⟨mem_univ _, hp.mono fun d hd => Prod.Lex.monotone_fst _ _ hd⟩

/-- Nearby points in a prescribed finite family of closed intervals do not introduce new
memberships at the limit of a displacement. -/
private theorem FiniteWindowOrbits.margin [Finite I] (h : FiniteWindowOrbits R)
    (l u : I → ℝ) (x : ℝ) (hr : 0 < r) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ windowOrbit R x r, ∀ i z, |y - z| < δ → z ∈ Icc (l i) (u i) →
      y ∈ Icc (l i) (u i) := by
  let F := {p : ℝ × I | p.1 ∈ windowOrbit R x r ∧ p.1 ∉ Icc (l p.2) (u p.2)}
  have hf : F.Finite := ((h x r hr).prod (finite_univ (α := I))).subset fun p hp =>
    ⟨hp.1, mem_univ _⟩
  have := hf.to_subtype
  choose d hd hm using fun p : F => Metric.isOpen_iff.mp isClosed_Icc.isOpen_compl p.val.1 p.2.2
  obtain ⟨δ, hδ, hle⟩ := Set.exists_min_image _ id ((finite_range d).insert 1) (insert_nonempty _ _)
  have hδ' : 0 < δ := by
    rcases hδ with rfl | ⟨p, rfl⟩
    · exact one_pos
    · exact hd p
  refine ⟨δ, hδ', ?_⟩
  intro y hy i z hz hmem
  by_contra hn
  let p : F := ⟨(y, i), hy, hn⟩
  have h' : dist z y < d p := by
    rw [dist_comm, Real.dist_eq]
    exact hz.trans_le (hle _ (Or.inr (mem_range_self p)))
  exact hm p (mem_ball.mpr h') hmem

/-- A displacement of a regular point transports all sufficiently wide paths into the
window orbit of the displaced point. -/
private theorem moved_orbit {P : Occurrence R → Prop} (hp : Internal.Path source target P x y)
    (hr : 0 < r) (hs : ∀ e, P e → r + |z - x| ≤ (R e.val.1).slack e.val.2)
    {f : ℝ → ℝ} (hf : f x = z) (hm : ∀ v, (∃ g : motions R, g.val x = v) →
      |f v - v| = |z - x| ∧ ∀ i, f ((R i).map v) = (R i).map (f v)) :
    f y ∈ windowOrbit R z r := by
  let H (e : Occurrence R) := r ≤ (R e.val.1).slack e.val.2
  suffices hh : Internal.Path source target H (f x) (f y) by rw [hf] at hh; exact hh
  refine hp.replace f ?_
  intro e he hh
  obtain ⟨hd, hmap⟩ := hm _ (reaches hh)
  have hle : r ≤ (R e.val.1).slack (f (source e)) :=
    (le_sub_iff_add_le.mpr (hs e he)).trans ((R e.val.1).slack_move hd.le)
  let d : Occurrence R := ⟨(e.val.1, f (source e)), hr.trans_le hle⟩
  rw [show f (target e) = target d from hmap _]
  exact Internal.single source target (e := d) (P := H) hle

section

variable [LinearOrder I] [Finite I]

private theorem recover (h : Trim R l u) (hd : FiniteWindowOrbits R) (hr : 0 < r)
    (hm : ∀ y ∈ windowOrbit R x r, ∀ i z, |y - z| < δ → z ∈ Icc (l i) (u i) → y ∈ Icc (l i) (u i))
    (hz : Regular R z) (hδ : |x - z| < δ) (hc : r + |x - z| ≤ (R i).slack z) :
    Pairs R l u (x, z) ((R i).map x, (R i).map z) := by
  have hp : 0 < (R i).slack z := (add_pos_of_pos_of_nonneg hr (abs_nonneg _)).trans_le hc
  let e : Occurrence R := ⟨(i, z), hp⟩
  let P (d : Occurrence R) := Internal.Keep source target priority d ∧ priority e ≤ priority d
  have hs : Internal.Path source target P z ((R i).map z) := Internal.span hd.finite_above e
  have hw (d) (h : P d) : r + |x - z| ≤ (R d.val.1).slack d.val.2 :=
    hc.trans (Prod.Lex.monotone_fst _ _ h.2)
  obtain ⟨f, hf, hmove⟩ := hz.move x
  have hi := (hmove z ⟨1, rfl⟩).2 i
  rw [hf] at hi
  suffices hh : Pairs R l u (f z, z) (f ((R i).map z), (R i).map z) by rwa [hf, hi] at hh
  refine hs.replace (fun t => (f t, t)) ?_
  intro d hd hp
  obtain ⟨habs, hmap⟩ := hmove _ (reaches hp)
  have hmem := moved_orbit hp hr hw hf hmove
  have hz' : source d ∈ Icc (l d.val.1) (u d.val.1) := h.retains _ ⟨d.property, hd.1⟩
  have hx' := hm _ hmem _ _ (habs.trans_lt hδ) hz'
  rw [show f (target d) = (R d.val.1).map (f (source d)) from hmap _]
  exact ReflTransGen.single ⟨(d.val.1, f (source d), source d), ⟨hx', hz'⟩, Or.inl ⟨rfl, rfl⟩⟩

/-- Pair paths on the two sides of an interior point need not use the same word. -/
private theorem Trim.sides (h : Trim R l u) (hd : FiniteWindowOrbits R)
    (hx : x ∈ Ioo (R i).lo (R i).hi) :
    (∃ y < x, Pairs R l u (x, y) ((R i).map x, (R i).map y)) ∧
      ∃ z > x, Pairs R l u (x, z) ((R i).map x, (R i).map z) := by
  let r := (R i).slack x / 3
  have hr : 0 < r := by unfold r; linarith [slack_pos.mpr hx]
  obtain ⟨δ, hδ, hm⟩ := hd.margin l u x hr
  let v := min r δ
  have hv : 0 < v := lt_min hr hδ
  have hh (t) (ht : |x - t| < v) (hreg : Regular R t) :
      Pairs R l u (x, t) ((R i).map x, (R i).map t) := by
    obtain ⟨ht₁, ht₂⟩ := lt_min_iff.mp ht
    apply recover h hd hr hm hreg ht₂
    have hl := (R i).slack_move (show |t - x| ≤ r by rw [abs_sub_comm]; exact ht₁.le)
    unfold r at *; linarith
  obtain ⟨y, hy, hy'⟩ := avoid (exceptional R) (show x - v < x by linarith)
  obtain ⟨z, hz, hz'⟩ := avoid (exceptional R) (show x < x + v by linarith)
  exact ⟨⟨y, hy.2, hh y (abs_lt.mpr ⟨by linarith [hy.2], by linarith [hy.1]⟩) (not_not.mp hy')⟩,
    z, hz.1, hh z (abs_lt.mpr ⟨by linarith [hz.2], by linarith [hz.1]⟩) (not_not.mp hz')⟩

end

/-! ## Paths of ordered pairs and one-sided germs -/

variable {p q s : ℝ × ℝ}

/-- Any path of pairs restricts to an initial fraction of the given segment. -/
private theorem Internal.Pairs.scale (h : Pairs R l u p q) (hr : r ∈ Icc 0 1) :
    Pairs R l u (p.1, lineMap p.1 p.2 r) (q.1, lineMap q.1 q.2 r) := by
  let f (p : ℝ × ℝ) := (p.1, lineMap p.1 p.2 r)
  unfold Pairs at *
  refine h.replace f ?_
  rintro ⟨i, x, y⟩ ⟨hx, hy⟩ _
  exact ReflTransGen.single ⟨(i, x, lineMap x y r), ⟨hx, (convex_Icc _ _).mapsTo_lineMap hx hy hr⟩,
    Or.inl ⟨rfl, Prod.ext rfl (map_lineMap _ _ _ _)⟩⟩

/-- A path carrying the whole pair is a germ path. -/
private theorem Internal.Pairs.germ (h : Pairs R l u p q) : Germ R l u p q :=
  ⟨1, ⟨one_pos, le_rfl⟩, by simpa using h⟩

/-- Germ paths can be traversed in either direction. -/
private theorem Germ.symm (h : Germ R l u p q) : Germ R l u q p := by
  obtain ⟨t, ht, hp⟩ := h
  exact ⟨t, ht, Internal.Path.symm hp⟩

/-- Germ paths may be concatenated. -/
private theorem Germ.trans (h : Germ R l u p q) (h' : Germ R l u q s) : Germ R l u p s := by
  obtain ⟨a, ha, hp⟩ := h
  obtain ⟨b, hb, hq⟩ := h'
  have h₁ := hp.scale (show b ∈ Icc 0 1 from ⟨hb.1.le, hb.2⟩)
  have h₂ := hq.scale (show a ∈ Icc 0 1 from ⟨ha.1.le, ha.2⟩)
  simp only [lineMap_lineMap_right, mul_comm b a] at h₁ h₂
  exact ⟨a * b, ⟨mul_pos ha.1 hb.1, (mul_le_of_le_one_right ha.1.le hb.2).trans ha.2⟩,
    Internal.Path.trans h₁ h₂⟩

/-- An identification to one side of a point determines an identification towards any
other point on that same side. -/
private theorem germ_of_side (m : ℝ ≃ᵢ ℝ) (h : Pairs R l u (x, z) (m x, m z))
    (hs : z < x ∧ y < x ∨ x < z ∧ x < y) : Germ R l u (x, y) (m x, m y) := by
  let a := (z - x) / (y - x)
  have ha : 0 < a := hs.elim (fun h => div_pos_of_neg_of_neg (sub_neg.mpr h.1)
    (sub_neg.mpr h.2)) (fun h => div_pos (sub_pos.mpr h.1) (sub_pos.mpr h.2))
  have hne : y - x ≠ 0 := sub_ne_zero.mpr (by rcases hs with h | h <;> linarith [h.2])
  let b := min a 1
  have hb : 0 < b := lt_min ha one_pos
  have hp := h.scale (show b / a ∈ Icc 0 1 from
    ⟨(div_pos hb ha).le, (div_le_one ha).mpr (min_le_left _ _)⟩)
  have he : lineMap x z (b / a) = lineMap x y b := by
    have h₁ : a * (y - x) = z - x := div_mul_cancel₀ _ hne
    simp only [lineMap_apply_ring']
    rw [← h₁, ← mul_assoc, div_mul_cancel₀ _ ha.ne']
  refine ⟨b, ⟨hb, min_le_right _ _⟩, ?_⟩
  dsimp only at hp ⊢
  rw [← map_lineMap, he, map_lineMap] at hp
  exact hp

/-- A germ identification depends only on the side of approach. -/
private theorem Germ.change (m : ℝ ≃ᵢ ℝ) (h : Germ R l u (x, z) (m x, m z))
    (hs : z < x ∧ y < x ∨ x < z ∧ x < y) : Germ R l u (x, y) (m x, m y) := by
  obtain ⟨t, ht, hp⟩ := h
  dsimp only at hp
  rw [← map_lineMap] at hp
  refine germ_of_side m hp ?_
  simp only [lineMap_apply_ring']
  rcases hs with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact Or.inl ⟨by nlinarith [ht.1], h₂⟩
  · exact Or.inr ⟨by nlinarith [ht.1], h₂⟩

private theorem follow {P : Occurrence R → Prop} (hp : Internal.Path source target P x y)
    (f : ℝ → ℝ) (he : ∀ e, P e → Internal.Path source target P x (source e) →
      Germ R l u (f (source e), source e) (f (target e), target e)) :
    Germ R l u (f x, x) (f y, y) := by
  unfold Internal.Path at hp
  induction hp with
  | refl => exact Pairs.germ (R := R) (l := l) (u := u) ReflTransGen.refl
  | tail hp h ih =>
    obtain ⟨e, h, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h
    · exact ih.trans (he _ h hp)
    · exact ih.trans (he e h (ReflTransGen.trans hp (Internal.single source target h).symm)).symm

/-! ## Recovery at the endpoints -/

section

variable [LinearOrder I] [Finite I]

private theorem close_tip (h : Trim R l u) : ∃ δ : ℝ, 0 < δ ∧ ∀ i x y,
    |x - y| < δ → y ∈ Icc (l i) (u i) → x = (R i).lo ∨ x = (R i).hi → x ∈ Icc (l i) (u i) := by
  let S := range (fun i => l i - (R i).lo) ∪ range (fun i => (R i).hi - u i)
  have hf : S.Finite := (finite_range _).union (finite_range _)
  let F := insert 1 {d ∈ S | 0 < d}
  obtain ⟨δ, hδ, hm⟩ := Set.exists_min_image F id ((hf.sep _).insert _) (insert_nonempty _ _)
  have hpos : 0 < δ := hδ.elim (fun h => h.symm ▸ one_pos) (fun h => h.2)
  refine ⟨δ, hpos, ?_⟩
  rintro i x y hxy ⟨hy, hy'⟩ (rfl | rfl)
  · have hl : l i ≤ (R i).lo := by
      by_contra! h
      have hh : δ ≤ l i - (R i).lo := hm _ (Or.inr ⟨Or.inl (mem_range_self i), sub_pos.mpr h⟩)
      linarith [(abs_lt.mp hxy).1]
    exact ⟨hl, (h.lo i).trans (hy.trans hy')⟩
  · refine ⟨(hy.trans hy').trans (h.hi i), ?_⟩
    by_contra! hn
    have hh : δ ≤ (R i).hi - u i := hm _ (Or.inr ⟨Or.inr (mem_range_self i), sub_pos.mpr hn⟩)
    linarith [(abs_lt.mp hxy).2]

private theorem one_step (h : Trim R l u) (hd : FiniteWindowOrbits R)
    (ht : ∀ i x y, |x - y| < δ → y ∈ Icc (l i) (u i) → x = (R i).lo ∨ x = (R i).hi →
      x ∈ Icc (l i) (u i)) (hx : x ∈ Icc (R i).lo (R i).hi) (hy : y ∈ selected R i)
    (hdist : |x - y| < δ) (hne : x ≠ y) : Germ R l u (x, y) ((R i).map x, (R i).map y) := by
  by_cases ht' : x = (R i).lo ∨ x = (R i).hi
  · have h₁ := h.retains _ hy
    have h₂ := ht i _ _ hdist h₁ ht'
    exact Pairs.germ (ReflTransGen.single ⟨(i, x, y), ⟨h₂, h₁⟩, Or.inl ⟨rfl, rfl⟩⟩)
  have hm : x ∈ Ioo (R i).lo (R i).hi :=
    ⟨hx.1.lt_of_ne fun he => ht' (Or.inl he.symm), hx.2.lt_of_ne fun he => ht' (Or.inr he)⟩
  obtain ⟨⟨z, hz, hpp⟩, ⟨t, ht, hqq⟩⟩ := h.sides hd hm
  rcases lt_or_gt_of_ne hne with hxy | hxy
  · exact germ_of_side _ hqq (Or.inr ⟨ht, hxy⟩)
  · exact germ_of_side _ hpp (Or.inl ⟨hz, hxy⟩)

private theorem near (h : Trim R l u) (hd : FiniteWindowOrbits R)
    (ht : ∀ i x y, |x - y| < δ → y ∈ Icc (l i) (u i) → x = (R i).lo ∨ x = (R i).hi →
      x ∈ Icc (l i) (u i)) (hz : Regular R z) (hne : x ≠ z) (hδ : |x - z| < δ)
    (hs : |x - z| ≤ (R i).slack z) : Germ R l u (x, z) ((R i).map x, (R i).map z) := by
  have hab := abs_pos.mpr (sub_ne_zero.mpr hne)
  let e : Occurrence R := ⟨(i, z), hab.trans_le hs⟩
  let P (d : Occurrence R) := Internal.Keep source target priority d ∧ priority e ≤ priority d
  have hp : Internal.Path source target P z ((R i).map z) := Internal.span hd.finite_above e
  obtain ⟨f, hf, hm⟩ := hz.move x
  have he := (hm z ⟨1, rfl⟩).2 i
  rw [hf] at he
  suffices hh : Germ R l u (f z, z) (f ((R i).map z), (R i).map z) by rwa [hf, he] at hh
  refine follow hp f ?_
  intro d hkeep hpath
  obtain ⟨habs, hmap⟩ := hm _ (reaches hpath)
  have hslack : |f (source d) - source d| ≤ (R d.val.1).slack (source d) :=
    habs.le.trans (hs.trans (Prod.Lex.monotone_fst _ _ hkeep.2))
  have hinside : f (source d) ∈ Icc (R d.val.1).lo (R d.val.1).hi := by
    obtain ⟨h₁, h₂⟩ := le_min_iff.mp hslack
    exact ⟨by linarith [(abs_le.mp h₁).1], by linarith [(abs_le.mp h₂).2]⟩
  rw [show f (target d) = (R d.val.1).map (f (source d)) from hmap _]
  exact one_step h hd ht hinside ⟨d.property, hkeep.1⟩ (habs.trans_lt hδ)
    (sub_ne_zero.mp (abs_pos.mp (habs.symm ▸ hab : 0 < |f (source d) - source d|)))

/-- Recovery of the original one-sided germs, including those at endpoints. -/
private theorem Trim.generates (h : Trim R l u) (hd : FiniteWindowOrbits R)
    (hx : x ∈ Icc (R i).lo (R i).hi) (hy : y ∈ Icc (R i).lo (R i).hi) (hne : x ≠ y) :
    Germ R l u (x, y) ((R i).map x, (R i).map y) := by
  obtain ⟨δ, hδ, ht⟩ := close_tip h
  rcases lt_or_gt_of_ne hne with hxy | hxy
  · obtain ⟨z, ⟨hz, hz'⟩, hreg⟩ := avoid (exceptional R)
      (show x < min (x + δ) ((x + y) / 2) from lt_min (by linarith) (by linarith))
    obtain ⟨h₁, h₂⟩ := lt_min_iff.mp hz'
    refine Germ.change _ (near h hd ht (not_not.mp hreg) hz.ne ?_ ?_) (Or.inr ⟨hz, hxy⟩)
    · rw [abs_of_neg (sub_neg.mpr hz)]; linarith
    · rw [abs_of_neg (sub_neg.mpr hz)]
      exact le_min (by linarith [hx.1]) (by linarith [hy.2])
  · obtain ⟨z, ⟨hz, hz'⟩, hreg⟩ := avoid (exceptional R)
      (show max (x - δ) ((x + y) / 2) < x from max_lt (by linarith) (by linarith))
    obtain ⟨h₁, h₂⟩ := max_lt_iff.mp hz
    refine Germ.change _ (near h hd ht (not_not.mp hreg) hz'.ne' ?_ ?_) (Or.inl ⟨hz', hxy⟩)
    · rw [abs_of_pos (sub_pos.mpr hz')]; linarith
    · rw [abs_of_pos (sub_pos.mpr hz')]
      exact le_min (by linarith [hy.1]) (by linarith [hx.2])

end

/-- **Independent restrictions of interval isometries.** Let `R` be a finite family of
isometries of the real line, of either orientation, with closed source intervals (possibly
empty or singletons). For every centre `x` and radius `r > 0`, assume that only finitely
many centres are reachable from `x` by steps in either direction along edges from `t` to
`(R i).map t` with `[t - r, t + r]` contained in the original source interval of `i`.

There are bounds `l i ≥ (R i).lo` and `u i ≤ (R i).hi` for each generator, allowing empty
intervals. The undirected edges indexed by `(i, t)` with `l i < t < u i` form a forest:
every nonempty finite set of these edges has an edge whose ends are not joined by the rest.
For each generator `i` and ordered pair of distinct points `x, y` in its original closed
domain, put `f = (R i).map`. For some `0 < d ≤ 1`, a finite, possibly empty sequence of
steps carries `(x, x + d * (y - x))` to `(f x, f x + d * (f y - f x))`. Each step applies
one generator `j` to both coordinates in `[l j, u j]` or reverses such an application.

In the spirit of D. Gaboriau, *Générateurs indépendants pour les systèmes d'isométries de
dimension un*, Ann. Inst. Fourier 47 (1997), 101–122. -/
public theorem exists_independent_restrictions {I : Type*} [Finite I]
    {R : I → IntervalPartialIsometry} (hd : FiniteWindowOrbits R) :
    ∃ l u : I → ℝ, IsRestriction R l u ∧ IsIndependent R l u ∧
      ∀ i x y, x ∈ Icc (R i).lo (R i).hi → y ∈ Icc (R i).lo (R i).hi → x ≠ y →
        Germ R l u (x, y) ((R i).map x, (R i).map y) := by
  let := Fintype.ofFinite I
  let := LinearOrder.lift' (Fintype.equivFin I) (Fintype.equivFin I).injective
  obtain ⟨l, u, h⟩ := trim R
  exact ⟨l, u, h.toIsRestriction, h.independent, fun _ _ _ => h.generates hd⟩

end IntervalPartialIsometry

end Metric
