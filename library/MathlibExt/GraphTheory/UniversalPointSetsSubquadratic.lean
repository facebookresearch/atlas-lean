/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import MathlibExt.Combinatorics.SimpleGraph.Planarity

import MathlibExt.Combinatorics.Graph.FiveColorDrawing
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Order.Prod.Lex.Basic

/-!
# Subquadratic universal point sets for planar graphs

`UniversalPointSetsSubquadraticWanted.ExistsSubquadraticUniversalPointSet_holds`
gives a single set of at most $240 n (\lfloor\sqrt n\rfloor + 1)$ points for each $n$.
Every planar graph on `Fin n` has a crossing-free straight-line drawing on that set,
with no vertex in the interior of an edge.

The proof extracts two vertex orders from a planar drawing. One determines the order
of insertion and the other determines horizontal position. The orders allow a recursive
packing into nested intervals. Short intervals have endpoints close together, and long
intervals have their midpoint on a grid. Exponentially spaced heights turn the endpoint
orders into a straight-line drawing.

Problem statement adapted from the UnsolvedMath dataset (ulamai/UnsolvedMath v1.8.0,
record `GRAPH-022`), CC BY 4.0.


## Attribution
Source record `GRAPH-022`.
UnsolvedMath record `GRAPH-022`, dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.
-/

@[expose] public section

namespace MathlibExt.GraphTheory.UniversalPointSetsSubquadraticWanted

namespace UPSS

/-- **Straight-line planar embedding.** A map $p$ from the vertex set of a simple graph $G$ to
$\mathbb{R}^2$ is a crossing-free straight-line embedding of $G$ if $p$ is injective, the closed
segments $[p(u), p(v)]$ and $[p(x), p(y)]$ of any two different edges $uv$ and $xy$ meet only in
points $p(z)$ with $z$ an endpoint of both edges, and no vertex $w$ other than $u$ and $v$ has
$p(w)$ on the segment $[p(u), p(v)]$ of an edge $uv$. -/
def IsStraightLinePlanarEmbedding {V : Type} (G : SimpleGraph V)
    (pos : V → ℝ × ℝ) : Prop :=
  Function.Injective pos ∧
  (∀ u v x y : V, G.Adj u v → G.Adj x y →
    (u ≠ x ∨ v ≠ y) → (u ≠ y ∨ v ≠ x) →
    ∀ p : ℝ × ℝ, p ∈ SimpleGraph.Segment (pos u) (pos v) →
      p ∈ SimpleGraph.Segment (pos x) (pos y) →
      ∃ z : V, (z = u ∨ z = v) ∧ (z = x ∨ z = y) ∧ p = pos z) ∧
  (∀ u v w : V, G.Adj u v → w ≠ u → w ≠ v →
    pos w ∉ SimpleGraph.Segment (pos u) (pos v))

/-- **Universal point set for planar graphs.** A finite set $P \subseteq \mathbb{R}^2$ is
universal for $n$-vertex planar graphs if every straight-line planar simple graph $G$ on the
vertex set $\{0, \dots, n-1\}$ has a crossing-free straight-line embedding $p$ with $p(v) \in P$
for every vertex $v$. -/
def IsUniversalPointSet (P : Finset (ℝ × ℝ)) (n : ℕ) : Prop :=
  ∀ G : SimpleGraph (Fin n), SimpleGraph.IsPlanar G →
    ∃ pos : Fin n → ℝ × ℝ,
      IsStraightLinePlanarEmbedding G pos ∧ ∀ v, pos v ∈ P

/-- **Subquadratic universal point sets.** The statement that there is a function
$f : \mathbb{N} \to \mathbb{N}$ with $f(n)/n^2 \to 0$ as $n \to \infty$ such that for every $n$
some finite set of at most $f(n)$ points of $\mathbb{R}^2$ is a universal point set for
$n$-vertex planar graphs. -/
def ExistsSubquadraticUniversalPointSet : Prop :=
  ∃ f : ℕ → ℕ,
    Filter.Tendsto (fun n : ℕ => (f n : ℝ) / (n : ℝ) ^ 2) Filter.atTop (nhds 0) ∧
    ∀ n, ∃ P : Finset (ℝ × ℝ), P.card ≤ f n ∧ IsUniversalPointSet P n

end UPSS

end MathlibExt.GraphTheory.UniversalPointSetsSubquadraticWanted

end

namespace MathlibExt.GraphTheory.UniversalPointSetsSubquadraticWanted.UPSS

open Finset

-- A large subtree reserves slack for rounding the two child positions.
-- With only one large child, we can keep its midpoint aligned with the parent's.
private def width (s n : ℕ) : ℕ := if n < s then n else 4 * n - s

private lemma align {s : ℕ} (hs : 0 < s) (x : ℕ) :
    ∃ d < s, s ∣ x + d := by
  refine ⟨(s - x % s) % s, Nat.mod_lt _ hs, Nat.dvd_of_mod_eq_zero ?_⟩
  rw [Nat.add_mod_mod, Nat.add_mod]
  have h := Nat.mod_lt x hs
  by_cases h' : x % s = 0
  · simp [h']
  rw [Nat.mod_eq_of_lt (show s - x % s < s by omega), Nat.add_sub_of_le h.le,
    Nat.mod_self]

private lemma splitSlots {s : ℕ} (hs : 0 < s) (l i j : ℕ)
    (hc : s ≤ i + j + 1 → s ∣ l + width s (i + j + 1)) :
    ∃ a b : ℕ, l ≤ a ∧ a + 2 * width s i + 2 ≤ b ∧
      b + 2 * width s j ≤ l + 2 * width s (i + j + 1) ∧
      (s ≤ i → s ∣ a + 1 + width s i) ∧ (s ≤ j → s ∣ b + width s j) := by
  unfold width at *
  by_cases hi : i < s
  · by_cases hj : j < s
    · exact ⟨l, l + 2 * i + 2, by split_ifs <;> omega⟩
    simp only [ite_eq_left hi, ite_eq_right hj, ite_eq_right (show ¬i + j + 1 < s by omega)] at *
    refine ⟨l, l + 4 * i + 4, by omega, by omega, by omega, by omega, fun _ ↦ ?_⟩
    convert hc (by omega) using 1
    omega
  simp only [ite_eq_right hi, ite_eq_right (show ¬i + j + 1 < s by omega)] at *
  by_cases hj : j < s
  · rw [ite_eq_left hj]
    refine ⟨l + 4 * j + 3, l + 4 * j + 5 + 2 * (4 * i - s), by omega, by omega,
      by omega, fun _ ↦ ?_, by omega⟩
    convert hc (by omega) using 1
    omega
  rw [ite_eq_right hj]
  obtain ⟨d, hd, hd'⟩ := align hs (l + 1 + (4 * i - s))
  let b := l + d + 2 * (4 * i - s) + 2
  obtain ⟨e, he, he'⟩ := align hs (b + (4 * j - s))
  refine ⟨l + d, b + e, by omega, by omega, by omega, fun _ ↦ ?_, fun _ ↦ ?_⟩
  · rwa [show l + d + 1 + (4 * i - s) = l + 1 + (4 * i - s) + d by omega]
  · rwa [show b + e + (4 * j - s) = b + (4 * j - s) + e by omega]

variable {V : Type} {s : ℕ}

private def Sparse (s x y : ℕ) : Prop := y < x ∧ (x ≤ y + 2 * s ∨ s ∣ x + y + 1)

-- The vertex of least Y encloses all vertices with smaller X. The nesting
-- hypothesis puts these before all vertices with larger X in the Y order.
private lemma pack (hs : 0 < s) (X Y : V → ℕ) (hx : Function.Injective X)
    (hy : Function.Injective Y)
    (nest : ∀ a b c, Y a < Y b → Y b < Y c → X a < X b → X a < X c)
    (S : Finset V) (l : ℕ) (hc : s ≤ S.card → s ∣ l + width s S.card) :
    ∃ x y : V → ℕ, (∀ v ∈ S, l ≤ y v ∧ x v < l + 2 * width s S.card ∧ Sparse s (x v) (y v)) ∧
      ∀ u ∈ S, ∀ v ∈ S, (X u < X v → x u < x v) ∧ (Y u < Y v → y u < y v) := by
  classical
  induction S using Finset.strongInductionOn generalizing l with
  | _ S ih =>
  rcases S.eq_empty_or_nonempty with rfl | hS
  · exact ⟨X, Y, by simp⟩
  obtain ⟨r, hr, hmin⟩ := S.exists_min_image Y hS
  let I := S.filter fun v ↦ X v < X r
  let J := S.filter fun v ↦ X r < X v
  have hI : I ⊂ S := ⟨filter_subset _ _, fun h ↦ (lt_irrefl _) (mem_filter.mp (h hr)).2⟩
  have hJ : J ⊂ S := ⟨filter_subset _ _, fun h ↦ (lt_irrefl _) (mem_filter.mp (h hr)).2⟩
  have hcard : S.card = I.card + J.card + 1 := by
    have eq : S.erase r = I ∪ J := by
      ext v
      simp only [mem_erase, mem_union, I, J, mem_filter, ← hx.ne_iff, ne_iff_lt_or_gt]
      tauto
    have dis : Disjoint I J := disjoint_left.mpr fun v hv hw ↦
      lt_asymm (mem_filter.mp hv).2 (mem_filter.mp hw).2
    rw [← card_union_of_disjoint dis, ← eq, card_erase_add_one hr]
  rw [hcard] at hc ⊢
  obtain ⟨a, b, ha, hab, hb, hi, hj⟩ := splitSlots hs l I.card J.card hc
  obtain ⟨xi, yi, bi, mi⟩ := ih I hI (a + 1) hi
  obtain ⟨xj, yj, bj, mj⟩ := ih J hJ b hj
  let t := a + 1 + 2 * width s I.card
  have ht : Sparse s t a := by
    refine ⟨by omega, ?_⟩
    by_cases h : s ≤ I.card
    · right
      rw [show t + a + 1 = (a + 1 + width s I.card) * 2 by omega]
      exact dvd_mul_of_dvd_left (hi h) _
    · left
      simp only [t, width, ite_eq_left (not_le.mp h)]
      omega
  let x := fun v ↦ if v = r then t else if v ∈ I then xi v else xj v
  let y := fun v ↦ if v = r then a else if v ∈ I then yi v else yj v
  have root : x r = t ∧ y r = a := by simp [x, y]
  have inside (v) (hv : v ∈ I) :
      x v = xi v ∧ y v = yi v ∧ a < y v ∧ x v < t ∧ Sparse s (x v) (y v) ∧
      X v < X r ∧ Y r < Y v := by
    obtain ⟨h₁, h₂, h₃⟩ := bi v hv
    have h := (mem_filter.mp hv).2
    have hn := ne_of_apply_ne X h.ne
    simp only [x, y, ite_eq_right hn, ite_eq_left hv]
    exact ⟨trivial, trivial, h₁, h₂, h₃, h, lt_of_le_of_ne (hmin v (hI.1 hv)) (hy.ne hn.symm)⟩
  have outside (v) (hv : v ∈ J) :
      x v = xj v ∧ y v = yj v ∧ b ≤ y v ∧ x v < b + 2 * width s J.card ∧
      Sparse s (x v) (y v) ∧ X r < X v ∧ Y r < Y v := by
    obtain ⟨h₁, h₂, h₃⟩ := bj v hv
    have h := (mem_filter.mp hv).2
    have hn := ne_of_apply_ne X h.ne'
    have hn' : v ∉ I := fun hv' ↦ lt_asymm h (mem_filter.mp hv').2
    simp only [x, y, ite_eq_right hn, ite_eq_right hn']
    exact ⟨trivial, trivial, h₁, h₂, h₃, h, lt_of_le_of_ne (hmin v (hJ.1 hv)) (hy.ne hn.symm)⟩
  have casesOf (v) (hv : v ∈ S) : v = r ∨ v ∈ I ∨ v ∈ J := by
    rcases lt_trichotomy (X v) (X r) with h | h | h
    · exact .inr (.inl (mem_filter.mpr ⟨hv, h⟩))
    · exact .inl (hx h)
    · exact .inr (.inr (mem_filter.mpr ⟨hv, h⟩))
  refine ⟨x, y, ?_, ?_⟩
  · intro v hv
    rcases casesOf v hv with rfl | h | h
    · exact ⟨by omega, by omega, by rwa [root.1, root.2]⟩
    · obtain ⟨_, _, _, _, h', _⟩ := inside v h
      exact ⟨by omega, by omega, h'⟩
    · obtain ⟨_, _, _, _, h', _⟩ := outside v h
      exact ⟨by omega, by omega, h'⟩
  intro u hu v hv
  rcases casesOf u hu with rfl | h | h
  · rcases casesOf v hv with rfl | k | k
    · simp
    · have := inside v k
      omega
    · have := outside v k
      unfold Sparse at *
      omega
  · have hu' := inside u h
    rcases casesOf v hv with rfl | k | k
    · omega
    · rw [hu'.1, hu'.2.1, (inside v k).1, (inside v k).2.1]
      exact mi u h v k
    · have := outside v k
      unfold Sparse at *
      omega
  have hu' := outside u h
  rcases casesOf v hv with rfl | k | k
  · omega
  · have hv' := inside v k
    exact ⟨by omega, fun hlt ↦ absurd (nest r u v (by omega) hlt (by omega)) (by omega)⟩
  · rw [hu'.1, hu'.2.1, (outside v k).1, (outside v k).2.1]
    exact mj u h v k

private noncomputable def det (a b c : ℝ × ℝ) : ℝ :=
  (b.1 - a.1) * (c.2 - a.2) - (c.1 - a.1) * (b.2 - a.2)

private lemma rotate (a b c : ℝ × ℝ) : det a b c = det b c a := by
  unfold det
  ring

private lemma flipDet (a b c : ℝ × ℝ) : det a b c = -det b a c := by
  unfold det
  ring

private noncomputable def plane (m x y : ℕ) : ℝ × ℝ :=
  (x, (2 * (m : ℝ) + 2) ^ y)

-- The height of the highest point dominates both lower terms in the determinant.
-- Thus the horizontal order of the lower two points determines the orientation.
private lemma oriented {m a b c i j k : ℕ} (ha : a ≤ m) (hb : b ≤ m) (hc : c ≤ m)
    (hab : a < b) (hi : i < k) (hj : j < k) :
    0 < det (plane m a i) (plane m b j) (plane m c k) := by
  let r : ℝ := 2 * (m : ℝ) + 2
  have hr : 1 ≤ r := by unfold r; linarith [(Nat.cast_nonneg (α := ℝ) m)]
  have hp : 0 < r := by linarith
  have H (t : ℕ) (ht : t < k) : (2 * (m : ℝ)) * r ^ t < r ^ k := by
    apply lt_of_lt_of_le _ (pow_le_pow_right₀ hr ht)
    rw [pow_succ']
    exact mul_lt_mul_of_pos_right (by unfold r; linarith) (pow_pos hp _)
  have ca : (a : ℝ) ≤ m := by exact_mod_cast ha
  have cb : (b : ℝ) ≤ m := by exact_mod_cast hb
  have cc : (c : ℝ) ≤ m := by exact_mod_cast hc
  have cab : (a : ℝ) + 1 ≤ b := by exact_mod_cast hab
  change 0 < ((b : ℝ) - a) * (r ^ k - r ^ i) - ((c : ℝ) - a) * (r ^ j - r ^ i)
  have h₁ := mul_le_mul_of_nonneg_right
    (show (b : ℝ) - c ≤ m by linarith [(Nat.cast_nonneg (α := ℝ) c)]) (pow_pos hp i).le
  have h₂ := mul_le_mul_of_nonneg_right
    (show (c : ℝ) - a ≤ m by linarith [(Nat.cast_nonneg (α := ℝ) a)]) (pow_pos hp j).le
  have h₃ := mul_le_mul_of_nonneg_right cab (pow_pos hp k).le
  linarith only [h₁, h₂, h₃, H i hi, H j hj]

open SimpleGraph

private lemma segRev {p a b : ℝ × ℝ} (h : p ∈ Segment a b) : p ∈ Segment b a := by
  obtain ⟨t, h₀, h₁, hx, hy⟩ := h
  exact ⟨1 - t, by linarith, by linarith, by linear_combination hx, by linear_combination hy⟩

private lemma onLine {p a b : ℝ × ℝ} (h : p ∈ Segment a b) : det a b p = 0 := by
  obtain ⟨t, _, _, hx, hy⟩ := h
  unfold det
  rw [hx, hy]
  ring

private lemma separate {a b c d p : ℝ × ℝ} (h : p ∈ Segment a b) (h' : p ∈ Segment c d)
    (hc : 0 < det a b c) (hd : 0 < det a b d) : False := by
  obtain ⟨t, ht, ht', hx, hy⟩ := h'
  have e : det a b p = (1 - t) * det a b c + t * det a b d := by
    unfold det
    rw [hx, hy]
    ring
  rw [onLine h] at e
  rcases ht.eq_or_lt with rfl | ht
  · exact hc.ne (by simpa using e)
  exact (add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht') hc.le)
    (mul_pos ht hd)).ne e

-- When b is inserted, it must not pass over a vertex c that still has an edge
-- to a later vertex d. This is the only obstruction needed by the drawing lemma.
private def Clear (G : SimpleGraph V) (X Y : V → ℕ) : Prop :=
  ∀ a b c d, G.Adj a b → G.Adj c d → Y a < Y b → Y b < Y d → Y c < Y b →
    ¬(X a < X c ∧ X c < X b ∨ X b < X c ∧ X c < X a)

private lemma draw {G : SimpleGraph V} {m : ℕ} {X Y : V → ℕ}
    (hx : Function.Injective X) (hy : Function.Injective Y)
    (bd : ∀ a, X a ≤ m) (clear : Clear G X Y) :
    IsStraightLinePlanarEmbedding G (fun a ↦ plane m (X a) (Y a)) := by
  let p := fun a ↦ plane m (X a) (Y a)
  have hinj : Function.Injective p := fun _ _ h ↦ hx (Nat.cast_injective (R := ℝ)
    (congrArg Prod.fst h))
  have ori {a b c} (h : X a < X b) (h₁ : Y a < Y c) (h₂ : Y b < Y c) :
      0 < det (p a) (p b) (p c) := oriented (bd a) (bd b) (bd c) h h₁ h₂
  have ne {a b c} (hab : a ≠ b) (h₁ : Y a < Y c) (h₂ : Y b < Y c) :
      det (p a) (p b) (p c) ≠ 0 := by
    rcases lt_or_gt_of_ne (hx.ne hab) with h | h
    · exact (ori h h₁ h₂).ne'
    rw [flipDet]
    exact neg_ne_zero.mpr (ori h h₂ h₁).ne'
  have general {a b c} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
      det (p a) (p b) (p c) ≠ 0 := by
    have := hy.ne hab
    have := hy.ne hac
    have := hy.ne hbc
    by_cases h : Y a < Y c ∧ Y b < Y c
    · exact ne hab h.1 h.2
    rw [rotate]
    by_cases h' : Y b < Y a
    · exact ne hbc h' (by omega)
    rw [rotate]
    exact ne hac.symm (by omega) (by omega)
  have vertex {a b c} (hab : G.Adj a b) (h : p c ∈ Segment (p a) (p b)) :
      c = a ∨ c = b := by
    by_contra! hn
    exact general hab.ne hn.1.symm hn.2.symm (onLine h)
  have disjoint {a b c d} {q : ℝ × ℝ} (hab : G.Adj a b) (hcd : G.Adj c d)
      (h₁ : q ∈ Segment (p a) (p b)) (h₂ : q ∈ Segment (p c) (p d))
      (ha : Y a < Y b) (hc : Y c < Y d) (hd : Y b < Y d)
      (hac : a ≠ c) (hbc : b ≠ c) : False := by
    rcases lt_or_gt_of_ne (hy.ne hbc) with h | h
    · rcases lt_or_gt_of_ne (hx.ne hab.ne) with h' | h'
      · exact separate h₁ h₂ (ori h' (ha.trans h) h) (ori h' (ha.trans hd) hd)
      exact separate (segRev h₁) h₂ (ori h' h (ha.trans h)) (ori h' hd (ha.trans hd))
    have := clear a b c d hab hcd ha hd h
    have := hx.ne hac
    have := hx.ne hbc
    by_cases ht : X c < X a
    · apply separate (segRev h₂) h₁
      · rw [rotate]
        exact ori ht hc (ha.trans hd)
      rw [rotate]
      exact ori (by omega) hc hd
    apply separate h₂ h₁
    · rw [rotate, rotate]
      exact ori (by omega) (ha.trans hd) hc
    rw [rotate, rotate]
    exact ori (by omega) hd hc
  have meet {a b c d} {q : ℝ × ℝ} (hab : G.Adj a b) (hcd : G.Adj c d)
      (h₁ : q ∈ Segment (p a) (p b)) (h₂ : q ∈ Segment (p c) (p d))
      (hn : ∀ v, q ≠ p v) (hdiff : a ≠ c ∨ b ≠ d)
      (ha : Y a < Y b) (hc : Y c < Y d) : False := by
    have diff {u v w} (huv : G.Adj u v) (huw : G.Adj u w)
        (hu : q ∈ Segment (p u) (p v)) (hw : q ∈ Segment (p u) (p w)) (h : v ≠ w) :
        False := by
      obtain ⟨t, _, _, hx', hy'⟩ := hw
      have eq : det (p u) (p v) q = t * det (p u) (p v) (p w) := by
        unfold det
        rw [hx', hy']
        ring
      rw [onLine hu] at eq
      have ht := (mul_eq_zero.mp eq.symm).resolve_right (general huv.ne huw.ne h)
      exact hn u (Prod.ext (by simpa [ht] using hx') (by simpa [ht] using hy'))
    by_cases e : a = c
    · subst c
      by_cases f : b = d
      · subst d
        simp at hdiff
      exact diff hab hcd h₁ h₂ f
    by_cases f : b = d
    · subst d
      exact diff hab.symm hcd.symm (segRev h₁) (segRev h₂) e
    rcases lt_or_gt_of_ne (hy.ne f) with h | h
    · by_cases g : b = c
      · subst c
        exact diff hab.symm hcd (segRev h₁) h₂ (hy.ne_iff.mp (ha.trans h).ne)
      exact disjoint hab hcd h₁ h₂ ha hc h e g
    by_cases g : d = a
    · subst a
      exact diff hcd.symm hab (segRev h₂) h₁ (hy.ne_iff.mp (hc.trans h).ne)
    exact disjoint hcd hab h₂ h₁ hc ha h (Ne.symm e) g
  refine ⟨hinj, ?_, fun a b c h h₁ h₂ h₃ ↦ (vertex h h₃).elim h₁ h₂⟩
  intro a b c d hab hcd h₁ h₂ q hq hq'
  by_cases h : ∃ v, q = p v
  · obtain ⟨v, rfl⟩ := h
    exact ⟨v, vertex hab hq, vertex hcd hq', rfl⟩
  push Not at h
  exfalso
  rcases lt_or_gt_of_ne (hy.ne hab.ne) with h₃ | h₃ <;>
    rcases lt_or_gt_of_ne (hy.ne hcd.ne) with h₄ | h₄
  · exact meet hab hcd hq hq' h h₁ h₃ h₄
  · exact meet hab hcd.symm hq (segRev hq') h h₂ h₃ h₄
  · exact meet hab.symm hcd (segRev hq) hq' h h₂.symm h₃ h₄
  exact meet hab.symm hcd.symm (segRev hq) (segRev hq') h h₁.symm h₃ h₄

open MetaMathlibExt.FiveColor

variable {G : SimpleGraph V} (D : Drawing G)

-- Twice the signed vertical ray count, centered by subtracting the signed
-- horizontal span. Reversing the edge negates the result.
private noncomputable def flux (a b z : V) : ℤ :=
  2 * rayEdge D a b (D.x z) (D.y z) - (tick (D.x a ≤ D.x z) - tick (D.x b ≤ D.x z))

private lemma revFlux {a b : V} (h : a ≠ b) (z : V) :
    flux D a b z = -flux D b a z := by
  unfold flux
  rw [rayEdge_rev D h]
  ring

private lemma fluxCut {a b z : V} (hab : G.Adj a b) (h : ∃ t, G.Adj z t)
    (ha : a ≠ z) (hb : b ≠ z) (hlt : D.x a < D.x b) :
    flux D a b z = tick (D.x a ≤ D.x z) - tick (D.x b ≤ D.x z) -
      2 * cut D a b (D.x a) (D.x b) z := by
  obtain ⟨t, ht⟩ := h
  have ha' := D.xinj.ne ha
  have hb' := D.xinj.ne hb
  unfold flux rayEdge cut
  rcases lt_or_gt_of_ne ha' with h₁ | h₁
  · rcases lt_or_gt_of_ne hb' with h₂ | h₂
    · simp [tick, h₁.le, h₂.le, h₂.not_ge]
    have ne : ({a, b} : Set V) ≠ {z, t} := by
      intro e
      have : z ∈ ({a, b} : Set V) := e.symm ▸ Set.mem_insert z _
      simp [ha.symm, hb.symm] at this
    have hn : D.y z ≠ D.height a b (D.x z) := by
      intro e
      obtain ⟨w, hw, _, ew⟩ := shared_of_equal D hab ht ne
        (show Span D a b (D.x z) from ⟨min_le_of_left_le h₁.le, le_max_of_le_right h₂.le⟩)
        ⟨min_le_left _ _, le_max_left _ _⟩ (e.symm.trans (D.height_left z t).symm)
      have := D.xinj ew
      subst w
      simp [ha.symm, hb.symm] at hw
    rcases lt_or_gt_of_ne hn with h | h <;>
      simp [tick, h₁.le, h₁, h₂.le, h₂.not_ge, h, h.not_gt]
  · simp [tick, h₁.not_ge, (h₁.trans hlt).not_ge, h₁.not_gt]

-- Changes of flux across two disjoint edges are symmetric. At a shared
-- endpoint the missing term is the comparison of the two directions (turn).
private lemma fluxSwap {a b c d : V} (hab : G.Adj a b) (hcd : G.Adj c d)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    flux D a b d - flux D a b c = flux D c d b - flux D c d a := by
  suffices step : ∀ c d, G.Adj c d → a ≠ c → a ≠ d → b ≠ c → b ≠ d →
      D.x c < D.x d → flux D a b d - flux D a b c = flux D c d b - flux D c d a by
    rcases lt_or_gt_of_ne (D.xinj.ne hcd.ne) with h | h
    · exact step c d hcd hac had hbc hbd h
    rw [revFlux D hcd.ne, revFlux D hcd.ne]
    have := step d c hcd.symm had hac hbd hbc h
    omega
  intro u v huv hau hav hbu hbv h
  have ne : ({a, b} : Set V) ≠ {u, v} := by
    intro e
    have : a ∈ ({u, v} : Set V) := e ▸ Set.mem_insert a _
    simp [hau, hav] at this
  have sep : ∀ z, D.x u ≤ z → z ≤ D.x v → Span D a b z →
      D.height u v z ≠ D.height a b z := by
    intro z hz hz' hz'' e
    obtain ⟨w, hw, hw', _⟩ := shared_of_equal D hab huv ne hz''
      ⟨min_le_of_left_le hz, le_max_of_le_right hz'⟩ e.symm
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw hw'
    grind
  have sum {x y : V} (hne : x ≠ y) : tick (D.x x ≤ D.x y) + tick (D.x y ≤ D.x x) = 1 := by
    rcases lt_or_gt_of_ne (D.xinj.ne hne) with hx | hx <;> simp [tick, hx.le, hx.not_ge]
  have he := edge_diff D hab.ne h.le sep
  rw [D.height_right huv.ne, D.height_left] at he
  rw [fluxCut D huv ⟨b, hab⟩ hau.symm hav.symm h,
    fluxCut D huv ⟨a, hab.symm⟩ hbu.symm hbv.symm h]
  unfold flux
  have := sum hau
  have := sum hav
  have := sum hbu
  have := sum hbv
  omega

private noncomputable def angle (a b : V) : ℤ ×ₗ ℝ :=
  toLex (-tick (D.x a ≤ D.x b), -D.slope a b)

private def cmp {α : Type} [LinearOrder α] (i j : α) : ℤ := if i < j then 1 else -1

private lemma turnAux {a b c : V} (hab : G.Adj a b) (hac : G.Adj a c)
    (h : D.x b < D.x c) :
    angle D a b ≠ angle D a c ∧
    flux D a b c - flux D a b a - flux D a c b + flux D a c a =
      cmp (angle D a b) (angle D a c) := by
  have hn : D.slope a b ≠ D.slope a c ∨ (D.x b < D.x a ∧ D.x a < D.x c) := by
    by_cases hs : D.slope a b = D.slope a c
    · right
      rcases lt_or_gt_of_ne (D.xinj.ne hab.ne) with hb | hb
      · exact (D.slope_ne hab hac hb (hb.trans h) (D.xinj.ne_iff.mp h.ne) hs).elim
      refine ⟨hb, ?_⟩
      rcases lt_or_gt_of_ne (D.xinj.ne hac.ne) with hc | hc
      · exact hc
      have he : D.height a b (D.x c) = D.height a c (D.x c) := by simp [Drawing.height, hs]
      obtain ⟨z, hz, _, ez⟩ := D.height_eq_imp_shared hab.symm hac.symm hb hc
        (.inl (D.xinj.ne_iff.mp h.ne)) h.le hc.le le_rfl hc.le
        (by rw [D.height_symm hab.ne.symm, D.height_symm hac.ne.symm, he])
      rcases hz with rfl | rfl
      · exact (h.ne ez).elim
      exact (hc.ne ez.symm).elim
    exact .inl hs
  rcases lt_or_gt_of_ne (D.xinj.ne hab.ne) with hb | hb
  · have hc := hb.trans h
    have he : D.y b < D.height a c (D.x b) ↔ D.slope a b < D.slope a c := by
      rw [← D.height_lt_iff_slope hb, D.height_right hab.ne]
    rcases lt_or_gt_of_ne (hn.resolve_right fun h' ↦ hb.not_gt h'.1) with hs | hs <;>
      simp [angle, cmp, Prod.Lex.toLex_lt_toLex, flux, rayEdge, tick, hb.le, hc.le,
        hb.not_ge, hc.not_ge, h.le, h.not_ge, he, hs, hs.not_gt, hs.ne, hs.ne']
  rcases lt_or_gt_of_ne (D.xinj.ne hac.ne) with hc | hc
  · simp [angle, cmp, Prod.Lex.toLex_lt_toLex, flux, rayEdge, tick, hb.le, hc.le,
      hb.not_ge, hc.not_ge, h.le, h.not_ge]
  have he : D.y c < D.height a b (D.x c) ↔ D.slope a b < D.slope a c := by
    conv => lhs; lhs; rw [← D.height_right hac.ne]
    simp only [Drawing.height, add_lt_add_iff_left]
    rw [← neg_lt_neg_iff, ← neg_mul, ← neg_mul, neg_sub,
      mul_lt_mul_iff_right₀ (sub_pos.mpr hc)]
  rcases lt_or_gt_of_ne (hn.resolve_right fun h' ↦ hc.not_gt h'.2) with hs | hs <;>
    simp [angle, cmp, Prod.Lex.toLex_lt_toLex, flux, rayEdge, tick, hb.le, hc.le,
      hb.not_ge, hc.not_ge, h.le, h.not_ge, he, hs, hs.not_gt, hs.ne, hs.ne']

private lemma turn {a b c : V} (hab : G.Adj a b) (hac : G.Adj a c) (h : b ≠ c) :
    angle D a b ≠ angle D a c ∧
    flux D a b c - flux D a b a - flux D a c b + flux D a c a =
      cmp (angle D a b) (angle D a c) := by
  rcases lt_or_gt_of_ne (D.xinj.ne h) with h' | h'
  · exact turnAux D hab hac h'
  obtain ⟨hne, he⟩ := turnAux D hac hab h'
  refine ⟨hne.symm, ?_⟩
  unfold cmp at *
  rcases lt_or_gt_of_ne hne with ho | ho <;> simp only [ho, ho.not_gt, ↓reduceIte] at * <;> omega

private abbrev Key := ℤ ×ₗ ℤ ×ₗ ℝ

private noncomputable def startKey (a b : V) : Key := toLex (0, angle D a b)

private noncomputable def nextKey (u a b : V) : Key :=
  toLex (-cmp (angle D a u) (angle D a b), angle D a b)

private lemma cyclic {α : Type} [LinearOrder α] {a b c : α} :
    cmp (toLex (-cmp a b, b)) (toLex (-cmp a c, c)) =
      cmp b c + cmp a b - cmp a c := by
  unfold cmp
  simp only [Prod.Lex.toLex_lt_toLex]
  split_ifs <;> grind

-- S contains the vertices still to be placed. Order edges entering S first by
-- the horizontal position of their placed endpoint, then by the local angle key.
private def Cross (G : SimpleGraph V) (S : Finset V) (a b : V) : Prop :=
  a ∉ S ∧ b ∈ S ∧ G.Adj a b

private def key (X : V → ℚ) (K : V → V → Key) (a b : V) : ℚ ×ₗ Key :=
  toLex (X a, K a b)

-- F a b records the accumulated flux along a path ending with the edge a b.
-- Comparing two paths gives the edge order. The extension law describes the change
-- along an edge inside S, with a common correction C for the starting point.
open scoped Classical in
private structure Boundary (S : Finset V) (X : V → ℚ) (K : V → V → Key)
    (F : V → V → V → ℤ) (C : V → V → ℤ) : Prop where
  unique : ∀ a b c, Cross G S a b → Cross G S a c → b ≠ c → K a b ≠ K a c
  order : ∀ a b c d, Cross G S a b → Cross G S c d → b ≠ d →
    key X K a b < key X K c d → F a b d - F c d b = 1
  ext : ∀ a b c d, Cross G S a b → c ∈ S → d ∈ S → G.Adj c d → b ≠ d →
    F a b d - F a b c = flux D c d b + C c d -
      (if b = c then cmp (angle D c a) (angle D c d) else 0)

variable {D} {S : Finset V} {X : V → ℚ} {K : V → V → Key}
    {F : V → V → V → ℤ} {C : V → V → ℤ} {k : ℚ}

private lemma byX {a b c d : V} (h : X a < X c) : key X K a b < key X K c d :=
  Prod.Lex.toLex_lt_toLex.mpr (.inl h)

private lemma leX {a b c d : V} (h : key X K a b ≤ key X K c d) : X a ≤ X c :=
  le_of_not_gt fun e ↦ h.not_gt (byX e)

-- Alternating targets t,u,t,u in the boundary order would force incompatible
-- differences for the four path fluxes.
private lemma Boundary.avoid (H : Boundary D S X K F C)
    {a b c d t u : V} (ha : Cross G S a t) (hb : Cross G S b u)
    (hc : Cross G S c t) (hd : Cross G S d u) (hne : t ≠ u)
    (h₁ : key X K a t < key X K b u) (h₂ : key X K b u < key X K c t)
    (h₃ : key X K c t < key X K d u) : False := by
  have := H.order _ _ _ _ ha hb hne h₁
  have := H.order _ _ _ _ hb hc hne.symm h₂
  have := H.order _ _ _ _ hc hd hne h₃
  have := H.order _ _ _ _ ha hd hne (h₁.trans (h₂.trans h₃))
  omega

private def Distinct (S : Finset V) (X : V → ℚ) : Prop :=
  ∀ ⦃a b⦄, a ∉ S → b ∉ S → X a = X b → a = b

private lemma Boundary.diff (H : Boundary D S X K F C) (hx : Distinct S X)
    {a b t u : V} (ha : Cross G S a t) (hb : Cross G S b u) (hne : t ≠ u) :
    key X K a t ≠ key X K b u := by
  intro e
  have := hx ha.1 hb.1 (le_antisymm (leX e.le) (leX e.ge))
  subst b
  exact H.unique _ _ _ ha hb hne (congrArg (fun z : ℚ ×ₗ Key ↦ (ofLex z).2) e)

-- Inserting v immediately to the left of k is possible if its incoming edges
-- form one block between all other edges on the left and all those on the right.
private def Ready (G : SimpleGraph V) (S : Finset V) (X : V → ℚ)
    (K : V → V → Key) (k : ℚ) (v : V) : Prop :=
  ∀ ⦃a b t⦄, Cross G S a v → Cross G S b t → t ≠ v →
    (X b < k → key X K b t < key X K a v) ∧ (k ≤ X b → key X K a v < key X K b t)

-- On the right of the cut, edges with a common target occur consecutively.
-- The link condition tracks which targets are also reachable from the left.
private structure Closed (G : SimpleGraph V) (S : Finset V) (X : V → ℚ)
    (K : V → V → Key) (k : ℚ) : Prop where
  block : ∀ ⦃a b c t u⦄, Cross G S a t → Cross G S b u → Cross G S c t → k ≤ X a →
    t ≠ u → key X K a t < key X K b u → key X K b u < key X K c t → False
  link : ∀ ⦃a b t u⦄, Cross G S a t → Cross G S b u → k ≤ X a → X a < X b →
    Cross G S b t ∨ ∃ c w, Cross G S c w ∧ Cross G S b w ∧ X c < k

variable [Finite V]

-- Try the first target on the right. If another edge separates its occurrences,
-- either the last target on the left is ready, or we can move the cut left.
-- In the latter case there are strictly fewer vertices to the left of the cut.
private lemma chooseEdge (H : Boundary D S X K F C) (hx : Distinct S X)
    (hs : ∃ a v, Cross G S a v) (A : Closed G S X K k) :
    ∃ l ≤ k, Closed G S X K l ∧ ∃ i v, Cross G S i v ∧ Ready G S X K l v := by
  classical
  let instLocalAuto1 := Fintype.ofFinite V
  let O (r : ℚ) := univ.filter fun a ↦ X a < r
  suffices aux : ∀ n : ℕ, ∀ r, (O r).card ≤ n → Closed G S X K r →
      ∃ l ≤ r, Closed G S X K l ∧ ∃ i v, Cross G S i v ∧ Ready G S X K l v from
    aux _ k le_rfl A
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
  intro r hn B
  have close {a} (ha : X a < r) (h : Closed G S X K (X a)) :
      ∃ l ≤ r, Closed G S X K l ∧ ∃ i v, Cross G S i v ∧ Ready G S X K l v := by
    have sub : O (X a) ⊂ O r := by
      refine ⟨fun z hz ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hz).2.trans ha⟩, ?_⟩
      exact fun e ↦ lt_irrefl _ (mem_filter.mp (e (mem_filter.mpr ⟨mem_univ a, ha⟩))).2
    obtain ⟨l, hl, h'⟩ := ih _ (lt_of_lt_of_le (card_lt_card sub) hn) _ le_rfl h
    exact ⟨l, hl.trans ha.le, h'⟩
  let L := univ.filter fun p : V × V ↦ Cross G S p.1 p.2 ∧ X p.1 < r
  let R := univ.filter fun p : V × V ↦ Cross G S p.1 p.2 ∧ r ≤ X p.1
  have left (a t) (ha : Cross G S a t) (h : X a < r) :
      (a, t) ∈ L := mem_filter.mpr ⟨mem_univ _, ha, h⟩
  have right (a t) (ha : Cross G S a t) (h : r ≤ X a) :
      (a, t) ∈ R := mem_filter.mpr ⟨mem_univ _, ha, h⟩
  rcases R.eq_empty_or_nonempty with hR | hR
  · have small {a t} (ha : Cross G S a t) : X a < r := by
      by_contra! h
      exact notMem_empty _ (hR ▸ right a t ha h)
    rcases L.eq_empty_or_nonempty with hL | hL
    · obtain ⟨a, v, hv⟩ := hs
      exact (notMem_empty _ (hL ▸ left a v hv (small hv))).elim
    obtain ⟨⟨a, t⟩, ha, hm⟩ := L.exists_max_image (fun p ↦ X p.1) hL
    obtain ⟨ha, hr⟩ := (mem_filter.mp ha).2
    have eq {b u} (hb : Cross G S b u) (h : X a ≤ X b) : a = b :=
      hx ha.1 hb.1 (le_antisymm h (hm _ (left b u hb (small hb))))
    apply close (a := a) hr
    constructor
    · intro b c d v u hb hc hd h _ h₁ h₂
      have e := eq hb h
      have e' := eq hd (h.trans (leX (h₁.trans h₂).le))
      exact (h₁.trans h₂).ne (by rw [← e, ← e'])
    · intro b c v u hb hc h h'
      exact ((h.trans_lt h').ne (congrArg X (eq hc (h.trans h'.le)))).elim
  obtain ⟨⟨b, u⟩, hb, hm⟩ := R.exists_min_image (fun p ↦ key X K p.1 p.2) hR
  obtain ⟨hb, hr⟩ := (mem_filter.mp hb).2
  change Cross G S b u at hb
  change r ≤ X b at hr
  have first {c w} (hc : Cross G S c w) (h : r ≤ X c) :
      key X K b u ≤ key X K c w := hm _ (right c w hc h)
  have earlier {a c w} (ha : Cross G S a u) (hc : Cross G S c w)
      (h : r ≤ X c) (hw : w ≠ u) : key X K a u < key X K c w := by
    rcases lt_or_gt_of_ne (H.diff hx ha hc hw.symm) with e | e
    · exact e
    exact (B.block hb hc ha hr hw.symm
      (lt_of_le_of_ne (first hc h) (H.diff hx hb hc hw.symm)) e).elim
  by_cases good : Ready G S X K r u
  · exact ⟨r, le_rfl, B, b, u, hb, good⟩
  unfold Ready at good
  push Not at good
  obtain ⟨p, q, z, hp, hq, hz, bad⟩ := good
  have hqr : X q < r := by
    by_contra! e
    have h := bad fun h ↦ (e.not_gt h).elim
    exact (earlier hp hq e hz).not_ge h.2
  have pq : key X K p u < key X K q z := by
    refine lt_of_le_of_ne (le_of_not_gt fun e ↦ ?_) (H.diff hx hp hq hz.symm)
    exact hqr.not_ge (bad fun _ ↦ e).1
  obtain ⟨⟨a, t⟩, ha, hmax⟩ := L.exists_max_image (fun p ↦ key X K p.1 p.2)
    ⟨_, left q z hq hqr⟩
  obtain ⟨ha, ar⟩ := (mem_filter.mp ha).2
  change Cross G S a t at ha
  change X a < r at ar
  have last {c w} (hc : Cross G S c w) (h : X c < r) :
      key X K c w ≤ key X K a t := hmax _ (left c w hc h)
  have pa := pq.trans_le (last hq hqr)
  by_cases au : Cross G S a u ∧ key X K a u < key X K a t
  · have tu : t ≠ u := by rintro rfl; exact au.2.ne rfl
    have only {c} (hc : Cross G S c t) : c = a := by
      rcases lt_trichotomy (X c) (X a) with e | e | e
      · exact (H.avoid hc au.1 ha hb tu (byX e) au.2 (byX (ar.trans_le hr))).elim
      · exact hx hc.1 ha.1 e
      have cr : r ≤ X c := le_of_not_gt fun h ↦ e.not_ge (leX (last hc h))
      exact (H.avoid au.1 ha hb hc tu.symm au.2 (byX (ar.trans_le hr))
        (earlier hb hc cr tu)).elim
    refine ⟨r, le_rfl, B, a, t, ha, ?_⟩
    intro c d w hc hd hw
    obtain rfl := only hc
    exact ⟨fun h ↦ lt_of_le_of_ne (last hd h) (H.diff hx hd ha hw),
      fun h ↦ byX (ar.trans_le h)⟩
  have pe : X p < X a := by
    refine lt_of_le_of_ne (leX pa.le) fun e ↦ ?_
    obtain rfl := hx hp.1 ha.1 e
    exact au ⟨hp, pa⟩
  have across {c d w} (hc : Cross G S c w) (hd : Cross G S d w) (e : X a ≤ X c)
      (e' : X c < r) (f : r ≤ X d) : w = u := by
    by_contra ne
    exact H.avoid hp hc hb hd (Ne.symm ne) (byX (pe.trans_le e)) (byX (e'.trans_le hr))
      (earlier hb hd f ne)
  have far {c w} (hc : Cross G S c w) (h' : X a < X c) :
      r ≤ X c := le_of_not_gt fun e ↦ h'.not_ge (leX (last hc e))
  apply close ar
  constructor
  · intro c d e w v hc hd he h ne h₁ h₂
    by_cases cr : r ≤ X c
    · exact B.block hc hd he cr ne h₁ h₂
    have ce : X c < X e := by
      refine lt_of_le_of_ne (leX (h₁.trans h₂).le) fun eq ↦ ?_
      obtain rfl := hx hc.1 he.1 eq
      exact (h₁.trans h₂).ne rfl
    have er := far he (h.trans_lt ce)
    obtain rfl := across hc he h (not_le.mp cr) er
    by_cases dr : r ≤ X d
    · exact h₂.asymm (earlier he hd dr ne.symm)
    have eq := hx hc.1 ha.1 (le_antisymm (leX (last hc (not_le.mp cr))) h)
    subst c
    exact au ⟨hc, h₁.trans_le (last hd (not_le.mp dr))⟩
  · intro c d w v hc hd h h'
    have dr := far hd (h.trans_lt h')
    right
    have via (hu : Cross G S d u) :
        ∃ c w, Cross G S c w ∧ Cross G S d w ∧ X c < X a := ⟨p, u, hp, hu, pe⟩
    rcases (leX (first hd dr)).eq_or_lt with e | e
    · obtain rfl := hx hb.1 hd.1 e
      exact via hb
    rcases B.link hb hd hr e with hu | ⟨i, j, hi, hj, hir⟩
    · exact via hu
    rcases lt_or_ge (X i) (X a) with ia | ia
    · exact ⟨i, j, hi, hj, ia⟩
    obtain rfl := across hi hj ia hir dr
    exact via hj

omit [Finite V] in
open scoped Classical in
private lemma inc {v b c d : V} (h : G.Adj v b) (g : G.Adj c d)
    (hc : v ≠ c) (hd : v ≠ d) (hb : b ≠ d) :
    flux D v b d - flux D v b c = flux D c d b - flux D c d v -
      (if b = c then cmp (angle D c v) (angle D c d) else 0) := by
  by_cases e : b = c
  · subst b
    rw [ite_eq_left rfl, revFlux D hc, revFlux D hc]
    have := (turn D h.symm g hd).2
    omega
  rw [ite_eq_right e, sub_zero]
  exact fluxSwap D h g hc hd e hb

-- Follow an incoming edge to v and use it as the starting direction for the
-- cyclic order at v. If there is no boundary, start a new path at v instead.
open scoped Classical in
omit [Finite V] in
private lemma extendBoundary {v : V} (hv : v ∈ S) (H : Boundary D S X K F C)
    (hr : Ready G S X K k v) (root : (∃ i, Cross G S i v) ∨ ∀ a b, ¬Cross G S a b)
    (Z : V → ℚ) (keep : ∀ a ∉ S, Z a = X a)
    (left : ∀ a ∉ S, X a < k → Z a < Z v)
    (right : ∀ a ∉ S, k ≤ X a → Z v < Z a) :
    ∃ K' F' C', Boundary D (S.erase v) Z K' F' C' ∧ ∀ a ∉ S, K' a = K a := by
  classical
  have base : ∃ (P J : V → ℤ) (L : V → Key) (M : V → V → ℤ),
      (∀ a b, Cross G S a b → M = C) ∧
      (∀ a b, Cross G S a b → b ≠ v →
        F a b v - P b = if X a < k then 1 else -1) ∧
      (∀ c d, c ∈ S.erase v → d ∈ S.erase v → G.Adj c d →
        P d - P c = flux D c d v + M c d) ∧
      (∀ b ∈ S.erase v, G.Adj v b → P b - P v = flux D v b v + M v b - J b) ∧
      (∀ b d, G.Adj v b → G.Adj v d → b ≠ d → L b ≠ L d ∧
        (L b < L d → cmp (angle D v b) (angle D v d) + J b - J d = 1)) := by
    rcases root with ⟨i, hi⟩ | he
    · refine ⟨F i v, fun b ↦ cmp (angle D v i) (angle D v b), nextKey D i v,
        C, fun _ _ _ ↦ rfl, ?_, ?_, ?_, ?_⟩
      · intro a b h ne
        split
        next e => exact H.order _ _ _ _ h hi ne ((hr hi h ne).1 e)
        next e =>
          have := H.order _ _ _ _ hi h ne.symm ((hr hi h ne).2 (le_of_not_gt e))
          omega
      · intro c d hc hd g
        have e := (mem_erase.mp hc).1.symm
        simpa only [ite_eq_right e, sub_zero] using
          H.ext i v c d hi (mem_of_mem_erase hc) (mem_of_mem_erase hd) g (mem_erase.mp hd).1.symm
      · intro b hb h
        simpa using H.ext i v v b hi hv (mem_of_mem_erase hb) h h.ne
      · intro b d h g ne
        refine ⟨fun e ↦ (turn D h g ne).1 (congrArg (fun z : Key ↦ (ofLex z).2) e), ?_⟩
        intro lt
        rw [← cyclic]
        exact ite_eq_left lt
    · refine ⟨fun _ ↦ 0, fun _ ↦ 0, startKey D v, fun c d ↦ -flux D c d v,
        fun a b h ↦ (he a b h).elim, fun a b h ↦ (he a b h).elim, ?_, ?_, ?_⟩
      · simp
      · simp
      · intro b d h g ne
        refine ⟨fun e ↦ (turn D h g ne).1 (congrArg (fun z : Key ↦ (ofLex z).2) e), ?_⟩
        simp [startKey, Prod.Lex.toLex_lt_toLex, cmp]
  obtain ⟨P, J, L, M, same, old, step, outgoing, comp⟩ := base
  let K' := fun a ↦ if a = v then L else K a
  let F' := fun a ↦ if a = v then (fun b z ↦ P z + flux D v b z + M v b) else F a
  have classify {a b} (h : Cross G (S.erase v) a b) :
      a = v ∨ (Cross G S a b ∧ key Z K' a b = key X K a b ∧ F' a = F a ∧ K' a = K a) := by
    by_cases e : a = v
    · exact .inl e
    have ha : a ∉ S := fun ha ↦ h.1 (mem_erase.mpr ⟨e, ha⟩)
    exact .inr ⟨⟨ha, mem_of_mem_erase h.2.1, h.2.2⟩, by simp [key, keep a ha, K', e],
      ite_eq_right e, ite_eq_right e⟩
  have mix {a b d} (h : Cross G S a b) (ne : b ≠ v) (hd : d ∈ S.erase v)
      (g : G.Adj v d) (bd : b ≠ d) :
      F a b d - F' v d b = if X a < k then 1 else -1 := by
    have he := H.ext a b v d h hv (mem_of_mem_erase hd) g bd
    rw [ite_eq_right ne] at he
    simp only [F', ite_eq_left rfl, same _ _ h]
    rw [← old _ _ h ne]
    omega
  refine ⟨K', F', M, ⟨?_, ?_, ?_⟩, fun a ha ↦ ite_eq_right (show a ≠ v by grind)⟩
  · intro a b d h g ne
    rcases classify h with rfl | ⟨h', _, _, e⟩
    · simpa only [K', ite_eq_left rfl] using (comp b d h.2.2 g.2.2 ne).1
    rcases classify g with rfl | ⟨g', _⟩
    · exact (h'.1 hv).elim
    rw [e]
    exact H.unique _ _ _ h' g' ne
  · intro a b c d h g ne lt
    rcases classify h with rfl | ⟨h', ek, ef, _⟩ <;>
      rcases classify g with rfl | ⟨g', el, eg, _⟩
    · have lt' : L b < L d := by simpa [key, K', Prod.Lex.toLex_lt_toLex] using lt
      have := (comp b d h.2.2 g.2.2 ne).2 lt'
      have := outgoing b h.2.1 h.2.2
      have := outgoing d g.2.1 g.2.2
      have := (turn D h.2.2 g.2.2 ne).2
      simp only [F', ite_eq_left rfl]
      omega
    · have e : ¬X c < k := fun e ↦ lt.asymm (byX (left c g'.1 e))
      rw [eg]
      have he := mix g' (mem_erase.mp g.2.1).1 h.2.1 h.2.2 ne.symm
      rw [ite_eq_right e] at he
      omega
    · have e : X a < k := lt_of_not_ge fun e ↦ lt.asymm (byX (right a h'.1 e))
      rw [ef, mix h' (mem_erase.mp h.2.1).1 g.2.1 g.2.2 ne, ite_eq_left e]
    · rw [ek, el] at lt
      rw [ef, eg]
      exact H.order _ _ _ _ h' g' ne lt
  · intro a b c d h hc hd g ne
    rcases classify h with rfl | ⟨h', _, ef, _⟩
    · have := step c d hc hd g
      have := inc (D := D) h.2.2 g (mem_erase.mp hc).1.symm (mem_erase.mp hd).1.symm ne
      simp only [F', ite_eq_left rfl]
      omega
    rw [ef, same _ _ h']
    exact H.ext _ _ _ _ h' (mem_of_mem_erase hc) (mem_of_mem_erase hd) g ne

open scoped Classical in
omit [Finite V] in
private lemma extendClosed {v : V} (hv : v ∈ S) (B : Closed G S X K k)
    (hr : Ready G S X K k v) {Z : V → ℚ} {L : V → V → Key}
    (keep : ∀ a ∉ S, Z a = X a) (keepK : ∀ a ∉ S, L a = K a) (small : Z v < k) :
    Closed G (S.erase v) Z L k := by
  classical
  have old {a b} (h : Cross G (S.erase v) a b) (ha : k ≤ Z a) :
      Cross G S a b ∧ k ≤ X a ∧ key Z L a b = key X K a b := by
    have ne : a ≠ v := fun e ↦ small.not_ge (e ▸ ha)
    have e : a ∉ S := fun g ↦ h.1 (mem_erase.mpr ⟨ne, g⟩)
    exact ⟨⟨e, mem_of_mem_erase h.2.1, h.2.2⟩, (keep a e) ▸ ha,
      by simp [key, keep a e, keepK a e]⟩
  have new {a b} (h : Cross G S a b) (hb : b ≠ v) : Cross G (S.erase v) a b :=
    ⟨fun e ↦ h.1 (mem_of_mem_erase e), mem_erase.mpr ⟨hb, h.2.1⟩, h.2.2⟩
  constructor
  · intro a b c t u ha hb hc h ne h₁ h₂
    obtain ⟨ha', h', ea⟩ := old ha h
    obtain ⟨hb', _, eb⟩ := old hb (h.trans (leX h₁.le))
    obtain ⟨hc', _, ec⟩ := old hc (h.trans (leX (h₁.trans h₂).le))
    rw [ea, eb] at h₁
    rw [eb, ec] at h₂
    exact B.block ha' hb' hc' h' ne h₁ h₂
  · intro a b t u ha hb h h'
    obtain ⟨ha', h₀, _⟩ := old ha h
    obtain ⟨hb', _, _⟩ := old hb (h.trans h'.le)
    rw [keep a ha'.1, keep b hb'.1] at h'
    have ne := (mem_erase.mp ha.2.1).1
    rcases B.link ha' hb' h₀ h' with e | ⟨c, w, hc, hw, lt⟩
    · exact .inl (new e ne)
    have wv : w ≠ v := by
      rintro rfl
      exact ((hr hw ha' ne).2 h₀).asymm (byX h')
    exact .inr ⟨c, w, new hc wv, new hw wv, by rwa [keep c hc.1]⟩

private lemma between (X : V → ℚ) (l : ℚ) :
    ∃ x < l, ∀ a, X a < l → X a < x := by
  classical
  let instLocalAuto2 := Fintype.ofFinite V
  let A := univ.filter fun a ↦ X a < l
  rcases A.eq_empty_or_nonempty with h | h
  · obtain ⟨x, hx⟩ := exists_lt l
    refine ⟨x, hx, fun a ha ↦ ?_⟩
    have ha' : a ∈ A := mem_filter.mpr ⟨mem_univ _, ha⟩
    simp [h] at ha'
  obtain ⟨a, ha, hm⟩ := A.exists_max_image X h
  obtain ⟨x, h₁, h₂⟩ := exists_between (mem_filter.mp ha).2
  exact ⟨x, h₂, fun b hb ↦ (hm b (mem_filter.mpr ⟨mem_univ _, hb⟩)).trans_lt h₁⟩

-- Insert one vertex at a time, keeping the cut nonincreasing. Every vertex to
-- the right of the cut stays to the right of all subsequent insertions.
private lemma sweep (H : Boundary D S X K F C) (hx : Distinct S X) (B : Closed G S X K k) :
    ∃ (U : V → ℚ) (Y : V → ℕ), Function.Injective U ∧
      (∀ a ∉ S, U a = X a ∧ Y a = 0) ∧ (∀ a ∈ S, 0 < Y a ∧ U a < k) ∧
      (∀ a ∈ S, ∀ b ∈ S, Y a = Y b → a = b) ∧
      (∀ a b c, Y a < Y b → Y b < Y c → U b < U a → U c < U a) ∧
      ∀ a b c d, G.Adj a b → G.Adj c d → Y a < Y b → Y b < Y d → Y c < Y b →
        ¬(U a < U c ∧ U c < U b ∨ U b < U c ∧ U c < U a) := by
  classical
  induction S using Finset.strongInductionOn generalizing X K F C k with
  | _ S ih =>
  rcases S.eq_empty_or_nonempty with h | h
  · subst S
    exact ⟨X, fun _ ↦ 0, fun _ _ ↦ hx (by simp) (by simp), by simp⟩
  have sel : ∃ l ≤ k, Closed G S X K l ∧ ∃ v ∈ S, Ready G S X K l v ∧
      ((∃ i, Cross G S i v) ∨ ∀ a b, ¬Cross G S a b) := by
    by_cases hs : ∃ a v, Cross G S a v
    · obtain ⟨l, hl, A, i, v, hi, r⟩ := chooseEdge H hx hs B
      exact ⟨l, hl, A, v, hi.2.1, r, .inl ⟨i, hi⟩⟩
    push Not at hs
    obtain ⟨v, hv⟩ := h
    exact ⟨k, le_rfl, B, v, hv, fun a _ _ ha ↦ (hs a _ ha).elim, .inr hs⟩
  obtain ⟨l, hl, A, v, hv, r, root⟩ := sel
  obtain ⟨x, xl, tx⟩ := between X l
  let Z := fun a ↦ if a = v then x else X a
  have keep (a) (h : a ∉ S) : Z a = X a := ite_eq_right (show a ≠ v by grind)
  have zv : Z v = x := ite_eq_left rfl
  have left (a) (h : a ∉ S) (e : X a < l) : Z a < Z v := by
    rw [keep a h, zv]
    exact tx a e
  have right (a) (h : a ∉ S) (e : l ≤ X a) : Z v < Z a := by
    rw [keep a h, zv]
    exact xl.trans_le e
  have dn (a) (h : a ∉ S) : Z a ≠ Z v :=
    (lt_or_ge (X a) l).elim (fun e ↦ (left a h e).ne) (fun e ↦ (right a h e).ne')
  have zn : Distinct (S.erase v) Z := by
    intro a b ha hb e
    simp only [mem_erase, not_and] at ha hb
    by_cases av : a = v
    · subst a
      exact Classical.byContradiction fun g ↦ dn b (hb (Ne.symm g)) e.symm
    by_cases bv : b = v
    · subst b
      exact (dn a (ha av) e).elim
    rw [keep a (ha av), keep b (hb bv)] at e
    exact hx (ha av) (hb bv) e
  obtain ⟨L, F', M, H', kl⟩ := extendBoundary hv H r root Z keep left right
  have A' := extendClosed hv A r keep kl (zv.trans_lt xl)
  obtain ⟨U, T, inj, old, rest, ti, nest, clear⟩ :=
    ih _ (erase_ssubset hv) H' zn A'
  let Y := fun a ↦ if a ∈ S then T a + 1 else 0
  have past {a} (ha : a ∉ S) : U a = X a ∧ Y a = 0 ∧ T a = 0 := by
    obtain ⟨e, f⟩ := old a (fun g ↦ ha (mem_of_mem_erase g))
    exact ⟨e.trans (keep a ha), ite_eq_right ha, f⟩
  obtain ⟨uv, tv⟩ := old v (notMem_erase v S)
  have yv : Y v = 1 := by simp [Y, hv, tv]
  have later {a} (ha : a ∈ S.erase v) : 1 < Y a ∧ U a < l := by
    have := rest a ha
    rw [show Y a = T a + 1 from ite_eq_left (mem_of_mem_erase ha)]
    exact ⟨by omega, this.2⟩
  have before {a} (ha : Y a < Y v) : a ∉ S := by
    intro g
    rw [yv, show Y a = T a + 1 from ite_eq_left g] at ha
    omega
  have after {a} (ha : Y v < Y a) : a ∈ S.erase v := by
    by_cases g : a ∈ S
    · exact mem_erase.mpr ⟨ne_of_apply_ne Y ha.ne', g⟩
    rw [(past g).2.1] at ha
    omega
  have reduce {a b} (hab : Y a < Y b) (ne : b ≠ v) : T a < T b := by
    by_cases g : b ∈ S
    · have := (rest b (mem_erase.mpr ⟨ne, g⟩)).1
      by_cases e : a ∈ S
      · simpa [Y, e, g] using hab
      rwa [(past e).2.2]
    rw [(past g).2.1] at hab
    omega
  refine ⟨U, Y, inj, fun a ha ↦ ⟨(past ha).1, (past ha).2.1⟩, ?_, ?_, ?_, ?_⟩
  · intro a ha
    by_cases e : a = v
    · subst a
      rw [yv, uv, zv]
      exact ⟨by decide, xl.trans_le hl⟩
    obtain ⟨h₁, h₂⟩ := later (mem_erase.mpr ⟨e, ha⟩)
    exact ⟨by omega, h₂.trans_le hl⟩
  · intro a ha b hb e
    by_cases av : a = v
    · subst a
      by_contra ne
      have := (later (mem_erase.mpr ⟨Ne.symm ne, hb⟩)).1
      omega
    have := (later (mem_erase.mpr ⟨av, ha⟩)).1
    by_cases bv : b = v
    · subst b; omega
    exact ti a (mem_erase.mpr ⟨av, ha⟩) b (mem_erase.mpr ⟨bv, hb⟩)
      (by simpa [Y, ha, hb] using e)
  · intro a b c ab bc ba
    by_cases e : b = v
    · subst b
      have ha := before ab
      rw [uv, zv, (past ha).1] at ba
      rw [(past ha).1]
      exact (later (after bc)).2.trans_le (le_of_not_gt fun g ↦ ba.asymm (tx a g))
    have bv : Y v < Y b := by
      have := reduce ab e
      by_cases g : b ∈ S
      · rw [yv]; exact (later (mem_erase.mpr ⟨e, g⟩)).1
      have := (past g).2.2
      omega
    exact nest a b c (reduce ab e) (reduce bc (ne_of_apply_ne Y (bv.trans bc).ne')) ba
  · intro a b c d hab hcd ab bd cb
    by_cases e : b = v
    · subst b
      have ha := before ab
      have hc := before cb
      obtain ⟨ne, hd⟩ := mem_erase.mp (after bd)
      obtain ⟨lo, hi⟩ := r (a := a) (b := c) ⟨ha, hv, hab⟩ ⟨hc, hd, hcd⟩ ne
      rw [(past ha).1, (past hc).1, uv, zv]
      rintro (⟨e, e'⟩ | ⟨e', e⟩)
      · exact e.not_ge (leX (lo (e'.trans xl)).le)
      exact e.not_ge (leX (hi (le_of_not_gt fun g ↦ e'.asymm (tx c g))).le)
    have dv : d ≠ v := by
      rintro rfl
      have := (past (before bd)).2.1
      omega
    exact clear a b c d hab hcd (reduce ab e) (reduce bd dv) (reduce cb e)

omit [Finite V] in
private lemma reflectOrder {α : Type} [LinearOrder α] {f : V → α} {g : V → ℕ}
    (hf : Function.Injective f) (h : ∀ a b, f a < f b → g a < g b) :
    Function.Injective g ∧ ∀ a b, g a < g b → f a < f b := by
  have back (a b) (e : g a < g b) : f a < f b := by
    rcases lt_trichotomy (f a) (f b) with t | t | t
    · exact t
    · exact (e.ne (congrArg g (hf t))).elim
    exact (e.asymm (h b a t)).elim
  refine ⟨fun a b e ↦ hf ?_, back⟩
  exact le_antisymm (le_of_not_gt fun t ↦ (h b a t).ne e.symm)
    (le_of_not_gt fun t ↦ (h a b t).ne e)

-- Rank horizontal positions from right to left to put the nesting condition
-- in the direction required by the interval packing.
private lemma orders (hG : G.IsPlanar) :
    ∃ X Y : V → ℕ, Function.Injective X ∧ Function.Injective Y ∧
      (∀ a b c, Y a < Y b → Y b < Y c → X a < X b → X a < X c) ∧ Clear G X Y := by
  classical
  let instLocalAuto3 := Fintype.ofFinite V
  cases isEmpty_or_nonempty V with
  | inl he =>
    exact ⟨fun _ ↦ 0, fun _ ↦ 0, fun a ↦ isEmptyElim a, fun a ↦ isEmptyElim a,
      fun a ↦ isEmptyElim a, fun a ↦ isEmptyElim a⟩
  | inr hn =>
    obtain ⟨D⟩ := drawing_of_planar hG
    have H : Boundary D univ (fun _ ↦ 0) (startKey D) (fun _ _ _ ↦ 0) (fun _ _ ↦ 0) := by
      constructor <;> simp [Cross]
    have B : Closed G univ (fun _ ↦ 0) (startKey D) 0 := by
      constructor <;> simp [Cross]
    obtain ⟨U, Y, hu, _, _, hy, nest, clear⟩ := sweep H (by simp [Distinct]) B
    let upper := fun a ↦ univ.filter fun b ↦ U a < U b
    let X := fun a ↦ (upper a).card
    have rev (a b) (h : U b < U a) : X a < X b := by
      apply card_lt_card
      refine ⟨fun c hc ↦ mem_filter.mpr ⟨mem_univ _, h.trans (mem_filter.mp hc).2⟩, ?_⟩
      exact fun e ↦ lt_irrefl _ (mem_filter.mp (e (mem_filter.mpr ⟨mem_univ a, h⟩))).2
    have back (a b) (e : X a < X b) : U b < U a := by
      rcases lt_trichotomy (U b) (U a) with t | t | t
      · exact t
      · exact (e.ne (congrArg X (hu t.symm))).elim
      exact (e.asymm (rev b a t)).elim
    refine ⟨X, Y, ?_, fun a b ↦ hy a (mem_univ _) b (mem_univ _), ?_, ?_⟩
    · intro a b e
      exact hu (le_antisymm (le_of_not_gt fun t ↦ (rev a b t).ne e)
        (le_of_not_gt fun t ↦ (rev b a t).ne e.symm))
    · exact fun a b c ab bc e ↦ rev a c (nest a b c ab bc (back a b e))
    intro a b c d hab hcd ab bd cb e
    apply clear a b c d hab hcd ab bd cb
    exact e.elim (fun h ↦ .inr ⟨back c b h.2, back a c h.1⟩)
      (fun h ↦ .inl ⟨back c a h.2, back b c h.1⟩)

private lemma place {n : ℕ} {G : SimpleGraph (Fin n)} (hG : G.IsPlanar)
    (s : ℕ) (hs : 0 < s) (hs' : s ≤ n + 1) :
    ∃ x y : Fin n → ℕ, IsStraightLinePlanarEmbedding G (fun a ↦ plane (10 * n) (x a) (y a)) ∧
      ∀ a, x a < 10 * n ∧ Sparse s (x a) (y a) := by
  obtain ⟨X, Y, hx, hy, nest, clear⟩ := orders hG
  obtain ⟨l, hl, hdiv⟩ := align hs (width s n)
  obtain ⟨x, y, bd, mono⟩ := pack hs X Y hx hy nest univ l (by simpa [add_comm] using
    (fun _ : s ≤ n ↦ hdiv))
  have bound (a) : x a < 10 * n ∧ Sparse s (x a) (y a) := by
    obtain ⟨_, h, sp⟩ := bd a (mem_univ _)
    simp only [card_univ, Fintype.card_fin, width] at h
    exact ⟨by split_ifs at h <;> omega, sp⟩
  obtain ⟨ix, rx⟩ := reflectOrder (g := x) hx fun a b ↦ (mono a (mem_univ _) b (mem_univ _)).1
  obtain ⟨iy, ry⟩ := reflectOrder (g := y) hy fun a b ↦ (mono a (mem_univ _) b (mem_univ _)).2
  refine ⟨x, y, draw ix iy (fun a ↦ (bound a).1.le) ?_, bound⟩
  intro a b c d hab hcd ab bd cb h
  apply clear a b c d hab hcd (ry a b ab) (ry b d bd) (ry c b cb)
  exact h.elim (fun e ↦ .inl ⟨rx a c e.1, rx c b e.2⟩) (fun e ↦ .inr ⟨rx b c e.1, rx c a e.2⟩)

-- Enumerate short intervals by their length and long ones by their midpoint.
-- The number of choices in either case is bounded by a multiple of √n + 1.
private lemma universal (n : ℕ) :
    ∃ P : Finset (ℝ × ℝ), P.card ≤ 240 * n * (n.sqrt + 1) ∧ IsUniversalPointSet P n := by
  classical
  let s := n.sqrt + 1
  have hs : 0 < s := Nat.succ_pos _
  have sq : n < s * s := Nat.lt_succ_sqrt n
  let A := range (10 * n) ×ˢ range (2 * s + 1)
  let B := range (10 * n) ×ˢ range (20 * s)
  let short := fun p : ℕ × ℕ ↦ plane (10 * n) p.1 (p.1 - p.2)
  let long := fun p : ℕ × ℕ ↦ plane (10 * n) p.1 (s * p.2 - (p.1 + 1))
  refine ⟨A.image short ∪ B.image long, ?_, ?_⟩
  · refine (card_union_le _ _).trans ((Nat.add_le_add card_image_le card_image_le).trans ?_)
    simp only [A, B, card_product, card_range]
    change _ ≤ 240 * n * s
    nlinarith [Nat.mul_le_mul_left n hs]
  intro G hG
  obtain ⟨x, y, emb, bd⟩ := place hG s hs (Nat.succ_le_succ (Nat.sqrt_le_self n))
  refine ⟨_, emb, fun a ↦ mem_union.mpr ?_⟩
  obtain ⟨h, lt, e | ⟨j, e⟩⟩ := bd a
  · left
    refine mem_image.mpr ⟨(x a, x a - y a), mem_product.mpr
      ⟨mem_range.mpr h, mem_range.mpr (by dsimp; omega)⟩, ?_⟩
    simp only [short, Nat.sub_sub_self lt.le]
  right
  have hj : j < 20 * s := by
    by_contra! g
    have le := Nat.mul_le_mul_left s g
    rw [show s * (20 * s) = 20 * (s * s) by ring] at le
    omega
  refine mem_image.mpr ⟨(x a, j), mem_product.mpr ⟨mem_range.mpr h, mem_range.mpr hj⟩, ?_⟩
  simp only [long, show s * j - (x a + 1) = y a by omega]

open Filter

private lemma subquadratic :
    Tendsto (fun n : ℕ ↦ ((240 * n * (n.sqrt + 1) : ℕ) : ℝ) / (n : ℝ) ^ 2) atTop (nhds 0) := by
  have h : Tendsto (fun n : ℕ ↦ n.sqrt + 1) atTop atTop := by
    refine tendsto_atTop.2 fun k ↦ (eventually_ge_atTop (k * k)).mono fun n hn ↦ ?_
    exact (Nat.le_sqrt.mpr hn).trans (Nat.le_succ _)
  have lim : Tendsto (fun n : ℕ ↦ 960 / ((n.sqrt + 1 : ℕ) : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp h)
  refine squeeze_zero' (.of_forall fun n ↦ by positivity) ?_ lim
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have le : (n.sqrt + 1) ^ 2 ≤ 4 * n := by
    have : 1 ≤ n.sqrt := Nat.le_sqrt.mpr hn
    nlinarith [Nat.sqrt_le n]
  have le' : ((n.sqrt : ℝ) + 1) ^ 2 ≤ 4 * n := by exact_mod_cast le
  push_cast
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left le' hn'.le]

end MathlibExt.GraphTheory.UniversalPointSetsSubquadraticWanted.UPSS

namespace MathlibExt.GraphTheory.UniversalPointSetsSubquadraticWanted

/--
**Planar graphs have subquadratic universal point sets.** There is a function
$f : \mathbb{N} \to \mathbb{N}$ with $f(n)/n^2 \to 0$ as $n \to \infty$ such that for every $n$
some finite set $P$ of at most $f(n)$ points of $\mathbb{R}^2$ is a universal point set for
$n$-vertex planar graphs: every straight-line planar simple graph on the vertex set
$\{0, \dots, n-1\}$ has a crossing-free straight-line embedding with all its vertices in $P$.

Taylor Gordon (Theorem 1 of the cited preprint) constructs universal point sets of size
$n \exp(O(\sqrt{\log n}))$ for $n$-vertex planar graphs, using small superpatterns and the
reduction of Bannister, Cheng, Devanny and Eppstein.

Source: Taylor Gordon, Almost Linear Universal Point Sets for Planar
Graphs, arXiv preprint (2026), arXiv:2609.10916, https://arxiv.org/abs/2609.10916; Michael J.
Bannister, Zhanpeng Cheng, William E. Devanny and David Eppstein, Superpatterns and Universal
Point Sets, arXiv:1308.0403, https://arxiv.org/abs/1308.0403. Moved from
`OpenConjectures/GraphTheory/UniversalPointSetsSubquadratic`.
-/
public theorem ExistsSubquadraticUniversalPointSet_holds : UPSS.ExistsSubquadraticUniversalPointSet
    := by
  exact ⟨fun n ↦ 240 * n * (n.sqrt + 1), UPSS.subquadratic, UPSS.universal⟩

end MathlibExt.GraphTheory.UniversalPointSetsSubquadraticWanted
