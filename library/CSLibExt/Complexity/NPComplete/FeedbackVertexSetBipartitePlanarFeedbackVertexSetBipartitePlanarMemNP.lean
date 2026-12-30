/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Combinatorics.SimpleGraph.Planarity
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import CSLibExt.Complexity.NPComplete.FeedbackVertexSetBipartiteDefs
public import CSLibExt.Complexity.NPComplete.FeedbackVertexSetBipartitePlanarDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.FeedbackVertexSetBipartite
import CSLibExt.Complexity.NPComplete.GeodeticSetMemNP
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Data.Finset.Max
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathlibExt.Combinatorics.Graph.FiveColorDrawing

/-!
# Planar bipartite feedback vertex set belongs to NP

The theorem `feedbackVertexSetBipartitePlanar_mem_NP` proves membership in NP for
`feedbackVertexSetBipartitePlanarDec`. Its verifier combines the bipartite feedback vertex set
verifier with a table of three ranks per edge endpoint. A boundary elimination argument
constructs the ranks from a planar drawing. Projecting exponential coordinates back to the
plane proves that every accepted table certifies planarity (an elementary rank-certificate
construction rather than the linear-time planarity test of Hopcroft and Tarjan).

Source: M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), problem [GT7] FEEDBACK VERTEX SET
(not read; unverified); A. Takaoka, S. Tayu and S. Ueno, "On minimum feedback vertex sets in
bipartite graphs and degree-constraint graphs", IEICE Transactions on Information and Systems
E96-D(11) (2013), 2327-2332, doi:10.1587/transinf.E96.D.2327, Theorem 2 (not read; unverified)
(conference version: ICNC 2012, 429-434, doi:10.1109/ICNC.2012.81 (not read; unverified)).
-/

namespace MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetBipartitePlanar

@[expose] public section

open MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSet

end

open MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSet
open MetaMathlibExt FiveColor BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding

/-! ## From a drawing to three ranks

Maintain an ordered boundary of the remaining graph. The matrix of ray counts records the
boundary order and how it changes when a vertex is removed. Reciprocity for disjoint edges
rules out interleaved boundary chords. A shortest chord then supplies a vertex whose removal
exposes a single block of new neighbors.

Reinsert vertices in reverse order. The first two ranks run in opposite directions along
the boundary. The third rank of a reinserted vertex exceeds all previous third ranks.
-/

section Geometry

variable {V : Type} {G : SimpleGraph V} (D : Drawing G)

-- Center the signed ray count so that differences across disjoint edges are symmetric.
private noncomputable def W (a b c : V) : ℤ :=
  2 * rayEdge D a b ((Drawing.x D) c) ((Drawing.y D) c) - tick ((Drawing.x D) a ≤ (Drawing.x D) c) +
    tick ((Drawing.x D) b ≤ (Drawing.x D) c) - tick ((Drawing.x D) a < (Drawing.x D) b)

private theorem reverseW {a b : V} (h : a ≠ b) (c : V) :
    W D a b c + W D b a c = -1 := by
  unfold W
  rw [rayEdge_rev D h]
  rcases lt_or_gt_of_ne (D.xinj.ne h) with e | e <;>
    simp only [tick, e, not_lt_of_ge e.le, ite_true, ite_false] <;> ring

private theorem reciprocityRight {a b c d : V} (hab : G.Adj a b) (hcd : G.Adj c d)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (h : (Drawing.x D) c < (Drawing.x D) d) :
    W D a b d - W D a b c = W D c d b - W D c d a := by
  have sep : ∀ z, (Drawing.x D) c ≤ z → z ≤ (Drawing.x D) d → Span D a b z →
      D.height c d z ≠ D.height a b z := by
    intro z hz hz' hs he
    have hd : ({c, d} : Set V) ≠ {a, b} := by
      intro eq
      have : c ∈ ({a, b} : Set V) := by rw [← eq]; simp
      simp [Ne.symm hac, Ne.symm hbc] at this
    obtain ⟨v, hv, hv', -⟩ := shared_of_equal D hcd hab hd
      (by simpa [Span, min_eq_left h.le, max_eq_right h.le] using And.intro hz hz') hs he
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv hv'
    grind
  have aux (z : V) (hz : Span D a b ((Drawing.x D) z))
      (he : D.height a b ((Drawing.x D) z) = (Drawing.y D) z)
      (hc : z ≠ c) (hd : z ≠ d) :
      cut D c d ((Drawing.x D) c) ((Drawing.x D) d) z +
        rayEdge D c d ((Drawing.x D) z) ((Drawing.y D) z) =
        tick ((Drawing.x D) c ≤ (Drawing.x D) z) - tick ((Drawing.x D) d ≤ (Drawing.x D) z) := by
    rcases lt_or_gt_of_ne (D.xinj.ne hc) with l | l
    · simp [cut, rayEdge, tick, l.not_ge, (l.trans h).not_ge, l.asymm]
    rcases lt_or_gt_of_ne (D.xinj.ne hd) with r | r
    · have hn := sep _ l.le r.le hz
      rw [he] at hn
      rcases lt_or_gt_of_ne hn with e | e <;>
        simp [cut, rayEdge, tick, l, l.le, r.le, r.not_ge, e, e.asymm]
    · simp [cut, rayEdge, tick, l.le, r.le, r.not_ge]
  have ha := aux a ⟨min_le_left _ _, le_max_left _ _⟩ (D.height_left a b) hac had
  have hb := aux b ⟨min_le_right _ _, le_max_right _ _⟩ (D.height_right hab.ne) hbc hbd
  have e := edge_diff D hab.ne h.le sep
  rw [D.height_left, D.height_right hcd.ne] at e
  have flip (u v : V) (hne : u ≠ v) :
      tick ((Drawing.x D) u ≤ (Drawing.x D) v) + tick ((Drawing.x D) v ≤ (Drawing.x D) u) = 1 := by
    rcases lt_or_gt_of_ne (D.xinj.ne hne) with l | l <;> simp [tick, l.le, l.not_ge]
  unfold W
  linarith only [ha, hb, e, flip a c hac, flip a d had, flip b c hbc, flip b d hbd]

private theorem reciprocity {a b c d : V} (hab : G.Adj a b) (hcd : G.Adj c d)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    W D a b d - W D a b c = W D c d b - W D c d a := by
  rcases lt_or_gt_of_ne (D.xinj.ne hcd.ne) with h | h
  · exact reciprocityRight D hab hcd hac had hbc hbd h
  · have := reciprocityRight D hab hcd.symm had hac hbd hbc h
    linarith only [this, reverseW D hcd.ne a, reverseW D hcd.ne b]

private def Step (z : ℤ) : Prop := z = 1 ∨ z = -1

-- At a common origin the skew difference compares directions, cut at the vertical.
private noncomputable def angle (a b : V) : ℕ ×ₗ ℝ :=
  toLex (if (Drawing.x D) a < (Drawing.x D) b then 0 else 1, D.slope a b)

private theorem aroundRight {a b c : V} (hb : G.Adj a b) (hc : G.Adj a c)
    (h : (Drawing.x D) b < (Drawing.x D) c) :
    (angle D a b < angle D a c ∧ W D a b c - W D a c b = -1) ∨
    (angle D a c < angle D a b ∧ W D a b c - W D a c b = 1) := by
  have key :
      ∀ x y : V, ((Drawing.x D) a < (Drawing.x D) x ↔ (Drawing.x D) a < (Drawing.x D) y) →
        D.slope a x < D.slope a y → angle D a x < angle D a y := by
    intro x y eq lt
    unfold angle
    simp only [eq]
    exact Prod.Lex.right _ lt
  have sep (x y : V) (hx : G.Adj a x) (hy : G.Adj a y) (hne : (Drawing.x D) x ≠ (Drawing.x D) y)
      (hs : Span D a y ((Drawing.x D) x)) : (Drawing.y D) x ≠ D.height a y ((Drawing.x D) x) := by
    intro he
    have ne : ({a, x} : Set V) ≠ {a, y} := by
      intro eq
      have : x ∈ ({a, y} : Set V) := by rw [← eq]; simp
      simp [hx.ne.symm, ne_of_apply_ne (Drawing.x D) hne] at this
    obtain ⟨v, _, hv, heq⟩ := shared_of_equal D hx hy ne
      ⟨min_le_right _ _, le_max_right _ _⟩ hs ((D.height_right hx.ne).trans he)
    have ev : v = x := D.xinj heq
    simp [ev, hx.ne.symm, ne_of_apply_ne (Drawing.x D) hne] at hv
  rcases lt_or_gt_of_ne (D.xinj.ne hb.ne) with l | l
  · have r := l.trans h
    have hs := sep b c hb hc h.ne ⟨min_le_of_left_le l.le, le_max_of_le_right h.le⟩
    have ht := D.height_lt_iff_slope (b := b) (c := c) l
    have ht' := D.height_lt_iff_slope (b := c) (c := b) l
    rw [D.height_right hb.ne] at ht ht'
    rcases lt_or_gt_of_ne hs with e | e
    · exact Or.inl ⟨key _ _ (iff_of_true l r) (ht.mp e), by
        simp [W, rayEdge, tick, l, r, l.le, r.le, h.le, h.not_ge, e]⟩
    · exact Or.inr ⟨key _ _ (iff_of_true r l) (ht'.mp e), by
        simp [W, rayEdge, tick, l, r, l.le, r.le, h.le, h.not_ge, e.asymm]⟩
  rcases lt_or_gt_of_ne (D.xinj.ne hc.ne) with r | r
  · right
    constructor
    · simp only [angle, r, l.asymm, ite_true, ite_false]
      exact Prod.Lex.left _ _ (by decide)
    · simp [W, rayEdge, tick, l.asymm, l.not_ge, r, r.le, h.le, h.not_ge]
  · have hs := sep c b hc hb h.ne' ⟨min_le_of_right_le h.le, le_max_of_le_left r.le⟩
    have ht := D.height_right hc.ne
    have neg := sub_neg.mpr r
    rcases lt_or_gt_of_ne hs with e | e
    · left
      refine ⟨key _ _ (iff_of_false l.asymm r.asymm) ?_, ?_⟩
      · by_contra! hbad
        have := mul_le_mul_of_nonpos_left hbad neg.le
        unfold Drawing.height at ht e
        linarith
      · simp [W, rayEdge, tick, l.asymm, r.asymm, l.not_ge, r.not_ge, h.le, h.not_ge, e]
    · right
      refine ⟨key _ _ (iff_of_false r.asymm l.asymm) ?_, ?_⟩
      · by_contra! hbad
        have := mul_le_mul_of_nonpos_left hbad neg.le
        unfold Drawing.height at ht e
        linarith
      · simp [W, rayEdge, tick, l.asymm, r.asymm, l.not_ge, r.not_ge, h.le, h.not_ge, e.asymm]

private theorem around {a b c : V} (hb : G.Adj a b) (hc : G.Adj a c) (h : b ≠ c) :
    (angle D a b < angle D a c ∧ W D a b c - W D a c b = -1) ∨
    (angle D a c < angle D a b ∧ W D a b c - W D a c b = 1) := by
  rcases lt_or_gt_of_ne (D.xinj.ne h) with e | e
  · exact aroundRight D hb hc e
  · rcases aroundRight D hc hb e with ⟨l, z⟩ | ⟨l, z⟩
    · exact Or.inr ⟨l, by omega⟩
    · exact Or.inl ⟨l, by omega⟩

private theorem triangle {a b c d : V} (hb : G.Adj a b) (hc : G.Adj a c)
    (hd : G.Adj a d) (hbc : b ≠ c) (hcd : c ≠ d) (hdb : d ≠ b) :
    Step (W D a b c - W D a c b + (W D a c d - W D a d c) +
      (W D a d b - W D a b d)) := by
  unfold Step
  rcases around D hb hc hbc with ⟨l, e⟩ | ⟨l, e⟩ <;>
    rcases around D hc hd hcd with ⟨m, f⟩ | ⟨m, f⟩ <;>
    rcases around D hd hb hdb with ⟨n, g⟩ | ⟨n, g⟩ <;> first | omega | grind

-- A matrix whose skew differences are unit steps and have unit circulation on
-- triangles records a linear order. Count predecessors to obtain natural ranks.
private def Sorted (B : V → Prop) (F : V → V → ℤ) (k : V → ℕ) : Prop :=
  ∀ a b, B a → B b → a ≠ b →
    (k a < k b ∧ F a b + 1 = F b a) ∨ (k b < k a ∧ F b a + 1 = F a b)

private theorem sortSteps [Finite V] (B : V → Prop) (F : V → V → ℤ)
    (one : ∀ a b, B a → B b → a ≠ b → Step (F a b - F b a))
    (tri : ∀ a b c, B a → B b → B c → a ≠ b → b ≠ c → c ≠ a →
      Step (F a b - F b a + (F b c - F c b) + (F c a - F a c))) :
    ∃ k, Sorted B F k := by
  classical
  let instLocalAuto2 := Fintype.ofFinite V
  let L (a : V) := Finset.univ.filter fun b => B b ∧ F b a < F a b
  have lt (a b : V) (ha : B a) (hb : B b) (h : F a b < F b a) :
      (L a).card < (L b).card := by
    apply Finset.card_lt_card
    constructor
    · intro c hc
      simp only [L, Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
      refine ⟨hc.1, ?_⟩
      have hca : c ≠ a := by rintro rfl; omega
      have hab : a ≠ b := by rintro rfl; omega
      have hbc : b ≠ c := by rintro rfl; omega
      have := tri c a b hc.1 ha hb hca hab hbc
      have := one b c hb hc.1 hbc
      unfold Step at *
      omega
    · intro sub
      have hmem : a ∈ L b := by simp [L, ha, h]
      simpa [L] using sub hmem
  refine ⟨fun a => (L a).card, fun a b ha hb hn => ?_⟩
  rcases one a b ha hb hn with e | e
  · exact Or.inr ⟨lt _ _ hb ha (by omega), by omega⟩
  · exact Or.inl ⟨lt _ _ ha hb (by omega), by omega⟩

private noncomputable def fan (F H : V → V → ℤ) (a b c : V) : ℤ :=
  F a c + W D a b c - H a b

-- F is the ray count on the spokes from the contracted exterior to the boundary.
-- H is the count of each remaining edge evaluated at the exterior.
private structure Rim (s : Finset V) (B : V → Prop) (k : V → ℕ)
    (F H : V → V → ℤ) : Prop where
  sub : ∀ a, B a → a ∈ s
  sorted : Sorted B F k
  link : ∀ a b c, B a → b ∈ s → c ∈ s → G.Adj b c → a ≠ b → a ≠ c →
    F a c - F a b = W D b c a - H b c
  localStep : ∀ a b c, B a → b ∈ s → c ∈ s → G.Adj a b → G.Adj a c → b ≠ c →
    Step (fan D F H a b c - fan D F H a c b)

variable [Finite V] {s : Finset V} {B : V → Prop} {k : V → ℕ} {F H : V → V → ℤ}

private theorem fanOrder (R : Rim D s B k F H) {u : V} (hu : B u) :
    ∃ j, Sorted (fun a => a ∈ s ∧ G.Adj u a) (fan D F H u) j := by
  apply sortSteps
  · exact fun a b ha hb => R.localStep u a b hu ha.1 hb.1 ha.2 hb.2
  · intro a b c ha hb hc hab hbc hca
    have := triangle D ha.2 hb.2 hc.2 hab hbc hca
    unfold fan Step
    unfold Step at this
    omega

omit [Finite V] in
private theorem compress {α : Type} [LinearOrder α] (s : Finset V) (f : V → α) :
    ∃ g : V → ℕ, (∀ v, g v ≤ s.card) ∧
      ∀ a b, a ∈ s → f a < f b → g a < g b := by
  classical
  refine ⟨fun a => (s.filter fun b => f b < f a).card, fun _ => Finset.card_filter_le ..,
    fun a b ha h => Finset.card_lt_card ⟨?_, ?_⟩⟩
  · exact Finset.monotone_filter_right _ fun _ _ l => l.trans h
  · intro sub
    have := sub (Finset.mem_filter.mpr ⟨ha, h⟩)
    simp at this

private def nextB (s : Finset V) (B : V → Prop) (G : SimpleGraph V) (u a : V) : Prop :=
  a ∈ s ∧ a ≠ u ∧ (B a ∨ G.Adj u a)

open Classical in
private noncomputable def nextF (F H : V → V → ℤ) (B : V → Prop) (u a : V) : V → ℤ :=
  if B a then F a else fan D F H u a

omit [Finite V] in
private theorem mixed (R : Rim D s B k F H) {u a b : V} (hu : B u) (ha : B a)
    (hau : a ≠ u) (hb : b ∈ s) (hub : G.Adj u b) (hn : ¬ B b) :
    F a b - fan D F H u b a = F a u - F u a := by
  have := R.link a u b ha (R.sub u hu) hb hub hau (by grind)
  unfold fan
  omega

open Classical in
private noncomputable def slot (B : V → Prop) (k : V → ℕ) (u a : V) :=
  if B a then k a else k u

private theorem contract [DecidableEq V] (R : Rim D s B k F H) {u : V} (hu : B u) :
    ∃ l, (∀ a b, a ∈ s → slot B k u a < slot B k u b → l a < l b) ∧
      Rim D (s.erase u) (nextB s B G u) l (nextF D F H B u) H := by
  classical
  obtain ⟨j, hj⟩ := fanOrder D R hu
  let t (a : V) : ℕ ×ₗ ℕ := if B a then toLex (k a, 0) else toLex (k u, j a)
  obtain ⟨l, _, hl⟩ := compress s t
  have left (a b : V) (ha : nextB s B G u a) (hb : nextB s B G u b)
      (oa : B a) (nb : ¬ B b) :
      (l a < l b ∧ nextF D F H B u a b + 1 = nextF D F H B u b a) ∨
      (l b < l a ∧ nextF D F H B u b a + 1 = nextF D F H B u a b) := by
    have e := mixed D R hu oa ha.2.1 hb.1 (hb.2.2.resolve_left nb) nb
    simp only [nextF, ite_eq_left oa, ite_eq_right nb]
    rcases R.sorted a u oa hu ha.2.1 with ⟨h, eq⟩ | ⟨h, eq⟩
    · exact Or.inl ⟨hl a b ha.1 (by
          simp only [t, ite_eq_left oa, ite_eq_right nb]
          exact Prod.Lex.left _ _ h), by omega⟩
    · exact Or.inr ⟨hl b a hb.1 (by
          simp only [t, ite_eq_left oa, ite_eq_right nb]
          exact Prod.Lex.left _ _ h), by omega⟩
  refine ⟨l, ?_, fun a ha => Finset.mem_erase.mpr ⟨ha.2.1, ha.1⟩, ?_, ?_, ?_⟩
  · intro a b ha lt
    apply hl a b ha
    by_cases oa : B a <;> by_cases ob : B b <;>
      simp only [t, slot, oa, ob, ite_true, ite_false] at lt ⊢ <;> exact Prod.Lex.left _ _ lt
  · intro a b ha hb hn
    by_cases oa : B a <;> by_cases ob : B b
    · simp only [nextF, ite_eq_left oa, ite_eq_left ob]
      rcases R.sorted a b oa ob hn with ⟨h, eq⟩ | ⟨h, eq⟩
      · left
        exact ⟨hl a b ha.1 (by
          simp only [t, ite_eq_left oa, ite_eq_left ob]
          exact Prod.Lex.left _ _ h), eq⟩
      · right
        exact ⟨hl b a hb.1 (by
          simp only [t, ite_eq_left oa, ite_eq_left ob]
          exact Prod.Lex.left _ _ h), eq⟩
    · exact left a b ha hb oa ob
    · exact (left b a hb ha ob oa).symm
    · simp only [nextF, ite_eq_right oa, ite_eq_right ob]
      rcases hj a b ⟨ha.1, ha.2.2.resolve_left oa⟩ ⟨hb.1, hb.2.2.resolve_left ob⟩ hn with
        ⟨h, eq⟩ | ⟨h, eq⟩
      · left
        exact ⟨hl a b ha.1 (by
          simp only [t, ite_eq_right oa, ite_eq_right ob]
          exact Prod.Lex.right _ h), eq⟩
      · right
        exact ⟨hl b a hb.1 (by
          simp only [t, ite_eq_right oa, ite_eq_right ob]
          exact Prod.Lex.right _ h), eq⟩
  · intro a b c ha hb hc hbc hab hac
    obtain ⟨bu, bs⟩ := Finset.mem_erase.mp hb
    obtain ⟨cu, cs⟩ := Finset.mem_erase.mp hc
    by_cases oa : B a
    · simpa only [nextF, ite_eq_left oa] using R.link a b c oa bs cs hbc hab hac
    have e := R.link u b c hu bs cs hbc bu.symm cu.symm
    have f := reciprocity D (ha.2.2.resolve_left oa) hbc bu.symm cu.symm hab hac
    simp only [nextF, ite_eq_right oa, fan]
    omega
  · intro a b c ha hb hc hab hac hbc
    obtain ⟨bu, bs⟩ := Finset.mem_erase.mp hb
    obtain ⟨cu, cs⟩ := Finset.mem_erase.mp hc
    by_cases oa : B a
    · simpa only [fan, nextF, ite_eq_left oa] using R.localStep a b c oa bs cs hab hac hbc
    have hua := ha.2.2.resolve_left oa
    have e := R.link u a b hu ha.1 bs hab hua.ne bu.symm
    have f := R.link u a c hu ha.1 cs hac hua.ne cu.symm
    have g := triangle D hab hac hua.symm hbc cu bu.symm
    have i := reverseW D hua.ne b
    have j' := reverseW D hua.ne c
    simp only [Step, fan, nextF, ite_eq_right oa] at g ⊢
    omega

omit [Finite V] in
private theorem increasing (R : Rim D s B k F H) {a b : V} (ha : B a) (hb : B b)
    (lt : k a < k b) : F a b + 1 = F b a := by
  have := R.sorted a b ha hb (ne_of_apply_ne k lt.ne)
  omega

omit [Finite V] in
private theorem noCross (R : Rim D s B k F H) {a b c d : V}
    (ha : B a) (hb : B b) (hc : B c) (hd : B d)
    (ab : k a < k b) (bc : k b < k c) (cd : k c < k d)
    (ac : G.Adj a c) (bd : G.Adj b d) : False := by
  have nab := ne_of_apply_ne k ab.ne
  have nbc := ne_of_apply_ne k bc.ne
  have ncd := ne_of_apply_ne k cd.ne
  have nad := ne_of_apply_ne k ((ab.trans bc).trans cd).ne
  have e := reciprocity D ac bd nab nad nbc.symm ncd
  have i := R.link d a c hd (R.sub _ ha) (R.sub _ hc) ac nad.symm ncd.symm
  have j := R.link b a c hb (R.sub _ ha) (R.sub _ hc) ac nab.symm nbc
  have m := R.link c b d hc (R.sub _ hb) (R.sub _ hd) bd nbc.symm ncd
  have n := R.link a b d ha (R.sub _ hb) (R.sub _ hd) bd nab nad
  linarith only [i, j, m, n, e, increasing D R ha hb ab, increasing D R hb hc bc,
    increasing D R hc hd cd, increasing D R ha hd ((ab.trans bc).trans cd)]

private def Free (G : SimpleGraph V) (B : V → Prop) (k : V → ℕ) (u : V) : Prop :=
  ∀ a b, B a → B b → G.Adj u a →
    ¬ (k u < k b ∧ k b < k a ∨ k a < k b ∧ k b < k u)

omit [Finite V] in
private theorem removable (R : Rim D s B k F H) (hne : ∃ a, B a) :
    ∃ u, B u ∧ Free G B k u := by
  classical
  let chord (p : V × V) := B p.1 ∧ B p.2 ∧ G.Adj p.1 p.2 ∧
    ∃ b, B b ∧ k p.1 < k b ∧ k b < k p.2
  let C := (s ×ˢ s).filter chord
  have mem (a b : V) (h : chord (a, b)) : (a, b) ∈ C :=
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨R.sub _ h.1, R.sub _ h.2.1⟩, h⟩
  by_cases h : C.Nonempty
  · obtain ⟨⟨a, c⟩, hm, min⟩ := C.exists_min_image (fun p => k p.2 - k p.1) h
    obtain ⟨ha, hc, ac, u, hu, au, uc⟩ := (Finset.mem_filter.mp hm).2
    refine ⟨u, hu, ?_⟩
    rintro v w hv hw uv (⟨uw, wv⟩ | ⟨vw, wu⟩)
    · by_cases cv : k c < k v
      · exact noCross D R ha hu hc hv au uc cv ac uv
      have := min (u, v) (mem _ _ ⟨hu, hv, uv, w, hw, uw, wv⟩)
      dsimp at *
      omega
    · by_cases va : k v < k a
      · exact noCross D R hv ha hu hc va au uc uv.symm ac
      have := min (v, u) (mem _ _ ⟨hv, hu, uv.symm, w, hw, vw, wu⟩)
      dsimp at *
      omega
  · obtain ⟨u, hu⟩ := hne
    refine ⟨u, hu, ?_⟩
    rintro v w hv hw uv (e | e)
    · exact h ⟨_, mem u v ⟨hu, hv, uv, w, hw, e⟩⟩
    · exact h ⟨_, mem v u ⟨hv, hu, uv.symm, w, hw, e⟩⟩

-- A vertex outside an edge must exceed both its endpoints in some coordinate.
-- Allowing a degenerate edge also ensures that vertices have distinct projections.
private def Above (x y z : V → ℕ) (a b c : V) : Prop :=
  (x a < x c ∧ x b < x c) ∨ (y a < y c ∧ y b < y c) ∨ (z a < z c ∧ z b < z c)

private structure Ranks (G : SimpleGraph V) (s : Finset V) (B : V → Prop)
    (k x y z : V → ℕ) : Prop where
  sep : ∀ a b c, a ∈ s → b ∈ s → c ∈ s → (a = b ∨ G.Adj a b) →
    c ≠ a → c ≠ b → Above x y z a b c
  visible : ∀ a c, B a → c ∈ s → c ≠ a → x a < x c ∨ y a < y c
  order : ∀ a b, B a → B b → k a < k b → x a < x b ∧ y b < y a

-- Leave gaps between ranks so a new entry can follow an arbitrary initial segment.
omit [Finite V] in
private theorem gap (s : Finset V) (P : V → Prop) (x : V → ℕ) :
    ∃ m : ℕ, (∀ a, a ∈ s → P a → 2 * x a + 2 < m) ∧
      ∀ c, 2 * x c + 2 ≤ m → ∃ a ∈ s, P a ∧ x c ≤ x a := by
  classical
  by_cases h : (s.filter P).Nonempty
  · obtain ⟨a, ha, hm⟩ := (s.filter P).exists_max_image x h
    obtain ⟨has, hp⟩ := Finset.mem_filter.mp ha
    refine ⟨2 * x a + 3, fun b hb pb => ?_, fun c hc => ⟨a, has, hp, by omega⟩⟩
    have := hm b (Finset.mem_filter.mpr ⟨hb, pb⟩)
    omega
  · exact ⟨0, fun a ha pa => (h ⟨a, Finset.mem_filter.mpr ⟨ha, pa⟩⟩).elim, fun c hc => by omega⟩

omit [Finite V] in
private theorem restore [DecidableEq V] (R : Rim D s B k F H) {u : V} (hu : B u)
    (free : Free G B k u) {l x y z : V → ℕ}
    (slotLt : ∀ a b, a ∈ s → slot B k u a < slot B k u b → l a < l b)
    (T : Ranks G (s.erase u) (nextB s B G u) l x y z) :
    ∃ X Y Z, Ranks G s B k X Y Z := by
  classical
  let L a := B a ∧ k a < k u
  let U a := B a ∧ k u < k a
  obtain ⟨p, pl, pr⟩ := gap s L x
  obtain ⟨q, ql, qr⟩ := gap s U y
  obtain ⟨r, rl, _⟩ := gap s (fun _ => True) z
  let X a := if a = u then p else 2 * x a + 2
  let Y a := if a = u then q else 2 * y a + 2
  let Z a := if a = u then r else 2 * z a + 2
  have old {a} (ha : B a) (hn : a ≠ u) : nextB s B G u a :=
    ⟨R.sub _ ha, hn, Or.inl ha⟩
  have cmp {a b} (ha : B a) (hb : B b) (au : a ≠ u) (bu : b ≠ u) (h : k a < k b) :=
    T.order a b (old ha au) (old hb bu)
      (slotLt a b (R.sub _ ha) (by simpa only [slot, ite_eq_left ha, ite_eq_left hb] using h))
  have ord (a b) (ha : B a) (hb : B b) (h : k a < k b) : X a < X b ∧ Y b < Y a := by
    by_cases au : a = u
    · subst a
      have bu := ne_of_apply_ne k h.ne'
      have hy := ql b (R.sub _ hb) ⟨hb, h⟩
      simp only [X, Y, bu, ↓reduceIte]
      refine ⟨lt_of_not_ge fun e => ?_, hy⟩
      obtain ⟨d, _, ⟨hd, du⟩, hd'⟩ := pr b e
      exact hd'.not_gt (cmp hd hb (ne_of_apply_ne k du.ne) bu (du.trans h)).1
    by_cases bu : b = u
    · subst b
      have hx := pl a (R.sub _ ha) ⟨ha, h⟩
      simp only [X, Y, au, ↓reduceIte]
      refine ⟨hx, lt_of_not_ge fun e => ?_⟩
      obtain ⟨d, _, ⟨hd, ud⟩, hd'⟩ := qr a e
      exact hd'.not_gt (cmp ha hd au (ne_of_apply_ne k ud.ne') (h.trans ud)).2
    have := cmp ha hb au bu h
    simp only [X, Y, au, bu, ↓reduceIte]
    omega
  have vis (c) (hc : c ∈ s) (cu : c ≠ u) : X u < X c ∨ Y u < Y c := by
    simp only [X, Y, cu, ↓reduceIte]
    by_contra! h
    obtain ⟨a, _, ⟨ha, au⟩, ax⟩ := pr c h.1
    obtain ⟨b, _, ⟨hb, ub⟩, by'⟩ := qr c h.2
    have an := ne_of_apply_ne k au.ne
    have := cmp ha hb an (ne_of_apply_ne k ub.ne') (au.trans ub)
    by_cases ca : c = a
    · subst c
      omega
    have := T.visible a c (old ha an) (Finset.mem_erase.mpr ⟨cu, hc⟩) ca
    omega
  have spoke (b c) (hb : b ∈ s) (hc : c ∈ s) (h : u = b ∨ G.Adj u b)
      (cu : c ≠ u) (cb : c ≠ b) : Above X Y Z u b c := by
    rcases h with rfl | h
    · unfold Above
      exact (vis c hc cu).imp (fun e => ⟨e, e⟩) (fun e => Or.inl ⟨e, e⟩)
    have bu := h.ne.symm
    have nb : nextB s B G u b := ⟨hb, bu, Or.inr h⟩
    have v := T.visible b c nb (Finset.mem_erase.mpr ⟨cu, hc⟩) cb
    unfold Above
    simp only [X, Y, bu, cu, ↓reduceIte]
    rcases v with vx | vy
    · left
      refine ⟨lt_of_not_ge fun e => ?_, by omega⟩
      obtain ⟨a, sa, ⟨ha, au⟩, ax⟩ := pr c e
      have ab : slot B k u a < slot B k u b := by
        simp only [slot, ite_eq_left ha]
        split
        next ob =>
          rcases R.sorted a b ha ob (by rintro rfl; omega) with h' | h'
          · exact h'.1
          · exact (free b a ob ha h (Or.inr ⟨h'.1, au⟩)).elim
        exact au
      have := T.order a b (old ha (ne_of_apply_ne k au.ne)) nb (slotLt a b sa ab)
      omega
    · right
      left
      refine ⟨lt_of_not_ge fun e => ?_, by omega⟩
      obtain ⟨a, _, ⟨ha, ua⟩, ay⟩ := qr c e
      have ba : slot B k u b < slot B k u a := by
        simp only [slot, ite_eq_left ha]
        split
        next ob =>
          rcases R.sorted a b ha ob (by rintro rfl; omega) with h' | h'
          · exact (free b a ob ha h (Or.inl ⟨ua, h'.1⟩)).elim
          exact h'.1
        exact ua
      have := T.order b a nb (old ha (ne_of_apply_ne k ua.ne')) (slotLt b a hb ba)
      omega
  refine ⟨X, Y, Z, ?_, ?_, ord⟩
  · intro a b c ha hb hc h ca cb
    by_cases au : a = u
    · subst a
      exact spoke b c hb hc h ca cb
    by_cases bu : b = u
    · subst b
      have := spoke a c ha hc (h.imp Eq.symm SimpleGraph.Adj.symm) cb ca
      simpa only [Above, and_comm] using this
    by_cases cu : c = u
    · subst c
      exact Or.inr (Or.inr (by
        simpa only [Z, au, bu, ↓reduceIte] using And.intro (rl a ha trivial) (rl b hb trivial)))
    have := T.sep a b c (Finset.mem_erase.mpr ⟨au, ha⟩) (Finset.mem_erase.mpr ⟨bu, hb⟩)
      (Finset.mem_erase.mpr ⟨cu, hc⟩) h ca cb
    simp only [Above, X, Y, Z, au, bu, cu, ↓reduceIte] at this ⊢
    omega
  · intro a c ha hc ca
    by_cases au : a = u
    · subst a
      exact vis c hc ca
    by_cases cu : c = u
    · subst c
      rcases R.sorted a u ha hu au with e | e
      · exact Or.inl (ord a u ha hu e.1).1
      exact Or.inr (ord u a hu ha e.1).2
    have := T.visible a c (old ha au) (Finset.mem_erase.mpr ⟨cu, hc⟩) ca
    simp only [X, Y, au, cu, ↓reduceIte]
    omega

omit [Finite V] in
private theorem startRim (s : Finset V) (hs : s.Nonempty) :
    ∃ B k F H, Rim D s B k F H ∧ ∃ a, B a := by
  classical
  obtain ⟨a, ha, h⟩ := s.exists_min_image (Drawing.x D) hs
  have lt (b) (hb : b ∈ s) (hn : a ≠ b) := lt_of_le_of_ne (h b hb) (D.xinj.ne hn)
  refine ⟨fun b => a = b, fun _ => 0, fun _ _ => 0,
    fun b c => -tick ((Drawing.x D) b < (Drawing.x D) c), ⟨?_, ?_, ?_, ?_⟩, a, rfl⟩
  · rintro b rfl
    exact ha
  · rintro b c rfl rfl hn
    exact (hn rfl).elim
  · rintro v b c rfl hb hc _ ab ac
    simp [W, rayEdge, tick, (lt b hb ab).not_ge, (lt c hc ac).not_ge]
  · rintro v b c rfl hb hc ab ac bc
    have e := around D ab ac bc
    simp only [fan, tick, lt b hb ab.ne, lt c hc ac.ne, ite_true, Step]
    omega

private theorem rankInduction (s : Finset V) :
    ∀ B k F H, Rim D s B k F H → ∃ x y z, Ranks G s B k x y z := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro B k F H R
    have step (C j A E) (T : Rim D s C j A E) (hc : ∃ a, C a) :
        ∃ x y z, Ranks G s C j x y z := by
      obtain ⟨u, hu, hf⟩ := removable D T hc
      obtain ⟨l, hl, T'⟩ := contract D T hu
      obtain ⟨x, y, z, ht⟩ :=
        ih _ (Finset.erase_ssubset (T.sub u hu)) _ _ _ _ T'
      exact restore D T hu hf hl ht
    by_cases hn : ∃ a, B a
    · exact step B k F H R hn
    have core : ∃ x y z, ∀ a b c, a ∈ s → b ∈ s → c ∈ s → (a = b ∨ G.Adj a b) →
        c ≠ a → c ≠ b → Above x y z a b c := by
      by_cases hs : s.Nonempty
      · obtain ⟨C, j, A, E, T, hc⟩ := startRim D s hs
        obtain ⟨x, y, z, ht⟩ := step C j A E T hc
        exact ⟨x, y, z, ht.sep⟩
      exact ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun a _ _ ha => (hs ⟨a, ha⟩).elim⟩
    obtain ⟨x, y, z, h⟩ := core
    exact ⟨x, y, z, h, fun a _ ha => (hn ⟨a, ha⟩).elim, fun a _ ha => (hn ⟨a, ha⟩).elim⟩

private theorem ranksOfPlanar (hp : G.IsPlanar) :
    ∃ x y z, ∀ a b c, (a = b ∨ G.Adj a b) → c ≠ a → c ≠ b → Above x y z a b c := by
  classical
  cases isEmpty_or_nonempty V with
  | inl h => exact ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun a => isEmptyElim a⟩
  | inr h =>
    let instLocalAuto3 := Fintype.ofFinite V
    obtain ⟨D⟩ := drawing_of_planar hp
    obtain ⟨B, k, F, H, R, _⟩ := startRim D Finset.univ Finset.univ_nonempty
    obtain ⟨x, y, z, T⟩ := rankInduction D _ _ _ _ _ R
    exact ⟨x, y, z, fun a b c =>
      T.sep a b c (Finset.mem_univ _) (Finset.mem_univ _) (Finset.mem_univ _)⟩

end Geometry

section Projection

variable {V : Type} {G : SimpleGraph V} {x y z : V → ℕ}

-- Project exponential coordinates along the diagonal. At least half of the mass of
-- each segment lies on one endpoint, whose leading coordinate outweighs the other edge.
private noncomputable def mix (f : V → ℕ) (a b : V) (t : ℝ) :=
  (1 - t) * 4 ^ f a + t * 4 ^ f b

private theorem heavy {a b c d : V} {f : V → ℕ} {t s : ℝ}
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (h : (t ≤ 1 / 2 ∧ f c < f a ∧ f d < f a) ∨
      (1 / 2 ≤ t ∧ f c < f b ∧ f d < f b)) :
    mix f c d s < mix f a b t := by
  have bound (v : V) (hc : f c < f v) (hd : f d < f v) :
      2 * mix f c d s < (4 : ℝ) ^ f v := by
    have le (w : V) (hw : f w < f v) : 4 * (4 : ℝ) ^ f w ≤ 4 ^ f v := by
      rw [mul_comm, ← pow_succ]
      exact pow_le_pow_right₀ (by norm_num) hw
    unfold mix
    linarith only [mul_le_mul_of_nonneg_left (le c hc) (sub_nonneg.mpr hs'),
      mul_le_mul_of_nonneg_left (le d hd) hs, show 0 < (4 : ℝ) ^ f v by positivity]
  have pa : 0 < (4 : ℝ) ^ f a := by positivity
  have pb : 0 < (4 : ℝ) ^ f b := by positivity
  unfold mix
  rcases h with ⟨e, i, j⟩ | ⟨e, i, j⟩
  · have k := bound a i j
    unfold mix at k
    linarith only [k, mul_le_mul_of_nonneg_right e pa.le, mul_nonneg ht pb.le]
  · have k := bound b i j
    unfold mix at k
    linarith only [k, mul_le_mul_of_nonneg_right e pb.le,
      mul_nonneg (sub_nonneg.mpr ht') pa.le]

private theorem lead {a b c d : V} {t s : ℝ}
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (ha : Above x y z c d a) (hb : Above x y z c d b) :
    mix x c d s < mix x a b t ∨ mix y c d s < mix y a b t ∨ mix z c d s < mix z a b t := by
  rcases le_total t (1 / 2) with e | e
  · rcases ha with h | h | h
    · exact Or.inl (heavy ht ht' hs hs' (.inl ⟨e, h⟩))
    · exact Or.inr (.inl (heavy ht ht' hs hs' (.inl ⟨e, h⟩)))
    · exact Or.inr (.inr (heavy ht ht' hs hs' (.inl ⟨e, h⟩)))
  · rcases hb with h | h | h
    · exact Or.inl (heavy ht ht' hs hs' (.inr ⟨e, h⟩))
    · exact Or.inr (.inl (heavy ht ht' hs hs' (.inr ⟨e, h⟩)))
    · exact Or.inr (.inr (heavy ht ht' hs hs' (.inr ⟨e, h⟩)))

open SimpleGraph (Segment)

private theorem onEnd (p q : ℝ × ℝ) : p ∈ Segment p q :=
  ⟨0, le_rfl, zero_le_one, by ring, by ring⟩

private theorem reverseSeg {p q r : ℝ × ℝ} (h : r ∈ Segment p q) : r ∈ Segment q p := by
  obtain ⟨t, ht, ht', h₁, h₂⟩ := h
  exact ⟨1 - t, by linarith, by linarith, by rw [h₁]; ring, by rw [h₂]; ring⟩

private theorem betweenSeg {p q r w : ℝ × ℝ} (hq : w ∈ Segment p q) (hr : w ∈ Segment p r)
    (hw : w ≠ p) : q ∈ Segment p r ∨ r ∈ Segment p q := by
  have aux (b c : ℝ × ℝ) (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t)
      (i : w.1 = p.1 + t * (b.1 - p.1)) (j : w.2 = p.2 + t * (b.2 - p.2))
      (k : w.1 = p.1 + s * (c.1 - p.1)) (l : w.2 = p.2 + s * (c.2 - p.2)) :
      b ∈ Segment p c := by
    have ht : 0 < t := by
      by_contra! h
      have : t = 0 := by linarith
      exact hw (Prod.ext (by simpa [this] using i) (by simpa [this] using j))
    refine ⟨s / t, div_nonneg hs ht.le, (div_le_one ht).mpr hst, ?_, ?_⟩
    · field_simp
      linarith
    · field_simp
      linarith
  obtain ⟨t, ht, _, i, j⟩ := hq
  obtain ⟨s, hs, _, k, l⟩ := hr
  exact (le_total s t).imp (fun h => aux q r s t hs h i j k l)
    (fun h => aux r q t s ht h k l i j)

private theorem planarOfRanks
    (sep : ∀ a b c, (a = b ∨ G.Adj a b) → c ≠ a → c ≠ b → Above x y z a b c) :
    G.IsPlanar := by
  let f (a : V) : ℝ × ℝ := (4 ^ x a - 4 ^ z a, 4 ^ y a - 4 ^ z a)
  have disj (a b c d : V) (ab : a = b ∨ G.Adj a b) (cd : c = d ∨ G.Adj c d)
      (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (p : ℝ × ℝ)
      (h : p ∈ Segment (f a) (f b)) (h' : p ∈ Segment (f c) (f d)) : False := by
    obtain ⟨t, ht, ht', i, j⟩ := h
    obtain ⟨s, hs, hs', k, l⟩ := h'
    have e₁ : mix x a b t - mix z a b t = mix x c d s - mix z c d s := by
      dsimp only [mix, f] at i k ⊢
      linarith only [i, k]
    have e₂ : mix y a b t - mix z a b t = mix y c d s - mix z c d s := by
      dsimp only [mix, f] at j l ⊢
      linarith only [j, l]
    have left := lead ht ht' hs hs' (sep c d a cd ac ad) (sep c d b cd bc bd)
    have right := lead hs hs' ht ht' (sep a b c ab ac.symm bc.symm) (sep a b d ab ad.symm bd.symm)
    rcases left with h | h | h <;> rcases right with g | g | g <;> linarith only [e₁, e₂, h, g]
  have inj : Function.Injective f := by
    intro a b h
    by_contra hn
    exact disj a a b b (.inl rfl) (.inl rfl) hn hn hn hn (f a) (onEnd _ _)
      (by rw [h]; exact onEnd _ _)
  have meet (a b d : V) (ab : G.Adj a b) (ad : G.Adj a d) (bd : b ≠ d)
      (p : ℝ × ℝ) (h : p ∈ Segment (f a) (f b)) (h' : p ∈ Segment (f a) (f d)) :
      p = f a := by
    by_contra hn
    rcases betweenSeg h h' hn with e | e
    · exact disj a d b b (.inr ad) (.inl rfl) ab.ne ab.ne bd.symm bd.symm _ e (onEnd _ _)
    · exact disj a b d d (.inr ab) (.inl rfl) ad.ne ad.ne bd bd _ e (onEnd _ _)
  refine Or.inr ⟨f, inj, fun _ _ h => inj.ne h.ne, ?_⟩
  rintro a b c d ab cd hn p ⟨h, h'⟩
  simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  by_cases ac : a = c
  · subst c
    have := meet a b d ab cd (by rintro rfl; exact hn rfl) p h h'
    exact ⟨.inl this, .inl this⟩
  by_cases ad : a = d
  · subst d
    have := meet a b c ab cd.symm (by rintro rfl; exact hn (Set.pair_comm ..)) p h (reverseSeg h')
    exact ⟨.inl this, .inr this⟩
  by_cases bc : b = c
  · subst c
    have := meet b a d ab.symm cd ad p (reverseSeg h) h'
    exact ⟨.inr this, .inl this⟩
  by_cases bd : b = d
  · subst d
    have := meet b a c ab.symm cd.symm ac p (reverseSeg h) (reverseSeg h')
    exact ⟨.inr this, .inr this⟩
  exact (disj _ _ _ _ (.inr ab) (.inr cd) ac ad bc bd p h h').elim

end Projection

/-! ## A certificate supported on the edge endpoints -/

private abbrev Row := ℕ × ℕ × ℕ × ℕ

-- The equal endpoint case also separates distinct vertices. Multiple rows for a
-- vertex are harmless because the inequalities are universal over the rows.
private def Valid (es : List (ℕ × ℕ)) (rs : List Row) : Prop :=
  (∀ e ∈ es, (∃ a ∈ rs, a.1 = e.1) ∧ (∃ b ∈ rs, b.1 = e.2)) ∧
  ∀ a ∈ rs, ∀ b ∈ rs, ∀ c ∈ rs,
    (a.1 = b.1 ∨ ∃ e ∈ es, (a.1 = e.1 ∧ b.1 = e.2) ∨ (a.1 = e.2 ∧ b.1 = e.1)) →
    ¬ c.1 = a.1 → ¬ c.1 = b.1 →
    Above (fun r : Row => r.2.1) (fun r => r.2.2.1) (fun r => r.2.2.2) a b c

open GeodeticSet (Tests Reads) in
private theorem validTest : Tests (fun p : FeedbackVertexSetInstance × List Row =>
    Valid p.1.2.1 p.2) := by
  unfold Valid Above
  repeat' first
    | apply Tests.all
    | apply Tests.any
    | apply Tests.and
    | apply Tests.or
    | apply Tests.not
    | apply Tests.imp
    | apply Tests.eq
    | apply Tests.lt
    | exact Reads.input
    | apply Reads.fst
    | apply Reads.snd

section Edges

variable {n K : ℕ} {es : List (ℕ × ℕ)}

private theorem touching (a b : Fin n) :
    (a = b ∨ (Graph (n, es, K)).Adj a b) ↔
    (a.val = b.val ∨ ∃ e ∈ es, (a.val = e.1 ∧ b.val = e.2) ∨ (a.val = e.2 ∧ b.val = e.1)) := by
  simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
  constructor
  · rintro (rfl | ⟨_, h | h⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨_, h, Or.inl ⟨rfl, rfl⟩⟩
    · exact Or.inr ⟨_, h, Or.inr ⟨rfl, rfl⟩⟩
  · by_cases h : a = b
    · exact fun _ => Or.inl h
    rintro (e | ⟨p, hp, ⟨i, j⟩ | ⟨i, j⟩⟩)
    · exact (h (Fin.ext e)).elim
    · exact Or.inr ⟨h, Or.inl (by rw [i, j]; exact hp)⟩
    · exact Or.inr ⟨h, Or.inr (by rw [i, j]; exact hp)⟩

private theorem validPlanar {rs : List Row} (h : Valid es rs) :
    (Graph (n, es, K)).IsPlanar := by
  classical
  let P (a : Fin n) := ∃ r ∈ rs, r.1 = a.val
  have chooseRow (a : Fin n) : ∃ r : Row, P a → r ∈ rs ∧ r.1 = a.val := by
    by_cases ha : P a
    · obtain ⟨r, hr⟩ := ha
      exact ⟨r, fun _ => hr⟩
    exact ⟨(0, 0, 0, 0), fun k => (ha k).elim⟩
  let row (a : Fin n) := (chooseRow a).choose
  have hr (a : Fin n) : P a → row a ∈ rs ∧ (row a).1 = a.val := (chooseRow a).choose_spec
  let z (a : Fin n) := (row a).2.2.2
  let m := Finset.univ.sup z
  have mz (a : Fin n) : (row a).2.2.2 ≤ m := Finset.le_sup (f := z) (Finset.mem_univ a)
  -- Insert isolated vertices before all represented vertices in the first order,
  -- and after them in reverse order in the third.
  let X (a : Fin n) := if P a then n + (row a).2.1 else a.val
  let Y (a : Fin n) := (row a).2.2.1
  let Z (a : Fin n) := if P a then (row a).2.2.2 else m + (n - a.val)
  apply planarOfRanks (x := X) (y := Y) (z := Z)
  intro a b c hab ca cb
  have na : c.val ≠ a.val := fun e => ca (Fin.ext e)
  have nb : c.val ≠ b.val := fun e => cb (Fin.ext e)
  have rel := (touching a b).mp hab
  have casesAB : (P a ∧ P b) ∨ (a = b ∧ ¬ P a) := by
    rcases rel with eq | ⟨e, he, ⟨i, j⟩ | ⟨i, j⟩⟩
    · obtain rfl := Fin.ext eq
      exact (em (P a)).imp (fun k => ⟨k, k⟩) (fun k => ⟨rfl, k⟩)
    · left
      simpa only [P, i, j] using h.1 e he
    · left
      simpa only [P, i, j] using (h.1 e he).symm
  rcases casesAB with ⟨ha, hb⟩ | ⟨rfl, ha⟩
  · by_cases hc : P c
    · obtain ⟨ra, ea⟩ := hr a ha
      obtain ⟨rb, eb⟩ := hr b hb
      obtain ⟨rc, ec⟩ := hr c hc
      have test := h.2 _ ra _ rb _ rc
      rw [ea, eb, ec] at test
      simpa only [Above, X, Y, Z, ite_eq_left ha, ite_eq_left hb, ite_eq_left hc,
        Nat.add_lt_add_iff_left] using test rel na nb
    · right
      right
      simp only [Z, ite_eq_left ha, ite_eq_left hb, ite_eq_right hc]
      have e : m < m + (n - c.val) := Nat.lt_add_of_pos_right (Nat.sub_pos_of_lt c.isLt)
      exact ⟨(mz a).trans_lt e, (mz b).trans_lt e⟩
  · by_cases hc : P c
    · left
      simp only [X, ite_eq_right ha, ite_eq_left hc]
      have e := a.isLt.trans_le (Nat.le_add_right n (row c).2.1)
      exact ⟨e, e⟩
    rcases lt_or_gt_of_ne na with ac | ac
    · right
      right
      simp only [Z, ite_eq_right ha, ite_eq_right hc]
      have t : n - a.val < n - c.val := by clear * - ac; omega
      exact ⟨Nat.add_lt_add_left t _, Nat.add_lt_add_left t _⟩
    left
    simp only [X, ite_eq_right ha, ite_eq_right hc]
    exact ⟨ac, ac⟩

private theorem tableLength (vs : List (Fin n)) (x y z : Fin n → ℕ)
    (hx : ∀ a, x a ≤ n) (hy : ∀ a, y a ≤ n) (hz : ∀ a, z a ≤ n) :
    (bitEncode (vs.map fun a => (a.val, x a, y a, z a))).length ≤
      vs.length * (14 * n.size + 7) := by
  induction vs with
  | nil => rw [List.length_nil, Nat.zero_mul]; exact le_rfl
  | cons a vs ih =>
    let rs := vs.map fun v => (v.val, x v, y v, z v)
    change (delimit (delimit (bitEncode a.val) ++ (delimit (bitEncode (x a)) ++
      (delimit (bitEncode (y a)) ++ bitEncode (z a)))) ++ bitEncode rs).length ≤ _
    change (bitEncode rs).length ≤ _ at ih
    simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode,
      List.length_cons, Nat.add_mul, one_mul]
    have := Nat.size_le_size a.isLt.le
    have := Nat.size_le_size (hx a)
    have := Nat.size_le_size (hy a)
    have := Nat.size_le_size (hz a)
    omega

private theorem shortTable {w : List Bool} (hw : bitDecode w = some (n, es, K))
    (wf : FeedbackVertexSet.WellFormed (n, es, K)) (hp : (Graph (n, es, K)).IsPlanar) :
    ∃ rs, Valid es rs ∧ (bitEncode rs).length ≤ 64 * (w.length + 1) ^ 2 := by
  obtain ⟨x, y, z, sep⟩ := ranksOfPlanar hp
  obtain ⟨X, hx, lx⟩ := compress Finset.univ x
  obtain ⟨Y, hy, ly⟩ := compress Finset.univ y
  obtain ⟨Z, hz, lz⟩ := compress Finset.univ z
  simp only [Finset.card_univ, Fintype.card_fin] at hx hy hz
  let v (e : {e // e ∈ es}) : Fin n := ⟨e.val.1, (wf.2 e.val e.property).1⟩
  let u (e : {e // e ∈ es}) : Fin n := ⟨e.val.2, (wf.2 e.val e.property).2.1⟩
  let vs := es.attach.map v ++ es.attach.map u
  let R (a : Fin n) : Row := (a.val, X a, Y a, Z a)
  refine ⟨vs.map R, ⟨?_, ?_⟩, ?_⟩
  · intro e he
    let p : {e // e ∈ es} := ⟨e, he⟩
    have hv : v p ∈ vs := List.mem_append_left _ (List.mem_map_of_mem (List.mem_attach _ p))
    have hu : u p ∈ vs := List.mem_append_right _ (List.mem_map_of_mem (List.mem_attach _ p))
    exact ⟨⟨_, List.mem_map_of_mem (f := R) hv, rfl⟩, ⟨_, List.mem_map_of_mem (f := R) hu, rfl⟩⟩
  · intro a ha b hb c hc
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hb
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hc
    intro e ki kj
    have h := sep i j k ((touching i j).mpr e)
      (fun eq => ki (congrArg Fin.val eq)) (fun eq => kj (congrArg Fin.val eq))
    rcases h with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
    · exact Or.inl ⟨lx i k (Finset.mem_univ _) a, lx j k (Finset.mem_univ _) b⟩
    · exact Or.inr (.inl ⟨ly i k (Finset.mem_univ _) a, ly j k (Finset.mem_univ _) b⟩)
    · exact Or.inr (.inr ⟨lz i k (Finset.mem_univ _) a, lz j k (Finset.mem_univ _) b⟩)
  · refine (tableLength vs X Y Z hx hy hz).trans ?_
    have vl : vs.length = es.length + es.length := by simp [vs]
    have el := decoded_middle_list_length_le hw
    have ns : n.size ≤ w.length + 1 := by
      obtain ⟨p, r, eq, hd, _⟩ := decoded_pair_parts hw
      have hs := MinimumEquivalentDigraph.size_decodeNat_le p
      rw [show Computability.decodeNat p = n from Option.some.inj hd] at hs
      rw [eq, List.length_append, length_delimit]
      omega
    have h := Nat.mul_le_mul (show vs.length ≤ 2 * w.length by omega)
      (show 14 * n.size + 7 ≤ 21 * (w.length + 1) by omega)
    nlinarith

end Edges

/-! ## Combining the two certificates -/

open FrameLoop StreamScan

-- The bipartite witness occupies the first frame. The remaining bits must decode
-- to the rank table, which is checked against the same input as the first witness.
private theorem combined :
    ∃ f : List Bool × List Bool → Bool, IsPolyTime f ∧
      (∀ x, feedbackVertexSetBipartitePlanarDec x →
        ∃ w, List.length w ≤ 193 * (x.length + 1) ^ 2 ∧ f (x, w)) ∧
      ∀ x w, f (x, w) → feedbackVertexSetBipartitePlanarDec x := by
  classical
  obtain ⟨v, hv, vc, vs⟩ := FeedbackVertexSetBipartite.exists_verifier
  obtain ⟨g, hg, test⟩ := validTest
  let f (p : List Bool × List Bool) :=
    v (p.1, firstFrame p.2) && (bitDecode (α := List Row) (afterFrame p.2)).isSome &&
      g (delimit p.1 ++ afterFrame p.2)
  have check {x y : List Bool} {i : FeedbackVertexSetInstance} {rs : List Row}
      (hx : bitDecode x = some i) (hy : bitDecode y = some rs) :
      g (delimit x ++ y) = true ↔ Valid i.2.1 rs := by
    have h : bitDecode (delimit x ++ y) = some (i, rs) := by
      rw [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit]
      simp only [Option.bind_some, hx, hy, Option.map_some]
    exact test h
  refine ⟨f, ?_, ?_, ?_⟩
  · have u : IsPolyTime unframeBits := polyBlocks _ _ _
    have a := polyFirstFrame.comp u
    have b := polyAfterFrame.comp u
    have c := b.comp polyAfterFrame
    have d : PolyDecodable (List Row) := polyDecodable_list
      (polyDecodable_prod polyDecodable_nat (polyDecodable_prod polyDecodable_nat
        (polyDecodable_prod polyDecodable_nat polyDecodable_nat)))
    have h := IsPolyTime.combine Bool.and
      (IsPolyTime.combine Bool.and ((polyPair a (b.comp polyFirstFrame)).comp hv) (d _ c))
      ((polyPack a c).comp hg)
    refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun ⟨x, w⟩ => ?_
    have e : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
    simp only [f, Function.comp_apply, e, firstFrame_delimit, afterFrame_delimit,
      unframeBits_encode]
  · intro x h
    cases hx : bitDecode (α := FeedbackVertexSetInstance) x with
    | none => simp [feedbackVertexSetBipartitePlanarDec, hx] at h
    | some i =>
      obtain ⟨n, es, K⟩ := i
      simp only [feedbackVertexSetBipartitePlanarDec, hx, decide_eq_true_eq] at h
      obtain ⟨rs, hr, hl⟩ := shortTable hx h.1.1.1 h.1.2
      obtain ⟨w, hw, ok⟩ := vc x (by
        simp only [FeedbackVertexSetBipartite.feedbackVertexSetBipartiteDec, hx, decide_eq_true_eq]
        exact ⟨h.1.1, h.2⟩)
      refine ⟨delimit w ++ bitEncode rs, ?_, ?_⟩
      · rw [List.length_append, length_delimit]
        have hpos : 0 < (x.length + 1) ^ 2 := by positivity
        omega
      · have accepted := (check hx (bitDecode_bitEncode rs)).mpr hr
        simp [f, ok, accepted]
  · intro x w h
    simp only [f, Bool.and_eq_true] at h
    have h₁ := vs x _ h.1.1
    obtain ⟨rs, hr⟩ := Option.isSome_iff_exists.mp h.1.2
    cases hx : bitDecode (α := FeedbackVertexSetInstance) x with
    | none => simp [FeedbackVertexSetBipartite.feedbackVertexSetBipartiteDec, hx] at h₁
    | some i =>
      obtain ⟨n, es, K⟩ := i
      simp only [FeedbackVertexSetBipartite.feedbackVertexSetBipartiteDec, hx,
        decide_eq_true_eq] at h₁
      simp only [feedbackVertexSetBipartitePlanarDec, hx, decide_eq_true_eq]
      exact ⟨⟨h₁.1, validPlanar ((check hx hr).mp h.2)⟩, h₁.2⟩

/-- **FEEDBACK VERTEX SET on planar bipartite graphs belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem feedbackVertexSetBipartitePlanar_mem_NP :
    feedbackVertexSetBipartitePlanarDec ∈ Cslib.Complexity.NP := by
  obtain ⟨f, hf, complete, sound⟩ := combined
  refine ⟨Polynomial.C 193 * (Polynomial.X + 1) ^ 2, f, hf, fun x => ?_⟩
  constructor
  · intro h
    simpa using complete x h
  · rintro ⟨w, _, hw⟩
    exact sound x w hw

end MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetBipartitePlanar
