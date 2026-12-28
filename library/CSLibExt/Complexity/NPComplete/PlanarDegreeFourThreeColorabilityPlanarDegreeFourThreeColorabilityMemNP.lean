/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT4] GRAPH K-COLORABILITY (comment:
NP-complete for `K = 3` and planar graphs with no vertex degree exceeding 4);
M. R. Garey, D. S. Johnson and L. Stockmeyer, "Some simplified NP-complete graph problems",
Theoretical Computer Science 1(3) (1976), 237-267, doi:10.1016/0304-3975(76)90059-1;
L. Stockmeyer, "Planar 3-colorability is polynomial complete", ACM SIGACT News 5(3) (1973),
19-25, doi:10.1145/1008293.1008294.
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.PlanarDegreeFourThreeColorabilityDefs
import MathlibExt.Combinatorics.Graph.FiveColorDrawing
import Mathlib.Data.ZMod.Basic
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Complexity.KeyTheorems.PHCollapse

/-!
# Planar graph three-colorability with maximum degree four belongs to NP

The planarity certificate records two orders on the edge endpoints. One gives the order of
vertex deletion and the other gives horizontal positions in a straight-line drawing.
Ray intersection parities yield the orders from a drawing. Conversely, exponentially
spaced heights realize the orders as a drawing. Only the ranks of incident vertices
are needed by the verifier, which also counts neighbors and checks a coloring.

## Main result

* `planarDegreeFourThreeColorability_mem_NP` proves membership in NP for the bitstring
  decision problem, with a cubic bound on certificate length.
-/

namespace MetaMathlibExt.Complexity.NPComplete.PlanarDegreeFourThreeColorability

open FiveColor
noncomputable section

-- Count intersections modulo two. The two vertical rays from a vertex differ by
-- the indicator that its abscissa lies between the endpoints of the edge.
private abbrev Bit := ZMod 2

private def mark (P : Prop) : Bit := tick P

private theorem twice (x : Bit) : x + x = 0 := by
  rw [← two_mul, show (2 : Bit) = 0 by decide, zero_mul]

private theorem mark_lt {α : Type} [LinearOrder α] {x y : α} (h : x ≠ y) :
    mark (x < y) + mark (y < x) = 1 := by
  rcases h.lt_or_gt with h | h <;> simp [mark, tick, h, h.not_gt]

variable {V : Type} {G : SimpleGraph V} (D : Drawing G)

private def up (a b c : V) : Bit := rayEdge D a b (D.x c) (D.y c)

private def side (a c : V) : Bit := mark (D.x a < D.x c)

private def down (a b c : V) := up D a b c + side D a c + side D b c

private theorem up_symm {a b : V} (h : a ≠ b) (c : V) : up D a b c = up D b a c := by
  unfold up
  rw [rayEdge_rev D h, Int.cast_neg]
  exact eq_neg_of_add_eq_zero_left (twice _)

private theorem down_eq {a b c : V} (h : D.x a < D.x b) (ha : a ≠ c) (hb : b ≠ c)
    (ne : Span D a b (D.x c) → D.height a b (D.x c) ≠ D.y c) :
    down D a b c = (cut D a b (D.x a) (D.x b) c : Bit) := by
  have u := D.xinj.ne ha
  have v := D.xinj.ne hb
  change D.x a ≠ D.x c at u
  change D.x b ≠ D.x c at v
  rcases u.lt_or_gt with u | u
  · rcases v.lt_or_gt with v | v
    · simp [down, up, side, mark, rayEdge, cut, tick, u, v, v.not_ge, u.le, v.le, twice]
    · have hne := ne (by simp [Span, min_eq_left h.le, max_eq_right h.le, u.le, v.le])
      rcases hne.lt_or_gt with w | w <;>
        simp [down, up, side, mark, rayEdge, cut, tick, u, v.not_gt, v.le, v.not_ge,
          u.le, w, w.not_gt, twice]
  · have w := u.trans h
    simp [down, up, side, mark, rayEdge, cut, tick, u.not_gt, w.not_gt, u.not_ge, w.not_ge]

private theorem disjoint {a b c d : V} (hab : G.Adj a b) (hcd : G.Adj c d)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    down D a b c + down D a b d = up D c d a + up D c d b := by
  suffices ∀ {a b : V}, G.Adj a b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → D.x a < D.x b →
      down D a b c + down D a b d = up D c d a + up D c d b by
    rcases lt_or_gt_of_ne (D.xinj.ne hab.ne) with h | h
    · exact this hab hac had hbc hbd h
    · have e := this hab.symm hbc hbd hac had h
      unfold down at *
      rw [up_symm D hab.ne c, up_symm D hab.ne d]
      convert e using 1 <;> ring
  intro u v huv huc hud hvc hvd h
  have sep (z : ℝ) (hz : D.x u ≤ z) (hz' : z ≤ D.x v) (hs : Span D c d z) :
      D.height u v z ≠ D.height c d z := by
    intro he
    have ne : ({u, v} : Set V) ≠ {c, d} := fun e => by
      have : u ∈ ({c, d} : Set V) := e ▸ (by simp : u ∈ ({u, v} : Set V))
      simp [huc, hud] at this
    obtain ⟨w, hw, hw', -⟩ := shared_of_equal D huv hcd ne
      (by simp [Span, min_eq_left h.le, max_eq_right h.le, hz, hz']) hs he
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw hw'
    grind
  have e := edge_diff D hcd.ne h.le sep
  rw [D.height_left, D.height_right huv.ne] at e
  have f := congrArg (fun i : ℤ => (i : Bit)) e
  simp only [Int.cast_sub] at f
  rw [down_eq D h huc hvc, down_eq D h hud hvd]
  · unfold up
    grind
  · intro hs
    simp only [Span, min_eq_left h.le, max_eq_right h.le] at hs
    simpa [D.height_right hcd.ne] using sep _ hs.1 hs.2
      (show Span D c d (D.x d) from ⟨min_le_right _ _, le_max_right _ _⟩)
  · intro hs
    simp only [Span, min_eq_left h.le, max_eq_right h.le] at hs
    simpa using sep _ hs.1 hs.2
      (show Span D c d (D.x c) from ⟨min_le_left _ _, le_max_left _ _⟩)

private def angle (a b : V) : ℕ ×ₗ ℝ :=
  toLex (if D.x b < D.x a then 0 else 1, -D.slope a b)

private theorem angle_aux {a b c : V} (hb : G.Adj a b) (hc : G.Adj a c)
    (h : D.x b < D.x c) :
    angle D a b ≠ angle D a c ∧
    mark (angle D a b < angle D a c) = up D a b c + up D a c b + side D b c := by
  have hbc : b ≠ c := ne_of_apply_ne D.x h.ne
  have ne : ({a, b} : Set V) ≠ {a, c} := by
    intro e
    have : b ∈ ({a, c} : Set V) := by rw [← e]; simp
    simp [hb.ne.symm, hbc] at this
  have diff (v : V) (h₁ : Span D a b (D.x v)) (h₂ : Span D a c (D.x v)) (hv : a ≠ v) :
      D.height a b (D.x v) ≠ D.height a c (D.x v) := by
    intro e
    obtain ⟨w, hw, hw', he⟩ := shared_of_equal D hb hc ne h₁ h₂ e
    obtain rfl : w = v := D.xinj he
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw hw'
    grind
  have aux (v : V) (hn : D.height a b (D.x v) ≠ D.height a c (D.x v)) :
      D.slope a b ≠ D.slope a c := by
    intro e
    exact hn (by simp [Drawing.height, e])
  rcases lt_or_gt_of_ne (D.xinj.ne hb.ne) with l | l
  · change D.x a < D.x b at l
    have m := l.trans h
    have q := D.slope_ne hb hc l m hbc
    have e : D.y b < D.height a c (D.x b) ↔ D.slope a b < D.slope a c := by
      simpa [D.height_right hb.ne] using (D.height_lt_iff_slope (b := b) (c := c) l)
    rcases q.lt_or_gt with q | q <;>
      simp [angle, Prod.Lex.toLex_lt_toLex, up, side, mark, tick, rayEdge, e, q,
        q.not_gt, h, h.le, h.not_ge, l.not_gt, m.not_gt, l.le, m.le, q.ne, Ne.symm q.ne, twice]
  change D.x b < D.x a at l
  rcases lt_or_gt_of_ne (D.xinj.ne hc.ne) with m | m
  · change D.x a < D.x c at m
    simp [angle, Prod.Lex.toLex_lt_toLex, up, side, mark, tick, rayEdge, h, h.le, h.not_ge,
      l, m.not_gt, l.not_ge, m.le]
  change D.x c < D.x a at m
  have q := aux c (diff c
    (by simp [Span, min_eq_right l.le, max_eq_left l.le, h.le, m.le])
    ⟨min_le_right _ _, le_max_right _ _⟩ hc.ne)
  have e : D.y c < D.height a b (D.x c) ↔ D.slope a b < D.slope a c := by
    conv_lhs => lhs; rw [← D.height_right hc.ne]
    simp only [Drawing.height, add_lt_add_iff_left]
    exact ⟨fun e => lt_of_not_ge fun h' =>
      e.not_ge (mul_le_mul_of_nonpos_left h' (sub_nonpos.mpr m.le)),
      fun e => mul_lt_mul_of_neg_left e (sub_neg.mpr m)⟩
  rcases q.lt_or_gt with q | q <;>
    simp [angle, Prod.Lex.toLex_lt_toLex, up, side, mark, tick, rayEdge, e, q,
      q.not_gt, h, h.le, h.not_ge, l, m, l.not_ge, m.not_ge, q.ne, Ne.symm q.ne, twice]

private theorem angle_eq {a b c : V} (hb : G.Adj a b) (hc : G.Adj a c) (h : b ≠ c) :
    angle D a b ≠ angle D a c ∧
    mark (angle D a b < angle D a c) = up D a b c + up D a c b + side D b c := by
  rcases (D.xinj.ne h).lt_or_gt with l | l
  · exact angle_aux D hb hc l
  obtain ⟨hn, e⟩ := angle_aux D hc hb l
  refine ⟨hn.symm, ?_⟩
  have := mark_lt hn
  have hh := mark_lt (show D.x b ≠ D.x c from D.xinj.ne h)
  unfold side at *
  grind

private theorem side_flip {a b : V} (h : a ≠ b) : side D a b + side D b a = 1 :=
  mark_lt (D.xinj.ne h)

private theorem rank [Fintype V] {α : Type} [LinearOrder α] (f : V → α) :
    ∃ r : V → ℕ, (∀ v, r v < Fintype.card V) ∧ ∀ b c, r b < r c ↔ f b < f c := by
  classical
  refine ⟨fun v => (Finset.univ.filter fun w => f w < f v).card, fun v =>
    Finset.card_lt_card (Finset.filter_ssubset.2 ⟨v, Finset.mem_univ v, lt_irrefl _⟩), ?_⟩
  intro b c
  constructor
  · intro h
    by_contra! e
    exact h.not_ge (Finset.card_le_card (fun v hv =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ v, (Finset.mem_filter.mp hv).2.trans_le e⟩))
  · intro h
    refine Finset.card_lt_card ⟨?_, fun h' => ?_⟩
    · intro w hw
      simp only [Finset.mem_filter] at *
      exact ⟨hw.1, hw.2.trans h⟩
    · have := h' (Finset.mem_filter.mpr ⟨Finset.mem_univ b, h⟩)
      simp at this

-- A boundary vertex carries the parities of the path by which it was exposed.
private structure Boundary (S : Finset V) (F : V → Prop) (x : V → ℕ) (g : V → V → Bit) :
    Prop where
  inj : Function.Injective x
  fixed : ∀ a, a ∉ S → F a
  order : ∀ a ∈ S, F a → ∀ b ∈ S, F b → a ≠ b →
    mark (x a < x b) = g a b + g b a + side D a b
  path : ∀ a ∈ S, F a → ∀ b ∈ S, ∀ c ∈ S, G.Adj b c → a ≠ b → a ≠ c →
    g a b + g a c = up D b c a
  turn : ∀ a ∈ S, F a → ∃ k : Bit, ∃ p : V → Prop,
    (∀ b ∈ S, G.Adj a b → g a b + side D a b = k + mark (p b)) ∧
    ∀ b c, angle D a b < angle D a c → p b → p c

variable {S : Finset V} {F : V → Prop} {x : V → ℕ} {g : V → V → Bit}

private theorem no_cross (H : Boundary D S F x g)
    {a b c d : V} (ha : a ∈ S) (fa : F a) (hb : b ∈ S) (fb : F b)
    (hc : c ∈ S) (fc : F c) (hd : d ∈ S) (fd : F d)
    (hab : G.Adj a b) (hcd : G.Adj c d)
    (e : x a < x c) (f : x c < x b) (i : x b < x d) : False := by
  have ac := ne_of_apply_ne x e.ne
  have ad := ne_of_apply_ne x (e.trans (f.trans i)).ne
  have bc := ne_of_apply_ne x f.ne'
  have bd := ne_of_apply_ne x i.ne
  have p := H.path a ha fa c hc d hd hcd ac ad
  have q := H.path b hb fb c hc d hd hcd bc bd
  have r := H.path c hc fc a ha b hb hab ac.symm bc.symm
  have s := H.path d hd fd a ha b hb hab ad.symm bd.symm
  have w := disjoint D hab hcd ac ad bc bd
  unfold down at w
  have u := H.order a ha fa c hc fc ac
  have v := H.order a ha fa d hd fd ad
  have m := H.order b hb fb c hc fc bc
  have n := H.order b hb fb d hd fd bd
  simp only [mark, tick, e, e.trans (f.trans i), f.not_gt, i, ite_true, ite_false,
    Int.cast_zero, Int.cast_one] at u v m n
  grind

private def Same (x : V → ℕ) (a b c : V) := (x a < x c ↔ x b < x c)

-- A shortest chord enclosing a boundary vertex isolates a removable vertex.
-- Any chord from the interior to the exterior would cross the chosen chord.
private theorem ear (H : Boundary D S F x g) (hne : ∃ a ∈ S, F a) :
    ∃ a ∈ S, F a ∧ ∀ b ∈ S, F b → G.Adj a b → ∀ c ∈ S, F c → c ≠ a → c ≠ b →
      Same x a b c := by
  classical
  let P (n : ℕ) := ∃ a ∈ S, F a ∧ ∃ b ∈ S, F b ∧ G.Adj a b ∧ x b - x a = n ∧
    ∃ c ∈ S, F c ∧ x a < x c ∧ x c < x b
  have alt (a b c : V) (ha : a ∈ S) (fa : F a) (hb : b ∈ S) (fb : F b)
      (hc : c ∈ S) (fc : F c) (hab : G.Adj a b) (hca : c ≠ a) (hcb : c ≠ b)
      (h : ¬ Same x a b c) : ∃ n, P n ∧ n = max (x a) (x b) - min (x a) (x b) := by
    have := H.inj.ne hca
    have := H.inj.ne hcb
    unfold Same at h
    rcases le_total (x a) (x b) with e | e
    · exact ⟨_, ⟨a, ha, fa, b, hb, fb, hab, rfl, c, hc, fc, by omega, by omega⟩, by omega⟩
    · exact ⟨_, ⟨b, hb, fb, a, ha, fa, hab.symm, rfl, c, hc, fc, by omega, by omega⟩,
        by omega⟩
  by_cases h : ∃ n, P n
  · obtain ⟨a, ha, fa, b, hb, fb, hab, he, c, hc, fc, ac, cb⟩ := Nat.find_spec h
    refine ⟨c, hc, fc, ?_⟩
    intro d hd fd hcd v hv fv hvc hvd
    by_contra hn
    obtain ⟨n, hn, en⟩ := alt c d v hc fc hd fd hv fv hcd hvc hvd hn
    have := Nat.find_min' h hn
    rcases lt_or_ge (x d) (x a) with l | l
    · exact no_cross D H hd fd hc fc ha fa hb fb hcd.symm hab l ac cb
    have u : x b < x d := by omega
    exact no_cross D H ha fa hb fb hc fc hd fd hab hcd ac cb u
  · obtain ⟨a, ha, fa⟩ := hne
    refine ⟨a, ha, fa, ?_⟩
    intro b hb fb hab c hc fc hca hcb
    by_contra hn
    obtain ⟨n, hn, -⟩ := alt a b c ha fa hb fb hc fc hab hca hcb hn
    exact h ⟨n, hn⟩

private theorem rotation [Finite V] (H : Boundary D S F x g)
    {a : V} (ha : a ∈ S) (fa : F a) :
    ∃ r : V → ℕ, ∀ b ∈ S, G.Adj a b → ∀ c ∈ S, G.Adj a c → b ≠ c →
      r b ≠ r c ∧ mark (r b < r c) =
        g a c + down D a b c + (g a b + down D a c b) + side D b c := by
  classical
  let instLocalAuto1 := Fintype.ofFinite V
  obtain ⟨k, p, hp, hm⟩ := H.turn a ha fa
  let key (v : V) : ℕ ×ₗ (ℕ ×ₗ ℝ)ᵒᵈ :=
    toLex (if p v then 1 else 0, OrderDual.toDual (angle D a v))
  obtain ⟨r, -, hr⟩ := rank key
  refine ⟨r, ?_⟩
  intro b hb ab c hc ac bc
  obtain ⟨hne, e⟩ := angle_eq D ab ac bc
  have k1 := hp b hb ab
  have k2 := hp c hc ac
  have k3 := side_flip D bc
  unfold down
  have rot : mark (r b < r c) =
      1 + mark (angle D a b < angle D a c) + mark (p b) + mark (p c) := by
    rw [hr]
    rcases hne.lt_or_gt with l | l <;> by_cases u : p b <;> by_cases v : p c <;>
      first | exact (v (hm b c l u)).elim | exact (u (hm c b l v)).elim |
        simp [key, mark, tick, Prod.Lex.toLex_lt_toLex, l, l.not_gt, u, v, twice]
  refine ⟨?_, by grind⟩
  intro eq
  have h1 := mt (hr b c).mpr (not_lt.mpr eq.ge)
  have h2 := mt (hr c b).mpr (not_lt.mpr eq.le)
  have hk := le_antisymm (not_lt.mp h2) (not_lt.mp h1)
  exact hne (congrArg (fun i => OrderDual.ofDual (ofLex i).2) hk)

private theorem place [Finite V] (hx : Function.Injective x) (F : V → Prop) (a : V)
    (r : V → ℕ) : ∃ y : V → ℕ, Function.Injective y ∧
      (∀ b c, F b → F c → (y b < y c ↔ x b < x c)) ∧
      (∀ b c, ¬F b → F c → a ≠ c → (y b < y c ↔ x a < x c)) ∧
      ∀ b c, ¬F b → ¬F c → r b ≠ r c → (y b < y c ↔ r b < r c) := by
  classical
  let instLocalAuto2 := Fintype.ofFinite V
  let key (v : V) : ℕ ×ₗ ℕ ×ₗ ℕ := toLex (if F v then x v else x a, toLex (r v, x v))
  obtain ⟨y, -, hy⟩ := rank key
  refine ⟨y, ?_, ?_, ?_, ?_⟩
  · intro b c eq
    have h1 := mt (hy b c).mpr (not_lt.mpr eq.ge)
    have h2 := mt (hy c b).mpr (not_lt.mpr eq.le)
    exact hx (congrArg (fun i => (ofLex (ofLex i).2).2)
      (le_antisymm (not_lt.mp h2) (not_lt.mp h1)))
  · intro b c hb hc
    by_cases h : b = c
    · simp [h]
    simp [hy, key, Prod.Lex.toLex_lt_toLex, hb, hc, hx.ne h]
  · intro b c hb hc e
    simp [hy, key, Prod.Lex.toLex_lt_toLex, hb, hc, hx.ne e]
  · intro b c hb hc e
    simp [hy, key, Prod.Lex.toLex_lt_toLex, hb, hc, e]

-- Insert newly exposed neighbors at the deleted vertex in their local rotation order.
-- For each new neighbor, extend the old path by the edge from the deleted vertex.
private theorem advance [Finite V] [DecidableEq V] (H : Boundary D S F x g)
    {a : V} (ha : a ∈ S) (fa : F a)
    (earlier : ∀ b ∈ S, F b → G.Adj a b → ∀ c ∈ S, F c → c ≠ a → c ≠ b → Same x a b c) :
    ∃ y j, Boundary D (S.erase a) (fun v => F v ∨ G.Adj a v) y j ∧
      (∀ b c, F b → F c → (y b < y c ↔ x b < x c)) ∧
      ∀ b ∈ S, G.Adj a b → ∀ c ∈ S, F c → c ≠ a → c ≠ b → Same y a b c := by
  classical
  obtain ⟨r, hr⟩ := rotation D H ha fa
  obtain ⟨y, hy, keep, mix, both⟩ := place H.inj F a r
  let j (b c : V) := if F b then g b c else g a c + down D a b c
  have mixed (b c : V) (hb : b ∈ S) (hc : c ∈ S) (fb : ¬F b) (fc : F c)
      (ab : G.Adj a b) (ac : a ≠ c) (bc : b ≠ c) :
      mark (y b < y c) = j b c + j c b + side D b c := by
    rw [mix b c fb fc ac]
    have e := H.order a ha fa c hc fc ac
    have e' := H.path c hc fc a ha b hb ab ac.symm bc.symm
    simp only [j, fb, fc, ite_false, ite_true, down]
    grind
  refine ⟨y, j, ⟨hy, ?_, ?_, ?_, ?_⟩, keep, ?_⟩
  · intro b h
    by_cases e : b = a
    · exact Or.inl (e.symm ▸ fa)
    exact Or.inl (H.fixed b fun hb => h (Finset.mem_erase.mpr ⟨e, hb⟩))
  · intro b hb fb c hc fc bc
    obtain ⟨ba, hb⟩ := Finset.mem_erase.mp hb
    obtain ⟨ca, hc⟩ := Finset.mem_erase.mp hc
    by_cases u : F b
    · by_cases v : F c
      · simp only [keep b c u v, j, u, v, ite_true, H.order b hb u c hc v bc]
      have e := mixed c b hc hb v u (fc.resolve_left v) ba.symm bc.symm
      have := mark_lt (hy.ne bc)
      have := side_flip D bc
      grind
    by_cases v : F c
    · exact mixed b c hb hc u v (fb.resolve_left u) ca.symm bc
    obtain ⟨e, eq⟩ := hr b hb (fb.resolve_left u) c hc (fc.resolve_left v) bc
    simp only [both b c u v e, j, u, v, ite_false, eq]
  · intro b hb fb c hc d hd cd bc bd
    obtain ⟨ba, hb⟩ := Finset.mem_erase.mp hb
    obtain ⟨ca, hc⟩ := Finset.mem_erase.mp hc
    obtain ⟨da, hd⟩ := Finset.mem_erase.mp hd
    by_cases u : F b
    · simpa only [j, u, ite_true] using H.path b hb u c hc d hd cd bc bd
    have e := disjoint D (fb.resolve_left u) cd ca.symm da.symm bc bd
    have e' := H.path a ha fa c hc d hd cd ca.symm da.symm
    simp only [j, u, ite_false]
    grind
  · intro b hb fb
    obtain ⟨ba, hb⟩ := Finset.mem_erase.mp hb
    by_cases u : F b
    · obtain ⟨k, p, hp, hm⟩ := H.turn b hb u
      exact ⟨k, p, fun c hc bc => by
        simpa only [j, u, ite_true] using hp c (Finset.mem_of_mem_erase hc) bc, hm⟩
    have ab := fb.resolve_left u
    refine ⟨g a b, fun c => angle D b a < angle D b c, ?_, fun _ _ h l => l.trans h⟩
    intro c hc bc
    obtain ⟨ca, hc⟩ := Finset.mem_erase.mp hc
    have e := H.path a ha fa b hb c hc bc ba.symm ca.symm
    have v := (angle_eq D ab.symm bc ca.symm).2
    rw [up_symm D ba c] at v
    simp only [j, u, ite_false, down]
    grind
  · intro b hb ab c hc fc ca cb
    unfold Same
    rw [keep a c fa fc]
    by_cases u : F b
    · rw [keep b c u fc]
      exact earlier b hb u ab c hc fc ca cb
    exact (mix b c u fc ca.symm).symm

private theorem start (H : Boundary D S F x g) (hs : S.Nonempty) :
    ∃ F' g', Boundary D S F' x g' ∧ (∀ v, F v → F' v) ∧ ∃ a ∈ S, F' a := by
  classical
  by_cases h : ∃ a ∈ S, F a
  · exact ⟨F, g, H, fun _ => id, h⟩
  push Not at h
  obtain ⟨a, ha, hm⟩ := S.exists_min_image D.x hs
  have lt (b : V) (hb : b ∈ S) (e : a ≠ b) : D.x a < D.x b :=
    lt_of_le_of_ne (hm b hb) (D.xinj.ne e)
  refine ⟨fun b => F b ∨ b = a, fun _ _ => 0,
    ⟨H.inj, fun b hb => Or.inl (H.fixed b hb), ?_, ?_, ?_⟩,
    fun _ => Or.inl, a, ha, Or.inr rfl⟩
  · intro b hb fb c hc fc bc
    exact (bc ((fb.resolve_left (h b hb)).trans (fc.resolve_left (h c hc)).symm)).elim
  · intro v hv fv b hb c hc _ vb vc
    obtain rfl := fv.resolve_left (h v hv)
    simp [up, rayEdge, tick, (lt b hb vb).not_ge, (lt c hc vc).not_ge]
  · intro v hv fv
    obtain rfl := fv.resolve_left (h v hv)
    exact ⟨1, fun _ => False, fun b hb e => by simp [side, mark, tick, lt b hb e.ne],
      fun _ _ _ => id⟩

private def Peels (G : SimpleGraph V) (S : Finset V) (F : V → Prop) (x t : V → ℕ) :=
  ∀ a ∈ S, ∀ b ∈ S, G.Adj a b → t b < t a → ∀ c ∈ S, t c < t a → c ≠ b →
    (F c ∨ ∃ d ∈ S, G.Adj c d ∧ t a < t d) → Same x a b c

private theorem peel [Finite V] (H : Boundary D S F x g) :
    ∃ y t : V → ℕ, Function.Injective y ∧
      (∀ b c, F b → F c → (y b < y c ↔ x b < x c)) ∧
      (∀ b ∈ S, t b ≤ S.card) ∧ Set.InjOn t S ∧ Peels G S F y t := by
  classical
  induction S using Finset.strongInductionOn generalizing F x g with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hs
    · exact ⟨x, x, H.inj, fun _ _ _ _ => Iff.rfl, by simp, by simp, by simp [Peels]⟩
    obtain ⟨L, k, hl, inc, hne⟩ := start D H hs
    obtain ⟨a, ha, fa, hh⟩ := ear D hl hne
    obtain ⟨z, j, hj, keep, step⟩ := advance D hl ha fa hh
    obtain ⟨y, t, hy, st, bound, inj, hp⟩ := ih _ (Finset.erase_ssubset ha) hj
    let u (b : V) := if b = a then S.card else t b
    have ua : u a = S.card := ite_eq_left rfl
    have low (b : V) (hb : b ∈ S) (ba : b ≠ a) : u b < S.card :=
      (show u b = t b from ite_eq_right ba) ▸
        (bound b (Finset.mem_erase.mpr ⟨ba, hb⟩)).trans_lt
          (Finset.card_lt_card (Finset.erase_ssubset ha))
    have le (b : V) (hb : b ∈ S) : u b ≤ S.card := by
      by_cases e : b = a
      · simp [u, e]
      exact (low b hb e).le
    refine ⟨y, u, hy, fun b c fb fc =>
      (st b c (.inl (inc b fb)) (.inl (inc c fc))).trans (keep b c (inc b fb) (inc c fc)),
      le, ?_, ?_⟩
    · intro b hb c hc eq
      by_cases ba : b = a
      · by_contra bc
        subst b
        exact (low c hc (Ne.symm bc)).ne (eq.symm.trans ua)
      by_cases ca : c = a
      · subst c
        exact ((low b hb ba).ne (eq.trans ua)).elim
      exact inj (Finset.mem_erase.mpr ⟨ba, hb⟩) (Finset.mem_erase.mpr ⟨ca, hc⟩)
        (by simpa only [u, ite_eq_right ba, ite_eq_right ca] using eq)
    intro b hb c hc bc cb v hv vb vc h
    have ca : c ≠ a := fun e => (cb.trans_le (le b hb)).ne (e ▸ ua)
    have va : v ≠ a := fun e => (vb.trans_le (le b hb)).ne (e ▸ ua)
    by_cases ba : b = a
    · subst b
      have fv := inc v (h.resolve_right (by
        rintro ⟨d, hd, -, l⟩
        exact l.not_ge ((le d hd).trans ua.ge)))
      unfold Same
      rw [st a v (.inl fa) (.inl fv), st c v (.inr bc) (.inl fv)]
      exact step c hc bc v hv fv va vc
    simp only [u, ite_eq_right ba, ite_eq_right ca, ite_eq_right va] at cb vb
    apply hp b (Finset.mem_erase.mpr ⟨ba, hb⟩) c (Finset.mem_erase.mpr ⟨ca, hc⟩) bc cb
      v (Finset.mem_erase.mpr ⟨va, hv⟩) vb vc
    rcases h with fv | ⟨d, hd, vd, bd⟩
    · exact .inl (.inl (inc v fv))
    by_cases da : d = a
    · subst d
      exact .inl (.inr vd.symm)
    exact .inr ⟨d, Finset.mem_erase.mpr ⟨da, hd⟩, vd,
      by simpa only [u, ite_eq_right ba, ite_eq_right da] using bd⟩

-- At the deletion of a, every edge from a to a remaining vertex b avoids straddling
-- a remaining vertex c that was already exposed by the deletion of some d.
private def Good (G : SimpleGraph V) (x t : V → ℕ) :=
  Function.Injective x ∧ Function.Injective t ∧
    ∀ a b c d, G.Adj a b → G.Adj c d → t b < t a → t c < t a → t a < t d → c ≠ b →
      Same x a b c

private theorem orders [Finite V] (h : G.IsPlanar) : ∃ x t, Good G x t := by
  classical
  let instLocalAuto3 := Fintype.ofFinite V
  cases isEmpty_or_nonempty V with
  | inl h => exact ⟨fun _ => 0, fun _ => 0, Function.injective_of_subsingleton _,
      Function.injective_of_subsingleton _, fun v => isEmptyElim v⟩
  | inr hV =>
    obtain ⟨D⟩ := drawing_of_planar h
    let x (v : V) := (Fintype.equivFin V v).val
    have init : Boundary D Finset.univ (fun _ => False) x (fun _ _ => 0) :=
      ⟨Fin.val_injective.comp (Fintype.equivFin V).injective, by simp, by simp, by simp, by simp⟩
    obtain ⟨y, t, hy, -, -, ht, hp⟩ := peel D init
    exact ⟨y, t, hy, fun _ _ => ht (Finset.mem_univ _) (Finset.mem_univ _),
      fun a b c d ab cd ba ca ad cb => hp a (Finset.mem_univ _) b (Finset.mem_univ _) ab ba
        c (Finset.mem_univ _) ca cb (.inr ⟨d, Finset.mem_univ _, cd, ad⟩)⟩

open SimpleGraph

private abbrev Point := ℝ × ℝ

private def det (a b c : Point) : ℝ :=
  (b.1 - a.1) * c.2 + (c.1 - b.1) * a.2 + (a.1 - c.1) * b.2

private theorem line_zero {c d p : Point} (h : p ∈ Segment c d) : det c p d = 0 := by
  obtain ⟨u, -, -, hx, hy⟩ := h
  unfold det
  rw [hx, hy]
  ring

private theorem meeting {a b c d p : Point} (h : p ∈ Segment a b) (k : p ∈ Segment c d)
    (signs : det c a d * det c b d ≥ 0)
    (nz : (det c a d ≠ 0 ∨ det c b d ≠ 0))
    (za : det c a d = 0 → a ∈ ({c, d} : Set Point))
    (zb : det c b d = 0 → b ∈ ({c, d} : Set Point)) :
    p ∈ ({a, b} : Set Point) ∩ {c, d} := by
  obtain ⟨u, hu, hu', hx, hy⟩ := h
  have eq : (1 - u) * det c a d + u * det c b d = 0 := by
    rw [← line_zero k]
    unfold det
    rw [hx, hy]
    ring
  rcases hu.eq_or_lt with e | l
  · subst u
    have : p = a := Prod.ext (by simpa using hx) (by simpa using hy)
    rw [this]
    exact ⟨by simp, za (by simpa using eq)⟩
  rcases hu'.eq_or_lt with e | r
  · subst u
    have : p = b := Prod.ext (by simpa using hx) (by simpa using hy)
    rw [this]
    exact ⟨by simp, zb (by simpa using eq)⟩
  exfalso
  rcases nz with n | n
  · have v := mul_pos (sub_pos.mpr r) (sq_pos_of_ne_zero n)
    have w := mul_nonneg hu signs
    linarith only [v, w, congrArg (· * det c a d) eq]
  · have v := mul_pos l (sq_pos_of_ne_zero n)
    have w := mul_nonneg (sub_nonneg.mpr hu') signs
    linarith only [v, w, congrArg (· * det c b d) eq]

private theorem reverse_segment (a b : Point) : Segment a b = Segment b a := by
  have aux (a b : Point) : Segment a b ⊆ Segment b a := by
    rintro p ⟨u, hu, hu', hx, hy⟩
    exact ⟨1 - u, by linarith, by linarith, by rw [hx]; ring, by rw [hy]; ring⟩
  exact Set.Subset.antisymm (aux a b) (aux b a)

private theorem vertical {a b p : Point} (h : p ∈ Segment a b) (e : b.2 ≤ a.2) :
    b.2 ≤ p.2 ∧ p.2 ≤ a.2 := by
  obtain ⟨u, hu, hu', -, hy⟩ := h
  constructor <;> nlinarith

-- Let d be a highest endpoint. Below d, the side of the line cd is determined by
-- horizontal order relative to c. The order condition puts a and b on the same side
-- whenever the two vertical ranges overlap and the endpoints are distinct.
private theorem separate {t : V → ℕ} (h : Good G x t) (f : V → Point)
    (inc : ∀ u v, t u < t v → (f u).2 < (f v).2)
    (pos : ∀ u v w, t u < t w → t v < t w → x u < x v → 0 < det (f u) (f v) (f w))
    {a b c d : V} (ab : G.Adj a b) (cd : G.Adj c d)
    (ne : ({a, b} : Set V) ≠ {c, d})
    (ba : t b < t a) (dc : t c < t d) (ad : t a ≤ t d) :
    Segment (f a) (f b) ∩ Segment (f c) (f d) ⊆
      ({f a, f b} : Set Point) ∩ {f c, f d} := by
  rintro p ⟨hp, hq⟩
  have sign (v : V) (vd : t v < t d) (cv : c ≠ v) :
      (x c < x v → 0 < det (f c) (f v) (f d)) ∧
      (x v < x c → det (f c) (f v) (f d) < 0) ∧ det (f c) (f v) (f d) ≠ 0 := by
    have l := pos c v d dc vd
    have r (e : x v < x c) : det (f c) (f v) (f d) < 0 := by
      have := pos v c d vd dc e
      unfold det at *
      linarith only [this]
    exact ⟨l, r, (h.1.ne cv).lt_or_gt.elim (fun e => (l e).ne') (fun e => (r e).ne)⟩
  have bd := ba.trans_le ad
  by_cases cb : c = b
  · subst c
    have lt := lt_of_le_of_ne ad fun eq => ne (by rw [h.2.1 eq, Set.pair_comm])
    have n := (sign a lt ab.ne.symm).2.2
    exact meeting hp hq (by unfold det; apply le_of_eq; ring) (.inl n)
      (fun e => (n e).elim) (by simp)
  obtain ⟨lb, rb, nb⟩ := sign b bd cb
  refine meeting hp hq ?_ (.inr nb) ?_ (fun e => (nb e).elim)
  · rcases ad.eq_or_lt with eq | lt
    · rw [h.2.1 eq]
      unfold det; apply le_of_eq; ring
    rcases lt_trichotomy (t c) (t a) with ca | ca | ca
    · obtain ⟨la, ra, -⟩ := sign a lt (ne_of_apply_ne t ca.ne)
      have same := h.2.2 a b c d ab cd ba ca lt cb
      rcases (h.1.ne cb).lt_or_gt with l | l
      · have k : x c < x a := lt_of_le_of_ne (not_lt.mp (mt same.mp l.not_gt))
          (h.1.ne (ne_of_apply_ne t ca.ne))
        exact mul_nonneg (la k).le (lb l).le
      exact mul_nonneg_of_nonpos_of_nonpos (ra (same.mpr l)).le (rb l).le
    · rw [h.2.1 ca]
      unfold det; apply le_of_eq; ring
    · exact ((inc a c ca).not_ge
        ((vertical (reverse_segment _ _ ▸ hq : p ∈ Segment (f d) (f c)) (inc c d dc).le).1.trans
          (vertical hp (inc b a ba).le).2)).elim
  · intro e
    by_cases ac : c = a
    · simp [ac]
    rcases ad.eq_or_lt with eq | lt
    · simp [h.2.1 eq]
    exact ((sign a lt ac).2.2 e).elim

-- A sufficiently large base makes the term containing the highest ordinate dominate
-- the other two terms in the determinant. The verifier never computes these powers.
private theorem planar [Finite V] {t : V → ℕ} (h : Good G x t) : G.IsPlanar := by
  classical
  let instLocalAuto4 := Fintype.ofFinite V
  let M : ℝ := (Finset.univ.sup x : ℕ) + (1 : ℝ)
  have hm : 0 < M := by unfold M; positivity
  let B := 2 * M + 1
  have hb : 1 < B := by unfold B; linarith
  let f (v : V) : Point := (x v, B ^ t v)
  have inc (u v : V) (e : t u < t v) : (f u).2 < (f v).2 :=
    pow_lt_pow_right₀ hb e
  have inj : Function.Injective f := by
    intro u v e
    apply h.1
    have : (x u : ℝ) = x v := congrArg Prod.fst e
    exact_mod_cast this
  have bound (u v : V) : -M ≤ (f u).1 - (f v).1 := by
    have hv : (x v : ℝ) ≤ (Finset.univ.sup x : ℕ) := by
      exact_mod_cast Finset.le_sup (f := x) (Finset.mem_univ v)
    change -M ≤ (x u : ℝ) - x v
    unfold M
    linarith [Nat.cast_nonneg (α := ℝ) (x u)]
  have pos (u v w : V) (uw : t u < t w) (vw : t v < t w) (uv : x u < x v) :
      0 < det (f u) (f v) (f w) := by
    have hy (z : V) : 0 < (f z).2 := pow_pos (by linarith : 0 < B) _
    have gap (z : V) (zw : t z < t w) : B * (f z).2 ≤ (f w).2 := by
      change B * B ^ t z ≤ B ^ t w
      rw [← pow_succ']
      exact pow_le_pow_right₀ hb.le zw
    have dx : 1 ≤ (f v).1 - (f u).1 := by
      rw [le_sub_iff_add_le']
      change (x u : ℝ) + 1 ≤ x v
      exact_mod_cast uv
    have l := mul_le_mul_of_nonneg_right dx (hy w).le
    have m := mul_le_mul_of_nonneg_right (bound w v) (hy u).le
    have r := mul_le_mul_of_nonneg_right (bound u w) (hy v).le
    unfold det
    have gu := gap u uw
    have gv := gap v vw
    unfold B at gu gv
    linarith only [l, m, r, gu, gv, hy u, hy v]
  refine .inr ⟨f, inj, fun _ _ e => inj.ne e.ne, ?_⟩
  suffices ∀ {a b c d}, G.Adj a b → G.Adj c d → ({a, b} : Set V) ≠ {c, d} →
      t b < t a → t c < t d → Segment (f a) (f b) ∩ Segment (f c) (f d) ⊆
        ({f a, f b} : Set Point) ∩ {f c, f d} by
    intro a b c d ab cd ne
    rcases (h.2.1.ne ab.ne).lt_or_gt with l | l <;>
      rcases (h.2.1.ne cd.ne).lt_or_gt with r | r
    · rw [reverse_segment (f a), Set.pair_comm (f a)]
      exact this ab.symm cd (by rwa [Set.pair_comm b]) l r
    · rw [reverse_segment (f a), Set.pair_comm (f a), reverse_segment (f c),
        Set.pair_comm (f c)]
      exact this ab.symm cd.symm (by rwa [Set.pair_comm b, Set.pair_comm d]) l r
    · exact this ab cd ne l r
    · rw [reverse_segment (f c), Set.pair_comm (f c)]
      exact this ab cd.symm (by rwa [Set.pair_comm d]) l r
  intro a b c d ab cd ne ba dc
  rcases le_total (t a) (t d) with l | l
  · exact separate h f inc pos ab cd ne ba dc l
  rw [Set.inter_comm, Set.inter_comm ({f a, f b} : Set Point), reverse_segment (f c),
    reverse_segment (f a), Set.pair_comm (f c), Set.pair_comm (f a)]
  exact separate h f inc pos cd.symm ab.symm (by
    rw [Set.pair_comm d, Set.pair_comm b]; exact ne.symm) dc ba l

open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding
open GraphColoring.Verification (ok sound complete witness_length_le)

private abbrev Edges := List (ℕ × ℕ)
private abbrev Input := PlanarDegreeFourThreeColorabilityInstance
private abbrev Cert := Edges × List ℕ × List ℕ

private def arcs (E : Edges) := E ++ E.map Prod.swap

private def ends (E : Edges) := (arcs E).map Prod.fst

private def row (E : Edges) (v : ℕ) :=
  (arcs E).filter fun e => decide (e.1 = v)

private def label (L : List ℕ) (v : ℕ) := (L.filter fun a => decide (a = v)).length

private def Fits (E : Edges) (X T : List ℕ) : Prop :=
  (∀ v ∈ ends E, (row E v).length < 5) ∧
  (∀ v ∈ ends E, ∀ w ∈ ends E, v ≠ w →
    label X v ≠ label X w ∧ label T v ≠ label T w) ∧
  ∀ e ∈ arcs E, ∀ f ∈ arcs E,
    label T e.2 < label T e.1 → label T f.1 < label T e.1 →
    label T e.1 < label T f.2 → f.1 ≠ e.2 → Same (label X) e.1 e.2 f.1

private def Pass (z : Input × Cert) : Prop :=
  ok z.1.1 3 z.1.2 z.2.1 = true ∧ Fits z.1.2 z.2.2.1 z.2.2.2

variable {n : ℕ} {E : Edges}

private theorem arc {u v : ℕ} :
    (u, v) ∈ arcs E ↔ (u, v) ∈ E ∨ (v, u) ∈ E := by
  simp only [arcs, List.mem_append, List.mem_map]
  exact or_congr Iff.rfl ⟨by rintro ⟨⟨a, b⟩, h, e⟩; cases e; exact h,
    fun h => ⟨(v, u), h, rfl⟩⟩

private theorem on_arc {u v : ℕ} (h : (u, v) ∈ arcs E) :
    u ∈ ends E ∧ v ∈ ends E :=
  ⟨List.mem_map.mpr ⟨_, h, rfl⟩, List.mem_map.mpr ⟨(v, u), arc.mpr (arc.mp h).symm, rfl⟩⟩

private theorem valid (hw : GraphColoring.WellFormed (n, E, 3))
    {u v : ℕ} (h : (u, v) ∈ arcs E) : u < n ∧ v < n ∧ u ≠ v := by
  rcases arc.mp h with h | h
  · obtain ⟨a, b, c,-⟩ := hw.2 _ h
    exact ⟨a, b, c⟩
  obtain ⟨a, b, c,-⟩ := hw.2 _ h
  exact ⟨b, a, Ne.symm c⟩

private theorem end_lt (hw : GraphColoring.WellFormed (n, E, 3))
    {v : ℕ} (h : v ∈ ends E) : v < n := by
  obtain ⟨⟨a, b⟩, he, rfl⟩ := List.mem_map.mp h
  exact (valid hw he).1

private theorem row_card (hw : GraphColoring.WellFormed (n, E, 3)) (v : Fin n) :
    ((Graph (n, E)).neighborSet v).ncard = (row E v).length := by
  have nd : (arcs E).Nodup := by
    refine List.nodup_append.mpr ⟨hw.1, hw.1.map Prod.swap_injective, ?_⟩
    rintro e he _ h rfl
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
    exact (hw.2 p hp).2.2.2 he
  let g (u : Fin n) := (v.val, u.val)
  have hg : Function.Injective g := fun _ _ e => Fin.ext (congrArg Prod.snd e)
  have eq : g '' (Graph (n, E)).neighborSet v = ↑(row E v).toFinset := by
    ext ⟨a, b⟩
    rw [Finset.mem_coe, List.mem_toFinset, row, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨u, hu, eu⟩
      rw [← eu]
      exact ⟨arc.mpr ((show (Graph (n, E)).Adj v u from hu).2), rfl⟩
    · rintro ⟨h, e⟩
      change a = v.val at e
      subst a
      obtain ⟨-, hb, ne⟩ := valid hw h
      exact ⟨⟨b, hb⟩, ⟨fun e => ne (congrArg Fin.val e), arc.mp h⟩, rfl⟩
  rw [← Set.ncard_image_of_injective _ hg, eq, Set.ncard_coe_finset]
  exact List.toFinset_card_of_nodup (nd.filter _)

-- Isolated vertices receive distinct odd labels, leaving all edge comparisons intact.
private def extend (E : Edges) (L : List ℕ) (v : Fin n) :=
  if v.val ∈ ends E then 2 * label L v.val else 2 * v.val + 1

private theorem extended {L : List ℕ}
    (h : ∀ v ∈ ends E, ∀ w ∈ ends E, v ≠ w → label L v ≠ label L w) :
    Function.Injective (extend (n := n) E L) := by
  intro a b eq
  by_contra ab
  have ne : a.val ≠ b.val := mt Fin.ext ab
  unfold extend at eq
  split_ifs at eq with ha hb hb
  · exact h _ ha _ hb ne (by omega)
  all_goals omega

private theorem pass_sound {C : Edges} {X T : List ℕ} (h : Pass ((n, E), C, X, T)) :
    WellFormed (n, E) ∧ PlanarDegreeFourThreeColorabilityFeasible (n, E) := by
  obtain ⟨hw, col⟩ := sound (n := n) (K := 3) (es := E) (cs := C) h.1
  obtain ⟨deg, inj, chk⟩ : Fits E X T := h.2
  refine ⟨⟨hw, planar (x := extend E X) (t := extend E T) ⟨extended ?_, extended ?_, ?_⟩,
    ?_⟩, col⟩
  · exact fun v hv w hw ne => (inj v hv w hw ne).1
  · exact fun v hv w hw ne => (inj v hv w hw ne).2
  · intro a b c d ab cd
    have e : (a.val, b.val) ∈ arcs E := arc.mpr ab.2
    have f : (c.val, d.val) ∈ arcs E := arc.mpr cd.2
    obtain ⟨ha, hb⟩ := on_arc e
    obtain ⟨hc, hd⟩ := on_arc f
    simp only [Same, extend, ha, hb, hc, hd, ite_true, Nat.mul_lt_mul_left (by decide : 0 < 2)]
    exact fun ba ca ad cb => chk _ e _ f ba ca ad (mt Fin.ext cb)
  · intro v
    rw [row_card hw]
    by_cases hv : v.val ∈ ends E
    · exact Nat.le_of_lt_succ (deg _ hv)
    have hr : row E v = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro e he
      obtain ⟨ha, eq⟩ := List.mem_filter.mp he
      exact hv (List.mem_map.mpr ⟨e, ha, of_decide_eq_true eq⟩)
    rw [hr]
    decide

-- Multiplicity encodes the rank of each non-isolated vertex.
private theorem table (S : Finset ℕ) (f : ℕ → ℕ) :
    ∃ L : List ℕ, L.length ≤ S.card * S.card ∧ (∀ v ∈ L, v ∈ S) ∧
    ∀ v ∈ S, ∀ w ∈ S, label L v < label L w ↔ f v < f w := by
  classical
  obtain ⟨r, hr, cmp⟩ := rank (fun v : S => f v)
  let k (v : ℕ) := if h : v ∈ S then r ⟨v, h⟩ else 0
  have aux (l : List ℕ) (nd : l.Nodup) (sub : ∀ v ∈ l, v ∈ S) :
      ∃ L : List ℕ, L.length ≤ l.length * S.card ∧ (∀ v ∈ L, v ∈ l) ∧
        ∀ v ∈ l, label L v = k v := by
    induction l with
    | nil => exact ⟨[], by simp⟩
    | cons u l ih =>
      obtain ⟨hu, nd⟩ := List.nodup_cons.mp nd
      obtain ⟨L, len, mem, eq⟩ := ih nd (fun v h => sub v (.tail _ h))
      refine ⟨List.replicate (k u) u ++ L, ?_, ?_, ?_⟩
      · have b := sub u (.head _)
        have ku : k u ≤ S.card := by simpa [k, b] using (hr ⟨u, b⟩).le
        rw [List.length_append, List.length_replicate, List.length_cons, Nat.add_mul]
        omega
      · intro v hv
        rcases List.mem_append.mp hv with h | h
        · exact List.mem_cons.mpr (.inl (List.eq_of_mem_replicate h))
        exact .tail _ (mem v h)
      · intro v hv
        rcases List.mem_cons.mp hv with rfl | h
        · have z : (L.filter fun a => decide (a = v)) = [] := by
            simp only [List.filter_eq_nil_iff, decide_eq_true_eq]
            exact fun w hw e => hu (e ▸ mem w hw)
          simp [label, z]
        · have ne : u ≠ v := fun e => hu (e.symm ▸ h)
          simpa [label, List.filter_replicate, ne] using eq v h
  obtain ⟨L, len, mem, eq⟩ := aux S.toList S.nodup_toList (by simp)
  refine ⟨L, by simpa using len, fun v h => Finset.mem_toList.mp (mem v h), ?_⟩
  intro v hv w hw
  rw [eq v (Finset.mem_toList.mpr hv), eq w (Finset.mem_toList.mpr hw)]
  simpa [k, hv, hw] using cmp ⟨v, hv⟩ ⟨w, hw⟩

private theorem record {s : List Bool} (hs : bitDecode s = some (n, E))
    (hw : GraphColoring.WellFormed (n, E, 3)) (f : Fin n → ℕ) (hf : Function.Injective f) :
    ∃ L : List ℕ, (bitEncode L).length ≤ (2 * s.length) ^ 2 * (2 * s.length + 3) ∧
      (∀ a ∈ ends E, ∀ b ∈ ends E, a ≠ b → label L a ≠ label L b) ∧
      ∀ a b : Fin n, a.val ∈ ends E → b.val ∈ ends E →
        (label L a.val < label L b.val ↔ f a < f b) := by
  let g (v : ℕ) := if h : v < n then f ⟨v, h⟩ else 0
  obtain ⟨L, len, sub, cmp⟩ := table (ends E).toFinset g
  have rel (a b : Fin n) (ha : a.val ∈ ends E) (hb : b.val ∈ ends E) :
      label L a.val < label L b.val ↔ f a < f b := by
    simpa [g] using cmp _ (List.mem_toFinset.mpr ha) _ (List.mem_toFinset.mpr hb)
  refine ⟨L, ?_, ?_, rel⟩
  · have he := decoded_snd_list_length_le hs
    have card : (ends E).toFinset.card ≤ 2 * s.length := by
      refine (List.toFinset_card_le _).trans ?_
      simp only [ends, arcs, List.length_map, List.length_append]
      omega
    have size : n.size ≤ s.length + 1 := by
      obtain ⟨p, r, rfl, hp, -⟩ := decoded_pair_parts hs
      rw [GraphColoring.Verification.Top.decode_nat] at hp
      have h := Cslib.Complexity.FramedCNF.length_normalizeNat_le p
      rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
        BinaryNatEncoding.length_encodeNat, Option.some.inj hp] at h
      rw [List.length_append, length_delimit]
      omega
    have bound (a : ℕ) (ha : a ∈ L) : a.size ≤ s.length + 1 :=
      Nat.size_le.mpr ((end_lt hw (List.mem_toFinset.mp (sub a ha))).trans (Nat.size_le.mp size))
    refine (list_nat_encode_length_le L _ bound).trans (Nat.mul_le_mul ?_ (by omega))
    rw [sq]
    exact len.trans (Nat.mul_le_mul card card)
  · intro a ha b hb ne
    let u : Fin n := ⟨a, end_lt hw ha⟩
    let v : Fin n := ⟨b, end_lt hw hb⟩
    rcases (hf.ne (show u ≠ v from fun e => ne (congrArg Fin.val e))).lt_or_gt with l | l
    · exact ((rel u v ha hb).mpr l).ne
    exact ((rel v u hb ha).mpr l).ne'

private theorem pass_complete {s : List Bool} (hs : bitDecode s = some (n, E))
    (hw : WellFormed (n, E)) (hc : PlanarDegreeFourThreeColorabilityFeasible (n, E)) :
    ∃ W : Cert, (bitEncode W).length ≤ 100 * (s.length + 1) ^ 3 ∧ Pass ((n, E), W) := by
  have wf : GraphColoring.WellFormed (n, E, 3) := hw.1
  obtain ⟨C, col, len, bnd⟩ := complete wf hc
  obtain ⟨X, T, ix, it, chk⟩ := orders hw.2.1
  obtain ⟨A, la, ia, ra⟩ := record hs wf X ix
  obtain ⟨B, lb, ib, rb⟩ := record hs wf T it
  refine ⟨(C, A, B), ?_, col, ?_, fun a ha b hb ne => ⟨ia a ha b hb ne, ib a ha b hb ne⟩, ?_⟩
  · have he := decoded_snd_list_length_le hs
    have lc : (bitEncode C).length ≤ s.length * (6 * (2 * s.length) + 3) :=
      (witness_length_le C _ bnd).trans (Nat.mul_le_mul (len.le.trans he) (by omega))
    simp only [PolyRaw.encode_pair, List.length_append, length_delimit]
    nlinarith only [la, lb, lc, Nat.zero_le s.length, Nat.zero_le (s.length ^ 2),
      Nat.zero_le (s.length ^ 3)]
  · intro v hv
    let u : Fin n := ⟨v, end_lt wf hv⟩
    exact Nat.lt_succ_of_le ((row_card wf u).symm.le.trans (hw.2.2 u))
  · rintro ⟨a, b⟩ ab ⟨c, d⟩ cd
    obtain ⟨ha, hb, nab⟩ := valid wf ab
    obtain ⟨hc, hd, ncd⟩ := valid wf cd
    obtain ⟨ea, eb⟩ := on_arc ab
    obtain ⟨ec, ed⟩ := on_arc cd
    let u : Fin n := ⟨a, ha⟩
    let v : Fin n := ⟨b, hb⟩
    let w : Fin n := ⟨c, hc⟩
    let z : Fin n := ⟨d, hd⟩
    intro ba ca ad cb
    have h := chk u v w z ⟨fun e => nab (congrArg Fin.val e), arc.mp ab⟩
      ⟨fun e => ncd (congrArg Fin.val e), arc.mp cd⟩ ((rb v u eb ea).mp ba)
      ((rb w u ec ea).mp ca) ((rb u z ea ed).mp ad) (fun e => cb (congrArg Fin.val e))
    exact (ra u w ea ec).trans (Iff.trans h (ra v w eb ec).symm)

open PolyRaw FrameLoop

section Checks

variable {α β : Type} [BitstringEncoding α] [BitstringEncoding β]

private def Fast (P : α → Prop) :=
  ∃ b : α → Bool, PolyRaw b ∧ ∀ a, b a = true ↔ P a

variable {P Q : α → Prop} {f g : α → ℕ}

private theorem bothFast (p : Fast P) (q : Fast Q) : Fast fun a => P a ∧ Q a := by
  obtain ⟨b, hb, eb⟩ := p
  obtain ⟨c, hc, ec⟩ := q
  exact ⟨_, boolOp Bool.and hb hc, fun a => by simp [eb, ec]⟩

private theorem impFast (p : Fast P) (q : Fast Q) : Fast fun a => P a → Q a := by
  obtain ⟨b, hb, eb⟩ := p
  obtain ⟨c, hc, ec⟩ := q
  refine ⟨_, boolOp (fun i j => !i || j) hb hc, fun a => ?_⟩
  dsimp only
  rw [← eb, ← ec]
  cases b a <;> simp

private theorem iffFast (p : Fast P) (q : Fast Q) : Fast fun a => P a ↔ Q a := by
  obtain ⟨b, hb, eb⟩ := p
  obtain ⟨c, hc, ec⟩ := q
  refine ⟨_, boolOp (· == ·) hb hc, fun a => ?_⟩
  dsimp only
  rw [← eb, ← ec]
  cases b a <;> cases c a <;> decide

private theorem ltFast (p : PolyRaw f) (q : PolyRaw g) : Fast fun a => f a < g a :=
  ⟨_, (p.pair q).comp natLt, fun _ => by simp⟩

private theorem neFast (p : PolyRaw f) (q : PolyRaw g) : Fast fun a => f a ≠ g a :=
  ⟨_, ((p.pair q).comp natEq).ite (const false) (const true), fun a => by simp⟩

private theorem sublistRaw {L : α → List β} {b : α → β → Bool} (hl : PolyRaw L)
    (hb : PolyRaw (fun z : α × β => b z.1 z.2)) :
    PolyRaw fun a => (L a).filter (b a) := by
  have h := listFlatMap (f := fun a y => if b a y then [y] else []) hl
    (hb.ite snd.singleton nil)
  apply h.congr
  intro a
  induction L a with
  | nil => rfl
  | cons y ys ih => cases hy : b a y <;> simp [hy, ih]

private theorem allFast {L : α → List β} {R : α → β → Prop} (hl : PolyRaw L)
    (hr : Fast (fun z : α × β => R z.1 z.2)) : Fast fun a => ∀ y ∈ L a, R a y := by
  obtain ⟨b, hb, eb⟩ := hr
  have bad := sublistRaw (b := fun a y => !b (a, y)) hl (hb.ite (const false) (const true)
    |>.congr (by intro z; cases b z <;> simp))
  refine ⟨_, ((bad.comp PolyRaw.length).pair (const 0)).comp natEq, fun a => ?_⟩
  simp only [decide_eq_true_eq, List.length_eq_zero_iff, List.filter_eq_nil_iff]
  exact forall_congr' fun y => forall_congr' fun _ => by
    rw [← show b (a, y) = true ↔ R a y from eb (a, y)]
    cases b (a, y) <;> decide

private theorem labelRaw {L : α → List ℕ} (hl : PolyRaw L) (hf : PolyRaw f) :
    PolyRaw fun z => label (L z) (f z) :=
  (sublistRaw (b := fun a y => decide (y = f a)) hl
    ((snd.pair (fst.comp hf)).comp natEq)).comp PolyRaw.length

private theorem arcsRaw {E : α → Edges} (h : PolyRaw E) : PolyRaw fun a => arcs (E a) :=
  h.append (listMap (f := fun _ e => (e.2, e.1)) h ((snd.comp snd).pair (snd.comp fst)))

private theorem endsRaw {E : α → Edges} (h : PolyRaw E) : PolyRaw fun a => ends (E a) :=
  listMap (f := fun _ (e : ℕ × ℕ) => e.1) (arcsRaw h) (snd.comp fst)

private theorem rowRaw {E : α → Edges} (h : PolyRaw E) (hf : PolyRaw f) :
    PolyRaw fun a => (row (E a) (f a)).length :=
  (sublistRaw (b := fun a (e : ℕ × ℕ) => decide (e.1 = f a)) (arcsRaw h)
    (((snd.comp fst).pair (fst.comp hf)).comp natEq)).comp PolyRaw.length

end Checks

private abbrev Data := Input × Cert

private theorem fitsFast :
    Fast fun z : Data => Fits z.1.2 z.2.2.1 z.2.2.2 := by
  have he : PolyRaw (fun z : Data => z.1.2) := fst.comp snd
  have hx : PolyRaw (fun z : Data => z.2.2.1) := (snd.comp snd).comp fst
  have ht : PolyRaw (fun z : Data => z.2.2.2) := (snd.comp snd).comp snd
  unfold Fits
  refine bothFast ?_ (bothFast ?_ ?_)
  · refine allFast (endsRaw he) ?_
    exact ltFast (rowRaw (fst.comp he) snd) (const 5)
  · refine allFast (endsRaw he) ?_
    refine allFast (endsRaw (fst.comp he)) ?_
    have x : PolyRaw (fun z : (Data × ℕ) × ℕ => z.1.1.2.2.1) :=
      fst.comp (fst.comp hx)
    have t : PolyRaw (fun z : (Data × ℕ) × ℕ => z.1.1.2.2.2) :=
      fst.comp (fst.comp ht)
    exact impFast (neFast (fst.comp snd) snd) (bothFast
      (neFast (labelRaw x (fst.comp snd)) (labelRaw x snd))
      (neFast (labelRaw t (fst.comp snd)) (labelRaw t snd)))
  · refine allFast (arcsRaw he) ?_
    refine allFast (arcsRaw (fst.comp he)) ?_
    let Z := (Data × (ℕ × ℕ)) × (ℕ × ℕ)
    have x : PolyRaw (fun z : Z => z.1.1.2.2.1) := fst.comp (fst.comp hx)
    have t : PolyRaw (fun z : Z => z.1.1.2.2.2) := fst.comp (fst.comp ht)
    have a : PolyRaw (fun z : Z => z.1.2.1) := (fst.comp snd).comp fst
    have b : PolyRaw (fun z : Z => z.1.2.2) := (fst.comp snd).comp snd
    have c : PolyRaw (fun z : Z => z.2.1) := snd.comp fst
    have d : PolyRaw (fun z : Z => z.2.2) := snd.comp snd
    exact impFast (ltFast (labelRaw t b) (labelRaw t a))
      (impFast (ltFast (labelRaw t c) (labelRaw t a))
        (impFast (ltFast (labelRaw t a) (labelRaw t d))
          (impFast (neFast c b) (iffFast (ltFast (labelRaw x a) (labelRaw x c))
            (ltFast (labelRaw x b) (labelRaw x c))))))

open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyEncode polyFromRaw)
open GraphColoring.Verification (gcCheck isPolyTime_gcCheck)

private theorem passFast : Fast Pass := by
  have inst : PolyRaw (fun z : Data => (z.1.1, z.1.2, (3 : ℕ))) :=
    (fst.comp fst).pair ((fst.comp snd).pair (const 3))
  have colors : PolyRaw (fun z : Data => z.2.1) := snd.comp fst
  obtain ⟨F, hf, ef⟩ := inst
  obtain ⟨C, hc, ec⟩ := colors
  unfold Pass
  refine bothFast ?_ fitsFast
  refine ⟨fun z => ok z.1.1 3 z.1.2 z.2.1, ?_, fun _ => Iff.rfl⟩
  refine ⟨_, ((StreamScan.polyPair hf hc).comp isPolyTime_gcCheck).comp polyEncode, ?_⟩
  intro z
  simp only [Function.comp_apply, ef, ec, gcCheck, bitDecode_bitEncode]

private theorem verifier_exists :
    ∃ R : List Bool × List Bool → Bool, IsPolyTime R ∧
      ∀ u w, R (u, w) = true ↔ ∃ i W, bitDecode u = some i ∧ bitDecode w = some W ∧
        Pass (i, W) := by
  obtain ⟨b, hb, eb⟩ := passFast
  have ce := polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat)
  have cn := polyCanonical_list polyCanonical_nat
  have de := polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have dn := polyDecodable_list polyDecodable_nat
  have can : PolyCanonical Data := polyCanonical_prod (polyCanonical_prod polyCanonical_nat ce)
    (polyCanonical_prod ce (polyCanonical_prod cn cn))
  have dec : PolyDecodable Data := polyDecodable_prod (polyDecodable_prod polyDecodable_nat de)
    (polyDecodable_prod de (polyDecodable_prod dn dn))
  let run (s : List Bool) := (bitDecode (α := Data) s).elim false b
  have hr : IsPolyTime run := decodeElim can dec hb false
  refine ⟨fun p => run (delimit p.1 ++ p.2), ?_, ?_⟩
  · have strip : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
    have raw := polyPack (polyFirstFrame.comp strip) (polyAfterFrame.comp strip)
    exact polyFromRaw (raw.comp hr) fun p => by
      simp only [encode_prod, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
        StreamScan.unframeBits_encode]
  · intro u w
    dsimp only [run, Data]
    rw [GraphColoring.Verification.Top.decode_delimit_append]
    cases hi : bitDecode (α := Input) u <;> cases hw : bitDecode (α := Cert) w <;>
      simp [eb]

end

open MetaMathlibExt.BitstringEncoding

/-- **PLANAR GRAPH 3-COLORABILITY (maximum degree 4) belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem planarDegreeFourThreeColorability_mem_NP :
    planarDegreeFourThreeColorabilityDec ∈ Cslib.Complexity.NP := by
  obtain ⟨R, hr, spec⟩ := verifier_exists
  refine ⟨Polynomial.C 100 * (Polynomial.X + 1) ^ 3, R, hr, fun s => ?_⟩
  cases hs : bitDecode (α := Input) s with
  | none => simp [planarDegreeFourThreeColorabilityDec, hs, spec]
  | some i =>
    obtain ⟨n, E⟩ := i
    simp only [planarDegreeFourThreeColorabilityDec, hs, decide_eq_true_eq, spec,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_one]
    constructor
    · rintro ⟨hw, hc⟩
      obtain ⟨W, len, h⟩ := pass_complete hs hw hc
      exact ⟨bitEncode W, len, _, W, rfl, bitDecode_bitEncode W, h⟩
    · rintro ⟨_, -, i, ⟨C, X, T⟩, e, -, h⟩
      cases Option.some.inj e
      exact pass_sound h

end MetaMathlibExt.Complexity.NPComplete.PlanarDegreeFourThreeColorability
