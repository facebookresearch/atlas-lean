/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MinimumMaximalMatchingPlanarDegreeThreeDefs
import CSLibExt.Complexity.NPComplete.DirectedTwoDisjointConnectingPathsMemNP
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import MathlibExt.Combinatorics.Graph.FiveColorDrawing
import Mathlib.Data.Fin.VecNotation
import Mathlib.Order.CountableDenseLinearOrder
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# MINIMUM MAXIMAL MATCHING on planar graphs of maximum degree 3 belongs to NP

INSTANCE: a graph `G = (V, E)` that is planar and has maximum degree at most 3, and a positive
integer `K ≤ |E|`. QUESTION: is there a maximal matching `E'` with `|E'| ≤ K`?

This module proves that the decision problem belongs to `Cslib.Complexity.NP`. A certificate
consists of rows and a list of edges. The edges form a maximal matching of at most `K` edges. There
is a row for each end of each edge of `G`. It holds the vertex, three ranks of the vertex, and three
slots that contain all its neighbors. The slots bound the degrees by 3.

The ranks certify planarity. The check asks that each row is above both ends of each edge in one of
the three rankings, where an end counts as above itself. Such rankings give a straight-line drawing:
the vertex with ranks `r₀`, `r₁`, `r₂` gets barycentric coordinates proportional to `3 ^ r₀`,
`3 ^ r₁`, `3 ^ r₂`, and two edges then meet only at common ends. Conversely, a drawing gives such
rankings. Signed counts of the edges above and below a vertex describe the vertices that can be
reached from outside the drawing and their linear order. Deleting one of these vertices at a time,
always one with no neighbor in this order beyond the next vertex on either side, and putting them
back in reverse builds the three rankings.

The ranks are below the number of vertices, so a certificate has polynomial length. The check is
composed from the polynomial-time operations on encoded values in
`CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw`.

## Main results

* `minimumMaximalMatchingPlanarDegreeThree_mem_NP`, in the namespace
  `MetaMathlibExt.Complexity.NPComplete.MinimumMaximalMatchingPlanarDegreeThree`: the decision
  problem `minimumMaximalMatchingPlanarDegreeThreeDec` belongs to `Cslib.Complexity.NP`.

Source: proof derived here for the NP membership statement in
`WantedExt.Complexity.NPComplete.MinimumMaximalMatchingPlanarDegreeThreeWanted` (M. R. Garey and
D. S. Johnson, "Computers and Intractability: A Guide to the Theory of NP-Completeness",
W. H. Freeman (1979), problem [GT10] MINIMUM MAXIMAL MATCHING (not read; unverified); M.
Yannakakis and F. Gavril, "Edge dominating sets in graphs", SIAM Journal on Applied Mathematics
38 (1980), 364–372 (not read; unverified)).
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumMaximalMatchingPlanarDegreeThree

open SimpleGraph

/-! ### Three rankings of the vertices -/

section Rankings

variable {V : Type*}

/-- In one of the three rankings `t`, the vertex `z` is above `a` and above `b`, where a vertex
counts as above itself. -/
private def Tops (t : V → Fin 3 → ℕ) (a b z : V) : Prop :=
  ∃ j, (z = a ∨ t a j < t z j) ∧ (z = b ∨ t b j < t z j)

/-! ### Rankings give a drawing -/

/-- The weight of a vertex in one ranking. -/
private noncomputable def wt (t : V → Fin 3 → ℕ) (v : V) (j : Fin 3) : ℝ := 3 ^ t v j

private theorem wt_pos (t : V → Fin 3 → ℕ) (v : V) (j : Fin 3) : 0 < wt t v j := by
  unfold wt; positivity

/-- The sum of the three weights of a vertex. -/
private noncomputable def mass (t : V → Fin 3 → ℕ) (v : V) : ℝ := wt t v 0 + wt t v 1 + wt t v 2

private theorem mass_pos (t : V → Fin 3 → ℕ) (v : V) : 0 < mass t v :=
  add_pos (add_pos (wt_pos t v 0) (wt_pos t v 1)) (wt_pos t v 2)

/-- The point with barycentric coordinates proportional to the three weights of `v`. -/
private noncomputable def place (t : V → Fin 3 → ℕ) (v : V) : ℝ × ℝ :=
  (wt t v 0 / mass t v, wt t v 1 / mass t v)

/-- The three barycentric coordinates of a point. -/
private noncomputable def bary (p : ℝ × ℝ) : Fin 3 → ℝ := ![p.1, p.2, 1 - p.1 - p.2]

private theorem bary_place (t : V → Fin 3 → ℕ) (v : V) (j : Fin 3) :
    bary (place t v) j = (mass t v)⁻¹ * wt t v j := by
  have h := (mass_pos t v).ne'
  fin_cases j
  · simp [bary, place, div_eq_inv_mul]
  · simp [bary, place, div_eq_inv_mul]
  · simp only [bary, place, Fin.reduceFinMk, Matrix.cons_val]
    field_simp
    unfold mass
    ring

/-- A point dominated by a combination of `a` and `b` has a third of its weight at most. -/
private theorem Tops.share_le {t : V → Fin 3 → ℕ} {a b z : V} (h : Tops t a b z) {α β ζ : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (ha : z = a → α = 0) (hb : z = b → β = 0)
    (hle : ∀ j, ζ * wt t z j ≤ α * wt t a j + β * wt t b j) : 3 * ζ ≤ α + β := by
  obtain ⟨j, h₁, h₂⟩ := h
  have part {c : V} {γ : ℝ} (hγ : 0 ≤ γ) (hc : z = c → γ = 0) (h : z = c ∨ t c j < t z j) :
      3 * (γ * wt t c j) ≤ γ * wt t z j := by
    rcases h with e | e
    · simp [hc e]
    · have hw : 3 * wt t c j ≤ wt t z j := by
        unfold wt
        rw [← pow_succ']
        exact pow_le_pow_right₀ (by norm_num) e
      linarith [mul_le_mul_of_nonneg_left hw hγ]
  refine le_of_mul_le_mul_right ?_ (wt_pos t z j)
  linarith [part hα ha h₁, part hβ hb h₂, hle j]

private theorem seg_comm (a b : ℝ × ℝ) : Segment a b = Segment b a := by
  have go (a b : ℝ × ℝ) : Segment a b ⊆ Segment b a := by
    rintro p ⟨s, h₀, h₁, hx, hy⟩
    exact ⟨1 - s, by linarith, by linarith, by rw [hx]; ring, by rw [hy]; ring⟩
  exact (go a b).antisymm (go b a)

/-- A point of the segment between two placed vertices is a combination of their weights. -/
private theorem mem_seg {t : V → Fin 3 → ℕ} {a b : V} {p : ℝ × ℝ}
    (h : p ∈ Segment (place t a) (place t b)) : ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧
      (β = 0 → p = place t a) ∧ ∀ j, bary p j = α * wt t a j + β * wt t b j := by
  obtain ⟨s, h₀, h₁, hx, hy⟩ := h
  have ma := mass_pos t a
  have mb := mass_pos t b
  refine ⟨(1 - s) * (mass t a)⁻¹, s * (mass t b)⁻¹, mul_nonneg (by linarith) (by positivity),
    by positivity, fun h => ?_, fun j => ?_⟩
  · obtain rfl : s = 0 := (mul_eq_zero.mp h).resolve_right (by positivity)
    exact Prod.ext (by simpa using hx) (by simpa using hy)
  · rw [mul_assoc, mul_assoc, ← bary_place, ← bary_place]
    fin_cases j <;> simp only [bary, hx, hy, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one] <;> ring

variable {G : SimpleGraph V}

/-- Two edges with one common endpoint meet only there. -/
private theorem meet_shared {t : V → Fin 3 → ℕ}
    (ht : ∀ a b z, G.Adj a b → (∃ w, G.Adj z w) → Tops t a b z) {a b d : V} (hab : G.Adj a b)
    (had : G.Adj a d) (hbd : b ≠ d) {p : ℝ × ℝ} (h₁ : p ∈ Segment (place t a) (place t b))
    (h₂ : p ∈ Segment (place t a) (place t d)) : p = place t a := by
  -- Cancel the common vertex. What remains forces all weights to vanish.
  have core {b d : V} (hab : G.Adj a b) (had : G.Adj a d) (hbd : b ≠ d) {κ β δ : ℝ}
      (hκ : 0 ≤ κ) (hβ : 0 ≤ β) (hδ : 0 ≤ δ)
      (e : ∀ j, κ * wt t a j + β * wt t b j = δ * wt t d j) : β = 0 ∧ δ = 0 := by
    have k₁ := (ht a b d hab ⟨a, had.symm⟩).share_le hκ hβ (fun h => (had.ne h.symm).elim)
      (fun h => (hbd h.symm).elim) fun j => (e j).ge
    have k₂ := (ht a d b had ⟨a, hab.symm⟩).share_le le_rfl hδ (fun _ => rfl)
      (fun h => (hbd h).elim) (ζ := β) fun j => by
        linarith [e j, mul_nonneg hκ (wt_pos t a j).le]
    have k₃ := (ht a d a had ⟨b, hab⟩).share_le le_rfl hδ (fun _ => rfl)
      (fun h => (had.ne h).elim) (ζ := κ) fun j => by
        linarith [e j, mul_nonneg hβ (wt_pos t b j).le]
    constructor <;> linarith
  obtain ⟨α, β, hα, hβ, hp, e₁⟩ := mem_seg h₁
  obtain ⟨γ, δ, hγ, hδ, -, e₂⟩ := mem_seg h₂
  apply hp
  rcases le_total γ α with h | h
  · exact (core hab had hbd (sub_nonneg.mpr h) hβ hδ fun j => by linarith [e₁ j, e₂ j]).1
  · exact (core had hab hbd.symm (sub_nonneg.mpr h) hδ hβ fun j => by linarith [e₁ j, e₂ j]).2

/-- Two disjoint edges do not meet. -/
private theorem meet_disjoint {t : V → Fin 3 → ℕ}
    (ht : ∀ a b z, G.Adj a b → (∃ w, G.Adj z w) → Tops t a b z) {a b c d : V} (hab : G.Adj a b)
    (hcd : G.Adj c d) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) {p : ℝ × ℝ}
    (h₁ : p ∈ Segment (place t a) (place t b)) (h₂ : p ∈ Segment (place t c) (place t d)) :
    False := by
  obtain ⟨α, β, hα, hβ, -, e₁⟩ := mem_seg h₁
  obtain ⟨γ, δ, hγ, hδ, -, e₂⟩ := mem_seg h₂
  have nn {x : ℝ} (hx : 0 ≤ x) (v : V) (j : Fin 3) := mul_nonneg hx (wt_pos t v j).le
  have k₁ := (ht a b c hab ⟨d, hcd⟩).share_le hα hβ (fun h => (hac h.symm).elim)
    (fun h => (hbc h.symm).elim) (ζ := γ) fun j => by linarith [e₁ j, e₂ j, nn hδ d j]
  have k₂ := (ht a b d hab ⟨c, hcd.symm⟩).share_le hα hβ (fun h => (had h.symm).elim)
    (fun h => (hbd h.symm).elim) (ζ := δ) fun j => by linarith [e₁ j, e₂ j, nn hγ c j]
  have k₃ := (ht c d a hcd ⟨b, hab⟩).share_le hγ hδ (fun h => (hac h).elim)
    (fun h => (had h).elim) (ζ := α) fun j => by linarith [e₁ j, e₂ j, nn hβ b j]
  have k₄ := (ht c d b hcd ⟨a, hab.symm⟩).share_le hγ hδ (fun h => (hbc h).elim)
    (fun h => (hbd h).elim) (ζ := β) fun j => by linarith [e₁ j, e₂ j, nn hα a j]
  obtain rfl : α = 0 := by linarith
  obtain rfl : β = 0 := by linarith
  have h₀ := e₁ 0
  have h₁' := e₁ 1
  have h₂' := e₁ 2
  simp only [bary, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul,
    add_zero] at h₀ h₁' h₂'
  linarith

/-- Two different vertices with a neighbor are placed at different points. -/
private theorem place_ne {t : V → Fin 3 → ℕ}
    (ht : ∀ a b z, G.Adj a b → (∃ w, G.Adj z w) → Tops t a b z) {v w : V}
    (hv : ∃ u, G.Adj v u) (hw : ∃ u, G.Adj w u) (hne : v ≠ w) : place t v ≠ place t w := by
  intro e
  have half {v w : V} (hv : ∃ u, G.Adj v u) (hw : ∃ u, G.Adj w u) (hne : v ≠ w)
      (e : place t v = place t w) : 3 * (mass t w)⁻¹ ≤ (mass t v)⁻¹ := by
    obtain ⟨u, hu⟩ := hv
    have := (ht v u w hu hw).share_le (inv_pos.mpr (mass_pos t v)).le le_rfl
      (fun h => (hne h.symm).elim) (fun _ => rfl) (ζ := (mass t w)⁻¹) fun j => by
        rw [← bary_place, ← bary_place, e, zero_mul, add_zero]
    linarith
  linarith [half hv hw hne e, half hw hv hne.symm e.symm, inv_pos.mpr (mass_pos t v)]

/-- Rankings in which every vertex with a neighbor tops every edge give a crossing-free drawing.
Isolated vertices are drawn away from the triangle that holds the edges. -/
private theorem isPlanar_of_tops {n : ℕ} {G : SimpleGraph (Fin n)} (t : Fin n → Fin 3 → ℕ)
    (ht : ∀ a b z, G.Adj a b → (∃ w, G.Adj z w) → Tops t a b z) : G.IsPlanar := by
  classical
  let f : Fin n → ℝ × ℝ := fun v => if ∃ w, G.Adj v w then place t v else (-(v.val : ℝ) - 1, 0)
  have fpos {v w : Fin n} (h : G.Adj v w) : f v = place t v := ite_eq_left ⟨w, h⟩
  have hf : Function.Injective f := by
    have far {v w : Fin n} (hv : ∃ u, G.Adj v u) (hw : ¬ ∃ u, G.Adj w u) : f v ≠ f w := by
      intro e
      have h := congrArg Prod.fst e
      simp only [f, ite_eq_left hv, ite_eq_right hw, place] at h
      have := div_pos (wt_pos t v 0) (mass_pos t v)
      have : (0 : ℝ) ≤ w.val := Nat.cast_nonneg _
      linarith
    intro v w e
    by_cases hv : ∃ u, G.Adj v u <;> by_cases hw : ∃ u, G.Adj w u
    · by_contra hne
      simp only [f, ite_eq_left hv, ite_eq_left hw] at e
      exact place_ne ht hv hw hne e
    · exact (far hv hw e).elim
    · exact (far hw hv e.symm).elim
    · have h := congrArg Prod.fst e
      simp only [f, ite_eq_right hv, ite_eq_right hw] at h
      exact Fin.ext (by exact_mod_cast (by linarith : (v.val : ℝ) = w.val))
  refine Or.inr ⟨f, hf, fun v w h e => h.ne (hf e), ?_⟩
  rintro a b c d hab hcd hne p ⟨h₁, h₂⟩
  rw [fpos hab, fpos hab.symm] at h₁ ⊢
  rw [fpos hcd, fpos hcd.symm] at h₂ ⊢
  by_cases hac : a = c
  · subst hac
    have := meet_shared ht hab hcd (fun h => hne (by rw [h])) h₁ h₂
    simp [this]
  by_cases had : a = d
  · subst had
    rw [seg_comm (place t c)] at h₂
    have := meet_shared ht hab hcd.symm (fun h => hne (by rw [h, Set.pair_comm])) h₁ h₂
    simp [this]
  by_cases hbc : b = c
  · subst hbc
    rw [seg_comm (place t a)] at h₁
    have := meet_shared ht hab.symm hcd (fun h => hne (by rw [h, Set.pair_comm])) h₁ h₂
    simp [this]
  by_cases hbd : b = d
  · subst hbd
    rw [seg_comm (place t a)] at h₁
    rw [seg_comm (place t c)] at h₂
    have := meet_shared ht hab.symm hcd.symm (fun h => hne (by rw [h])) h₁ h₂
    simp [this]
  exact (meet_disjoint ht hab hcd hac had hbc hbd h₁ h₂).elim

end Rankings

/-! ### Signed counts in a drawing -/

section Drawings

open MetaMathlibExt.FiveColor

variable {V : Type*} {G : SimpleGraph V}

/-- The signed count of the edge from `a` to `b` on the vertical line through `z`: twice the count
on the upper ray minus the count on the whole line. -/
private noncomputable def side (D : Drawing G) (a b z : V) : ℤ :=
  2 * rayEdge D a b (D.x z) (D.y z) - (tick (D.x a ≤ D.x z) - tick (D.x b ≤ D.x z))

private theorem side_rev (D : Drawing G) {a b : V} (h : a ≠ b) (z : V) :
    side D b a z = -side D a b z := by
  unfold side
  rw [rayEdge_rev D h]
  ring

private theorem tick_flip (D : Drawing G) {a b : V} (h : a ≠ b) :
    tick (D.x a ≤ D.x b) + tick (D.x b ≤ D.x a) = 1 := by
  rcases lt_or_gt_of_ne (D.xinj.ne h) with e | e <;> simp [tick, e.le, e.not_ge]

/-- Along each of two disjoint edges, the count of the other one changes by the same amount. -/
private theorem side_recip (D : Drawing G) {a b c d : V} (hab : G.Adj a b) (hcd : G.Adj c d)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    side D a b d - side D a b c = side D c d b - side D c d a := by
  wlog hx : D.x c < D.x d generalizing c d
  · have h := this hcd.symm had hac hbd hbc (lt_of_le_of_ne (not_lt.mp hx) (D.xinj.ne hcd.ne'))
    rw [side_rev D hcd.ne, side_rev D hcd.ne] at h
    omega
  have apart : ∀ s, D.x c ≤ s → s ≤ D.x d → Span D a b s →
      D.height c d s ≠ D.height a b s := by
    intro s hc hd hs he
    have hne : ({c, d} : Set V) ≠ {a, b} := fun e => by
      have h : c ∈ ({a, b} : Set V) := e ▸ Set.mem_insert c _
      simp [hac.symm, hbc.symm] at h
    obtain ⟨w, hw, hw', -⟩ := shared_of_equal D hcd hab hne
      ⟨by rwa [min_eq_left hx.le], by rwa [max_eq_right hx.le]⟩ hs he
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw hw'
    rcases hw with rfl | rfl <;> rcases hw' with rfl | rfl <;> contradiction
  have meas {v : V} (hc : v ≠ c) (hd : v ≠ d) (hs : Span D a b (D.x v))
      (hv : D.height a b (D.x v) = D.y v) : cut D c d (D.x c) (D.x d) v =
      tick (D.x c ≤ D.x v) - tick (D.x d ≤ D.x v) - rayEdge D c d (D.x v) (D.y v) := by
    unfold cut rayEdge
    rcases lt_or_gt_of_ne (D.xinj.ne hc) with e | e
    · have e' := e.trans hx
      simp [tick, e.not_ge, e'.not_ge, e.not_gt]
    rcases lt_or_gt_of_ne (D.xinj.ne hd) with e' | e'
    · have h := apart _ e.le e'.le hs
      rw [hv] at h
      rcases lt_or_gt_of_ne h with h | h <;> simp [tick, e, e.le, e'.le, e'.not_ge, h, h.not_gt]
    · simp [tick, e.le, e'.le, e'.not_ge]
  have key := edge_diff D (p := c) (q := d) hab.ne hx.le apart
  rw [D.height_right hcd.ne, D.height_left,
    meas hac had ⟨min_le_left _ _, le_max_left _ _⟩ (D.height_left a b),
    meas hbc hbd ⟨min_le_right _ _, le_max_right _ _⟩ (D.height_right hab.ne)] at key
  have h₁ := tick_flip D hac
  have h₂ := tick_flip D had
  have h₃ := tick_flip D hbc
  have h₄ := tick_flip D hbd
  unfold side
  omega

/-- The turn from the edge `yb` to the edge `yc`. -/
private noncomputable def turn (D : Drawing G) (y b c : V) : ℤ := side D y b c - side D y c b

/-- Two edges that leave `y` on the same side have different slopes. -/
private theorem slope_apart (D : Drawing G) {y b c : V} (hb : G.Adj y b) (hc : G.Adj y c)
    (hbc : b ≠ c) (hs : D.x y < D.x b ↔ D.x y < D.x c) : D.slope y b ≠ D.slope y c := by
  wlog h : Span D y c (D.x b) generalizing b c
  · refine (this hc hb hbc.symm hs.symm ?_).symm
    have h₁ := D.xinj.ne hb.ne
    have h₂ := D.xinj.ne hc.ne
    simp only [Span, inf_le_iff, le_sup_iff] at h ⊢
    grind
  intro e
  have hne : ({y, b} : Set V) ≠ {y, c} := fun e => by
    have h : b ∈ ({y, c} : Set V) := e ▸ (by simp : b ∈ ({y, b} : Set V))
    simp [hb.ne', hbc] at h
  obtain ⟨w, hw, hw', hx⟩ := shared_of_equal D hb hc hne ⟨min_le_right _ _, le_max_right _ _⟩ h
    (by simp only [Drawing.height, e])
  obtain rfl := D.xinj hx
  simp [hb.ne', hbc] at hw'

/-- On one side of `y`, `turn D y b c` is `1` when the slope decreases from `yb` to `yc`, and `-1`
when the slope increases. -/
private theorem turn_same (D : Drawing G) {y b c : V} (hb : G.Adj y b) (hc : G.Adj y c)
    (hbc : b ≠ c) (hs : D.x y < D.x b ↔ D.x y < D.x c) :
    D.slope y c < D.slope y b ∧ turn D y b c = 1 ∨
      D.slope y b < D.slope y c ∧ turn D y b c = -1 := by
  have below {b c : V} (hc : G.Adj y c) : D.y c < D.height y b (D.x c) ↔
      0 < (D.x c - D.x y) * (D.slope y b - D.slope y c) := by
    rw [← D.height_right hc.ne]
    simp only [Drawing.height]
    constructor <;> intro h <;> linarith
  have h₁ := D.xinj.ne hb.ne
  have h₂ := D.xinj.ne hc.ne
  have h₃ := D.xinj.ne hbc
  have hsl := slope_apart D hb hc hbc hs
  simp only [turn, side, rayEdge, below hb, below hc]
  rcases lt_or_gt_of_ne h₁ with l₁ | l₁
  · have l₂ := hs.mp l₁
    simp only [mul_pos_iff_of_pos_left (sub_pos.mpr l₁), mul_pos_iff_of_pos_left (sub_pos.mpr l₂),
      sub_pos]
    rcases lt_or_gt_of_ne hsl with l | l <;> rcases lt_or_gt_of_ne h₃ with l₃ | l₃ <;>
      simp [tick, l, l.not_gt, l₁.le, l₂.le, l₃.le, l₃.not_ge]
  · have l₂ : D.x c < D.x y :=
      lt_of_le_of_ne (not_lt.mp fun h => l₁.not_gt (hs.mpr h)) h₂.symm
    have neg {r s : ℝ} (hr : r < 0) : 0 < r * s ↔ s < 0 := by
      rw [← neg_mul_neg, mul_pos_iff_of_pos_left (neg_pos.mpr hr), neg_pos]
    simp only [neg (sub_neg.mpr l₁), neg (sub_neg.mpr l₂), sub_neg]
    rcases lt_or_gt_of_ne hsl with l | l <;> rcases lt_or_gt_of_ne h₃ with l₃ | l₃ <;>
      simp [tick, l, l.not_gt, l₁.not_ge, l₂.not_ge, l₃.le, l₃.not_ge]

/-- Edges on opposite sides of `y` contribute no turn. -/
private theorem turn_opposite (D : Drawing G) {y b c : V} (hb : G.Adj y b) (hc : G.Adj y c)
    (hs : ¬(D.x y < D.x b ↔ D.x y < D.x c)) : turn D y b c = 0 := by
  rcases lt_or_gt_of_ne (D.xinj.ne hb.ne) with l₁ | l₁ <;>
    rcases lt_or_gt_of_ne (D.xinj.ne hc.ne) with l₂ | l₂
  · exact (hs (iff_of_true l₁ l₂)).elim
  · have l₃ := l₂.trans l₁
    simp [turn, side, rayEdge, tick, l₁.le, l₂.not_ge, l₃.le, l₃.not_ge]
  · have l₃ := l₁.trans l₂
    simp [turn, side, rayEdge, tick, l₁.not_ge, l₂.le, l₃.le, l₃.not_ge]
  · exact (hs (iff_of_false l₁.not_gt l₂.not_gt)).elim

/-- Three edges at `y` turn once around it, in one of the two directions. -/
private theorem turn_star (D : Drawing G) {y b c d : V} (hb : G.Adj y b) (hc : G.Adj y c)
    (hd : G.Adj y d) (hbc : b ≠ c) (hcd : c ≠ d) (hdb : d ≠ b) :
    turn D y b c + turn D y c d + turn D y d b = 1 ∨
      turn D y b c + turn D y c d + turn D y d b = -1 := by
  have fact {b c : V} (hb : G.Adj y b) (hc : G.Adj y c) (hbc : b ≠ c) :=
    (em (D.x y < D.x b ↔ D.x y < D.x c)).imp
      (fun h => And.intro h (turn_same D hb hc hbc h))
      (fun h => And.intro h (turn_opposite D hb hc h))
  have h₁ := fact hb hc hbc
  have h₂ := fact hc hd hcd
  have h₃ := fact hd hb hdb
  grind

end Drawings

/-! ### Exposed vertices with potentials -/

section Fronts

open MetaMathlibExt.FiveColor

variable {V : Type*} {G : SimpleGraph V}

/-- The vertices of `W` can be reached from outside the drawing of `S`. The potential `p w` counts
the edges of a path from outside to `w`, and the potentials order `W` linearly. -/
private structure Front (D : Drawing G) (S W : Finset V) (p : V → V → ℤ) : Prop where
  sub : W ⊆ S
  flow : ∀ w ∈ W, ∀ a ∈ S, ∀ b ∈ S, a ≠ w → b ≠ w → G.Adj a b → p w b - p w a = side D a b w
  total : ∀ v ∈ W, ∀ w ∈ W, v ≠ w → p v w - p w v = 1 ∨ p v w - p w v = -1
  acyclic : ∀ u ∈ W, ∀ v ∈ W, ∀ w ∈ W, u ≠ v → v ≠ w → w ≠ u →
    p u v - p v u + (p v w - p w v) + (p w u - p u w) = 1 ∨
      p u v - p v u + (p v w - p w v) + (p w u - p u w) = -1
  corner : ∀ w ∈ W, ∀ a ∈ S, ∀ b ∈ S, G.Adj w a → G.Adj w b → a ≠ b →
    p w b - p w a + turn D w a b = 1 ∨ p w b - p w a + turn D w a b = -1

/-- The order of a front. -/
private def Prec (p : V → V → ℤ) (v w : V) : Prop := p v w - p w v = 1

private theorem Prec.ne {p : V → V → ℤ} {v w : V} (h : Prec p v w) : v ≠ w := by
  rintro rfl
  simp [Prec] at h

variable {D : Drawing G} {S W : Finset V} {p : V → V → ℤ}

private theorem Front.prec_or (h : Front D S W p) {v w : V} (hv : v ∈ W) (hw : w ∈ W)
    (hne : v ≠ w) : Prec p v w ∨ Prec p w v :=
  (h.total v hv w hw hne).imp id fun e => by unfold Prec; omega

private theorem Prec.asymm {v w : V} (h : Prec p v w) (h' : Prec p w v) : False := by
  unfold Prec at h h'
  omega

private theorem Front.trans (h : Front D S W p) {u v w : V} (hu : u ∈ W) (hv : v ∈ W)
    (hw : w ∈ W) (h₁ : Prec p u v) (h₂ : Prec p v w) : Prec p u w := by
  have hne : u ≠ w := by
    rintro rfl
    exact h₁.asymm h₂
  have h₃ := h.acyclic u hu v hv w hw h₁.ne h₂.ne hne.symm
  have h₄ := h.total u hu w hw hne
  unfold Prec at *
  omega

/-- The leftmost vertex of a nonempty set is a front. -/
private theorem exists_front (D : Drawing G) (hS : S.Nonempty) :
    ∃ v ∈ S, Front D S {v} fun _ _ => 0 := by
  obtain ⟨v, hv, hmin⟩ := S.exists_min_image D.x hS
  have left {a : V} (ha : a ∈ S) (hne : a ≠ v) : D.x v < D.x a :=
    lt_of_le_of_ne (hmin a ha) (D.xinj.ne hne.symm)
  refine ⟨v, hv, by simpa using hv, ?_, ?_, ?_, ?_⟩
  · intro w hw a ha b hb hne hne' _
    obtain rfl := Finset.mem_singleton.mp hw
    simp [side, rayEdge, tick, (left ha hne).not_ge, (left hb hne').not_ge]
  · intro u hu w hw hne
    exact (hne ((Finset.mem_singleton.mp hu).trans (Finset.mem_singleton.mp hw).symm)).elim
  · intro u hu w hw _ _ hne
    exact (hne ((Finset.mem_singleton.mp hu).trans (Finset.mem_singleton.mp hw).symm)).elim
  · intro w hw a ha b hb hwa hwb hab
    obtain rfl := Finset.mem_singleton.mp hw
    simpa using (turn_same D hwa hwb hab
      (iff_of_true (left ha hwa.ne') (left hb hwb.ne'))).imp And.right And.right

/-- Deleting the vertex `y` of a front exposes its neighbors, in the place of `y`. -/
private theorem Front.delete [DecidableEq V] [DecidableRel G.Adj] (h : Front D S W p) {y : V}
    (hy : y ∈ W) : Front D (S.erase y) ((S.erase y).filter fun u => u ∈ W ∨ G.Adj y u)
      fun u => if u ∈ W then p u else fun z => p y z + side D y u z := by
  have hyS := h.sub hy
  have new {u v : V} (hu : u ∉ W) (hyu : G.Adj y u) (hus : u ∈ S) (hv : v ∈ W) (hvy : v ≠ y) :
      p y v + side D y u v - p v u = p y v - p v y := by
    have := h.flow v hv y hyS u hus hvy.symm (fun e => hu (e ▸ hv)) hyu
    omega
  have both {u v : V} (hu : G.Adj y u) (hv : G.Adj y v) (hus : u ∈ S) (hvs : v ∈ S)
      (hne : u ≠ v) : p y v + side D y u v - (p y u + side D y v u) = 1 ∨
        p y v + side D y u v - (p y u + side D y v u) = -1 := by
    have := h.corner y hy u hus v hvs hu hv hne
    unfold turn at this
    omega
  constructor
  · exact Finset.filter_subset _ _
  · intro w hw a ha b hb haw hbw hab
    obtain ⟨hw, hw'⟩ := Finset.mem_filter.mp hw
    obtain ⟨hay, ha⟩ := Finset.mem_erase.mp ha
    obtain ⟨hby, hb⟩ := Finset.mem_erase.mp hb
    by_cases hwW : w ∈ W
    · simpa [hwW] using h.flow w hwW a ha b hb haw hbw hab
    have hyw := hw'.resolve_left hwW
    have h₁ := h.flow y hy a ha b hb hay hby hab
    have h₂ := side_recip D hyw hab hay.symm hby.symm haw.symm hbw.symm
    simp only [hwW, ite_false]
    omega
  · intro u hu v hv hne
    obtain ⟨hu, hu'⟩ := Finset.mem_filter.mp hu
    obtain ⟨hv, hv'⟩ := Finset.mem_filter.mp hv
    obtain ⟨huy, hu⟩ := Finset.mem_erase.mp hu
    obtain ⟨hvy, hv⟩ := Finset.mem_erase.mp hv
    by_cases huW : u ∈ W <;> by_cases hvW : v ∈ W
    · simpa [huW, hvW] using h.total u huW v hvW hne
    · have h₁ := new hvW (hv'.resolve_left hvW) hv huW huy
      have h₂ := h.total y hy u huW huy.symm
      simp only [huW, hvW, ite_true, ite_false]
      omega
    · have h₁ := new huW (hu'.resolve_left huW) hu hvW hvy
      have h₂ := h.total y hy v hvW hvy.symm
      simp only [huW, hvW, ite_true, ite_false]
      omega
    · simpa [huW, hvW] using both (hu'.resolve_left huW) (hv'.resolve_left hvW) hu hv hne
  · intro u hu v hv w hw huv hvw hwu
    obtain ⟨hu, hu'⟩ := Finset.mem_filter.mp hu
    obtain ⟨hv, hv'⟩ := Finset.mem_filter.mp hv
    obtain ⟨hw, hw'⟩ := Finset.mem_filter.mp hw
    obtain ⟨huy, hu⟩ := Finset.mem_erase.mp hu
    obtain ⟨hvy, hv⟩ := Finset.mem_erase.mp hv
    obtain ⟨hwy, hw⟩ := Finset.mem_erase.mp hw
    by_cases huW : u ∈ W <;> by_cases hvW : v ∈ W <;> by_cases hwW : w ∈ W <;>
      simp only [huW, hvW, hwW, ite_true, ite_false]
    · exact h.acyclic u huW v hvW w hwW huv hvw hwu
    · have h₁ := new hwW (hw'.resolve_left hwW) hw huW huy
      have h₂ := new hwW (hw'.resolve_left hwW) hw hvW hvy
      have h₃ := h.acyclic u huW v hvW y hy huv hvy huy.symm
      omega
    · have h₁ := new hvW (hv'.resolve_left hvW) hv huW huy
      have h₂ := new hvW (hv'.resolve_left hvW) hv hwW hwy
      have h₃ := h.acyclic u huW y hy w hwW huy hwy.symm hwu
      omega
    · have h₁ := new hvW (hv'.resolve_left hvW) hv huW huy
      have h₂ := new hwW (hw'.resolve_left hwW) hw huW huy
      have h₃ := both (hv'.resolve_left hvW) (hw'.resolve_left hwW) hv hw hvw
      omega
    · have h₁ := new huW (hu'.resolve_left huW) hu hvW hvy
      have h₂ := new huW (hu'.resolve_left huW) hu hwW hwy
      have h₃ := h.acyclic y hy v hvW w hwW hvy.symm hvw hwy
      omega
    · have h₁ := new huW (hu'.resolve_left huW) hu hvW hvy
      have h₂ := new hwW (hw'.resolve_left hwW) hw hvW hvy
      have h₃ := both (hw'.resolve_left hwW) (hu'.resolve_left huW) hw hu hwu
      omega
    · have h₁ := new huW (hu'.resolve_left huW) hu hwW hwy
      have h₂ := new hvW (hv'.resolve_left hvW) hv hwW hwy
      have h₃ := both (hu'.resolve_left huW) (hv'.resolve_left hvW) hu hv huv
      omega
    · have h₁ := turn_star D (hu'.resolve_left huW) (hv'.resolve_left hvW)
        (hw'.resolve_left hwW) huv hvw hwu
      unfold turn at h₁
      omega
  · intro w hw a ha b hb hwa hwb hab
    obtain ⟨hw, hw'⟩ := Finset.mem_filter.mp hw
    obtain ⟨hwy, hw⟩ := Finset.mem_erase.mp hw
    obtain ⟨hay, ha⟩ := Finset.mem_erase.mp ha
    obtain ⟨hby, hb⟩ := Finset.mem_erase.mp hb
    by_cases hwW : w ∈ W
    · simpa [hwW] using h.corner w hwW a ha b hb hwa hwb hab
    have hyw := hw'.resolve_left hwW
    have h₁ := h.flow y hy w hw a ha hwy hay hwa
    have h₂ := h.flow y hy w hw b hb hwy hby hwb
    have h₃ := turn_star D hwa hwb hyw.symm hab hby hay.symm
    have h₄ := side_rev D hyw.ne a
    have h₅ := side_rev D hyw.ne b
    simp only [hwW, ite_false]
    unfold turn at h₃ ⊢
    omega

/-- Two edges between vertices of a front do not cross in its order. -/
private theorem Front.noncrossing (h : Front D S W p) {a b c d : V} (ha : a ∈ W) (hb : b ∈ W)
    (hc : c ∈ W) (hd : d ∈ W) (hab : G.Adj a b) (hcd : G.Adj c d) (h₁ : Prec p a c)
    (h₂ : Prec p c b) (h₃ : Prec p b d) : False := by
  have had := h.trans ha hb hd (h.trans ha hc hb h₁ h₂) h₃
  have e₁ := h.flow c hc a (h.sub ha) b (h.sub hb) h₁.ne h₂.ne.symm hab
  have e₂ := h.flow d hd a (h.sub ha) b (h.sub hb) had.ne h₃.ne hab
  have e₃ := h.flow a ha c (h.sub hc) d (h.sub hd) h₁.ne.symm had.ne.symm hcd
  have e₄ := h.flow b hb c (h.sub hc) d (h.sub hd) h₂.ne h₃.ne.symm hcd
  have e₅ := side_recip D hab hcd h₁.ne had.ne h₂.ne.symm h₃.ne
  unfold Prec at *
  omega

/-- Some vertex of a nonempty front has no neighbor in the front beyond the next vertex on either
side. -/
private theorem Front.exists_chordless (h : Front D S W p) (hW : W.Nonempty) :
    ∃ y ∈ W, ∀ u ∈ W, G.Adj y u → ∀ w ∈ W,
      ¬(Prec p u w ∧ Prec p w y) ∧ ¬(Prec p y w ∧ Prec p w u) := by
  classical
  by_contra! hn
  let pos : V → ℕ := fun v => (W.filter fun u => Prec p u v).card
  have mono {v w : V} (hv : v ∈ W) (hw : w ∈ W) (hvw : Prec p v w) : pos v < pos w := by
    refine Finset.card_lt_card ⟨fun u hu => ?_, fun hs => ?_⟩
    · obtain ⟨hu, hu'⟩ := Finset.mem_filter.mp hu
      exact Finset.mem_filter.mpr ⟨hu, h.trans hu hv hw hu' hvw⟩
    · exact (Finset.mem_filter.mp (hs (Finset.mem_filter.mpr ⟨hv, hvw⟩))).2.ne rfl
  have back {v w : V} (hv : v ∈ W) (hw : w ∈ W) (hvw : pos v < pos w) : Prec p v w :=
    (h.prec_or hv hw fun e => (e ▸ hvw).ne rfl).resolve_right fun e =>
      (mono hw hv e).not_gt hvw
  -- Take a shortest edge of the front that passes over a vertex.
  let C := (W ×ˢ W).filter fun e => G.Adj e.1 e.2 ∧ ∃ w ∈ W, Prec p e.1 w ∧ Prec p w e.2
  have find {y : V} (hy : y ∈ W) : ∃ u ∈ W, G.Adj y u ∧ ((y, u) ∈ C ∨ (u, y) ∈ C) := by
    obtain ⟨u, hu, hyu, w, hw, hb⟩ := hn y hy
    refine ⟨u, hu, hyu, ?_⟩
    by_cases hc : Prec p u w ∧ Prec p w y
    · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mk_mem_product hu hy, hyu.symm, w, hw, hc⟩)
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mk_mem_product hy hu, hyu, w, hw,
        hb (not_and.mp hc)⟩)
  have hC : C.Nonempty := by
    obtain ⟨y, hy⟩ := hW
    obtain ⟨u, -, -, h | h⟩ := find hy
    exacts [⟨_, h⟩, ⟨_, h⟩]
  obtain ⟨⟨a, b⟩, he, hmin⟩ := C.exists_min_image (fun e => pos e.2 - pos e.1) hC
  obtain ⟨hab, hadj, w, hw, haw, hwb⟩ := Finset.mem_filter.mp he
  obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
  obtain ⟨u, hu, hwu, huC⟩ := find hw
  have l₁ := mono ha hw haw
  have l₂ := mono hw hb hwb
  have l₃ : pos a ≤ pos u := by
    by_contra! l
    exact h.noncrossing hu hw ha hb hwu.symm hadj (back hu ha l) haw hwb
  have l₄ : pos u ≤ pos b := by
    by_contra! l
    exact h.noncrossing ha hb hw hu hadj hwu haw hwb (back hb hu l)
  rcases huC with hc | hc
  · have := hmin _ hc
    obtain ⟨-, -, v, hv, h₁, h₂⟩ := Finset.mem_filter.mp hc
    have := mono hw hv h₁
    have := mono hv hu h₂
    dsimp only at *
    omega
  · have := hmin _ hc
    obtain ⟨-, -, v, hv, h₁, h₂⟩ := Finset.mem_filter.mp hc
    have := mono hu hv h₁
    have := mono hv hw h₂
    dsimp only at *
    omega

/-- Three rankings of `S`, by rational numbers, in which every vertex of `S` tops every edge. The
last two order the front `W` in opposite directions, and for each pair `(w, z)` with `w ∈ W`,
`z ∈ S`, and `z ≠ w`, `z` lies above `w` in at least one of those two rankings. -/
private structure Ranked (G : SimpleGraph V) (S W : Finset V) (p : V → V → ℤ)
    (t : Fin 3 → V → ℚ) : Prop where
  tops : ∀ a ∈ S, ∀ b ∈ S, G.Adj a b → ∀ z ∈ S,
    ∃ j, (z = a ∨ t j a < t j z) ∧ (z = b ∨ t j b < t j z)
  front : ∀ w ∈ W, ∀ z ∈ S, z ≠ w → t 1 w < t 1 z ∨ t 2 w < t 2 z
  order : ∀ v ∈ W, ∀ w ∈ W, Prec p v w → t 1 v < t 1 w ∧ t 2 w < t 2 v

/-- There is a value just above the lower part of a cut of a finite set. -/
private theorem exists_cut (S : Finset V) (f : V → ℚ) (P : V → Prop)
    (hP : ∀ a ∈ S, ∀ b ∈ S, P a → ¬P b → f a < f b) :
    ∃ c, (∀ a ∈ S, P a → f a < c) ∧ ∀ b ∈ S, ¬P b → c < f b := by
  classical
  obtain ⟨c, h₁, h₂⟩ := Order.exists_between_finsets ((S.filter P).image f)
    ((S.filter fun b => ¬P b).image f) (by
      simp only [Finset.mem_image, Finset.mem_filter]
      rintro _ ⟨a, ⟨ha, pa⟩, rfl⟩ _ ⟨b, ⟨hb, pb⟩, rfl⟩
      exact hP a ha b hb pa pb)
  exact ⟨c, fun a ha pa => h₁ _ (Finset.mem_image_of_mem f (Finset.mem_filter.mpr ⟨ha, pa⟩)),
    fun b hb pb => h₂ _ (Finset.mem_image_of_mem f (Finset.mem_filter.mpr ⟨hb, pb⟩))⟩

/-- Rankings after the deletion of a chordless vertex `y` extend to `y`: it goes on top of the
first ranking, just above its predecessors in the second and just above its successors in the
third. -/
private theorem Front.extend [DecidableEq V] [DecidableRel G.Adj] (h : Front D S W p) {y : V}
    (hy : y ∈ W) (hc : ∀ u ∈ W, G.Adj y u → ∀ w ∈ W,
      ¬(Prec p u w ∧ Prec p w y) ∧ ¬(Prec p y w ∧ Prec p w u)) {t : Fin 3 → V → ℚ}
    (ht : Ranked G (S.erase y) ((S.erase y).filter fun u => u ∈ W ∨ G.Adj y u)
      (fun u => if u ∈ W then p u else fun z => p y z + side D y u z) t) :
    ∃ t, Ranked G S W p t := by
  have hyS := h.sub hy
  have mem {z : V} (hz : z ∈ S) (hne : z ≠ y) : z ∈ S.erase y := Finset.mem_erase.mpr ⟨hne, hz⟩
  have old {w : V} (hw : w ∈ W) (hne : w ≠ y) :
      w ∈ (S.erase y).filter fun u => u ∈ W ∨ G.Adj y u :=
    Finset.mem_filter.mpr ⟨mem (h.sub hw) hne, .inl hw⟩
  have nbr {u : V} (hu : u ∈ S) (hyu : G.Adj y u) :
      u ∈ (S.erase y).filter fun u => u ∈ W ∨ G.Adj y u :=
    Finset.mem_filter.mpr ⟨mem hu hyu.ne', .inr hyu⟩
  have ord {v w : V} (hv : v ∈ W) (hvy : v ≠ y) (hw : w ∈ W) (hwy : w ≠ y) (hvw : Prec p v w) :
      t 1 v < t 1 w ∧ t 2 w < t 2 v :=
    ht.order v (old hv hvy) w (old hw hwy) (by simpa [Prec, hv, hw] using hvw)
  -- A neighbor of `y` lies after all predecessors and before all successors of `y`.
  have pred {u w : V} (hu : u ∈ S) (hyu : G.Adj y u) (hw : w ∈ W) (hwy : Prec p w y)
      (hne : w ≠ u) : t 1 w < t 1 u := by
    refine (ht.order w (old hw hwy.ne) u (nbr hu hyu) ?_).1
    by_cases huW : u ∈ W
    · have := (h.prec_or hw huW hne).resolve_right fun e => (hc u huW hyu w hw).1 ⟨e, hwy⟩
      simpa [Prec, hw, huW] using this
    · have := h.flow w hw y hyS u hu hwy.ne.symm hne.symm hyu
      simp only [Prec, hw, huW, ite_true, ite_false] at hwy ⊢
      omega
  have succ {u w : V} (hu : u ∈ S) (hyu : G.Adj y u) (hw : w ∈ W) (hwy : Prec p y w)
      (hne : w ≠ u) : t 2 w < t 2 u := by
    refine (ht.order u (nbr hu hyu) w (old hw hwy.ne.symm) ?_).2
    by_cases huW : u ∈ W
    · have := (h.prec_or huW hw hne.symm).resolve_right fun e => (hc u huW hyu w hw).2 ⟨hwy, e⟩
      simpa [Prec, hw, huW] using this
    · have := h.flow w hw y hyS u hu hwy.ne hne.symm hyu
      simp only [Prec, hw, huW, ite_true, ite_false] at hwy ⊢
      omega
  obtain ⟨c₀, h₀, -⟩ := exists_cut (S.erase y) (t 0) (fun _ => True) (by simp)
  obtain ⟨c₁, l₁, g₁⟩ := exists_cut (S.erase y) (t 1)
    (fun z => ∃ w ∈ W, Prec p w y ∧ t 1 z ≤ t 1 w) (by
      rintro a - b - ⟨w, hw, hwy, haw⟩ hb
      exact haw.trans_lt (not_le.mp fun hle => hb ⟨w, hw, hwy, hle⟩))
  obtain ⟨c₂, l₂, g₂⟩ := exists_cut (S.erase y) (t 2)
    (fun z => ∃ w ∈ W, Prec p y w ∧ t 2 z ≤ t 2 w) (by
      rintro a - b - ⟨w, hw, hwy, haw⟩ hb
      exact haw.trans_lt (not_le.mp fun hle => hb ⟨w, hw, hwy, hle⟩))
  push Not at g₁ g₂
  -- Every other vertex is above `y` in the second or in the third ranking.
  have up {z : V} (hz : z ∈ S) (hzy : z ≠ y) : c₁ < t 1 z ∨ c₂ < t 2 z := by
    by_contra! hn
    have k₁ : ∃ w ∈ W, Prec p w y ∧ t 1 z ≤ t 1 w := by
      by_contra! e
      exact hn.1.not_gt (g₁ z (mem hz hzy) e)
    have k₂ : ∃ w ∈ W, Prec p y w ∧ t 2 z ≤ t 2 w := by
      by_contra! e
      exact hn.2.not_gt (g₂ z (mem hz hzy) e)
    obtain ⟨v, hv, hvy, h₁⟩ := k₁
    obtain ⟨w, hw, hyw, h₂⟩ := k₂
    have h₃ := (ord hv hvy.ne hw hyw.ne.symm (h.trans hv hy hw hvy hyw)).2
    by_cases hzv : z = v
    · subst hzv
      exact h₂.not_gt h₃
    · rcases ht.front v (old hv hvy.ne) z (mem hz hzy) hzv with h₄ | h₄
      · exact h₁.not_gt h₄
      · exact (h₃.trans h₄).not_ge h₂
  let c : Fin 3 → ℚ := ![c₀, c₁, c₂]
  let t' : Fin 3 → V → ℚ := fun j => Function.update (t j) y (c j)
  have ty (j : Fin 3) : t' j y = c j := Function.update_self ..
  have tz (j : Fin 3) {z : V} (hz : z ≠ y) : t' j z = t j z := Function.update_of_ne hz ..
  have edge {u z : V} (hu : u ∈ S) (hyu : G.Adj y u) (hz : z ∈ S) (hzy : z ≠ y) :
      ∃ j, t' j y < t' j z ∧ (z = u ∨ t' j u < t' j z) := by
    simp only [ty, tz _ hzy, tz _ hyu.ne']
    by_cases hzu : z = u
    · rcases up hz hzy with e | e
      · exact ⟨1, e, .inl hzu⟩
      · exact ⟨2, e, .inl hzu⟩
    rcases ht.front u (nbr hu hyu) z (mem hz hzy) hzu with e | e
    · refine ⟨1, g₁ z (mem hz hzy) fun w hw hwy => ?_, .inr e⟩
      by_cases hwu : w = u
      · exact hwu ▸ e
      · exact (pred hu hyu hw hwy hwu).trans e
    · refine ⟨2, g₂ z (mem hz hzy) fun w hw hwy => ?_, .inr e⟩
      by_cases hwu : w = u
      · exact hwu ▸ e
      · exact (succ hu hyu hw hwy hwu).trans e
  refine ⟨t', ?_, ?_, ?_⟩
  · intro a ha b hb hab z hz
    by_cases hzy : z = y
    · subst hzy
      have top {a : V} (ha : a ∈ S) : z = a ∨ t' 0 a < t' 0 z := by
        by_cases e : z = a
        · exact .inl e
        · rw [ty, tz _ (Ne.symm e)]
          exact .inr (h₀ a (mem ha (Ne.symm e)) trivial)
      exact ⟨0, top ha, top hb⟩
    by_cases hay : a = y
    · subst hay
      obtain ⟨j, h₁, h₂⟩ := edge hb hab hz hzy
      exact ⟨j, .inr h₁, h₂⟩
    by_cases hby : b = y
    · subst hby
      obtain ⟨j, h₁, h₂⟩ := edge ha hab.symm hz hzy
      exact ⟨j, h₂, .inr h₁⟩
    simpa only [tz _ hzy, tz _ hay, tz _ hby] using
      ht.tops a (mem ha hay) b (mem hb hby) hab z (mem hz hzy)
  · intro w hw z hz hzw
    by_cases hwy : w = y
    · subst hwy
      rw [ty, ty, tz _ hzw, tz _ hzw]
      exact up hz hzw
    by_cases hzy : z = y
    · subst hzy
      simp only [ty, tz _ hwy]
      exact (h.prec_or hw hy hwy).imp (fun e => l₁ w (mem (h.sub hw) hwy) ⟨w, hw, e, le_rfl⟩)
        fun e => l₂ w (mem (h.sub hw) hwy) ⟨w, hw, e, le_rfl⟩
    simpa only [tz _ hwy, tz _ hzy] using ht.front w (old hw hwy) z (mem hz hzy) hzw
  · intro v hv w hw hvw
    by_cases hvy : v = y
    · subst hvy
      have hwv := hvw.ne.symm
      have hwS := mem (h.sub hw) hwv
      simp only [ty, tz _ hwv]
      exact ⟨g₁ w hwS fun u hu huv =>
        (ord hu huv.ne hw hwv (h.trans hu hv hw huv hvw)).1, l₂ w hwS ⟨w, hw, hvw, le_rfl⟩⟩
    by_cases hwy : w = y
    · subst hwy
      have hvS := mem (h.sub hv) hvy
      simp only [ty, tz _ hvy]
      exact ⟨l₁ v hvS ⟨v, hv, hvw, le_rfl⟩, g₂ v hvS fun u hu hwu =>
        (ord hv hvy hu hwu.ne.symm (h.trans hv hw hu hvw hwu)).2⟩
    simpa only [tz _ hvy, tz _ hwy] using ord hv hvy hw hwy hvw

private theorem Front.exists_ranked (h : Front D S W p) : ∃ t, Ranked G S W p t := by
  classical
  induction hn : S.card using Nat.strong_induction_on generalizing S W p with
  | _ n ih =>
    have main {W : Finset V} {p : V → V → ℤ} (h : Front D S W p) (hW : W.Nonempty) :
        ∃ t, Ranked G S W p t := by
      obtain ⟨y, hy, hc⟩ := h.exists_chordless hW
      obtain ⟨t, ht⟩ := ih _ (hn ▸ Finset.card_erase_lt_of_mem (h.sub hy)) (h.delete hy) rfl
      exact h.extend hy hc ht
    rcases W.eq_empty_or_nonempty with rfl | hW
    · rcases S.eq_empty_or_nonempty with rfl | hS
      · exact ⟨fun _ _ => 0, by simp, by simp, by simp⟩
      obtain ⟨v, -, hv⟩ := exists_front D hS
      obtain ⟨t, ht⟩ := main hv ⟨v, by simp⟩
      exact ⟨t, ht.tops, by simp, by simp⟩
    · exact main h hW

/-- A planar graph on `n` vertices has three rankings with values below `n` in which every vertex
tops every edge. -/
private theorem exists_tops {n : ℕ} {G : SimpleGraph (Fin n)} (hG : G.IsPlanar) :
    ∃ r : Fin n → Fin 3 → ℕ, (∀ v j, r v j < n) ∧ ∀ a b z, G.Adj a b → Tops r a b z := by
  classical
  rcases isEmpty_or_nonempty (Fin n) with hn | hn
  · exact ⟨fun _ _ => 0, fun v => hn.elim v, fun a => hn.elim a⟩
  obtain ⟨D⟩ := drawing_of_planar hG
  have h : Front D Finset.univ ∅ fun _ _ => 0 := ⟨by simp, by simp, by simp, by simp, by simp⟩
  obtain ⟨t, ht⟩ := h.exists_ranked
  refine ⟨fun v j => (Finset.univ.filter fun u => t j u < t j v).card, fun v j => ?_,
    fun a b z hab => ?_⟩
  · have : Finset.univ.filter (fun u => t j u < t j v) ⊂ Finset.univ :=
      Finset.filter_ssubset.mpr ⟨v, Finset.mem_univ v, lt_irrefl _⟩
    simpa using Finset.card_lt_card this
  · have up {j : Fin 3} {a : Fin n} (hlt : t j a < t j z) :
        (Finset.univ.filter fun u => t j u < t j a).card <
          (Finset.univ.filter fun u => t j u < t j z).card := by
      refine Finset.card_lt_card ⟨fun u hu => ?_, fun hs => ?_⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, (Finset.mem_filter.mp hu).2.trans hlt⟩
      · exact lt_irrefl _
          (Finset.mem_filter.mp (hs (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hlt⟩))).2
    obtain ⟨j, h₁, h₂⟩ := ht.tops a (Finset.mem_univ a) b (Finset.mem_univ b) hab z
      (Finset.mem_univ z)
    exact ⟨j, h₁.imp id up, h₂.imp id up⟩

end Fronts

/-! ### The check on decoded values -/

section Check

open MinimumMaximalMatching (Graph MinimumMaximalMatchingInstance MinimumMaximalMatchingFeasible)

/-- An edge of the instance, as a pair of vertices. -/
private abbrev Edge := ℕ × ℕ

/-- A row of a certificate: a vertex, its three ranks and three slots for its neighbors. -/
private abbrev Row := ℕ × (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)

/-- A certificate: the rows and the edges of the matching. -/
private abbrev Cert := List Row × List Edge

/-- The pairs `e` and `f` have no common entry. -/
private def apart (e f : Edge) : Bool :=
  !(decide (e.1 = f.1) || decide (e.1 = f.2) || decide (e.2 = f.1) || decide (e.2 = f.2))

/-- The row `z` tops the pair of rows `x` and `y`. -/
private def topped (x y z : Row) : Bool :=
  (decide (z.1 = x.1) || decide (x.2.1.1 < z.2.1.1)) &&
      (decide (z.1 = y.1) || decide (y.2.1.1 < z.2.1.1)) ||
    (decide (z.1 = x.1) || decide (x.2.1.2.1 < z.2.1.2.1)) &&
      (decide (z.1 = y.1) || decide (y.2.1.2.1 < z.2.1.2.1)) ||
    (decide (z.1 = x.1) || decide (x.2.1.2.2 < z.2.1.2.2)) &&
      (decide (z.1 = y.1) || decide (y.2.1.2.2 < z.2.1.2.2))

/-- The vertex `u` fills a neighbor slot of the row `x`. -/
private def slotted (x : Row) (u : ℕ) : Bool :=
  decide (u = x.2.2.1) || decide (u = x.2.2.2.1) || decide (u = x.2.2.2.2)

/-- The instance is well formed, apart from the restriction to planar graphs of degree three. -/
private def formed (i : MinimumMaximalMatchingInstance) : Bool :=
  i.2.1.zipIdx.all (fun e => i.2.1.zipIdx.all fun f =>
      decide (e.2 = f.2) || !(decide (e.1.1 = f.1.1) && decide (e.1.2 = f.1.2))) &&
    i.2.1.all (fun e => decide (e.1 < i.1) && decide (e.2 < i.1) &&
      i.2.1.all fun f => !(decide (e.1 = f.2) && decide (e.2 = f.1))) &&
    decide (0 < i.2.2) && !decide (i.2.1.length < i.2.2)

/-- Both ends of each edge have rows, the ends fill slots of each other, and every row tops every
edge. -/
private def rowed (es : List Edge) (T : List Row) : Bool :=
  es.all fun e =>
    T.any (fun x => decide (x.1 = e.1)) && T.any (fun x => decide (x.1 = e.2)) &&
      T.all fun x =>
        (!decide (x.1 = e.1) || slotted x e.2) && (!decide (x.1 = e.2) || slotted x e.1) &&
          T.all fun y => T.all fun z =>
            !decide (x.1 = e.1) || !decide (y.1 = e.2) || topped x y z

/-- The list `M` is a maximal matching of at most `K` edges. -/
private def matched (i : MinimumMaximalMatchingInstance) (M : List Edge) : Bool :=
  !decide (i.2.2 < M.length) &&
    M.all (fun m => i.2.1.any (fun e => decide (e.1 = m.1) && decide (e.2 = m.2)) &&
      M.all fun f => decide (m.1 = f.1) && decide (m.2 = f.2) || apart m f) &&
    i.2.1.all fun e => M.any fun m => !apart e m

/-- The check of a certificate `c` for the instance `i`. -/
private def check (i : MinimumMaximalMatchingInstance) (c : Cert) : Bool :=
  formed i && rowed i.2.1 c.1 && matched i c.2

private theorem formed_iff (i : MinimumMaximalMatchingInstance) :
    formed i = true ↔ MinimumMaximalMatching.WellFormed i := by
  obtain ⟨n, es, k⟩ := i
  have nodup : (∀ e ∈ es.zipIdx, ∀ f ∈ es.zipIdx,
      e.2 = f.2 ∨ (e.1.1 = f.1.1 → ¬e.1.2 = f.1.2)) ↔ es.Nodup := by
    rw [List.nodup_iff_getElem?_ne_getElem?]
    constructor
    · intro h a b hab hb e
      have ha : a < es.length := hab.trans hb
      have e' : es[a] = es[b] := by simpa [ha, hb] using e
      have hd := h (es[a], a) (List.mem_zipIdx_iff_getElem?.mpr (by simp [ha])) (es[b], b)
        (List.mem_zipIdx_iff_getElem?.mpr (by simp [hb]))
      rcases hd with h | h
      · exact hab.ne h
      · exact h (congrArg Prod.fst e') (congrArg Prod.snd e')
    · rintro h ⟨x, a⟩ hx ⟨y, b⟩ hy
      rw [List.mem_zipIdx_iff_getElem?] at hx hy
      by_contra! hn
      obtain ⟨hab, h₁, h₂⟩ := hn
      obtain rfl : x = y := Prod.ext h₁ h₂
      rcases lt_or_gt_of_ne hab with l | l
      · exact h a b l (List.getElem?_eq_some_iff.mp hy).1 (hx.trans hy.symm)
      · exact h b a l (List.getElem?_eq_some_iff.mp hx).1 (hy.trans hx.symm)
  simp only [formed, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    Bool.not_eq_true', Bool.and_eq_false_imp, decide_eq_false_iff_not, not_lt, nodup]
  constructor
  · rintro ⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩
    refine ⟨⟨h₁, fun e he => ⟨(h₂ e he).1.1, (h₂ e he).1.2, fun e' => ?_, fun hr => ?_⟩⟩, h₃, h₄⟩
    · exact (h₂ e he).2 e he e' e'.symm
    · exact (h₂ e he).2 _ hr rfl rfl
  · rintro ⟨⟨h₁, h₂⟩, h₃, h₄⟩
    refine ⟨⟨⟨h₁, fun e he => ⟨⟨(h₂ e he).1, (h₂ e he).2.1⟩, fun f hf e₁ e₂ => ?_⟩⟩, h₃⟩, h₄⟩
    exact (h₂ e he).2.2.2 (by rw [e₁, e₂]; exact hf)

variable {n k : ℕ} {es : List Edge}

private theorem adj_iff (hw : MinimumMaximalMatching.WellFormed (n, es, k)) {u v : Fin n} :
    (Graph (n, es, k)).Adj u v ↔ (u.val, v.val) ∈ es ∨ (v.val, u.val) ∈ es := by
  unfold Graph Cslib.Complexity.Karp.edgeGraph
  rw [SimpleGraph.fromRel_adj]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  rintro rfl
  exact (hw.1.2 _ (h.elim id id)).2.2.1 rfl

/-! ### The matching -/

private theorem matched_sound (hw : MinimumMaximalMatching.WellFormed (n, es, k)) {M : List Edge}
    (h : matched (n, es, k) M = true) : MinimumMaximalMatchingFeasible (n, es, k) := by
  classical
  simp only [matched, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_lt,
    List.all_eq_true, List.any_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hlen, hM⟩, hdom⟩ := h
  have sub {m : Edge} (hm : m ∈ M) : m ∈ es := by
    obtain ⟨e, he, h₁, h₂⟩ := (hM m hm).1
    exact (Prod.ext h₁ h₂ : e = m) ▸ he
  have same {m f : Edge} (hm : m ∈ M) (hf : f ∈ M) (h : apart m f = false) :
      m.1 = f.1 ∧ m.2 = f.2 :=
    ((hM m hm).2 f hf).resolve_right (by simp [h])
  let P : (Graph (n, es, k)).Subgraph :=
    { verts := {v | ∃ w : Fin n, (v.val, w.val) ∈ M ∨ (w.val, v.val) ∈ M}
      Adj := fun v w => (v.val, w.val) ∈ M ∨ (w.val, v.val) ∈ M
      adj_sub := fun h => (adj_iff hw).mpr (h.imp sub sub)
      edge_vert := fun h => ⟨_, h⟩
      symm := ⟨fun _ _ h => h.symm⟩ }
  refine ⟨P, ?_, ?_, ?_⟩
  · rintro v ⟨w, hvw⟩
    refine ⟨w, hvw, fun u hu => Fin.ext ?_⟩
    rcases hvw with a | a <;> rcases hu with b | b <;>
    · have := same a b (by simp [apart])
      dsimp only at this
      omega
  · refine (Set.ncard_le_ncard_of_injOn (Sym2.map Fin.val)
      (t := ((M.map fun m => s(m.1, m.2)).toFinset : Set (Sym2 ℕ))) ?_
      (Sym2.map.injective Fin.val_injective).injOn (Finset.finite_toSet _)).trans ?_
    · rintro ⟨v, w⟩ he
      rw [Finset.mem_coe, List.mem_toFinset, List.mem_map]
      rcases (he : (v.val, w.val) ∈ M ∨ (w.val, v.val) ∈ M) with h | h
      · exact ⟨_, h, rfl⟩
      · exact ⟨_, h, Sym2.eq_swap⟩
    · rw [Set.ncard_coe_finset]
      exact (List.toFinset_card_le _).trans (by simpa using hlen)
  · intro u v huv _
    have key {a b : Fin n} (hab : (a.val, b.val) ∈ es) : ∃ w, P.Adj a w ∨ P.Adj b w := by
      obtain ⟨⟨c, d⟩, hm, h⟩ := hdom _ hab
      obtain ⟨hc, hd, -⟩ := hw.1.2 _ (sub hm)
      simp only [apart, Bool.not_eq_false', Bool.or_eq_true, decide_eq_true_eq] at h
      rcases h with ((h | h) | h) | h
      · exact ⟨⟨d, hd⟩, .inl (.inl (by rw [h]; exact hm))⟩
      · exact ⟨⟨c, hc⟩, .inl (.inr (by rw [h]; exact hm))⟩
      · exact ⟨⟨d, hd⟩, .inr (.inl (by rw [h]; exact hm))⟩
      · exact ⟨⟨c, hc⟩, .inr (.inr (by rw [h]; exact hm))⟩
    rcases (adj_iff hw).mp huv with h | h
    · exact key h
    · exact (key h).imp fun _ => Or.symm

private theorem matched_complete (hw : MinimumMaximalMatching.WellFormed (n, es, k))
    (hf : MinimumMaximalMatchingFeasible (n, es, k)) :
    ∃ M : List Edge, (∀ m ∈ M, m ∈ es) ∧ M.length ≤ es.length ∧
      matched (n, es, k) M = true := by
  classical
  obtain ⟨P, hP, hsize, hmax⟩ := hf
  let M := es.filter fun e => ∃ u v : Fin n, P.Adj u v ∧ (u.val, v.val) = e
  have get {m : Edge} (hm : m ∈ M) : m ∈ es ∧ ∃ u v : Fin n, P.Adj u v ∧ (u.val, v.val) = m := by
    simpa [M] using hm
  have put {u v : Fin n} (h : P.Adj u v) : (u.val, v.val) ∈ M ∨ (v.val, u.val) ∈ M := by
    refine ((adj_iff hw).mp h.adj_sub).imp (fun he => ?_) fun he => ?_
    · exact List.mem_filter.mpr ⟨he, decide_eq_true ⟨u, v, h, rfl⟩⟩
    · exact List.mem_filter.mpr ⟨he, decide_eq_true ⟨v, u, h.symm, rfl⟩⟩
  have hlen : M.length ≤ k := by
    have hinj : ∀ e ∈ M, ∀ f ∈ M, s(e.1, e.2) = s(f.1, f.2) → e = f := by
      intro e he f hf h
      rcases Sym2.eq_iff.mp h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · exact Prod.ext h₁ h₂
      · exact ((hw.1.2 e (get he).1).2.2.2 (by rw [h₁, h₂]; exact (get hf).1)).elim
    calc M.length = (M.map fun e => s(e.1, e.2)).toFinset.card := by
          rw [List.toFinset_card_of_nodup ((hw.1.1.filter _).map_on hinj), List.length_map]
      _ ≤ (Sym2.map Fin.val '' P.edgeSet).ncard := by
          rw [← Set.ncard_coe_finset]
          refine Set.ncard_le_ncard (fun e he => ?_) ((Set.toFinite _).image _)
          rw [Finset.mem_coe, List.mem_toFinset, List.mem_map] at he
          obtain ⟨m, hm, rfl⟩ := he
          obtain ⟨-, u, v, huv, rfl⟩ := get hm
          exact ⟨s(u, v), huv, rfl⟩
      _ ≤ P.edgeSet.ncard := Set.ncard_image_le (Set.toFinite _)
      _ ≤ k := hsize
  refine ⟨M, fun m hm => (get hm).1, List.length_filter_le _ _, ?_⟩
  simp only [matched, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_lt,
    List.all_eq_true, List.any_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  refine ⟨⟨hlen, fun m hm => ⟨⟨m, (get hm).1, rfl, rfl⟩, fun f hf => ?_⟩⟩, fun e he => ?_⟩
  · -- Two edges of a matching with a common end are equal.
    obtain ⟨hme, a, b, hab, rfl⟩ := get hm
    obtain ⟨hfe, c, d, hcd, rfl⟩ := get hf
    by_cases h : apart (a.val, b.val) (c.val, d.val) = true
    · exact .inr h
    refine .inl ?_
    have hr := (hw.1.2 _ hme).2.2.2
    simp only [apart, Bool.not_eq_true', Bool.not_eq_false, Bool.or_eq_true, decide_eq_true_eq,
      Fin.val_inj] at h
    rcases h with ((rfl | rfl) | rfl) | rfl
    · rw [hP.eq_of_adj_left hab hcd]
      exact ⟨rfl, rfl⟩
    · obtain rfl := hP.eq_of_adj_left hab hcd.symm
      exact (hr hfe).elim
    · obtain rfl := hP.eq_of_adj_left hab.symm hcd
      exact (hr hfe).elim
    · rw [hP.eq_of_adj_left hab.symm hcd.symm]
      exact ⟨rfl, rfl⟩
  · obtain ⟨h₁, h₂, -⟩ := hw.1.2 e he
    let u : Fin n := ⟨e.1, h₁⟩
    let v : Fin n := ⟨e.2, h₂⟩
    have huv : (Graph (n, es, k)).Adj u v := (adj_iff hw).mpr (.inl he)
    have hit {a b : Fin n} (hab : P.Adj a b) (ha : a = u ∨ a = v) :
        ∃ m ∈ M, apart e m = false := by
      rcases put hab with h | h <;> refine ⟨_, h, ?_⟩ <;> rcases ha with rfl | rfl <;>
        simp [apart, u, v]
    by_cases hm : P.Adj u v
    · exact hit hm (.inl rfl)
    · obtain ⟨w, h | h⟩ := hmax u v huv hm
      · exact hit h (.inl rfl)
      · exact hit h (.inr rfl)

/-! ### The rows -/

open Classical in
private theorem degree_le_three_iff (G : SimpleGraph (Fin n)) (v : Fin n) : G.degree v ≤ 3 ↔
    ∃ a b c : Fin n, ∀ u, G.Adj v u → u = a ∨ u = b ∨ u = c := by
  rw [← G.card_neighborFinset_eq_degree]
  constructor
  · intro h
    have mem (u : Fin n) (hu : G.Adj v u) : u ∈ (G.neighborFinset v).toList := by simpa using hu
    rw [← Finset.length_toList] at h
    rcases e : (G.neighborFinset v).toList with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, l⟩⟩⟩⟩ <;>
      rw [e] at mem h
    · exact ⟨v, v, v, fun u hu => by simpa using mem u hu⟩
    · exact ⟨a, a, a, fun u hu => by simpa using mem u hu⟩
    · exact ⟨a, b, b, fun u hu => by simpa using mem u hu⟩
    · exact ⟨a, b, c, fun u hu => by simpa using mem u hu⟩
    · simp only [List.length_cons] at h
      omega
  · rintro ⟨a, b, c, h⟩
    refine (Finset.card_le_card (t := {a, b, c}) fun u hu => ?_).trans Finset.card_le_three
    simpa using h u ((G.mem_neighborFinset v u).mp hu)

/-- The three ranks in a row. -/
private def ranks (x : Row) : Fin 3 → ℕ := ![x.2.1.1, x.2.1.2.1, x.2.1.2.2]

private theorem topped_iff (x y z : Row) : topped x y z = true ↔
    ∃ j, (z.1 = x.1 ∨ ranks x j < ranks z j) ∧ (z.1 = y.1 ∨ ranks y j < ranks z j) := by
  simp [topped, ranks, Fin.exists_fin_succ, or_assoc]

open Classical in
private theorem rowed_sound (hw : MinimumMaximalMatching.WellFormed (n, es, k)) {T : List Row}
    (h : rowed es T = true) : (Graph (n, es, k)).IsPlanar ∧
      ∀ v, (Graph (n, es, k)).degree v ≤ 3 := by
  let G := Graph (n, es, k)
  simp only [rowed, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    List.all_eq_true, List.any_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  have named (v : Fin n) (hv : ∃ u, G.Adj v u) : ∃ x ∈ T, x.1 = v.val := by
    obtain ⟨u, hu⟩ := hv
    rcases (adj_iff hw).mp hu with he | he
    · exact (h _ he).1.1
    · exact (h _ he).1.2
  choose R hR hRv using named
  let S : Fin n → Row := fun v => if hv : ∃ u, G.Adj v u then R v hv else (0, (0, 0, 0), 0, 0, 0)
  have hS {v : Fin n} (hv : ∃ u, G.Adj v u) : S v ∈ T ∧ (S v).1 = v.val := by
    simp only [S, dite_eq_left hv]
    exact ⟨hR v hv, hRv v hv⟩
  constructor
  · refine isPlanar_of_tops (fun v => ranks (S v)) fun a b z hab hz => ?_
    have go {a b : Fin n} (he : (a.val, b.val) ∈ es) : Tops (fun v => ranks (S v)) a b z := by
      have hab : G.Adj a b := (adj_iff hw).mpr (.inl he)
      have ha := hS ⟨b, hab⟩
      have hb := hS ⟨a, hab.symm⟩
      have hz := hS hz
      have ht := (((h _ he).2 _ ha.1).2 _ hb.1 _ hz.1).resolve_left (by simp [ha.2, hb.2])
      simp only [topped_iff, ha.2, hb.2, hz.2, Fin.val_inj] at ht
      exact ht
    rcases (adj_iff hw).mp hab with he | he
    · exact go he
    · obtain ⟨j, h₁, h₂⟩ := go he
      exact ⟨j, h₂, h₁⟩
  · intro v
    by_cases hv : ∃ u, G.Adj v u
    · obtain ⟨hT, hSv⟩ := hS hv
      rw [← G.card_neighborFinset_eq_degree, ← Finset.card_map Fin.valEmbedding]
      refine (Finset.card_le_card (t := {(S v).2.2.1, (S v).2.2.2.1, (S v).2.2.2.2})
        fun w hu => ?_).trans Finset.card_le_three
      obtain ⟨u, hvu, rfl⟩ := Finset.mem_map.mp hu
      replace hu := (G.mem_neighborFinset v u).mp hvu
      have hs : slotted (S v) u.val = true := by
        rcases (adj_iff hw).mp hu with he | he
        · exact ((h _ he).2 _ hT).1.1.resolve_left (by simp [hSv])
        · exact ((h _ he).2 _ hT).1.2.resolve_left (by simp [hSv])
      simpa [slotted, or_assoc] using hs
    · rw [← G.card_neighborFinset_eq_degree, Finset.card_eq_zero.mpr]
      · exact Nat.zero_le 3
      · exact Finset.eq_empty_of_forall_notMem fun u hu =>
          hv ⟨u, (G.mem_neighborFinset v u).mp hu⟩

open Classical in
private theorem rowed_complete (hw : MinimumMaximalMatching.WellFormed (n, es, k))
    (hp : (Graph (n, es, k)).IsPlanar) (hd : ∀ v, (Graph (n, es, k)).degree v ≤ 3) :
    ∃ T : List Row, T.length = 2 * es.length ∧
      (∀ x ∈ T, x.1 < n ∧ (x.2.1.1 < n ∧ x.2.1.2.1 < n ∧ x.2.1.2.2 < n) ∧
        x.2.2.1 < n ∧ x.2.2.2.1 < n ∧ x.2.2.2.2 < n) ∧ rowed es T = true := by
  obtain ⟨r, hr, ht⟩ := exists_tops hp
  choose a b c hs using fun v => (degree_le_three_iff _ v).mp (hd v)
  let row : Fin n → Row := fun v => (v.val, (r v 0, r v 1, r v 2), (a v).val, (b v).val, (c v).val)
  let total : ℕ → Row := fun v => if h : v < n then row ⟨v, h⟩ else (0, (0, 0, 0), 0, 0, 0)
  let T := (es.map Prod.fst ++ es.map Prod.snd).map total
  have ofFin (v : Fin n) : total v.val = row v := dite_eq_left v.isLt
  have only {x : Row} (hx : x ∈ T) : ∃ v : Fin n, x = row v := by
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx
    have hvn : v < n := by
      rcases List.mem_append.mp hv with h | h <;> obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
      · exact (hw.1.2 e he).1
      · exact (hw.1.2 e he).2.1
    exact ⟨⟨v, hvn⟩, dite_eq_left hvn⟩
  refine ⟨T, by simp [T]; omega, fun x hx => ?_, ?_⟩
  · obtain ⟨v, rfl⟩ := only hx
    exact ⟨v.isLt, ⟨hr v 0, hr v 1, hr v 2⟩, (a v).isLt, (b v).isLt, (c v).isLt⟩
  simp only [rowed, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    List.all_eq_true, List.any_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  intro e he
  let u : Fin n := ⟨e.1, (hw.1.2 e he).1⟩
  let v : Fin n := ⟨e.2, (hw.1.2 e he).2.1⟩
  have huv : (Graph (n, es, k)).Adj u v := (adj_iff hw).mpr (.inl he)
  refine ⟨⟨⟨row u, ?_, rfl⟩, ⟨row v, ?_, rfl⟩⟩, fun x hx => ?_⟩
  · exact List.mem_map.mpr ⟨e.1, List.mem_append_left _ (List.mem_map_of_mem he), ofFin u⟩
  · exact List.mem_map.mpr ⟨e.2, List.mem_append_right _ (List.mem_map_of_mem he), ofFin v⟩
  obtain ⟨w, rfl⟩ := only hx
  have slot {w x : Fin n} (h : (Graph (n, es, k)).Adj w x) : slotted (row w) x.val = true := by
    rcases hs w x h with h | h | h <;> simp [slotted, row, h]
  refine ⟨⟨?_, ?_⟩, fun y hy z hz => ?_⟩
  · refine or_iff_not_imp_left.mpr fun h => ?_
    obtain rfl : w = u := Fin.ext (not_not.mp h)
    exact slot huv
  · refine or_iff_not_imp_left.mpr fun h => ?_
    obtain rfl : w = v := Fin.ext (not_not.mp h)
    exact slot huv.symm
  · obtain ⟨y, rfl⟩ := only hy
    obtain ⟨z, rfl⟩ := only hz
    refine or_iff_not_imp_left.mpr fun h => ?_
    push Not at h
    obtain rfl : w = u := Fin.ext h.1
    obtain rfl : y = v := Fin.ext h.2
    obtain ⟨j, h₁, h₂⟩ := ht u v z huv
    have hrow (x : Fin n) (j : Fin 3) : ranks (row x) j = r x j := by fin_cases j <;> rfl
    exact (topped_iff _ _ _).mpr ⟨j, by simpa [hrow, row, Fin.val_inj] using h₁,
      by simpa [hrow, row, Fin.val_inj] using h₂⟩

/-! ### The certificate is short -/

open BitstringEncoding Cslib.Complexity.PolynomialEncoding

private theorem encoded_list_length_le {α : Type} [BitstringEncoding α] {l : List α} {b : ℕ}
    (h : ∀ a ∈ l, (bitEncode a).length ≤ b) : (bitEncode l).length ≤ l.length * (2 * b + 1) := by
  induction l with
  | nil => simp [PolyRaw.encode_nil]
  | cons a l ih =>
    have h₁ := h a List.mem_cons_self
    have h₂ := ih fun c hc => h c (List.mem_cons_of_mem a hc)
    rw [PolyRaw.encode_cons, List.length_append, length_delimit, List.length_cons,
      Nat.add_mul, Nat.one_mul]
    omega

private theorem check_complete {i : MinimumMaximalMatchingInstance}
    (hw : WellFormed i) (hf : MinimumMaximalMatchingFeasible i) :
    ∃ c : Cert, check i c = true ∧
      (bitEncode c).length ≤ 150 * ((bitEncode i).length + 1) ^ 2 := by
  obtain ⟨n, es, k⟩ := i
  obtain ⟨hw, hp, hd⟩ := hw
  obtain ⟨M, hMes, hMlen, hM⟩ := matched_complete hw hf
  obtain ⟨T, hTlen, hTn, hT⟩ := rowed_complete hw hp hd
  refine ⟨(T, M), by simp [check, (formed_iff _).mpr hw, hT, hM], ?_⟩
  let L := (bitEncode (n, es, k)).length
  have hL : 2 * (bitEncode n).length + 2 * (bitEncode es).length ≤ L := by
    simp only [L, PolyRaw.encode_pair, List.length_append, length_delimit]
    omega
  have hes := PolyRaw.length_le_encode_list es
  have small {a : ℕ} (ha : a < n) : (bitEncode a).length ≤ L := by
    have := Nat.size_le_size ha.le
    rw [← BinaryNatEncoding.length_bitEncode, ← BinaryNatEncoding.length_bitEncode] at this
    omega
  have h₁ : (bitEncode T).length ≤ T.length * (2 * (17 * L + 8) + 1) := by
    refine encoded_list_length_le fun x hx => ?_
    obtain ⟨h₁, ⟨h₂, h₃, h₄⟩, h₅, h₆, h₇⟩ := hTn x hx
    simp only [PolyRaw.encode_prod, List.length_append, length_delimit]
    linarith [small h₁, small h₂, small h₃, small h₄, small h₅, small h₆, small h₇]
  have h₂ : (bitEncode M).length ≤ M.length * (2 * (3 * L + 1) + 1) := by
    refine encoded_list_length_le fun x hx => ?_
    obtain ⟨h₁, h₂, -⟩ := hw.1.2 x (hMes x hx)
    simp only [PolyRaw.encode_prod, List.length_append, length_delimit]
    linarith [small h₁, small h₂]
  have h₃ : T.length * (2 * (17 * L + 8) + 1) ≤ (2 * L) * (2 * (17 * L + 8) + 1) :=
    Nat.mul_le_mul_right _ (by omega)
  have h₄ : M.length * (2 * (3 * L + 1) + 1) ≤ L * (2 * (3 * L + 1) + 1) :=
    Nat.mul_le_mul_right _ (by omega)
  rw [PolyRaw.encode_pair, List.length_append, length_delimit]
  change _ ≤ 150 * (L + 1) ^ 2
  nlinarith

private theorem check_sound {i : MinimumMaximalMatchingInstance} {c : Cert}
    (h : check i c = true) : WellFormed i ∧ MinimumMaximalMatchingFeasible i := by
  obtain ⟨n, es, k⟩ := i
  simp only [check, Bool.and_eq_true, formed_iff] at h
  obtain ⟨⟨hw, hT⟩, hM⟩ := h
  obtain ⟨hp, hd⟩ := rowed_sound hw hT
  exact ⟨⟨hw, hp, hd⟩, matched_sound hw hM⟩

/-! ### The check takes polynomial time -/

section Raw

variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

private theorem rawFst {f : α → β × γ} (hf : PolyRaw f) : PolyRaw fun a => (f a).1 :=
  hf.comp PolyRaw.fst

private theorem rawSnd {f : α → β × γ} (hf : PolyRaw f) : PolyRaw fun a => (f a).2 :=
  hf.comp PolyRaw.snd

private theorem rawAnd {p q : α → Bool} (hp : PolyRaw p) (hq : PolyRaw q) :
    PolyRaw fun a => p a && q a := .boolOp and hp hq

private theorem rawOr {p q : α → Bool} (hp : PolyRaw p) (hq : PolyRaw q) :
    PolyRaw fun a => p a || q a := .boolOp or hp hq

private theorem rawNot {p : α → Bool} (hp : PolyRaw p) : PolyRaw fun a => !p a :=
  .boolOp (fun b _ => !b) hp hp

private theorem rawEq {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun a => decide (f a = g a) := (hf.pair hg).comp PolyRaw.natEq

private theorem rawLt {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun a => decide (f a < g a) := (hf.pair hg).comp PolyRaw.natLt

private theorem rawLength {l : α → List β} (hl : PolyRaw l) : PolyRaw fun a => (l a).length :=
  hl.comp PolyRaw.length

private theorem rawZipIdx {l : α → List β} (hl : PolyRaw l) : PolyRaw fun a => (l a).zipIdx :=
  hl.comp PolyRaw.zipIdx

/-- All entries pass a test exactly when the list of failures has length zero. -/
private theorem rawAll {l : α → List β} {p : α → β → Bool} (hl : PolyRaw l)
    (hp : PolyRaw fun q : α × β => p q.1 q.2) : PolyRaw fun a => (l a).all (p a) := by
  have h := rawEq (rawLength (hl.listFlatMap (f := fun a b => if p a b then [] else [0])
    (hp.ite .nil (.const [0])))) (.const 0)
  refine h.congr fun a => ?_
  rw [Bool.eq_iff_iff, decide_eq_true_eq, List.length_eq_zero_iff, List.flatMap_eq_nil_iff,
    List.all_eq_true]
  exact forall₂_congr fun b _ => by cases p a b <;> simp

private theorem rawAny {l : α → List β} {p : α → β → Bool} (hl : PolyRaw l)
    (hp : PolyRaw fun q : α × β => p q.1 q.2) : PolyRaw fun a => (l a).any (p a) :=
  (rawNot (rawAll hl (p := fun a b => !p a b) (rawNot hp))).congr fun _ =>
    List.any_eq_not_all_not.symm

private theorem raw_check :
    PolyRaw fun q : MinimumMaximalMatchingInstance × Cert => check q.1 q.2 := by
  simp only [check, formed, rowed, matched, topped, slotted, apart]
  repeat' first
    | with_reducible exact PolyRaw.id
    | with_reducible exact PolyRaw.const _
    | with_reducible apply rawAnd
    | with_reducible apply rawOr
    | with_reducible apply rawNot
    | with_reducible apply rawEq
    | with_reducible apply rawLt
    | with_reducible apply rawAll
    | with_reducible apply rawAny
    | with_reducible apply rawLength
    | with_reducible apply rawZipIdx
    | with_reducible apply rawFst
    | with_reducible apply rawSnd

/-- Decoding and encoding again lengthens a bit string polynomially at most. -/
private theorem exists_length_bound (h : PolyCanonical α) : ∃ q : Polynomial ℕ,
    ∀ x (a : α), bitDecode x = some a → (bitEncode a).length ≤ q.eval x.length := by
  obtain ⟨C, hC, he⟩ := h
  obtain ⟨q, hq⟩ := ComplexityTheory.IsPolyTime.length_bound hC
  exact ⟨q, fun x a hx => he x a hx ▸ hq x⟩

end Raw

end Check

open BitstringEncoding Cslib.Complexity.PolynomialEncoding in
open MinimumMaximalMatching (MinimumMaximalMatchingInstance MinimumMaximalMatchingFeasible) in
/-- **MINIMUM MAXIMAL MATCHING belongs to NP on planar graphs of maximum degree 3.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem minimumMaximalMatchingPlanarDegreeThree_mem_NP :
    minimumMaximalMatchingPlanarDegreeThreeDec ∈ Cslib.Complexity.NP := by
  classical
  have ce : PolyCanonical (List Edge) :=
    polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat)
  have ci : PolyCanonical MinimumMaximalMatchingInstance :=
    polyCanonical_prod polyCanonical_nat (polyCanonical_prod ce polyCanonical_nat)
  have c₃ : PolyCanonical (ℕ × ℕ × ℕ) :=
    polyCanonical_prod polyCanonical_nat (polyCanonical_prod polyCanonical_nat polyCanonical_nat)
  have cc : PolyCanonical Cert :=
    polyCanonical_prod (polyCanonical_list (polyCanonical_prod polyCanonical_nat
      (polyCanonical_prod c₃ c₃))) ce
  have de : FrameLoop.PolyDecodable (List Edge) := FrameLoop.polyDecodable_list
    (FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat FrameLoop.polyDecodable_nat)
  have di : FrameLoop.PolyDecodable MinimumMaximalMatchingInstance :=
    FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat
      (FrameLoop.polyDecodable_prod de FrameLoop.polyDecodable_nat)
  have d₃ : FrameLoop.PolyDecodable (ℕ × ℕ × ℕ) :=
    FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat
      (FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat FrameLoop.polyDecodable_nat)
  have dc : FrameLoop.PolyDecodable Cert :=
    FrameLoop.polyDecodable_prod (FrameLoop.polyDecodable_list
      (FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat
        (FrameLoop.polyDecodable_prod d₃ d₃))) de
  obtain ⟨q, hq⟩ := exists_length_bound ci
  refine DirectedTwoDisjointConnectingPaths.mem_NP_of_check
    (P := fun i => WellFormed i ∧ MinimumMaximalMatchingFeasible i) (fun x => ?_)
    (check := check) (R := fun x w =>
      (bitDecode (α := MinimumMaximalMatchingInstance × Cert) (delimit x ++ w)).elim false
        fun q => check q.1 q.2) (fun {x w i c} hx hw => ?_) di dc
    (fun hX hW => (FrameLoop.polyPack hX hW).comp (PolyRaw.decodeElim (polyCanonical_prod ci cc)
      (FrameLoop.polyDecodable_prod di dc) raw_check false))
    ((Polynomial.C 150 * (Polynomial.X + 1) ^ 2).comp q) (fun i c => check_sound)
    fun x i hx hi => ?_
  · unfold minimumMaximalMatchingPlanarDegreeThreeDec
    cases bitDecode (α := MinimumMaximalMatchingInstance) x <;> simp
  · rw [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit]
    simp only [Option.bind_some, hx, hw, Option.map_some, Option.elim_some]
  · obtain ⟨c, hc, hlen⟩ := check_complete hi.1 hi.2
    refine ⟨c, hc, hlen.trans ?_⟩
    simp only [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ (hq x i hx)) 2)

end MetaMathlibExt.Complexity.NPComplete.MinimumMaximalMatchingPlanarDegreeThree
