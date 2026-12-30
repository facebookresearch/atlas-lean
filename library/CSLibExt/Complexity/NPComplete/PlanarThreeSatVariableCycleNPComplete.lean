/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PlanarThreeSatVariableCycleDefs
public import CSLibExt.Computability.Complexity.Defs
import MathlibExt.Combinatorics.Graph.FiveColorDrawing
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.DirectedTwoDisjointConnectingPathsMemNP
import CSLibExt.Complexity.NPComplete.EnvyFreeAllocation.Membership
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.Karp.MonotoneThreeSat
import CSLibExt.Computability.Complexity.Basic
import Mathlib.Data.List.Enum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Planar 3SAT with a variable cycle

The parity of the signed ray count of the variable polygon gives a side for each
clause. The two obstructions on one side are alternating contacts and two clauses
with three common contacts.
-/

namespace MetaMathlibExt.Complexity.NPComplete.PlanarThreeSatVariableCycle

open SimpleGraph FiveColor

noncomputable section

/-! ### Counting rays along disjoint paths -/

section Rays

variable {V : Type} {G : SimpleGraph V} (D : Drawing G)

private def ray (a b x : V) : ℤ := rayEdge D a b (D.x x) (D.y x)

private def before (a b : V) : ℤ := tick (D.x a ≤ D.x b)

private lemma before_swap {a b : V} (h : a ≠ b) : before D a b + before D b a = 1 := by
  rcases lt_or_gt_of_ne (D.xinj.ne h) with h | h <;>
    simp [before, tick, h.le, h.not_ge]

private def diff (a b c d : V) (f g : V → ℤ) : ℤ :=
  f d - f c - g b + g a + before D b d - before D b c - before D a d + before D a c

private lemma edge_forward {a b c d : V} (ab : G.Adj a b) (cd : G.Adj c d)
    (sep : ∀ x ∈ ({a, b} : Set V), x ∉ ({c, d} : Set V)) (lt : D.x c < D.x d) :
    diff D a b c d (ray D a b) (ray D c d) = 0 := by
  have apart (z : ℝ) (l : D.x c ≤ z) (r : z ≤ D.x d) (h : Span D a b z) :
      D.height c d z ≠ D.height a b z := by
    intro e
    have ne : ({a, b} : Set V) ≠ {c, d} := by
      intro eq
      exact sep a (by simp) (by rw [← eq]; simp)
    obtain ⟨x, hx, hy, _⟩ := shared_of_equal D ab cd ne h
      (by simpa [Span, min_eq_left lt.le, max_eq_right lt.le] using And.intro l r) e.symm
    exact sep x hx hy
  have term (x : V) (hx : x ∈ ({a, b} : Set V)) :
      cut D c d (D.x c) (D.x d) x = before D x d - before D x c - ray D c d x := by
    have xc : D.x x ≠ D.x c := D.xinj.ne (fun h => sep x hx (by simp [h]))
    have xd : D.x x ≠ D.x d := D.xinj.ne (fun h => sep x hx (by simp [h]))
    rcases lt_or_gt_of_ne xc with l | l
    · have r := l.trans lt
      simp [cut, before, tick, ray, rayEdge, l.le, l.not_ge, r.le, r.not_ge, l.not_gt]
    rcases lt_or_gt_of_ne xd with r | r
    · have span : Span D a b (D.x x) := by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl <;> simp [Span]
      have eq : D.height a b (D.x x) = D.y x := by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl
        · exact D.height_left _ _
        · exact D.height_right ab.ne
      have ne := apart _ l.le r.le span
      rw [eq] at ne
      rcases lt_or_gt_of_ne ne with h | h <;>
        simp [cut, before, tick, ray, rayEdge, l, l.le, l.not_ge, r.le, r.not_ge, h, h.not_gt]
    · simp [cut, before, tick, ray, rayEdge, l, l.le, l.not_ge, r.le, r.not_ge]
  have e := edge_diff D ab.ne lt.le apart
  rw [D.height_left, D.height_right cd.ne, term a (by simp), term b (by simp)] at e
  unfold diff ray
  unfold ray at e
  omega

private lemma edge_zero {a b c d : V} (ab : G.Adj a b) (cd : G.Adj c d)
    (sep : ∀ x ∈ ({a, b} : Set V), x ∉ ({c, d} : Set V)) :
    diff D a b c d (ray D a b) (ray D c d) = 0 := by
  rcases lt_or_gt_of_ne (D.xinj.ne cd.ne) with h | h
  · exact edge_forward D ab cd sep h
  have e := edge_forward D ab cd.symm (by rwa [Set.pair_comm d]) h
  unfold diff ray at *
  rw [rayEdge_rev D cd.ne, rayEdge_rev D cd.ne] at e
  omega

-- A path inside s, recording only its endpoints and its signed ray count.
private inductive Trace (s : Set V) : V → V → (V → ℤ) → Prop
  | refl (a : V) : Trace s a a 0
  | edge {a b : V} (ab : G.Adj a b) (ha : a ∈ s) (hb : b ∈ s) : Trace s a b (ray D a b)
  | add {a b c : V} {f g : V → ℤ} : Trace s a b f → Trace s b c g → Trace s a c (f + g)

variable {D} {a b c d : V} {f g : V → ℤ} {s t : Set V}

private lemma Trace.separate (p : Trace D s a b f) (q : Trace D t c d g)
    (sep : ∀ x ∈ s, x ∉ t) : diff D a b c d f g = 0 := by
  induction p with
  | refl => simp [diff]
  | add _ _ ih ij => simp only [diff, Pi.add_apply] at *; omega
  | edge ab ha hb =>
    induction q with
    | refl => simp [diff]
    | add _ _ ih ij => simp only [diff, Pi.add_apply] at *; omega
    | edge cd hc hd =>
      refine edge_zero D ab cd ?_
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      rintro x (rfl | rfl) (e | e) <;> subst_vars <;>
        first | exact sep _ ha hc | exact sep _ ha hd | exact sep _ hb hc | exact sep _ hb hd

private lemma Trace.spoke {x y : V} (p : Trace D s a b f) (xy : G.Adj x y)
    (hx : x ∉ s) (hy : y ∉ s) : diff D a b x y f (ray D x y) = 0 := by
  apply p.separate (.edge xy (s := {x, y}) (by simp) (by simp))
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  rintro z hz (rfl | rfl) <;> contradiction

private lemma spokes {x y u v : V} (D : Drawing G) (xu : G.Adj x u) (yv : G.Adj y v)
    (xy : x ≠ y) (xv : x ≠ v) (uy : u ≠ y) (uv : u ≠ v) :
    diff D x u y v (ray D x u) (ray D y v) = 0 := by
  apply edge_zero D xu yv
  simp [xy, xv, uy, uv]

-- Summing the disjoint path identities leaves three reversed pairs of endpoint
-- comparisons. Each pair contributes one, so the two ray counts have opposite parity.
set_option maxHeartbeats 800000 in
-- Linear arithmetic combines fourteen ray identities with the endpoint comparisons.
private lemma alternating {x y : V} {h k : V → ℤ} {u v : Set V}
    (A : Trace D s a b f) (B : Trace D t b c g) (C : Trace D u c d h) (E : Trace D v d a k)
    (ac : ∀ z ∈ s, z ∉ u) (eb : ∀ z ∈ v, z ∉ t)
    (ax : G.Adj a x) (cx : G.Adj c x) (by' : G.Adj b y) (dy : G.Adj d y)
    (ab : a ≠ b) (ad : a ≠ d) (cb : c ≠ b) (cd : c ≠ d) (db : d ≠ b)
    (ay : a ≠ y) (cy : c ≠ y) (xb : x ≠ b) (xd : x ≠ d) (xy : x ≠ y)
    (s₁ : c ∉ s) (s₂ : d ∉ s) (t₁ : a ∉ t) (t₂ : d ∉ t)
    (u₁ : a ∉ u) (u₂ : b ∉ u) (v₁ : c ∉ v) (v₂ : b ∉ v)
    (sx : x ∉ s) (sy : y ∉ s) (tx : x ∉ t) (ty : y ∉ t)
    (ux : x ∉ u) (uy : y ∉ u) (vx : x ∉ v) (vy : y ∉ v) :
    (f x + g x + h x + k x) % 2 ≠ (f y + g y + h y + k y) % 2 := by
  have q₁ := A.spoke cx s₁ sx
  have q₂ := B.spoke ax t₁ tx
  have q₃ := C.spoke ax u₁ ux
  have q₄ := E.spoke cx v₁ vx
  have r₁ := A.spoke dy s₂ sy
  have r₂ := B.spoke dy t₂ ty
  have r₃ := C.spoke by' u₂ uy
  have r₄ := E.spoke by' v₂ vy
  have p₁ := A.separate C ac
  have p₂ := E.separate B eb
  have p₃ := spokes D ax by' ab ay xb xy
  have p₄ := spokes D ax dy ad ay xd xy
  have p₅ := spokes D cx by' cb cy xb xy
  have p₆ := spokes D cx dy cd cy xd xy
  unfold diff at q₁ q₂ q₃ q₄ r₁ r₂ r₃ r₄ p₁ p₂ p₃ p₄ p₅ p₆
  have eq : f x + g x + h x + k x + (f y + g y + h y + k y) +
      2 * (before D b a + before D a d + before D d b - g a - h a - f d - k b) = 3 := by
    linarith only [q₁, q₂, q₃, q₄, r₁, r₂, r₃, r₄, p₁, p₂, p₃, p₄, p₅, p₆,
      before_swap D ab, before_swap D ad, before_swap D db]
  clear q₁ q₂ q₃ q₄ r₁ r₂ r₃ r₄ p₁ p₂ p₃ p₄ p₅ p₆
  omega

set_option maxHeartbeats 800000 in
-- The shared-contact calculation combines twelve ray identities at once.
private lemma shared_three {x y : V} {h : V → ℤ} {u : Set V}
    (A : Trace D s a b f) (B : Trace D t b c g) (C : Trace D u c a h)
    (ax : G.Adj a x) (bx : G.Adj b x) (cx : G.Adj c x)
    (ay : G.Adj a y) (by' : G.Adj b y) (cy : G.Adj c y)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (xy : x ≠ y)
    (s₁ : c ∉ s) (t₁ : a ∉ t) (u₁ : b ∉ u)
    (sx : x ∉ s) (sy : y ∉ s) (tx : x ∉ t) (ty : y ∉ t) (ux : x ∉ u) (uy : y ∉ u) :
    (f x + g x + h x) % 2 ≠ (f y + g y + h y) % 2 := by
  have q₁ := A.spoke cx s₁ sx
  have q₂ := B.spoke ax t₁ tx
  have q₃ := C.spoke bx u₁ ux
  have r₁ := A.spoke cy s₁ sy
  have r₂ := B.spoke ay t₁ ty
  have r₃ := C.spoke by' u₁ uy
  have p₁ := spokes D ax by' ab ay.ne bx.ne' xy
  have p₂ := spokes D ax cy ac ay.ne cx.ne' xy
  have p₃ := spokes D bx ay ab.symm by'.ne ax.ne' xy
  have p₄ := spokes D bx cy bc by'.ne cx.ne' xy
  have p₅ := spokes D cx ay ac.symm cy.ne ax.ne' xy
  have p₆ := spokes D cx by' bc.symm cy.ne bx.ne' xy
  unfold diff at q₁ q₂ q₃ r₁ r₂ r₃ p₁ p₂ p₃ p₄ p₅ p₆
  have eq : f x + g x + h x + (f y + g y + h y) +
      2 * (before D a c + before D b a + before D c b - f c - g a - h b) = 3 := by
    linarith only [q₁, q₂, q₃, r₁, r₂, r₃, p₁, p₂, p₃, p₄, p₅, p₆,
      before_swap D ab, before_swap D ac, before_swap D bc]
  clear q₁ q₂ q₃ r₁ r₂ r₃ p₁ p₂ p₃ p₄ p₅ p₆
  omega

end Rays

/-! ### The variable polygon -/

open Cslib.Logic.LegacyPL PlanarThreeSat

private def vars (c : CNFClause) : List ℕ := c.map Prod.fst

private def Compatible (s t : List ℕ) : Prop :=
  (∀ a ∈ s, ∀ b ∈ t, ∀ c ∈ s, ∀ d ∈ t, ¬(a < b ∧ b < c ∧ c < d)) ∧
    (∀ a ∈ s, ∀ b ∈ s, ∀ c ∈ s, ¬(a < b ∧ b < c ∧ a ∈ t ∧ b ∈ t ∧ c ∈ t))

private def Pages (φ : CNF) : Prop :=
  ∃ side : Fin φ.length → Bool, ∀ i j, i ≠ j → side i = side j →
    Compatible (vars φ[i]) (vars φ[j])

private def Bounds (n : ℕ) (φ : CNF) : Prop :=
  ∀ c ∈ φ, c.length ≤ 3 ∧ ∀ l ∈ c, l.1 < n

section Polygon

variable {n : ℕ} {φ : CNF} (D : Drawing (VariableCycleGraph (n, φ))) (hn : 3 ≤ n)

private abbrev Vertex (n : ℕ) (φ : CNF) := Fin n ⊕ Fin φ.length

private def spine (φ : CNF) (i : ℕ) : Vertex n φ :=
  .inl ⟨min i (n - 1), Nat.lt_of_le_of_lt (min_le_right ..) (Nat.sub_lt (by omega) (by decide))⟩

private lemma spine_val (i : Fin n) : spine hn φ i.val = .inl i := by
  simp [spine, min_eq_left (show i.val ≤ n - 1 by omega)]

include hn in
private lemma adjacent (i j : Fin n) (h : i.val + 1 = j.val ∨ i.val + 1 = n ∧ j.val = 0) :
    (VariableCycleGraph (n, φ)).Adj (.inl i) (.inl j) := by
  unfold VariableCycleGraph
  rw [sup_adj, sum_adj_inl]
  right
  rw [cycleGraph_adj']
  right
  change (j - i).val = 1
  have sub := Fin.coe_int_sub_eq_ite j i
  split at sub <;> omega

private def prefixCount (D : Drawing (VariableCycleGraph (n, φ))) (hn : 3 ≤ n) :
    ℕ → Vertex n φ → ℤ
  | 0 => 0
  | i + 1 => prefixCount D hn i + ray D (spine hn φ i) (spine hn φ (i + 1))

private def region (P : ℕ → Prop) : Set (Vertex n φ) :=
  {v | Sum.elim (fun i : Fin n => P i.val) (fun _ => False) v}

private lemma trace_up (a b : Fin n) (hab : a.val ≤ b.val) (P : ℕ → Prop)
    (mem : ∀ i, a.val ≤ i → i ≤ b.val → P i) :
    Trace D (region P) (.inl a) (.inl b) (prefixCount D hn b - prefixCount D hn a) := by
  rw [← spine_val hn a, ← spine_val hn b]
  suffices ∀ j, a.val ≤ j → j ≤ b.val → Trace D (region P) (spine hn φ a) (spine hn φ j)
      (prefixCount D hn j - prefixCount D hn a) from this b hab le_rfl
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => intro; rw [sub_self]; exact .refl _
  | succ j h ih =>
    intro hj
    rw [prefixCount, add_sub_right_comm]
    apply (ih (by omega)).add
    apply Trace.edge
    · apply adjacent hn
      left
      simp only
      omega
    · change P (min j (n - 1))
      exact mem _ (by omega) (by omega)
    · change P (min (j + 1) (n - 1))
      exact mem _ (by omega) (by omega)

private def count : Vertex n φ → ℤ :=
  prefixCount D hn (n - 1) + ray D (.inl ⟨n - 1, by omega⟩) (.inl ⟨0, by omega⟩)

private lemma trace_wrap (a b : Fin n) :
    Trace D (region (fun i => b.val ≤ i ∨ i ≤ a.val)) (.inl b) (.inl a)
      (count D hn - prefixCount D hn b + prefixCount D hn a) := by
  let l : Fin n := ⟨n - 1, by omega⟩
  let z : Fin n := ⟨0, by omega⟩
  let P := fun i => b.val ≤ i ∨ i ≤ a.val
  have h₁ := trace_up D hn b l (by dsimp [l]; omega) P (fun _ h _ => Or.inl h)
  have h₂ : Trace D (region P) (.inl l) (.inl z) (ray D (.inl l) (.inl z)) := by
    apply Trace.edge (adjacent hn l z (by dsimp [l, z]; omega))
    · exact Or.inl (show b.val ≤ n - 1 by omega)
    · exact Or.inr (Nat.zero_le _)
  have h₃ := trace_up D hn z a (Nat.zero_le _) P (fun _ _ h => Or.inr h)
  have h := (h₁.add h₂).add h₃
  rw [show prefixCount D hn z = 0 from rfl, sub_zero, sub_add_eq_add_sub] at h
  exact h

private lemma contact (bd : Bounds n φ) {i : Fin φ.length} {a : ℕ} (ha : a ∈ vars φ[i]) :
    ∃ u : Fin n, u.val = a ∧ (VariableCycleGraph (n, φ)).Adj (.inl u) (.inr i) := by
  obtain ⟨l, hl, rfl⟩ := List.mem_map.mp ha
  let u : Fin n := ⟨l.1, (bd _ (List.getElem_mem ..)).2 _ hl⟩
  refine ⟨u, rfl, ?_⟩
  rw [VariableCycleGraph, sup_adj, IncidenceGraph, fromRel_adj]
  exact .inl ⟨by simp, .inl ⟨u, i, rfl, rfl, l, hl, rfl⟩⟩

private lemma parity {i j : Fin φ.length}
    (h : decide (count D hn (.inr i) % 2 = 0) = decide (count D hn (.inr j) % 2 = 0)) :
    count D hn (.inr i) % 2 = count D hn (.inr j) % 2 := by
  simp only [decide_eq_decide] at h
  omega

set_option maxHeartbeats 800000 in
-- Each split of the polygon generates disjointness goals for all of its arcs.
private lemma pages_of_planar (bd : Bounds n φ) (hn : 3 ≤ n)
    (hp : (VariableCycleGraph (n, φ)).IsPlanar) : Pages φ := by
  let : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  obtain ⟨D⟩ := drawing_of_planar hp
  refine ⟨fun i => decide (count D hn (.inr i) % 2 = 0), ?_⟩
  intro i j hij same
  have eq := parity D hn same
  constructor
  · rintro _ ha _ hb _ hc _ hd ⟨h₁, h₂, h₃⟩
    obtain ⟨a, rfl, ax⟩ := contact bd ha
    obtain ⟨b, rfl, by'⟩ := contact bd hb
    obtain ⟨c, rfl, cx⟩ := contact bd hc
    obtain ⟨d, rfl, dy⟩ := contact bd hd
    have A := trace_up D hn a b h₁.le (fun k => a.val ≤ k ∧ k ≤ b.val) (fun _ => And.intro)
    have B := trace_up D hn b c h₂.le (fun k => b.val ≤ k ∧ k ≤ c.val) (fun _ => And.intro)
    have C := trace_up D hn c d h₃.le (fun k => c.val ≤ k ∧ k ≤ d.val) (fun _ => And.intro)
    have E := trace_wrap D hn a d
    refine alternating A B C E ?_ ?_ ax cx by' dy ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rintro (z | z) <;> simp [region]
      omega
    · rintro (z | z) <;> simp [region]
      omega
    all_goals simp [region, hij]
    all_goals omega
  · rintro _ ha _ hb _ hc ⟨h₁, h₂, ha', hb', hc'⟩
    obtain ⟨a, rfl, ax⟩ := contact bd ha
    obtain ⟨b, rfl, bx⟩ := contact bd hb
    obtain ⟨c, rfl, cx⟩ := contact bd hc
    obtain ⟨a', ea, ay⟩ := contact bd ha'
    obtain ⟨b', eb, by'⟩ := contact bd hb'
    obtain ⟨c', ec, cy⟩ := contact bd hc'
    obtain rfl := Fin.ext ea
    obtain rfl := Fin.ext eb
    obtain rfl := Fin.ext ec
    have A := trace_up D hn a' b' h₁.le (fun k => a'.val ≤ k ∧ k ≤ b'.val) (fun _ => And.intro)
    have B := trace_up D hn b' c' h₂.le (fun k => b'.val ≤ k ∧ k ≤ c'.val) (fun _ => And.intro)
    have C := trace_wrap D hn a' c'
    refine shared_three A B C ax bx cx ay by' cy ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals simp [region, hij]
    all_goals omega

end Polygon

/-! ### Drawing the two pages

Put the variables on the parabola. A clause with extreme contacts `l,r` has its
center a little below their chord on the inner page, and far below it on the outer
page. Centers of triples are vertically aligned with the middle contact. Adjacent
pairs and singletons can always use the outer page.
-/

private abbrev Pt := ℝ × ℝ

private def node (i : ℕ) : Pt := (i, (i : ℝ) ^ 2)

private def level (a b : ℕ) (p : Pt) : ℝ := p.2 - (a + (b : ℝ)) * p.1 + a * (b : ℝ)

private lemma level_node (a b i : ℕ) : level a b (node i) = (i - (a : ℝ)) * (i - (b : ℝ)) := by
  simp only [level, node]
  ring

private lemma outside {a b i : ℕ} (h : i ≤ a ∧ a ≤ b ∨ b ≤ i ∧ a ≤ b) :
    0 ≤ level a b (node i) := by
  rw [level_node]
  rcases h with ⟨h, k⟩ | ⟨h, k⟩
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (by exact_mod_cast h))
      (sub_nonpos.mpr (by exact_mod_cast h.trans k))
  · exact mul_nonneg (sub_nonneg.mpr (by exact_mod_cast k.trans h))
      (sub_nonneg.mpr (by exact_mod_cast h))

private lemma inside {a b i : ℕ} (l : a ≤ i) (r : i ≤ b) : level a b (node i) ≤ 0 := by
  rw [level_node]
  exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (by exact_mod_cast l))
    (sub_nonpos.mpr (by exact_mod_cast r))

private lemma level_mix {p v w : Pt} {t : ℝ} (hx : p.1 = v.1 + t * (w.1 - v.1))
    (hy : p.2 = v.2 + t * (w.2 - v.2)) (a b : ℕ) :
    level a b p = (1 - t) * level a b v + t * level a b w := by
  unfold level
  rw [hx, hy]
  ring

private structure Fan (n : ℕ) where
  l : ℕ
  r : ℕ
  m : ℝ
  e : ℝ
  lt : l < r
  bound : r < n
  left : (l : ℝ) + 1 / 2 ≤ m
  right : m + 1 / 2 ≤ (r : ℝ)
  pos : 0 < e

namespace Fan

variable {n : ℕ} (s : Fan n)

private def tip : Pt := (s.m, (s.l + (s.r : ℝ)) * s.m - s.l * (s.r : ℝ) - s.e)

private def Inner : Prop := s.e ≤ 1 / 4 ∧ s.l + 1 < s.r

private def Outer : Prop := (n : ℝ) ^ 2 < s.e

private lemma level_tip (a b : ℕ) :
    level a b s.tip = ((s.m - s.l) * (s.r - s.m) + (s.m - a) * (s.m - b)) - s.e := by
  simp only [level, tip]
  ring

private lemma tangent (a : ℕ) (ha : a < n) :
    -s.e ≤ level a a s.tip ∧ level a a s.tip ≤ (n : ℝ) ^ 2 - s.e := by
  have l := s.left
  have r := s.right
  have b : (s.r : ℝ) ≤ n := by exact_mod_cast s.bound.le
  have a' : (a : ℝ) ≤ n := by exact_mod_cast ha.le
  rw [level_tip]
  constructor
  · linarith only [mul_nonneg (show 0 ≤ s.m - s.l by linarith)
      (show 0 ≤ s.r - s.m by linarith), sq_nonneg (s.m - a)]
  · have hl : (0 : ℝ) ≤ s.l := by positivity
    have ha' : (0 : ℝ) ≤ a := by positivity
    rcases le_total (a : ℝ) s.m with h | h
    · linarith only [mul_nonneg hl (show 0 ≤ s.r - s.m by linarith),
        mul_nonneg ha' (show 0 ≤ 2 * s.m - a by linarith),
        mul_le_mul (show s.m ≤ (n : ℝ) by linarith) b (by positivity) (by positivity)]
    · linarith only [mul_nonneg hl (show 0 ≤ s.r - s.m by linarith),
        mul_nonneg (show 0 ≤ s.m by linarith) (Nat.cast_nonneg (α := ℝ) n),
        mul_nonneg (show 0 ≤ s.m by linarith) (show 0 ≤ (n : ℝ) - s.r by linarith),
        mul_self_le_mul_self (show 0 ≤ (a : ℝ) - s.m by linarith)
          (show (a : ℝ) - s.m ≤ (n : ℝ) - s.m by linarith)]

-- The part of a spoke off the polygon, including the tip.
private structure On (i : ℕ) (t : ℝ) (p : Pt) : Prop where
  lo : s.l ≤ i
  hi : i ≤ s.r
  pos : 0 < t
  le : t ≤ 1
  x : p.1 = (i : ℝ) + t * (s.m - i)
  y : p.2 = (i : ℝ) ^ 2 + t * (s.tip.2 - (i : ℝ) ^ 2)

variable {s} {i j : ℕ} {t u : ℝ} {p : Pt}

private lemma On.eval (h : s.On i t p) (a b : ℕ) :
    level a b p = (1 - t) * level a b (node i) + t * level a b s.tip :=
  level_mix (v := node i) (w := s.tip) h.x h.y a b

private lemma On.abscissa (h : s.On i t p) :
    (s.l : ℝ) + t / 2 ≤ p.1 ∧ p.1 + t / 2 ≤ s.r := by
  have l : (s.l : ℝ) ≤ i := by exact_mod_cast h.lo
  have r : (i : ℝ) ≤ s.r := by exact_mod_cast h.hi
  constructor
  · linarith only [h.x, mul_le_mul_of_nonneg_left l (sub_nonneg.mpr h.le),
      mul_le_mul_of_nonneg_left s.left h.pos.le]
  · linarith only [h.x, mul_le_mul_of_nonneg_left r (sub_nonneg.mpr h.le),
      mul_le_mul_of_nonneg_left s.right h.pos.le]

private lemma On.below (h : s.On i t p) : level s.l s.r p ≤ -(t * s.e) := by
  rw [h.eval, level_tip]
  linarith only [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h.le) (inside h.lo h.hi)]

private lemma On.under (h : s.On i t p) {a b : ℕ} (l : a ≤ s.l) (r : s.r ≤ b) :
    level a b p < 0 := by
  have h₁ : (a : ℝ) ≤ s.l := by exact_mod_cast l
  have h₂ : (s.r : ℝ) ≤ b := by exact_mod_cast r
  have h₃ := h.abscissa
  have hp := h.pos
  have h₄ := h.below
  unfold level at *
  linarith only [h₄, mul_pos hp s.pos,
    mul_nonneg (sub_nonneg.mpr h₁) (show 0 ≤ (s.r : ℝ) - p.1 by linarith),
    mul_nonneg (sub_nonneg.mpr h₂) (show 0 ≤ p.1 - a by linarith)]

private lemma On.over (h : s.On i t p) (hs : s.Inner) {a b : ℕ}
    (l : s.l ≤ a) (r : b ≤ s.r) (ab : a ≤ b) (ne : s.l < a ∨ b < s.r)
    (gap : i ≤ a ∨ b ≤ i) : 0 < level a b p := by
  have h₁ : (s.l : ℝ) ≤ a := by exact_mod_cast l
  have h₂ : (b : ℝ) ≤ s.r := by exact_mod_cast r
  have hb : (a : ℝ) ≤ b := by exact_mod_cast ab
  have hm := s.left
  have hn := s.right
  have ht : 0 < level a b s.tip := by
    rw [level_tip]
    rcases le_total (a : ℝ) s.m with ha | ha
    · rcases le_total s.m (b : ℝ) with h|h
      · rcases ne with q | q
        · have one : (s.l : ℝ) + 1 ≤ a := by exact_mod_cast q
          linarith only [hs.1, hn,
            mul_le_mul_of_nonneg_right one (show 0 ≤ s.r - s.m by linarith),
            mul_nonneg (sub_nonneg.mpr h₂) (sub_nonneg.mpr ha)]
        · have one : (b : ℝ) + 1 ≤ s.r := by exact_mod_cast q
          linarith only [hs.1, hm,
            mul_le_mul_of_nonneg_right one (show 0 ≤ s.m - s.l by linarith),
            mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h)]
      · have wide : (s.l : ℝ) + 2 ≤ s.r := by exact_mod_cast hs.2
        linarith only [hs.1, wide, mul_nonneg (show 0 ≤ s.m - s.l - 1 / 2 by linarith)
          (show 0 ≤ s.r - s.m - 1 / 2 by linarith), mul_nonneg (sub_nonneg.mpr ha)
            (sub_nonneg.mpr h)]
    · have wide : (s.l : ℝ) + 2 ≤ s.r := by exact_mod_cast hs.2
      linarith only [hs.1, wide, mul_nonneg (show 0 ≤ s.m - s.l - 1 / 2 by linarith)
        (show 0 ≤ s.r - s.m - 1 / 2 by linarith), mul_nonneg_of_nonpos_of_nonpos
          (sub_nonpos.mpr ha) (sub_nonpos.mpr (ha.trans hb))]
  rw [h.eval]
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr h.le)
    (outside (by omega))) (mul_pos h.pos ht)

private lemma On.deep (h : s.On i t p) (hs : s.Outer) : level i i p < 0 := by
  rw [h.eval, level_node, sub_self, zero_mul, mul_zero, zero_add]
  exact mul_neg_of_pos_of_neg h.pos ((s.tangent i (h.hi.trans_lt s.bound)).2.trans_lt
    (sub_neg.mpr hs))

private lemma On.reach {q : Fan n} (h : s.On i t p) (g : q.On j u p)
    (gap : i ≤ q.l ∨ q.r ≤ i) : u ≤ 2 * n * t := by
  have b : (s.r : ℝ) ≤ n := by exact_mod_cast s.bound.le
  have i₁ : (i : ℝ) ≤ s.r := by exact_mod_cast h.hi
  have l := s.left
  have r := s.right
  rcases gap with hl | hr
  · have a : (i : ℝ) ≤ q.l := by exact_mod_cast hl
    linarith only [h.x, g.abscissa.1, a, mul_le_mul_of_nonneg_left
      (show s.m - i ≤ (n : ℝ) by linarith [Nat.cast_nonneg (α := ℝ) i]) h.pos.le]
  · have a : (q.r : ℝ) ≤ i := by exact_mod_cast hr
    linarith only [h.x, g.abscissa.2, a, mul_le_mul_of_nonneg_left
      (show (i : ℝ) - s.m ≤ n by linarith [Nat.cast_nonneg (α := ℝ) s.l]) h.pos.le]

private lemma On.shallow (h : s.On i t p) (hs : s.Inner) {a b : ℕ}
    (hab : b = a ∨ b = a + 1) : 0 < level a b p := by
  have wide : (s.l : ℝ) + 2 ≤ s.r := by exact_mod_cast hs.2
  have l := s.left
  have r := s.right
  have low : -(1 / 4 : ℝ) ≤ (s.m - a) * (s.m - b) := by
    rcases hab with h' | h' <;> rw [h']
    · linarith only [sq_nonneg (s.m - a)]
    · push_cast
      linarith only [sq_nonneg (s.m - a - 1 / 2)]
  have ht : 0 < level a b s.tip := by
    rw [level_tip]
    linarith only [hs.1, wide, low, mul_nonneg (show 0 ≤ s.m - s.l - 1 / 2 by linarith)
      (show 0 ≤ s.r - s.m - 1 / 2 by linarith)]
  rw [h.eval]
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr h.le)
    (outside (by omega))) (mul_pos h.pos ht)

private lemma On.nested_outer {q : Fan n} (h : s.On i t p) (g : q.On j u p)
    (gap : i ≤ q.l ∨ q.r ≤ i) (depth : (n : ℝ) ^ 2 + 2 * n * q.e < s.e) : False := by
  have ht := h.eval i i
  rw [level_node, sub_self, zero_mul, mul_zero, zero_add] at ht
  have gt := g.eval i i
  have hi := h.hi.trans_lt s.bound
  linarith only [ht, gt, mul_le_mul_of_nonneg_left (s.tangent i hi).2 h.pos.le,
    mul_nonneg (sub_nonneg.mpr g.le) (outside (a := i) (b := i) (i := j) (by omega)),
    mul_le_mul_of_nonneg_left (q.tangent i hi).1 g.pos.le,
    mul_le_mul_of_nonneg_right (h.reach g gap) q.pos.le, mul_lt_mul_of_pos_left depth h.pos]

private lemma On.same_span {q : Fan n} (h : s.On i t p) (g : q.On j u p)
    (l : s.l = q.l) (r : s.r = q.r) (endpt : i = s.l ∨ i = s.r)
    (hq : q.Inner) (thin : 2 * n * s.e < q.e) : False := by
  have hi : level s.l s.r (node i) = 0 := by
    rw [level_node]
    rcases endpt with rfl | rfl <;> simp
  have eq : level q.l q.r p = -(t * s.e) := by
    rw [← l, ← r, h.eval, hi, level_tip]
    ring
  by_cases h' : j ≤ s.l ∨ s.r ≤ j
  · linarith only [eq, g.below, mul_le_mul_of_nonneg_right (g.reach h h') s.pos.le,
      mul_lt_mul_of_pos_left thin g.pos]
  have a : (q.l : ℝ) + 1 ≤ j := by exact_mod_cast (show q.l + 1 ≤ j by omega)
  have b : (j : ℝ) + 1 ≤ q.r := by exact_mod_cast (show j + 1 ≤ q.r by omega)
  have low : level q.l q.r (node j) ≤ -1 := by
    rw [level_node]
    linarith only [a, b, mul_nonneg (show 0 ≤ (j : ℝ) - q.l - 1 by linarith)
      (show 0 ≤ (q.r : ℝ) - j - 1 by linarith)]
  have big : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by have := s.bound; omega)
  have st : s.e < q.e := by linarith only [thin, mul_le_mul_of_nonneg_right big s.pos.le, s.pos]
  have ge := g.eval q.l q.r
  rw [level_tip] at ge
  linarith only [eq, ge, st, mul_le_mul_of_nonneg_right h.le s.pos.le,
    mul_le_mul_of_nonneg_left (low.trans (show -1 ≤ -q.e by linarith [hq.1])) (sub_nonneg.mpr g.le)]

private lemma On.tip_of_top (h : s.On i t p) (hi : (i : ℝ) ≠ s.m) (hx : p.1 = s.m) : p = s.tip := by
  have he : (1 - t) * ((i : ℝ) - s.m) = 0 := by linarith only [hx, h.x]
  have ht := sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right (sub_ne_zero.mpr hi))
  exact Prod.ext hx (by simpa [← ht] using h.y)

private lemma On.same_fan (h : s.On i t p) (g : s.On j u p) (hne : i ≠ j)
    (hi : i = s.l ∨ i = s.r ∨ (i : ℝ) = s.m)
    (hj : j = s.l ∨ j = s.r ∨ (j : ℝ) = s.m) : p = s.tip := by
  have a := s.left
  have b := s.right
  have ij : (i : ℝ) ≠ j := by exact_mod_cast hne
  have step (k : ℕ) (z : ℝ) (e : s.On k z p) :
      ((k : ℝ) ≤ s.m → p.1 ≤ s.m) ∧ (s.m ≤ (k : ℝ) → s.m ≤ p.1) := by
    constructor <;> intro he <;>
      linarith only [e.x, mul_le_mul_of_nonneg_left he (sub_nonneg.mpr e.le)]
  have pos : p.1 = s.m := by
    have a' := step i t h
    have b' := step j u g
    rcases hi with rfl | rfl | hi <;> rcases hj with rfl | rfl | hj <;>
      first | contradiction | exact le_antisymm (a'.1 (by linarith)) (b'.2 (by linarith)) |
        exact le_antisymm (b'.1 (by linarith)) (a'.2 (by linarith))
  by_cases im : (i : ℝ) = s.m
  · exact g.tip_of_top (fun e => ij (im.trans e.symm)) pos
  · exact h.tip_of_top im pos

end Fan

private structure Shape (n : ℕ) (xs : List ℕ) where
  l : ℕ
  r : ℕ
  m : ℝ
  lt : l < r
  bound : r < n
  left : (l : ℝ) + 1 / 2 ≤ m
  right : m + 1 / 2 ≤ (r : ℝ)
  ends : l + 1 < r → l ∈ xs ∧ r ∈ xs
  covers : ∀ i ∈ xs, l ≤ i ∧ i ≤ r ∧ (i = l ∨ i = r ∨ (i : ℝ) = m)

namespace Shape

variable {n : ℕ} {xs ys : List ℕ}

private lemma make (hn : 3 ≤ n) (size : xs.length ≤ 3) (bd : ∀ i ∈ xs, i < n) :
    Nonempty (Shape n xs) := by
  classical
  suffices ∃ a b : ℕ, a < b ∧ b < n ∧ (a + 1 < b → a ∈ xs ∧ b ∈ xs) ∧
      ∀ i ∈ xs, a ≤ i ∧ i ≤ b by
    obtain ⟨a, b, ab, bn, ends, cov⟩ := this
    by_cases mid : ∃ j ∈ xs, a < j ∧ j < b
    · obtain ⟨j, hj, aj, jb⟩ := mid
      have a' : (a : ℝ) + 1 ≤ j := by exact_mod_cast aj
      have b' : (j : ℝ) + 1 ≤ b := by exact_mod_cast jb
      refine ⟨⟨a, b, j, ab, bn, by linarith, by linarith, ends, ?_⟩⟩
      intro i hi
      refine ⟨(cov i hi).1, (cov i hi).2, ?_⟩
      by_contra! ne
      obtain ⟨ha, hb⟩ := ends (by omega)
      have ij : i ≠ j := by exact_mod_cast ne.2.2
      have sub : ({i, a, j, b} : Finset ℕ) ⊆ xs.toFinset := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl <;> apply List.mem_toFinset.mpr <;> assumption
      have card := (Finset.card_le_card sub).trans (xs.toFinset_card_le.trans size)
      simp [ne.1, ne.2.1, ij, aj.ne, jb.ne, ab.ne] at card
    · have diff : (a : ℝ) + 1 ≤ b := by exact_mod_cast ab
      refine ⟨⟨a, b, ((a : ℝ) + b) / 2, ab, bn, by linarith, by linarith, ends, ?_⟩⟩
      intro i hi
      obtain ⟨l, r⟩ := cov i hi
      refine ⟨l, r, ?_⟩
      by_cases h : i = a
      · exact Or.inl h
      exact .inr (.inl (by by_contra ne; exact mid ⟨i, hi, by omega⟩))
  by_cases ne : xs.toFinset.Nonempty
  · let a := xs.toFinset.min' ne
    let b := xs.toFinset.max' ne
    have ha : a ∈ xs := List.mem_toFinset.mp (Finset.min'_mem _ ne)
    have hb : b ∈ xs := List.mem_toFinset.mp (Finset.max'_mem _ ne)
    have cov (i) (hi : i ∈ xs) : a ≤ i ∧ i ≤ b :=
      ⟨Finset.min'_le _ _ (List.mem_toFinset.mpr hi), Finset.le_max' _ _ (List.mem_toFinset.mpr hi)⟩
    have bn := bd b hb
    by_cases ab : a < b
    · exact ⟨a, b, ab, bn, fun _ => ⟨ha, hb⟩, cov⟩
    by_cases h : b = 0
    · exact ⟨0, 1, by omega, by omega, by omega, fun i hi => by have := cov i hi; omega⟩
    exact ⟨b - 1, b, by omega, bn, by omega, fun i hi => by have := cov i hi; omega⟩
  exact ⟨0, 1, by omega, by omega, by omega, fun i hi => (ne ⟨i, List.mem_toFinset.mpr hi⟩).elim⟩

variable (s : Shape n xs)

private def Triple : Prop := ∃ i ∈ xs, s.l < i ∧ i < s.r

private def tag {k : ℕ} (i : Fin k) : ℕ := by
  classical
  exact if s.Triple then 0 else i.val + 1

private def rank {k : ℕ} (i : Fin k) : ℕ := (s.r - s.l) * (k + 1) + s.tag i

private def scale {k : ℕ} (i : Fin k) : ℝ :=
  ((n : ℝ) ^ 2 + 2 * n + 2) ^ (s.rank i + 1)

private def top (page : Bool) : Prop := page = true ∧ s.l + 1 < s.r

private def draw {k : ℕ} (i : Fin k) (page : Bool) : Fan n := by
  classical
  refine ⟨s.l, s.r, s.m, if s.top page then 1 / (4 * s.scale i) else s.scale i,
    s.lt, s.bound, s.left, s.right, ?_⟩
  unfold scale
  split <;> positivity

private lemma base : 1 ≤ (n : ℝ) ^ 2 + 2 * n + 2 := by
  linarith [sq_nonneg (n : ℝ), Nat.cast_nonneg (α := ℝ) n]

variable {k : ℕ} {page : Bool} {i : Fin k}

private lemma large (i : Fin k) : (n : ℝ) ^ 2 + 2 * n + 2 ≤ s.scale i := by
  unfold scale
  simpa only [pow_one] using
    pow_le_pow_right₀ (base (n := n)) (Nat.succ_le_succ (Nat.zero_le (s.rank i)))

private lemma inner (h : s.top page) : (s.draw i page).Inner := by
  have hl := (base (n := n)).trans (s.large i)
  refine ⟨?_, h.2⟩
  simp only [draw, ite_eq_left h]
  rw [div_le_iff₀ (by linarith : 0 < 4 * s.scale i)]
  linarith

private lemma outer (h : ¬s.top page) : (s.draw i page).Outer := by
  simp only [Fan.Outer, draw, ite_eq_right h]
  linarith [s.large i, Nat.cast_nonneg (α := ℝ) n]

private lemma tag_bound (i : Fin k) : s.tag i ≤ k := by
  unfold tag
  split <;> omega

variable {s} {q : Shape n ys} {j : Fin k}

private lemma grow (lt : s.rank i < q.rank j) :
    (n : ℝ) ^ 2 + 2 * n * s.scale i < q.scale j := by
  have le : s.scale i * ((n : ℝ) ^ 2 + 2 * n + 2) ≤ q.scale j := by
    unfold scale
    rw [← pow_succ]
    exact pow_le_pow_right₀ base (by omega)
  have one := (base (n := n)).trans (s.large i)
  linarith only [le, one, mul_le_mul_of_nonneg_right one (sq_nonneg (n : ℝ))]

private lemma thinner {other : Bool} (lt : s.rank i < q.rank j) (hs : s.top page)
    (hq : q.top other) : 2 * n * (q.draw j other).e < (s.draw i page).e := by
  simp only [draw, ite_eq_left hs, ite_eq_left hq]
  have h₁ := (base (n := n)).trans (s.large i)
  have h₂ := (base (n := n)).trans (q.large j)
  have p : 0 < s.scale i := by linarith
  have q' : 0 < q.scale j := by linarith
  field_simp
  linarith only [grow lt, sq_nonneg (n : ℝ)]

private lemma rank_lt (i j : Fin k) (h : s.r - s.l < q.r - q.l) : s.rank i < q.rank j := by
  have := Nat.mul_le_mul_right (k + 1) h
  rw [Nat.succ_mul] at this
  unfold rank
  have := s.tag_bound i
  omega

private lemma order (cmp : s.l + 1 < s.r → q.l + 1 < q.r → Compatible xs ys ∧ Compatible ys xs)
    (le : q.rank j ≤ s.rank i) (ij : i ≠ j) (a : ℕ) (ha : a ∈ xs)
    (l : s.l < q.r) (r : q.l < s.r) :
    s.l ≤ q.l ∧ q.r ≤ s.r ∧ q.rank j < s.rank i ∧ (a ≤ q.l ∨ q.r ≤ a) ∧
      (s.l = q.l → s.r = q.r → a = s.l ∨ a = s.r) := by
  have width : q.r - q.l ≤ s.r - s.l := le_of_not_gt fun h => le.not_gt (rank_lt i j h)
  have t := s.lt
  have t' := q.lt
  have rule (h : q.l + 1 < q.r) := cmp (by omega) h
  have left : s.l ≤ q.l := by
    by_contra! h
    have L := s.ends (by omega)
    have R := q.ends (by omega)
    exact (rule (by omega)).2.1 _ R.1 _ L.1 _ R.2 _ L.2 (by omega)
  have right : q.r ≤ s.r := by
    by_contra! h
    have L := s.ends (by omega)
    have R := q.ends (by omega)
    exact (rule (by omega)).1.1 _ L.1 _ R.1 _ L.2 _ R.2 (by omega)
  have equal (el : s.l = q.l) (er : s.r = q.r) :
      q.rank j < s.rank i ∧ (a = s.l ∨ a = s.r) := by
    have tags : q.tag j ≤ s.tag i := by unfold rank at le; rw [el, er] at le; omega
    have ns : ¬s.Triple := by
      intro hs
      have hq : q.Triple := by
        by_contra hq
        simp [tag, hs, hq] at tags
      obtain ⟨x, hx, xl, xr⟩ := hs
      obtain ⟨y, hy, yl, yr⟩ := hq
      obtain ⟨L, R⟩ := rule (by omega)
      obtain ⟨sl, sr⟩ := s.ends (by omega)
      obtain ⟨ql, qr⟩ := q.ends (by omega)
      rcases lt_trichotomy x y with h | rfl | h
      · exact R.1 _ ql _ hx _ hy _ sr (by omega)
      · rw [← el] at ql
        rw [← er] at qr
        exact L.2 _ sl _ hx _ sr ⟨xl, xr, ql, hy, qr⟩
      · exact L.1 _ sl _ hy _ hx _ qr (by omega)
    constructor
    · have ne : q.tag j ≠ s.tag i := by
        by_cases ht : q.Triple
        · simp [tag, ns, ht]
        · simp [tag, ns, ht, Ne.symm ij, ← Fin.ext_iff]
      unfold rank
      rw [el, er]
      omega
    · have := s.covers _ ha
      by_contra neg
      exact ns ⟨a, ha, by omega⟩
  refine ⟨left, right, ?_, ?_, fun h k => (equal h k).2⟩
  · by_cases h : s.l = q.l ∧ s.r = q.r
    · exact (equal h.1 h.2).1
    · exact rank_lt j i (by omega)
  · by_contra! h
    obtain ⟨L, R⟩ := rule (by omega)
    obtain ⟨sl, sr⟩ := s.ends (by omega)
    obtain ⟨ql, qr⟩ := q.ends (by omega)
    by_cases el : s.l = q.l
    · by_cases er : s.r = q.r
      · have := (equal el er).2
        omega
      · exact R.1 _ ql _ ha _ qr _ sr (by omega)
    · exact L.1 _ sl _ ql _ ha _ qr (by omega)

private lemma disjoint_of_le {a b : ℕ} {other : Bool} {p : Pt} {t u : ℝ}
    (cmp : page = other → Compatible xs ys ∧ Compatible ys xs)
    (ij : i ≠ j) (ha : a ∈ xs) (h : (s.draw i page).On a t p)
    (g : (q.draw j other).On b u p) (le : q.rank j ≤ s.rank i) : False := by
  have l : s.l < q.r := by
    have h₁ : (s.l : ℝ) + t / 2 ≤ p.1 := h.abscissa.1
    have h₂ : p.1 + u / 2 ≤ q.r := g.abscissa.2
    exact_mod_cast (show (s.l : ℝ) < q.r by linarith [h.pos, g.pos])
  have r : q.l < s.r := by
    have h₁ : (q.l : ℝ) + u / 2 ≤ p.1 := g.abscissa.1
    have h₂ : p.1 + t / 2 ≤ s.r := h.abscissa.2
    exact_mod_cast (show (q.l : ℝ) < s.r by linarith [h.pos, g.pos])
  by_cases hs : s.top page
  · by_cases hq : q.top other
    · obtain ⟨ll, rr, lt, gap, ends⟩ := order (fun _ _ => cmp (hs.1.trans hq.1.symm)) le ij a ha l r
      by_cases eq : s.l = q.l ∧ s.r = q.r
      · exact h.same_span g eq.1 eq.2 (ends eq.1 eq.2) (q.inner hq) (thinner lt hq hs)
      exact (h.over (s.inner hs) ll rr q.lt.le (by change s.l < q.l ∨ q.r < s.r; omega) gap).not_ge
        (g.under (a := q.l) (b := q.r) le_rfl le_rfl).le
    · exact (h.shallow (s.inner hs) (a := b) (.inl rfl)).not_ge (g.deep (q.outer hq)).le
  · by_cases hq : q.top other
    · exact (g.shallow (q.inner hq) (a := a) (.inl rfl)).not_ge (h.deep (s.outer hs)).le
    have comp (sw : s.l + 1 < s.r) (qw : q.l + 1 < q.r) :=
      cmp (by unfold top at hs hq; cases page <;> cases other <;> simp_all)
    obtain ⟨_, _, lt, gap, _⟩ := order comp le ij a ha l r
    apply h.nested_outer g gap
    simpa only [draw, ite_eq_right hs, ite_eq_right hq] using grow lt

end Shape

/-! ### Checking the straight-line drawing -/

private def Rim {n : ℕ} (a b : Fin n) : Prop :=
  a.val + 1 = b.val ∨ a.val = 0 ∧ b.val + 1 = n

private lemma rim_adj {n : ℕ} {a b : Fin n} (h : (cycleGraph n).Adj a b) :
    Rim a b ∨ Rim b a := by
  rw [cycleGraph_adj'] at h
  have u := Fin.coe_int_sub_eq_ite a b
  have v := Fin.coe_int_sub_eq_ite b a
  unfold Rim
  split at u <;> split at v <;> omega

private lemma reverse_segment {p a b : Pt} (h : p ∈ Segment a b) : p ∈ Segment b a := by
  obtain ⟨t, ht, ht', hx, hy⟩ := h
  exact ⟨1 - t, sub_nonneg.mpr ht', by linarith, by rw [hx]; ring, by rw [hy]; ring⟩

private lemma node_inj : Function.Injective node := by
  intro a b e
  simpa [node] using congrArg Prod.fst e

private lemma rim_level {n : ℕ} {a b : Fin n} {p : Pt} (h : p ∈ Segment (node a) (node b)) :
    level a b p = 0 := by
  obtain ⟨_, _, _, hx, hy⟩ := h
  rw [level_mix hx hy, level_node, level_node]
  simp

private lemma off_node {a b i : ℕ} (h : level a b (node i) = 0) : i = a ∨ i = b := by
  simpa [level_node, mul_eq_zero, sub_eq_zero] using h

private lemma rim_unique {n : ℕ} {a b c d : Fin n} {p : Pt}
    (h : p ∈ Segment (node a) (node b)) (ha : p ≠ node a) (hb : p ≠ node b)
    (k : Rim c d) (g : p ∈ Segment (node c) (node d)) :
    (a = c ∨ a = d) ∧ (b = c ∨ b = d) := by
  obtain ⟨t, l, r, hx, hy⟩ := h
  have tl : 0 < t := l.lt_of_ne (by rintro rfl; exact ha (Prod.ext (by simpa using hx)
    (by simpa using hy)))
  have tr : 0 < 1 - t := sub_pos.mpr (r.lt_of_ne (by rintro rfl; exact hb (Prod.ext
    (by simpa using hx) (by simpa using hy))))
  have e := rim_level g
  rw [level_mix hx hy] at e
  have z : level c d (node a) = 0 ∧ level c d (node b) = 0 := by
    rcases k with k | ⟨k, m⟩
    · have A := outside (a := c) (b := d) (i := a) (by omega)
      have B := outside (a := c) (b := d) (i := b) (by omega)
      constructor <;> apply le_antisymm _ (by assumption) <;> by_contra! pos
      · linarith only [e, mul_pos tr pos, mul_nonneg tl.le B]
      · linarith only [e, mul_pos tl pos, mul_nonneg tr.le A]
    · have A := inside (a := c) (b := d) (i := a) (by omega) (by omega)
      have B := inside (a := c) (b := d) (i := b) (by omega) (by omega)
      constructor <;> apply le_antisymm (by assumption) <;> by_contra! neg
      · linarith only [e, mul_neg_of_pos_of_neg tr neg, mul_nonpos_of_nonneg_of_nonpos tl.le B]
      · linarith only [e, mul_neg_of_pos_of_neg tl neg, mul_nonpos_of_nonneg_of_nonpos tr.le A]
  simpa only [Fin.ext_iff] using And.intro (off_node z.1) (off_node z.2)

private structure Layout (n : ℕ) (φ : CNF) where
  side : Fin φ.length → Bool
  shape : ∀ i : Fin φ.length, Shape n (vars φ[i])
  hit : ∀ i : Fin φ.length, ∃ a ∈ vars φ[i], a < n
  fits : ∀ i j, i ≠ j → side i = side j → Compatible (vars φ[i]) (vars φ[j])

namespace Layout

variable {n : ℕ} {φ : CNF} (L : Layout n φ)

private def fan (i : Fin φ.length) := (L.shape i).draw i (L.side i)

private def place : Vertex n φ → Pt := Sum.elim (fun i => node i) (fun j => (L.fan j).tip)

variable {i j : Fin φ.length} {a b : Fin n} {p : Pt} {t u : ℝ}

private lemma separate (ij : i ≠ j) (ha : a.val ∈ vars φ[i]) (hb : b.val ∈ vars φ[j])
    (h : (L.fan i).On a t p) (g : (L.fan j).On b u p) : False := by
  rcases le_total ((L.shape j).rank j) ((L.shape i).rank i) with le | le
  · exact Shape.disjoint_of_le (fun e => ⟨L.fits i j ij e, L.fits j i ij.symm e.symm⟩)
      ij ha h g le
  · exact Shape.disjoint_of_le (fun e => ⟨L.fits j i ij.symm e, L.fits i j ij e.symm⟩)
      ij.symm hb g h le

private lemma pages (i : Fin φ.length) : (L.fan i).Inner ∨ (L.fan i).Outer := by
  by_cases h : (L.shape i).top (L.side i)
  · exact .inl ((L.shape i).inner h)
  · exact .inr ((L.shape i).outer h)

private lemma no_node (h : (L.fan i).On a t p) (b : Fin n) : p ≠ node b := by
  rintro rfl
  rcases L.pages i with hs | hs
  · have e := h.shallow hs (a := b) (.inl rfl)
    simp [level_node] at e
  · exact (h.deep hs).not_ge (outside (by omega))

private lemma no_rim {c d : Fin n} (h : (L.fan i).On a t p) (k : Rim c d)
    (g : p ∈ Segment (node c) (node d)) : False := by
  rcases L.pages i with hs | hs
  · have z := rim_level g
    rcases k with h' | ⟨hl, hr⟩
    · exact (h.shallow hs (a := c) (.inr h'.symm)).ne z.symm
    · exact (h.under (a := c) (b := d) (by omega) (by have := (L.fan i).bound; omega)).ne z
  · obtain ⟨t, l, r, hx, hy⟩ := g
    have lt := h.deep hs
    rw [level_mix hx hy] at lt
    exact lt.not_ge (add_nonneg (mul_nonneg (sub_nonneg.mpr r) (outside (by omega)))
      (mul_nonneg l (outside (by omega))))

private lemma tip_on (i : Fin φ.length) : ∃ a : Fin n, a.val ∈ vars φ[i] ∧
    (L.fan i).On a 1 (L.fan i).tip := by
  obtain ⟨a, ha, h⟩ := L.hit i
  have k := (L.shape i).covers a ha
  exact ⟨⟨a, h⟩, ha, k.1, k.2.1, by norm_num, le_rfl, by simp [Fan.tip], by simp⟩

private lemma inj : Function.Injective L.place := by
  rintro (a | i) (b | j) e
  · exact congrArg Sum.inl (Fin.ext (node_inj e))
  · obtain ⟨_, _, h⟩ := L.tip_on j
    exact (L.no_node h a e.symm).elim
  · obtain ⟨_, _, h⟩ := L.tip_on i
    exact (L.no_node h b e).elim
  · by_cases ij : i = j
    · exact congrArg Sum.inr ij
    obtain ⟨_, ha, h⟩ := L.tip_on i
    obtain ⟨_, hb, g⟩ := L.tip_on j
    change (L.fan i).tip = (L.fan j).tip at e
    rw [e] at h
    exact (L.separate ij ha hb h g).elim

private def Hit (S : Set (Vertex n φ)) (p : Pt) : Prop :=
  (∃ a : Fin n, Sum.inl a ∈ S ∧ p = node a) ∨
  (∃ a b : Fin n, S = {.inl a, .inl b} ∧ Rim a b ∧ p ∈ Segment (node a) (node b) ∧
    p ≠ node a ∧ p ≠ node b) ∨
  ∃ (a : Fin n) (i : Fin φ.length) (t : ℝ), S = {.inl a, .inr i} ∧ a.val ∈ vars φ[i] ∧
    (L.fan i).On a t p

private lemma spoke_hit (ha : a.val ∈ vars φ[i]) (h : p ∈ Segment (node a) (L.fan i).tip) :
    L.Hit {.inl a, .inr i} p := by
  obtain ⟨t, l, r, hx, hy⟩ := h
  rcases l.eq_or_lt with e | pos
  · rw [← e] at hx hy
    exact .inl ⟨a, by simp, Prod.ext (by simpa using hx) (by simpa using hy)⟩
  have k := (L.shape i).covers _ ha
  exact .inr (.inr ⟨a, i, t, rfl, ha, k.1, k.2.1, pos, r, hx, hy⟩)

private lemma rim_hit (k : Rim a b) (h : p ∈ Segment (node a) (node b)) :
    L.Hit {.inl a, .inl b} p := by
  by_cases ha : p = node a
  · exact .inl ⟨a, by simp, ha⟩
  by_cases hb : p = node b
  · exact .inl ⟨b, by simp, hb⟩
  exact .inr (.inl ⟨a, b, rfl, k, h, ha, hb⟩)

private lemma hit_edge {v w : Vertex n φ} (e : (VariableCycleGraph (n, φ)).Adj v w)
    (h : p ∈ Segment (L.place v) (L.place w)) : L.Hit {v, w} p := by
  rw [VariableCycleGraph, sup_adj, IncidenceGraph, fromRel_adj] at e
  rcases e with ⟨_, ⟨a, i, rfl, rfl, l, hl, he⟩ | ⟨a, i, rfl, rfl, l, hl, he⟩⟩ | e
  · exact L.spoke_hit (List.mem_map.mpr ⟨l, hl, he⟩) h
  · rw [Set.pair_comm]
    exact L.spoke_hit (List.mem_map.mpr ⟨l, hl, he⟩) (reverse_segment h)
  · cases v <;> cases w <;> simp only [emptyGraph_eq_bot, sum_adj, bot_adj] at e
    rcases rim_adj e with k | k
    · exact L.rim_hit k h
    · rw [Set.pair_comm]
      exact L.rim_hit k (reverse_segment h)

private lemma at_vertex {S : Set (Vertex n φ)} (h : L.Hit S p) (e : p = node a) :
    Sum.inl a ∈ S := by
  rcases h with ⟨b, hb, rfl⟩ | ⟨b, c, _, _, g, l, r⟩ | ⟨_, _, _, _, _, g⟩
  · rwa [← show b = a from Fin.ext (node_inj e)]
  · have z := rim_level g
    rw [e] at z
    rcases off_node z with h' | h'
    · exact (l (by rw [e, h'])).elim
    · exact (r (by rw [e, h'])).elim
  · exact (L.no_node g a e).elim

private lemma meet {S T : Set (Vertex n φ)} (h : L.Hit S p) (k : L.Hit T p) (ne : S ≠ T) :
    ∃ v ∈ S ∩ T, p = L.place v := by
  rcases h with ⟨a, ha, e⟩ | h
  · exact ⟨.inl a, ⟨ha, L.at_vertex k e⟩, e⟩
  rcases k with ⟨a, ha, e⟩ | k
  · exact ⟨.inl a, ⟨L.at_vertex (.inr h) e, ha⟩, e⟩
  rcases h with ⟨a, b, rfl, r, g, ha, hb⟩ | ⟨a, i, t, rfl, ha, g⟩ <;>
    rcases k with ⟨c, d, rfl, r', g', hc, hd⟩ | ⟨c, j, u, rfl, hc, g'⟩
  · obtain ⟨ac, bd⟩ := rim_unique g ha hb r' g'
    obtain ⟨ca, db⟩ := rim_unique g' hc hd r g
    exfalso
    apply ne
    ext v
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    grind
  · exact (L.no_rim g' r g).elim
  · exact (L.no_rim g r' g').elim
  · by_cases ij : i = j
    · subst j
      have hne : a.val ≠ c.val := fun e => ne (by rw [Fin.ext e])
      refine ⟨.inr i, by simp, g.same_fan g' hne ?_ ?_⟩
      · exact ((L.shape i).covers _ ha).2.2
      · exact ((L.shape i).covers _ hc).2.2
    exact (L.separate ij ha hc g g').elim

include L in
private lemma planar : (VariableCycleGraph (n, φ)).IsPlanar := by
  refine .inr ⟨L.place, L.inj, fun _ _ h => L.inj.ne h.ne, ?_⟩
  intro v w x y e e' ne p hp
  obtain ⟨u, ⟨h, k⟩, rfl⟩ := L.meet (L.hit_edge e hp.1) (L.hit_edge e' hp.2) ne
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h k
  exact ⟨by rcases h with rfl | rfl <;> simp, by rcases k with rfl | rfl <;> simp⟩

end Layout

private lemma planar_of_pages {n : ℕ} {φ : CNF} (bd : Bounds n φ) (hn : 3 ≤ n)
    (pages : Pages φ) (sat : PlanarThreeSatFeasible (n, φ)) : WellFormed (n, φ) := by
  obtain ⟨side, fits⟩ := pages
  obtain ⟨v, _, hv⟩ := sat
  have shape (i : Fin φ.length) : Nonempty (Shape n (vars φ[i])) := by
    have h := bd _ (List.getElem_mem (l := φ) i.isLt)
    apply Shape.make hn (by simpa [vars] using h.1)
    intro a ha
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp ha
    exact h.2 l hl
  have hit (i : Fin φ.length) : ∃ a ∈ vars φ[i], a < n := by
    have hc := List.getElem_mem (l := φ) i.isLt
    obtain ⟨l, hl, _⟩ := hv _ hc
    exact ⟨l.1, List.mem_map.mpr ⟨l, hl, rfl⟩, (bd _ hc).2 _ hl⟩
  let L : Layout n φ := ⟨side, fun i => Classical.choice (shape i), hit, fits⟩
  have h := L.planar
  refine ⟨⟨bd, planar_of_injective_hom h ⟨id, ?_⟩ Function.injective_id⟩, hn, h⟩
  intro a b e
  rw [VariableCycleGraph, sup_adj]
  exact Or.inl e

/-! ### Polynomial-time checks on the decoded instance -/

open BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop

section Raw

variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

private lemma rawFst {f : α → β × γ} (h : PolyRaw f) : PolyRaw fun x => (f x).1 :=
  h.comp PolyRaw.fst

private lemma rawSnd {f : α → β × γ} (h : PolyRaw f) : PolyRaw fun x => (f x).2 :=
  h.comp PolyRaw.snd

private lemma rawLen {f : α → List β} (h : PolyRaw f) : PolyRaw fun x => (f x).length :=
  h.comp PolyRaw.length

private lemma rawZip {f : α → List β} (h : PolyRaw f) : PolyRaw fun x => (f x).zipIdx :=
  h.comp PolyRaw.zipIdx

private lemma rawRange {f : α → List β} (h : PolyRaw f) :
    PolyRaw fun x => List.range (f x).length := h.comp PolyRaw.rangeLength

private lemma rawFlat {f : α → List (List β)} (h : PolyRaw f) : PolyRaw fun x => (f x).flatten :=
  h.comp PolyRaw.flatten

private lemma rawLt {f g : α → ℕ} (h : PolyRaw f) (k : PolyRaw g) :
    PolyRaw fun x => decide (f x < g x) := (h.pair k).comp PolyRaw.natLt

private lemma rawLe {f g : α → ℕ} (h : PolyRaw f) (k : PolyRaw g) :
    PolyRaw fun x => decide (f x ≤ g x) := (h.pair k).comp BinaryNatArith.natLe_raw

private lemma rawEq {f g : α → ℕ} (h : PolyRaw f) (k : PolyRaw g) :
    PolyRaw fun x => decide (f x = g x) := (h.pair k).comp PolyRaw.natEq

private lemma rawMod {f g : α → ℕ} (h : PolyRaw f) (k : PolyRaw g) :
    PolyRaw fun x => f x % g x := (h.pair k).comp BinaryNatArith.natMod_raw

private lemma rawNot {f : α → Bool} (h : PolyRaw f) : PolyRaw fun x => !(f x) :=
  PolyRaw.boolOp (fun b _ => !b) h h

-- As in AlgebraicEquationsOverGF2MemNP, the fold accumulator is a single bit.
private lemma rawAll {f : α → List β} {p : α → β → Bool} (h : PolyRaw f)
    (k : PolyRaw fun x : α × β => p x.1 x.2) : PolyRaw fun x => (f x).all (p x) := by
  have fold := PolyRaw.foldl (PolyRaw.boolOp Bool.and PolyRaw.fst PolyRaw.snd) (Polynomial.C 1)
    (fun (_ : Bool) (_ : List Bool) => by simp [PolyRaw.encode_bool])
  refine ((PolyRaw.pair (PolyRaw.const true) (PolyRaw.listMap h k)).comp fold).congr fun x => ?_
  have eq (l : List β) (b : Bool) : (l.map (p x)).foldl (· && ·) b = (b && l.all (p x)) := by
    induction l generalizing b with
    | nil => simp
    | cons a l ih => simp [ih, Bool.and_assoc]
  simpa using eq (f x) true

private lemma rawAny {f : α → List β} {p : α → β → Bool} (h : PolyRaw f)
    (k : PolyRaw fun x : α × β => p x.1 x.2) : PolyRaw fun x => (f x).any (p x) :=
  (rawNot (rawAll (p := fun x y => !p x y) h (rawNot k))).congr fun _ =>
    List.any_eq_not_all_not.symm

end Raw

-- List quantifiers extend their context by pairing it with the current element.
local macro "check_raw" : tactic => `(tactic|
  with_reducible repeat' first
    | exact PolyRaw.id
    | apply PolyRaw.const
    | apply rawFst
    | apply rawSnd
    | apply rawLen
    | apply rawZip
    | apply rawFlat
    | apply rawRange
    | apply PolyRaw.boolOp xor
    | apply rawLt
    | apply rawLe
    | apply rawEq
    | apply rawNot
    | apply PolyRaw.boolOp Bool.and
    | apply PolyRaw.boolOp Bool.or
    | apply PolyRaw.boolOp (fun x y : Bool => x == y)
    | apply PolyRaw.ite
    | apply rawAll
    | apply rawAny
    | apply PolyRaw.listMap
    | apply PolyRaw.listFlatMap
    | apply PolyRaw.pair
    | apply PolyRaw.natAdd
    | apply PolyRaw.natSub
    | apply PolyRaw.natMul
    | apply rawMod
    | apply PolyRaw.append
    | apply PolyRaw.cons)

private abbrev Cert := List Bool × List Bool

private def bit (w : List Bool) (i : ℕ) : Bool :=
  w.zipIdx.any fun b => decide (b.2 = i) && b.1

private def valuation (φ : CNF) (w : List Bool) (i : ℕ) : Bool :=
  φ.flatten.zipIdx.any fun l => decide (l.1.1 = i) && bit w l.2

private def compatibleB (s t : List ℕ) : Bool :=
  (s.all fun a => t.all fun b => s.all fun c => t.all fun d =>
    !(decide (a < b) && decide (b < c) && decide (c < d))) &&
  (s.all fun a => s.all fun b => s.all fun c =>
    !(decide (a < b) && decide (b < c) && t.any (fun x => decide (x = a)) &&
      t.any (fun x => decide (x = b)) && t.any (fun x => decide (x = c))))

private def pagesB (φ : CNF) (w : List Bool) : Bool :=
  φ.zipIdx.all fun i => φ.zipIdx.all fun j =>
    decide (i.2 = j.2) || !(bit w i.2 == bit w j.2) || compatibleB (vars i.1) (vars j.1)

private def check (z : PlanarThreeSatInstance × Cert) : Bool :=
  decide (3 ≤ z.1.1) && (z.1.2.all fun c => decide (c.length ≤ 3) &&
    c.all fun l => decide (l.1 < z.1.1)) && pagesB z.1.2 z.2.1 &&
    z.1.2.all fun c => c.any fun l => valuation z.1.2 z.2.2 l.1 == l.2

set_option maxHeartbeats 1500000 in
-- The nested scans produce a large composition of raw polynomial-time maps.
private lemma rawCheck : PolyRaw check := by
  unfold check pagesB compatibleB vars valuation bit
  check_raw

private lemma bit_eq (w : List Bool) (i : ℕ) : bit w i = w.getD i false := by
  rw [Bool.eq_iff_iff, bit, List.any_eq_true, List.getD_eq_getElem?_getD]
  simp only [Prod.exists, Bool.and_eq_true, decide_eq_true_eq, List.mem_zipIdx_iff_getElem?]
  cases h : w[i]? <;> simp [h]

private lemma compatibleB_eq (s t : List ℕ) : compatibleB s t = true ↔ Compatible s t := by
  simp only [compatibleB, Compatible, List.all_eq_true, Bool.and_eq_true, Bool.not_eq_true',
    ← Bool.not_eq_true, decide_eq_true_eq, List.any_eq_true, exists_eq_right, and_assoc]

private lemma pagesB_eq (φ : CNF) (w : List Bool) : pagesB φ w = true ↔
    ∀ i j : Fin φ.length, i ≠ j → w.getD i false = w.getD j false →
      Compatible (vars φ[i]) (vars φ[j]) := by
  simp only [pagesB, List.all_eq_true, List.mem_zipIdx_iff_getElem?, List.getElem?_eq_some_iff,
    Bool.or_eq_true, decide_eq_true_eq, bit_eq, Bool.not_eq_true', beq_eq_false_iff_ne,
    compatibleB_eq]
  constructor
  · intro h i j ne eq
    have r := h (φ[i], i) ⟨i.isLt, rfl⟩ (φ[j], j) ⟨j.isLt, rfl⟩
    exact r.resolve_left (not_or.mpr ⟨fun e => ne (Fin.ext e), not_not.mpr eq⟩)
  · rintro h ⟨c, i⟩ ⟨hi, ei⟩ ⟨d, j⟩ ⟨hj, ej⟩
    dsimp only at hi ei hj ej ⊢
    subst c d
    by_cases ne : i = j
    · exact .inl (.inl ne)
    by_cases eq : w.getD i false = w.getD j false
    · exact .inr (h ⟨i, hi⟩ ⟨j, hj⟩ (fun e => ne (congrArg Fin.val e)) eq)
    exact .inl (.inr eq)

private lemma check_eq (n : ℕ) (φ : CNF) (w : Cert) : check ((n, φ), w) = true ↔
    ((3 ≤ n ∧ Bounds n φ) ∧ pagesB φ w.1 = true) ∧ CNF.Satisfies (valuation φ w.2) φ := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true,
    Bounds, CNF.satisfies_def, CNFClause.satisfies_def, beq_iff_eq]

private lemma feasible_iff {n : ℕ} {φ : CNF} (bd : Bounds n φ) :
    PlanarThreeSatFeasible (n, φ) ↔ ∃ v, CNF.Satisfies v φ := by
  constructor
  · rintro ⟨w, _, h⟩
    exact ⟨_, h⟩
  · rintro ⟨v, h⟩
    refine ⟨List.ofFn (fun i : Fin n => v i), List.length_ofFn, ?_⟩
    intro c hc
    obtain ⟨l, hl, e⟩ := h _ hc
    refine ⟨l, hl, ?_⟩
    have b := (bd _ hc).2 _ hl
    simpa [CNFLiteral.Satisfies, List.getD_eq_getElem, b] using e

private lemma val_map (φ : CNF) (v : ℕ → Bool) {l : ℕ × Bool} (hl : l ∈ φ.flatten) :
    valuation φ (φ.flatten.map (fun x => v x.1)) l.1 = v l.1 := by
  rw [Bool.eq_iff_iff, valuation, List.any_eq_true]
  constructor
  · rintro ⟨⟨k, i⟩, hi, h⟩
    obtain ⟨b, e⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hi)
    simp only [Bool.and_eq_true, decide_eq_true_eq, bit_eq] at h
    have bn : i < (φ.flatten.map (fun x => v x.1)).length := by
      simpa only [List.length_map] using b
    simpa only [List.getD_eq_getElem _ _ bn, List.getElem_map, e, h.1] using h.2
  · intro h
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hl
    refine ⟨(φ.flatten[i], i), List.mem_zipIdx_iff_getElem?.mpr
      (List.getElem?_eq_some_iff.mpr ⟨hi, rfl⟩), ?_⟩
    have bn : i < (φ.flatten.map (fun x => v x.1)).length := by
      simpa only [List.length_map] using hi
    simp only [Bool.and_eq_true, decide_eq_true_eq, bit_eq, List.getD_eq_getElem _ _ bn,
      List.getElem_map, h, and_self]

private def verify (x w : List Bool) : Bool :=
  (bitDecode (α := PlanarThreeSatInstance × Cert) (delimit x ++ w)).elim false check

private lemma decoded (x w : List Bool) (i : PlanarThreeSatInstance) (c : Cert)
    (hx : bitDecode x = some i) (hw : bitDecode w = some c) : verify x w = check (i, c) := by
  simp [verify, EnvyFreeAllocation.decode_pair_delimit hx hw]

private lemma canon : PolyCanonical PlanarThreeSatInstance :=
  polyCanonical_prod polyCanonical_nat
    (polyCanonical_list (polyCanonical_list
      (polyCanonical_prod polyCanonical_nat polyCanonical_bool)))

private lemma decodes : PolyDecodable PlanarThreeSatInstance :=
  polyDecodable_prod polyDecodable_nat
    (polyDecodable_list (polyDecodable_list
      (polyDecodable_prod polyDecodable_nat polyDecodable_bool)))

private lemma sound (z : PlanarThreeSatInstance) (w : Cert) (h : check (z, w) = true) :
    WellFormed z ∧ PlanarThreeSatFeasible z := by
  obtain ⟨n, φ⟩ := z
  obtain ⟨⟨⟨hn, bd⟩, pages⟩, sat⟩ := (check_eq n φ w).mp h
  have hsat := (feasible_iff bd).mpr ⟨_, sat⟩
  exact ⟨planar_of_pages bd hn ⟨fun i => w.1.getD i false, (pagesB_eq ..).mp pages⟩ hsat, hsat⟩

private theorem membership : planarThreeSatVariableCycleDec ∈ NP := by
  have hc : PolyCanonical Cert := polyCanonical_prod (polyCanonical_list polyCanonical_bool)
    (polyCanonical_list polyCanonical_bool)
  have hd : PolyDecodable Cert := polyDecodable_prod (polyDecodable_list polyDecodable_bool)
    (polyDecodable_list polyDecodable_bool)
  refine DirectedTwoDisjointConnectingPaths.mem_NP_of_check
    (P := fun z => WellFormed z ∧ PlanarThreeSatFeasible z)
    (check := fun z w => check (z, w)) (R := verify) ?_ (fun h g => decoded _ _ _ _ h g)
    decodes hd ?_ (Polynomial.C 9 * Polynomial.X + 1) sound ?_
  · intro x
    unfold planarThreeSatVariableCycleDec
    cases h : bitDecode (α := PlanarThreeSatInstance) x <;> simp
  · intro X W hX hW
    exact (polyPack hX hW).comp (PolyRaw.decodeElim (polyCanonical_prod canon hc)
      (polyDecodable_prod decodes hd) rawCheck false)
  · rintro x ⟨n, φ⟩ hx ⟨⟨⟨bd, _⟩, hn, hp⟩, sat⟩
    obtain ⟨v, hv⟩ := (feasible_iff (n := n) (φ := φ) bd).mp sat
    obtain ⟨side, hside⟩ := pages_of_planar bd hn hp
    let ws := List.ofFn side
    let wt := φ.flatten.map fun x => v x.1
    refine ⟨(ws, wt), (check_eq n φ _).mpr ⟨⟨⟨hn, bd⟩, (pagesB_eq ..).mpr ?_⟩, ?_⟩, ?_⟩
    · intro i j ne h
      apply hside i j ne
      have hi : i.val < ws.length := by simp [ws]
      have hj : j.val < ws.length := by simp [ws]
      rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj] at h
      simpa [ws] using h
    · intro c hc
      obtain ⟨l, hl, e⟩ := hv c hc
      exact ⟨l, hl, (val_map φ v (List.mem_flatten.mpr ⟨c, hc, hl⟩)).trans e⟩
    · have ls := decoded_snd_list_length_le hx
      obtain ⟨p, r, rfl, _, hr⟩ := decoded_pair_parts hx
      have lt : φ.flatten.length ≤ r.length := by
        rw [List.length_flatten]
        exact sum_le_of_decode List.length (fun _ _ h => decoded_list_length_le h) hr
      have len (w : List Bool) := MinimumEquivalentDigraph.length_encode_list_le w 1
        (fun _ _ => le_rfl)
      have hs := len ws
      have ht := len wt
      simp only [PolyRaw.encode_prod, List.length_append, length_delimit, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one] at ls ⊢
      have lw : ws.length = φ.length := by simp [ws]
      have tw : wt.length = φ.flatten.length := by simp only [wt, List.length_map]
      omega

/-! ### A cell of the reduction from monotone 3-SAT

In each row a bit travels from west to east and in each column a bit travels
from north to south. Three even-parity constraints let them cross. The outgoing
horizontal bit may turn on only at a literal made true by this column.
-/

private abbrev Mark := Bool × CNFClause
private abbrev Script := List Mark

private def Holds (v : ℕ → Bool) (cs : Script) : Prop :=
  ∀ e ∈ cs, CNFClause.Satisfies v e.2

private lemma holds_append {v : ℕ → Bool} {cs ds : Script} :
    Holds v (cs ++ ds) ↔ Holds v cs ∧ Holds v ds := by
  simp only [Holds, List.mem_append, or_imp, forall_and]

private def one (p : Bool) (x y z : ℕ) : Script :=
  [(p, [(x, false), (y, true), (z, true)]), (p, [(x, true), (y, false)]),
    (p, [(x, true), (z, false)]), (p, [(y, false), (z, false)])]

private def sumBits (x y z : Bool) : Prop := x = (y || z) ∧ (y && z) = false

private lemma one_eq (v : ℕ → Bool) (p : Bool) (x y z : ℕ) :
    Holds v (one p x y z) ↔ sumBits (v x) (v y) (v z) := by
  simp only [one, Holds, List.forall_mem_cons, CNFClause.satisfies_cons,
    CNFClause.satisfies_nil, CNFLiteral.satisfies_def]
  cases v x <;> cases v y <;> cases v z <;> simp [sumBits]

private lemma parity_gate (a b c x y z : Bool)
    (h : sumBits a x y ∧ sumBits b x z ∧ sumBits c y z) : c = (a ^^ b) := by
  revert h
  unfold sumBits
  revert a b c x y z
  decide

private def circuit : Script :=
  one true 9 1 2 ++ one false 0 1 3 ++ one true 8 2 3 ++
  one true 9 10 11 ++ one false 8 10 12 ++ one true 13 11 12 ++
  one false 0 4 5 ++ one true 8 4 7 ++ one true 6 5 7

private def cell (active pol : Bool) : Script :=
  circuit ++ [(false, if active then [(14, false), (13, true), (6, pol)]
    else [(14, false), (13, true)])]

private def Pass (active pol w n r : Bool) : Prop :=
  r = true → w = true ∨ active = true ∧ n = pol

private lemma cell_eq (v : ℕ → Bool) (active pol : Bool) :
    Holds v (cell active pol) ↔ Holds v circuit ∧
      (v 14 = true → v 13 = true ∨ active = true ∧ v 6 = pol) := by
  rw [cell, holds_append]
  apply and_congr_right
  intro _
  cases active <;> cases h : v 14 <;> simp [Holds, h, -CNFClause.satisfies_def, -Prod.forall]

private lemma cell_sound (v : ℕ → Bool) (active pol : Bool) (h : Holds v (cell active pol)) :
    v 6 = v 9 ∧ Pass active pol (v 0) (v 9) (v 14) := by
  obtain ⟨c, r⟩ := (cell_eq ..).mp h
  simp only [circuit, holds_append, one_eq] at c
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨a, b⟩, d⟩, e⟩, f⟩, g⟩, i⟩, j⟩, k⟩ := c
  have p := parity_gate _ _ _ _ _ _ ⟨a, b, d⟩
  have q := parity_gate _ _ _ _ _ _ ⟨e, f, g⟩
  have s := parity_gate _ _ _ _ _ _ ⟨i, j, k⟩
  rw [p] at q s
  have eq : v 13 = v 0 ∧ v 6 = v 9 := by
    rw [q, s]
    cases v 9 <;> cases v 0 <;> decide
  rw [eq.1, eq.2] at r
  exact ⟨eq.2, r⟩

-- Positions 0, 9, 6, 13 and 14 carry west, north, south, east and the new row bit.
private def fill (w n r : Bool) : ℕ → Bool
  | 0 => w
  | 1 => w && n
  | 2 => !w && n
  | 3 | 4 => w && !n
  | 5 => w && n
  | 6 => n
  | 7 => !w && n
  | 8 => w ^^ n
  | 9 => n
  | 10 => !w && n
  | 11 => w && n
  | 12 => w && !n
  | 13 => w
  | _ => r

private lemma circuit_fill (w n r : Bool) : Holds (fill w n r) circuit := by
  simp only [circuit, holds_append, one_eq, fill, sumBits]
  cases w <;> cases n <;> decide

private lemma cell_fill {a p w n r : Bool} (h : Pass a p w n r) : Holds (fill w n r) (cell a p) :=
  (cell_eq ..).mpr ⟨circuit_fill w n r, h⟩

private def wire (p : Bool) (x y : ℕ) : Script :=
  [(p, [(x, true), (y, false)]), (p, [(x, false), (y, true)])]

private lemma wire_eq (v : ℕ → Bool) (p : Bool) (x y : ℕ) :
    Holds v (wire p x y) ↔ v x = v y := by
  cases hx : v x <;> cases hy : v y <;>
    simp [Holds, wire, hx, hy, -CNFClause.satisfies_def, -Prod.forall]

private def move (f : ℕ → ℕ) (p : Bool) (e : Mark) : Mark :=
  (p ^^ e.1, e.2.map (fun x => (f x.1, x.2)))

private lemma holds_move (v : ℕ → Bool) (f : ℕ → ℕ) (p : Bool) (cs : Script) :
    Holds v (cs.map (move f p)) ↔ Holds (fun k => v (f k)) cs := by
  simp only [Holds, List.forall_mem_map, move, CNFClause.satisfies_def]
  refine forall_congr' fun e => forall_congr' fun _ => ⟨?_, ?_⟩
  · rintro ⟨x, hx, h⟩
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hx
    exact ⟨l, hl, h⟩
  · rintro ⟨l, hl, h⟩
    exact ⟨_, List.mem_map.mpr ⟨l, hl, rfl⟩, h⟩

/-! ### Ordering the contacts of a cell -/

private def Good (x y : Mark) : Prop := x.1 = y.1 →
  Compatible (vars x.2) (vars y.2) ∧ Compatible (vars y.2) (vars x.2)

private lemma Good.symm {x y : Mark} (h : Good x y) : Good y x := fun e => (h e.symm).symm

private def Band (a b : ℕ) (s : List ℕ) : Prop := ∀ x ∈ s, a ≤ x ∧ x ≤ b

private def Skips (a b : ℕ) (s : List ℕ) : Prop := ∀ x ∈ s, x ≤ a ∨ b ≤ x

private lemma gap_good {x y : Mark} {a b : ℕ} (h : Band a b (vars x.2))
    (g : Skips a b (vars y.2)) : Good x y := by
  intro _
  unfold Band at h
  unfold Skips at g
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro i hi j hj k hk l _ ⟨_, _, _⟩
    have := h i hi; have := h k hk; have := g j hj; omega
  · rintro i hi j _ k hk ⟨_, _, _, hj, _⟩
    have := h i hi; have := h k hk; have := g j hj; omega
  · rintro i _ j hj k hk l hl ⟨_, _, _⟩
    have := h j hj; have := h l hl; have := g k hk; omega
  · rintro i _ j hj k _ ⟨_, _, hi, _, hk⟩
    have := h i hi; have := h k hk; have := g j hj; omega

private def localB (e : Mark) : Bool :=
  decide (e.2.length ≤ 3) && (vars e.2).all (fun x => decide (x < 15)) &&
    let k := if e.1 then 9 else 6
    ((vars e.2).all (fun x => decide (x ≤ k)) || (vars e.2).all (fun x => decide (k ≤ x)))

private def goodB (x y : Mark) : Bool :=
  !(x.1 == y.1) || (compatibleB (vars x.2) (vars y.2) && compatibleB (vars y.2) (vars x.2))

private def cleanB : Script → Bool
  | [] => true
  | e :: es => localB e && es.all (goodB e) && cleanB es

private def Local (e : Mark) : Prop := e.2.length ≤ 3 ∧ (∀ k ∈ vars e.2, k < 15) ∧
  ((∀ x ∈ vars e.2, x ≤ if e.1 then 9 else 6) ∨ (∀ x ∈ vars e.2, (if e.1 then 9 else 6) ≤ x))

private lemma clean_spec {cs : Script} (h : cleanB cs = true) :
    (∀ e ∈ cs, Local e) ∧ cs.Pairwise Good := by
  induction cs with
  | nil => simp
  | cons e es ih =>
    simp only [cleanB, Bool.and_eq_true, List.all_eq_true] at h
    obtain ⟨⟨l, g⟩, r⟩ := h
    rw [List.forall_mem_cons, List.pairwise_cons]
    refine ⟨⟨?_, (ih r).1⟩, ?_, (ih r).2⟩
    · simpa only [localB, Local, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true,
        List.all_eq_true, and_assoc] using l
    · intro x hx eq
      simpa [goodB, eq, compatibleB_eq] using g x hx

set_option maxHeartbeats 4000000 in
-- The kernel checks all clause pairs for both polarities and both activity bits.
private lemma cell_clean (a p : Bool) : (∀ e ∈ cell a p, Local e) ∧ (cell a p).Pairwise Good := by
  apply clean_spec
  cases a <;> cases p <;> decide +kernel

private def flip (r : ℕ) := decide (r % 2 = 1)

private def slot (w r j k : ℕ) :=
  15 * (r * w) + (if flip r then 15 * w - 1 - (15 * j + k) else 15 * j + k)

private lemma flip_next (r : ℕ) : flip (r + 1) = !flip r := by
  rw [Bool.eq_iff_iff]
  simp [flip]
  omega

private lemma slot_bounds {w r j k : ℕ} (hj : j < w) (hk : k < 15) :
    15 * (r * w) ≤ slot w r j k ∧ slot w r j k < 15 * ((r + 1) * w) := by
  rw [Nat.succ_mul r w]
  unfold slot
  split <;> omega

private lemma row_before {w r r' j j' k k' : ℕ} (hr : r < r') (hj : j < w)
    (hj' : j' < w) (hk : k < 15) (hk' : k' < 15) : slot w r j k < slot w r' j' k' := by
  exact (slot_bounds hj hk).2.trans_le ((Nat.mul_le_mul_left 15 (Nat.mul_le_mul_right w hr)).trans
    (slot_bounds hj' hk').1)

private lemma slot_inj {w r r' j j' k k' : ℕ} (hj : j < w) (hj' : j' < w)
    (hk : k < 15) (hk' : k' < 15) (h : slot w r j k = slot w r' j' k') :
    r = r' ∧ j = j' ∧ k = k' := by
  rcases lt_trichotomy r r' with e | rfl | e
  · exact ((row_before e hj hj' hk hk').ne h).elim
  · unfold slot at h
    split at h <;> omega
  · exact ((row_before e hj' hj hk' hk).ne h.symm).elim

private lemma vars_move (f : ℕ → ℕ) (p : Bool) (e : Mark) :
    vars (move f p e).2 = (vars e.2).map f := by simp [move, vars, Function.comp_def]

private lemma compatible_slot {w r j : ℕ} {s t : List ℕ} (hj : j < w)
    (hs : ∀ x ∈ s, x < 15) (ht : ∀ x ∈ t, x < 15) (h : Compatible s t) (g : Compatible t s) :
    Compatible (s.map (slot w r j)) (t.map (slot w r j)) := by
  constructor
  · simp only [List.forall_mem_map]
    intro a ha b hb c hc d hd he
    have := hs a ha; have := ht b hb; have := hs c hc; have := ht d hd
    unfold slot at he
    split at he
    · exact g.1 _ hd _ hc _ hb _ ha (by omega)
    · exact h.1 _ ha _ hb _ hc _ hd (by omega)
  · simp only [List.forall_mem_map]
    rintro a ha b hb c hc ⟨ab, bc, ha', hb', hc'⟩
    have back (k) (hk : k ∈ s) (e : slot w r j k ∈ t.map (slot w r j)) : k ∈ t := by
      obtain ⟨x, hx, eq⟩ := List.mem_map.mp e
      rwa [← (slot_inj hj hj (ht x hx) (hs k hk) eq).2.2]
    have := hs a ha; have := hs b hb; have := hs c hc
    unfold slot at ab bc
    by_cases e : flip r = true
    · simp only [ite_eq_left e] at ab bc
      exact h.2 _ hc _ hb _ ha ⟨by omega, by omega, back c hc hc', back b hb hb', back a ha ha'⟩
    · simp only [ite_eq_right e] at ab bc
      exact h.2 _ ha _ hb _ hc ⟨by omega, by omega, back a ha ha', back b hb hb', back c hc hc'⟩

private def body (w r j : ℕ) (a p : Bool) := (cell a p).map (move (slot w r j) (flip r))

private lemma body_good {w r j : ℕ} (a p : Bool) (hj : j < w) : (body w r j a p).Pairwise Good := by
  obtain ⟨local', clean⟩ := cell_clean a p
  apply List.pairwise_map.mpr
  apply clean.imp_of_mem
  intro e f he hf g eq
  have eq' : e.1 = f.1 := by simpa [move] using eq
  obtain ⟨l, u⟩ := g eq'
  rw [vars_move, vars_move]
  exact ⟨compatible_slot hj (local' _ he).2.1 (local' _ hf).2.1 l u,
    compatible_slot hj (local' _ hf).2.1 (local' _ he).2.1 u l⟩

private def baseSlot (w r j : ℕ) := 15 * (r * w) + (if flip r then 15 * (w - 1 - j) else 15 * j)

private def Box (w r j : ℕ) (e : Mark) : Prop :=
  Band (baseSlot w r j) (baseSlot w r j + 14) (vars e.2) ∧
    let k := slot w r j (if e.1 = !flip r then 9 else 6)
    ((∀ x ∈ vars e.2, x ≤ k) ∨ (∀ x ∈ vars e.2, k ≤ x))

private lemma body_box {w r j : ℕ} {a p : Bool} {e : Mark} (hj : j < w)
    (he : e ∈ body w r j a p) : e.2.length ≤ 3 ∧ Box w r j e := by
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp he
  obtain ⟨len, bd, cut⟩ := (cell_clean a p).1 f hf
  refine ⟨by simpa only [move, List.length_map] using len, ?_⟩
  unfold Box Band
  simp only [vars_move, List.forall_mem_map, show (move (slot w r j) (flip r) f).1 =
    (flip r ^^ f.1) from rfl]
  constructor
  · intro x hx
    have := bd _ hx
    unfold baseSlot slot
    split <;> omega
  · cases h : flip r <;> cases hh : f.1 <;>
      simp only [hh, Bool.false_eq_true, ↓reduceIte, slot, h, bne_self_eq_false, Bool.not_false,
        Bool.bne_true, Bool.bne_false, Bool.not_true, Bool.true_eq_false] at cut ⊢ <;>
      rcases cut with H | H <;>
      first | left; intro x hx; have := H x hx; omega | right; intro x hx; have := H x hx; omega

private def Tiny (e : Mark) : Prop := ∃ a, Band a (a + 1) (vars e.2)

private lemma tiny_good {e : Mark} (h : Tiny e) (f : Mark) : Good e f := by
  obtain ⟨a, ha⟩ := h
  exact gap_good ha (fun x _ => by omega)

private def Bridge (w : ℕ) (e : Mark) : Prop :=
  ∃ r j, j < w ∧ e.1 = flip r ∧
    ∀ x ∈ vars e.2, x = slot w r j 6 ∨ x = slot w (r + 1) j 9

private lemma box_row {w r j : ℕ} {e : Mark} (h : Box w r j e) (hj : j < w)
    (x : ℕ) (hx : x ∈ vars e.2) : 15 * (r * w) ≤ x ∧ x < 15 * ((r + 1) * w) := by
  have h' := h.1 _ hx
  rw [Nat.succ_mul r w]
  unfold baseSlot at h'
  split at h' <;> omega

private lemma box_columns {w r j k : ℕ} (hj : j < w) (hk : k < w) (ne : j ≠ k) :
    baseSlot w r j + 14 < baseSlot w r k ∨ baseSlot w r k + 14 < baseSlot w r j := by
  unfold baseSlot
  split <;> omega

private lemma box_good {w r s j k : ℕ} {e f : Mark} (h : Box w r j e) (g : Box w s k f)
    (hj : j < w) (hk : k < w) (ne : r ≠ s ∨ j ≠ k) : Good e f := by
  apply gap_good h.1
  intro x hx
  have a := g.1 x hx
  rcases lt_trichotomy r s with hr | rfl | hr
  · have := Nat.mul_le_mul_right w hr
    unfold baseSlot at *
    rw [Nat.succ_mul r w] at this
    split <;> split at a <;> omega
  · have := box_columns (r := r) hj hk (ne.resolve_left (not_not.mpr rfl))
    omega
  · have := Nat.mul_le_mul_right w hr
    unfold baseSlot at *
    rw [Nat.succ_mul s w] at this
    split <;> split at a <;> omega

private lemma box_cut {w r j k : ℕ} {e : Mark} (h : Box w r j e) (hj : j < w) (hk : k < w) :
    let z := slot w r k (if e.1 = !flip r then 9 else 6)
    (∀ x ∈ vars e.2, x ≤ z) ∨ (∀ x ∈ vars e.2, z ≤ x) := by
  by_cases eq : j = k
  · subst k; exact h.2
  have inside' : ∀ a : ℕ, a < 15 → baseSlot w r k ≤ slot w r k a ∧
      slot w r k a ≤ baseSlot w r k + 14 := by
    intro a ha
    unfold baseSlot slot
    split <;> omega
  have b := inside' (if e.1 = !flip r then 9 else 6) (by split <;> decide)
  dsimp only
  rcases box_columns (r := r) hj hk eq with l | l
  · exact .inl fun x hx => (h.1 _ hx).2.trans (l.le.trans b.1)
  · exact .inr fun x hx => b.2.trans (l.le.trans (h.1 _ hx).1)

private lemma bridge_gap {e f : Mark} {a b : ℕ} (ab : a ≤ b)
    (h : ∀ x ∈ vars e.2, x = a ∨ x = b)
    (g : Band a b (vars f.2) ∨ Skips a b (vars f.2)) : Good e f := by
  rcases g with g | g
  · exact (gap_good (y := e) g (fun x hx => by have := h _ hx; omega)).symm
  exact gap_good (fun x hx => by have := h _ hx; omega) g

private lemma bridge_box {w s k : ℕ} {e f : Mark} (h : Bridge w e) (g : Box w s k f)
    (hk : k < w) : Good e f := by
  obtain ⟨r, j, hj, ep, ends⟩ := h
  intro same
  have ab := row_before (r' := r + 1) (Nat.lt_succ_self r) hj hj
    (by decide : 6 < 15) (by decide : 9 < 15)
  refine bridge_gap ab.le ends ?_ same
  have l := slot_bounds (r := r) hj (by decide : 6 < 15)
  have b := slot_bounds (r := r + 1) hj (by decide : 9 < 15)
  have cut := box_cut g hk hj
  have eq := same.symm.trans ep
  by_cases er : s = r
  · subst s
    simp only [eq, Bool.eq_not_self, ↓reduceIte] at cut
    rcases cut with a | a
    · exact .inr fun x hx => .inl (a x hx)
    · exact .inl fun x hx => ⟨a x hx, (box_row g hk _ hx).2.le.trans b.1⟩
  by_cases er' : s = r + 1
  · subst s
    simp only [eq, flip_next, Bool.not_not, ↓reduceIte] at cut
    rcases cut with a | a
    · exact .inl fun x hx => ⟨l.2.le.trans (box_row g hk _ hx).1, a x hx⟩
    · exact .inr fun x hx => .inr (a x hx)
  right
  intro x hx
  have := box_row g hk _ hx
  rcases lt_or_gt_of_ne er with u | u
  · have := Nat.mul_le_mul_right w (show s + 1 ≤ r from u)
    omega
  have := Nat.mul_le_mul_right w (show r + 1 + 1 ≤ s by omega)
  omega

private lemma bridges {w : ℕ} {e f : Mark} (h : Bridge w e) (g : Bridge w f) : Good e f := by
  obtain ⟨r, j, hj, ep, ends⟩ := h
  obtain ⟨s, k, hk, fp, ends'⟩ := g
  have ab := row_before (r' := r + 1) (Nat.lt_succ_self r) hj hj
    (by decide : 6 < 15) (by decide : 9 < 15)
  intro same
  have same' := ep.symm.trans (same.trans fp)
  refine bridge_gap ab.le ends ?_ same
  by_cases eq : r = s
  · subst s
    have nested :
        slot w r j 6 ≤ slot w r k 6 ∧ slot w (r + 1) k 9 ≤ slot w (r + 1) j 9 ∨
        slot w r k 6 ≤ slot w r j 6 ∧ slot w (r + 1) j 9 ≤ slot w (r + 1) k 9 := by
      unfold slot
      rw [flip_next]
      cases flip r <;> simp <;> omega
    have cd := row_before (r' := r + 1) (Nat.lt_succ_self r) hk hk
      (by decide : 6 < 15) (by decide : 9 < 15)
    rcases nested with h | h
    · exact .inl fun x hx => by have := ends' x hx; omega
    · exact .inr fun x hx => by have := ends' x hx; omega
  have cd := row_before (r' := s + 1) (Nat.lt_succ_self s) hk hk
    (by decide : 6 < 15) (by decide : 9 < 15)
  rcases lt_or_gt_of_ne eq with u | u
  · by_cases v : r + 1 = s
    · subst s
      -- Neighboring strips have different colors, so the premise is impossible.
      simp [flip_next] at same'
    have := row_before (show r + 1 < s by omega) hj hk (by decide : 9 < 15) (by decide : 6 < 15)
    exact .inr fun x hx => by have := ends' x hx; omega
  · by_cases v : s + 1 = r
    · subst r
      simp [flip_next] at same'
    have := row_before (show s + 1 < r by omega) hk hj (by decide : 9 < 15) (by decide : 6 < 15)
    exact .inr fun x hx => by have := ends' x hx; omega

private def pins (w r j : ℕ) : Script :=
  (if decide (j = 0) then [(true, [(slot w r j 0, false)])]
    else wire true (slot w r j 0) (slot w r (j - 1) 14)) ++
  (if decide (j + 1 = w) then [(true, [(slot w r j 14, true)])] else []) ++
  (if decide (r = 0) then [] else wire (flip (r - 1)) (slot w r j 9) (slot w (r - 1) j 6))

private def block (w r j : ℕ) (a p : Bool) := pins w r j ++ body w r j a p

private def Small (n : ℕ) (e : Mark) := e.2.length ≤ 3 ∧ ∀ x ∈ vars e.2, x < n

private def capacity (h w : ℕ) := 15 * (h * w) + 3

private lemma bounded_slot {h w r j k : ℕ} (hr : r < h) (hj : j < w) (hk : k < 15) :
    slot w r j k < capacity h w := by
  have u := (slot_bounds (r := r) hj hk).2
  have m := Nat.mul_le_mul_right w (show r + 1 ≤ h from hr)
  unfold capacity
  omega

private lemma pin_spec {h w r j : ℕ} {e : Mark} (hr : r < h) (hj : j < w)
    (he : e ∈ pins w r j) : Small (capacity h w) e ∧ (Tiny e ∨ Bridge w e) := by
  have H := bounded_slot hr hj (by decide : 0 < 15)
  have K := bounded_slot hr hj (by decide : 14 < 15)
  simp only [pins, List.mem_append, decide_eq_true_eq] at he
  rcases he with (he | he) | he
  · split at he
    · simp only [List.mem_singleton] at he
      subst e
      exact ⟨by simp [Small, vars, H], .inl ⟨slot w r j 0, by simp [Band, vars]⟩⟩
    · rename_i ne
      have A := bounded_slot hr (show j - 1 < w by omega) (by decide : 14 < 15)
      have adj : slot w r j 0 + 1 = slot w r (j - 1) 14 ∨
          slot w r (j - 1) 14 + 1 = slot w r j 0 := by unfold slot; split <;> omega
      simp only [wire, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> refine ⟨by simp [Small, vars, H, A],
        .inl ⟨min (slot w r j 0) (slot w r (j - 1) 14), ?_⟩⟩ <;>
        simp only [Band, vars, List.map_cons, List.map_nil, List.forall_mem_cons] <;>
        simp <;> omega
  · split at he
    · simp only [List.mem_singleton] at he
      subst e
      exact ⟨by simp [Small, vars, K], .inl ⟨slot w r j 14, by simp [Band, vars]⟩⟩
    · contradiction
  · split at he
    · contradiction
    · rename_i ne
      have A := bounded_slot hr hj (by decide : 9 < 15)
      have B := bounded_slot (show r - 1 < h by omega) hj (by decide : 6 < 15)
      simp only [wire, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> refine ⟨by simp [Small, vars, A, B],
        .inr ⟨r - 1, j, hj, rfl, ?_⟩⟩ <;> simp [vars, show r - 1 + 1 = r by omega]

private lemma pin_good {w r j : ℕ} {e f : Mark} (h : Tiny e ∨ Bridge w e)
    (g : (Tiny f ∨ Bridge w f) ∨ Box w r j f) (hj : j < w) : Good e f := by
  rcases h with h | h
  · exact tiny_good h f
  rcases g with (g | g) | g
  · exact (tiny_good g e).symm
  · exact bridges h g
  · exact bridge_box h g hj

private lemma block_spec {h w r j : ℕ} {a p : Bool} {e : Mark} (hr : r < h) (hj : j < w)
    (he : e ∈ block w r j a p) :
    Small (capacity h w) e ∧ ((Tiny e ∨ Bridge w e) ∨ Box w r j e) := by
  rcases List.mem_append.mp he with H | H
  · exact (pin_spec hr hj H).imp_right Or.inl
  obtain ⟨l, b⟩ := body_box hj H
  refine ⟨⟨l, fun x hx => ?_⟩, .inr b⟩
  have := (box_row b hj x hx).2
  have := Nat.mul_le_mul_right w (show r + 1 ≤ h from hr)
  unfold capacity
  omega

private lemma block_good {w r j : ℕ} (a p : Bool) (hj : j < w) :
    (block w r j a p).Pairwise Good := by
  have pin := fun e (he : e ∈ pins w r j) => (pin_spec (Nat.lt_succ_self r) hj he).2
  refine List.pairwise_append.mpr ⟨?_, body_good a p hj, ?_⟩
  · rw [List.pairwise_iff_getElem]
    intro i k hi hk _
    exact pin_good (r := r) (pin _ (List.getElem_mem hi)) (.inl (pin _ (List.getElem_mem hk))) hj
  · intro e he f hf
    exact pin_good (pin _ he) (.inr (body_box hj hf).2) hj

private lemma blocks_good {w r s j k : ℕ} {a p b q : Bool} {e f : Mark}
    (hj : j < w) (hk : k < w) (ne : r ≠ s ∨ j ≠ k) (he : e ∈ block w r j a p)
    (hf : f ∈ block w s k b q) : Good e f := by
  have h := (block_spec (Nat.lt_succ_self r) hj he).2
  have g := (block_spec (Nat.lt_succ_self s) hk hf).2
  rcases h with h | h
  · exact pin_good h g hk
  rcases g with g | g
  · exact (pin_good g (.inr h) hj).symm
  · exact box_good h g hj hk ne

/-! ### One row per clause, one column per occurrence plus a spare column -/

private def columns (φ : CNF) := 0 :: vars φ.flatten

private def first (xs : List ℕ) (a j : ℕ) : Bool :=
  (xs.zipIdx.any fun z => decide (z.2 = j) && decide (z.1 = a)) &&
    xs.zipIdx.all fun z => !(decide (z.2 < j) && decide (z.1 = a))

private lemma first_eq {xs : List ℕ} {a : ℕ} (ha : a ∈ xs) (j : ℕ) :
    first xs a j = true ↔ xs.idxOf a = j := by
  simp only [first, Bool.and_eq_true, List.any_eq_true, List.all_eq_true,
    List.exists_mem_zipIdx', List.forall_mem_zipIdx', decide_eq_true_eq, Bool.not_eq_true',
    ← Bool.not_eq_true]
  constructor
  · rintro ⟨⟨i, hi, rfl, he⟩, hl⟩
    have bound : xs.idxOf a < i + 1 := (List.mem_take_iff_idxOf_lt ha).mp
      (List.mem_take_iff_getElem.mpr ⟨i, by omega, he⟩)
    have h := hl _ (List.idxOf_lt_length_of_mem ha)
    have eq := List.getElem_idxOf (List.idxOf_lt_length_of_mem ha)
    omega
  · rintro rfl
    refine ⟨⟨_, List.idxOf_lt_length_of_mem ha, rfl, List.getElem_idxOf _⟩, ?_⟩
    rintro i hi ⟨lt, eq⟩
    exact lt_irrefl _ ((List.mem_take_iff_idxOf_lt ha).mp
      (List.mem_take_iff_getElem.mpr ⟨i, by omega, eq⟩))

private def active (xs : List ℕ) (c : CNFClause) (j : ℕ) : Bool :=
  c.any fun l => first xs l.1 j

private def pol (c : CNFClause) := c.any Prod.snd

private def row (xs : List ℕ) (c : CNFClause) (r : ℕ) : Script :=
  (List.range xs.length).flatMap fun j => block xs.length r j (active xs c j) (pol c)

private def grid (φ : CNF) : Script := φ.zipIdx.flatMap fun c => row (columns φ) c.1 c.2

private def result (φ : CNF) : PlanarThreeSatInstance :=
  (capacity φ.length (columns φ).length, (grid φ).map Prod.snd)

private lemma row_good (xs : List ℕ) (c : CNFClause) (r : ℕ) : (row xs c r).Pairwise Good := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro j hj
    exact block_good _ _ (List.mem_range.mp hj)
  · apply List.pairwise_lt_range.imp_of_mem
    intro j k hj hk lt e he f hf
    exact blocks_good (List.mem_range.mp hj) (List.mem_range.mp hk) (.inr lt.ne) he hf

private lemma grid_good (φ : CNF) : (grid φ).Pairwise Good := by
  apply List.pairwise_flatMap.mpr
  refine ⟨fun _ _ => row_good .., ?_⟩
  rw [List.pairwise_iff_getElem]
  intro r s hr hs rs e he f hf
  simp only [List.getElem_zipIdx, Nat.zero_add, row, List.mem_flatMap, List.mem_range] at he hf
  obtain ⟨j, hj, g⟩ := he
  obtain ⟨k, hk, h⟩ := hf
  exact blocks_good hj hk (.inl rs.ne) g h

private lemma grid_bounds (φ : CNF) : Bounds (result φ).1 (result φ).2 := by
  intro c hc
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc
  simp only [grid, List.mem_flatMap, List.exists_mem_zipIdx', row, List.mem_range] at he
  obtain ⟨r, hr, j, hj, he⟩ := he
  have h := (block_spec hr hj he).1
  exact ⟨h.1, fun l hl => h.2 _ (List.mem_map.mpr ⟨l, hl, rfl⟩)⟩

private lemma grid_pages (φ : CNF) : Pages (result φ).2 := by
  let cs := grid φ
  have pw := List.pairwise_iff_getElem.mp (grid_good φ)
  change Pages (cs.map Prod.snd)
  refine ⟨fun i => cs[i.val]'(by simpa only [List.length_map] using i.isLt) |>.1, ?_⟩
  intro i j ij eq
  have hi : i.val < cs.length := by simpa only [List.length_map] using i.isLt
  have hj : j.val < cs.length := by simpa only [List.length_map] using j.isLt
  have h : Good cs[i.val] cs[j.val] := by
    rcases lt_or_gt_of_ne (show i.val ≠ j.val from fun h => ij (Fin.ext h)) with lt | lt
    · exact pw i j hi hj lt
    · exact (pw j i hj hi lt).symm
  change Compatible (vars (cs.map Prod.snd)[i.val]) (vars (cs.map Prod.snd)[j.val])
  simp only [List.getElem_map]
  exact (h eq).1

/-! ### Correctness of the row and column signals -/

private lemma block_eq (v : ℕ → Bool) (w r j : ℕ) (a p : Bool) :
    Holds v (block w r j a p) ↔
      (v (slot w r j 0) = (if j = 0 then false else v (slot w r (j - 1) 14))) ∧
      (j + 1 = w → v (slot w r j 14) = true) ∧
      (r ≠ 0 → v (slot w r j 9) = v (slot w (r - 1) j 6)) ∧
      Holds (fun k => v (slot w r j k)) (cell a p) := by
  simp only [block, pins, holds_append, body, holds_move, decide_eq_true_eq]
  have unit (i) (b : Bool) : Holds v [(true, [(i, b)])] ↔ v i = b := by
    simp [Holds, -CNFClause.satisfies_def, -Prod.forall]
  have nil : Holds v [] := by simp [Holds]
  split_ifs <;> simp_all [wire_eq, and_assoc, ne_eq]

private lemma grid_eq (v : ℕ → Bool) (φ : CNF) : Holds v (grid φ) ↔
    ∀ (r : ℕ) (hr : r < φ.length) (j : ℕ), j < (columns φ).length →
      Holds v (block (columns φ).length r j (active (columns φ) φ[r] j) (pol φ[r])) := by
  have loop {α : Type} (l : List α) (f : α → Script) :
      Holds v (l.flatMap f) ↔ ∀ a ∈ l, Holds v (f a) := by
    constructor
    · intro h a ha e he
      exact h e (List.mem_flatMap.mpr ⟨a, ha, he⟩)
    · intro h e he
      obtain ⟨a, ha, he⟩ := List.mem_flatMap.mp he
      exact h a ha e he
  simp only [grid, loop, row, List.forall_mem_zipIdx', List.mem_range]

private def Reached (xs : List ℕ) (c : CNFClause) (input : ℕ → Bool) (j : ℕ) :=
  ∃ k < j, active xs c k = true ∧ input k = pol c

private def Rows (φ : CNF) (input : ℕ → Bool) : Prop :=
  ∀ c ∈ φ, Reached (columns φ) c input (columns φ).length

private lemma grid_sound {v : ℕ → Bool} {φ : CNF} (sat : Holds v (grid φ)) :
    ∃ input, Rows φ input := by
  let w := (columns φ).length
  let input := fun j => v (slot w 0 j 9)
  have hh (r) (hr : r < φ.length) (j) (hj : j < w) :=
    (block_eq ..).mp ((grid_eq v φ).mp sat r hr j hj)
  have vert (j) (hj : j < w) (r) (hr : r < φ.length) : v (slot w r j 9) = input j := by
    induction r with
    | zero => rfl
    | succ r ih =>
      have north := (hh (r + 1) hr j hj).2.2.1 (by omega)
      have cross := (cell_sound _ _ _ (hh r (by omega) j hj).2.2.2).1
      exact north.trans (cross.trans (ih (by omega)))
  refine ⟨input, ?_⟩
  intro c hc
  obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hc
  have rowStep (j : ℕ) (hj : j < w) (on' : v (slot w r j 14) = true) :
      Reached (columns φ) φ[r] input (j + 1) := by
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      obtain ⟨west, _, _, body'⟩ := hh r hr j hj
      rcases (cell_sound _ _ _ body').2 on' with h | ⟨act, match'⟩
      · rw [west] at h
        split at h
        · contradiction
        · rename_i ne
          obtain ⟨k, hk, hit⟩ := ih (j - 1) (by omega) (by omega) h
          exact ⟨k, by omega, hit⟩
      · exact ⟨j, by omega, act, (vert j hj r hr).symm.trans match'⟩
  have pos : 0 < w := Nat.succ_pos _
  have last : w - 1 < w := by omega
  have reach := rowStep (w - 1) last ((hh r hr _ last).2.1 (by omega))
  rwa [Nat.sub_add_cancel pos] at reach

private lemma extend_slots (w : ℕ) (f : ℕ → ℕ → ℕ → Bool) :
    ∃ v : ℕ → Bool, ∀ r j k, j < w → k < 15 → v (slot w r j k) = f r j k := by
  let idx := fun x : ℕ × Fin w × Fin 15 => slot w x.1 x.2.1 x.2.2
  have inj : Function.Injective idx := by
    rintro ⟨r, j, k⟩ ⟨s, l, m⟩ h
    obtain ⟨a, b, c⟩ := slot_inj (r := r) (r' := s) j.isLt l.isLt k.isLt m.isLt h
    exact Prod.ext a (Prod.ext (Fin.ext b) (Fin.ext c))
  let bits := fun x : ℕ × Fin w × Fin 15 => f x.1 x.2.1 x.2.2
  exact ⟨Function.extend idx bits (fun _ => false), fun r j k hj hk =>
    inj.extend_apply bits _ (r, ⟨j, hj⟩, ⟨k, hk⟩)⟩

private lemma grid_complete {φ : CNF} {input : ℕ → Bool} (sat : Rows φ input) :
    ∃ v, Holds v (grid φ) := by
  classical
  let xs := columns φ
  let flag := fun r j => decide (Reached xs (φ.getD r []) input j)
  obtain ⟨v, val⟩ := extend_slots xs.length fun r j => fill (flag r j) (input j) (flag r (j + 1))
  refine ⟨v, (grid_eq v φ).mpr ?_⟩
  intro r hr j hj
  apply (block_eq ..).mpr
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [val r j 0 hj (by decide)]
    split
    · rename_i h
      subst j
      simp [fill, flag, Reached]
    · rename_i h
      rw [val r (j - 1) 14 (by dsimp [xs]; omega) (by decide),
        Nat.sub_add_cancel (by omega : 1 ≤ j)]
      rfl
  · intro last
    rw [val r j 14 hj (by decide)]
    change flag r (j + 1) = true
    unfold flag
    rw [decide_eq_true_eq, List.getD_eq_getElem _ _ hr, last]
    exact sat _ (List.getElem_mem hr)
  · intro _
    rw [val r j 9 hj (by decide), val (r - 1) j 6 hj (by decide)]
    rfl
  · have pass : Pass (active xs φ[r] j) (pol φ[r]) (flag r j) (input j) (flag r (j + 1)) := by
      unfold Pass flag
      simp only [decide_eq_true_eq, List.getD_eq_getElem _ _ hr]
      rintro ⟨l, hl, hit⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hl) with u | rfl
      · exact .inl ⟨l, u, hit⟩
      · exact .inr hit
    intro e he
    obtain ⟨l, hl, eq⟩ := cell_fill pass e he
    have bound := ((cell_clean _ _).1 _ he).2.1 l.1 (List.mem_map.mpr ⟨l, hl, rfl⟩)
    exact ⟨l, hl, (val r j l.1 hj bound).trans eq⟩

private lemma in_columns {φ : CNF} {c : CNFClause} {l : ℕ × Bool} (hc : c ∈ φ) (hl : l ∈ c) :
    l.1 ∈ columns φ := List.mem_cons_of_mem _ (List.mem_map.mpr
      ⟨l, List.mem_flatten.mpr ⟨c, hc, hl⟩, rfl⟩)

private lemma pol_eq {n : ℕ} {φ : CNF} (wf : MonotoneThreeSat.WellFormed (n, φ))
    {c : CNFClause} {l : ℕ × Bool} (hc : c ∈ φ) (hl : l ∈ c) : pol c = l.2 := by
  rcases (wf c hc).2.2 with h | h
  · exact ((List.any_eq_true.mpr ⟨_, hl, h _ hl⟩) : c.any Prod.snd = true).trans (h _ hl).symm
  · rw [pol, h l hl, List.any_eq_false]
    exact fun x hx => by simp [h x hx]

private lemma rows_iff {n : ℕ} {φ : CNF} (wf : MonotoneThreeSat.WellFormed (n, φ)) :
    (∃ input, Rows φ input) ↔ MonotoneThreeSat.MonotoneThreeSatFeasible (n, φ) := by
  have bd : Bounds n φ := fun c hc => ⟨(wf c hc).1.le, (wf c hc).2.1⟩
  change _ ↔ PlanarThreeSatFeasible (n, φ)
  rw [feasible_iff bd]
  constructor
  · rintro ⟨input, h⟩
    refine ⟨fun x => input ((columns φ).idxOf x), ?_⟩
    intro c hc
    obtain ⟨j, _, act, val⟩ := h _ hc
    obtain ⟨l, hl, e⟩ := List.any_eq_true.mp act
    have eq := (first_eq (in_columns hc hl) j).mp e
    exact ⟨l, hl, (congrArg input eq).trans (val.trans (pol_eq wf hc hl))⟩
  · rintro ⟨v, hv⟩
    refine ⟨fun j => v ((columns φ).getD j 0), ?_⟩
    intro c hc
    obtain ⟨l, hl, val⟩ := hv c hc
    have hm := in_columns hc hl
    have lt := List.idxOf_lt_length_of_mem hm
    refine ⟨_, lt, List.any_eq_true.mpr ⟨l, hl, (first_eq hm _).mpr rfl⟩, ?_⟩
    dsimp only
    rw [List.getD_eq_getElem _ _ lt, List.getElem_idxOf, pol_eq wf hc hl]
    exact val

private lemma result_iff {n : ℕ} {φ : CNF} (wf : MonotoneThreeSat.WellFormed (n, φ)) :
    WellFormed (result φ) ∧ PlanarThreeSatFeasible (result φ) ↔
      MonotoneThreeSat.MonotoneThreeSatFeasible (n, φ) := by
  have bd := grid_bounds φ
  have sem (v : ℕ → Bool) : CNF.Satisfies v (result φ).2 ↔ Holds v (grid φ) := by
    simp only [result, CNF.Satisfies, List.forall_mem_map, Holds]
  rw [← rows_iff wf]
  constructor
  · rintro ⟨_, h⟩
    obtain ⟨v, hv⟩ := (feasible_iff bd).mp h
    exact grid_sound ((sem v).mp hv)
  · rintro ⟨input, h⟩
    obtain ⟨v, hv⟩ := grid_complete h
    have sat := (feasible_iff bd).mpr ⟨v, (sem v).mpr hv⟩
    have hn : 3 ≤ (result φ).1 := by simp [result, capacity]
    exact ⟨planar_of_pages bd hn (grid_pages φ) sat, sat⟩

/-! ### The reduction on bit strings -/

private def monotoneB (z : PlanarThreeSatInstance) : Bool :=
  z.2.all fun c => decide (c.length = 3) && (c.all fun l => decide (l.1 < z.1)) &&
    (c.all Prod.snd || c.all fun l => !l.2)

private lemma monotoneB_eq (z : PlanarThreeSatInstance) :
    monotoneB z = true ↔ MonotoneThreeSat.WellFormed z := by
  simp only [monotoneB, MonotoneThreeSat.WellFormed, List.all_eq_true, Bool.and_eq_true,
    Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, and_assoc]

private def emit (z : PlanarThreeSatInstance) : PlanarThreeSatInstance :=
  if monotoneB z then result z.2 else (0, [])

set_option maxHeartbeats 2000000 in
-- Compose the column scans with all fields of the local and connecting clauses.
private lemma rawEmit : PolyRaw emit := by
  unfold emit monotoneB result capacity grid row block pins wire body move cell slot flip active
    first pol columns vars
  check_raw

private lemma hardness : Cslib.Complexity.PolyManyOneRed
    MonotoneThreeSat.monotoneThreeSatDec planarThreeSatVariableCycleDec := by
  refine ⟨fun x => bitEncode ((bitDecode (α := PlanarThreeSatInstance) x).elim (0, []) emit),
    (PolyRaw.decodeElim canon decodes rawEmit (0, [])).comp
      MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode, ?_⟩
  intro x
  unfold MonotoneThreeSat.monotoneThreeSatDec planarThreeSatVariableCycleDec
  rw [bitDecode_bitEncode]
  cases hx : bitDecode (α := PlanarThreeSatInstance) x with
  | none => simp [WellFormed]
  | some z =>
    obtain ⟨n, φ⟩ := z
    by_cases h : MonotoneThreeSat.WellFormed (n, φ)
    · have yes : monotoneB (n, φ) = true := (monotoneB_eq (n, φ)).mpr h
      have out : (if monotoneB (n, φ) then result φ else (0, [])) = result φ := ite_eq_left yes
      simp only [Option.elim_some, emit]
      apply decide_eq_decide.mpr
      rw [out]
      exact (and_iff_right h).trans (result_iff h).symm
    · have no : monotoneB (n, φ) ≠ true := mt (monotoneB_eq _).mp h
      simp [emit, no, h, WellFormed]

end

/-- **PLANAR 3SAT WITH VARIABLE CYCLE is NP-complete.** Source: Lichtenstein (1982); Pilz
(2019). -/
public theorem planarThreeSatVariableCycle_npComplete :
    planarThreeSatVariableCycleDec ∈ MetaMathlibExt.ComplexityTheory.NP ∧
      ∀ L : MetaMathlibExt.ComplexityTheory.DecisionProblem,
        L ∈ MetaMathlibExt.ComplexityTheory.NP →
          Cslib.CookLevin.PolyManyOneRed L planarThreeSatVariableCycleDec :=
  ⟨membership, fun L h => (MonotoneThreeSat.monotoneThreeSat_npComplete.2 L h).trans hardness⟩

end MetaMathlibExt.Complexity.NPComplete.PlanarThreeSatVariableCycle
