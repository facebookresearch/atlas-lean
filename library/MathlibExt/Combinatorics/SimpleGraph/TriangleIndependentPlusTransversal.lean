/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Lattice.Nat
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Linarith

/-!
# Triangle-independent edge sets and triangle transversals (Erdős Problem 621)

For a graph `G` on `n` vertices, `α₁(G)` is the largest number of edges that contain at most one
edge of every triangle, and `τ₁(G)` is the least number of edges that contain at least one edge of
every triangle. Then `α₁(G) + τ₁(G) ≤ n ^ 2 / 4`.

Norin and Sun proved more (`norin_sun`): for every such edge set `A` there is a cut with at most
`n ^ 2 / 4 - |A|` edges inside its two parts. This is their induction, without probability: for an
edge `uv` of `A`, put the `A`-neighbours of `u` on one side and those of `v` on the other side, cut
the remaining vertices by induction, and join the two cuts in the better of the two ways. A good
edge `uv` exists by averaging (`heart`): the cost of all `uv`, summed over all pairs `w, x`, is a
sum over 4-tuples of vertices. After adding two squares and summing over the six positions of `uv`
in the 4-tuple, each summand is at most `0`, by a finite check of the states of the six pairs
(`four`).

## References

* S. Norin and Y. R. Sun, *Triangle-independent sets vs. cuts*,
  [arXiv:1602.04370](https://arxiv.org/abs/1602.04370).
-/

@[expose] public section

namespace MathlibExt.GraphTheory.TriangleIndependentPlusTransversalErdosProblem621Wanted

/-- `α₁(G)`: the largest size of a set of edges of `G` containing at most one edge of every
triangle of `G`. -/
noncomputable def triangleIndependenceNumber {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  sSup {k | ∃ A ⊆ G.edgeSet, A.ncard = k ∧ ∀ x y z, G.Adj x y → G.Adj y z → G.Adj x z →
    (({s(x, y), s(y, z), s(x, z)} : Set (Sym2 (Fin n))) ∩ A).ncard ≤ 1}

/-- `τ₁(G)`: the least size of a set of edges of `G` containing at least one edge of every
triangle of `G`. -/
noncomputable def triangleTransversalNumber {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  sInf {k | ∃ T ⊆ G.edgeSet, T.ncard = k ∧ ∀ x y z, G.Adj x y → G.Adj y z → G.Adj x z →
    s(x, y) ∈ T ∨ s(y, z) ∈ T ∨ s(x, z) ∈ T}

/-- Erdős Problem 621 (Erdős, Gallai and Tuza): every graph `G` on `n` vertices has
`α₁(G) + τ₁(G) ≤ n²/4`, stated as `4 (α₁(G) + τ₁(G)) ≤ n²`. -/
def triangleIndependentPlusTransversal : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    4 * (triangleIndependenceNumber G + triangleTransversalNumber G) ≤ n ^ 2

open Finset

/-- A pair of vertices has the state 2 (edge in `A`), 1 (other edge) or 0 (no edge). This is the
indicator of `A`. -/
private def s (c : Fin 3) : ℤ := if c = 2 then 1 else 0

/-- The indicator of the edges. -/
private def g (c : Fin 3) : ℤ := if c = 0 then 0 else 1

/-- The cost of a pair in state `c`, if `m` and `m'` are 1 for the vertices that are removed. -/
private def P (m m' : ℤ) (c : Fin 3) : ℤ :=
  (m + m' - m * m') * (2 * s c - 1) + (m + m' - 2 * m * m') * g c

/-- The cost for the pair `w, x` if `uv` is used, and two squares. The arguments are the states of
`uv, uw, ux, vw, vx, wx`. -/
private def f (a b c d e h : Fin 3) : ℤ := s a * P (s b + s d) (s c + s e) h +
  2 * ((1 - s a) * ((s b * (1 - g d) - s d * (1 - g b)) * (s c * (1 - g e) - s e * (1 - g c)))) +
  s a * ((s b - s d) * (s c - s e))

/-- The possible states of a triangle: two edges of `A` have no edge opposite to them. -/
private def T (a b c : Fin 3) : Bool :=
  (a = 2 → b = 2 → c = 0) ∧ (a = 2 → c = 2 → b = 0) ∧ (b = 2 → c = 2 → a = 0)

/-- The finite check: the six positions of the pair `uv` in four vertices. -/
private lemma four : ∀ a b c d e h : Fin 3, T a b d → T a c e → T b c h → T d e h → f a b c d e h +
    f b a c d h e + f c a b e h d + f d a e b h c + f e a d c h b + f h b d c e a ≤ 0 := by
  decide +kernel

variable {V : Type*} {e : V → V → Fin 3}

/-- The sum of the costs over all 4-tuples of vertices is not positive. -/
private lemma heart (symm : ∀ x y, e x y = e y x) (tri : ∀ x y z, e x y = 2 → e x z = 2 → e y z = 0)
    (Z : Finset V) : ∑ u ∈ Z, ∑ v ∈ Z, ∑ w ∈ Z, ∑ x ∈ Z,
      f (e u v) (e u w) (e u x) (e v w) (e v x) (e w x) ≤ 0 := by
  let S (F : V → V → V → V → ℤ) := ∑ u ∈ Z, ∑ v ∈ Z, ∑ w ∈ Z, ∑ x ∈ Z, F u v w x
  have h1 (F) : S F = S fun u v w x ↦ F v u w x := sum_comm
  have h2 (F) : S F = S fun u v w x ↦ F u w v x := sum_congr rfl fun _ _ ↦ sum_comm
  have h3 (F) : S F = S fun u v w x ↦ F u v x w :=
    sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ sum_comm
  let F (u v w x : V) := f (e u v) (e u w) (e u x) (e v w) (e v x) (e w x)
  have t (x y z) : T (e x y) (e x z) (e y z) := decide_eq_true
    ⟨tri x y z, symm x y ▸ tri y x z, symm x z ▸ symm y z ▸ tri z x y⟩
  have h : 0 ≥ S F + S (fun u v w x ↦ F u w v x) + S (fun u v w x ↦ F u x v w) +
      S (fun u v w x ↦ F v w u x) + S (fun u v w x ↦ F v x u w) + S (fun u v w x ↦ F w x u v) := by
    simp only [S, ← sum_add_distrib]
    refine sum_nonpos fun u _ ↦ sum_nonpos fun v _ ↦ sum_nonpos fun w _ ↦ sum_nonpos fun x _ ↦ ?_
    have := four _ _ _ _ _ _ (t u v w) (t u v x) (t u w x) (t v w x)
    simpa only [F, symm v u, symm w u, symm w v, symm x u, symm x v, symm x w] using this
  change S F ≤ 0
  linarith [h2 F, h3 fun u v w x ↦ F u w v x, h1 fun u v w x ↦ F u w v x,
    h3 fun u v w x ↦ F v w u x, h2 fun u v w x ↦ F v x u w]

/-- Four times (edges of `A` + edges inside the two parts of the cut `ε`) minus `#Z ^ 2`. -/
private def H (e : V → V → Fin 3) (Z : Finset V) (ε : V → Bool) : ℤ :=
  ∑ x ∈ Z, ∑ y ∈ Z, ((if ε x = ε y then 2 * g (e x y) else 0) + 2 * s (e x y) - 1)

/-- The indicator of the vertices that are cut in this step. -/
private def m (c : Option Bool) : ℤ := if c = none then 0 else 1

/-- Cut the vertices with `a x = some c` by `c`, and the others by `ε` or by its opposite. -/
private lemma step {Z : Finset V} (a : V → Option Bool)
    (ha : ∀ x y, a x = a y → a x ≠ none → e x y = 0)
    (hP : ∑ x ∈ Z, ∑ y ∈ Z, P (m (a x)) (m (a y)) (e x y) ≤ 0)
    (ih : ∃ ε, H e {x ∈ Z | a x = none} ε ≤ 0) : ∃ ε, H e Z ε ≤ 0 := by
  obtain ⟨ε, h1⟩ := ih
  let η (b : Bool) (x : V) : Bool := (a x).getD (b ^^ ε x)
  have h : H e Z (η true) + H e Z (η false) = 2 * H e {x ∈ Z | a x = none} ε +
      2 * ∑ x ∈ Z, ∑ y ∈ Z, P (m (a x)) (m (a y)) (e x y) := by
    have h0 (F : V → V → ℤ) : ∑ x ∈ Z with a x = none, ∑ y ∈ Z with a y = none, F x y =
        ∑ x ∈ Z, ∑ y ∈ Z, if a x = none ∧ a y = none then F x y else 0 := by
      simp only [sum_filter, ite_and, sum_ite_irrel, sum_const_zero]
    simp only [H, h0, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ ?_
    rcases hx : a x with _ | _ | _ <;> rcases hy : a y with _ | _ | _ <;>
      simp [η, P, m, hx, hy] <;> grind [g]
  by_contra! h'
  linarith [h' (η true), h' (η false)]

/-- Norin and Sun: there is a cut such that `A` and the edges inside the parts are few. -/
private lemma cut (symm : ∀ x y, e x y = e y x) (tri : ∀ x y z, e x y = 2 → e x z = 2 → e y z = 0)
    (irr : ∀ x, e x x = 0) (Z : Finset V) : ∃ ε, H e Z ε ≤ 0 := by
  classical
  induction Z using Finset.strongInduction with | H Z ih =>
  have small {a : V → Option Bool} {x : V} (hx : x ∈ Z) (h : a x ≠ none) :=
    ih {x ∈ Z | a x = none} (by grind)
  by_cases hZ : ∃ p ∈ Z ×ˢ Z, e p.1 p.2 = 2
  · obtain ⟨⟨u, v⟩, hp, h⟩ : ∃ p ∈ (Z ×ˢ Z).filter fun p ↦ e p.1 p.2 = 2, ∑ x ∈ Z, ∑ y ∈ Z,
        P (s (e p.1 x) + s (e p.2 x)) (s (e p.1 y) + s (e p.2 y)) (e x y) ≤ 0 := by
      refine exists_le_of_sum_le (by simpa [Finset.Nonempty] using hZ) ?_
      rw [sum_const_zero, sum_filter, sum_product]
      refine le_trans (sum_le_sum fun u _ ↦ sum_le_sum fun v _ ↦ ?_) (heart symm tri Z)
      have sq (F : V → ℤ) : 0 ≤ ∑ w ∈ Z, F w * ∑ x ∈ Z, F x := by
        simpa only [← sum_mul] using mul_self_nonneg _
      have h1 := sq fun w ↦ s (e u w) * (1 - g (e v w)) - s (e v w) * (1 - g (e u w))
      simp only [f, sum_add_distrib, ← mul_sum]
      rw [show s (e u v) = if e u v = 2 then 1 else 0 from rfl]
      split_ifs <;> linarith [sq fun w ↦ s (e u w) - s (e v w)]
    obtain ⟨⟨hu, hv⟩, huv⟩ : (u ∈ Z ∧ v ∈ Z) ∧ e u v = 2 := by simpa using hp
    refine step (fun x ↦ if e u x = 2 then some true else if e v x = 2 then some false else none)
      (fun x y _ _ ↦ by grind) ?_ (small hv (by simp [huv]))
    convert h using 6 <;> grind [s, m]
  · obtain rfl | ⟨x, hx⟩ := Z.eq_empty_or_nonempty
    · exact ⟨fun _ ↦ true, by simp [H]⟩
    refine step (fun y ↦ if y = x then some true else none) (by grind)
      (sum_nonpos fun y hy ↦ sum_nonpos fun z hz ↦ ?_) (small hx (by simp))
    have : e y z ≠ 2 := fun h ↦ hZ ⟨(y, z), by simp [hy, hz], h⟩
    grind [P, g, s, m]

variable {n : ℕ} {G : SimpleGraph (Fin n)} {A : Finset (Sym2 (Fin n))}

/-- Counting the edges of a set `E` by their ends. -/
private lemma count {E : Finset (Sym2 (Fin n))} (hE : ∀ x, s(x, x) ∉ E) :
    ∑ x, ∑ y, (if s(x, y) ∈ E then (1 : ℤ) else 0) = 2 * #E := by
  classical
  let K := SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin n)))
  have hK (x y) : K.Adj x y ↔ s(x, y) ∈ E := by grind [SimpleGraph.fromEdgeSet_adj]
  have h [Fintype K.edgeSet] : K.edgeFinset = E := Finset.ext (Sym2.ind fun x y ↦ by simp [hK])
  have := congrArg (Nat.cast : ℕ → ℤ) K.sum_degrees_eq_twice_card_edges
  simpa [← K.card_neighborFinset_eq_degree, K.neighborFinset_eq_filter, hK, h] using this

open scoped Classical in
/-- Norin and Sun: `α₁ + τ_B ≤ n ^ 2 / 4`. Here `A` has at most one edge of each triangle, and the
other set consists of the edges inside the two parts of the cut `ε`. -/
private theorem norin_sun (hA : A ⊆ G.edgeFinset) (h : ∀ x y z, G.Adj x y → G.Adj y z → G.Adj x z →
    #({s(x, y), s(y, z), s(x, z)} ∩ A) ≤ 1) :
    ∃ ε : Fin n → Bool, 4 * (#A + #{p ∈ G.edgeFinset | (p.map ε).IsDiag}) ≤ n ^ 2 := by
  have hA' {x y} (hx : s(x, y) ∈ A) : G.Adj x y := by simpa using hA hx
  obtain ⟨ε, h1⟩ := cut (e := fun x y ↦ if s(x, y) ∈ A then 2 else if G.Adj x y then 1 else 0)
    (fun x y ↦ by simp only [Sym2.eq_swap, G.adj_comm]) (fun x y z hx hy ↦ by
      have hx : s(x, y) ∈ A := by grind
      have hy : s(x, z) ∈ A := by grind
      have := fun hz ↦ card_le_one.1 (h x y z (hA' hx) hz (hA' hy)) s(x, y) (by simp [hx]) s(x, z)
        (by simp [hy])
      grind [G.ne_of_adj])
    (fun x ↦ by simpa using fun hx ↦ (hA' hx).ne rfl) univ
  let T := {p ∈ G.edgeFinset | (p.map ε).IsDiag}
  have hT (x y) : s(x, y) ∈ T ↔ G.Adj x y ∧ ε x = ε y := by simp [T]
  have h2 : ∑ x, ∑ y, (2 * (if s(x, y) ∈ T then 1 else 0) + 2 * (if s(x, y) ∈ A then 1 else 0) - 1)
      ≤ (0 : ℤ) := by
    refine (sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ ?_).trans_le h1
    grind [s, g]
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, count (E := T) (by simp [hT]),
    count fun x hx ↦ (hA' hx).ne rfl, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
  exact ⟨ε, by zify; linarith⟩

/--
No refereed proof is published: the proof is Norin and Sun's preprint, which has been formalized
in Lean (plby/lean-proofs, `Erdos621.lean`). Norin and Sun show `α₁(G) + τ_B(G) ≤ |V(G)|²/4`,
where `τ_B(G)` is the least number of edges whose removal makes `G` bipartite; removing those
edges destroys every triangle, so `τ₁(G) ≤ τ_B(G)`. Puleo's paper restates the result as its
Theorem 1.1, with credit to the preprint. erdosproblems.com/621 lists the problem as proved
(Lean). Source: T. F. Bloom, Erdős Problems, Problem #621, https://www.erdosproblems.com/621
(status PROVED (LEAN)); proof: S. Norin and Y. R. Sun, Triangle-independent sets vs. cuts,
unpublished preprint, arXiv:1602.04370 (2016), https://arxiv.org/abs/1602.04370; restated in
G. J. Puleo, Graphs with α₁ and τ₁ both large, Graphs Combin. 34 (2018), 639-645, Theorem 1.1,
https://doi.org/10.1007/s00373-018-1902-z; formal proof: plby/lean-proofs at commit
8822f7ddef30fadbd92e1c6ab4ed897af356af5e, src/latest/ErdosProblems/Erdos621.lean, line 1779
(`erdos_621`).
-/
theorem triangleIndependentPlusTransversal_holds : triangleIndependentPlusTransversal := by
  classical
  intro n G
  obtain ⟨A, hA, h1, h2⟩ := Nat.sSup_mem (s := {k | ∃ A ⊆ G.edgeSet, A.ncard = k ∧
    ∀ x y z, G.Adj x y → G.Adj y z → G.Adj x z →
      (({s(x, y), s(y, z), s(x, z)} : Set (Sym2 (Fin n))) ∩ A).ncard ≤ 1}) ⟨0, ∅, by simp⟩
    ⟨G.edgeSet.ncard, by rintro _ ⟨A, hA, rfl, -⟩; exact Set.ncard_le_ncard hA⟩
  obtain ⟨ε, h3⟩ := norin_sun (G := G) (A := A.toFinset) (by simpa using hA)
    fun x y z hx hy hz ↦ by simpa [← Set.ncard_coe_finset] using h2 x y z hx hy hz
  -- The edges inside the two parts of the cut meet every triangle.
  have h4 : triangleTransversalNumber G ≤ #{p ∈ G.edgeFinset | (p.map ε).IsDiag} := by
    refine Nat.sInf_le ⟨_, fun p hp ↦ ?_, Set.ncard_coe_finset _, fun x y z hx hy hz ↦ ?_⟩
    · simpa using (mem_filter.1 hp).1
    · obtain h | h | h :=
        (by decide : ∀ a b c : Bool, a = b ∨ b = c ∨ a = c) (ε x) (ε y) (ε z) <;> simp [*]
  rw [← Set.ncard_eq_toFinset_card'] at h3
  rw [triangleIndependenceNumber, ← h1]
  omega

end MathlibExt.GraphTheory.TriangleIndependentPlusTransversalErdosProblem621Wanted
