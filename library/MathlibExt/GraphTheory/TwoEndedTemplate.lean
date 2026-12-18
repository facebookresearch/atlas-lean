/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Ends.Defs
public import MathlibExt.Combinatorics.Digraph.HighlyArcTransitive
import Mathlib.Data.Fin.VecNotation
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.Int.Interval

/-!
# Two-ended highly arc-transitive digraphs with noncomplete tiles

Construction 2 of DeVos, Mohar and Šámal uses a bipartite template independently at each
boundary between consecutive levels. Its two coordinates track the left and right parts of the
template. A sequence of template symmetries therefore acts independently on successive arcs.
For finite nonempty parts without isolates, removing a sufficiently wide band leaves a positive
and a negative tail. These tails give precisely the two compatible sections defining the ends.

Source: M. DeVos, B. Mohar and R. Šámal, *Highly arc-transitive digraphs – structure and
counterexamples*, [arXiv:1110.2945v2, §3, pp. 6–9](https://arxiv.org/pdf/1110.2945v2#page=6).
The two-ends argument (the positive and negative tails giving the two ends) is proved here.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.DigraphTemplate

open MathlibExt.GraphTheory.UniversalHighlyArcTransitiveOpenGardenProblem677Wanted

variable {A B : Type}

/-- **Integer-layer digraph of a bipartite template.** A vertex has the form $(i,a,b)$, where
$i$ is an integer and $a,b$ belong to the left and right parts. There is an arc to $(j,c,d)$
exactly when $j=i+1$ and $a$ is joined to $d$ in the template.

Source: DeVos, Mohar and Šámal, *Highly arc-transitive digraphs – structure and counterexamples*,
[arXiv:1110.2945v2, Construction 2, p. 7](https://arxiv.org/pdf/1110.2945v2#page=7). -/
def layerDigraph (R : A → B → Prop) : Digraph (ℤ × A × B) :=
  ⟨fun u v ↦ v.1 = u.1 + 1 ∧ R u.2.1 v.2.2⟩

variable (R : A → B → Prop)

-- The permutation at the boundary k acts on left coordinates at k and right coordinates at k+1.
private def changeCoords (d : ℤ) (l : ℤ → Equiv.Perm A) (r : ℤ → Equiv.Perm B) :
    Equiv.Perm (ℤ × A × B) where
  toFun v := (v.1 + d, l v.1 v.2.1, r (v.1 - 1) v.2.2)
  invFun v := (v.1 - d, (l (v.1 - d)).symm v.2.1, (r (v.1 - d - 1)).symm v.2.2)
  left_inv := by rintro ⟨i, a, b⟩; simp
  right_inv := by rintro ⟨i, a, b⟩; simp

private theorem changeCoords_aut (d : ℤ) (l : ℤ → Equiv.Perm A) (r : ℤ → Equiv.Perm B)
    (h : ∀ k a b, R (l k a) (r k b) ↔ R a b) :
    IsAutomorphism (layerDigraph R) (changeCoords d l r) := by
  rintro ⟨i, a, b⟩ ⟨j, c, e⟩
  change (j + d = i + d + 1 ∧ R (l i a) (r (j - 1) e)) ↔ j = i + 1 ∧ R a e
  by_cases eq : j = i + 1
  · subst j; simp [add_right_comm, h]
  · have hn : j + d ≠ i + d + 1 := by omega
    simp [eq, hn]

private theorem arc_height {s : ℕ} {x : ℕ → ℤ × A × B} (hx : IsSArc (layerDigraph R) s x)
    {i : ℕ} (hi : i ≤ s) : (x i).1 = (x 0).1 + i := by
  induction i with
  | zero => simp
  | succ i ih => rw [(hx.1 i (by omega)).1, ih (by omega)]; omega

private noncomputable def boundaryEdge (outgoing : ∀ a, ∃ b, R a b) (incoming : ∀ b, ∃ a, R a b)
    {s : ℕ} (x : ℕ → ℤ × A × B) (hx : IsSArc (layerDigraph R) s x) (k : ℤ) :
    {p : A × B // R p.1 p.2} :=
  if k < 0 then ⟨((incoming (x 0).2.2).choose, (x 0).2.2), (incoming _).choose_spec⟩
  else if j : k.toNat < s then ⟨((x k.toNat).2.1, (x (k.toNat + 1)).2.2), (hx.1 _ j).2⟩
  else ⟨((x k.toNat).2.1, (outgoing (x k.toNat).2.1).choose), (outgoing _).choose_spec⟩

private theorem boundary_left (outgoing : ∀ a, ∃ b, R a b) (incoming : ∀ b, ∃ a, R a b)
    {s : ℕ} (x : ℕ → ℤ × A × B) (hx : IsSArc (layerDigraph R) s x) (i : ℕ) :
    (boundaryEdge R outgoing incoming x hx i).1.1 = (x i).2.1 := by
  simp only [boundaryEdge, Int.natCast_nonneg, not_lt.mpr, ite_false, Int.toNat_natCast]
  split <;> rfl

private theorem boundary_right (outgoing : ∀ a, ∃ b, R a b) (incoming : ∀ b, ∃ a, R a b)
    {s : ℕ} (x : ℕ → ℤ × A × B) (hx : IsSArc (layerDigraph R) s x) {i : ℕ} (hi : i ≤ s) :
    (boundaryEdge R outgoing incoming x hx ((i : ℤ) - 1)).1.2 = (x i).2.2 := by
  cases i with
  | zero => rfl
  | succ i =>
    have eq : ((i + 1 : ℕ) : ℤ) - 1 = i := by omega
    rw [eq]; simp [boundaryEdge, show ¬ (i : ℤ) < 0 by omega, show i < s by omega]

/-- **High arc transitivity of the two-layer template construction.** Suppose each template
vertex belongs to an arc and part-preserving template automorphisms act transitively on arcs.
Then any two directed $s$-arcs in the integer-layer digraph can be matched pointwise by a
digraph automorphism, for every $s\ge 0$, including the one-vertex arcs.

Source: DeVos, Mohar and Šámal, *Highly arc-transitive digraphs – structure and counterexamples*,
[arXiv:1110.2945v2, Construction 2 and Theorem 3.2, pp. 7–9](https://arxiv.org/pdf/1110.2945v2#page=7),
for the two-part case. -/
theorem layerDigraph_highlyArcTransitive (outgoing : ∀ a, ∃ b, R a b)
    (incoming : ∀ b, ∃ a, R a b)
    (trans : ∀ a b c d, R a b → R c d → ∃ (p : Equiv.Perm A) (q : Equiv.Perm B),
      (∀ x y, R (p x) (q y) ↔ R x y) ∧ p a = c ∧ q b = d) :
    IsHighlyArcTransitive (layerDigraph R) := by
  intro s x y hx hy
  let X := boundaryEdge R outgoing incoming x hx
  let Y := boundaryEdge R outgoing incoming y hy
  choose l r compat left right using fun k : ℤ ↦
    trans (X k).1.1 (X k).1.2 (Y k).1.1 (Y k).1.2 (X k).2 (Y k).2
  let L := fun j ↦ l (j - (x 0).1)
  let P := fun j ↦ r (j - (x 0).1)
  let d := (y 0).1 - (x 0).1
  refine ⟨changeCoords d L P, changeCoords_aut R d L P (fun j ↦ compat _), ?_⟩
  intro i hi
  apply Prod.ext
  · change (x i).1 + ((y 0).1 - (x 0).1) = (y i).1
    rw [arc_height R hx hi, arc_height R hy hi]; omega
  · apply Prod.ext
    · change l ((x i).1 - (x 0).1) (x i).2.1 = (y i).2.1
      rw [arc_height R hx hi, add_sub_cancel_left]
      simpa only [X, Y, boundary_left] using left (i : ℤ)
    · change r ((x i).1 - 1 - (x 0).1) (x i).2.2 = (y i).2.2
      have eq : (x i).1 - 1 - (x 0).1 = (i : ℤ) - 1 := by rw [arc_height R hx hi]; omega
      rw [eq]
      simpa only [X, Y, boundary_right R outgoing incoming _ _ hi] using right ((i : ℤ) - 1)

/-! ## Components outside finite sets -/

open SimpleGraph

private abbrev underlying := SimpleGraph.fromRel (layerDigraph R).Adj
private abbrev axis (a : A) (b : B) (z : ℤ) : ℤ × A × B := (z, a, b)

private theorem undirected_step {u v : ℤ × A × B} (h : (layerDigraph R).Adj u v) :
    (underlying R).Adj u v := by
  apply (SimpleGraph.fromRel_adj _ _ _).mpr
  refine ⟨?_, Or.inl h⟩; intro e; have h₁ := h.1; rw [e] at h₁; omega

private theorem axis_between {a : A} {b : B} (hab : R a b) (K : Set (ℤ × A × B))
    {z t : ℤ} (le : z ≤ t) (clear : ∀ j, z ≤ j → j ≤ t → axis a b j ∉ K) :
    (underlying R).componentComplMk (clear z le_rfl le) =
      (underlying R).componentComplMk (clear t le le_rfl) := by
  have progress (n : ℕ) (hn : z + n ≤ t) : (underlying R).componentComplMk (clear z le_rfl le) =
      (underlying R).componentComplMk (clear (z + n) (by omega) hn) := by
    induction n with
    | zero => simp
    | succ n ih =>
      apply (ih (by omega)).trans
      apply SimpleGraph.componentComplMk_eq_of_adj
      exact undirected_step R ⟨by dsimp; omega, hab⟩
  obtain ⟨n, hn⟩ := Int.le.dest le
  subst t; exact progress n le_rfl

private theorem two_steps (outgoing : ∀ a, ∃ b, R a b) (incoming : ∀ b, ∃ a, R a b)
    (K : Set (ℤ × A × B)) (u v : ℤ × A × B) (h : v.1 = u.1 + 2)
    (hu : u ∉ K) (hv : v ∉ K) (clear : ∀ w : ℤ × A × B, w.1 = u.1 + 1 → w ∉ K) :
    (underlying R).componentComplMk hu = (underlying R).componentComplMk hv := by
  obtain ⟨d, hd⟩ := outgoing u.2.1; obtain ⟨c, hc⟩ := incoming v.2.2
  let w : ℤ × A × B := (u.1 + 1, c, d)
  have hw := clear w rfl
  exact ((underlying R).componentComplMk_eq_of_adj hu hw (undirected_step R ⟨rfl, hd⟩)).trans
    ((underlying R).componentComplMk_eq_of_adj hw hv (undirected_step R ⟨by dsimp [w]; omega, hc⟩))

private theorem high_component (outgoing : ∀ a, ∃ b, R a b) (incoming : ∀ b, ∃ a, R a b)
    {a : A} {b : B} (hab : R a b) (K : Set (ℤ × A × B)) (t : ℤ)
    (clear : ∀ w : ℤ × A × B, t ≤ w.1 → w ∉ K) (v : ℤ × A × B) (hv : t ≤ v.1) :
    (underlying R).componentComplMk (clear v hv) =
      (underlying R).componentComplMk (clear (axis a b t) le_rfl) := by
  let w := axis a b (v.1 + 2)
  have far : t ≤ w.1 := by dsimp [w]; omega
  apply (two_steps R outgoing incoming K v w rfl (clear v hv) (clear w far)
    (fun u hu ↦ clear u (by omega))).trans
  exact (axis_between R hab K far (fun z hz _ ↦ clear _ hz)).symm

private theorem low_component (outgoing : ∀ a, ∃ b, R a b) (incoming : ∀ b, ∃ a, R a b)
    {a : A} {b : B} (hab : R a b) (K : Set (ℤ × A × B)) (t : ℤ)
    (clear : ∀ w : ℤ × A × B, w.1 ≤ t → w ∉ K) (v : ℤ × A × B) (hv : v.1 ≤ t) :
    (underlying R).componentComplMk (clear v hv) =
      (underlying R).componentComplMk (clear (axis a b t) le_rfl) := by
  let w := axis a b (v.1 - 2)
  have far : w.1 ≤ t := by dsimp [w]; omega
  apply (two_steps R outgoing incoming K w v (by dsimp [w]; omega) (clear w far) (clear v hv)
    (fun u hu ↦ clear u (by dsimp [w] at hu; omega))).symm.trans
  exact axis_between R hab K far (fun z _ hz ↦ clear _ hz)

private theorem connected_lift [Nonempty A] (outgoing : ∀ a, ∃ b, R a b)
    (incoming : ∀ b, ∃ a, R a b) : (underlying R).Connected := by
  obtain ⟨a⟩ := ‹Nonempty A›; obtain ⟨b, hab⟩ := outgoing a
  let _ : Nonempty (ℤ × A × B) := ⟨axis a b 0⟩
  constructor; intro u v
  let K : Set (ℤ × A × B) := ∅
  let t := min u.1 v.1
  have clear : ∀ w : ℤ × A × B, t ≤ w.1 → w ∉ K := fun _ _ ↦ Set.notMem_empty _
  have eq := (high_component R outgoing incoming hab K t clear u (min_le_left ..)).trans
    (high_component R outgoing incoming hab K t clear v (min_le_right ..)).symm
  exact (SimpleGraph.ConnectedComponent.eq.mp eq).map
    (SimpleGraph.Embedding.induce (G := underlying R) Kᶜ).toHom

private def radius (K : Finset (ℤ × A × B)) : ℕ := K.sup fun w ↦ w.1.natAbs

private theorem bounded {K : Finset (ℤ × A × B)} {w : ℤ × A × B} (h : w ∈ K) :
    -(radius K : ℤ) ≤ w.1 ∧ w.1 ≤ radius K := by
  have le : w.1.natAbs ≤ radius K := Finset.le_sup (f := fun (w : ℤ × A × B) ↦ w.1.natAbs) h
  have lt : (w.1.natAbs : ℤ) ≤ radius K := by exact_mod_cast le
  have pos := (Int.le_natAbs (a := w.1)).trans lt
  have neg := Int.le_natAbs (a := -w.1)
  rw [Int.natAbs_neg] at neg; omega

private theorem above_clear (K : Finset (ℤ × A × B)) (w : ℤ × A × B)
    (h : (radius K : ℤ) + 1 ≤ w.1) : w ∉ (K : Set (ℤ × A × B)) := by
  intro hw; have := (bounded hw).2; omega

private theorem below_clear (K : Finset (ℤ × A × B)) (w : ℤ × A × B)
    (h : w.1 ≤ -(radius K : ℤ) - 1) : w ∉ (K : Set (ℤ × A × B)) := by
  intro hw; have := (bounded hw).1; omega

private def tailComponent (a : A) (b : B) (d : Bool) (K : Finset (ℤ × A × B)) :
    (underlying R).ComponentCompl K :=
  if d then (underlying R).componentComplMk
    (above_clear K (axis a b ((radius K : ℤ) + 1)) le_rfl)
  else (underlying R).componentComplMk
    (below_clear K (axis a b (-(radius K : ℤ) - 1)) le_rfl)

private theorem tail_hom {a : A} {b : B} (hab : R a b) (d : Bool) {K L : Finset (ℤ × A × B)}
    (incl : K ⊆ L) : (tailComponent R a b d L).hom (by exact incl : (K : Set _) ⊆ L) =
      tailComponent R a b d K := by
  have mono : radius K ≤ radius L := Finset.sup_mono incl
  cases d with
  | false =>
    simp only [tailComponent, Bool.false_eq_true, ite_false]
    exact axis_between R hab _ (by omega) (fun j _ hj ↦ below_clear K _ hj)
  | true =>
    simp only [tailComponent, ite_true]
    exact (axis_between R hab _ (by omega) (fun j hj _ ↦ above_clear K _ hj)).symm

private def tailEnd {a : A} {b : B} (hab : R a b) (d : Bool) : (underlying R).end :=
  ⟨fun K ↦ tailComponent R a b d K.unop, fun h ↦ tail_hom R hab d (CategoryTheory.le_of_op_hom h)⟩

section Bands

variable [Fintype A] [Fintype B]

private def band (r : ℕ) : Finset (ℤ × A × B) :=
  (Finset.Icc (-(r : ℤ)) (r : ℤ)) ×ˢ (Finset.univ : Finset (A × B))

private theorem mem_band {v : ℤ × A × B} {r : ℕ} : v ∈ band (A := A) (B := B) r ↔
    -(r : ℤ) ≤ v.1 ∧ v.1 ≤ r := by simp [band]

private theorem not_in_zero {v : ℤ × A × B}
    (h : v ∉ (↑(band (A := A) (B := B) 0) : Set (ℤ × A × B))) :
    v.1 ≠ 0 := by intro e; exact h (mem_band.mpr (by simp [e]))

-- After removing the zero layer, every surviving edge has its two ends on the same side.
private def positiveSide : (underlying R).ComponentCompl (band (A := A) (B := B) 0) → Bool :=
  ComponentCompl.lift (fun {v} _ ↦ decide (0 < v.1)) (by
    intro v w hv hw e
    have hv' := not_in_zero hv; have hw' := not_in_zero hw
    rcases (SimpleGraph.fromRel_adj _ _ _).mp e with ⟨_, edge | edge⟩
    · have step := edge.1; exact decide_eq_decide.mpr (by omega)
    · have step := edge.1; exact decide_eq_decide.mpr (by omega))

private theorem tail_side {a : A} {b : B} (hab : R a b) (d : Bool) :
    positiveSide R ((tailEnd R hab d).1 (Opposite.op (band 0))) = d := by
  cases d with
  | false =>
    change decide (0 < -(radius (band (A := A) (B := B) 0) : ℤ) - 1) = false
    simp only [decide_eq_false_iff_not]; omega
  | true =>
    change decide (0 < (radius (band (A := A) (B := B) 0) : ℤ) + 1) = true
    apply decide_eq_true; omega

-- Test an end on a band containing both K and the zero layer. Its representative there
-- determines a single direction, and compatibility carries that choice back to both cuts.
private theorem section_value (outgoing : ∀ a, ∃ b, R a b) (incoming : ∀ b, ∃ a, R a b)
    {a : A} {b : B} (hab : R a b) (e : (underlying R).end) (K : Finset (ℤ × A × B)) :
    e.1 (Opposite.op K) = tailComponent R a b (positiveSide R (e.1 (Opposite.op (band 0)))) K := by
  let C := band (A := A) (B := B) (radius K)
  have sub : K ⊆ C := fun _ h ↦ mem_band.mpr (bounded h)
  have sub₀ : band 0 ⊆ C := by
    intro v h; obtain ⟨h₁, h₂⟩ := mem_band.mp h; exact mem_band.mpr ⟨by omega, by omega⟩
  obtain ⟨v, out, rep⟩ := (e.1 (Opposite.op C)).exists_eq_mk
  have image {T : Finset (ℤ × A × B)} (h : T ⊆ C) : e.1 (Opposite.op T) =
      (underlying R).componentComplMk (Set.notMem_subset (show (T : Set _) ⊆ C from h) out) :=
    (underlying R).end_hom_mk_of_mk e.2 (CategoryTheory.opHomOfLE h) out rep.symm
  have sign : positiveSide R (e.1 (Opposite.op (band 0))) = decide (0 < v.1) := by
    rw [image sub₀]; rfl
  rw [image sub, sign]
  have sides : ¬ (-(radius K : ℤ) ≤ v.1 ∧ v.1 ≤ radius K) := fun mem ↦ out (mem_band.mpr mem)
  by_cases pos : 0 < v.1
  · simp only [decide_eq_true pos, tailComponent, ite_true]
    exact high_component R outgoing incoming hab K _ (above_clear K) v (by omega)
  · simp only [decide_eq_false pos, tailComponent, Bool.false_eq_true, ite_false]
    exact low_component R outgoing incoming hab K _ (below_clear K) v (by omega)

end Bands

/-- **Connectedness and the two ends of the integer-layer digraph.** For a finite bipartite
template with a nonempty left part and no isolated vertices on either side, the underlying
undirected graph is connected and has exactly two ends. Template connectivity and arc
transitivity are not required here.

Source: DeVos, Mohar and Šámal, *Highly arc-transitive digraphs – structure and counterexamples*,
[arXiv:1110.2945v2, §3, Construction 2 and Theorem 3.2, pp. 6–8](https://arxiv.org/pdf/1110.2945v2#page=7),
for the lift and its connectedness under the arc-transitivity hypothesis of Theorem 3.2.
The classification of ends and connectedness without template transitivity are proved here. -/
theorem layerDigraph_connected_two_ends [Finite A] [Finite B] [Nonempty A]
    (outgoing : ∀ a, ∃ b, R a b)
    (incoming : ∀ b, ∃ a, R a b) : (SimpleGraph.fromRel (layerDigraph R).Adj).Connected ∧
      (SimpleGraph.fromRel (layerDigraph R).Adj).end.ncard = 2 := by
  let _ := Fintype.ofFinite A
  let _ := Fintype.ofFinite B
  obtain ⟨a⟩ := ‹Nonempty A›; obtain ⟨b, hab⟩ := outgoing a
  let _ : Nonempty A := ⟨a⟩
  refine ⟨connected_lift R outgoing incoming, ?_⟩
  let equiv : (underlying R).end ≃ Bool :=
    { toFun := fun e ↦ positiveSide R (e.1 (Opposite.op (band 0)))
      invFun := tailEnd R hab
      right_inv := tail_side R hab
      left_inv := by
        intro e; apply Subtype.ext; funext K
        exact (section_value R outgoing incoming hab e K.unop).symm }
  exact (Nat.card_congr equiv).trans (by simp)

/-- **Three corners in a tile force the fourth exactly when they do in the template.**
Fix a level $i$. For two vertices in level $i$ and two in level $i+1$, the implication
from three cross-arcs to the fourth holds for all choices exactly when the same implication
holds for all choices of two left and two right template vertices.

Source: DeVos, Mohar and Šámal, *Highly arc-transitive digraphs – structure and counterexamples*,
[arXiv:1110.2945v2, Construction 2, p. 7](https://arxiv.org/pdf/1110.2945v2#page=7), for the
description of a tile by duplicating vertices and replacing each template arc by all cross-arcs.
The equivalent four-entry criterion is stated explicitly here. -/
theorem layerDigraph_tile_iff (z : ℤ) :
    (∀ u u' v v' : A × B, (layerDigraph R).Adj (z, u) (z + 1, v) →
      (layerDigraph R).Adj (z, u') (z + 1, v) → (layerDigraph R).Adj (z, u) (z + 1, v') →
      (layerDigraph R).Adj (z, u') (z + 1, v')) ↔
    ∀ a a' b b', R a b → R a' b → R a b' → R a' b' := by
  constructor
  · intro tiles a c b d ab cb ad
    exact (tiles (a, b) (c, b) (a, b) (a, d) ⟨rfl, ab⟩ ⟨rfl, cb⟩ ⟨rfl, ad⟩).2
  · intro template u u' v v' h₁ h₂ h₃
    exact ⟨rfl, template _ _ _ _ h₁.2 h₂.2 h₃.2⟩

private theorem ne_trans {q : ℕ} (a b c d : Fin q) (ab : a ≠ b) (cd : c ≠ d) :
    ∃ (p : Equiv.Perm (Fin q)) (r : Equiv.Perm (Fin q)),
      (∀ x y, p x ≠ r y ↔ x ≠ y) ∧ p a = c ∧ r b = d := by
  obtain ⟨p, hp⟩ := Equiv.Perm.exists_extending_pair _ _
    (Matrix.injective_pair_iff_ne.mpr ab) (Matrix.injective_pair_iff_ne.mpr cd)
  exact ⟨p, p, fun _ _ ↦ p.injective.ne_iff, hp 0, hp 1⟩

private theorem level_fiber (q : ℕ) (i : ℤ) :
    let F := {v : ℤ × Fin q × Fin q | v.1 = i}
    F.Finite ∧ F.ncard = q ^ 2 := by
  intro F
  have eq : F = {i} ×ˢ (Set.univ : Set (Fin q × Fin q)) := by ext v; simp [F]
  rw [eq]; exact ⟨(Set.finite_singleton i).prod Set.finite_univ, by simp [Set.ncard_prod, sq]⟩

private theorem ne_rectangle (q : ℕ) (hq : 2 ≤ q) :
    (∀ a c b d : Fin q, a ≠ b → c ≠ b → a ≠ d → c ≠ d) ↔ q = 2 := by
  constructor
  · intro rule; by_contra! no
    let a : Fin q := ⟨0, by omega⟩; let c : Fin q := ⟨1, by omega⟩; let b : Fin q := ⟨2, by omega⟩
    exact rule a c b c (by simp [a, b]) (by simp [c, b]) (by simp [a, c]) rfl
  · rintro rfl; decide

/-- **Two-ended crown-template digraphs and the sharp tile-size distinction.**
For $q\ge2$, take the template $K_{q,q}$ with a perfect matching removed. Its integer-layer
digraph is connected and highly arc-transitive, has exactly two ends, and has $q^2$ vertices
per level. In any tile three cross-arcs always force the fourth precisely for $q=2$;
for $q\ge3$ there is an incomplete rectangle in every tile.

Source: DeVos, Mohar and Šámal, *Highly arc-transitive digraphs – structure and counterexamples*,
[arXiv:1110.2945v2, Construction 2 and Theorem 3.2, p. 7](https://arxiv.org/pdf/1110.2945v2#page=7),
for the lift and the explicit $q=3$ counterexample. Its nine vertices per level come from
their coordinates. The $q^2$ count and the sharp $q=2$ cutoff across the family are derived here. -/
theorem crown_layer_properties (q : ℕ) (hq : 2 ≤ q) :
    let D := layerDigraph (fun a b : Fin q ↦ a ≠ b)
    (SimpleGraph.fromRel D.Adj).Connected ∧ (SimpleGraph.fromRel D.Adj).end.ncard = 2 ∧
    IsHighlyArcTransitive D ∧ ∀ z : ℤ,
      {v : ℤ × Fin q × Fin q | v.1 = z}.Finite ∧ {v : ℤ × Fin q × Fin q | v.1 = z}.ncard = q ^ 2 ∧
      ((∀ u u' v v' : Fin q × Fin q, D.Adj (z, u) (z + 1, v) → D.Adj (z, u') (z + 1, v) →
        D.Adj (z, u) (z + 1, v') → D.Adj (z, u') (z + 1, v')) ↔ q = 2) := by
  let _ : Nontrivial (Fin q) := Fin.nontrivial_iff_two_le.mpr hq
  have out (a : Fin q) : ∃ b, a ≠ b := by obtain ⟨b, hb⟩ := exists_ne a; exact ⟨b, hb.symm⟩
  obtain ⟨connected, ends⟩ := layerDigraph_connected_two_ends (· ≠ ·) out (fun b ↦ exists_ne b)
  refine ⟨connected, ends, ?_, ?_⟩
  · exact layerDigraph_highlyArcTransitive _ out (fun b ↦ exists_ne b) ne_trans
  intro z
  exact ⟨(level_fiber q z).1, (level_fiber q z).2,
    (layerDigraph_tile_iff _ z).trans (ne_rectangle q hq)⟩

/-- **Integer level maps on a connected digraph differ by a translation.** If $f$ and $g$
each increase by one along every arc, then $g(v)=f(v)+c$ at every vertex for one integer
$c$. This statement concerns the level maps themselves, not arbitrary block systems.

Source: DeVos, Mohar and Šámal, *Highly arc-transitive digraphs – structure and counterexamples*,
[arXiv:1110.2945v2, §4, Proposition 4.1 and preceding paragraph, p. 10](https://arxiv.org/pdf/1110.2945v2#page=10),
for indexing the blocks of an integer system. Proposition 4.1 gives a unique such system
with finite blocks for a connected two-ended $2$-arc-transitive digraph. The translation
formula for unit-step maps with only connectedness assumed is derived here. -/
theorem level_maps_translate {W : Type*} (D : Digraph W)
    (hc : (SimpleGraph.fromRel D.Adj).Connected)
    (f g : W → ℤ) (hf : ∀ u v, D.Adj u v → f v = f u + 1)
    (hg : ∀ u v, D.Adj u v → g v = g u + 1) : ∃ c : ℤ, ∀ v, g v = f v + c := by
  have along {u v : W} (h : (SimpleGraph.fromRel D.Adj).Adj u v) : g u - f u = g v - f v := by
    rcases ((SimpleGraph.fromRel_adj _ _ _).mp h).2 with h | h
    · rw [hf _ _ h, hg _ _ h]; omega
    · rw [hf _ _ h, hg _ _ h]; omega
  obtain ⟨o⟩ := hc.nonempty
  refine ⟨g o - f o, ?_⟩; intro v
  have hr := (SimpleGraph.reachable_iff_reflTransGen o v).mp (hc.preconnected o v)
  have he : Relation.ReflTransGen Eq (g o - f o) (g v - f v) :=
    Relation.ReflTransGen.lift (fun x ↦ g x - f x) (p := Eq) (fun _ _ ↦ along) o v hr
  rw [Relation.reflTransGen_eq_self] at he
  omega

end MathlibExt.Combinatorics.DigraphTemplate

namespace MathlibExt.GraphTheory.TwoEndedHighlyArcTransitiveTilesOpenGardenProblem691Wanted

/-!
Source: Open Problem Garden, Highly arc transitive two ended digraphs (node 691; P. J. Cameron, C.
E. Praeger and N. C. Wormald),
http://www.openproblemgarden.org/op/highly_arc_transitive_two_ended_digraphs. UnsolvedMath record
UM-00003305 (`OPG-691`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

Digraphs, `s`-arcs and high arc transitivity are the source page's, from
`MathlibExt.Combinatorics.Digraph.HighlyArcTransitive`, imported; a digraph with a level map as
below has no 2-cycles, and on such digraphs these `s`-arcs are DeVos-Mohar-Šámal's directed walks
(Section 1). As on the source page the digraph is
connected (its underlying undirected graph is, and the page's tiles come from Dunwoody's theorem for
connected graphs) and has two ends (Mathlib's `SimpleGraph.end` of the underlying graph has two
elements). The page's system of imprimitivity `{X_i}` with every edge between consecutive blocks is
encoded by a level map `b : V → ℤ` with finite levels and every arc from level `i` to level `i + 1`;
DeVos–Mohar–Šámal, Proposition 4.1, gives a unique `ℤ`-system with finite blocks for a connected
two-ended 2-arc-transitive digraph. Separately, any two unit-step level maps on a connected
digraph differ by a translation. The tile at `i` is the
bipartite digraph of arcs from level `i` to level `i + 1`; it is a disjoint union of complete
bipartite graphs exactly when it has no induced path `u' → v ← u → v'`, i.e. when `u → v`, `u' → v`
and `u → v'` force `u' → v'`.
-/

open MathlibExt.GraphTheory.UniversalHighlyArcTransitiveOpenGardenProblem677Wanted

/-- **The Cameron–Praeger–Wormald conjecture on two-ended digraph tiles.** The conjecture
asserts that in a connected highly arc-transitive digraph with two ends, every tile is a
disjoint union of complete bipartite digraphs. Connectivity and ends refer to the underlying
undirected graph. For any integer level map with finite fibers that increases by one along
every arc, the tile condition says that $u\to v$, $u'\to v$ and $u\to v'$ force $u'\to v'$
when $u,u'$ lie in one level and $v,v'$ in the next.

Source: Cameron, Praeger and Wormald’s conjecture as stated in Open Problem Garden, problem 691,
[*Highly arc transitive two ended digraphs*](https://www.openproblemgarden.org/op/highly_arc_transitive_two_ended_digraphs). -/
def twoEndedTilesCompleteBipartite : Prop :=
  ∀ (V : Type) (D : Digraph V), (SimpleGraph.fromRel D.Adj).Connected →
    (SimpleGraph.fromRel D.Adj).end.ncard = 2 → IsHighlyArcTransitive D →
    ∀ b : V → ℤ, (∀ u v, D.Adj u v → b v = b u + 1) → (∀ i, {v | b v = i}.Finite) →
      ∀ (i : ℤ) (u u' v v' : V), b u = i → b u' = i → b v = i + 1 → b v' = i + 1 →
        D.Adj u v → D.Adj u' v → D.Adj u v' → D.Adj u' v'

/-- **Two-ended highly arc-transitive digraphs can have noncomplete tile components.**
There is a connected highly arc-transitive digraph with two ends whose tile is not a disjoint
union of complete bipartite digraphs. In the counterexample, each integer level has nine
vertices and two consecutive levels contain three corners of a rectangle but not the fourth.

Sources:
- Open Problem Garden, problem 691, [*Highly arc transitive two ended digraphs*](https://www.openproblemgarden.org/op/highly_arc_transitive_two_ended_digraphs),
  for the conjecture of Cameron, Praeger and Wormald in terms of tiles.
- DeVos, Mohar and Šámal, *Highly arc-transitive digraphs – structure and counterexamples*,
  [§3, Conjecture 3.1, Construction 2 and Theorem 3.2, pp. 6–9](https://arxiv.org/pdf/1110.2945v2#page=7).
  Construction 2 on p. 7 explicitly uses the alternately oriented six-cycle; nine vertices per
  level is the size of the product of its two three-element parts. -/
public theorem twoEndedTilesCompleteBipartite_refuted : ¬ twoEndedTilesCompleteBipartite := by
  let D := MathlibExt.Combinatorics.DigraphTemplate.layerDigraph (fun a b : Fin 3 ↦ a ≠ b)
  obtain ⟨conn, ends, trans, levels⟩ :=
    MathlibExt.Combinatorics.DigraphTemplate.crown_layer_properties 3 (by decide)
  intro hypothesis
  have all := hypothesis _ D conn ends trans Prod.fst (fun _ _ h ↦ h.1) (fun i ↦ (levels i).1)
  apply (by decide : (3 : ℕ) ≠ 2)
  apply (levels 0).2.2.mp
  intro u u' v v'
  exact all 0 (0, u) (0, u') (0 + 1, v) (0 + 1, v') rfl rfl rfl rfl

end MathlibExt.GraphTheory.TwoEndedHighlyArcTransitiveTilesOpenGardenProblem691Wanted
