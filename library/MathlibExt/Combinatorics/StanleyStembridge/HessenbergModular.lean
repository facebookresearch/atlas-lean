/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.StanleyStembridge.GraphPolynomial
public import MathlibExt.Combinatorics.StanleyStembridge.Hessenberg

/-!
# Chromatic modular relations for conjugate Hessenberg functions

Increasing one cut removes exactly one edge. In each modular triple the graph with both edges
removed has two interchangeable consecutive vertices. The weighted coloring identity therefore
identifies twice the middle polynomial with the sum of its neighbors.

## References

* [T. Hikita, *A proof of the Stanley–Stembridge conjecture*
  (§2, modular triples)][hikita2026stanleyStembridge].
* [A. Abreu and A. Nigro, *Chromatic symmetric functions from the modular law*
  (Definition 2.1)][abreuNigro2021modular].
-/

namespace StanleyStembridge.Hessenberg

open SimpleGraph

/-- The incomparability graph of the initial-segment order: `i < j` are adjacent if `i` is
not among the first `e.cut j` vertices. -/
@[expose] public def graph {n : ℕ} (e : Hessenberg n) : SimpleGraph (Fin n) where
  Adj i j := (i < j ∧ e.cut j ≤ i.val) ∨ (j < i ∧ e.cut i ≤ j.val)
  symm := ⟨fun _ _ => Or.symm⟩
  loopless := ⟨fun i h => by rcases h with h | h <;> exact h.1.false⟩

/-- The upper function is obtained from the lower function by raising the cut at `i` from
`t.val` to `t.val + 1`, keeping every other cut fixed. -/
@[expose] public def RaiseAt {n : ℕ} (lo hi : Hessenberg n) (i t : Fin n) : Prop :=
  lo.cut i = t.val ∧ hi.cut i = t.val + 1 ∧ ∀ k, k ≠ i → lo.cut k = hi.cut k

/-- Either kind of modular triple, with arguments in order of increasing cuts. In the first
case two adjacent input vertices change; in the second, one cut changes twice. -/
public inductive ModularTriple {n : ℕ} (lo mid hi : Hessenberg n) : Prop where
  /-- Two neighboring inputs differ by one cut, and their separating index is not a cut value. -/
  | neighboringInputs (i j t : Fin n) (hj : j.val = i.val + 1) (hn : ∀ k, mid.cut k ≠ j.val)
      (h₁ : RaiseAt lo mid j t) (h₂ : RaiseAt mid hi i t) : ModularTriple lo mid hi
  /-- At one input, two consecutive cut values refer to vertices with equal cuts of their own. -/
  | consecutiveCuts (i a b : Fin n) (hb : b.val = a.val + 1) (he : mid.cut a = mid.cut b)
      (h₁ : RaiseAt lo mid i a) (h₂ : RaiseAt mid hi i b) : ModularTriple lo mid hi

private theorem raiseAt_graph {n : ℕ} {lo hi : Hessenberg n} {i t : Fin n} (h : RaiseAt lo hi i t) :
    lo.graph = hi.graph ⊔ edge t i := by
  obtain ⟨hl, hh, ho⟩ := h
  have hlt := hi.bound i
  ext u v
  simp only [graph, sup_adj, edge_adj, Fin.lt_def, ne_eq, Fin.ext_iff]
  by_cases hu : u = i <;> by_cases hv : v = i
  · subst u; subst v; simp
  · have hc := ho v hv
    have hn := Fin.val_ne_of_ne hv
    subst u
    omega
  · have hc := ho u hu
    have hn := Fin.val_ne_of_ne hu
    subst v
    omega
  · have hc := ho u hu
    have hd := ho v hv
    have hn := Fin.val_ne_of_ne hu
    have hm := Fin.val_ne_of_ne hv
    omega

private theorem swap_twins {n : ℕ} {e : Hessenberg n} {a b : Fin n} (hb : b.val = a.val + 1)
    (he : e.cut a = e.cut b) (hn : ∀ k, e.cut k ≠ b.val) {u v : Fin n} :
    e.graph.Adj u v ↔ e.graph.Adj (Equiv.swap a b u) (Equiv.swap a b v) := by
  have ht (k : Fin n) (ha : k ≠ a) (h : k ≠ b) : e.graph.Adj a k ↔ e.graph.Adj b k := by
    have hka := Fin.val_ne_of_ne ha
    have hkb := Fin.val_ne_of_ne h
    have hk := hn k
    simp only [graph, Fin.lt_def]
    omega
  have hr (k : Fin n) (ha : k ≠ a) (h : k ≠ b) : e.graph.Adj k a ↔ e.graph.Adj k b :=
    (e.graph.adj_comm k a).trans ((ht k ha h).trans (e.graph.adj_comm b k))
  have hab : a ≠ b := fun h => by subst b; omega
  simp only [Equiv.swap_apply_def]
  split_ifs <;> subst_vars <;> solve | rfl | simp | grind only [@adj_comm]

private theorem twins_adj {n : ℕ} (e : Hessenberg n) {a b : Fin n} (hb : b.val = a.val + 1)
    (he : e.cut a = e.cut b) : e.graph.Adj a b :=
  .inl ⟨show a.val < b.val by omega, he ▸ e.bound a⟩

/-- The finite-palette chromatic polynomial satisfies the modular law at every type I or type II
triple of conjugate Hessenberg functions, over any commutative semiring. -/
public theorem poly_modular {n : ℕ} {lo mid hi : Hessenberg n} (ht : ModularTriple lo mid hi)
    (K R : Type*) [Fintype K] [CommSemiring R] :
    poly K R mid.graph + poly K R mid.graph = poly K R lo.graph + poly K R hi.graph := by
  cases ht with
  | neighboringInputs i j t hj hn h₁ h₂ =>
    have htlt : t.val < i.val := by have hb := hi.bound i; have he := h₂.2.1; omega
    have hij : i ≠ j := fun h => by subst j; omega
    have hit : i ≠ t := fun h => htlt.ne (congrArg Fin.val h.symm)
    have hjt : j ≠ t := fun h => by subst j; omega
    have he : hi.cut i = hi.cut j := h₂.2.1.trans ((h₂.2.2 j hij.symm).symm.trans h₁.2.1).symm
    have hno (k : Fin n) : hi.cut k ≠ j.val := by
      by_cases h : k = i
      · subst k; have hbound := hi.bound i; omega
      · rw [← h₂.2.2 k h]; exact hn k
    rw [raiseAt_graph h₁, raiseAt_graph h₂, edge_comm t i, edge_comm t j]
    exact poly_modular_twin_edges K R hi.graph (twins_adj hi hj he) hit hjt
      (fun _ _ => swap_twins hj he hno)
  | consecutiveCuts i a b hb he h₁ h₂ =>
    have hbi : b.val < i.val := by have hh := h₂.2.1; have hbound := hi.bound i; omega
    have hai : a ≠ i := fun h => by subst i; omega
    have hbi' : b ≠ i := fun h => hbi.ne (congrArg Fin.val h)
    have he' : hi.cut a = hi.cut b := (h₂.2.2 a hai).symm.trans (he.trans (h₂.2.2 b hbi'))
    have hno (k : Fin n) : hi.cut k ≠ b.val := by
      rcases lt_trichotomy k i with h | rfl | h
      · rw [← h₂.2.2 k h.ne, ← h₁.2.2 k h.ne]
        have hle := lo.mono h.le; have hl := h₁.1; omega
      · have hh := h₂.2.1; omega
      · have hle := hi.mono h.le; have hh := h₂.2.1; omega
    rw [raiseAt_graph h₁, raiseAt_graph h₂]
    apply poly_modular_twin_edges K R hi.graph (twins_adj hi hb he').symm hbi' hai
    intro u v
    simpa only [Equiv.swap_comm b a] using swap_twins (u := u) (v := v) hb he' hno

end StanleyStembridge.Hessenberg
