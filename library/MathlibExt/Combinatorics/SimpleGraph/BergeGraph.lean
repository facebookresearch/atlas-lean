/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Hasse

/-! # Berge graphs

A graph is Berge when neither the graph nor its complement contains an induced cycle whose length
is odd and at least five. The class is closed under complements and induced subgraphs. The last
lemma adds to an induced path one further vertex that sees exactly its two ends, and finds an
induced copy of the corresponding `cycleGraph`.
-/

@[expose] public section

namespace SimpleGraph

/-- **Berge graph.** A graph $G$ is Berge when it has no odd hole and no odd antihole: no cycle
$C_k$ with $k \ge 5$ odd embeds as an induced subgraph in $G$ or in the complement of $G$.

Source: M. Chudnovsky, N. Robertson, P. Seymour and R. Thomas, *The strong perfect graph theorem*,
Section 1 (p. 1 of arXiv:math/0212070v1; published in Annals of Mathematics 164 (2006), 51–229). -/
def IsBerge {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ k : ℕ, 5 ≤ k → Odd k →
    IsEmpty (cycleGraph k ↪g G) ∧ IsEmpty (cycleGraph k ↪g Gᶜ)

/-- The complement of a Berge graph is Berge. -/
theorem IsBerge.compl {V : Type*} {G : SimpleGraph V} (hG : IsBerge G) : IsBerge Gᶜ := by
  intro k hk ho
  rw [compl_compl]
  exact (hG k hk ho).symm

/-- An induced subgraph of a Berge graph is Berge. -/
theorem IsBerge.of_embedding {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (h : IsBerge G) (e : H ↪g G) : IsBerge H := by
  intro k hk ho
  obtain ⟨h₁, h₂⟩ := h k hk ho
  exact ⟨⟨fun f => h₁.false (e.comp f)⟩, ⟨fun f => h₂.false ((Embedding.complEquiv e).comp f)⟩⟩

/-- Adjacent vertices of `cycleGraph k` have consecutive values, or the values `0` and `k - 1`. -/
theorem cycleGraph_adj_val {k : ℕ} {x y : Fin k} (h : (cycleGraph k).Adj x y) :
    x.val = y.val + 1 ∨ y.val = x.val + 1 ∨ (x.val = 0 ∧ y.val = k - 1) ∨
      (y.val = 0 ∧ x.val = k - 1) := by
  have hx := x.isLt
  have hy := y.isLt
  have key : ∀ a b : ℕ, a < k → b < k → (k - b + a) % k = 1 →
      a = b + 1 ∨ (a = 0 ∧ b = k - 1) := by
    intro a b ha hb hab
    rcases Nat.lt_or_ge a b with hlt | hge
    · rw [Nat.mod_eq_of_lt (by omega)] at hab
      omega
    · rw [show k - b + a = (a - b) + k by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)] at hab
      omega
  rw [cycleGraph_adj', Fin.val_sub, Fin.val_sub] at h
  rcases h with h | h
  · rcases key _ _ hx hy h with h' | h' <;> omega
  · rcases key _ _ hy hx h with h' | h' <;> omega

/-- If a vertex outside an induced path on `m + 1` vertices is adjacent to exactly the endpoints of
the path, the graph contains an induced copy of `cycleGraph (m + 2)`, a single edge when `m = 0`. -/
theorem nonempty_cycleGraph_embedding {W : Type*} {H : SimpleGraph W} {m : ℕ}
    (g : pathGraph (m + 1) ↪g H) {z : W} (hz : ∀ i, g i ≠ z)
    (ha : ∀ i, H.Adj (g i) z ↔ i.val = 0 ∨ i.val = m) :
    Nonempty (cycleGraph (m + 2) ↪g H) := by
  have adj (a b : Fin (m + 2)) : (cycleGraph (m + 2)).Adj a b ↔ a.val = b.val + 1 ∨
      b.val = a.val + 1 ∨ a.val + (m + 1) = b.val ∨ b.val + (m + 1) = a.val := by
    have hl := a.isLt
    have hl' := b.isLt
    constructor
    · intro h
      have := cycleGraph_adj_val h
      omega
    · intro h
      rw [cycleGraph_adj', Fin.val_sub, Fin.val_sub]
      rcases h with h | h | h | h
      · left
        rw [show m + 2 - b.val + a.val = 1 + (m + 2) by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      · right
        rw [show m + 2 - a.val + b.val = 1 + (m + 2) by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      · left
        rw [show m + 2 - b.val + a.val = 1 by omega, Nat.mod_eq_of_lt (by omega)]
      · right
        rw [show m + 2 - a.val + b.val = 1 by omega, Nat.mod_eq_of_lt (by omega)]
  have adj₀ (i : Fin (m + 1)) : (cycleGraph (m + 2)).Adj i.succ 0 ↔ i.val = 0 ∨ i.val = m := by
    rw [adj, Fin.val_succ, Fin.val_zero]
    omega
  refine ⟨⟨⟨Fin.cons z g, Fin.cons_injective_iff.mpr ⟨fun ⟨i, hi⟩ => hz i hi, g.injective⟩⟩, ?_⟩⟩
  intro a b
  change H.Adj (Fin.cons (α := fun _ => W) z g a) (Fin.cons (α := fun _ => W) z g b) ↔ _
  refine Fin.cases ?_ (fun i => ?_) a <;> refine Fin.cases ?_ (fun j => ?_) b
  · simp
  · rw [Fin.cons_zero, Fin.cons_succ, H.adj_comm, ha, (cycleGraph (m + 2)).adj_comm, adj₀]
  · rw [Fin.cons_zero, Fin.cons_succ, ha, adj₀]
  · rw [Fin.cons_succ, Fin.cons_succ, g.map_adj_iff, pathGraph_adj, adj, Fin.val_succ, Fin.val_succ]
    have := i.isLt
    have := j.isLt
    omega

end SimpleGraph
