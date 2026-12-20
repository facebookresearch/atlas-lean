/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Machines.RealExpRAM
public import Domains.Biology.Phylogenetics.BestMatchGraphEditing

/-!
# Best match graph editing instances in the memory of the unit-cost real RAM

Definitions in which `WantedExt.Biology.Phylogenetics.BestMatchGraphEditingWanted` states, on the
unit-cost real RAM `Cslib.Computability.RealExpRAM`, the running time of the computation of the
unsatisfiable relations of a partition (`Domains.Biology.Phylogenetics.BestMatchGraphEditing`),
Corollary 1 of D. Schaller, M. Geiß, M. Hellmuth and P. F. Stadler, *Heuristic algorithms for
best match graph editing*, arXiv:2103.07280v1 (2021).

## Main definitions

* `input`: the memory layout of a digraph on the vertices `0, …, n - 1`, a colouring of them by
  natural numbers and a partition of them.
* `Outputs`: the memories that hold the unsatisfiable relations of the partition.

The lemmas `input_zero`, `input_colour`, `input_label`, `input_adj` and `input_of_le` give the
value of every word of the memory `input`, and `outputs_iff` unfolds `Outputs`.

## References

* [D. Schaller, M. Geiß, M. Hellmuth and P. F. Stadler, *Heuristic algorithms for best match graph
  editing*][schaller2021heuristic]
-/

public section

namespace Domains.Biology.Phylogenetics.BestMatchGraphEditing.Cost

open Classical in
/-- **Best match graph editing instances in the memory of the unit-cost real RAM.** For a digraph
$G$ on the vertices $0, \dots, n - 1$, a colouring $\sigma$ of the vertices by natural numbers and a
partition $\mathscr V$ of the vertices, word $0$ holds $n$; for every vertex $v$, word $1 + v$
holds $\sigma(v)$ and word $1 + n + v$ holds the least vertex of the block of $\mathscr V$ that
contains $v$; for all vertices $u$ and $v$, word $1 + 2n + nu + v$ holds $1$ if $(u, v)$ is an arc
of $G$ and $0$ otherwise; every other word holds $0$.

Source: introduced here. -/
noncomputable def input {n : ℕ} (G : Digraph (Fin n)) (σ : Fin n → ℕ)
    (P : Finpartition (Finset.univ : Finset (Fin n))) (w : ℕ) : ℝ :=
  if h₀ : w = 0 then n
  else if h₁ : w < 1 + n then σ ⟨w - 1, by omega⟩
  else if h₂ : w < 1 + 2 * n then
    ((P.part ⟨w - 1 - n, by omega⟩).min'
      (P.part_nonempty.mpr (Finset.mem_univ _)) : ℕ)
  else if h₃ : w < 1 + 2 * n + n * n then
    have hn : 0 < n := Nat.pos_of_ne_zero fun hn => by simp [hn] at h₃; omega
    if G.Adj ⟨(w - (1 + 2 * n)) / n, Nat.div_lt_of_lt_mul (by omega)⟩
        ⟨(w - (1 + 2 * n)) % n, Nat.mod_lt _ hn⟩ then 1 else 0
  else 0

-- Word `0` of `input`: the number of vertices.
@[simp] theorem input_zero {n : ℕ} (G : Digraph (Fin n)) (σ : Fin n → ℕ)
    (P : Finpartition (Finset.univ : Finset (Fin n))) : input G σ P 0 = n := by
  simp [input]

-- Word `1 + v` of `input`: the colour of `v`.
@[simp] theorem input_colour {n : ℕ} (G : Digraph (Fin n)) (σ : Fin n → ℕ)
    (P : Finpartition (Finset.univ : Finset (Fin n))) (v : Fin n) :
    input G σ P (1 + v) = σ v := by
  unfold input
  split_ifs <;> first | omega | (congr 2; ext; simp)

-- Word `1 + n + v` of `input`: the least vertex of the block of `v`.
@[simp] theorem input_label {n : ℕ} (G : Digraph (Fin n)) (σ : Fin n → ℕ)
    (P : Finpartition (Finset.univ : Finset (Fin n))) (v : Fin n) :
    input G σ P (1 + n + v) =
      ((P.part v).min' (P.part_nonempty.mpr (Finset.mem_univ v)) : ℕ) := by
  unfold input
  split_ifs <;> first | omega | simp only [show 1 + n + (v : ℕ) - 1 - n = v by omega, Fin.eta]

-- Word `1 + 2 * n + n * u + v` of `input`: the arc indicator of `(u, v)`.
open Classical in
@[simp] theorem input_adj {n : ℕ} (G : Digraph (Fin n)) (σ : Fin n → ℕ)
    (P : Finpartition (Finset.univ : Finset (Fin n))) (u v : Fin n) :
    input G σ P (1 + 2 * n + n * u + v) = if G.Adj u v then 1 else 0 := by
  have hn : 0 < n := Fin.pos u
  have hk : 1 + 2 * n + n * u.val + v.val - (1 + 2 * n) = v.val + n * u.val := by omega
  have hdiv : (1 + 2 * n + n * u.val + v.val - (1 + 2 * n)) / n = u.val := by
    rw [hk, Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt v.isLt, zero_add]
  have hmod : (1 + 2 * n + n * u.val + v.val - (1 + 2 * n)) % n = v.val := by
    rw [hk, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt v.isLt]
  have hlt : n * u.val + v.val < n * n := by
    have := Nat.mul_le_mul_left n (Nat.succ_le_of_lt u.isLt)
    rw [Nat.mul_succ] at this
    omega
  unfold input
  split_ifs <;> first | omega | simp_all

-- The words of `input` from `1 + 2 * n + n * n` on hold `0`.
theorem input_of_le {n : ℕ} (G : Digraph (Fin n)) (σ : Fin n → ℕ)
    (P : Finpartition (Finset.univ : Finset (Fin n))) {w : ℕ} (hw : 1 + 2 * n + n * n ≤ w) :
    input G σ P w = 0 := by
  unfold input
  split_ifs <;> first | omega | rfl

open Classical in
/-- **Memories holding the unsatisfiable relations of a partition.** For a digraph $G$ on the
vertices $0, \dots, n - 1$, a colouring $\sigma$ of the vertices by natural numbers and a partition
$\mathscr V$ of the vertices, a memory holds the unsatisfiable relations $U(G, \mathscr V)$, taken
on the set of all vertices, when, for all vertices $u$ and $v$, word $1 + 2n + n^2 + nu + v$ holds
$1$ if $(u, v) \in U(G, \mathscr V)$ and $0$ otherwise.

Source: introduced here, for the computation of $U(G, \mathscr V)$ in [D. Schaller, M. Geiß,
M. Hellmuth and P. F. Stadler, *Heuristic algorithms for best match graph editing*
(§5, Corollary 1)][schaller2021heuristic]. -/
def Outputs {n : ℕ} (G : Digraph (Fin n)) (σ : Fin n → ℕ)
    (P : Finpartition (Finset.univ : Finset (Fin n))) (mem : ℕ → ℝ) : Prop :=
  ∀ u v : Fin n, mem (1 + 2 * n + n * n + n * u.val + v.val) =
    if (u, v) ∈ unsatisfiableRelations G σ Finset.univ P.parts then 1 else 0

-- Unfolds `Outputs`.
open Classical in
theorem outputs_iff {n : ℕ} (G : Digraph (Fin n)) (σ : Fin n → ℕ)
    (P : Finpartition (Finset.univ : Finset (Fin n))) (mem : ℕ → ℝ) :
    Outputs G σ P mem ↔ ∀ u v : Fin n, mem (1 + 2 * n + n * n + n * u.val + v.val) =
      if (u, v) ∈ unsatisfiableRelations G σ Finset.univ P.parts then 1 else 0 :=
  Iff.rfl

end Domains.Biology.Phylogenetics.BestMatchGraphEditing.Cost
