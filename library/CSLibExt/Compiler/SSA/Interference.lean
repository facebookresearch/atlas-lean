/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.Quiver.Path.Vertices
public import Mathlib.Combinatorics.SimpleGraph.Basic

/-! # Dominance and interference in strict SSA programs -/

@[expose] public section

namespace Cslib.Compiler.SSA

/-- A control-flow graph is a directed quiver of labels with a distinguished entry.
All directed control-flow walks are Mathlib quiver paths; a zero-edge path contains its
single endpoint. No reachability condition is needed for the main interference theorem.

Source: S. Hack, D. Grund and G. Goos, [*Register Allocation for Programs in SSA-Form*](https://compilers.cs.uni-saarland.de/papers/ssara.pdf),
CC 2006, §2, CFG triple on p. 249.

The quiver encoding is derived here. -/
structure CFG (Label : Type*) [Quiver Label] where
  entry : Label

namespace CFG

variable {Label : Type*} [Quiver Label] (G : CFG Label)

/-- `d` dominates `l` when every path from the entry to `l` visits `d`, endpoints included.

Source: S. Hack, D. Grund and G. Goos, [*Register Allocation for Programs in SSA-Form*](https://compilers.cs.uni-saarland.de/papers/ssara.pdf),
CC 2006, §2, Definition 1. -/
def Dominates (d l : Label) : Prop := ∀ p : Quiver.Path G.entry l, d ∈ p.vertices

/-- Every label dominates itself, including the entry on the zero-edge path.

Source: S. Hack, D. Grund and G. Goos, [*Register Allocation for Programs in SSA-Form*](https://compilers.cs.uni-saarland.de/papers/ssara.pdf),
CC 2006, §2, Definition 1.

Derived here by including the path endpoint. -/
theorem dominates_self (l : Label) : G.Dominates l l := fun p => p.end_mem_vertices

/-- A dominator of the endpoint also dominates the beginning of any suffix avoiding it.

Source: S. Hack, D. Grund and G. Goos, [*Register Allocation for Programs in SSA-Form*](https://compilers.cs.uni-saarland.de/papers/ssara.pdf),
CC 2006, §2, Definition 1.

Derived here by prepending an arbitrary entry path to the suffix. -/
theorem dominates_of_avoiding_suffix {d l u : Label} (h : G.Dominates d u)
    (q : Quiver.Path l u) (hq : d ∉ q.vertices) : G.Dominates d l := by
  intro p
  have hm := h (p.comp q)
  rw [Quiver.Path.vertices_comp, List.mem_append] at hm
  have hmem := hm.resolve_right hq
  rw [← Quiver.Path.dropLast_append_end_eq p, List.mem_append]
  exact Or.inl hmem

-- Scanning a path from the end finds a suffix that starts at the later of the two labels.
private theorem either_avoiding_suffix {a z d e : Label} (p : Quiver.Path a z) (hne : d ≠ e)
    (h : d ∈ p.vertices ∨ e ∈ p.vertices) :
    (∃ q : Quiver.Path d z, e ∉ q.vertices) ∨ (∃ q : Quiver.Path e z, d ∉ q.vertices) := by
  classical
  induction p with
  | nil =>
    rcases h with hd | he
    · have heq : d = a := by simpa using hd
      subst d
      exact Or.inl ⟨.nil, by simpa using Ne.symm hne⟩
    · have heq : e = a := by simpa using he
      subst e
      exact Or.inr ⟨.nil, by simpa using hne⟩
  | @cons b c p f ih =>
    by_cases hd : d = c
    · subst c
      exact Or.inl ⟨.nil, by simpa using Ne.symm hne⟩
    by_cases he : e = c
    · subst c
      exact Or.inr ⟨.nil, by simpa using hne⟩
    have hprev : d ∈ p.vertices ∨ e ∈ p.vertices := by
      simpa only [Quiver.Path.mem_vertices_cons, hd, he, or_false] using h
    rcases ih hprev with ⟨q, hq⟩ | ⟨q, hq⟩
    · exact Or.inl ⟨q.cons f, by simp only [Quiver.Path.mem_vertices_cons, hq, he, or_self,
        not_false_eq_true]⟩
    · exact Or.inr ⟨q.cons f, by simp only [Quiver.Path.mem_vertices_cons, hq, hd, or_self,
        not_false_eq_true]⟩

/-- The dominators of a reachable label are comparable by dominance. This proof does not
assume an acyclic control-flow graph or appeal to an existing dominator tree.

Source: S. Hack, D. Grund and G. Goos, [*Register Allocation for Programs in SSA-Form*](https://compilers.cs.uni-saarland.de/papers/ssara.pdf),
CC 2006, §2, Definition 1 and Lemma 1.

Derived here by cutting one entry path at the last visit to either dominator. -/
theorem dominators_comparable {d e l : Label} (hr : Nonempty (Quiver.Path G.entry l))
    (hd : G.Dominates d l) (he : G.Dominates e l) : G.Dominates d e ∨ G.Dominates e d := by
  classical
  by_cases h : d = e
  · subst e
    exact Or.inl (G.dominates_self d)
  obtain ⟨p⟩ := hr
  rcases either_avoiding_suffix p h (Or.inl (hd p)) with ⟨q, hq⟩ | ⟨q, hq⟩
  · exact Or.inr (G.dominates_of_avoiding_suffix he q hq)
  · exact Or.inl (G.dominates_of_avoiding_suffix hd q hq)

end CFG

/-- A use is either in an ordinary instruction or the operand associated to a predecessor
in a φ-function at the successor. In the second case the value is read at the predecessor's end.

Source: S. Hack, D. Grund and G. Goos, [*Register Allocation for Programs in SSA-Form*](https://compilers.cs.uni-saarland.de/papers/ssara.pdf),
CC 2006, §2 and §4, discussion of predecessor-specific φ-operands. -/
inductive UseSite (Label : Type*)
  | ordinary (label : Label)
  | phi (predecessor successor : Label)

/-- The label where the use is tested for strictness and liveness. A φ operand is tested at
its predecessor, not at the merge label that defines the φ result.

Source: S. Hack, D. Grund and G. Goos, [*Register Allocation for Programs in SSA-Form*](https://compilers.cs.uni-saarland.de/papers/ssara.pdf),
CC 2006, §4, predecessor-specific φ-operands. -/
def UseSite.label {Label : Type*} : UseSite Label → Label
  | .ordinary l => l
  | .phi p _ => p

/-- The CFG, definition labels, and operand uses of an SSA program, restricted to the data
needed for interference. The definition function gives each variable exactly one static
label; several variables, including simultaneous φ results, may share that label. Each
variable has at least one use, and each φ operand is associated to a real incoming edge.

Source: S. Hack, D. Grund and G. Goos, [*Register Allocation for Programs in SSA-Form*](https://compilers.cs.uni-saarland.de/papers/ssara.pdf),
CC 2006, §2, SSA-form CFG on p. 249, and §4, simultaneous φ-operations.

The at-least-one-use convention is that of the interference page. -/
structure Program (Label Var : Type*) [Quiver Label] where
  cfg : CFG Label
  definition : Var → Label
  operandUse : Var → UseSite Label → Prop
  phi_edge : ∀ v p l, operandUse v (.phi p l) → Nonempty (p ⟶ l)
  used : ∀ v, ∃ use, operandUse v use

namespace Program

variable {Label Var : Type*} [Quiver Label] (P : Program Label Var)

/-- Every use of a variable in a strict SSA program is dominated by its unique definition.

Source: S. Hack, D. Grund and G. Goos, [*Register Allocation for Programs in SSA-Form*](https://compilers.cs.uni-saarland.de/papers/ssara.pdf),
CC 2006, §2, Definition 2. -/
def IsStrict : Prop := ∀ v use, P.operandUse v use → P.cfg.Dominates (P.definition v) use.label

/-- Definition-inclusive SSA liveness. At a non-defining label, there must be a walk from
the definition through the label to a use, never revisiting the definition. The initial
segment avoids it after its initial vertex and the final segment avoids it altogether.
A use at the label itself can be witnessed by a zero-edge final segment.

Source: S. Hack, D. Grund and G. Goos, [*Register Allocation for Programs in SSA-Form*](https://compilers.cs.uni-saarland.de/papers/ssara.pdf),
CC 2006, §2, liveness underlying Definitions 2–3 and Lemmas 1–2.

Definition-inclusive liveness is the convention of the interference page, not live-out. -/
def LiveAt (v : Var) (l : Label) : Prop :=
  l = P.definition v ∨ ∃ u : UseSite Label, P.operandUse v u ∧
    ∃ p : Quiver.Path (P.definition v) l, P.definition v ∉ p.vertices.tail ∧
      ∃ q : Quiver.Path l u.label, P.definition v ∉ q.vertices

/-- Two variables interfere if there is a label at which both are live. When used as
adjacency in a simple graph, only distinct variables give edges.

Source: S. Hack, D. Grund and G. Goos, [*Register Allocation for Programs in SSA-Form*](https://compilers.cs.uni-saarland.de/papers/ssara.pdf),
CC 2006, §2, Definition 3. -/
def Interferes (v w : Var) : Prop := ∃ l, P.LiveAt v l ∧ P.LiveAt w l

/-- The interference graph has the SSA variables as vertices and the distinct interfering
pairs as undirected edges.

Source: S. Hack, D. Grund and G. Goos, [*Register Allocation for Programs in SSA-Form*](https://compilers.cs.uni-saarland.de/papers/ssara.pdf),
CC 2006, §2, Definition 3. -/
def interferenceGraph : SimpleGraph Var where
  Adj v w := v ≠ w ∧ P.Interferes v w
  symm := ⟨fun _ _ ⟨hne, l, hv, hw⟩ => ⟨Ne.symm hne, l, hw, hv⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- In a strict SSA program, a variable is live at every reachable use of that variable.
Cutting an entry path at the last occurrence of the definition gives the non-redefining prefix.

Source: S. Hack, D. Grund and G. Goos, [*Register Allocation for Programs in SSA-Form*](https://compilers.cs.uni-saarland.de/papers/ssara.pdf),
CC 2006, §2, Definitions 1–3.

Derived here using the definition-inclusive liveness convention of the interference page. -/
theorem liveAt_use (h : P.IsStrict) {v : Var} {u : UseSite Label} (hu : P.operandUse v u)
    (hr : Nonempty (Quiver.Path P.cfg.entry u.label)) : P.LiveAt v u.label := by
  classical
  by_cases he : u.label = P.definition v
  · exact Or.inl he
  · obtain ⟨p⟩ := hr
    obtain ⟨_, q, _, hq⟩ := p.exists_eq_comp_and_notMem_tail_of_mem_vertices (h v u hu p)
    exact Or.inr ⟨u, hu, q, hq, .nil, by
      simpa only [Quiver.Path.vertices_nil, List.mem_singleton] using Ne.symm he⟩

/-- The definition of a live variable dominates the live label. Otherwise a path avoiding
the definition could be extended to a use without visiting its definition.

Source: S. Hack, D. Grund and G. Goos, [*Register Allocation for Programs in SSA-Form*](https://compilers.cs.uni-saarland.de/papers/ssara.pdf),
CC 2006, §2, Definition 2 and Lemma 1.

Derived here by path concatenation. -/
theorem definition_dominates_of_liveAt (h : P.IsStrict) {v : Var} {l : Label}
    (hl : P.LiveAt v l) : P.cfg.Dominates (P.definition v) l := by
  rcases hl with rfl | ⟨u, hu, _, _, q, hq⟩
  · exact P.cfg.dominates_self _
  · exact P.cfg.dominates_of_avoiding_suffix (h v u hu) q hq

/-- **Interfering SSA variables have comparable definitions.** Their shared live label
has both defining labels as dominators. If one definition is unreachable, dominance of
that definition is vacuous; otherwise the live prefix reaches the shared label. The
result includes variables defined simultaneously, whose labels are equal.

Source: S. Hack, D. Grund and G. Goos, [*Register Allocation for Programs in SSA-Form*](https://compilers.cs.uni-saarland.de/papers/ssara.pdf),
CC 2006, §2, Lemma 1 (attributed to Budimlić et al.), p. 250. -/
theorem comparable_definitions_of_interferes (h : P.IsStrict) {v w : Var}
    (hi : P.Interferes v w) :
    P.cfg.Dominates (P.definition v) (P.definition w) ∨
      P.cfg.Dominates (P.definition w) (P.definition v) := by
  classical
  obtain ⟨l, hv, hw⟩ := hi
  by_cases hr : Nonempty (Quiver.Path P.cfg.entry (P.definition v))
  · have hl : Nonempty (Quiver.Path P.cfg.entry l) := by
      obtain ⟨p⟩ := hr
      rcases hv with rfl | ⟨_, _, q, _, _, _⟩
      · exact ⟨p⟩
      · exact ⟨p.comp q⟩
    exact P.cfg.dominators_comparable hl (P.definition_dominates_of_liveAt h hv)
      (P.definition_dominates_of_liveAt h hw)
  · exact Or.inr fun p => (hr ⟨p⟩).elim

end Program
end Cslib.Compiler.SSA
