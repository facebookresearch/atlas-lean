/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Security.ControlFlowIntegrity.MachineCodeUnderAttack
public import Mathlib.Basic.Countable.Basic
public import Mathlib.Data.Set.Lattice.Indexed

/-!
# Control-flow graphs of machine code

A code memory of the machine of `CSLibExt.Security.ControlFlowIntegrity.MachineCodeUnderAttack`
is a map `code : Fin n → ℕ` read through a decoder. A graph on addresses is given here by its
successor sets `succ : ℕ → Set ℕ`. This module defines

* `IsControlFlowGraph`: the graph is a control-flow graph (CFG) for the code memory. Its
  conditions on single addresses are `FollowsInstructions`; its last condition says that any two
  successor sets are disjoint or equal;
* `IsWeakControlFlowGraph`: the same with the last condition only between computed jumps;
* `destinations`: the successors of computed jumps, with the equivalence relation
  `IsWeakControlFlowGraph.destinationSetoid`, in which the class of a successor of a computed jump
  is the successor set of that jump (`IsWeakControlFlowGraph.destinationSetoid_iff_mem`);
* `IsWeakControlFlowGraph.dst`: the identifier of the successors of a computed jump, for a naming
  of the classes by identifiers. A destination has the identifier of a computed jump exactly when
  it is a successor of that jump (`IsWeakControlFlowGraph.ident_eq_dst_iff`).

The destinations and their identifiers use the last condition only between computed jumps, so
they are developed for `IsWeakControlFlowGraph`, which every CFG satisfies
(`IsControlFlowGraph.isWeakControlFlowGraph`). The difference matters: every code memory has a
weak CFG (`exists_isWeakControlFlowGraph`), but code with two consecutive branches to a common
code address, other than the address of the second branch, has no CFG
(`not_isControlFlowGraph_of_consecutive_bgt`). The weak form and the theorems of this module are
derived here; `mem_destinations` and `IsWeakControlFlowGraph.nonempty_quotient_embedding_nat` are
direct corollaries of Mathlib results.

## References

* [M. Abadi, M. Budiu, Ú. Erlingsson and J. Ligatti, *Control-flow integrity: principles,
  implementations, and applications* (Section 6.3)][abadi2007cfi] (not read; unverified).
-/

@[expose] public section

namespace Cslib.ControlFlowIntegrity

variable {n : ℕ+} {decode : ℕ → Instruction} {code : Fin n → ℕ} {succ : ℕ → Set ℕ} {ι : Type*}

/-- The six instruction forms that advance the program counter by one whenever a normal step
exists: `label`, `add`, `addi`, `movi`, `ld` and `st`. -/
def Instruction.FallsThrough : Instruction → Prop
  | .label _ | .add _ _ _ | .addi _ _ _ | .movi _ _ | .ld _ _ _ | .st _ _ _ => True
  | .bgt _ _ _ | .jd _ | .jmp _ | .illegal => False

/-- The addresses of the computed jumps of a code memory: those whose word decodes to `jmp rs`
for some register `rs`. -/
def computedJumps (decode : ℕ → Instruction) (code : Fin n → ℕ) : Set (Fin n) :=
  {w | ∃ rs, decode (code w) = .jmp rs}

/-- The successor sets `succ` of a graph on addresses follow the instructions of the code memory
`code`, whose addresses are those below `n` and whose instructions are decoded by `decode`: every
successor of every address is a code address, and the successors of a code address `w` are, by the
instruction decoded there,

* `w + 1`, for `label`, `add`, `addi`, `movi`, `ld` and `st`;
* `w + 1` and `t`, for `bgt rs rt t`;
* `t`, for `jd t`;
* at least one address, for `jmp rs`;
* none, for `illegal`,

where `w + 1` and `t` count only if they are code addresses. -/
structure FollowsInstructions (decode : ℕ → Instruction) (code : Fin n → ℕ)
    (succ : ℕ → Set ℕ) : Prop where
  /-- Every successor is a code address. -/
  subset_code (w : ℕ) : succ w ⊆ Set.Iio (n : ℕ)
  /-- The next address is the only successor of a fall-through instruction if it is in code;
  otherwise there is none. -/
  eq_of_fallsThrough {w : Fin n} (h : (decode (code w)).FallsThrough) :
    succ w = {(w : ℕ) + 1} ∩ Set.Iio (n : ℕ)
  /-- The successors of a branch are its target and the next address, each only if it is in
  code. -/
  eq_of_bgt {w : Fin n} {rs rt : Fin 32} {t : ℕ} (h : decode (code w) = .bgt rs rt t) :
    succ w = {(w : ℕ) + 1, t} ∩ Set.Iio (n : ℕ)
  /-- The target of a direct jump is its only successor if it is in code; otherwise there is
  none. -/
  eq_of_jd {w : Fin n} {t : ℕ} (h : decode (code w) = .jd t) :
    succ w = {t} ∩ Set.Iio (n : ℕ)
  /-- A computed jump has a successor. -/
  nonempty_of_jmp {w : Fin n} {rs : Fin 32} (h : decode (code w) = .jmp rs) : (succ w).Nonempty
  /-- An `illegal` instruction has no successor. -/
  eq_empty_of_illegal {w : Fin n} (h : decode (code w) = .illegal) : succ w = ∅

/-- **Control-flow graphs of machine code.** Let `code` be a code memory of the machine under
attack, with domain `{0, …, n - 1}` for some `n > 0` and instructions decoded by `decode`, and let
a graph on addresses, that is, on natural numbers, be given by its successor sets `succ w`. The
graph is a control-flow graph (CFG) for `code` if every `succ w` is contained in `{0, …, n - 1}` and

1. `succ w = {w + 1} ∩ {0, …, n - 1}` when `code w` is a `label`, `add`, `addi`, `movi`, `ld` or
   `st` instruction;
2. `succ w = {w + 1, t} ∩ {0, …, n - 1}` when `code w` is `bgt rs rt t`;
3. `succ w = {t} ∩ {0, …, n - 1}` when `code w` is `jd t`;
4. `succ w` is nonempty when `code w` is `jmp rs`;
5. `succ w` is empty when `code w` is `illegal`;
6. for all addresses `w₀` and `w₁`, whatever their instructions, `succ w₀` and `succ w₁` are
   disjoint or equal.

The containment and conditions 1–5 are `FollowsInstructions`. The successors of computed jumps,
their equivalence classes and the identifiers of these classes are `destinations`,
`IsWeakControlFlowGraph.destinationSetoid` and `IsWeakControlFlowGraph.dst`.

Source: [M. Abadi, M. Budiu, Ú. Erlingsson and J. Ligatti, *Control-flow integrity: principles,
implementations, and applications* (Section 6.3, properties (1)–(6) of a CFG)][abadi2007cfi]
(not read; unverified). -/
structure IsControlFlowGraph (decode : ℕ → Instruction) (code : Fin n → ℕ)
    (succ : ℕ → Set ℕ) : Prop extends FollowsInstructions decode code succ where
  /-- Any two successor sets are disjoint or equal. -/
  inter_eq_empty_or_eq (w₀ w₁ : ℕ) : succ w₀ ∩ succ w₁ = ∅ ∨ succ w₀ = succ w₁

/-- A weak control-flow graph for the code memory `code`, with instructions decoded by `decode`,
given by its successor sets `succ`: it follows the instructions of `code` (`FollowsInstructions`),
and the successor sets of any two computed jumps of `code` are disjoint or equal. Unlike in
`IsControlFlowGraph`, the last condition says nothing about the other instructions. This variant is
introduced here. -/
structure IsWeakControlFlowGraph (decode : ℕ → Instruction) (code : Fin n → ℕ)
    (succ : ℕ → Set ℕ) : Prop extends FollowsInstructions decode code succ where
  /-- The successor sets of any two computed jumps are disjoint or equal. -/
  inter_eq_empty_or_eq_of_jmp {w₀ w₁ : Fin n} (h₀ : w₀ ∈ computedJumps decode code)
    (h₁ : w₁ ∈ computedJumps decode code) : succ w₀ ∩ succ w₁ = ∅ ∨ succ w₀ = succ w₁

/-- Every control-flow graph for a code memory is a weak control-flow graph for it. -/
theorem IsControlFlowGraph.isWeakControlFlowGraph (h : IsControlFlowGraph decode code succ) :
    IsWeakControlFlowGraph decode code succ :=
  { h.toFollowsInstructions with
    inter_eq_empty_or_eq_of_jmp := fun {w₀ w₁} _ _ => h.inter_eq_empty_or_eq w₀ w₁ }

/-- Every code memory `code`, with any decoder `decode`, has a weak control-flow graph. The proof
takes every code address as a successor of every computed jump. -/
theorem exists_isWeakControlFlowGraph (decode : ℕ → Instruction) (code : Fin n → ℕ) :
    ∃ succ, IsWeakControlFlowGraph decode code succ := by
  let next (w : ℕ) : Instruction → Set ℕ
    | .bgt _ _ t => {w + 1, t}
    | .jd t => {t}
    | .jmp _ => Set.univ
    | .illegal => ∅
    | _ => {w + 1}
  have hsucc (w : Fin n) : (if h : (w : ℕ) < n then next w (decode (code ⟨w, h⟩)) else ∅) =
      next w (decode (code w)) := dite_eq_left w.isLt
  refine ⟨fun w => (if h : w < n then next w (decode (code ⟨w, h⟩)) else ∅) ∩ Set.Iio (n : ℕ),
    ⟨⟨fun _ => Set.inter_subset_right, fun {w} h => ?_, fun h => ?_, fun h => ?_, fun {w _} h => ?_,
      fun h => ?_⟩, ?_⟩⟩
  · rw [hsucc]
    cases hi : decode (code w) <;> simp_all [next, Instruction.FallsThrough]
  · rw [hsucc, h]
  · rw [hsucc, h]
  · exact ⟨w, by rw [hsucc, h]; exact ⟨Set.mem_univ _, w.isLt⟩⟩
  · rw [hsucc, h, Set.empty_inter]
  · rintro w₀ w₁ ⟨_, h₀⟩ ⟨_, h₁⟩
    exact Or.inr (by rw [hsucc, hsucc, h₀, h₁])

/-- If the code addresses `w` and `w + 1` both hold branches `bgt` to the same code address `t`,
and `t ≠ w + 1`, then the code memory has no control-flow graph: `t` is a successor of both
branches, but `w + 1` is a successor of the first only. For example, `t` may hold an `illegal`
instruction, at which the program halts: then `t ≠ w + 1`, because `w + 1` holds a branch. -/
theorem not_isControlFlowGraph_of_consecutive_bgt {w t : ℕ} (hw : w + 1 < n) (ht : t < n)
    (htw : t ≠ w + 1) {r₀ r₁ r₂ r₃ : Fin 32}
    (h₀ : decode (code ⟨w, Nat.lt_of_succ_lt hw⟩) = .bgt r₀ r₁ t)
    (h₁ : decode (code ⟨w + 1, hw⟩) = .bgt r₂ r₃ t) :
    ¬ IsControlFlowGraph decode code succ := by
  intro h
  have e₀ : succ w = {w + 1, t} ∩ Set.Iio (n : ℕ) := h.eq_of_bgt h₀
  have e₁ : succ (w + 1) = {w + 1 + 1, t} ∩ Set.Iio (n : ℕ) := h.eq_of_bgt h₁
  rcases h.inter_eq_empty_or_eq w (w + 1) with hd | he
  · have : t ∈ succ w ∩ succ (w + 1) := by simp [e₀, e₁, ht]
    simp [hd] at this
  · have : w + 1 ∈ succ (w + 1) := by simp [← he, e₀, hw]
    simp [e₁, htw.symm] at this

/-- Let the successor sets `succ` follow the instructions of the code memory of the state `s`,
decoded by `decode`, and let a normal step lead from `s` to `t`. Then the program counter of `s` is
the address of a computed jump, or the program counter of `t` is a successor of that of `s`. -/
theorem FollowsInstructions.pc_mem_succ_of_normalStep {s t : State n}
    (h : FollowsInstructions decode s.code succ) (hst : normalStep decode s t) :
    (∃ w ∈ computedJumps decode s.code, (w : ℕ) = s.pc) ∨ t.pc ∈ succ s.pc := by
  obtain ⟨hpc, hex, ht⟩ := hst
  have hfall (hf : (decode (s.code ⟨s.pc, hpc⟩)).FallsThrough) (htpc : t.pc = s.pc + 1) :
      t.pc ∈ succ s.pc := by
    rw [show succ s.pc = _ from h.eq_of_fallsThrough hf]
    exact ⟨htpc, ht⟩
  cases hi : decode (s.code ⟨s.pc, hpc⟩) with
  | jmp rs => exact Or.inl ⟨⟨s.pc, hpc⟩, ⟨rs, hi⟩, rfl⟩
  | illegal => simp [hi, execute] at hex
  | jd a =>
    right
    rw [show succ s.pc = _ from h.eq_of_jd hi]
    simp only [hi, execute, Option.some.injEq] at hex
    exact ⟨by simp [← hex], ht⟩
  | bgt rs rt a =>
    right
    rw [show succ s.pc = _ from h.eq_of_bgt hi]
    simp only [hi, execute, Option.some.injEq] at hex
    refine ⟨?_, ht⟩
    rw [← hex]
    dsimp only
    split_ifs <;> simp
  | st rd a rs =>
    refine Or.inr (hfall (by simp [hi, Instruction.FallsThrough]) ?_)
    simp only [hi, execute] at hex
    split_ifs at hex
    simp only [Option.some.injEq] at hex
    simp [← hex]
  | _ =>
    refine Or.inr (hfall (by simp [hi, Instruction.FallsThrough]) ?_)
    simp only [hi, execute, Option.some.injEq] at hex
    simp [← hex]

/-! ### Destinations and their identifiers -/

/-- The destinations of a graph with successor sets `succ` in a code memory: the successors of its
computed jumps.

Source: [M. Abadi, M. Budiu, Ú. Erlingsson and J. Ligatti, *Control-flow integrity: principles,
implementations, and applications* (Section 6.3)][abadi2007cfi] (not read; unverified). -/
def destinations (decode : ℕ → Instruction) (code : Fin n → ℕ) (succ : ℕ → Set ℕ) : Set ℕ :=
  ⋃ w ∈ computedJumps decode code, succ w

/-- A successor of a computed jump is a destination. This is Mathlib's `Set.mem_biUnion` for the
set `computedJumps decode code` and the family `succ` of successor sets. -/
theorem mem_destinations {w : Fin n} (hw : w ∈ computedJumps decode code) {a : ℕ}
    (ha : a ∈ succ w) : a ∈ destinations decode code succ :=
  Set.mem_biUnion hw ha

namespace IsWeakControlFlowGraph

/-- Two destinations of a weak control-flow graph are equivalent when some computed jump has both
as successors. This is transitive because the successor sets of any two computed jumps are
disjoint or equal. -/
def destinationSetoid (h : IsWeakControlFlowGraph decode code succ) :
    Setoid (destinations decode code succ) where
  r a b := ∃ w ∈ computedJumps decode code, a.1 ∈ succ w ∧ b.1 ∈ succ w
  iseqv :=
    { refl := fun a => by
        obtain ⟨w, hw, ha⟩ := Set.mem_iUnion₂.1 a.2
        exact ⟨w, hw, ha, ha⟩
      symm := fun ⟨w, hw, ha, hb⟩ => ⟨w, hw, hb, ha⟩
      trans := by
        rintro a b c ⟨w, hw, ha, hb⟩ ⟨v, hv, hb', hc⟩
        have hne : succ w ∩ succ v ≠ ∅ := Set.Nonempty.ne_empty ⟨b.1, hb, hb'⟩
        have he := (h.inter_eq_empty_or_eq_of_jmp hw hv).resolve_left hne
        exact ⟨v, hv, he ▸ ha, hc⟩ }

/-- In a weak control-flow graph, if the destination `a` is a successor of the computed jump at
`w`, then a destination `b` is equivalent to `a` exactly when it is a successor of `w` too. So the
equivalence class of `a` is the successor set of `w`. -/
theorem destinationSetoid_iff_mem (h : IsWeakControlFlowGraph decode code succ) {w : Fin n}
    (hw : w ∈ computedJumps decode code) {a b : destinations decode code succ}
    (ha : a.1 ∈ succ w) : h.destinationSetoid a b ↔ b.1 ∈ succ w := by
  refine ⟨?_, fun hb => ⟨w, hw, ha, hb⟩⟩
  rintro ⟨v, hv, ha', hb⟩
  have hne : succ w ∩ succ v ≠ ∅ := Set.Nonempty.ne_empty ⟨a.1, ha, ha'⟩
  exact (h.inter_eq_empty_or_eq_of_jmp hw hv).resolve_left hne ▸ hb

/-- The equivalence classes of destinations of a weak control-flow graph can be named by words
(natural numbers), with distinct classes getting distinct names. This is Mathlib's
`nonempty_embedding_nat` for the quotient of the destinations, which is countable as a quotient of a
subtype of `ℕ`. -/
theorem nonempty_quotient_embedding_nat (h : IsWeakControlFlowGraph decode code succ) :
    Nonempty (Quotient h.destinationSetoid ↪ ℕ) :=
  nonempty_embedding_nat _

/-- The identifier (ID) `dst w` of the successors of the computed jump at `w`, in a weak
control-flow graph whose equivalence classes of destinations are named by identifiers through
`ident`, distinct classes having distinct identifiers. A computed jump has a successor, and all its
successors are in one class, so the definition does not depend on the successor chosen: see
`ident_eq_dst_iff`.

Source: [M. Abadi, M. Budiu, Ú. Erlingsson and J. Ligatti, *Control-flow integrity: principles,
implementations, and applications* (Section 6.3)][abadi2007cfi] (not read; unverified). -/
noncomputable def dst (h : IsWeakControlFlowGraph decode code succ)
    (ident : Quotient h.destinationSetoid ↪ ι) (w : computedJumps decode code) : ι :=
  have hne : (succ w).Nonempty := w.2.elim fun _ => h.nonempty_of_jmp
  ident (Quotient.mk _ ⟨hne.some, mem_destinations w.2 hne.some_mem⟩)

/-- In a weak control-flow graph with the classes of destinations named by `ident`, distinct
classes having distinct identifiers, a destination `a` has the identifier `dst w` of the computed
jump at `w` exactly when `a` is a successor of `w`. -/
theorem ident_eq_dst_iff (h : IsWeakControlFlowGraph decode code succ)
    (ident : Quotient h.destinationSetoid ↪ ι) (a : destinations decode code succ)
    (w : computedJumps decode code) :
    ident (Quotient.mk _ a) = h.dst ident w ↔ a.1 ∈ succ w := by
  have hne : (succ w).Nonempty := w.2.elim fun _ => h.nonempty_of_jmp
  rw [dst, ident.apply_eq_iff_eq, eq_comm, Quotient.eq]
  exact h.destinationSetoid_iff_mem w.2 hne.some_mem

/-- In a weak control-flow graph with the classes of destinations named by `ident`, distinct
classes having distinct identifiers, two computed jumps have the same identifier exactly when they
have the same successors. -/
theorem dst_eq_dst_iff (h : IsWeakControlFlowGraph decode code succ)
    (ident : Quotient h.destinationSetoid ↪ ι) (w v : computedJumps decode code) :
    h.dst ident w = h.dst ident v ↔ succ w = succ v := by
  refine ⟨fun hwv => Set.ext fun a => ⟨fun ha => ?_, fun ha => ?_⟩, fun hwv => ?_⟩
  · have hd := mem_destinations w.2 ha
    exact (h.ident_eq_dst_iff ident ⟨a, hd⟩ v).1
      (((h.ident_eq_dst_iff ident ⟨a, hd⟩ w).2 ha).trans hwv)
  · have hd := mem_destinations v.2 ha
    exact (h.ident_eq_dst_iff ident ⟨a, hd⟩ w).1
      (((h.ident_eq_dst_iff ident ⟨a, hd⟩ v).2 ha).trans hwv.symm)
  · obtain ⟨a, ha⟩ : (succ w).Nonempty := w.2.elim fun _ => h.nonempty_of_jmp
    have hd := mem_destinations w.2 ha
    exact ((h.ident_eq_dst_iff ident ⟨a, hd⟩ w).2 ha).symm.trans
      ((h.ident_eq_dst_iff ident ⟨a, hd⟩ v).2 (hwv ▸ ha))

end IsWeakControlFlowGraph

end Cslib.ControlFlowIntegrity
