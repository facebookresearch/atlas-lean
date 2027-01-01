/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Security.ControlFlowIntegrity.ControlFlowGraph
public import Mathlib.Combinatorics.Digraph.Basic

/-! # Control-flow graphs of machine code: consumer shapes and examples -/

@[expose] public section

open Cslib.ControlFlowIntegrity

section Laws

variable {n : ℕ+} {decode : ℕ → Instruction} {code : Fin n → ℕ} {succ : ℕ → Set ℕ}

-- The six conditions of the definition, in the stated form and in full.
example : IsControlFlowGraph decode code succ ↔
    (∀ w, succ w ⊆ Set.Iio (n : ℕ)) ∧
    (∀ w : Fin n, ((∃ v, decode (code w) = .label v) ∨ (∃ d s t, decode (code w) = .add d s t) ∨
        (∃ d s v, decode (code w) = .addi d s v) ∨ (∃ d v, decode (code w) = .movi d v) ∨
        (∃ d s v, decode (code w) = .ld d s v) ∨ (∃ d v s, decode (code w) = .st d v s)) →
      succ w = {(w : ℕ) + 1} ∩ Set.Iio (n : ℕ)) ∧
    (∀ (w : Fin n) s t w', decode (code w) = .bgt s t w' →
      succ w = {(w : ℕ) + 1, w'} ∩ Set.Iio (n : ℕ)) ∧
    (∀ (w : Fin n) w', decode (code w) = .jd w' → succ w = {w'} ∩ Set.Iio (n : ℕ)) ∧
    (∀ (w : Fin n) s, decode (code w) = .jmp s → succ w ≠ ∅) ∧
    (∀ w : Fin n, decode (code w) = .illegal → succ w = ∅) ∧
    ∀ w₀ w₁, succ w₀ ∩ succ w₁ = ∅ ∨ succ w₀ = succ w₁ := by
  refine ⟨fun h => ⟨h.subset_code, fun w hw => h.eq_of_fallsThrough ?_, fun _ _ _ _ => h.eq_of_bgt,
    fun _ _ => h.eq_of_jd, fun _ _ hw => (h.nonempty_of_jmp hw).ne_empty,
    fun _ => h.eq_empty_of_illegal, h.inter_eq_empty_or_eq⟩, ?_⟩
  · rcases hw with ⟨_, e⟩ | ⟨_, _, _, e⟩ | ⟨_, _, _, e⟩ | ⟨_, _, e⟩ | ⟨_, _, _, e⟩ |
      ⟨_, _, _, e⟩ <;>
      simp [e, Instruction.FallsThrough]
  · rintro ⟨h₀, h₁, h₂, h₃, h₄, h₅, h₆⟩
    refine ⟨⟨h₀, fun {w} hw => h₁ w ?_, h₂ _ _ _ _, h₃ _ _,
      fun hw => Set.nonempty_iff_ne_empty.2 (h₄ _ _ hw), h₅ _⟩, h₆⟩
    cases e : decode (code w) <;> simp_all [Instruction.FallsThrough]

-- A Mathlib digraph on addresses is given by its successor sets.
example (G : Digraph ℕ) (h : IsControlFlowGraph decode code fun w => {a | G.Adj w a}) {w a : ℕ}
    (ha : G.Adj w a) : a < n :=
  h.subset_code w ha

-- Asking for condition 6 at all addresses, not only at code addresses, loses nothing: the
-- successor sets of the other addresses may be taken empty.
example (h : FollowsInstructions decode code succ)
    (h₆ : ∀ w₀ < (n : ℕ), ∀ w₁ < (n : ℕ), succ w₀ ∩ succ w₁ = ∅ ∨ succ w₀ = succ w₁) :
    IsControlFlowGraph decode code fun w => if w < n then succ w else ∅ := by
  have e (w : Fin n) : (if (w : ℕ) < n then succ w else ∅) = succ w := ite_eq_left w.isLt
  refine ⟨⟨fun w => ?_, fun hw => ?_, fun hw => ?_, fun hw => ?_, fun hw => ?_, fun hw => ?_⟩,
    fun w₀ w₁ => ?_⟩
  · split_ifs
    exacts [h.subset_code w, Set.empty_subset _]
  · simpa only [e] using h.eq_of_fallsThrough hw
  · simpa only [e] using h.eq_of_bgt hw
  · simpa only [e] using h.eq_of_jd hw
  · simpa only [e] using h.nonempty_of_jmp hw
  · simpa only [e] using h.eq_empty_of_illegal hw
  · split_ifs with h₀ h₁
    exacts [h₆ w₀ h₀ w₁ h₁, Or.inl (Set.inter_empty _), Or.inl (Set.empty_inter _),
      Or.inl (Set.empty_inter _)]

-- A step of the machine under attack that does not execute a computed jump keeps the program
-- counter, if it is an attack, or moves it to a successor.
example {s t : State n} (h : IsControlFlowGraph decode s.code succ)
    (hst : (machineCodeUnderAttack n decode).1.next s t)
    (hs : ∀ w ∈ computedJumps decode s.code, (w : ℕ) ≠ s.pc) : t.pc = s.pc ∨ t.pc ∈ succ s.pc := by
  rcases hst with hn | ha
  · exact Or.inr ((h.pc_mem_succ_of_normalStep hn).resolve_left fun ⟨w, hw, e⟩ => hs w hw e)
  · exact Or.inl ha.2.1

-- Each class of destinations is the successor set of a computed jump, and its identifier is the
-- identifier of that jump.
example (h : IsControlFlowGraph decode code succ)
    (ident : Quotient h.isWeakControlFlowGraph.destinationSetoid ↪ ℕ)
    (w : computedJumps decode code) {a : ℕ} (ha : a ∈ succ w) :
    h.isWeakControlFlowGraph.dst ident w =
      ident (Quotient.mk _ ⟨a, mem_destinations w.2 ha⟩) :=
  ((h.isWeakControlFlowGraph.ident_eq_dst_iff ident ⟨a, _⟩ w).2 ha).symm

end Laws

section Examples

/-- A program whose words are its addresses: `movi r₀, 2`, `jmp r₀`, `illegal`. -/
def jumpDecode : ℕ → Instruction
  | 0 => .movi 0 2
  | 1 => .jmp 0
  | _ => .illegal

/-- The successor sets `{1}`, `{2}` and `∅` of that program. -/
def jumpSucc : ℕ → Set ℕ
  | 0 => {1}
  | 1 => {2}
  | _ => ∅

/-- The successor sets `jumpSucc` form a control-flow graph for the program. -/
theorem jumpSucc_isControlFlowGraph :
    IsControlFlowGraph jumpDecode (fun w : Fin (3 : ℕ+) => w) jumpSucc := by
  have h3 : ((3 : ℕ+) : ℕ) = 3 := rfl
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rintro (_ | _ | w) a <;> simp [jumpSucc, h3] <;> omega
  · rintro ⟨_ | _ | w, hw⟩ h
    · ext a
      simp [jumpSucc, h3]
    · simp [jumpDecode, Instruction.FallsThrough] at h
    · simp [jumpDecode, Instruction.FallsThrough] at h
  · rintro ⟨_ | _ | w, hw⟩ _ _ _ h <;> simp [jumpDecode] at h
  · rintro ⟨_ | _ | w, hw⟩ _ h <;> simp [jumpDecode] at h
  · rintro ⟨_ | _ | w, hw⟩ _ h
    · simp [jumpDecode] at h
    · exact ⟨2, rfl⟩
    · simp [jumpDecode] at h
  · rintro ⟨_ | _ | w, hw⟩ h
    · simp [jumpDecode] at h
    · simp [jumpDecode] at h
    · rfl
  · rintro (_ | _ | w₀) (_ | _ | w₁) <;> simp [jumpSucc]

-- Its only destination is address 2: the successor 1 of the `movi` is not one.
example : destinations jumpDecode (fun w : Fin (3 : ℕ+) => (w : ℕ)) jumpSucc = {2} := by
  ext a
  simp only [destinations, Set.mem_iUnion, exists_prop, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨_ | _ | w, hw⟩, ⟨_, h⟩, ha⟩
    · simp [jumpDecode] at h
    · exact ha
    · simp [jumpDecode] at h
  · rintro rfl
    exact ⟨1, ⟨0, rfl⟩, rfl⟩

/-- The program `bgt r₁, r₂, 3`; `bgt r₂, r₁, 3`; `jmp r₀`; `illegal`: a check that halts unless
`r₁ = r₂`, followed by a computed jump. -/
def checkDecode : ℕ → Instruction
  | 0 => .bgt 1 2 3
  | 1 => .bgt 2 1 3
  | 2 => .jmp 0
  | _ => .illegal

-- The two branches share the successor 3 only, so the program has no control-flow graph.
example (succ : ℕ → Set ℕ) :
    ¬ IsControlFlowGraph checkDecode (fun w : Fin (4 : ℕ+) => (w : ℕ)) succ :=
  not_isControlFlowGraph_of_consecutive_bgt (w := 0) (t := 3) (by decide) (by decide) (by decide)
    rfl rfl

-- It has a weak control-flow graph.
example : ∃ succ, IsWeakControlFlowGraph checkDecode (fun w : Fin (4 : ℕ+) => (w : ℕ)) succ :=
  exists_isWeakControlFlowGraph _ _

-- A fall-through instruction in the last slot of a program, here a `label`, has no successor.
example (succ : ℕ → Set ℕ)
    (h : IsControlFlowGraph (fun _ => .label 0) (fun _ : Fin (1 : ℕ+) => 0) succ) :
    succ 0 = ∅ := by
  rw [show succ 0 = {0 + 1} ∩ Set.Iio 1 from
    h.eq_of_fallsThrough (w := ⟨0, by decide⟩) (by simp [Instruction.FallsThrough])]
  simp

end Examples

#print axioms IsControlFlowGraph
#print axioms IsControlFlowGraph.isWeakControlFlowGraph
#print axioms exists_isWeakControlFlowGraph
#print axioms not_isControlFlowGraph_of_consecutive_bgt
#print axioms FollowsInstructions.pc_mem_succ_of_normalStep
#print axioms IsWeakControlFlowGraph.destinationSetoid
#print axioms IsWeakControlFlowGraph.destinationSetoid_iff_mem
#print axioms IsWeakControlFlowGraph.nonempty_quotient_embedding_nat
#print axioms IsWeakControlFlowGraph.ident_eq_dst_iff
#print axioms IsWeakControlFlowGraph.dst_eq_dst_iff

end
