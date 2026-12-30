/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.AutomatedReasoning.WordEquationAlgorithms.RecompressionInterpretation

/-!
# Recompression of word equations

The algorithm object is a solution-guided nondeterministic transition machine.
The original alphabet and variable type are finite. In a valid state, a normalized
nonerasing substitution records the guesses, and each production uses only original
letters and earlier symbols. The evaluated residual left side is the start word of
the straight-line interpretation. The defining contract fixes the operations, phase
recurrence, and terminal check. Every finite run from a valid state preserves validity
and interpretation.

Source: Artur Jeż, *Recompression: a simple and powerful technique for word
equations*, [arXiv:1203.3705v3](https://arxiv.org/abs/1203.3705v3) (2014), Definition 1
and Algorithms 1–7, Sections 2–3; J. ACM 63(1), Article 4 (2016),
[doi:10.1145/2743014](https://doi.org/10.1145/2743014).
See also *Word Equations in Nondeterministic Linear Space*, ICALP 2017,
[doi:10.4230/LIPIcs.ICALP.2017.95](https://doi.org/10.4230/LIPIcs.ICALP.2017.95), §2.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.AutomatedReasoning.StringConstraints.RecompressionWanted

/-- One phase of recompression from `s` to `t`: cut prefixes and suffixes and compress blocks, take
the alphabet `Γ` of the resulting equation, then twice choose $L \subseteq \Gamma$, pop with the
partition $(L, \Gamma \setminus L)$ and compress every pair of $L \times (\Gamma \setminus L)$. Both
partitions use the alphabet computed after block compression. -/
def Phase {α V : Type*} [DecidableEq α] [DecidableEq V] [Fintype V]
    (s t : State α V) : Prop :=
  let b := BlockComp (Cut s)
  let Γ := Alphabet b.equation
  ∃ L₁ L₂ : Finset (Letter α), L₁ ⊆ Γ ∧ L₂ ⊆ Γ ∧
    t = Round Γ L₂ (Round Γ L₁ b)

def Terminal {α V : Type*} (e : WordEq α V) : Prop :=
  e.lhs.length ≤ 1 ∧ e.rhs.length ≤ 1

def TerminalSat {α V : Type*} [DecidableEq α] (e : WordEq α V) : Bool :=
  match e.lhs, e.rhs with
  | [], [] => true
  | [Sum.inl a], [Sum.inl b] => decide (a = b)
  | [Sum.inr _], [_] => true
  | [_], [Sum.inr _] => true
  | _, _ => false

def Run {α V : Type*} [DecidableEq α] [DecidableEq V] [Fintype V]
    (s t : State α V) : Prop :=
  Relation.ReflTransGen (fun s t : State α V =>
    ¬ Terminal s.equation ∧ Phase s t) s t

/-- The transition machine together with its defining operation and interpretation contracts. -/
structure Procedure (α V : Type*) [DecidableEq α] [DecidableEq V] [Fintype V] where
  next : State α V → State α V → Prop
  next_iff : ∀ s t, next s t ↔ ¬ Terminal s.equation ∧ Phase s t
  accepts : State α V → Bool
  accepts_eq : ∀ s, accepts s =
    if s.equation.lhs.length ≤ 1 ∧ s.equation.rhs.length ≤ 1 then
      TerminalSat s.equation else false
  interpret : State α V → List α
  interpret_eq : ∀ s, interpret s = Decode s.rules (evalWord s.subst s.equation.lhs)
  cut_blocks : ∀ s : State α V, Valid s →
    Valid (Cut s) ∧ ∀ a, ¬ CrossingBlock (Cut s).equation (Cut s).subst a
  pop_pairs : ∀ (s : State α V) (L R : Finset (Letter α)), Valid s → Disjoint L R →
    Valid (Pop L R s) ∧ ∀ a ∈ L, ∀ b ∈ R,
      ¬ CrossingPair (Pop L R s).equation (Pop L R s).subst a b
  pair_effect : ∀ (s : State α V) (a b : Letter α), Valid s →
    Earlier s.rules.length a → Earlier s.rules.length b → a ≠ b →
    ¬ CrossingPair s.equation s.subst a b →
    Fresh s.equation (Sum.inr s.rules.length) ∧ Valid (PairComp a b s) ∧
      ∀ w ∈ [s.equation.lhs, s.equation.rhs],
        evalWord (PairComp a b s).subst
          (PairScan [[a, b]] s.rules.length w.length w) =
        (PairScan (V := V) [[a, b]] s.rules.length (evalWord s.subst w).length
          ((evalWord s.subst w).map Sum.inl)).filterMap (Sum.elim some (fun _ => none))
  block_effect : ∀ s : State α V, Valid s →
    (∀ a, ¬ CrossingBlock s.equation s.subst a) →
    Valid (BlockComp s) ∧
      (∀ i, i < (Keys s).length → Fresh s.equation (Sum.inr (s.rules.length + i))) ∧
      ∀ w ∈ [s.equation.lhs, s.equation.rhs],
        evalWord (BlockComp s).subst (BlockScan (Keys s) s.rules.length w.length w) =
        (BlockScan (V := V) (Keys s) s.rules.length (evalWord s.subst w).length
          ((evalWord s.subst w).map Sum.inl)).filterMap (Sum.elim some (fun _ => none))
  run_interpretation : ∀ s t : State α V, Valid s →
    Relation.ReflTransGen next s t → Valid t ∧ interpret t = interpret s

private theorem phase_interpretation {α V : Type*} [DecidableEq α] [DecidableEq V] [Fintype V]
    (s t : State α V) (hs : Valid s) (h : Phase s t) :
    Valid t ∧ Decode t.rules (evalWord t.subst t.equation.lhs) =
      Decode s.rules (evalWord s.subst s.equation.lhs) := by
  let b := BlockComp (Cut s)
  let Γ := Alphabet b.equation
  obtain ⟨⟨hv, hc⟩, he⟩ := cut_effect s hs
  obtain ⟨⟨hb, _⟩, hd⟩ := block_effect (Cut s) hv hc
  have hΓ (a) (ha : a ∈ Γ) : Earlier b.rules.length a := by
    obtain ⟨x, hx, heq⟩ := List.mem_filterMap.mp (List.mem_toFinset.mp ha)
    cases x with
    | inl c =>
      have he : c = a := Option.some.inj heq
      subst c
      exact hb.2.1 _ hx
    | inr => cases heq
  change ∃ L₁ L₂ : Finset (Letter α), L₁ ⊆ Γ ∧ L₂ ⊆ Γ ∧ t = Round Γ L₂ (Round Γ L₁ b) at h
  obtain ⟨L₁, L₂, h₁, h₂, rfl⟩ := h
  obtain ⟨hv₁, hl, he₁⟩ := round_effect b Γ L₁ hb hΓ h₁
  obtain ⟨hv₂, _, he₂⟩ := round_effect (Round Γ L₁ b) Γ L₂ hv₁
    (fun a ha => (hΓ a ha).mono hl) h₂
  exact ⟨hv₂, he₂.trans (he₁.trans (hd.trans (congrArg (Decode s.rules) he)))⟩

/-- Recompression: the solution-guided nondeterministic machine with cutting,
block compression, and two partition/popping/pair-compression rounds per phase,
the direct residual check, and chronological straight-line interpretation.
The defining equations fix its transitions rather than merely describing
correct outputs. The input convention is a normalized nonerasing solution;
no length-minimality hypothesis or complexity bound is imposed.
Source: Jeż, arXiv:1203.3705v3, Definition 1 and Algorithms 1–7, §§2–3;
Jeż, ICALP 2017, §2. -/
def recompression {α V : Type*} [Fintype α]
    [DecidableEq α] [Fintype V] [DecidableEq V] : Procedure α V where
  next s t := ¬ Terminal s.equation ∧ Phase s t
  next_iff _ _ := Iff.rfl
  accepts s :=
    if s.equation.lhs.length ≤ 1 ∧ s.equation.rhs.length ≤ 1 then
      TerminalSat s.equation else false
  accepts_eq _ := rfl
  interpret s := Decode s.rules (evalWord s.subst s.equation.lhs)
  interpret_eq _ := rfl
  cut_blocks s hs := (cut_effect s hs).1
  pop_pairs s L R hs hd := (pop_effect s L R hs hd).1
  pair_effect s a b hs ha hb hne hc := by
    simpa only [scanLetters, List.length_map] using single_pair_effect s a b hs ha hb hne hc
  block_effect s hs hc := by
    simpa only [scanLetters, List.length_map] using (block_effect s hs hc).1
  run_interpretation s t hs h := by
    induction h with
    | refl => exact ⟨hs, rfl⟩
    | tail _ step ih =>
      obtain ⟨hv, he⟩ := phase_interpretation _ _ ih.1 step.2
      exact ⟨hv, he.trans ih.2⟩

end Cslib.AutomatedReasoning.StringConstraints.RecompressionWanted
