/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Languages.ContextFree.FirstFollow

/-!
# Tests for NULLABLE, FIRST, FOLLOW and predictive parsing tables

The grammar of Figure 6 of Lasser, Casinghino, Fisher and Roux (*A verified LL(1) parser
generator*, ITP 2019), with start symbol `X` and productions `X → a Y`, `X → Z c`, `Y → ε`,
`Z → b` and `Z → Y`: its `NULLABLE`, `FIRST` and `FOLLOW` sets, its conflict-free table, and the
hypotheses of a reduced grammar with an end marker. Then a reduced grammar with an end marker
whose table has a conflict: `S → A a`, `A → a` and `A → ε`. Last, the grammar `S → a`,
`U → A b`, `A → ε`, whose nonterminals `U` and `A` are unreachable, shows why the
characterization of `FOLLOW` assumes reachability.

The general simp lemmas are passed instantiated at the test grammars (`(g := fig6)`): `simp`
does not match them against the reduced symbol types of a grammar given by `abbrev`.
-/

public section

namespace Cslib.Language.FirstFollowTests

/-- Terminals of the test grammars, with `eof` as the end marker. -/
inductive Tm
  | a
  | b
  | c
  | eof
  deriving DecidableEq

/-- Nonterminals of the grammar of Figure 6. -/
inductive Nt
  | X
  | Y
  | Z
  deriving DecidableEq

open Tm Nt

/-- The grammar of Figure 6: `X → a Y | Z c`, `Y → ε`, `Z → b | Y`, with start symbol `X`. -/
abbrev fig6 : ContextFreeGrammar Tm where
  NT := Nt
  initial := X
  rules := {⟨X, [.terminal a, .nonterminal Y]⟩, ⟨X, [.nonterminal Z, .terminal c]⟩, ⟨Y, []⟩,
    ⟨Z, [.terminal b]⟩, ⟨Z, [.nonterminal Y]⟩}

theorem mem_fig6_rules {r : ContextFreeRule Tm Nt} :
    r ∈ fig6.rules ↔ r = ⟨X, [.terminal a, .nonterminal Y]⟩ ∨
      r = ⟨X, [.nonterminal Z, .terminal c]⟩ ∨ r = ⟨Y, []⟩ ∨ r = ⟨Z, [.terminal b]⟩ ∨
        r = ⟨Z, [.nonterminal Y]⟩ := by
  simp

/-- `NULLABLE = {Y, Z}`. -/
theorem nullableSet_fig6 :
    nullableSet fig6 = {Symbol.nonterminal Y, Symbol.nonterminal Z} := by
  apply Set.Subset.antisymm
  · refine OrderHom.lfp_le _ ?_
    rintro _ ⟨r, hr, rfl, hY⟩
    rcases mem_fig6_rules.mp hr with rfl | rfl | rfl | rfl | rfl <;> simp_all
  · have hY : Symbol.nonterminal Y ∈ nullableSet fig6 :=
      nonterminal_mem_nullableSet (g := fig6) (r := ⟨Y, []⟩) (by simp) (by simp)
    have hZ : Symbol.nonterminal Z ∈ nullableSet fig6 :=
      nonterminal_mem_nullableSet (g := fig6) (r := ⟨Z, [.nonterminal Y]⟩) (by simp)
        (by simpa using hY)
    rintro _ (rfl | rfl)
    · exact hY
    · exact hZ

/-- A closed assignment above `FIRST`. -/
def firstBound : Symbol Tm Nt → Set Tm
  | .terminal x => {x}
  | .nonterminal X => {a, b, c}
  | .nonterminal Y => ∅
  | .nonterminal Z => {b}

theorem firstSet_fig6_le : firstSet fig6 ≤ firstBound := by
  refine OrderHom.lfp_le _ ?_
  rintro s x (rfl | ⟨r, hr, rfl, p, s, q, hout, hp, hx⟩)
  · simp [firstBound]
  · rw [nullableSet_fig6] at hp
    rcases mem_fig6_rules.mp hr with rfl | rfl | rfl | rfl | rfl <;>
      rcases p with _ | ⟨p₁, _ | ⟨p₂, p⟩⟩ <;> aesop (add norm simp firstBound)

/-- `FIRST(Z) = {b}`. -/
theorem firstSet_fig6_Z : firstSet fig6 (Symbol.nonterminal Z : Symbol Tm Nt) = {b} := by
  apply Set.Subset.antisymm (fun x hx ↦ firstSet_fig6_le _ hx)
  rintro x rfl
  exact mem_firstSet_of_mem_firstOfForm (g := fig6) (r := ⟨Z, [.terminal b]⟩) (by simp)
    (by rw [firstOfForm_singleton, firstSet_terminal]; rfl)

/-- `FIRST(Y) = ∅`. -/
theorem firstSet_fig6_Y : firstSet fig6 (Symbol.nonterminal Y : Symbol Tm Nt) = ∅ :=
  Set.eq_empty_of_subset_empty fun _ hx ↦ firstSet_fig6_le _ hx

/-- `FIRST(X) = {a, b, c}`: `c` enters through the nullable `Z` in `X → Z c`. -/
theorem firstSet_fig6_X : firstSet fig6 (Symbol.nonterminal X : Symbol Tm Nt) = {a, b, c} := by
  apply Set.Subset.antisymm (fun x hx ↦ firstSet_fig6_le _ hx)
  have hZ : Symbol.nonterminal Z ∈ nullableSet fig6 := by simp [nullableSet_fig6]
  rintro _ (rfl | rfl | rfl)
  · exact mem_firstSet_of_mem_firstOfForm (g := fig6) (r := ⟨X, [.terminal a, .nonterminal Y]⟩)
      (by simp) (by simp [mem_firstOfForm_cons (g := fig6), firstSet_terminal (g := fig6)])
  · exact mem_firstSet_of_mem_firstOfForm (g := fig6) (r := ⟨X, [.nonterminal Z, .terminal c]⟩)
      (by simp) (by rw [mem_firstOfForm_cons, firstSet_fig6_Z]; exact Or.inl rfl)
  · exact mem_firstSet_of_mem_firstOfForm (g := fig6) (r := ⟨X, [.nonterminal Z, .terminal c]⟩)
      (by simp) (mem_firstOfForm_cons.mpr (Or.inr ⟨hZ, by
        rw [firstOfForm_singleton, firstSet_terminal]; rfl⟩))

/-- A closed assignment above `FOLLOW`, exact on the nonterminals. -/
def followBound : Symbol Tm Nt → Set Tm
  | .terminal _ => Set.univ
  | .nonterminal X => {eof}
  | .nonterminal Y => {c, eof}
  | .nonterminal Z => {c}

theorem followSet_fig6_le : followSet fig6 eof ≤ followBound := by
  have h₁ := @mem_firstOfForm_cons Tm fig6
  have h₂ := @firstSet_terminal Tm fig6
  have h₃ := @terminal_notMem_nullableSet Tm fig6
  have h₄ := @firstOfForm_nil Tm fig6
  refine OrderHom.lfp_le _ ?_
  rintro s x (⟨rfl, rfl⟩ | ⟨r, hr, α, β, hout, hx | ⟨hβ, hx⟩⟩)
  · simp [followBound]
  · rcases mem_fig6_rules.mp hr with rfl | rfl | rfl | rfl | rfl <;>
      rcases α with _ | ⟨α₁, _ | ⟨α₂, α⟩⟩ <;> aesop (add norm simp followBound)
  · rw [nullableSet_fig6] at hβ
    rcases mem_fig6_rules.mp hr with rfl | rfl | rfl | rfl | rfl <;>
      rcases α with _ | ⟨α₁, _ | ⟨α₂, α⟩⟩ <;> aesop (add norm simp followBound)

/-- `FOLLOW(X) = {$}`. -/
theorem followSet_fig6_X : followSet fig6 eof (Symbol.nonterminal X : Symbol Tm Nt) = {eof} := by
  apply Set.Subset.antisymm (fun x hx ↦ followSet_fig6_le _ hx)
  rintro x rfl
  exact eof_mem_followSet_initial

/-- `FOLLOW(Z) = {c}`. -/
theorem followSet_fig6_Z : followSet fig6 eof (Symbol.nonterminal Z : Symbol Tm Nt) = {c} := by
  apply Set.Subset.antisymm (fun x hx ↦ followSet_fig6_le _ hx)
  rintro x rfl
  exact mem_followSet_of_mem_firstOfForm (g := fig6) (eof := eof)
    (r := ⟨X, [.nonterminal Z, .terminal c]⟩) (by simp) (α := []) (β := [.terminal c]) rfl
    (by rw [firstOfForm_singleton, firstSet_terminal]; rfl)

/-- `FOLLOW(Y) = {c, $}`: from `Z → Y` and from `X → a Y`. -/
theorem followSet_fig6_Y :
    followSet fig6 eof (Symbol.nonterminal Y : Symbol Tm Nt) = {c, eof} := by
  apply Set.Subset.antisymm (fun x hx ↦ followSet_fig6_le _ hx)
  rintro _ (rfl | rfl)
  · exact mem_followSet_of_mem_followSet (g := fig6) (eof := eof) (r := ⟨Z, [.nonterminal Y]⟩)
      (by simp) (α := []) (β := []) rfl (by simp) (by rw [followSet_fig6_Z]; rfl)
  · exact mem_followSet_of_mem_followSet (g := fig6) (eof := eof)
      (r := ⟨X, [.terminal a, .nonterminal Y]⟩) (by simp) (α := [.terminal a]) (β := []) rfl
      (by simp) (by rw [followSet_fig6_X]; rfl)

/-- The table entry at `(Z, c)` is `Z → Y`, as in Figure 6. -/
theorem predictiveTable_fig6_Z_c :
    predictiveTable fig6 eof Z c = {⟨Z, [.nonterminal Y]⟩} := by
  ext r
  constructor
  · rintro ⟨hr, hA, h⟩
    rcases mem_fig6_rules.mp hr with rfl | rfl | rfl | rfl | rfl <;>
      simp_all [mem_firstOfForm_cons (g := fig6), firstSet_terminal (g := fig6),
        terminal_notMem_nullableSet (g := fig6)]
  · rintro rfl
    refine ⟨by simp, rfl, Or.inr ⟨by simp [nullableSet_fig6], ?_⟩⟩
    rw [followSet_fig6_Z]
    rfl

/-- The table of the grammar of Figure 6 has no conflicts. -/
theorem isConflictFree_fig6 : IsConflictFree fig6 eof := by
  rintro A x r₁ ⟨hr₁, hA₁, h₁⟩ r₂ ⟨hr₂, hA₂, h₂⟩
  rcases mem_fig6_rules.mp hr₁ with rfl | rfl | rfl | rfl | rfl <;>
    rcases mem_fig6_rules.mp hr₂ with rfl | rfl | rfl | rfl | rfl <;>
    subst hA₁ <;>
    simp_all [mem_firstOfForm_cons (g := fig6), firstSet_terminal (g := fig6),
      firstOfForm_nil (g := fig6), nullableSet_fig6, firstSet_fig6_Y, firstSet_fig6_Z,
      followSet_fig6_Z]

/-- The grammar of Figure 6 is reduced. -/
theorem isTrim_fig6 : IsTrim fig6 := by
  have hX : fig6.Produces [.nonterminal X] [.terminal a, .nonterminal Y] :=
    ⟨⟨X, [.terminal a, .nonterminal Y]⟩, by simp, ContextFreeRule.Rewrites.input_output⟩
  have hX' : fig6.Produces [.nonterminal X] [.nonterminal Z, .terminal c] :=
    ⟨⟨X, [.nonterminal Z, .terminal c]⟩, by simp, ContextFreeRule.Rewrites.input_output⟩
  have hY : fig6.Produces [.nonterminal Y] [] :=
    ⟨⟨Y, []⟩, by simp, ContextFreeRule.Rewrites.input_output⟩
  have hZ : fig6.Produces [.nonterminal Z] [.terminal b] :=
    ⟨⟨Z, [.terminal b]⟩, by simp, ContextFreeRule.Rewrites.input_output⟩
  intro A
  cases A with
  | X =>
    refine ⟨⟨[], [], by simpa using ContextFreeGrammar.Derives.refl _⟩, [a], ?_⟩
    exact hX.trans_derives (by simpa using (hY.append_left [.terminal a]).single)
  | Y => exact ⟨⟨[.terminal a], [], by simpa using hX.single⟩, [], hY.single⟩
  | Z => exact ⟨⟨[], [.terminal c], by simpa using hX'.single⟩, [b], hZ.single⟩

/-- The terminal `eof` is an end marker for the grammar of Figure 6. -/
theorem isEndMarker_fig6 : IsEndMarker fig6 eof := by
  simp [IsEndMarker]

/-- `Z` is nullable by the derivation `Z ⇒ Y ⇒ ε`, read through `mem_nullableSet_iff`. -/
theorem nullable_fig6_Z_of_derives : Symbol.nonterminal Z ∈ nullableSet fig6 := by
  rw [mem_nullableSet_iff]
  have hZ : fig6.Produces [.nonterminal Z] [.nonterminal Y] :=
    ⟨⟨Z, [.nonterminal Y]⟩, by simp, ContextFreeRule.Rewrites.input_output⟩
  have hY : fig6.Produces [.nonterminal Y] [] :=
    ⟨⟨Y, []⟩, by simp, ContextFreeRule.Rewrites.input_output⟩
  exact hZ.trans_derives hY.single

/-- `c ∈ FOLLOW(Z)` by the derivation `X $ ⇒ Z c $`, read through `mem_followSet_iff`. -/
theorem c_mem_followSet_fig6_Z_of_derives : c ∈ followSet fig6 eof (.nonterminal Z) := by
  rw [mem_followSet_iff fun A ↦ (isTrim_fig6 A).1]
  refine ⟨[], [.terminal eof], ?_⟩
  have h : fig6.Produces [.nonterminal X] [.nonterminal Z, .terminal c] :=
    ⟨⟨X, [.nonterminal Z, .terminal c]⟩, by simp, ContextFreeRule.Rewrites.input_output⟩
  simpa using (h.append_right [.terminal eof]).single

/-- `c ∈ FIRST(X)` by the derivation `X ⇒ Z c ⇒ Y c ⇒ c`, read through `mem_firstSet_iff`. -/
theorem c_mem_firstSet_fig6_X_of_derives : c ∈ firstSet fig6 (.nonterminal X) := by
  rw [mem_firstSet_iff]
  refine ⟨[], ?_⟩
  have hX : fig6.Produces [.nonterminal X] [.nonterminal Z, .terminal c] :=
    ⟨⟨X, [.nonterminal Z, .terminal c]⟩, by simp, ContextFreeRule.Rewrites.input_output⟩
  have hZ : fig6.Produces [.nonterminal Z] [.nonterminal Y] :=
    ⟨⟨Z, [.nonterminal Y]⟩, by simp, ContextFreeRule.Rewrites.input_output⟩
  have hY : fig6.Produces [.nonterminal Y] [] :=
    ⟨⟨Y, []⟩, by simp, ContextFreeRule.Rewrites.input_output⟩
  exact hX.trans_derives ((hZ.append_right [.terminal c]).trans_derives
    (by simpa using (hY.append_right [.terminal c]).single))

/-- Nonterminals of the grammar with a conflict. -/
inductive Nt₂
  | S
  | A
  deriving DecidableEq

/-- The grammar `S → A a`, `A → a | ε`, with start symbol `S`. -/
abbrev conflict : ContextFreeGrammar Tm where
  NT := Nt₂
  initial := .S
  rules := {⟨.S, [.nonterminal .A, .terminal a]⟩, ⟨.A, [.terminal a]⟩, ⟨.A, []⟩}

/-- The grammar `S → A a`, `A → a | ε` is reduced. -/
theorem isTrim_conflict : IsTrim conflict := by
  have hS : conflict.Produces [.nonterminal .S] [.nonterminal .A, .terminal a] :=
    ⟨⟨.S, [.nonterminal .A, .terminal a]⟩, by simp, ContextFreeRule.Rewrites.input_output⟩
  have hA : conflict.Produces [.nonterminal .A] [] :=
    ⟨⟨.A, []⟩, by simp, ContextFreeRule.Rewrites.input_output⟩
  intro B
  cases B with
  | S =>
    refine ⟨⟨[], [], by simpa using ContextFreeGrammar.Derives.refl _⟩, [a], ?_⟩
    exact hS.trans_derives (by simpa using (hA.append_right [.terminal a]).single)
  | A => exact ⟨⟨[], [.terminal a], by simpa using hS.single⟩, [], hA.single⟩

/-- The terminal `eof` is an end marker for `S → A a`, `A → a | ε`. -/
theorem isEndMarker_conflict : IsEndMarker conflict eof := by
  simp [IsEndMarker]

/-- In `S → A a`, `A → a | ε`, the entry at `(A, a)` holds both `A → a` (by `FIRST`) and
`A → ε` (by `FOLLOW(A) ∋ a`), so the table has a conflict. -/
theorem not_isConflictFree_conflict : ¬ IsConflictFree conflict eof := by
  intro h
  have ha : a ∈ firstOfForm conflict [.terminal a] := by
    rw [firstOfForm_singleton, firstSet_terminal]
    rfl
  have h₁ : (⟨.A, [.terminal a]⟩ : ContextFreeRule Tm Nt₂) ∈ predictiveTable conflict eof .A a :=
    ⟨by simp, rfl, Or.inl ha⟩
  have h₂ : (⟨.A, []⟩ : ContextFreeRule Tm Nt₂) ∈ predictiveTable conflict eof .A a :=
    ⟨by simp, rfl, Or.inr ⟨by simp, mem_followSet_of_mem_firstOfForm (g := conflict) (eof := eof)
      (r := ⟨.S, [.nonterminal .A, .terminal a]⟩) (by simp) (α := []) (β := [.terminal a]) rfl
      ha⟩⟩
  have := h .A a h₁ h₂
  simp at this

/-- Nonterminals of the grammar with unreachable nonterminals. -/
inductive Nt₃
  | S
  | U
  | A
  deriving DecidableEq

/-- The grammar `S → a`, `U → A b`, `A → ε`, with start symbol `S`: no derivation from `S`
reaches `U` or `A`. -/
abbrev unreachable : ContextFreeGrammar Tm where
  NT := Nt₃
  initial := .S
  rules := {⟨.S, [.terminal a]⟩, ⟨.U, [.nonterminal .A, .terminal b]⟩, ⟨.A, []⟩}

/-- The rules put `b` in `FOLLOW(A)`, through `U → A b`. -/
theorem b_mem_followSet_unreachable_A : b ∈ followSet unreachable eof (.nonterminal .A) :=
  mem_followSet_of_mem_firstOfForm (g := unreachable) (eof := eof)
    (r := ⟨.U, [.nonterminal .A, .terminal b]⟩) (by simp) (α := []) (β := [.terminal b]) rfl
    (by rw [firstOfForm_singleton, firstSet_terminal]; rfl)

/-- The only sentential forms derived from `S $` are `S $` and `a $`. -/
theorem derives_unreachable {γ : List (Symbol Tm unreachable.NT)}
    (h : unreachable.Derives [.nonterminal .S, .terminal eof] γ) :
    γ = [.nonterminal .S, .terminal eof] ∨ γ = [.terminal a, .terminal eof] := by
  induction h with
  | refl => exact Or.inl rfl
  | tail _ hp ih =>
    obtain ⟨r, hr, hrw⟩ := hp
    obtain ⟨p, q, h₁, rfl⟩ := hrw.exists_parts
    have hr' : r = ⟨.S, [.terminal a]⟩ ∨ r = ⟨.U, [.nonterminal .A, .terminal b]⟩ ∨
        r = ⟨.A, []⟩ := by simpa using hr
    rcases ih with ih | ih <;> rw [ih] at h₁ <;>
      rcases p with _ | ⟨p₁, _ | ⟨p₂, p⟩⟩ <;> rcases hr' with rfl | rfl | rfl <;> simp_all

/-- Without reachability the characterization of `FOLLOW` fails: `b ∈ FOLLOW(A)`, yet no
derivation `S $ ⇒* α A b β` exists. -/
theorem not_exists_derives_unreachable_A_b :
    ¬ ∃ α β : List (Symbol Tm unreachable.NT),
      unreachable.Derives [.nonterminal .S, .terminal eof]
        (α ++ [.nonterminal .A, .terminal b] ++ β) := by
  rintro ⟨α, β, h⟩
  have hA : (Symbol.nonterminal .A : Symbol Tm unreachable.NT) ∈
      α ++ [.nonterminal .A, .terminal b] ++ β := by simp
  rcases derives_unreachable h with h' | h' <;> rw [h'] at hA <;> simp at hA

end Cslib.Language.FirstFollowTests
