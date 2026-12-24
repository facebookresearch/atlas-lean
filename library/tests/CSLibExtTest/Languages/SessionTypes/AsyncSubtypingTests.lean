/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Languages.SessionTypes.AsyncSubtyping

/-!
# Asynchronous subtyping of binary session types: tests

Unfolding (componentwise under choices, substitution under binders, free variables, unguarded
recursion); input contexts (well-formed and ill-formed hole numberings, filling); and
asynchronous subtyping: the output anticipation example, the recursive example of Section 2.3 of
the source with its infinite subtyping relation, covariance of outputs and contravariance of
inputs with their failures, a type with no unfolding to `end`, and the readings of repeated
labels, recursion variables and unguarded recursion.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.SessionTypes.AsyncSubtypingTests

open BinarySessionType

/-- Labels for the examples. -/
inductive Lab where
  | l : Lab
  | l₁ : Lab
  | l₂ : Lab
  | a : Lab
  | b : Lab
deriving DecidableEq

/-- Binary session types of the examples. -/
abbrev Ty := BinarySessionType Lab

/-- The output selection with one labelled continuation. -/
def sel1 (k : Lab) (T : Ty) : Ty :=
  .choice true (.cons k T .nil)

/-- The input branching with one labelled continuation. -/
def bra1 (k : Lab) (T : Ty) : Ty :=
  .choice false (.cons k T .nil)

/-- The output selection with two labelled continuations. -/
def sel2 (k₁ : Lab) (T₁ : Ty) (k₂ : Lab) (T₂ : Ty) : Ty :=
  .choice true (.cons k₁ T₁ (.cons k₂ T₂ .nil))

/-- The input branching with two labelled continuations. -/
def bra2 (k₁ : Lab) (T₁ : Ty) (k₂ : Lab) (T₂ : Ty) : Ty :=
  .choice false (.cons k₁ T₁ (.cons k₂ T₂ .nil))

/-! ## Unfolding -/

/-- `μt.⊕{a : t}`. -/
def loopA : Ty :=
  .mu (sel1 .a (.var 0))

-- One-step unfolding substitutes the recursion for its variable.
example : unfoldOne loopA = sel1 .a loopA := by decide

-- Unfolding acts componentwise under choices.
example : unfoldOne (bra1 .b loopA) = bra1 .b (sel1 .a loopA) := by decide

-- A second step unfolds again inside the continuation.
example : unfoldN 2 loopA = sel1 .a (sel1 .a loopA) := by decide

-- A free variable under the removed binder is lowered: `μt.s` unfolds to `s`.
example : unfoldOne (.mu (.var 1) : Ty) = .var 0 := by decide

-- The substituted recursion is lifted under binders: `μx.μy.x` unfolds to `μy.μx.μy'.x`.
example : unfoldOne (.mu (.mu (.var 1)) : Ty) = .mu (.mu (.mu (.var 1))) := by decide

-- `end` and recursion variables are fixed.
example : unfoldOne (.end : Ty) = .end := rfl
example : unfoldOne (.var 3 : Ty) = .var 3 := rfl

/-- Unguarded recursion `μt.t` is fixed by every unfolding. -/
theorem unfoldN_mu_var_zero (n : ℕ) : unfoldN n (.mu (.var 0) : Ty) = .mu (.var 0) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [unfoldN_succ, ih]; rfl

/-! ## Input contexts -/

/-- The input context `&{l₁ : []¹, l₂ : []²}` of the source's examples. -/
def ctx12 : InputContext Lab :=
  .branch (.cons .l₁ (.hole 1) (.cons .l₂ (.hole 2) .nil))

example : ctx12.holes = [1, 2] := rfl

example : ctx12.WellFormed := ⟨2, by decide, by decide⟩

-- The larger input context `&{l₁ : &{a : []¹}, l₂ : []²}` of the source.
example : (InputContext.branch (.cons .l₁ (.branch (.cons .a (.hole 1) .nil))
    (.cons .l₂ (.hole 2) .nil)) : InputContext Lab).WellFormed := ⟨2, by decide, by decide⟩

-- Holes may be numbered in any order from left to right.
example : (InputContext.branch (.cons .l₁ (.hole 2) (.cons .l₂ (.hole 1) .nil)) :
    InputContext Lab).WellFormed := ⟨2, by decide, by decide⟩

/-- A context whose holes are not numbered `1, …, m` is not well formed. -/
theorem not_wellFormed_of_holes {A : InputContext Lab}
    (h : ∀ m, 1 ≤ m → A.holes.length = m → ¬ A.holes.Perm (List.range' 1 m)) :
    ¬ A.WellFormed := by
  rintro ⟨m, hm, hp⟩
  exact h m hm (by simpa using hp.length_eq) hp

-- The only hole is numbered `2`.
example : ¬ (InputContext.hole 2 : InputContext Lab).WellFormed :=
  not_wellFormed_of_holes fun m _ hlen => by
    simp only [InputContext.holes, List.length_singleton] at hlen
    subst hlen
    decide

-- A hole numbered `0`.
example : ¬ (InputContext.hole 0 : InputContext Lab).WellFormed :=
  not_wellFormed_of_holes fun m _ hlen => by
    simp only [InputContext.holes, List.length_singleton] at hlen
    subst hlen
    decide

-- Two holes numbered `1`.
example : ¬ (InputContext.branch (.cons .l₁ (.hole 1) (.cons .l₂ (.hole 1) .nil)) :
    InputContext Lab).WellFormed :=
  not_wellFormed_of_holes fun m _ hlen => by
    simp only [InputContext.holes, InputContext.Branches.holes, List.cons_append,
      List.nil_append, List.append_nil, List.length_cons, List.length_nil] at hlen
    subst hlen
    decide

-- No hole at all: an empty input branching.
example : ¬ (InputContext.branch .nil : InputContext Lab).WellFormed :=
  not_wellFormed_of_holes fun m hm hlen => by
    simp only [InputContext.holes, InputContext.Branches.holes, List.length_nil] at hlen
    omega

-- Filling `&{l₁ : []¹, l₂ : []²}` with `⊕{l : T₁}` and `⊕{l : T₂}`, as in the source.
example (T₁ T₂ : Ty) :
    ctx12.fill (fun k => if k = 1 then sel1 .l T₁ else sel1 .l T₂) =
      bra2 .l₁ (sel1 .l T₁) .l₂ (sel1 .l T₂) :=
  rfl

/-! ## Asynchronous subtyping -/

example : AsyncSubtype (.end : Ty) .end :=
  AsyncSubtype.refl _

/-- Output anticipation: `⊕{l : &{l₁ : T₁, l₂ : T₂}} ≤ &{l₁ : ⊕{l : T₁}, l₂ : ⊕{l : T₂}}`, with
the input context `&{l₁ : []¹, l₂ : []²}`. -/
theorem output_anticipation (T₁ T₂ : Ty) :
    AsyncSubtype (sel1 .l (bra2 .l₁ T₁ .l₂ T₂)) (bra2 .l₁ (sel1 .l T₁) .l₂ (sel1 .l T₂)) := by
  refine AsyncSubtype.coind (fun T S => T = sel1 .l (bra2 .l₁ T₁ .l₂ T₂) ∧
    S = bra2 .l₁ (sel1 .l T₁) .l₂ (sel1 .l T₂)) ?_ ⟨rfl, rfl⟩
  rintro T S ⟨rfl, rfl⟩
  refine ⟨(fun h => by cases h), fun branches h => ?_, (fun _ h => by cases h),
    (fun _ h => by cases h)⟩
  cases h
  refine ⟨0, ctx12, fun k => if k = 1 then .cons .l T₁ .nil else .cons .l T₂ .nil,
    ⟨2, by decide, by decide⟩, rfl, ?_, ?_⟩
  · intro k hk label hlabel
    simp only [ctx12, InputContext.holes, InputContext.Branches.holes, List.cons_append,
      List.nil_append, List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hk
    simp only [RecType.Branches.labels, RecType.Branches.entries, List.map_cons,
      List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hlabel
    rcases hk with rfl | rfl <;> simp [hlabel, RecType.Branches.labels, RecType.Branches.entries]
  · intro label T' hmem
    simp only [RecType.Branches.entries, List.mem_cons, Prod.mk.injEq, List.not_mem_nil,
      or_false] at hmem
    obtain ⟨rfl, rfl⟩ := hmem
    refine ⟨fun k => if k = 1 then T₁ else T₂, ?_, Or.inr (AsyncSubtype.refl _)⟩
    intro k hk
    simp only [ctx12, InputContext.holes, InputContext.Branches.holes, List.cons_append,
      List.nil_append, List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl <;> simp [RecType.Branches.entries]

/-! ### The recursive example of Section 2.3 of the source -/

/-- `T = μt.&{l : ⊕{l : t}}`. -/
def recT : Ty :=
  .mu (bra1 .l (sel1 .l (.var 0)))

/-- `S = μt.&{l : &{l : ⊕{l : t}}}`. -/
def recS : Ty :=
  .mu (bra1 .l (bra1 .l (sel1 .l (.var 0))))

/-- `k` input branchings with the label `l` around a type. -/
def inputs : ℕ → Ty → Ty
  | 0, X => X
  | k + 1, X => bra1 .l (inputs k X)

/-- `k` input branchings with the label `l` around the hole numbered `1`. -/
def inputsCtx : ℕ → InputContext Lab
  | 0 => .hole 1
  | k + 1 => .branch (.cons .l (inputsCtx k) .nil)

theorem inputs_add (k m : ℕ) (X : Ty) : inputs k (inputs m X) = inputs (k + m) X := by
  induction k with
  | zero => simp [inputs]
  | succ k ih =>
    rw [show k + 1 + m = (k + m) + 1 by omega]
    simp only [inputs, ih]

theorem inputsCtx_holes (k : ℕ) : (inputsCtx k).holes = [1] := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [inputsCtx, InputContext.holes, InputContext.Branches.holes, List.append_nil]
    exact ih

theorem inputsCtx_wellFormed (k : ℕ) : (inputsCtx k).WellFormed :=
  ⟨1, le_rfl, by rw [inputsCtx_holes]; rfl⟩

theorem inputsCtx_fill (k : ℕ) (f : ℕ → Ty) : (inputsCtx k).fill f = inputs k (f 1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [inputsCtx, InputContext.fill, InputContext.Branches.fill, inputs, bra1]
    rw [ih]

theorem unfoldOne_inputs (k : ℕ) (X : Ty) :
    unfoldOne (inputs k X) = inputs k (unfoldOne X) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change RecType.choice false (.cons .l (unfoldOne (inputs k X)) .nil) = _
    rw [ih]
    rfl

theorem unfoldOne_recS : unfoldOne recS = inputs 2 (sel1 .l recS) := by
  decide

/-- The pairs `(T, &ᵏ S)`, `(&{l : ⊕{l : T}}, &ᵏ S)`, `(⊕{l : T}, &ᵏ S)` and
`(⊕{l : T}, &ᵏ ⊕{l : S})` for `k ≥ 0`, where `&ᵏ X` is `X` under `k` input branchings with the
label `l`: they contain the pairs listed in Section 2.3 of the source. -/
def recRel (U V : Ty) : Prop :=
  (∃ k, U = recT ∧ V = inputs k recS) ∨
  (∃ k, U = bra1 .l (sel1 .l recT) ∧ V = inputs k recS) ∨
  (∃ k, U = sel1 .l recT ∧ V = inputs k recS) ∨
  (∃ k, U = sel1 .l recT ∧ V = inputs k (sel1 .l recS))

theorem mem_entries_single {k k' : Lab} {T T' : Ty} :
    (k', T') ∈ (RecType.Branches.cons k T .nil : BinarySessionType.Branches Lab).entries ↔
      k' = k ∧ T' = T := by
  simp [RecType.Branches.entries]

theorem mem_labels_single {k k' : Lab} {T : Ty} :
    k' ∈ (RecType.Branches.cons k T .nil : BinarySessionType.Branches Lab).labels ↔ k' = k := by
  simp [RecType.Branches.labels, RecType.Branches.entries]

theorem isAsyncSubtypingRelation_recRel : IsAsyncSubtypingRelation recRel := by
  rintro U V (⟨k, rfl, rfl⟩ | ⟨k, rfl, rfl⟩ | ⟨k, rfl, rfl⟩ | ⟨k, rfl, rfl⟩)
  · refine ⟨(fun h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h),
      fun body h => ?_⟩
    cases h
    exact Or.inr (Or.inl ⟨k, rfl, rfl⟩)
  · refine ⟨(fun h => by cases h), (fun _ h => by cases h), fun branches h => ?_,
      (fun _ h => by cases h)⟩
    cases h
    cases k with
    | zero =>
      refine ⟨1, .cons .l (bra1 .l (sel1 .l recS)) .nil, by decide, ?_, ?_⟩
      · intro label hlabel
        exact mem_labels_single.2 (mem_labels_single.1 hlabel)
      · intro label S' hmem
        obtain ⟨rfl, rfl⟩ := mem_entries_single.1 hmem
        exact ⟨sel1 .l recT, mem_entries_single.2 ⟨rfl, rfl⟩,
          Or.inr (Or.inr (Or.inr ⟨1, rfl, rfl⟩))⟩
    | succ k =>
      refine ⟨0, .cons .l (inputs k recS) .nil, rfl, ?_, ?_⟩
      · intro label hlabel
        exact mem_labels_single.2 (mem_labels_single.1 hlabel)
      · intro label S' hmem
        obtain ⟨rfl, rfl⟩ := mem_entries_single.1 hmem
        exact ⟨sel1 .l recT, mem_entries_single.2 ⟨rfl, rfl⟩,
          Or.inr (Or.inr (Or.inl ⟨k, rfl, rfl⟩))⟩
  · refine ⟨(fun h => by cases h), fun branches h => ?_, (fun _ h => by cases h),
      (fun _ h => by cases h)⟩
    cases h
    refine ⟨1, inputsCtx (k + 2), fun _ => .cons .l recS .nil, inputsCtx_wellFormed _, ?_,
      fun _ _ label hlabel => mem_labels_single.2 (mem_labels_single.1 hlabel), ?_⟩
    · rw [inputsCtx_fill, unfoldN_succ, unfoldN_zero, unfoldOne_inputs, unfoldOne_recS,
        inputs_add]
      rfl
    · intro label T' hmem
      obtain ⟨rfl, rfl⟩ := mem_entries_single.1 hmem
      refine ⟨fun _ => recS, fun _ _ => mem_entries_single.2 ⟨rfl, rfl⟩, ?_⟩
      rw [inputsCtx_fill]
      exact Or.inl ⟨k + 2, rfl, rfl⟩
  · refine ⟨(fun h => by cases h), fun branches h => ?_, (fun _ h => by cases h),
      (fun _ h => by cases h)⟩
    cases h
    refine ⟨0, inputsCtx k, fun _ => .cons .l recS .nil, inputsCtx_wellFormed _, ?_,
      fun _ _ label hlabel => mem_labels_single.2 (mem_labels_single.1 hlabel), ?_⟩
    · rw [inputsCtx_fill, unfoldN_zero]
      rfl
    · intro label T' hmem
      obtain ⟨rfl, rfl⟩ := mem_entries_single.1 hmem
      refine ⟨fun _ => recS, fun _ _ => mem_entries_single.2 ⟨rfl, rfl⟩, ?_⟩
      rw [inputsCtx_fill]
      exact Or.inl ⟨k, rfl, rfl⟩

/-- `μt.&{l : ⊕{l : t}} ≤ μt.&{l : &{l : ⊕{l : t}}}` (Section 2.3 of the source). -/
theorem recT_asyncSubtype_recS : AsyncSubtype recT recS :=
  ⟨recRel, isAsyncSubtypingRelation_recRel, Or.inl ⟨0, rfl, rfl⟩⟩

/-! ### Covariance of outputs and contravariance of inputs -/

-- A subtype may offer fewer outputs: `⊕{a : end} ≤ ⊕{a : end, b : end}`.
example : AsyncSubtype (sel1 .a .end) (sel2 .a .end .b .end) := by
  refine AsyncSubtype.coind (fun T S => T = sel1 .a .end ∧ S = sel2 .a .end .b .end) ?_
    ⟨rfl, rfl⟩
  rintro T S ⟨rfl, rfl⟩
  refine ⟨(fun h => by cases h), fun branches h => ?_, (fun _ h => by cases h),
    (fun _ h => by cases h)⟩
  cases h
  refine ⟨0, .hole 1, fun _ => .cons .a .end (.cons .b .end .nil), ⟨1, le_rfl, by decide⟩, rfl,
    ?_, ?_⟩
  · intro k _ label hlabel
    rw [mem_labels_single] at hlabel
    subst hlabel
    simp [RecType.Branches.labels, RecType.Branches.entries]
  · intro label T' hmem
    obtain ⟨rfl, rfl⟩ := mem_entries_single.1 hmem
    exact ⟨fun _ => .end, fun _ _ => by simp [RecType.Branches.entries],
      Or.inr (AsyncSubtype.refl _)⟩

-- A subtype may accept more inputs: `&{a : end, b : end} ≤ &{a : end}`.
example : AsyncSubtype (bra2 .a .end .b .end) (bra1 .a .end) := by
  refine AsyncSubtype.coind (fun T S => T = bra2 .a .end .b .end ∧ S = bra1 .a .end) ?_
    ⟨rfl, rfl⟩
  rintro T S ⟨rfl, rfl⟩
  refine ⟨(fun h => by cases h), (fun _ h => by cases h), fun branches h => ?_,
    (fun _ h => by cases h)⟩
  cases h
  refine ⟨0, .cons .a .end .nil, rfl, ?_, ?_⟩
  · intro label hlabel
    rw [mem_labels_single] at hlabel
    subst hlabel
    simp [RecType.Branches.labels, RecType.Branches.entries]
  · intro label S' hmem
    obtain ⟨rfl, rfl⟩ := mem_entries_single.1 hmem
    exact ⟨.end, by simp [RecType.Branches.entries], Or.inr (AsyncSubtype.refl _)⟩

theorem unfoldN_sel1_end (n : ℕ) (k : Lab) : unfoldN n (sel1 k .end) = sel1 k .end := by
  induction n with
  | zero => rfl
  | succ n ih => rw [unfoldN_succ, ih]; rfl

theorem unfoldN_bra1_end (n : ℕ) (k : Lab) : unfoldN n (bra1 k .end) = bra1 k .end := by
  induction n with
  | zero => rfl
  | succ n ih => rw [unfoldN_succ, ih]; rfl

-- A subtype may not offer an output the supertype lacks: `⊕{a : end} ≰ ⊕{b : end}`.
example : ¬ AsyncSubtype (sel1 .a .end) (sel1 .b .end) := by
  rintro ⟨R, hR, hTS⟩
  obtain ⟨n, A, selections, -, hS, hlabels, -⟩ := (hR _ _ hTS).2.1 _ rfl
  rw [unfoldN_sel1_end] at hS
  cases A with
  | hole j =>
    simp only [InputContext.fill, sel1, RecType.choice.injEq, true_and] at hS
    have := hlabels j (by simp [InputContext.holes]) .a (mem_labels_single.2 rfl)
    rw [← hS, mem_labels_single] at this
    cases this
  | branch _ => cases hS

-- A subtype must accept every input the supertype offers: `&{a : end} ≰ &{b : end}`.
example : ¬ AsyncSubtype (bra1 .a .end) (bra1 .b .end) := by
  rintro ⟨R, hR, hTS⟩
  obtain ⟨n, branches', hS, hlabels, -⟩ := (hR _ _ hTS).2.2.1 _ rfl
  rw [unfoldN_bra1_end] at hS
  simp only [bra1, RecType.choice.injEq, true_and] at hS
  subst hS
  have := hlabels .b (mem_labels_single.2 rfl)
  rw [mem_labels_single] at this
  cases this

-- `end` is not a subtype of a type that never unfolds to `end`: `end ≰ ⊕{a : end}`.
example : ¬ AsyncSubtype (.end : Ty) (sel1 .a .end) := by
  rintro ⟨R, hR, hTS⟩
  obtain ⟨n, hn⟩ := (hR _ _ hTS).1 rfl
  rw [unfoldN_sel1_end] at hn
  cases hn

/-! ### Repeated labels, recursion variables and unguarded recursion -/

-- A type with a repeated label is an asynchronous subtype of itself.
example : AsyncSubtype (sel2 .a .end .a (sel1 .b .end)) (sel2 .a .end .a (sel1 .b .end)) :=
  AsyncSubtype.refl _

-- No clause applies to a recursion variable on the left.
example (S : Ty) : AsyncSubtype (.var 0) S := by
  refine ⟨fun U V => U = .var 0 ∧ V = S, ?_, rfl, rfl⟩
  rintro U V ⟨rfl, rfl⟩
  exact ⟨(fun h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h),
    (fun _ h => by cases h)⟩

-- Unguarded recursion `μt.t` on the left unfolds to itself, so it is below every type.
example (S : Ty) : AsyncSubtype (.mu (.var 0)) S := by
  refine ⟨fun U V => U = .mu (.var 0) ∧ V = S, ?_, rfl, rfl⟩
  rintro U V ⟨rfl, rfl⟩
  refine ⟨(fun h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h), fun body h => ?_⟩
  cases h
  exact ⟨rfl, rfl⟩

end Cslib.SessionTypes.AsyncSubtypingTests
