/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Computability.ContextFreeGrammar
public import Mathlib.Computability.DFA
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma

/-!
# Chomsky-Schützenberger theorem: every context-free language is a
homomorphic image of a Dyck language intersected with a regular language

This file defines the Dyck words `IsDyckWord` over `k` bracket pairs and the Dyck language
`dyckLanguage k`, and proves `chomsky_schutzenberger`: every context-free language is the image
of the intersection of a Dyck language with a regular language under a word homomorphism.

## Proof

Fix a grammar of the language. There is one bracket kind for each position in the right-hand
side of each rule. A derivation tree whose root uses a rule `A → s₀ ⋯ sₙ₋₁` is encoded as
`[₀ c₀ ]₀ ⋯ [ₙ₋₁ cₙ₋₁ ]ₙ₋₁`, where `[ⱼ` and `]ⱼ` are the brackets of position `j` of that rule
and `cⱼ` is the encoding of the subtree of `sⱼ` (empty when `sⱼ` is a terminal). The
homomorphism sends the opening bracket of a position holding a terminal to that terminal and
every other bracket to the empty word.

The regular language is a local language: it fixes which letters may start a word, which may
end it, which pairs of letters may be adjacent, and whether the empty word belongs to it; an
automaton remembering the last letter read recognizes it. Dyck words are first put in
first-return form `(a, true) :: (u ++ (a, false) :: v)`. Splitting a derived word along the
sentential forms of a derivation gives an encoding of the derivation, and encodings are Dyck
words in the regular language. Conversely, every Dyck word in the regular language decodes, by
induction on its length using its first-return form, into an encoding of a derivation from the
initial nonterminal.

## References

* N. Chomsky and M. P. Schützenberger, "The algebraic theory of context-free languages", in
  *Computer Programming and Formal Systems*, North-Holland, 1963, 118-161.
-/

@[expose] public section

namespace Cslib.ChomskySchutzenbergerWanted

/-- **Dyck words over $k$ bracket pairs.**
Fix $k \in \mathbb{N}$. The bracket alphabet has the letters $(i, \mathrm{open})$ and $(i,
\mathrm{close})$ for $i \in \{0, \dots, k-1\}$: the opening and the closing bracket of kind $i$. The
Dyck words over $k$ bracket pairs are the smallest set of words over this alphabet such that

- the empty word $\varepsilon$ is a Dyck word;
- if $w_1$ and $w_2$ are Dyck words, so is their concatenation $w_1 w_2$;
- if $w$ is a Dyck word and $i < k$, then $(i, \mathrm{open})\, w\, (i, \mathrm{close})$ is a Dyck
word.

Source: Chomsky and Schützenberger, "The algebraic theory of
context-free languages", in Computer Programming and Formal Systems,
North-Holland, 1963, 118-161. -/
public inductive IsDyckWord {k : ℕ} : List (Fin k × Bool) → Prop
  | nil : IsDyckWord []
  | append {w₁ w₂ : List (Fin k × Bool)} (h₁ : IsDyckWord w₁)
      (h₂ : IsDyckWord w₂) :
      IsDyckWord (w₁ ++ w₂)
  | wrap {i : Fin k} {w : List (Fin k × Bool)} (h : IsDyckWord w) :
      IsDyckWord ((i, true) :: w ++ [(i, false)])

/-- The Dyck language over `k` bracket pairs: all Dyck words.
Source: Chomsky and Schützenberger, "The algebraic theory of
context-free languages", in Computer Programming and Formal Systems,
North-Holland, 1963, 118-161. -/
public def dyckLanguage (k : ℕ) : Language (Fin k × Bool) :=
  {w | IsDyckWord w}

section Helpers

/-! ### Dyck words in first-return form -/

/-- Dyck words over an arbitrary bracket alphabet, in first-return form. -/
private inductive Dyck {α : Type*} : List (α × Bool) → Prop
  | nil : Dyck []
  | wrap (a : α) {u v : List (α × Bool)} :
      Dyck u → Dyck v → Dyck ((a, true) :: (u ++ (a, false) :: v))

private theorem Dyck.append {α : Type*} {u v : List (α × Bool)} (hu : Dyck u) (hv : Dyck v) :
    Dyck (u ++ v) := by
  induction hu with
  | nil => simpa using hv
  | wrap a h₁ _ _ ih => simpa using Dyck.wrap a h₁ ih

private theorem Dyck.map {α β : Type*} (f : α → β) {x : List (α × Bool)} (h : Dyck x) :
    Dyck (x.map (Prod.map f id)) := by
  induction h with
  | nil => exact Dyck.nil
  | wrap a _ _ ih₁ ih₂ => simpa using Dyck.wrap (f a) ih₁ ih₂

private theorem getLast?_wrap {α : Type*} (a b : α) (u v : List α) :
    (a :: (u ++ b :: v)).getLast? = (b :: v).getLast? := by
  rw [← List.cons_append, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]

private theorem Dyck.head {α : Type*} {x : List (α × Bool)} (h : Dyck x) :
    ∀ a ∈ x.head?, a.2 = true := by
  cases h <;> simp

private theorem Dyck.last {α : Type*} {x : List (α × Bool)} (h : Dyck x) :
    ∀ a ∈ x.getLast?, a.2 = false := by
  induction h with
  | nil => simp
  | wrap a _ hv _ ih =>
    rw [getLast?_wrap]
    rcases hv with _ | ⟨b, _, _⟩
    · simp
    · rw [List.getLast?_cons_cons]
      exact ih

private theorem isDyckWord_iff {k : ℕ} {x : List (Fin k × Bool)} : IsDyckWord x ↔ Dyck x := by
  constructor
  · intro h
    induction h with
    | nil => exact Dyck.nil
    | append _ _ ih₁ ih₂ => exact ih₁.append ih₂
    | wrap _ ih => simpa using Dyck.wrap _ ih Dyck.nil
  · intro h
    induction h with
    | nil => exact IsDyckWord.nil
    | wrap a _ _ ih₁ ih₂ => simpa using IsDyckWord.append (IsDyckWord.wrap (i := a) ih₁) ih₂

/-! ### Local languages are regular -/

open scoped Classical in
/-- The automaton remembering the last letter read (`some none` before the first letter,
`none` once a constraint failed). -/
private noncomputable def localDFA {α : Type*} (e : Prop) (F L : α → Prop) (A : α → α → Prop) :
    DFA α (Option (Option α)) where
  step s a := match s with
    | none => none
    | some none => if F a then some (some a) else none
    | some (some b) => if A b a then some (some a) else none
  start := some none
  accept := {s | (s = some none ∧ e) ∨ ∃ a, s = some (some a) ∧ L a}

private theorem localDFA_none {α : Type*} (e : Prop) (F L : α → Prop) (A : α → α → Prop)
    (w : List α) : (localDFA e F L A).evalFrom none w = none := by
  induction w with
  | nil => rfl
  | cons a w ih => rw [DFA.evalFrom_cons]; exact ih

private theorem localDFA_some {α : Type*} (e : Prop) (F L : α → Prop) (A : α → α → Prop)
    (b : α) (w : List α) :
    (localDFA e F L A).evalFrom (some (some b)) w ∈ (localDFA e F L A).accept ↔
      (b :: w).IsChain A ∧ L ((b :: w).getLast (List.cons_ne_nil _ _)) := by
  induction w generalizing b with
  | nil => simp [localDFA]
  | cons a w ih =>
    rw [DFA.evalFrom_cons, List.isChain_cons_cons, List.getLast_cons_cons]
    by_cases h : A b a
    · have : (localDFA e F L A).step (some (some b)) a = some (some a) := by simp [localDFA, h]
      rw [this, ih]
      simp [h]
    · have : (localDFA e F L A).step (some (some b)) a = none := by simp [localDFA, h]
      rw [this, localDFA_none]
      simp [localDFA, h]

private theorem localDFA_accepts {α : Type*} (e : Prop) (F L : α → Prop) (A : α → α → Prop) :
    (localDFA e F L A).accepts =
      {x | (x = [] → e) ∧ (∀ a ∈ x.head?, F a) ∧ (∀ a ∈ x.getLast?, L a) ∧ x.IsChain A} := by
  ext x
  change _ ↔ (x = [] → e) ∧ (∀ a ∈ x.head?, F a) ∧ (∀ a ∈ x.getLast?, L a) ∧ x.IsChain A
  rw [DFA.mem_accepts]
  cases x with
  | nil => simp [DFA.eval, localDFA]
  | cons a w =>
    change (localDFA e F L A).evalFrom (some none) (a :: w) ∈ _ ↔ _
    rw [DFA.evalFrom_cons]
    by_cases h : F a
    · have : (localDFA e F L A).step (some none) a = some (some a) := by simp [localDFA, h]
      rw [this, localDFA_some]
      simp [h, List.getLast?_eq_some_getLast (List.cons_ne_nil a w)]
      tauto
    · have : (localDFA e F L A).step (some none) a = none := by simp [localDFA, h]
      rw [this, localDFA_none]
      simp [localDFA, h]

/-! ### The bracket encoding of a grammar -/

variable {T : Type*}

/-- One bracket kind for each position in the right-hand side of each rule. -/
private abbrev Letter (g : ContextFreeGrammar T) : Type _ :=
  Σ r : {r // r ∈ g.rules}, Fin r.1.output.length

/-- The symbol at the position named by a bracket kind. -/
private def Letter.sym {g : ContextFreeGrammar T} (a : Letter g) : Symbol T g.NT :=
  a.1.1.output[a.2.1]

/-- The terminal word of a symbol, if it is a terminal. -/
private def termOf {N : Type*} : Symbol T N → List T
  | .terminal t => [t]
  | .nonterminal _ => []

/-- The homomorphism: an opening bracket produces the terminal at its position, if any. -/
private def img {g : ContextFreeGrammar T} : Letter g × Bool → List T
  | (a, true) => termOf a.sym
  | (_, false) => []

/-- What may follow an opening bracket. -/
private def OpenOK {g : ContextFreeGrammar T} (a : Letter g) (y : Letter g × Bool) : Prop :=
  (∀ t, a.sym = .terminal t → y = (a, false)) ∧
    ∀ B, a.sym = .nonterminal B →
      (y = (a, false) ∧ (⟨B, []⟩ : ContextFreeRule T g.NT) ∈ g.rules) ∨
        (y.2 = true ∧ y.1.2.1 = 0 ∧ y.1.1.1.input = B)

/-- What may follow a closing bracket. -/
private def CloseOK {g : ContextFreeGrammar T} (a : Letter g) (y : Letter g × Bool) : Prop :=
  (∀ h : a.2.1 + 1 < a.1.1.output.length, y = (⟨a.1, ⟨a.2.1 + 1, h⟩⟩, true)) ∧
    (a.1.1.output.length ≤ a.2.1 + 1 → y.2 = false)

/-- The allowed pairs of adjacent letters. -/
private def Adj {g : ContextFreeGrammar T} (x y : Letter g × Bool) : Prop :=
  (x.2 = true → OpenOK x.1 y) ∧ (x.2 = false → CloseOK x.1 y)

/-- The allowed last letters: closing brackets of the last position of a rule. -/
private def Final {g : ContextFreeGrammar T} (x : Letter g × Bool) : Prop :=
  x.2 = false ∧ x.1.2.1 + 1 = x.1.1.1.output.length

/-- The allowed first letters: opening brackets of the first position of a rule
for the initial nonterminal. -/
private def First (g : ContextFreeGrammar T) (x : Letter g × Bool) : Prop :=
  x.2 = true ∧ x.1.2.1 = 0 ∧ x.1.1.1.input = g.initial

/-- The regular side condition. -/
private def Reg (g : ContextFreeGrammar T) : Language (Letter g × Bool) :=
  {x | (x = [] → (⟨g.initial, []⟩ : ContextFreeRule T g.NT) ∈ g.rules) ∧
    (∀ a ∈ x.head?, First g a) ∧ (∀ a ∈ x.getLast?, Final a) ∧ x.IsChain Adj}

private theorem reg_eq (g : ContextFreeGrammar T) :
    Reg g = (localDFA ((⟨g.initial, []⟩ : ContextFreeRule T g.NT) ∈ g.rules) (First g) Final
      Adj).accepts :=
  (localDFA_accepts _ _ _ _).symm

/-- `Sfx g r j x`: `x` encodes derivations of the symbols of `r` from position `j` on. -/
private inductive Sfx (g : ContextFreeGrammar T) :
    {r // r ∈ g.rules} → ℕ → List (Letter g × Bool) → Prop
  | done (r : {r // r ∈ g.rules}) {j : ℕ} (h : r.1.output.length ≤ j) : Sfx g r j []
  | term (r : {r // r ∈ g.rules}) {j : ℕ} (hj : j < r.1.output.length) {t : T}
      (ht : r.1.output[j] = .terminal t) {x : List (Letter g × Bool)} (hx : Sfx g r (j + 1) x) :
      Sfx g r j ((⟨r, ⟨j, hj⟩⟩, true) :: ([] ++ (⟨r, ⟨j, hj⟩⟩, false) :: x))
  | nt (r : {r // r ∈ g.rules}) {j : ℕ} (hj : j < r.1.output.length) {B : g.NT}
      (hB : r.1.output[j] = .nonterminal B) (r' : {r // r ∈ g.rules}) (hr' : r'.1.input = B)
      {c x : List (Letter g × Bool)} (hc : Sfx g r' 0 c) (hx : Sfx g r (j + 1) x) :
      Sfx g r j ((⟨r, ⟨j, hj⟩⟩, true) :: (c ++ (⟨r, ⟨j, hj⟩⟩, false) :: x))

/-! ### Encodings are Dyck words in the regular language -/

/-- The invariant of encodings. -/
private def Inv {g : ContextFreeGrammar T} (r : {r // r ∈ g.rules}) (j : ℕ)
    (x : List (Letter g × Bool)) : Prop :=
  Dyck x ∧ x.IsChain Adj ∧ (x = [] → r.1.output.length ≤ j) ∧
    (∀ a ∈ x.head?, a.2 = true ∧ a.1.1 = r ∧ a.1.2.1 = j) ∧ (∀ a ∈ x.getLast?, Final a)

private theorem inv_close {g : ContextFreeGrammar T} {r : {r // r ∈ g.rules}} {j : ℕ}
    (hj : j < r.1.output.length) {x : List (Letter g × Bool)} (h : Inv r (j + 1) x) :
    ((⟨r, ⟨j, hj⟩⟩, false) :: x).IsChain Adj ∧
      ∀ a ∈ ((⟨r, ⟨j, hj⟩⟩, false) :: x).getLast?, Final a := by
  obtain ⟨-, hc, he, hh, hl⟩ := h
  rcases x with _ | ⟨⟨⟨r', j'⟩, b⟩, x⟩
  · have := he rfl
    simp only [List.isChain_singleton, List.getLast?_singleton, Option.mem_def,
      Option.some.injEq, forall_eq', Final, true_and]
    omega
  · simp only [List.head?_cons, Option.mem_def, Option.some.injEq, forall_eq'] at hh
    obtain ⟨rfl, rfl, hj'⟩ := hh
    refine ⟨List.isChain_cons_cons.2 ⟨⟨by simp, fun _ => ⟨fun h => ?_, fun h => ?_⟩⟩, hc⟩, ?_⟩
    · simp [Fin.ext_iff, hj']
    · have := j'.2
      simp only at h
      omega
    · rw [List.getLast?_cons_cons]
      exact hl

private theorem Sfx.inv {g : ContextFreeGrammar T} {r : {r // r ∈ g.rules}} {j : ℕ}
    {x : List (Letter g × Bool)} (h : Sfx g r j x) : Inv r j x := by
  induction h with
  | done r h => exact ⟨Dyck.nil, List.isChain_nil, fun _ => h, by simp, by simp⟩
  | term r hj ht hx ih =>
    have ⟨hc, hl⟩ := inv_close hj ih
    refine ⟨Dyck.wrap _ Dyck.nil ih.1, ?_, by simp, by simp, ?_⟩
    · refine List.isChain_cons_cons.2 ⟨⟨fun _ => ⟨fun _ _ => rfl, fun B hB => ?_⟩, by simp⟩, hc⟩
      simp [Letter.sym, ht] at hB
    · simpa using hl
  | @nt r j hj B hB r' hr' c x hc hx ihc ihx =>
    have ⟨hc', hl⟩ := inv_close hj ihx
    refine ⟨Dyck.wrap _ ihc.1 ihx.1, ?_, by simp, by simp, ?_⟩
    · rw [List.isChain_cons_split]
      refine ⟨List.isChain_cons.2 ⟨?_, List.isChain_append.2 ⟨ihc.2.1, List.isChain_singleton _,
        ?_⟩⟩, hc'⟩
      · intro y hy
        refine ⟨fun _ => ⟨fun t ht => ?_, fun B' hB' => ?_⟩, by simp⟩
        · simp [Letter.sym, hB] at ht
        · simp only [Letter.sym, hB, Symbol.nonterminal.injEq] at hB'
          subst hB'
          rcases c with _ | ⟨b, c⟩
          · left
            simp only [List.nil_append, List.head?_cons, Option.mem_def, Option.some.injEq] at hy
            refine ⟨hy.symm, ?_⟩
            have h0 := ihc.2.2.1 rfl
            obtain ⟨⟨B₀, out⟩, hmem⟩ := r'
            simp only [Nat.le_zero, List.length_eq_zero_iff] at h0 hr'
            subst h0 hr'
            exact hmem
          · right
            simp only [List.cons_append, List.head?_cons, Option.mem_def, Option.some.injEq] at hy
            subst hy
            obtain ⟨h1, h2, h3⟩ := ihc.2.2.2.1 b rfl
            exact ⟨h1, h3, h2 ▸ hr'⟩
      · intro l hl' y hy
        obtain ⟨h1, h2⟩ := ihc.2.2.2.2 l hl'
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
        subst hy
        refine ⟨fun h => by simp [h] at h1, fun _ => ⟨fun h => by omega, fun _ => rfl⟩⟩
    · rw [getLast?_wrap]
      exact hl

private theorem Sfx.mem_reg {g : ContextFreeGrammar T} {r : {r // r ∈ g.rules}}
    (hr : r.1.input = g.initial) {x : List (Letter g × Bool)} (h : Sfx g r 0 x) :
    Dyck x ∧ x ∈ Reg g := by
  obtain ⟨hD, hc, he, hh, hl⟩ := h.inv
  refine ⟨hD, fun h0 => ?_, fun a ha => ?_, hl, hc⟩
  · have := he h0
    obtain ⟨⟨B₀, out⟩, hmem⟩ := r
    simp only [Nat.le_zero, List.length_eq_zero_iff] at this hr
    subst this hr
    exact hmem
  · obtain ⟨h1, h2, h3⟩ := hh a ha
    exact ⟨h1, h3, h2 ▸ hr⟩

/-! ### From derivations to encodings -/

/-- `Good g s w`: the symbol `s` derives `w`, witnessed by an encoding for a nonterminal. -/
private def Good (g : ContextFreeGrammar T) : Symbol T g.NT → List T → Prop
  | .terminal t, w => w = [t]
  | .nonterminal B, w => ∃ r : {r // r ∈ g.rules}, r.1.input = B ∧
      ∃ x, Sfx g r 0 x ∧ (x.map img).flatten = w

/-- `Goods g u w`: `w` splits into words witnessed by `Good` for the symbols of `u`. -/
private inductive Goods (g : ContextFreeGrammar T) : List (Symbol T g.NT) → List T → Prop
  | nil : Goods g [] []
  | cons {s : Symbol T g.NT} {u : List (Symbol T g.NT)} {w₁ w₂ : List T} :
      Good g s w₁ → Goods g u w₂ → Goods g (s :: u) (w₁ ++ w₂)

private theorem Goods.split {g : ContextFreeGrammar T} {u v : List (Symbol T g.NT)} :
    ∀ {w : List T}, Goods g (u ++ v) w → ∃ w₁ w₂, w = w₁ ++ w₂ ∧ Goods g u w₁ ∧ Goods g v w₂ := by
  induction u with
  | nil => exact fun h => ⟨[], _, rfl, Goods.nil, h⟩
  | cons s u ih =>
    intro w h
    obtain _ | ⟨hs, hu⟩ := h
    obtain ⟨w₁, w₂, rfl, h₁, h₂⟩ := ih hu
    exact ⟨_, w₂, (List.append_assoc _ _ _).symm, Goods.cons hs h₁, h₂⟩

private theorem Goods.sfx {g : ContextFreeGrammar T} (r : {r // r ∈ g.rules}) {u w}
    (h : Goods g u w) :
    ∀ j, u = r.1.output.drop j → ∃ x, Sfx g r j x ∧ (x.map img).flatten = w := by
  induction h with
  | nil =>
    intro j hj
    exact ⟨[], Sfx.done r (List.drop_eq_nil_iff.1 hj.symm), rfl⟩
  | @cons s u w₁ w₂ hs _ ih =>
    intro j hj
    have hlt : j < r.1.output.length := by
      by_contra hle
      rw [List.drop_eq_nil_of_le (by omega)] at hj
      simp at hj
    rw [List.drop_eq_getElem_cons hlt, List.cons.injEq] at hj
    obtain ⟨x, hx, rfl⟩ := ih (j + 1) hj.2
    rcases s with t | B
    · refine ⟨_, Sfx.term r hlt hj.1.symm hx, ?_⟩
      simp only [Good] at hs
      subst hs
      simp [img, Letter.sym, ← hj.1, termOf]
    · obtain ⟨r', hr', c, hc, rfl⟩ := hs
      refine ⟨_, Sfx.nt r hlt hj.1.symm r' hr' hc hx, ?_⟩
      simp [img, Letter.sym, ← hj.1, termOf]

private theorem Goods.of_rewrites {g : ContextFreeGrammar T} {r : ContextFreeRule T g.NT}
    (hr : r ∈ g.rules) {u v : List (Symbol T g.NT)} (huv : r.Rewrites u v) :
    ∀ {w}, Goods g v w → Goods g u w := by
  induction huv with
  | head s =>
    intro w h
    obtain ⟨w₁, w₂, rfl, h₁, h₂⟩ := Goods.split h
    obtain ⟨x, hx, hxw⟩ := h₁.sfx ⟨r, hr⟩ 0 rfl
    exact Goods.cons ⟨⟨r, hr⟩, rfl, x, hx, hxw⟩ h₂
  | cons s _ ih =>
    intro w h
    obtain _ | ⟨hs, hu⟩ := h
    exact Goods.cons hs (ih hu)

private theorem goods_of_derives {g : ContextFreeGrammar T} {u : List (Symbol T g.NT)} {w : List T}
    (h : g.Derives u (w.map .terminal)) : Goods g u w := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl =>
    induction w with
    | nil => exact Goods.nil
    | cons t w ih => exact Goods.cons (s := .terminal t) (w₁ := [t]) rfl ih
  | head huv _ ih =>
    obtain ⟨r, hr, huv⟩ := huv
    exact Goods.of_rewrites hr huv ih

/-! ### From encodings to derivations -/

private theorem Sfx.derives {g : ContextFreeGrammar T} {r : {r // r ∈ g.rules}} {j : ℕ}
    {x : List (Letter g × Bool)} (h : Sfx g r j x) :
    g.Derives (r.1.output.drop j) ((x.map img).flatten.map .terminal) := by
  induction h with
  | done r h =>
    rw [List.drop_eq_nil_of_le h]
    exact ContextFreeGrammar.Derives.refl _
  | term r hj ht hx ih =>
    rw [List.drop_eq_getElem_cons hj, ht]
    simpa [img, Letter.sym, ht, termOf] using ih.append_left [.terminal _]
  | @nt r j hj B hB r' hr' c x hc hx ihc ihx =>
    rw [List.drop_eq_getElem_cons hj, hB]
    have h1 : g.Derives [.nonterminal B] ((c.map img).flatten.map .terminal) := by
      subst hr'
      exact (ContextFreeGrammar.Produces.single
        ⟨r'.1, r'.2, ContextFreeRule.Rewrites.input_output⟩).trans
        (by simpa using ihc)
    have := (h1.append_right (r.1.output.drop (j + 1))).trans
      (ihx.append_left ((c.map img).flatten.map .terminal))
    simpa [img, Letter.sym, hB, termOf] using this

/-! ### Decoding words of the Dyck language in the regular language -/

private theorem sfx_of_dyck {g : ContextFreeGrammar T} (n : ℕ) :
    ∀ x : List (Letter g × Bool), x.length ≤ n → Dyck x → x.IsChain Adj →
      ∀ (r : {r // r ∈ g.rules}) (j : ℕ), (∃ a ∈ x.head?, a.2 = true ∧ a.1.1 = r ∧ a.1.2.1 = j) →
        (∀ a ∈ x.getLast?, Final a) → Sfx g r j x := by
  induction n with
  | zero =>
    intro x hx _ _ r j hh _
    rw [List.length_eq_zero_iff.1 (Nat.le_zero.1 hx)] at hh
    simp at hh
  | succ n ih =>
    intro x hx hD hC r j hh hl
    obtain _ | @⟨a, u, v, hu, hv⟩ := hD
    · simp at hh
    obtain ⟨r₀, ⟨j₀, hj⟩⟩ := a
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq, exists_eq_left'] at hh
    obtain ⟨-, rfl, rfl⟩ := hh
    simp only [List.length_cons, List.length_append] at hx
    rw [List.isChain_cons_split] at hC
    obtain ⟨hC₁, hC₂⟩ := hC
    rw [List.isChain_cons, List.isChain_append] at hC₁
    obtain ⟨hop, hCu, -, hlast⟩ := hC₁
    -- the siblings to the right
    have hv' : Sfx g r₀ (j₀ + 1) v := by
      rcases v with _ | ⟨b, v'⟩
      · rw [getLast?_wrap] at hl
        have : j₀ + 1 = r₀.1.output.length := (hl _ rfl).2
        exact Sfx.done r₀ this.ge
      · have hb := hv.head b rfl
        have hC₂' := List.isChain_cons_cons.1 hC₂
        obtain ⟨hcl₁, hcl₂⟩ := hC₂'.1.2 rfl
        have hlt : j₀ + 1 < r₀.1.output.length := by
          by_contra hle
          simp [hcl₂ (by simp only; omega)] at hb
        have hbe := hcl₁ hlt
        refine ih _ (by simp only [List.length_cons] at hx ⊢; omega) hv
          hC₂'.2 r₀ (j₀ + 1) ⟨b, rfl, by subst hbe; exact ⟨rfl, rfl, rfl⟩⟩ ?_
        rw [getLast?_wrap, List.getLast?_cons_cons] at hl
        exact hl
    have hopen : ∀ y ∈ (u ++ [((⟨r₀, ⟨j₀, hj⟩⟩ : Letter g), false)]).head?,
        OpenOK (⟨r₀, ⟨j₀, hj⟩⟩ : Letter g) y :=
      fun y hy => (hop y hy).1 rfl
    rcases hs : r₀.1.output[j₀] with t | B
    · -- a terminal position: the content is empty
      rcases u with _ | ⟨b, u'⟩
      · exact Sfx.term r₀ hj hs hv'
      · have hb := hu.head b rfl
        have := (hopen b rfl).1 t hs
        simp [this] at hb
    · rcases u with _ | ⟨b, u'⟩
      · rcases (hopen _ rfl).2 B hs with ⟨-, hmem⟩ | ⟨h, -⟩
        · exact Sfx.nt r₀ hj hs ⟨_, hmem⟩ rfl (Sfx.done _ le_rfl) hv'
        · exact absurd h Bool.false_ne_true
      · have hb := hu.head b rfl
        rcases (hopen b rfl).2 B hs with ⟨h, -⟩ | ⟨-, h0, hin⟩
        · simp [h] at hb
        · refine Sfx.nt r₀ hj hs b.1.1 hin ?_ hv'
          refine ih _ (by simp only [List.length_cons] at hx ⊢; omega) hu hCu b.1.1 0
            ⟨b, rfl, hb, rfl, h0⟩ ?_
          intro l hl'
          have hl₂ := hu.last l hl'
          have hcl := (hlast l hl' _ rfl).2 hl₂
          refine ⟨hl₂, ?_⟩
          by_contra hne
          have := hcl.1 (by have := l.1.2.2; omega)
          simp at this

private theorem derives_of_mem {g : ContextFreeGrammar T} {x : List (Letter g × Bool)}
    (hD : Dyck x) (hR : x ∈ Reg g) :
    g.Derives [.nonterminal g.initial] ((x.map img).flatten.map .terminal) := by
  obtain ⟨he, hf, hl, hc⟩ := hR
  rcases x with _ | ⟨a, x⟩
  · exact ContextFreeGrammar.Produces.single ⟨_, he rfl, ContextFreeRule.Rewrites.input_output⟩
  · obtain ⟨h1, h2, h3⟩ := hf a rfl
    have hs := sfx_of_dyck _ _ le_rfl hD hc a.1.1 0 ⟨a, rfl, h1, rfl, h2⟩ hl
    rw [← h3]
    exact (ContextFreeGrammar.Produces.single
      ⟨a.1.1.1, a.1.1.2, ContextFreeRule.Rewrites.input_output⟩).trans (by simpa using hs.derives)

private theorem language_eq (g : ContextFreeGrammar T) :
    g.language = {y | ∃ x, Dyck x ∧ x ∈ Reg g ∧ (x.map img).flatten = y} := by
  ext y
  constructor
  · intro h
    obtain _ | ⟨hs, h'⟩ := goods_of_derives h
    obtain _ | _ := h'
    obtain ⟨r, hr, x, hx, rfl⟩ := hs
    exact ⟨x, (hx.mem_reg hr).1, (hx.mem_reg hr).2, by simp⟩
  · rintro ⟨x, hD, hR, rfl⟩
    exact derives_of_mem hD hR

end Helpers

/-- **The Chomsky–Schützenberger theorem.**
The following holds. Let $T$ be an alphabet and $L \subseteq T^*$ a context-free language. Then
there are $k \in \mathbb{N}$, a regular language $R$ over the alphabet of $k$ bracket pairs, and a
map $\varphi$ sending each bracket letter to a word over $T$, such that

$$L = \{\, \varphi(x_1) \varphi(x_2) \cdots \varphi(x_m) : x_1 x_2 \cdots x_m \in D_k \cap R \,\},$$

where $D_k$ is the Dyck language over $k$ bracket pairs. In other words, $L$ is the image of $D_k
\cap R$ under the word homomorphism extending $\varphi$.

Source: Chomsky and Schützenberger, "The algebraic theory of
context-free languages", in Computer Programming and Formal Systems,
North-Holland, 1963, 118-161. -/
public theorem chomsky_schutzenberger {T : Type*} {L : Language T}
    (hL : L.IsContextFree) :
    ∃ (k : ℕ) (R : Language (Fin k × Bool)) (φ : (Fin k × Bool) → List T),
      R.IsRegular ∧
        L = {y | ∃ x ∈ dyckLanguage k ⊓ R, (x.map φ).flatten = y} := by
  obtain ⟨g, rfl⟩ := hL
  let e := Fintype.equivFin (Letter g)
  let f : Fin (Fintype.card (Letter g)) × Bool → Letter g × Bool := Prod.map e.symm id
  refine ⟨Fintype.card (Letter g), List.map f ⁻¹' Reg g, img ∘ f, ?_, ?_⟩
  · rw [reg_eq, ← DFA.accepts_comap]
    exact Language.isRegular_iff.2 ⟨_, inferInstance, _, rfl⟩
  · have hfe : ∀ x : List (Letter g × Bool), (x.map (Prod.map e id)).map f = x := by
      intro x
      rw [List.map_map]
      exact List.map_id'' (fun p => by simp [f, Prod.map]) x
    rw [language_eq]
    ext y
    constructor
    · rintro ⟨x, hD, hR, rfl⟩
      refine ⟨x.map (Prod.map e id), ⟨isDyckWord_iff.2 (hD.map e), ?_⟩, ?_⟩
      · change (x.map (Prod.map e id)).map f ∈ Reg g
        rw [hfe]
        exact hR
      · rw [← List.map_map, hfe]
    · rintro ⟨x, ⟨hD, hR⟩, rfl⟩
      exact ⟨x.map f, (isDyckWord_iff.1 hD).map e.symm, hR, by rw [List.map_map]⟩

end Cslib.ChomskySchutzenbergerWanted
