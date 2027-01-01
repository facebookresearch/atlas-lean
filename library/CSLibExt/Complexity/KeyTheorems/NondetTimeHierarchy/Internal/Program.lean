/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Cslib.Computability.Languages.RegularLanguage
public import Mathlib.Basic.Sign.Defs
public import Mathlib.Logic.Relation
import CSLibExt.Computability.Languages.Finite

/-! # Regular programs over finitely many tapes -/

@[expose] public section

namespace Cslib.Complexity.NondetTimeHierarchy.Internal

open scoped Computability

/-! ### Tapes relative to their head -/

-- Write the first component at the head, then move the head by the second component.
def put {Γ : Type} (x : Γ × SignType) (t : ℤ → Γ) : ℤ → Γ :=
  fun z ↦ Function.update t 0 x.1 (z + (x.2 : ℤ))

theorem put_self {Γ : Type} (t : ℤ → Γ) (d : SignType) :
    put (t 0, d) t = fun z ↦ t (z + (d : ℤ)) := by
  funext z
  simp [put]

@[simp] theorem put_same {Γ : Type} (t : ℤ → Γ) : put (t 0, 0) t = t := by
  simp [put_self]

section Tape

variable {Γ : Type} [Inhabited Γ]

-- The tape whose cells left of the head are `l`, nearest first, and whose cells from the head
-- rightwards are `r`; all other cells are blank.
def tp (l r : List Γ) : ℤ → Γ
  | .ofNat n => r.getD n default
  | .negSucc n => l.getD n default

@[simp] theorem tp_zero (l r : List Γ) : tp l r 0 = r.headD default := by
  cases r <;> rfl

theorem tp_nil : tp ([] : List Γ) [] = fun _ ↦ default := by
  funext z
  cases z <;> rfl

@[simp] theorem put_right (l r : List Γ) (x : Γ) : put (x, 1) (tp l r) = tp (x :: l) r.tail := by
  funext z
  rcases z with n | n
  · have h : Int.ofNat n + ((1 : SignType) : ℤ) = Int.ofNat (n + 1) := by simp
    have h0 : Int.ofNat (n + 1) ≠ 0 := by simp only [ne_eq, Int.ofNat_eq_natCast]; omega
    simp only [put, h, Function.update_of_ne h0]
    cases r <;> simp [tp]
  · cases n with
    | zero => simp [put, tp]
    | succ n =>
      have h : Int.negSucc (n + 1) + ((1 : SignType) : ℤ) = Int.negSucc n := by
        simp only [SignType.coe_one]; omega
      have h0 : Int.negSucc n ≠ 0 := by simp
      simp only [put, h, Function.update_of_ne h0]
      simp [tp]

private theorem put_left (l r : List Γ) (x : Γ) :
    put (x, -1) (tp l r) = tp l.tail (l.headD default :: x :: r.tail) := by
  funext z
  rcases z with n | n
  · rcases n with _ | _ | n
    · have h : Int.ofNat 0 + ((-1 : SignType) : ℤ) = Int.negSucc 0 := by simp
      have h0 : Int.negSucc 0 ≠ 0 := by simp
      simp only [put, h, Function.update_of_ne h0]
      cases l <;> simp [tp]
    · simp [put, tp]
    · have h : Int.ofNat (n + 1 + 1) + ((-1 : SignType) : ℤ) = Int.ofNat (n + 1) := by simp
      have h0 : Int.ofNat (n + 1) ≠ 0 := by simp only [ne_eq, Int.ofNat_eq_natCast]; omega
      simp only [put, h, Function.update_of_ne h0]
      cases r <;> simp [tp]
  · have h : Int.negSucc n + ((-1 : SignType) : ℤ) = Int.negSucc (n + 1) := by
      simp only [SignType.coe_neg_one]; omega
    have h0 : Int.negSucc (n + 1) ≠ 0 := by simp
    simp only [put, h, Function.update_of_ne h0]
    cases l <;> simp [tp]

-- The tape whose cells from the head leftwards are `a` and whose cells right of the head are `r`.
def tl (a r : List Γ) : ℤ → Γ := tp a.tail (a.headD default :: r)

@[simp] theorem tl_zero (a r : List Γ) : tl a r 0 = a.headD default := rfl

theorem put_tp_left (l r : List Γ) (x : Γ) : put (x, -1) (tp l r) = tl l (x :: r.tail) :=
  put_left _ _ _

theorem put_tl_left (a r : List Γ) (x : Γ) : put (x, -1) (tl a r) = tl a.tail (x :: r) :=
  put_left _ _ _

private theorem put_tl_right (a r : List Γ) (x : Γ) : put (x, 1) (tl a r) = tp (x :: a.tail) r :=
  put_right _ _ _

theorem put_tl_stay (a r : List Γ) (x : Γ) : put (x, 0) (tl a r) = tl (x :: a.tail) r := by
  funext z
  rcases z with (_ | n) | n
  · simp [put, tl, tp]
  · have h : Int.ofNat (n + 1) + ((0 : SignType) : ℤ) = Int.ofNat (n + 1) := by simp
    have h0 : Int.ofNat (n + 1) ≠ 0 := by simp only [ne_eq, Int.ofNat_eq_natCast]; omega
    simp only [put, h, Function.update_of_ne h0]
    simp [tl, tp]
  · simp [put, tl, tp]

private theorem tl_default (a : List Γ) : tl a [default] = tl a [] := by
  funext z
  rcases z with (_ | _ | n) | n <;> simp [tl, tp]

private theorem tp_default_cons (r : List Γ) : tp [default] r = tp [] r := by
  funext z
  rcases z with n | _ | n <;> simp [tp]

-- One step to the left without a change of the cells.
theorem put_step_left (l r : List Γ) : put (tp l r 0, -1) (tp l r) = tl l r := by
  rw [put_tp_left]
  cases r with
  | nil => exact tl_default l
  | cons x r => rfl

end Tape

/-! ### Letters and words -/

-- A family of tapes over one alphabet, each given relative to its head.
abbrev Store (ι Γ : Type) := ι → ℤ → Γ

-- One guarded machine step: from the symbols under the heads, either no step, or the symbol to
-- write and the move of every head.
abbrev Letter (ι Γ : Type) := (ι → Γ) → Option (ι → Γ × SignType)

variable {ι Γ : Type}

-- The effect of a letter on a store.
def fire (ℓ : Letter ι Γ) (s : Store ι Γ) : Option (Store ι Γ) :=
  (ℓ fun i ↦ s i 0).map fun a i ↦ put (a i) (s i)

-- The effect of a word of letters on a store.
def exec : List (Letter ι Γ) → Store ι Γ → Option (Store ι Γ)
  | [], s => some s
  | ℓ :: w, s => (fire ℓ s).bind (exec w)

private theorem exec_append (u v : List (Letter ι Γ)) (s : Store ι Γ) :
    exec (u ++ v) s = (exec u s).bind (exec v) := by
  induction u generalizing s with
  | nil => rfl
  | cons ℓ u ih =>
    simp only [List.cons_append, exec, Option.bind_assoc]
    congr 1
    funext t
    exact ih t

/-! ### Programs -/

section Run

variable {P Q : Language (Letter ι Γ)} {s s' s'' t : Store ι Γ} {m n : ℕ}

-- Some word of `P` leads from `s` to `s'`.
def Run (P : Language (Letter ι Γ)) (s s' : Store ι Γ) : Prop :=
  ∃ w ∈ P, exec w s = some s'

-- Some word of `P` of length at most `n` leads from `s` to `s'`.
def RunIn (P : Language (Letter ι Γ)) (n : ℕ) (s s' : Store ι Γ) : Prop :=
  ∃ w ∈ P, w.length ≤ n ∧ exec w s = some s'

-- `P` has exactly one outcome from `s`, namely `s'`, and reaches it within `n` steps.
abbrev Det (P : Language (Letter ι Γ)) (n : ℕ) (s s' : Store ι Γ) : Prop :=
  (∀ t, Run P s t → t = s') ∧ RunIn P n s s'

theorem RunIn.run (h : RunIn P n s s') : Run P s s' :=
  let ⟨w, hw, _, he⟩ := h
  ⟨w, hw, he⟩

theorem RunIn.mono (h : RunIn P m s s') (hmn : m ≤ n) : RunIn P n s s' :=
  let ⟨w, hw, hl, he⟩ := h
  ⟨w, hw, hl.trans hmn, he⟩

theorem RunIn.mul (h : RunIn P m s s') (h' : RunIn Q n s' s'') : RunIn (P * Q) (m + n) s s'' := by
  obtain ⟨u, hu, hul, hue⟩ := h
  obtain ⟨v, hv, hvl, hve⟩ := h'
  refine ⟨u ++ v, Language.append_mem_mul hu hv, by simp; omega, ?_⟩
  rw [exec_append, hue]
  exact hve

theorem run_mul : Run (P * Q) s s'' ↔ ∃ s', Run P s s' ∧ Run Q s' s'' := by
  constructor
  · rintro ⟨w, hw, he⟩
    obtain ⟨u, hu, v, hv, rfl⟩ := Language.mem_mul.mp hw
    rw [exec_append, Option.bind_eq_some_iff] at he
    obtain ⟨s', h1, h2⟩ := he
    exact ⟨s', ⟨u, hu, h1⟩, ⟨v, hv, h2⟩⟩
  · rintro ⟨s', ⟨u, hu, hue⟩, ⟨v, hv, hve⟩⟩
    refine ⟨u ++ v, Language.append_mem_mul hu hv, ?_⟩
    rw [exec_append, hue]
    exact hve

theorem Det.mul (h : Det P m s s') (h' : Det Q n s' s'') : Det (P * Q) (m + n) s s'' := by
  refine ⟨fun t ht ↦ ?_, h.2.mul h'.2⟩
  obtain ⟨u, h1, h2⟩ := run_mul.mp ht
  exact h'.1 t (h.1 u h1 ▸ h2)

theorem RunIn.inl (h : RunIn P n s s') : RunIn (P + Q) n s s' :=
  let ⟨w, hw, hl, he⟩ := h
  ⟨w, Or.inl hw, hl, he⟩

theorem RunIn.inr (h : RunIn Q n s s') : RunIn (P + Q) n s s' :=
  let ⟨w, hw, hl, he⟩ := h
  ⟨w, Or.inr hw, hl, he⟩

theorem run_add : Run (P + Q) s s' ↔ Run P s s' ∨ Run Q s s' := by
  constructor
  · rintro ⟨w, hw | hw, he⟩
    exacts [Or.inl ⟨w, hw, he⟩, Or.inr ⟨w, hw, he⟩]
  · rintro (⟨w, hw, he⟩ | ⟨w, hw, he⟩)
    exacts [⟨w, Or.inl hw, he⟩, ⟨w, Or.inr hw, he⟩]

theorem RunIn.star_nil (s : Store ι Γ) : RunIn P∗ 0 s s :=
  ⟨[], Language.nil_mem_kstar P, le_rfl, rfl⟩

theorem RunIn.star_exit (h : RunIn Q n s t) : RunIn (P∗ * Q) n s t := by
  simpa using (RunIn.star_nil s).mul h

theorem RunIn.star_step (h : RunIn P m s s') (h' : RunIn (P∗ * Q) n s' t) :
    RunIn (P∗ * Q) (m + n) s t := by
  obtain ⟨u, hu, hul, hue⟩ := h
  obtain ⟨w, hw, hl, he⟩ := h'
  obtain ⟨v, hv, z, hz, rfl⟩ := Language.mem_mul.mp hw
  obtain ⟨L, rfl, hL⟩ := Language.mem_kstar.mp hv
  refine ⟨u ++ (L.flatten ++ z), ?_, by simpa using Nat.add_le_add hul (by simpa using hl), ?_⟩
  · refine Language.mem_mul.mpr ⟨u ++ L.flatten, Language.mem_kstar.mpr
      ⟨u :: L, rfl, List.forall_mem_cons.mpr ⟨hu, hL⟩⟩, z, hz, by simp⟩
  · rw [exec_append, hue]
    exact he

theorem RunIn.star_cons (h : RunIn P m s s') (h' : RunIn P∗ n s' s'') :
    RunIn P∗ (m + n) s s'' := by
  have h1 := RunIn.star_step (Q := 1) h (by simpa using h')
  simpa using h1

theorem run_star : Run P∗ s s' ↔ Relation.ReflTransGen (Run P) s s' := by
  constructor
  · rintro ⟨w, hw, he⟩
    obtain ⟨L, rfl, hL⟩ := Language.mem_kstar.mp hw
    clear hw
    induction L generalizing s with
    | nil =>
      simp only [List.flatten_nil, exec, Option.some.injEq] at he
      exact he ▸ .refl
    | cons u L ih =>
      rw [List.flatten_cons, exec_append, Option.bind_eq_some_iff] at he
      obtain ⟨t, h1, h2⟩ := he
      exact .head ⟨u, hL u List.mem_cons_self, h1⟩
        (ih (fun y hy ↦ hL y (List.mem_cons_of_mem _ hy)) h2)
  · intro h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact (RunIn.star_nil s').run
    | head h _ ih =>
      obtain ⟨u, hu, hue⟩ := h
      obtain ⟨v, hv, hve⟩ := ih
      exact (RunIn.star_cons ⟨u, hu, le_rfl, hue⟩ ⟨v, hv, le_rfl, hve⟩).run

theorem run_star_mul : Run (P∗ * Q) s t ↔ Run Q s t ∨ ∃ s', Run P s s' ∧ Run (P∗ * Q) s' t := by
  simp only [run_mul, run_star]
  constructor
  · rintro ⟨s', h, hf⟩
    rcases h.cases_head with rfl | ⟨s₁, h1, h2⟩
    · exact Or.inl hf
    · exact Or.inr ⟨s₁, h1, s', h2, hf⟩
  · rintro (h | ⟨s₁, h1, s', h2, hf⟩)
    · exact ⟨s, .refl, h⟩
    · exact ⟨s', .head h1 h2, hf⟩

end Run

/-! ### Words and finite choices -/

section Word

variable {s s' t : Store ι Γ}

-- The program with the single word `[ℓ]`.
def one (ℓ : Letter ι Γ) : Language (Letter ι Γ) := {[ℓ]}

theorem isRegular_one (ℓ : Letter ι Γ) : (one ℓ).IsRegular := Language.IsRegular.char ℓ

theorem run_one {ℓ : Letter ι Γ} : Run (one ℓ) s s' ↔ fire ℓ s = some s' := by
  constructor
  · rintro ⟨w, rfl, he⟩
    simpa [exec] using he
  · intro h
    exact ⟨[ℓ], rfl, by simp [exec, h]⟩

theorem Det.one {ℓ : Letter ι Γ} (h : fire ℓ s = some s') : Det (one ℓ) 1 s s' :=
  ⟨fun _ ht ↦ (Option.some.inj (h.symm.trans (run_one.mp ht))).symm,
    [ℓ], rfl, le_rfl, by simp [exec, h]⟩

-- The program with the single word `w`.
def word (w : List (Letter ι Γ)) : Language (Letter ι Γ) := {w}

theorem isRegular_word (w : List (Letter ι Γ)) : (word w).IsRegular :=
  Language.IsRegular.singleton_word w

theorem run_word {w : List (Letter ι Γ)} : Run (word w) s t ↔ exec w s = some t :=
  ⟨fun ⟨_, h, he⟩ ↦ (show _ = w from h) ▸ he, fun h ↦ ⟨w, rfl, h⟩⟩

theorem Run.runIn_word {w : List (Letter ι Γ)} (h : Run (word w) s t) :
    RunIn (word w) w.length s t :=
  ⟨w, rfl, le_rfl, run_word.mp h⟩

-- A choice between finitely many programs.
def anyOf {I : Type} (P : I → Language (Letter ι Γ)) : Language (Letter ι Γ) :=
  {w | ∃ i, w ∈ P i}

theorem isRegular_anyOf {I : Type} [Finite I] {P : I → Language (Letter ι Γ)}
    (h : ∀ i, (P i).IsRegular) : (anyOf P).IsRegular := by
  have : anyOf P = ⨆ i ∈ (Set.univ : Set I), P i := by
    ext w
    simp only [Set.mem_univ, iSup_pos]
    exact Set.mem_iUnion.symm
  rw [this]
  exact Language.IsRegular.iSup fun i _ ↦ h i

theorem run_anyOf {I : Type} {P : I → Language (Letter ι Γ)} :
    Run (anyOf P) s t ↔ ∃ i, Run (P i) s t :=
  ⟨fun ⟨w, ⟨i, hi⟩, he⟩ ↦ ⟨i, w, hi, he⟩, fun ⟨i, w, hi, he⟩ ↦ ⟨w, ⟨i, hi⟩, he⟩⟩

theorem RunIn.anyOf {I : Type} {P : I → Language (Letter ι Γ)} {n : ℕ} (i : I)
    (h : RunIn (P i) n s t) : RunIn (anyOf P) n s t :=
  let ⟨w, hw, hl, he⟩ := h
  ⟨w, ⟨i, hw⟩, hl, he⟩

end Word

/-! ### Letters for one and for two tapes -/

section On

variable [DecidableEq ι]

-- The letter that acts on tape `i` alone.
def on (i : ι) (f : Γ → Option (Γ × SignType)) : Letter ι Γ :=
  fun r ↦ (f (r i)).map fun a ↦ Function.update (fun j ↦ (r j, 0)) i a

-- The letter that acts on the two tapes `i` and `j` alone.
def on₂ (i j : ι) (f : Γ → Γ → Option ((Γ × SignType) × (Γ × SignType))) : Letter ι Γ :=
  fun r ↦ (f (r i) (r j)).map fun a ↦
    Function.update (Function.update (fun j ↦ (r j, 0)) i a.1) j a.2

private theorem put_update (s : Store ι Γ) (g : ι → Γ × SignType) (i : ι) (a : Γ × SignType) :
    (fun j ↦ put (Function.update g i a j) (s j)) =
      Function.update (fun j ↦ put (g j) (s j)) i (put a (s i)) := by
  funext j
  by_cases h : j = i
  · subst h; simp
  · simp [h]

omit [DecidableEq ι] in
theorem put_id (s : Store ι Γ) : (fun j ↦ put (s j 0, 0) (s j)) = s := by
  funext j
  exact put_same _

theorem fire_on (i : ι) (f : Γ → Option (Γ × SignType)) (s : Store ι Γ) :
    fire (on i f) s = (f (s i 0)).map fun a ↦ Function.update s i (put a (s i)) := by
  simp only [fire, on, Option.map_map]
  congr 1
  funext a
  exact (put_update s _ i a).trans (by rw [put_id])

theorem fire_on₂ (i j : ι) (f : Γ → Γ → Option ((Γ × SignType) × (Γ × SignType)))
    (s : Store ι Γ) :
    fire (on₂ i j f) s = (f (s i 0) (s j 0)).map fun a ↦
      Function.update (Function.update s i (put a.1 (s i))) j (put a.2 (s j)) := by
  simp only [fire, on₂, Option.map_map]
  congr 1
  funext a
  refine (put_update s _ j a.2).trans ?_
  congr 1
  exact (put_update s _ i a.1).trans (by rw [put_id])

end On

/-! ### Scanning loops -/

section Scan

variable [DecidableEq ι] {i : ι} {p q : Γ → Prop} {d : SignType} {ℓ : Letter ι Γ}
  {s t : Store ι Γ} {l a u r : List Γ} {y : Γ} {n : ℕ}

open scoped Classical in
-- The letter that moves the head of tape `i` over a symbol that satisfies `p`.
noncomputable def scan (i : ι) (p : Γ → Prop) (d : SignType) : Letter ι Γ :=
  on i fun y ↦ if p y then some (y, d) else none

theorem fire_scan : fire (scan i p d) s = some t ↔
    p (s i 0) ∧ t = Function.update s i (put (s i 0, d) (s i)) := by
  rw [scan, fire_on]
  by_cases h : p (s i 0) <;> simp [h, eq_comm]

-- The program that moves the head of tape `i` over symbols that satisfy `p` and then takes the
-- step `ℓ`.
noncomputable def loop (i : ι) (p : Γ → Prop) (d : SignType) (ℓ : Letter ι Γ) :
    Language (Letter ι Γ) :=
  (one (scan i p d))∗ * one ℓ

theorem isRegular_loop (i : ι) (p : Γ → Prop) (d : SignType) (ℓ : Letter ι Γ) :
    (loop i p d ℓ).IsRegular :=
  Language.IsRegular.mul (Language.IsRegular.kstar (isRegular_one _)) (isRegular_one _)

theorem run_loop_iff : Run (loop i p d ℓ) s t ↔ fire ℓ s = some t ∨
    (p (s i 0) ∧ Run (loop i p d ℓ) (Function.update s i (put (s i 0, d) (s i))) t) := by
  rw [loop, run_star_mul, run_one]
  refine or_congr_right ⟨?_, fun ⟨h, h'⟩ ↦ ⟨_, run_one.mpr (fire_scan.mpr ⟨h, rfl⟩), h'⟩⟩
  rintro ⟨s', h, h'⟩
  obtain ⟨hp, rfl⟩ := fire_scan.mp (run_one.mp h)
  exact ⟨hp, h'⟩

private theorem RunIn.loop_step (hp : p (s i 0))
    (h : RunIn (loop i p d ℓ) n (Function.update s i (put (s i 0, d) (s i))) t) :
    RunIn (loop i p d ℓ) (n + 1) s t :=
  ((Det.one (fire_scan.mpr ⟨hp, rfl⟩)).2.star_step h).mono (by omega)

variable [Inhabited Γ]

-- A loop to the right stops at the first symbol outside `p`.
theorem loop_right (hs : s i = tp l (u ++ r)) (hu : ∀ y ∈ u, p y) (hr : ¬ p (r.headD default))
    (hℓ : ∀ s t, fire ℓ s = some t → ¬ p (s i 0)) :
    (Run (loop i p 1 ℓ) s t → fire ℓ (Function.update s i (tp (u.reverse ++ l) r)) = some t) ∧
    (fire ℓ (Function.update s i (tp (u.reverse ++ l) r)) = some t →
      RunIn (loop i p 1 ℓ) (u.length + 1) s t) := by
  induction u generalizing s l with
  | nil =>
    have hs' : Function.update s i (tp ([].reverse ++ l) r) = s := by
      rw [show tp ([].reverse ++ l) r = s i from hs.symm, Function.update_eq_self]
    rw [hs']
    refine ⟨fun h ↦ ?_, fun h ↦ (Det.one h).2.star_exit⟩
    rcases run_loop_iff.mp h with h | ⟨h, -⟩
    · exact h
    · rw [hs, List.nil_append, tp_zero] at h
      exact absurd h hr
  | cons y u ih =>
    have h0 : s i 0 = y := by rw [hs]; rfl
    have h1 : put (s i 0, 1) (s i) = tp (y :: l) (u ++ r) := by rw [h0, hs]; simp
    have hy := hu y List.mem_cons_self
    have h2 : Function.update (Function.update s i (put (s i 0, 1) (s i))) i
        (tp (u.reverse ++ y :: l) r) = Function.update s i (tp ((y :: u).reverse ++ l) r) := by
      simp
    obtain ⟨ih1, ih2⟩ := ih (s := Function.update s i (put (s i 0, 1) (s i))) (l := y :: l)
      (by simp [h1]) fun z hz ↦ hu z (List.mem_cons_of_mem _ hz)
    rw [h2] at ih1 ih2
    refine ⟨fun h ↦ ?_, fun h ↦ RunIn.loop_step (h0 ▸ hy) (ih2 h)⟩
    rcases run_loop_iff.mp h with h | ⟨-, h⟩
    · exact absurd (h0 ▸ hy) (hℓ _ _ h)
    · exact ih1 h

-- A loop to the left stops at the first symbol outside `p`.
theorem loop_left (hs : s i = tl (u ++ l) r) (hu : ∀ y ∈ u, p y) (hr : ¬ p (l.headD default))
    (hℓ : ∀ s t, fire ℓ s = some t → ¬ p (s i 0)) :
    (Run (loop i p (-1) ℓ) s t → fire ℓ (Function.update s i (tl l (u.reverse ++ r))) = some t) ∧
    (fire ℓ (Function.update s i (tl l (u.reverse ++ r))) = some t →
      RunIn (loop i p (-1) ℓ) (u.length + 1) s t) := by
  induction u generalizing s r with
  | nil =>
    have hs' : Function.update s i (tl l ([].reverse ++ r)) = s := by
      rw [show tl l ([].reverse ++ r) = s i from hs.symm, Function.update_eq_self]
    rw [hs']
    refine ⟨fun h ↦ ?_, fun h ↦ (Det.one h).2.star_exit⟩
    rcases run_loop_iff.mp h with h | ⟨h, -⟩
    · exact h
    · rw [hs, List.nil_append, tl_zero] at h
      exact absurd h hr
  | cons y u ih =>
    have h0 : s i 0 = y := by rw [hs]; rfl
    have h1 : put (s i 0, -1) (s i) = tl (u ++ l) (y :: r) := by rw [h0, hs, put_tl_left]; rfl
    have hy := hu y List.mem_cons_self
    have h2 : Function.update (Function.update s i (put (s i 0, -1) (s i))) i
        (tl l (u.reverse ++ y :: r)) = Function.update s i (tl l ((y :: u).reverse ++ r)) := by
      simp
    obtain ⟨ih1, ih2⟩ := ih (s := Function.update s i (put (s i 0, -1) (s i))) (r := y :: r)
      (by simp [h1]) fun z hz ↦ hu z (List.mem_cons_of_mem _ hz)
    rw [h2] at ih1 ih2
    refine ⟨fun h ↦ ?_, fun h ↦ RunIn.loop_step (h0 ▸ hy) (ih2 h)⟩
    rcases run_loop_iff.mp h with h | ⟨-, h⟩
    · exact absurd (h0 ▸ hy) (hℓ _ _ h)
    · exact ih1 h

omit [DecidableEq ι] [Inhabited Γ] in
private theorem det_of_fire {P : Language (Letter ι Γ)} {s' s'' : Store ι Γ}
    (h : ∀ t, (Run P s t → fire ℓ s' = some t) ∧ (fire ℓ s' = some t → RunIn P n s t))
    (key : fire ℓ s' = some s'') : Det P n s s'' :=
  ⟨fun t ht ↦ (Option.some.inj (key.symm.trans ((h t).1 ht))).symm, (h _).2 key⟩

-- A loop to the right over `u`, then one step over `y`.
theorem det_loop_scan_right (hs : s i = tp l (u ++ y :: r)) (hu : ∀ y ∈ u, p y) (hy : q y)
    (hpq : ∀ y, q y → ¬ p y) : Det (loop i p 1 (scan i q 1)) (u.length + 1) s
      (Function.update s i (tp (y :: (u.reverse ++ l)) r)) := by
  refine det_of_fire (fun t ↦ loop_right hs hu (hpq _ hy) fun s t h ↦ hpq _ (fire_scan.mp h).1)
    (fire_scan.mpr ⟨by simpa using hy, ?_⟩)
  simp only [Function.update_self, Function.update_idem, tp_zero, put_right]
  rfl

-- A loop to the left over `u`, then one step over `y`.
theorem det_loop_scan_left (hs : s i = tl (u ++ y :: l) r) (hu : ∀ y ∈ u, p y) (hy : q y)
    (hpq : ∀ y, q y → ¬ p y) : Det (loop i p (-1) (scan i q (-1))) (u.length + 1) s
      (Function.update s i (tl l (y :: (u.reverse ++ r)))) := by
  refine det_of_fire (fun t ↦ loop_left hs hu (hpq _ hy) fun s t h ↦ hpq _ (fire_scan.mp h).1)
    (fire_scan.mpr ⟨by simpa using hy, ?_⟩)
  simp only [Function.update_self, Function.update_idem, tl_zero, put_tl_left]
  rfl

-- A loop to the left up to the first blank cell, then one step to the right.
theorem det_loop_blank (hs : s i = tl a r) (ha : ∀ y ∈ a, p y) (hp : ¬ p default) :
    Det (loop i p (-1) (scan i (· = default) 1)) (a.length + 1) s
      (Function.update s i (tp [] (a.reverse ++ r))) := by
  refine det_of_fire (fun t ↦ loop_left (l := []) (by simpa using hs) ha hp fun s t h ↦ by
    rwa [(fire_scan.mp h).1]) (fire_scan.mpr ⟨by simp, ?_⟩)
  simp only [Function.update_self, Function.update_idem, put_tl_right]
  simp [tp_default_cons]

-- Move the head of tape `i` to the left end of its block of nonblank cells.
noncomputable def rewind (i : ι) : Language (Letter ι Γ) :=
  loop i (· ≠ default) (-1) (scan i (· = default) 1)

theorem det_rewind (hs : s i = tl a r) (ha : ∀ y ∈ a, y ≠ default) :
    Det (rewind i) (a.length + 1) s (Function.update s i (tp [] (a.reverse ++ r))) :=
  det_loop_blank hs ha (by simp)

-- Move the head of tape `i` from the end of a word of nonblank symbols to its start.
noncomputable def goBack (i : ι) : Language (Letter ι Γ) :=
  one (scan i (fun _ ↦ True) (-1)) * rewind i

theorem det_goBack (hs : s i = tp a.reverse r) (ha : ∀ y ∈ a, y ≠ default) :
    Det (goBack i) (a.length + 2) s (Function.update s i (tp [] (a ++ r))) := by
  have h1 : fire (scan i (fun _ ↦ True) (-1)) s = some (Function.update s i (tl a.reverse r)) :=
    fire_scan.mpr ⟨trivial, by rw [hs, put_step_left]⟩
  have h2 := (Det.one h1).mul (det_rewind (Function.update_self _ _ _) fun y hy ↦
    ha y (List.mem_reverse.mp hy))
  rw [Function.update_idem, List.reverse_reverse, List.length_reverse] at h2
  exact ⟨h2.1, h2.2.mono (by omega)⟩

theorem isRegular_rewind (i : ι) : (rewind i : Language (Letter ι Γ)).IsRegular :=
  isRegular_loop _ _ _ _

theorem isRegular_goBack (i : ι) : (goBack i : Language (Letter ι Γ)).IsRegular :=
  Language.IsRegular.mul (isRegular_one _) (isRegular_rewind _)

end Scan

end Cslib.Complexity.NondetTimeHierarchy.Internal
