/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.KripkeStructure
public import CSLibExt.Logics.LTL.ModelChecking

/-!
# Bounded model checking for existential LTL

A path prefix ending at time `k` can close at any `l ≤ k` reached by one more edge.
Only if there is no such edge do we use the finite, strong interpretation of the temporal
operators. We push negations down by carrying a polarity through the existing LTL syntax:
`true` asks for the formula, `false` for its negation in negation normal form. In particular
both polarities of next need a successor, and negated until uses release.

## References

* [A. Biere, A. Cimatti, E. Clarke and Y. Zhu, *Symbolic Model Checking without BDDs*
  (TACAS 1999, §§3–4, Definitions 1–6 and 10–15, Theorems 9 and 16)][biere1999symbolic].
-/

@[expose] public section

namespace Cslib.LTL.BoundedModelChecking

open ModelChecking Word

variable {State Atom : Type*} {k l : ℕ}

/-- The index visited after `t` steps, starting at zero and returning from `k` to `l`
when `l ≤ k`.

Source: [Biere et al., *Symbolic Model Checking without BDDs*
(§4, Definition 12)][biere1999symbolic]. -/
def loopIndex (k l t : ℕ) : ℕ := (fun i => if i < k then i + 1 else l)^[t] 0

private theorem loopIndex_succ (k l t : ℕ) : loopIndex k l (t + 1) =
    if loopIndex k l t < k then loopIndex k l t + 1 else l :=
  Function.iterate_succ_apply' _ _ _

private theorem loopIndex_eq {i : ℕ} (hi : i ≤ k) : loopIndex k l i = i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [loopIndex_succ, ih (by omega), ite_eq_left (by omega)]

private theorem loopIndex_le (hl : l ≤ k) (t : ℕ) : loopIndex k l t ≤ k := by
  cases t with
  | zero => exact Nat.zero_le k
  | succ t => rw [loopIndex_succ]; split <;> omega

private theorem loopIndex_add (k l i j : ℕ) : loopIndex k l (i + j) =
    (fun x => if x < k then x + 1 else l)^[j] (loopIndex k l i) := by
  rw [Nat.add_comm, loopIndex, Function.iterate_add_apply]; rfl

/-- Strong finite semantics at position `i ≤ k` of a prefix with no closing edge. The
polarity `true` requests the formula, `false` its negation in negation normal form, not the
complement of a bounded verdict. Negation switches polarity. Next requires `i < k` for
both polarities. A positive until needs a right-hand witness by `k`, preceded from `i` by
truth of the left operand. A negative until needs its left operand falsified by `k`, with
its right operand falsified from `i` up to and including that position.

Source: [Biere et al., *Symbolic Model Checking without BDDs*
(§3, Definition 6)][biere1999symbolic]. -/
def PrefixHolds (v : State → Atom → Prop) (s : ℕ → State) (k : ℕ) :
    Formula Atom → Bool → ℕ → Prop
  | .atom a, b, i => if b then v (s i) a else ¬ v (s i) a
  | .top, b, _ => b = true
  | .not φ, b, i => PrefixHolds v s k φ (!b) i
  | .and φ ψ, true, i => PrefixHolds v s k φ true i ∧ PrefixHolds v s k ψ true i
  | .and φ ψ, false, i => PrefixHolds v s k φ false i ∨ PrefixHolds v s k ψ false i
  | .next φ, b, i => i < k ∧ PrefixHolds v s k φ b (i + 1)
  | .until φ ψ, true, i => ∃ j, i ≤ j ∧ j < k + 1 ∧ PrefixHolds v s k ψ true j ∧
      ∀ t, i ≤ t → t < j → PrefixHolds v s k φ true t
  | .until φ ψ, false, i => ∃ j, i ≤ j ∧ j < k + 1 ∧ PrefixHolds v s k φ false j ∧
      ∀ t, i ≤ t → t < j + 1 → PrefixHolds v s k ψ false t

/-- Bounded existential satisfaction: some path of exactly `k` steps starts in an initial
state and witnesses `φ`. If the last state has a transition to a position `l ≤ k`, some
such choice must satisfy `φ` on the infinite word repeating positions `l` through `k` after
the initial segment before `l`. Otherwise use `PrefixHolds` at zero. Earlier states may
repeat, and values of `s` after `k` are immaterial.

Source: [Biere et al., *Symbolic Model Checking without BDDs* (§§3–4, Definitions 3–6,
14 and 15)][biere1999symbolic]. -/
def ModelsAt (M : KripkeStructure State Atom) (φ : Formula Atom) (k : ℕ) : Prop :=
  ∃ s, s 0 ∈ M.initial ∧ M.lts.FiniteRun s k ∧
    (((¬ ∃ l ≤ k, M.lts.Tr (s k) () (s l)) ∧ PrefixHolds M.label s k φ true 0) ∨
      ∃ l ≤ k, M.lts.Tr (s k) () (s l) ∧ Satisfies M.label ⟨s ∘ loopIndex k l⟩ φ)

private theorem until_at (v : State → Atom → Prop) (w : ωSequence State)
    (i : ℕ) (φ ψ : Formula Atom) : Satisfies v (w.drop i) (.until φ ψ) ↔
      ∃ j, i ≤ j ∧ Satisfies v (w.drop j) ψ ∧ ∀ t, i ≤ t → t < j → Satisfies v (w.drop t) φ := by
  simp only [Satisfies.until_iff, SatisfiesAt, ωSequence.drop_drop]
  constructor
  · rintro ⟨a, h, hs⟩
    exact ⟨i + a, by omega, h, fun t ht hta => by
      simpa only [Nat.add_sub_of_le ht] using hs (t - i) (by omega)⟩
  · rintro ⟨j, hj, h, hs⟩
    exact ⟨j - i, by rwa [Nat.add_sub_of_le hj], fun t ht => hs _ (by omega) (by omega)⟩

private theorem prefix_sound {v : State → Atom → Prop} {s : ℕ → State} {w : ωSequence State}
    (hw : ∀ i ≤ k, w i = s i) (φ : Formula Atom) (b : Bool) (i : ℕ) (hi : i ≤ k)
    (h : PrefixHolds v s k φ b i) :
    if b then Satisfies v (w.drop i) φ else ¬ Satisfies v (w.drop i) φ := by
  induction φ generalizing b i with
  | atom a => simpa only [Satisfies.atom_iff, ωSequence.get_drop, Nat.add_zero, hw i hi,
      PrefixHolds] using h
  | top => cases b <;> simp_all [Satisfies, PrefixHolds]
  | not φ ih =>
    specialize ih (!b) i hi h
    cases b <;> simpa only [Satisfies.not_iff, Bool.not_true, Bool.not_false,
      Bool.false_eq_true, ↓reduceIte, not_not] using ih
  | and φ ψ ihφ ihψ =>
    cases b <;> simp only [PrefixHolds] at h <;>
      simp only [Satisfies.and_iff, Bool.false_eq_true, ↓reduceIte]
    · rcases h with hf | hg
      · exact fun hh => ihφ false i hi hf hh.1
      · exact fun hh => ihψ false i hi hg hh.2
    · exact ⟨ihφ true i hi h.1, ihψ true i hi h.2⟩
  | next φ ih =>
    rw [PrefixHolds] at h
    simpa only [Satisfies.next_iff, SatisfiesAt, ωSequence.drop_drop] using
      ih b (i + 1) h.1 h.2
  | «until» φ ψ ihφ ihψ =>
    cases b <;> rw [PrefixHolds] at h <;> obtain ⟨j, hj, hjk, h₁, h₂⟩ := h <;>
      simp only [Bool.false_eq_true, ↓reduceIte, until_at]
    · rintro ⟨t, ht, hψ, hφ⟩
      by_cases hlt : j < t
      · exact ihφ false j (by omega) h₁ (hφ j hj hlt)
      · exact ihψ false t (by omega) (h₂ t ht (by omega)) hψ
    · exact ⟨j, hj, ihψ true j (by omega) h₁,
        fun t ht htj => ihφ true t (by omega) (h₂ t ht htj)⟩

private theorem lasso_drop [Inhabited State] (u v : List State) (hv : v ≠ []) :
    let w := u ++ω (ωSequence.const v).flatten
    w.drop (u.length + v.length) = w.drop u.length := by
  have h : ∀ i, 0 < (ωSequence.const v i).length := fun _ => List.length_pos_of_ne_nil hv
  have hd := ωSequence.flatten_drop h 1
  simp only [ωSequence.drop_const, ωSequence.cumLen_succ, ωSequence.cumLen_zero,
    ωSequence.get_const, Nat.zero_add] at hd
  dsimp only
  rw [← ωSequence.drop_drop, ωSequence.drop_append_ωSequence, ← hd]

private theorem drop_loopIndex {w : ωSequence State} (hl : l ≤ k) (h : w.drop (k + 1) = w.drop l)
    (i : ℕ) : w.drop (loopIndex k l i) = w.drop i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [← ωSequence.drop_drop, ← ih, ωSequence.drop_drop, loopIndex_succ]
    split
    · rfl
    · rw [show loopIndex k l i = k by have := loopIndex_le hl i; omega, h]

private theorem loop_of_drop {w : ωSequence State} (hl : l ≤ k) (h : w.drop (k + 1) = w.drop l) :
    (⟨(fun t => w t) ∘ loopIndex k l⟩ : ωSequence State) = w := by
  ext i
  change w (loopIndex k l i) = w i
  simpa only [ωSequence.get_drop, Nat.add_zero] using
    congrArg (fun x => x 0) (drop_loopIndex hl h i)

/-- In a finite serial Kripke structure some initial infinite path satisfies `φ` if and only
if some bound admits a witness. Seriality lets a prefix without a closing edge extend to a run.
The generalization to arbitrary finite state types, without a Boolean encoding, is derived here.

Source: [Biere et al., *Symbolic Model Checking without BDDs* (§3, Lemmas 7–8 and
Theorem 9)][biere1999symbolic]. -/
theorem exists_run_iff_exists_bound [Finite State] (M : KripkeStructure State Atom)
    (hM : CTL.Serial M.lts) (φ : Formula Atom) :
    (∃ w, IsRun M.lts M.initial w ∧ Satisfies M.label w φ) ↔ ∃ k, ModelsAt M φ k := by
  constructor
  · rintro ⟨w, hr, hf⟩
    let : Inhabited State := ⟨w 0⟩
    have mem (x : ωSequence State) : x ∈ Automata.ωAcceptor.language
        (product M.lts M.initial (Tableau.buchi M.label φ)) ↔
        IsRun M.lts M.initial x ∧ Satisfies M.label x φ := by
      rw [mem_product_iff, Tableau.mem_buchi_iff]
    obtain ⟨u, v, hv, hx⟩ := Automata.NA.Buchi.exists_lasso_word_of_nonempty
      ⟨w, (mem w).mpr ⟨hr, hf⟩⟩
    let x := u ++ω (ωSequence.const v).flatten
    obtain ⟨hrun, hφ⟩ := (mem x).mp hx
    obtain ⟨hs, ht⟩ := (isRun_iff _ _ _).mp hrun
    let k := u.length + v.length - 1
    have hpos := List.length_pos_of_ne_nil hv
    have hl : u.length ≤ k := by unfold k; omega
    have hd : x.drop (k + 1) = x.drop u.length := by
      rw [show k + 1 = u.length + v.length by unfold k; omega]
      exact lasso_drop u v hv
    refine ⟨k, fun i => x i, hs, LTS.omegaRun_finiteRun ht, Or.inr ⟨u.length, hl, ?_, ?_⟩⟩
    · have he : x (k + 1) = x u.length := by
        simpa only [ωSequence.get_drop, Nat.add_zero] using congrArg (fun y => y 0) hd
      change M.lts.Tr (x k) () (x u.length)
      rw [← he]
      exact (M.omegaRun_iff _).mp ht k
    · rw [loop_of_drop hl hd]
      exact hφ
  · rintro ⟨k, s, hs, hrun, ⟨-, hp⟩ | ⟨l, hl, hback, hφ⟩⟩
    · obtain ⟨t, ht, hr⟩ := CTL.exists_omegaRun_extending_of_serial hM hrun
      refine ⟨⟨t⟩, (isRun_iff _ _ _).mpr ⟨?_, hr⟩, ?_⟩
      · change t 0 ∈ M.initial
        rwa [ht 0 (Nat.zero_le _)]
      · exact prefix_sound (w := ⟨t⟩) ht φ true 0 (Nat.zero_le _) hp
    · refine ⟨⟨s ∘ loopIndex k l⟩, (isRun_iff _ _ _).mpr ⟨hs, ?_⟩, hφ⟩
      intro i
      change ∃ a, M.lts.Tr (s (loopIndex k l i)) a (s (loopIndex k l (i + 1)))
      rw [loopIndex_succ]
      split
      · exact hrun _ ‹_›
      · rw [show loopIndex k l i = k by have := loopIndex_le hl i; omega]
        exact ⟨(), hback⟩

/-! ## Propositional translation -/

open Std.Tactic.BVDecide

variable {α β : Type} {n : ℕ}

/-- Apply a variable map throughout a propositional formula, preserving all gates. -/
def rename (f : α → β) : BoolExpr α → BoolExpr β
  | .literal a => .literal (f a)
  | .const b => .const b
  | .not x => .not (rename f x)
  | .gate g x y => .gate g (rename f x) (rename f y)
  | .ite d x y => .ite (rename f d) (rename f x) (rename f y)

private theorem eval_rename (a : β → Bool) (f : α → β) (x : BoolExpr α) :
    (rename f x).eval a = x.eval (a ∘ f) := by
  induction x <;> simp_all [rename, Function.comp_def]

/-- Conjunction over the half-open interval `[i,e)`, true if empty. -/
def conjRange (i e : ℕ) (f : ℕ → BoolExpr α) : BoolExpr α :=
  (List.range' i (e - i)).foldr (fun j => .gate .and (f j)) (.const true)

/-- Disjunction over the half-open interval `[i,e)`, false if empty. -/
def disjRange (i e : ℕ) (f : ℕ → BoolExpr α) : BoolExpr α :=
  (List.range' i (e - i)).foldr (fun j => .gate .or (f j)) (.const false)

private theorem eval_conjRange (a : α → Bool) (i e : ℕ) (f : ℕ → BoolExpr α) :
    (conjRange i e f).eval a = true ↔ ∀ j, i ≤ j → j < e → (f j).eval a = true := by
  have aux (xs : List ℕ) :
      (xs.foldr (fun j => BoolExpr.gate .and (f j)) (.const true)).eval a = true ↔
        ∀ j ∈ xs, (f j).eval a = true := by
    induction xs <;> simp_all [Gate.eval]
  have mem (j : ℕ) : j ∈ List.range' i (e - i) ↔ i ≤ j ∧ j < e := by
    rw [List.mem_range'_1]; omega
  simp only [conjRange, aux, mem, and_imp]

private theorem eval_disjRange (a : α → Bool) (i e : ℕ) (f : ℕ → BoolExpr α) :
    (disjRange i e f).eval a = true ↔ ∃ j, i ≤ j ∧ j < e ∧ (f j).eval a = true := by
  have aux (xs : List ℕ) :
      (xs.foldr (fun j => BoolExpr.gate .or (f j)) (.const false)).eval a = true ↔
        ∃ j ∈ xs, (f j).eval a = true := by
    induction xs <;> simp_all [Gate.eval]
  have mem (j : ℕ) : j ∈ List.range' i (e - i) ↔ i ≤ j ∧ j < e := by
    rw [List.mem_range'_1]; omega
  simp only [disjRange, aux, mem, and_assoc]

/-- Translation at position `i ≤ k`, without a back edge (`none`) or returning to `l ≤ k`
(`some l`). Variables are time-bit pairs. For a loop, enumerate `i,…,k` and then, if
`l < i`, wrap around through `l,…,i-1`. Release also succeeds when its right operand holds
throughout this traversal. The polarity convention is that of `PrefixHolds`.

Source: [Biere et al., *Symbolic Model Checking without BDDs*
(§4, Definitions 11–13)][biere1999symbolic]. -/
def translate (holds : Atom → BoolExpr (Fin n)) (k : ℕ) (entry : Option ℕ) :
    Formula Atom → Bool → ℕ → BoolExpr (ℕ × Fin n)
  | .atom a, b, i =>
    let p := rename (Prod.mk i) (holds a)
    if b then p else .not p
  | .top, b, _ => .const b
  | .not φ, b, i => translate holds k entry φ (!b) i
  | .and φ ψ, b, i => .gate (if b then .and else .or)
      (translate holds k entry φ b i) (translate holds k entry ψ b i)
  | .next φ, b, i =>
    match entry with
    | none => if i < k then translate holds k none φ b (i + 1) else .const false
    | some l => translate holds k (some l) φ b (if i < k then i + 1 else l)
  | .until φ ψ, b, i =>
    let pos := entry.elim id (loopIndex k)
    let e := k + 1 + entry.elim 0 (fun l => i - l)
    let p := fun j => translate holds k entry φ b (pos j)
    let q := fun j => translate holds k entry ψ b (pos j)
    if b then disjRange i e fun j => .gate .and (q j) (conjRange i j p)
    else .gate .or (if entry.isSome then conjRange i e q else .const false)
      (disjRange i e fun j => .gate .and (p j) (conjRange i (j + 1) q))

/-- Unroll the initial predicate and `k` steps. Conjoin the choice between the open
translation guarded by absence of a back edge and every loop translation guarded by its edge.

Source: [Biere et al., *Symbolic Model Checking without BDDs* (§4, Definitions 10,
14 and 15)][biere1999symbolic]. -/
def encode (init : BoolExpr (Fin n)) (step : BoolExpr (Fin n ⊕ Fin n))
    (holds : Atom → BoolExpr (Fin n)) (φ : Formula Atom) (k : ℕ) : BoolExpr (ℕ × Fin n) :=
  let edge := fun i j => rename (Sum.elim (Prod.mk i) (Prod.mk j)) step
  let path := BoolExpr.gate .and (rename (Prod.mk 0) init)
    (conjRange 0 k fun i => edge i (i + 1))
  .gate .and path (.gate .or
    (.gate .and (.not (disjRange 0 (k + 1) (edge k))) (translate holds k none φ true 0))
    (disjRange 0 (k + 1) fun l => .gate .and (edge k l) (translate holds k (some l) φ true 0)))

variable (init : BoolExpr (Fin n)) (step : BoolExpr (Fin n ⊕ Fin n))
  (holds : Atom → BoolExpr (Fin n)) (a : ℕ × Fin n → Bool)

private theorem eval_prefix (φ : Formula Atom) (b : Bool) (i : ℕ) :
    (translate holds k none φ b i).eval a = true ↔
      PrefixHolds (fun s p => (holds p).eval s = true) (fun t j => a (t, j)) k φ b i := by
  induction φ generalizing b i with
  | atom p => cases b <;> simp [translate, PrefixHolds, eval_rename, Function.comp_def]
  | top => simp [translate, PrefixHolds]
  | not φ ih => exact ih _ _
  | and φ ψ ihφ ihψ => cases b <;> simp [translate, PrefixHolds, Gate.eval, ihφ, ihψ]
  | next φ ih => by_cases h : i < k <;> simp [translate, PrefixHolds, h, ih]
  | «until» φ ψ ihφ ihψ =>
    cases b <;> simp [translate, PrefixHolds, Gate.eval, eval_disjRange, eval_conjRange, ihφ, ihψ]

private theorem loop_drop (s : ℕ → State) (hl : l ≤ k) :
    let w : ωSequence State := ⟨s ∘ loopIndex k l⟩
    w.drop (k + 1) = w.drop l := by
  ext i
  simp only [ωSequence.get_drop]
  change s (loopIndex k l (k + 1 + i)) = s (loopIndex k l (l + i))
  rw [loopIndex_add k l (k + 1) i, loopIndex_add k l l i, loopIndex_succ,
    loopIndex_eq (le_refl k), loopIndex_eq hl, ite_eq_right (by omega)]

-- A later until witness can be moved one circuit earlier. This preserves all the
-- obligations before the witness and shortens the search to a single traversal.
private theorem until_window (v : State → Atom → Prop) {w : ωSequence State}
    (hl : l ≤ k) (hw : w.drop (k + 1) = w.drop l) (φ ψ : Formula Atom) (i : ℕ) :
    Satisfies v (w.drop i) (.until φ ψ) ↔
      ∃ j, i ≤ j ∧ j < k + 1 + (i - l) ∧ Satisfies v (w.drop j) ψ ∧
        ∀ t, i ≤ t → t < j → Satisfies v (w.drop t) φ := by
  rw [until_at]
  constructor
  · rintro ⟨j, hj, hψ, hφ⟩
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      by_cases he : j < k + 1 + (i - l)
      · exact ⟨j, hj, he, hψ, hφ⟩
      let d := j - (k + 1)
      have hd : w.drop j = w.drop (l + d) := by
        rw [show j = k + 1 + d by unfold d; omega, ← ωSequence.drop_drop, hw, ωSequence.drop_drop]
      have hlt : l + d < j := by unfold d; omega
      exact ih _ hlt (by unfold d; omega) (hd ▸ hψ) fun t ht ht' => hφ t ht (ht'.trans hlt)
  · rintro ⟨j, hj, -, hψ, hφ⟩
    exact ⟨j, hj, hψ, hφ⟩

-- On a complete traversal, either the right operand of release persists, or the
-- first failure of the left operand of until provides a release witness.
private theorem neg_until_window (p q : ℕ → Prop) (i e : ℕ) :
    (¬ ∃ j, i ≤ j ∧ j < e ∧ q j ∧ ∀ t, i ≤ t → t < j → p t) ↔
      (∀ j, i ≤ j → j < e → ¬ q j) ∨
        ∃ j, i ≤ j ∧ j < e ∧ ¬ p j ∧ ∀ t, i ≤ t → t < j + 1 → ¬ q t := by
  classical
  constructor
  · intro h
    by_cases hex : ∃ j, i ≤ j ∧ j < e ∧ ¬ p j
    · obtain ⟨hj, he, hp⟩ := Nat.find_spec hex
      refine Or.inr ⟨_, hj, he, hp, fun t ht htj hq => h ⟨t, ht, by omega, hq, ?_⟩⟩
      intro m hm hmt
      by_contra hpm
      exact Nat.find_min hex (show m < Nat.find hex by omega) ⟨hm, by omega, hpm⟩
    · refine Or.inl fun j hj he hq => h ⟨j, hj, he, hq, ?_⟩
      exact fun m hm hmj => by_contra fun hp => hex ⟨m, hm, hmj.trans he, hp⟩
  · rintro (h | ⟨m, hm, -, hp, hq⟩) ⟨j, hj, he, hψ, hφ⟩
    · exact h j hj he hψ
    · by_cases hlt : m < j
      · exact hp (hφ m hm hlt)
      · exact hq j hj (by omega) hψ

private theorem eval_loop (hl : l ≤ k) (φ : Formula Atom) (b : Bool) (i : ℕ) :
    let w : ωSequence (Fin n → Bool) := ⟨(fun t j => a (t, j)) ∘ loopIndex k l⟩
    let v := fun s p => (holds p).eval s = true
    (translate holds k (some l) φ b (loopIndex k l i)).eval a = true ↔
      if b then Satisfies v (w.drop i) φ else ¬ Satisfies v (w.drop i) φ := by
  intro w v
  have hw : w.drop (k + 1) = w.drop l := loop_drop _ hl
  induction φ generalizing b i with
  | atom p =>
    cases b <;> simp [translate, eval_rename, Satisfies.atom_iff, ωSequence.get_drop,
      Function.comp_def, w, v]
  | top => cases b <;> simp [translate, Satisfies.top_iff]
  | not φ ih => cases b <;> simp [translate, ih, Satisfies.not_iff]
  | and φ ψ ihφ ihψ =>
    cases b <;> simp only [translate, Bool.false_eq_true, ↓reduceIte, BoolExpr.eval_gate,
      Gate.eval, Bool.or_eq_true, Bool.and_eq_true, ihφ, ihψ, Satisfies.and_iff, not_and_or]
  | next φ ih =>
    simpa only [translate, ← loopIndex_succ, Satisfies.next_iff, SatisfiesAt,
      ωSequence.drop_drop] using ih b (i + 1)
  | «until» φ ψ ihφ ihψ =>
    rw [← drop_loopIndex hl hw i, until_window v hl hw]
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, neg_until_window] <;>
      simp [translate, Gate.eval, eval_disjRange, eval_conjRange, ihφ, ihψ]

/-- For each bound, the propositional formula has a satisfying assignment exactly when
the symbolically presented structure has a bounded witness. The version without totality
is derived here: only finite prefixes and their closures are at issue.

Source: [Biere et al., *Symbolic Model Checking without BDDs*
(§4, Theorem 16)][biere1999symbolic]. -/
theorem sat_encode_iff (φ : Formula Atom) (k : ℕ) :
    (∃ a, BoolExpr.Sat a (encode init step holds φ k)) ↔
      ModelsAt (KripkeStructure.ofFormulas init step holds) φ k := by
  trans ∃ s : ℕ → Fin n → Bool, (encode init step holds φ k).eval (Function.uncurry s) = true
  · exact ⟨fun ⟨a, h⟩ => ⟨Function.curry a, h⟩, fun ⟨s, h⟩ => ⟨Function.uncurry s, h⟩⟩
  refine exists_congr fun s => ?_
  have edge (i j : ℕ) : Function.uncurry s ∘ Sum.elim (Prod.mk i) (Prod.mk j) =
      Sum.elim (s i) (s j) := by funext x; cases x <;> rfl
  simp only [encode, BoolExpr.eval_gate, Gate.eval, Bool.and_eq_true, Bool.or_eq_true,
    BoolExpr.eval_not, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, eval_conjRange, eval_disjRange,
    eval_rename, edge, eval_prefix, Nat.zero_le, true_and, true_implies, Nat.lt_succ_iff,
    LTS.FiniteRun, KripkeStructure.mem_initial_ofFormulas_iff,
    KripkeStructure.tr_ofFormulas_iff, and_assoc]
  refine and_congr Iff.rfl (and_congr ?_ (or_congr Iff.rfl ?_))
  · exact ⟨fun h i hi => ⟨(), h i hi⟩, fun h i hi => (h i hi).elim fun _ ht => ht⟩
  refine exists_congr fun l => and_congr_right fun hl => and_congr Iff.rfl ?_
  exact eval_loop holds (Function.uncurry s) hl φ true 0

/-- **Bounded model checking for existential LTL.** Let `M` have all `n`-bit vectors as
states, with initial states, transitions and atom labels given by Boolean formulas, and let
each state have a successor. For every LTL formula `φ`, some infinite run from the initial
set satisfies `φ` iff some bound `k` admits a witness. At every bound, including zero,
`encode` is satisfiable iff a witness exists at that bound. It asserts the initial condition
and `k` transitions, then tests each possible closing edge with its loop translation or,
only in the absence of such edges, the open-prefix translation. No distinctness condition
is imposed on earlier states.

Source: [A. Biere, A. Cimatti, E. Clarke and Y. Zhu, *Symbolic Model Checking without BDDs*
(TACAS 1999, §§3–4, Definitions 1–6 and 10–15, Theorems 9 and 16)][biere1999symbolic]. -/
theorem boundedModelChecking (hM : CTL.Serial (KripkeStructure.ofFormulas init step holds).lts)
    (φ : Formula Atom) :
    let M := KripkeStructure.ofFormulas init step holds
    ((∃ w, IsRun M.lts M.initial w ∧ Satisfies M.label w φ) ↔ ∃ k, ModelsAt M φ k) ∧
      ∀ k, (∃ a, BoolExpr.Sat a (encode init step holds φ k)) ↔ ModelsAt M φ k :=
  ⟨exists_run_iff_exists_bound _ hM φ, sat_encode_iff init step holds φ⟩

end Cslib.LTL.BoundedModelChecking
