/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Logics.CTLStarFreshAtom
public import CSLibExt.Logics.LTL.DecidableModelChecking
public import CSLibExt.Logics.LTL.BuchiSize
public import Mathlib.Computability.TuringMachine.StackTuringMachine
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import MathlibExt.Computability.BinaryNatEncoding
import MathlibExt.Computability.Complexity
import MathlibExt.Computability.TuringMachine.Composition
import MathlibExt.Computability.TuringMachine.Program

/-!
# CTL* model checking by reduction to LTL

This module proves
`Cslib.CTLStarModelCheckingWanted.ctlstar_model_checking_wanted`: on every finite total Kripke
structure, replacing the quantified state formulas of a CTL* formula in postorder by fresh atoms
leaves a propositional formula that computes exactly the satisfying states, and two fixed finite
stack machines carry out the reduction and its universal LTL checks. The statement bounds their
exact halting times by a polynomial in the size of the explicit model times an exponential in the
size of the formula, and bounds the time of the reduction by a polynomial plus a constant multiple
of the total time of the LTL checks.

The definitions of the statement come first. Original atoms and fresh indices have disjoint types,
each fresh label is a materialized Boolean row, and a universal quantifier is processed as a
negated existential quantifier of the negated path. The complexity statement uses finite binary
encodings and actual steps of machines with finite control, finite memory and binary stacks. Model
size is the length of the explicit transition and labelling tables, including their dimensions.

## Proof

* **Correctness.** Induction on state and path formulas shows that each step of the reduction
  preserves satisfaction, uses only earlier fresh atoms, and adds at most one query per syntax
  node.
* **Machines.** A machine of a polynomial-time map is simulated by one with binary stacks, with a
  fixed-width code for its symbols, and the simulation is iterated until the first output bit says
  to stop.
* **Algorithm.** One round parses the input, compiles formulas by three passes over unary tokens,
  and decides a query by the transitive closure of the product of the model with the tableau
  automaton of the query. Bounded folds (`cfold`) scan their input list while rejecting
  accumulator updates of encoded length at least the `padOf` budget (derived from the input
  length and doubling pad), so each round runs in time polynomial in that budget.
* **Running time.** Starting from a one-bit doubling pad, the doubling pad doubles from round to
  round until it reaches a power of two whose exponent is linear in the size of the query. The
  checking machine then counts its pad down; when checks are present, a maximal query's check time
  (hence the sum of check times) is at least the square of the exponential part of the reduction
  time, and `a * b ≤ a ^ 2 + b ^ 2` bounds the reduction by a polynomial plus the check times.

Source: proof derived here for the CTL* model-checking reduction stated in
`WantedExt.Logic.CTLStarModelCheckingWanted` (T. Willemse, "Algorithms for Model Checking
(2IW55)", Lecture 1, "The temporal logics CTL*, CTL and LTL: syntax and semantics",
Eindhoven University of Technology, 2008 (not read; unverified)).
-/

@[expose] public section

namespace Cslib.CTLStarModelCheckingWanted

open CTLStar

/-- Existential LTL satisfaction, computed by complementing a universal check of its negation. -/
def existsB {S A : Type*} [Fintype S] [DecidableEq S]
    (lts : LTS S Unit) [∀ s a t, Decidable (lts.Tr s a t)]
    (v : S → A → Bool) (π : LTL.Formula A) (s : S) : Bool :=
  !LTL.ModelChecking.checkB lts {s} (fun t a => v t a = true) (.not π)

/-- The executable existential test at `s` is true exactly when some path from `s` satisfies the
embedded LTL formula, in CTL* semantics. -/
theorem existsB_iff {S A : Type*} [Fintype S] [DecidableEq S]
    (lts : LTS S Unit) [∀ s a t, Decidable (lts.Tr s a t)]
    (v : S → A → Bool) (π : LTL.Formula A) (s : S) :
    existsB lts v π s = true ↔
      StateSat lts (fun t a => v t a = true) (.exists (embedLTL π)) s := by
  classical
  rw [existsB, Bool.not_eq_true', Bool.eq_false_iff]
  change (¬ LTL.ModelChecking.checkB lts {s} (fun t a => v t a = true) (.not π) = true) ↔ _
  rw [LTL.ModelChecking.checkB_iff]
  constructor
  · intro h
    by_contra hn
    apply h
    intro w hw
    obtain ⟨h0, hrun⟩ := (LTL.ModelChecking.isRun_iff lts {s} w).mp hw
    change ¬ LTL.Word.Satisfies (fun t a => v t a = true) w π
    intro hπ
    apply hn
    refine ⟨fun i => w i, ?_, hrun, ?_⟩
    · simpa using h0
    · exact (embedLTL_sat π _).mpr hπ
  · rintro ⟨run, h0, hrun, hπ⟩ h
    have hw : LTL.ModelChecking.IsRun lts {s} ⟨run⟩ :=
      (LTL.ModelChecking.isRun_iff lts {s} ⟨run⟩).mpr
        ⟨by simpa using h0, hrun⟩
    exact h ⟨run⟩ hw ((embedLTL_sat π run).mp hπ)

/-- The fresh-atom abstraction lemma holds when the fresh atom's label is computed by the LTL
checker. -/
theorem replace_with_existsB {S A : Type*} [Fintype S] [DecidableEq S]
    (lts : LTS S Unit) [∀ s a t, Decidable (lts.Tr s a t)]
    (v : S → A → Bool) (π : LTL.Formula A) :
    (∀ φ s, StateSat lts (fun t a => v t a = true) φ s ↔
      StateSat lts (fun t a => Option.elim a (existsB lts v π t = true)
        (fun b => v t b = true))
        (φ.replaceStateSubformula (.exists (embedLTL π))) s) ∧
    (∀ ρ run, PathSat lts (fun t a => v t a = true) ρ run ↔
      PathSat lts (fun t a => Option.elim a (existsB lts v π t = true)
        (fun b => v t b = true))
        (ρ.replaceStateSubformula (.exists (embedLTL π))) run) := by
  have hv : (fun t a => Option.elim a
      (StateSat lts (fun s b => v s b = true) (.exists (embedLTL π)) t)
      (fun b => v t b = true)) =
      (fun t a => Option.elim a (existsB lts v π t = true)
        (fun b => v t b = true)) := by
    funext t a
    cases a with
    | none => exact propext (existsB_iff lts v π t).symm
    | some b => rfl
  simpa only [hv] using stateSat_pathSat_replace_state_subformula lts
    (fun t a => v t a = true) (.exists (embedLTL π))


mutual
/-- Number of occurrences in a CTL* state-formula syntax tree. -/
def stateSize {A : Type*} : StateFormula A → ℕ
  | .atom _ | .top => 1
  | .not φ => stateSize φ + 1
  | .and φ ψ => stateSize φ + stateSize ψ + 1
  | .exists π | .forall π => pathSize π + 1

/-- Number of occurrences in a CTL* path-formula syntax tree. -/
def pathSize {A : Type*} : PathFormula A → ℕ
  | .state φ => stateSize φ + 1
  | .not π | .next π => pathSize π + 1
  | .and π ρ | .until π ρ => pathSize π + pathSize ρ + 1
end

/-- A finite state-labelled transition system presented by Boolean transition and proposition
tables; totality is not required here. -/
structure Model (n k : ℕ) where
  transition : Fin n → Fin n → Bool
  label : Fin n → Fin k → Bool

/-- The canonical LTS associated with a Kripke transition table. -/
def Model.lts {n k : ℕ} (M : Model n k) : LTS (Fin n) Unit where
  Tr s _ t := M.transition s t = true

instance Model.ltsTrDecidable {n k : ℕ} (M : Model n k) (s : Fin n) (a : Unit)
    (t : Fin n) : Decidable (M.lts.Tr s a t) :=
  inferInstanceAs (Decidable (M.transition s t = true))

/-- The current valuation, retaining original labels and looking up materialized fresh rows. -/
def valuation {n k : ℕ} (M : Model n k) (rows : List (List Bool))
    (s : Fin n) : Fin k ⊕ ℕ → Bool
  | .inl a => M.label s a
  | .inr i => (rows.getD i []).getD s.val false

/-- Reduction data: the compiled formula, fresh label rows, and the paths checked in order. -/
structure Reduction (n k : ℕ) where
  formula : LTL.Formula (Fin k ⊕ ℕ)
  rows : List (List Bool)
  queries : List (LTL.Formula (Fin k ⊕ ℕ))

/-- Process one quantified path after its inner quantified state formulas have been eliminated. -/
def abstractPath {n k : ℕ} (M : Model n k) (r : Reduction n k)
    (universal : Bool) : Reduction n k :=
  let π := if universal then .not r.formula else r.formula
  let row := List.ofFn fun s : Fin n => existsB M.lts (valuation M r.rows) π s
  let atom := LTL.Formula.atom (.inr r.rows.length)
  ⟨if universal then .not atom else atom, r.rows ++ [row], r.queries ++ [π]⟩

mutual
/-- Postorder elimination of path quantifiers from a CTL* state formula. -/
def reduceState {n k : ℕ} (M : Model n k) :
    StateFormula (Fin k) → Reduction n k → Reduction n k
  | .atom a, r => { r with formula := .atom (.inl a) }
  | .top, r => { r with formula := .top }
  | .not φ, r =>
      let q := reduceState M φ r
      { q with formula := .not q.formula }
  | .and φ ψ, r =>
      let q := reduceState M φ r
      let t := reduceState M ψ q
      { t with formula := .and q.formula t.formula }
  | .exists π, r => abstractPath M (reducePath M π r) false
  | .forall π, r => abstractPath M (reducePath M π r) true

/-- Compile a path into LTL, processing embedded state formulas before the enclosing quantifier. -/
def reducePath {n k : ℕ} (M : Model n k) :
    PathFormula (Fin k) → Reduction n k → Reduction n k
  | .state φ, r => reduceState M φ r
  | .not π, r =>
      let q := reducePath M π r
      { q with formula := .not q.formula }
  | .and π ρ, r =>
      let q := reducePath M π r
      let t := reducePath M ρ q
      { t with formula := .and q.formula t.formula }
  | .next π, r =>
      let q := reducePath M π r
      { q with formula := .next q.formula }
  | .until π ρ, r =>
      let q := reducePath M π r
      let t := reducePath M ρ q
      { t with formula := .until q.formula t.formula }
end

/-- The complete reduction, starting with no fresh propositions. -/
def reduce {n k : ℕ} (M : Model n k) (φ : StateFormula (Fin k)) : Reduction n k :=
  reduceState M φ ⟨.top, [], []⟩

/-- Evaluation on a constant word; on the propositional fragment this reads only its labels. -/
def evalLabels {A : Type*} (v : A → Bool) : LTL.Formula A → Bool
  | .atom a => v a
  | .top => true
  | .not φ => !evalLabels v φ
  | .and φ ψ => evalLabels v φ && evalLabels v ψ
  | .next φ => evalLabels v φ
  | .until _ ψ => evalLabels v ψ

/-- Recognize the propositional fragment of the existing LTL syntax. -/
def propositional {A : Type*} : LTL.Formula A → Prop
  | .atom _ | .top => True
  | .not φ => propositional φ
  | .and φ ψ => propositional φ ∧ propositional ψ
  | .next _ | .until _ _ => False

/-- All fresh references in a compiled formula precede a given fresh index. -/
def referencesBefore {k : ℕ} (i : ℕ) : LTL.Formula (Fin k ⊕ ℕ) → Prop
  | .atom (.inl _) | .top => True
  | .atom (.inr j) => j < i
  | .not φ | .next φ => referencesBefore i φ
  | .and φ ψ | .until φ ψ => referencesBefore i φ ∧ referencesBefore i ψ

/-- A prefix-free unary natural-number code. -/
def codeNat (n : ℕ) : List Bool := List.replicate n true ++ [false]

mutual
/-- Prefix encoding of CTL* state formulas over a finite atom alphabet. -/
def codeState {k : ℕ} : StateFormula (Fin k) → List Bool
  | .atom a => codeNat 0 ++ codeNat a.val
  | .top => codeNat 1
  | .not φ => codeNat 2 ++ codeState φ
  | .and φ ψ => codeNat 3 ++ codeState φ ++ codeState ψ
  | .exists π => codeNat 4 ++ codePath π
  | .forall π => codeNat 5 ++ codePath π

/-- Prefix encoding of CTL* path formulas. -/
def codePath {k : ℕ} : PathFormula (Fin k) → List Bool
  | .state φ => codeNat 0 ++ codeState φ
  | .not π => codeNat 1 ++ codePath π
  | .and π ρ => codeNat 2 ++ codePath π ++ codePath ρ
  | .next π => codeNat 3 ++ codePath π
  | .until π ρ => codeNat 4 ++ codePath π ++ codePath ρ
end

/-- Prefix encoding of compiled LTL; even atom codes are original, odd codes are fresh. -/
def codeLTL {k : ℕ} : LTL.Formula (Fin k ⊕ ℕ) → List Bool
  | .atom (.inl a) => codeNat 0 ++ codeNat (2 * a.val)
  | .atom (.inr i) => codeNat 0 ++ codeNat (2 * i + 1)
  | .top => codeNat 1
  | .not φ => codeNat 2 ++ codeLTL φ
  | .and φ ψ => codeNat 3 ++ codeLTL φ ++ codeLTL ψ
  | .next φ => codeNat 4 ++ codeLTL φ
  | .until φ ψ => codeNat 5 ++ codeLTL φ ++ codeLTL ψ

/-- Explicit model encoding, with transition and valuation matrices in row order. -/
def codeModel {n k : ℕ} (M : Model n k) : List Bool :=
  codeNat n ++ codeNat k ++
    (List.ofFn fun s : Fin n => List.ofFn fun t : Fin n => M.transition s t).flatten ++
    (List.ofFn fun s : Fin n => List.ofFn fun a : Fin k => M.label s a).flatten

/-- Encoding of a universal LTL check of a negated query at one initial state. -/
def codeCheck {n k : ℕ} (M : Model n k) (rows : List (List Bool))
    (π : LTL.Formula (Fin k ⊕ ℕ)) (s : Fin n) : List Bool :=
  codeModel M ++ codeNat rows.length ++ rows.flatten ++ codeNat s.val ++ codeLTL (.not π)

/-- Observable reduction output: final labels, propositional formula, queries, and fresh rows. -/
def codeOutput {n k : ℕ} (M : Model n k) (r : Reduction n k) : List Bool :=
  (List.ofFn fun s : Fin n => evalLabels (valuation M r.rows s) r.formula) ++
    codeLTL r.formula ++ codeNat r.queries.length ++
    (r.queries.map codeLTL).flatten ++ r.rows.flatten

/-- A stack machine with finite control, finite internal memory, and binary stacks. -/
structure Machine where
  stackCount : ℕ
  controlCount : ℕ
  memoryCount : ℕ
  stackCount_pos : 0 < stackCount
  controlCount_pos : 0 < controlCount
  memoryCount_pos : 0 < memoryCount
  program : Fin controlCount → Turing.TM2.Stmt (fun _ : Fin stackCount => Bool)
    (Fin controlCount) (Fin memoryCount)

/-- Initial configuration, with the input on stack zero. -/
def Machine.initial (P : Machine) (input : List Bool) :
    Turing.TM2.Cfg (fun _ : Fin P.stackCount => Bool) (Fin P.controlCount) (Fin P.memoryCount) :=
  ⟨some ⟨0, P.controlCount_pos⟩, ⟨0, P.memoryCount_pos⟩,
    fun i => if i.val = 0 then input else []⟩

/-- One real stack-machine step, leaving a halted configuration unchanged. -/
def Machine.advance (P : Machine)
    (c : Turing.TM2.Cfg (fun _ : Fin P.stackCount => Bool) (Fin P.controlCount)
      (Fin P.memoryCount)) :
    Turing.TM2.Cfg (fun _ : Fin P.stackCount => Bool) (Fin P.controlCount) (Fin P.memoryCount) :=
  (Turing.TM2.step P.program c).getD c

/-- Exact halting time and output on stack zero, measured by iteration of the machine's step
function. -/
def Runs (P : Machine) (input output : List Bool) (time : ℕ) : Prop :=
  let c := P.advance^[time] (P.initial input)
  c.l = none ∧ c.stk ⟨0, P.stackCount_pos⟩ = output ∧
    ∀ j < time, (P.advance^[j] (P.initial input)).l ≠ none

end Cslib.CTLStarModelCheckingWanted

end

namespace Cslib.CTLStarModelCheckingWanted

/-! ### Correctness of the reduction -/

section

open CTLStar

section Sem

variable {n k : ℕ}

private theorem existsB_iff_run (M : Model n k) {A : Type*} (v : Fin n → A → Bool)
    (π : LTL.Formula A)
    (s : Fin n) : existsB M.lts v π s = true ↔
      ∃ run : ℕ → Fin n, run 0 = s ∧ LTS.OmegaRun (lts := M.lts) run ∧
        LTL.Word.Satisfies (fun t a => v t a = true) ⟨run⟩ π := by
  rw [existsB, Bool.not_eq_true', ← Bool.not_eq_true, LTL.ModelChecking.checkB_iff]
  constructor
  · intro h
    by_contra hc
    refine h fun w hw hs => hc ⟨w.get, ?_, ?_, hs⟩
    · exact ((LTL.ModelChecking.isRun_iff _ _ _).1 hw).1
    · exact ((LTL.ModelChecking.isRun_iff _ _ _).1 hw).2
  · rintro ⟨run, h0, hr, hs⟩ h
    exact h ⟨run⟩ ((LTL.ModelChecking.isRun_iff _ _ _).2 ⟨h0, hr⟩) hs

private theorem sat_congr {A S : Type*} {v v' : S → A → Prop} {P : A → Prop}
    (h : ∀ s a, P a → (v s a ↔ v' s a)) :
    ∀ (f : LTL.Formula A) (w : ωSequence S),
      (LTL.Formula.rec (motive := fun _ => Prop) (fun a => P a) True (fun _ p => p)
        (fun _ _ p q => p ∧ q) (fun _ p => p) (fun _ _ p q => p ∧ q) f) →
      (LTL.Word.Satisfies v w f ↔ LTL.Word.Satisfies v' w f)
  | .atom _, _, hf => h _ _ hf
  | .top, _, _ => Iff.rfl
  | .not f, w, hf => not_congr (sat_congr h f w hf)
  | .and f g, w, hf => and_congr (sat_congr h f w hf.1) (sat_congr h g w hf.2)
  | .next f, w, hf => sat_congr h f w.tail hf
  | .until f g, _, hf => exists_congr fun _ =>
      and_congr (sat_congr h g _ hf.2) (forall₂_congr fun _ _ => sat_congr h f _ hf.1)

private theorem refs_rec (i : ℕ) (f : LTL.Formula (Fin k ⊕ ℕ)) (h : referencesBefore i f) :
    LTL.Formula.rec (motive := fun _ => Prop)
      (fun a => Sum.elim (fun _ => True) (fun j => j < i) a) True (fun _ p => p)
        (fun _ _ p q => p ∧ q) (fun _ p => p) (fun _ _ p q => p ∧ q) f := by
  induction f with
  | atom a =>
    cases a with
    | inl a => trivial
    | inr j => exact h
  | top => trivial
  | not f ih => exact ih h
  | and f g ihf ihg => exact ⟨ihf h.1, ihg h.2⟩
  | next f ih => exact ih h
  | «until» f g ihf ihg => exact ⟨ihf h.1, ihg h.2⟩

private theorem refs_mono {i j : ℕ} (hij : i ≤ j) (f : LTL.Formula (Fin k ⊕ ℕ))
    (h : referencesBefore i f) : referencesBefore j f := by
  induction f with
  | atom a => cases a with
    | inl a => trivial
    | inr a => exact lt_of_lt_of_le h hij
  | top => trivial
  | not f ih => exact ih h
  | and f g ihf ihg => exact ⟨ihf h.1, ihg h.2⟩
  | next f ih => exact ih h
  | «until» f g ihf ihg => exact ⟨ihf h.1, ihg h.2⟩

private theorem val_append (M : Model n k) (L R : List (List Bool)) (s : Fin n) (a : Fin k ⊕ ℕ)
    (h : Sum.elim (fun _ => True) (fun j => j < L.length) a) :
    valuation M (L ++ R) s a = valuation M L s a := by
  cases a with
  | inl a => rfl
  | inr j =>
    change j < L.length at h
    simp [valuation, List.getD_eq_getElem?_getD, List.getElem?_append_left h]

private theorem sat_append (M : Model n k) (L R : List (List Bool)) (f : LTL.Formula (Fin k ⊕ ℕ))
    (h : referencesBefore L.length f) (w : ωSequence (Fin n)) :
    LTL.Word.Satisfies (fun t a => valuation M (L ++ R) t a = true) w f ↔
      LTL.Word.Satisfies (fun t a => valuation M L t a = true) w f :=
  sat_congr (fun s a ha => by rw [val_append M L R s a ha]) f w
    (refs_rec _ f h)

private theorem sat_prop {A S : Type*} (v : S → A → Bool) (f : LTL.Formula A) (h : propositional f)
    (w : ωSequence S) :
    LTL.Word.Satisfies (fun t a => v t a = true) w f ↔ evalLabels (v (w 0)) f = true := by
  induction f with
  | atom a => exact Iff.rfl
  | top => simp [LTL.Word.Satisfies, evalLabels]
  | not f ih =>
    have := ih h
    simp only [LTL.Word.Satisfies, evalLabels, this]
    simp
  | and f g ihf ihg =>
    simp only [LTL.Word.Satisfies, evalLabels, ihf h.1, ihg h.2, Bool.and_eq_true]
  | next f ih => exact h.elim
  | «until» f g ihf ihg => exact h.elim

private theorem eval_append (M : Model n k) (L R : List (List Bool)) (f : LTL.Formula (Fin k ⊕ ℕ))
    (h : referencesBefore L.length f) (hp : propositional f) (s : Fin n) :
    evalLabels (valuation M (L ++ R) s) f = evalLabels (valuation M L s) f := by
  have h1 := sat_append M L R f h ⟨fun _ => s⟩
  rw [sat_prop _ f hp, sat_prop _ f hp] at h1
  exact Bool.eq_iff_iff.2 h1

/-- The bookkeeping invariant. -/
private structure Good (M : Model n k) (B : ℕ) (r : Reduction n k) : Prop where
  len : r.rows.length = r.queries.length
  row : ∀ row ∈ r.rows, row.length = n
  size : ∀ q ∈ r.queries, q.size ≤ B
  spec : ∀ i (h : i < r.queries.length), referencesBefore i r.queries[i] ∧
    ∀ s : Fin n, (r.rows.getD i []).getD s.val false =
      existsB M.lts (valuation M (r.rows.take i)) r.queries[i] s

/-- One reduction step from `r` to `q` with at most `c` new queries. -/
private structure Ste (M : Model n k) (B c : ℕ) (r q : Reduction n k) : Prop where
  good : Good M B q
  ext : ∃ R, q.rows = r.rows ++ R
  count : q.queries.length ≤ r.queries.length + c
  refs : referencesBefore q.rows.length q.formula

private theorem Ste.trans {M : Model n k} {B c d : ℕ} {r q t : Reduction n k} (h : Ste M B c r q)
    (h' : Ste M B d q t) : Ste M B (c + d) r t := by
  obtain ⟨R, hR⟩ := h.ext
  obtain ⟨R', hR'⟩ := h'.ext
  have := h.count
  have := h'.count
  exact ⟨h'.good, ⟨R ++ R', by rw [hR', hR, List.append_assoc]⟩, by omega, h'.refs⟩

private theorem Ste.with {M : Model n k} {B c d : ℕ} {r q : Reduction n k} (h : Ste M B c r q)
    (f : LTL.Formula (Fin k ⊕ ℕ)) (hf : referencesBefore q.rows.length f) (hcd : c ≤ d) :
    Ste M B d r { q with formula := f } :=
  ⟨⟨h.good.len, h.good.row, h.good.size, h.good.spec⟩, h.ext, by have := h.count; simp; omega, hf⟩

private theorem Ste.refs_le {M : Model n k} {B c d : ℕ} {r q t : Reduction n k} (h : Ste M B c r q)
    (h' : Ste M B d q t) : referencesBefore t.rows.length q.formula := by
  obtain ⟨R, hR⟩ := h'.ext
  refine refs_mono ?_ _ h.refs
  rw [hR]; simp

private theorem ste_abstract (M : Model n k) {B c : ℕ} {r q : Reduction n k} (u : Bool)
    (h : Ste M B c r q) (hB : q.formula.size + 1 ≤ B) :
    Ste M B (c + 1) r (abstractPath M q u) := by
  obtain ⟨R, hR⟩ := h.ext
  have hl := h.good.len
  set π : LTL.Formula (Fin k ⊕ ℕ) := if u then .not q.formula else q.formula with hπ
  have hπr : referencesBefore q.rows.length π := by
    have := h.refs
    cases u <;> simpa [hπ, referencesBefore] using this
  have hπs : π.size ≤ B := by
    cases u <;> simp [hπ, LTL.Formula.size] <;> omega
  refine ⟨⟨?_, ?_, ?_, ?_⟩,
    ⟨R ++ _, by simp only [abstractPath, hR, List.append_assoc]; rfl⟩, ?_, ?_⟩
  · simp [abstractPath, hl]
  · intro row hrow
    simp only [abstractPath, List.mem_append, List.mem_singleton] at hrow
    rcases hrow with hrow | rfl
    · exact h.good.row _ hrow
    · simp
  · intro p hp
    simp only [abstractPath, List.mem_append, List.mem_singleton] at hp
    rcases hp with hp | rfl
    · exact h.good.size _ hp
    · exact hπs
  · intro i hi
    simp only [abstractPath, List.length_append, List.length_singleton] at hi
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi' | rfl
    · have h1 := h.good.spec i hi'
      have hi2 : i < q.rows.length := by omega
      simp only [abstractPath, List.getElem_append_left hi']
      refine ⟨h1.1, fun s => ?_⟩
      rw [List.take_append_of_le_length hi2.le, ← h1.2 s]
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi2]
    · simp only [abstractPath, List.getElem_concat_length]
      rw [← hl]
      refine ⟨hπr, fun s => ?_⟩
      rw [List.take_left]
      simp [List.getD_eq_getElem?_getD]
  · have := h.count
    simp only [abstractPath, List.length_append, List.length_singleton]
    omega
  · cases u <;> simp [abstractPath, referencesBefore]

private theorem abstract_sat (M : Model n k) (q : Reduction n k) (u : Bool) (s : Fin n) :
    evalLabels (valuation M (abstractPath M q u).rows s) (abstractPath M q u).formula = true ↔
      if u then ∀ run, run 0 = s → LTS.OmegaRun (lts := M.lts) run →
          LTL.Word.Satisfies (fun t a => valuation M q.rows t a = true) ⟨run⟩ q.formula
        else ∃ run, run 0 = s ∧ LTS.OmegaRun (lts := M.lts) run ∧
          LTL.Word.Satisfies (fun t a => valuation M q.rows t a = true) ⟨run⟩ q.formula := by
  have key : ∀ (π : LTL.Formula (Fin k ⊕ ℕ)),
      valuation M (q.rows ++ [List.ofFn fun s : Fin n => existsB M.lts (valuation M q.rows) π s]) s
        (.inr q.rows.length) = existsB M.lts (valuation M q.rows) π s := by
    intro π
    simp [valuation, List.getD_eq_getElem?_getD]
  cases u with
  | false =>
    simp only [abstractPath, evalLabels, Bool.false_eq_true, ite_false]
    rw [key, existsB_iff_run]
  | true =>
    simp only [abstractPath, evalLabels, ite_true]
    rw [key, Bool.not_eq_true', ← Bool.not_eq_true, existsB_iff_run]
    simp only [LTL.Word.Satisfies]
    push Not
    rfl

mutual
private theorem state_main (M : Model n k) (B : ℕ) : ∀ (φ : StateFormula (Fin k))
    (r : Reduction n k),
    stateSize φ + 1 ≤ B → Good M B r →
      Ste M B (stateSize φ) r (reduceState M φ r) ∧
      propositional (reduceState M φ r).formula ∧
      (reduceState M φ r).formula.size ≤ stateSize φ ∧
      ∀ s, evalLabels (valuation M (reduceState M φ r).rows s) (reduceState M φ r).formula = true ↔
        StateSat M.lts (fun t a => M.label t a = true) φ s
  | .atom a, r, _, h => by
    refine ⟨⟨⟨h.len, h.row, h.size, h.spec⟩, ⟨[], by simp [reduceState]⟩, by simp [reduceState],
      trivial⟩, trivial, le_rfl, fun s => Iff.rfl⟩
  | .top, r, _, h => by
    refine ⟨⟨⟨h.len, h.row, h.size, h.spec⟩, ⟨[], by simp [reduceState]⟩, by simp [reduceState],
      trivial⟩, trivial, le_rfl, fun s => by simp [reduceState, evalLabels, StateSat]⟩
  | .not φ, r, hB, h => by
    simp only [stateSize] at hB ⊢
    obtain ⟨h1, h2, h3, h4⟩ := state_main M B φ r (by omega) h
    refine ⟨h1.with (.not _) h1.refs (by omega), h2, ?_, fun s => ?_⟩
    · simp only [reduceState, LTL.Formula.size]; omega
    · have := h4 s
      simp only [reduceState, evalLabels, StateSat, ← this]
      simp
  | .and φ ψ, r, hB, h => by
    simp only [stateSize] at hB ⊢
    obtain ⟨h1, h2, h3, h4⟩ := state_main M B φ r (by omega) h
    obtain ⟨g1, g2, g3, g4⟩ := state_main M B ψ _ (by omega) h1.good
    refine ⟨(h1.trans g1).with (.and _ _) ⟨h1.refs_le g1, g1.refs⟩ (by omega), ⟨h2, g2⟩, ?_,
      fun s => ?_⟩
    · simp only [reduceState, LTL.Formula.size]; omega
    · obtain ⟨R, hR⟩ := g1.ext
      have e : evalLabels (valuation M (reduceState M ψ (reduceState M φ r)).rows s)
          (reduceState M φ r).formula = evalLabels (valuation M (reduceState M φ r).rows s)
          (reduceState M φ r).formula := by
        rw [hR, eval_append M _ _ _ h1.refs h2]
      simp only [reduceState, evalLabels, StateSat, Bool.and_eq_true, g4 s]
      rw [e, h4 s]
  | .exists π, r, hB, h => by
    simp only [stateSize] at hB ⊢
    obtain ⟨h1, h2, h3⟩ := path_main M B π r (by omega) h
    refine ⟨ste_abstract M false h1 (by omega), by simp [reduceState, abstractPath, propositional],
      ?_, fun s => ?_⟩
    · simp [reduceState, abstractPath, LTL.Formula.size]
    · simp only [reduceState]
      rw [abstract_sat M _ false s]
      simp only [Bool.false_eq_true, ite_false, StateSat]
      exact exists_congr fun run => and_congr_right fun _ => and_congr_right fun _ => h3 run
  | .forall π, r, hB, h => by
    simp only [stateSize] at hB ⊢
    obtain ⟨h1, h2, h3⟩ := path_main M B π r (by omega) h
    refine ⟨ste_abstract M true h1 (by omega), by simp [reduceState, abstractPath, propositional],
      ?_, fun s => ?_⟩
    · have : 1 ≤ pathSize π := by cases π <;> simp [pathSize]
      simp [reduceState, abstractPath, LTL.Formula.size]; omega
    · simp only [reduceState]
      rw [abstract_sat M _ true s]
      simp only [ite_true, StateSat]
      exact forall_congr' fun run => imp_congr_right fun _ => imp_congr_right fun _ => h3 run

private theorem path_main (M : Model n k) (B : ℕ) : ∀ (π : PathFormula (Fin k)) (r : Reduction n k),
    pathSize π + 1 ≤ B → Good M B r →
      Ste M B (pathSize π) r (reducePath M π r) ∧
      (reducePath M π r).formula.size ≤ pathSize π ∧
      ∀ run : ℕ → Fin n, LTL.Word.Satisfies
          (fun t a => valuation M (reducePath M π r).rows t a = true) ⟨run⟩
          (reducePath M π r).formula ↔
        PathSat M.lts (fun t a => M.label t a = true) π run
  | .state φ, r, hB, h => by
    simp only [pathSize] at hB ⊢
    obtain ⟨h1, h2, h3, h4⟩ := state_main M B φ r (by omega) h
    refine ⟨⟨h1.good, h1.ext, h1.count.trans (by omega), h1.refs⟩, ?_, fun run => ?_⟩
    · simp only [reducePath]; omega
    · simp only [reducePath]
      rw [sat_prop _ _ h2]
      exact h4 (run 0)
  | .not π, r, hB, h => by
    simp only [pathSize] at hB ⊢
    obtain ⟨h1, h3, h4⟩ := path_main M B π r (by omega) h
    refine ⟨h1.with (.not _) h1.refs (by omega), ?_, fun run => not_congr (h4 run)⟩
    simp only [reducePath, LTL.Formula.size]; omega
  | .next π, r, hB, h => by
    simp only [pathSize] at hB ⊢
    obtain ⟨h1, h3, h4⟩ := path_main M B π r (by omega) h
    refine ⟨h1.with (.next _) h1.refs (by omega), ?_, fun run => h4 (Semantics.shiftSeq run 1)⟩
    simp only [reducePath, LTL.Formula.size]; omega
  | .and π ρ, r, hB, h => by
    simp only [pathSize] at hB ⊢
    obtain ⟨h1, h3, h4⟩ := path_main M B π r (by omega) h
    obtain ⟨g1, g3, g4⟩ := path_main M B ρ _ (by omega) h1.good
    refine ⟨(h1.trans g1).with (.and _ _) ⟨h1.refs_le g1, g1.refs⟩ (by omega), ?_, fun run => ?_⟩
    · simp only [reducePath, LTL.Formula.size]; omega
    · obtain ⟨R, hR⟩ := g1.ext
      refine and_congr ?_ (g4 run)
      have := sat_append M _ R _ h1.refs ⟨run⟩
      rw [← hR] at this
      exact this.trans (h4 run)
  | .until π ρ, r, hB, h => by
    simp only [pathSize] at hB ⊢
    obtain ⟨h1, h3, h4⟩ := path_main M B π r (by omega) h
    obtain ⟨g1, g3, g4⟩ := path_main M B ρ _ (by omega) h1.good
    refine ⟨(h1.trans g1).with (.until _ _) ⟨h1.refs_le g1, g1.refs⟩ (by omega), ?_,
      fun run => ?_⟩
    · simp only [reducePath, LTL.Formula.size]; omega
    · obtain ⟨R, hR⟩ := g1.ext
      refine exists_congr fun j => and_congr (g4 (Semantics.shiftSeq run j))
        (forall₂_congr fun i _ => ?_)
      have := sat_append M _ R _ h1.refs ⟨Semantics.shiftSeq run i⟩
      rw [← hR] at this
      exact this.trans (h4 _)
end

private theorem reduce_main (M : Model n k) (φ : StateFormula (Fin k)) :
    Ste M (stateSize φ + 1) (stateSize φ) ⟨.top, [], []⟩ (reduce M φ) ∧
      propositional (reduce M φ).formula ∧
      ∀ s, evalLabels (valuation M (reduce M φ).rows s) (reduce M φ).formula = true ↔
        StateSat M.lts (fun t a => M.label t a = true) φ s := by
  obtain ⟨h1, h2, -, h4⟩ := state_main M (stateSize φ + 1) φ ⟨.top, [], []⟩ le_rfl
    ⟨rfl, by simp, by simp, by simp⟩
  exact ⟨h1, h2, h4⟩

end Sem

end

/-! ### Finite stack machines with binary stacks -/

section

open _root_.Turing Function MetaMathlibExt.TM2Program

namespace Loop

/-! ### Runs and exact halting -/

private theorem Run.uncons {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    {M : Λ → TM2.Stmt Γ Λ σ} {t : ℕ} {c d : TM2.Cfg Γ Λ σ} (h : Run M (t + 1) c d) :
    ∃ c', TM2.step M c = some c' ∧ Run M t c' d := by
  unfold Run at h
  rw [iterate_succ_apply] at h
  change (flip bind (TM2.step M))^[t] (TM2.step M c) = _ at h
  cases hc : TM2.step M c with
  | none => rw [hc, iter_none] at h; cases h
  | some c' => rw [hc] at h; exact ⟨c', rfl, h⟩

private theorem advance_run (P : Machine) {t : ℕ} : ∀ {c d}, Run P.program t c d →
    P.advance^[t] c = d ∧ ∀ j < t, (P.advance^[j] c).l ≠ none := by
  induction t with
  | zero =>
    intro c d h
    exact ⟨Option.some.inj h, by simp⟩
  | succ t ih =>
    intro c d h
    obtain ⟨c', h1, h2⟩ := Run.uncons h
    have ha : P.advance c = c' := by simp [Machine.advance, h1]
    obtain ⟨i1, i2⟩ := ih h2
    refine ⟨by rw [iterate_succ_apply, ha, i1], fun j hj => ?_⟩
    cases j with
    | zero =>
      intro h0
      obtain ⟨l, v, S⟩ := c
      simp only [iterate_zero, id_eq] at h0
      subst h0
      simp [TM2.step] at h1
    | succ j => rw [iterate_succ_apply, ha]; exact i2 j (by omega)

/-! ### Symbols that can occur on a stack -/

variable {K : Type} {Γ : K → Type} {Λ σ : Type}

/-- Every symbol pushed by a statement lies in the given sets. -/
private def Syms (F : ∀ k, Set (Γ k)) : TM2.Stmt Γ Λ σ → Prop
  | .push k f q => (∀ s, f s ∈ F k) ∧ Syms F q
  | .peek _ _ q | .pop _ _ q | .load _ q => Syms F q
  | .branch _ p q => Syms F p ∧ Syms F q
  | .goto _ | .halt => True

private theorem Syms.mono {F G : ∀ k, Set (Γ k)} (h : ∀ k, F k ⊆ G k) :
    ∀ q : TM2.Stmt Γ Λ σ, Syms F q → Syms G q
  | .push _ _ q, hq => ⟨fun s => h _ (hq.1 s), Syms.mono h q hq.2⟩
  | .peek _ _ q, hq | .pop _ _ q, hq | .load _ q, hq => Syms.mono h q hq
  | .branch _ p q, hq => ⟨Syms.mono h p hq.1, Syms.mono h q hq.2⟩
  | .goto _, _ | .halt, _ => trivial

private theorem exists_syms [Finite σ] : ∀ q : TM2.Stmt Γ Λ σ,
    ∃ F : ∀ k, Set (Γ k), (∀ k, (F k).Finite) ∧ Syms F q
  | .push k f q => by
    classical
    obtain ⟨F, h1, h2⟩ := exists_syms q
    refine ⟨update F k (F k ∪ Set.range f), fun j => ?_, fun s => ?_, Syms.mono (fun j => ?_) q h2⟩
    · by_cases h : j = k
      · subst h; simpa using ⟨h1 j, Set.finite_range f⟩
      · simpa [h] using h1 j
    · simp
    · by_cases h : j = k
      · subst h; simp
      · simp [h]
  | .peek _ _ q | .pop _ _ q | .load _ q => exists_syms q
  | .branch _ p q => by
    obtain ⟨F, h1, h2⟩ := exists_syms p
    obtain ⟨G, h3, h4⟩ := exists_syms q
    exact ⟨fun k => F k ∪ G k, fun k => (h1 k).union (h3 k),
      Syms.mono (fun _ => Set.subset_union_left) p h2,
      Syms.mono (fun _ => Set.subset_union_right) q h4⟩
  | .goto _ | .halt => ⟨fun _ => ∅, fun _ => Set.finite_empty, trivial⟩

/-! ### The coded machine -/

/-- Data of a coding of a finite stack machine by a machine with binary stacks. -/
private structure Coding (K : Type) (Γ : K → Type) (Λ σ : Type) where
  /-- number of stacks -/
  a : ℕ
  /-- number of labels -/
  c : ℕ
  /-- number of memory states -/
  m : ℕ
  /-- width of a symbol code, minus one -/
  w : ℕ
  /-- numbering of stacks -/
  eK : K ≃ Fin a
  /-- numbering of labels -/
  eL : Λ ≃ Fin c
  /-- numbering of memory states -/
  eM : σ × (Fin (w + 1) → Option Bool) ≃ Fin m
  /-- symbol codes -/
  cd : ∀ k, Γ k → Fin (w + 1) → Bool
  /-- coded symbols -/
  F : ∀ k, Set (Γ k)
  /-- codes are injective -/
  inj : ∀ k, ∀ a ∈ F k, ∀ b, cd k a = cd k b → a = b

private theorem exists_coding [Finite K] [Finite Λ] [Finite σ] (F : ∀ k, Set (Γ k))
    (hF : ∀ k, (F k).Finite) : ∃ C : Coding K Γ Λ σ, C.F = F := by
  classical
  have := Fintype.ofFinite K
  let L : ∀ k, List (Γ k) := fun k => (hF k).toFinset.toList
  let w := ∑ k, (L k).length
  obtain ⟨a, ⟨eK⟩⟩ := Finite.exists_equiv_fin K
  obtain ⟨c, ⟨eL⟩⟩ := Finite.exists_equiv_fin Λ
  obtain ⟨m, ⟨eM⟩⟩ := Finite.exists_equiv_fin (σ × (Fin (w + 1) → Option Bool))
  refine ⟨⟨a, c, m, w, eK, eL, eM, fun k x j => decide ((L k)[j.val]? = some x), F, ?_⟩, rfl⟩
  intro k x hx y hxy
  have hxL : x ∈ L k := by simpa [L] using hx
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hxL
  have hw : i < w + 1 := by
    have : (L k).length ≤ w := Finset.single_le_sum (f := fun k => (L k).length)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
    omega
  have := congrFun hxy ⟨i, hw⟩
  simp only [List.getElem?_eq_getElem hi, decide_true] at this
  simpa using this.symm

variable (C : Coding K Γ Λ σ)

namespace Coding

private abbrev St := TM2.Stmt (fun _ : Fin (C.a + 2) => Bool) (Fin (C.c + 6)) (Fin C.m)

/-- the stack carrying the codes of the stack `k` -/
private def ix (k : K) : Fin (C.a + 2) := (C.eK k).succ.succ

/-- the label of the machine for a label of the coded one -/
private def lab (l : Λ) : Fin (C.c + 6) := (C.eL l).natAdd 6 |>.cast (by omega)

/-- stored state -/
private def rs (v : Fin C.m) : σ := (C.eM.symm v).1

/-- stored buffer -/
private def rb (v : Fin C.m) : Fin (C.w + 1) → Option Bool := (C.eM.symm v).2

@[simp] private theorem rs_eM (p) : C.rs (C.eM p) = p.1 := by simp [rs]
@[simp] private theorem rb_eM (p) : C.rb (C.eM p) = p.2 := by simp [rb]

/-- pop the listed positions of a code into the buffer -/
private def popL (k : K) : List (Fin (C.w + 1)) → C.St → C.St
  | [], q => q
  | j :: js, q => .pop (C.ix k) (fun v o => C.eM (C.rs v, update (C.rb v) j o)) (popL k js q)

/-- push the listed positions of a code -/
private def pushL (k : K) (f : Fin C.m → Fin (C.w + 1) → Bool) : List (Fin (C.w + 1)) → C.St → C.St
  | [], q => q
  | j :: js, q => pushL k f js (.push (C.ix k) (fun v => f v j) q)

open Classical in
/-- decode a buffer -/
private noncomputable def dec (k : K) (b : Fin (C.w + 1) → Option Bool) : Option (Γ k) :=
  if h : ∃ a ∈ C.F k, ∀ j, b j = some (C.cd k a j) then some h.choose else none

/-- all positions -/
private abbrev all : List (Fin (C.w + 1)) := List.finRange (C.w + 1)

/-- the code of a stack -/
private def cod (k : K) (l : List (Γ k)) : List Bool := l.flatMap fun a => C.all.map (C.cd k a)

/-- the coded statement -/
private noncomputable def tr : TM2.Stmt Γ Λ σ → C.St
  | .push k f q => C.pushL k (fun v => C.cd k (f (C.rs v))) C.all (tr q)
  | .peek k f q => C.popL k C.all <|
      .branch (fun v => (C.rb v 0).isSome)
        (C.pushL k (fun v j => (C.rb v j).getD false) C.all
          (.load (fun v => C.eM (f (C.rs v) (C.dec k (C.rb v)), C.rb v)) (tr q)))
        (.load (fun v => C.eM (f (C.rs v) (C.dec k (C.rb v)), C.rb v)) (tr q))
  | .pop k f q => C.popL k C.all <|
      .load (fun v => C.eM (f (C.rs v) (C.dec k (C.rb v)), C.rb v)) (tr q)
  | .load f q => .load (fun v => C.eM (f (C.rs v), C.rb v)) (tr q)
  | .branch p q r => .branch (fun v => p (C.rs v)) (tr q) (tr r)
  | .goto l => .goto fun v => C.lab (l (C.rs v))
  | .halt => .goto fun _ => 2

/-- the stacks: input and output, scratch, codes -/
private def stks (S : ∀ k, List (Γ k)) (x y : List Bool) : Fin (C.a + 2) → List Bool :=
  Fin.cases x (Fin.cases y fun i => C.cod (C.eK.symm i) (S (C.eK.symm i)))

@[simp] private theorem stks_zero (S : ∀ k, List (Γ k)) (x y) : C.stks S x y 0 = x := rfl
@[simp] private theorem stks_one (S : ∀ k, List (Γ k)) (x y) : C.stks S x y 1 = y := rfl
@[simp] private theorem stks_ix (S : ∀ k, List (Γ k)) (x y) (k : K) :
    C.stks S x y (C.ix k) = C.cod k (S k) := by
  change C.cod (C.eK.symm (C.eK k)) (S (C.eK.symm (C.eK k))) = _
  rw [C.eK.symm_apply_apply]

@[simp] private theorem upd_zero (S : ∀ k, List (Γ k)) (x y z) :
    update (C.stks S x y) 0 z = C.stks S z y := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · simp
  · rw [update_of_ne (Fin.succ_ne_zero _)]; rfl

@[simp] private theorem upd_one (S : ∀ k, List (Γ k)) (x y z) :
    update (C.stks S x y) 1 z = C.stks S x z := by
  funext i
  refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => ?_) i) i
  · rw [update_of_ne (by simp)]; rfl
  · exact update_self ..
  · rw [update_of_ne (by simp [Fin.ext_iff])]; rfl

private theorem upd_ix [DecidableEq K] (S : ∀ k, List (Γ k)) (x y) (k : K) (l : List (Γ k)) :
    update (C.stks S x y) (C.ix k) (C.cod k l) = C.stks (update S k l) x y := by
  funext i
  refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => ?_) i) i
  · rw [update_of_ne (by simp [ix, Fin.ext_iff])]; rfl
  · rw [update_of_ne (by simp [ix, Fin.ext_iff])]; rfl
  · obtain ⟨j, rfl⟩ := C.eK.surjective i
    change update (C.stks S x y) (C.ix k) (C.cod k l) (C.ix j) =
      C.stks (update S k l) x y (C.ix j)
    rw [stks_ix]
    by_cases h : j = k
    · subst h; simp
    · rw [update_of_ne, stks_ix, update_of_ne h]
      simpa [ix] using h

private theorem popL_cons (k : K) (q : C.St) (b : Fin (C.w + 1) → Bool) (rest : List Bool) :
    ∀ (js : List (Fin (C.w + 1))) (s : σ) (u) (S : Fin (C.a + 2) → List Bool),
      S (C.ix k) = js.map b ++ rest →
      TM2.stepAux (C.popL k js q) (C.eM (s, u)) S =
        TM2.stepAux q (C.eM (s, fun j => if j ∈ js then some (b j) else u j))
          (update S (C.ix k) rest)
  | [], s, u, S, h => by
    have : rest = S (C.ix k) := by simpa using h.symm
    simp [popL, this]
  | j :: js, s, u, S, h => by
    simp only [popL, TM2.stepAux, rs_eM, rb_eM]
    rw [popL_cons k q b rest js _ _ _ (by simp [h])]
    have e : (fun i => if i ∈ js then some (b i) else update u j (S (C.ix k)).head? i) =
        fun i => if i ∈ j :: js then some (b i) else u i := by
      funext i
      by_cases h1 : i ∈ js
      · simp [h1]
      · by_cases h2 : i = j
        · subst h2; simp [h1, h]
        · simp [h1, h2]
    rw [e, update_idem]

private theorem popL_nil (k : K) (q : C.St) :
    ∀ (js : List (Fin (C.w + 1))) (s : σ) (u) (S : Fin (C.a + 2) → List Bool),
      S (C.ix k) = [] →
      TM2.stepAux (C.popL k js q) (C.eM (s, u)) S =
        TM2.stepAux q (C.eM (s, fun j => if j ∈ js then none else u j)) S
  | [], s, u, S, h => by simp [popL]
  | j :: js, s, u, S, h => by
    have hS : update S (C.ix k) (S (C.ix k)).tail = S := by
      rw [h]; exact (congrArg _ h.symm).trans (update_eq_self _ _)
    simp only [popL, TM2.stepAux, rs_eM, rb_eM]
    rw [hS, popL_nil k q js _ _ _ h]
    have e : (fun i => if i ∈ js then none else update u j (S (C.ix k)).head? i) =
        fun i => if i ∈ j :: js then none else u i := by
      funext i
      by_cases h1 : i ∈ js
      · simp [h1]
      · by_cases h2 : i = j
        · subst h2; simp [h1, h]
        · simp [h1, h2]
    rw [e]

private theorem pushL_run (k : K) (f : Fin C.m → Fin (C.w + 1) → Bool) (v : Fin C.m) :
    ∀ (js : List (Fin (C.w + 1))) (q : C.St) (S : Fin (C.a + 2) → List Bool),
      TM2.stepAux (C.pushL k f js q) v S =
        TM2.stepAux q v (update S (C.ix k) (js.map (f v) ++ S (C.ix k)))
  | [], q, S => by simp [pushL]
  | j :: js, q, S => by
    rw [pushL, pushL_run k f v js]
    simp [TM2.stepAux]

private theorem dec_code (k : K) {a : Γ k} (ha : a ∈ C.F k) :
    C.dec k (fun j => some (C.cd k a j)) = some a := by
  have h : ∃ b ∈ C.F k, ∀ j, some (C.cd k a j) = some (C.cd k b j) := ⟨a, ha, fun _ => rfl⟩
  rw [dec, dite_eq_left h]
  have h2 := h.choose_spec
  exact congrArg some (C.inj k _ ha _ (funext fun j => Option.some.inj (h2.2 j))).symm

private theorem dec_none (k : K) : C.dec k (fun _ => none) = none := by
  rw [dec, dite_eq_right]
  rintro ⟨b, -, h⟩
  exact absurd (h 0) (by simp)

private theorem cod_cons (k : K) (a : Γ k) (l : List (Γ k)) :
    C.cod k (a :: l) = C.all.map (C.cd k a) ++ C.cod k l := rfl

/-- pop one symbol -/
private theorem pop_sym [DecidableEq K] (k : K) (q : C.St) (S : ∀ k, List (Γ k))
    (hS : ∀ a ∈ S k, a ∈ C.F k) (s : σ) (u)
    (x y : List Bool) :
    ∃ u', TM2.stepAux (C.popL k C.all q) (C.eM (s, u)) (C.stks S x y) =
        TM2.stepAux q (C.eM (s, u')) (C.stks (update S k (S k).tail) x y) ∧
      C.dec k u' = (S k).head? ∧ (u' 0).isSome = (S k).head?.isSome ∧
      ∀ a, (S k).head? = some a → u' = fun j => some (C.cd k a j) := by
  cases h : S k with
  | nil =>
    refine ⟨fun _ => none, ?_, by simp [dec_none], by simp, by simp⟩
    rw [popL_nil _ _ _ _ _ _ _ (by simp [h, cod])]
    have : update S k ([] : List (Γ k)).tail = S := by
      rw [List.tail_nil, ← h]; exact update_eq_self _ _
    rw [this]; simp
  | cons a l =>
    have ha : a ∈ C.F k := hS a (by simp [h])
    refine ⟨fun j => some (C.cd k a j), ?_, by simp [dec_code _ _ ha], by simp, by simp⟩
    rw [popL_cons C k q (C.cd k a) (C.cod k l) _ _ _ _ (by rw [stks_ix, h, cod_cons]), upd_ix]
    simp

private theorem tr_sim [DecidableEq K] (x y : List Bool) : ∀ (q : TM2.Stmt Γ Λ σ), Syms C.F q →
    ∀ (s : σ) (u) (S : ∀ k, List (Γ k)), (∀ k, ∀ a ∈ S k, a ∈ C.F k) →
    ∃ u', TM2.stepAux (C.tr q) (C.eM (s, u)) (C.stks S x y) =
        ⟨some ((TM2.stepAux q s S).l.elim 2 C.lab), C.eM ((TM2.stepAux q s S).var, u'),
          C.stks (TM2.stepAux q s S).stk x y⟩ ∧
      ∀ k, ∀ a ∈ (TM2.stepAux q s S).stk k, a ∈ C.F k
  | .push k f q, hq, s, u, S, hS => by
    have := tr_sim x y q hq.2 s u (update S k (f s :: S k)) (fun j a ha => by
      by_cases h : j = k
      · subst h
        rw [update_self] at ha
        rcases List.mem_cons.1 ha with rfl | ha
        · exact hq.1 s
        · exact hS _ _ ha
      · rw [update_of_ne h] at ha; exact hS _ _ ha)
    simp only [tr, pushL_run, stks_ix, rs_eM, TM2.stepAux]
    rw [← cod_cons, upd_ix]
    exact this
  | .peek k f q, hq, s, u, S, hS => by
    obtain ⟨u', h1, h2, h3, h4⟩ := C.pop_sym k (.branch (fun v => (C.rb v 0).isSome)
        (C.pushL k (fun v j => (C.rb v j).getD false) C.all
          (.load (fun v => C.eM (f (C.rs v) (C.dec k (C.rb v)), C.rb v)) (C.tr q)))
        (.load (fun v => C.eM (f (C.rs v) (C.dec k (C.rb v)), C.rb v)) (C.tr q))) S (hS k) s u x y
    simp only [tr]
    rw [h1]
    simp only [TM2.stepAux, rb_eM, h3]
    cases h : S k with
    | nil =>
      have e : update S k ([] : List (Γ k)).tail = S := by
        rw [List.tail_nil, ← h]; exact update_eq_self _ _
      simp only [List.head?_nil, Option.isSome_none, Bool.cond_false, rs_eM, h2, h]
      rw [e]
      exact tr_sim x y q hq _ _ S hS
    | cons a l =>
      simp only [List.head?_cons, Option.isSome_some, Bool.cond_true, pushL_run, TM2.stepAux, rs_eM,
        rb_eM, stks_ix, h4 a (by simp [h]), Option.getD_some]
      have e : update (C.stks (update S k (a :: l).tail) x y) (C.ix k)
          (List.map (fun j => C.cd k a j) C.all ++ C.cod k (update S k (a :: l).tail k)) =
          C.stks S x y := by
        rw [update_self, List.tail_cons]
        change update (C.stks (update S k l) x y) (C.ix k) (C.cod k (a :: l)) = _
        rw [upd_ix, update_idem, ← h, update_eq_self]
      have h5 : C.dec k u' = some a := by rw [h2, h]; rfl
      rw [e, ← h4 a (by simp [h]), h5]
      exact tr_sim x y q hq _ _ S hS
  | .pop k f q, hq, s, u, S, hS => by
    obtain ⟨u', h1, h2, h3, h4⟩ := C.pop_sym k
      (.load (fun v => C.eM (f (C.rs v) (C.dec k (C.rb v)), C.rb v)) (C.tr q)) S (hS k) s u x y
    simp only [tr]
    rw [h1]
    simp only [TM2.stepAux, rs_eM, rb_eM, h2]
    refine tr_sim x y q hq _ _ _ (fun j a ha => ?_)
    by_cases h : j = k
    · subst h
      rw [update_self] at ha
      exact hS _ _ (List.mem_of_mem_tail ha)
    · rw [update_of_ne h] at ha; exact hS _ _ ha
  | .load f q, hq, s, u, S, hS => by
    simp only [tr, TM2.stepAux, rs_eM, rb_eM]
    exact tr_sim x y q hq _ _ S hS
  | .branch p q r, hq, s, u, S, hS => by
    simp only [tr, TM2.stepAux, rs_eM]
    cases p s
    · exact tr_sim x y r hq.2 _ _ S hS
    · exact tr_sim x y q hq.1 _ _ S hS
  | .goto l, _, s, u, S, hS => ⟨u, by simp [tr, TM2.stepAux], by simpa [TM2.stepAux] using hS⟩
  | .halt, _, s, u, S, hS => ⟨u, by simp [tr, TM2.stepAux], by simpa [TM2.stepAux] using hS⟩

end Coding

end Loop

end

/-! ### Iterating a polynomial-time map -/

section

open _root_.Turing Function MetaMathlibExt.TM2Program MetaMathlibExt MetaMathlibExt.ComplexityTheory
open Cslib.Complexity.DenseSAT.Converter (encSnd bitEncode_list length_bitEncode_list)
open MetaMathlibExt.TM2Composition (eval_mono)

namespace Loop

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin FinTM2.Γk₀Fin

section Prog

variable (tm : FinTM2) (C : Coding tm.K tm.Γ tm.Λ tm.σ) (ein : tm.Γ tm.k₀ ≃ Bool)
  (eo : tm.Γ tm.k₁ ≃ Bool)

/-- the buffer holding one bit read from a binary stack -/
private def bitBuf (o : Option Bool) : Fin C.m := C.eM (tm.initialState, fun _ => o)

/-- Move the input to the scratch stack, frame it on the input stack of `tm`, run `tm`, unframe its
output, and halt or repeat according to its first bit. -/
private noncomputable def body : Fin (C.c + 6) → C.St := fun i =>
  if h : 6 ≤ i.val then C.tr (tm.m (C.eL.symm ⟨i.val - 6, by omega⟩))
  else if i.val = 0 then .push 0 (fun _ => true) (.goto fun _ => 5)
  else if i.val = 5 then
    .pop 0 (fun _ o => bitBuf tm C o) <| .branch (fun v => (C.rb v 0).isSome)
      (.push 1 (fun v => (C.rb v 0).getD false) (.goto fun _ => 5)) (.goto fun _ => 1)
  else if i.val = 1 then
    .pop 1 (fun _ o => bitBuf tm C o) <| .branch (fun v => (C.rb v 0).isSome)
      (C.pushL tm.k₀ (fun _ => C.cd tm.k₀ (ein.symm false)) C.all <|
        C.pushL tm.k₀ (fun v => C.cd tm.k₀ (ein.symm ((C.rb v 0).getD false))) C.all <|
        C.pushL tm.k₀ (fun _ => C.cd tm.k₀ (ein.symm true)) C.all <| .goto fun _ => 1)
      (.goto fun _ => C.lab tm.main)
  else if i.val = 2 then
    C.popL tm.k₁ C.all <| .branch (fun v => (C.rb v 0).isSome)
      (C.popL tm.k₁ C.all <|
        .push 1 (fun v => ((C.dec tm.k₁ (C.rb v)).map eo).getD false) <|
        C.popL tm.k₁ C.all <| .goto fun _ => 2)
      (.goto fun _ => 3)
  else if i.val = 3 then
    .pop 1 (fun _ o => bitBuf tm C o) <| .branch (fun v => (C.rb v 0).isSome)
      (.push 0 (fun v => (C.rb v 0).getD false) (.goto fun _ => 3)) (.goto fun _ => 4)
  else .pop 0 (fun _ o => bitBuf tm C o) <| .branch (fun v => (C.rb v 0).getD false)
    .halt (.goto fun _ => 5)

private theorem body_lab (l : tm.Λ) : body tm C ein eo (C.lab l) = C.tr (tm.m l) := by
  have h : 6 ≤ (C.lab l).val := by simp [Coding.lab]
  rw [body, dite_eq_left h]
  congr 2
  rw [Equiv.symm_apply_eq]
  simp [Coding.lab]

variable {tm C ein eo}

private theorem move_in (S : ∀ k, List (tm.Γ k)) : ∀ (x y : List Bool) (v), ∃ v',
    Run (body tm C ein eo) (x.length + 1) ⟨some 5, v, C.stks S x y⟩
      ⟨some 1, v', C.stks S [] (x.reverse ++ y)⟩
  | [], y, v => ⟨bitBuf tm C none, Run.single (by
      simp [body, TM2.stepAux, bitBuf, Nat.mod_eq_of_lt])⟩
  | b :: x, y, v => by
    obtain ⟨v', h⟩ := move_in S x (b :: y) (bitBuf tm C (some b))
    refine ⟨v', ?_⟩
    have : Run (body tm C ein eo) 1 ⟨some 5, v, C.stks S (b :: x) y⟩
        ⟨some 5, bitBuf tm C (some b), C.stks S x (b :: y)⟩ := Run.single (by
      simp [body, TM2.stepAux, bitBuf, Nat.mod_eq_of_lt])
    have := this.trans h
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    exact this.of_eq (by simp; omega)

private theorem move_out (S : ∀ k, List (tm.Γ k)) : ∀ (y x : List Bool) (v), ∃ v',
    Run (body tm C ein eo) (y.length + 1) ⟨some 3, v, C.stks S x y⟩
      ⟨some 4, v', C.stks S (y.reverse ++ x) []⟩
  | [], y, v => ⟨bitBuf tm C none, Run.single (by
      simp [body, TM2.stepAux, bitBuf, Nat.mod_eq_of_lt])⟩
  | b :: y, x, v => by
    obtain ⟨v', h⟩ := move_out S y (b :: x) (bitBuf tm C (some b))
    refine ⟨v', ?_⟩
    have : Run (body tm C ein eo) 1 ⟨some 3, v, C.stks S x (b :: y)⟩
        ⟨some 3, bitBuf tm C (some b), C.stks S (b :: x) y⟩ := Run.single (by
      simp [body, TM2.stepAux, bitBuf, Nat.mod_eq_of_lt])
    have := this.trans h
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    exact this.of_eq (by simp; omega)

private theorem frame_in (x : List Bool) : ∀ (y : List Bool) (S : ∀ k, List (tm.Γ k)) (v),
    Run (body tm C ein eo) (y.length + 1) ⟨some 1, v, C.stks S x y⟩
      ⟨some (C.lab tm.main), bitBuf tm C none,
        C.stks (update S tm.k₀ ((encSnd y.reverse).map ein.symm ++ S tm.k₀)) x []⟩
  | [], S, v => Run.single (by
      simp [body, TM2.stepAux, bitBuf, encSnd, Nat.mod_eq_of_lt])
  | b :: y, S, v => by
    have h := frame_in x y (update S tm.k₀ ([true, b, false].map ein.symm ++ S tm.k₀))
      (bitBuf tm C (some b))
    have h1 : Run (body tm C ein eo) 1 ⟨some 1, v, C.stks S x (b :: y)⟩
        ⟨some 1, bitBuf tm C (some b),
          C.stks (update S tm.k₀ ([true, b, false].map ein.symm ++ S tm.k₀)) x y⟩ := Run.single (by
      have e : body tm C ein eo 1 = .pop 1 (fun _ o => bitBuf tm C o) (.branch
          (fun v => (C.rb v 0).isSome)
          (C.pushL tm.k₀ (fun _ => C.cd tm.k₀ (ein.symm false)) C.all <|
            C.pushL tm.k₀ (fun v => C.cd tm.k₀ (ein.symm ((C.rb v 0).getD false))) C.all <|
            C.pushL tm.k₀ (fun _ => C.cd tm.k₀ (ein.symm true)) C.all <| .goto fun _ => 1)
          (.goto fun _ => C.lab tm.main)) := by
        simp [body, Nat.mod_eq_of_lt]
      rw [e]
      simp only [TM2.stepAux, Coding.stks_one, List.head?_cons, List.tail_cons, Coding.upd_one,
        bitBuf, Coding.rb_eM, Option.isSome_some, Bool.cond_true, Coding.pushL_run,
          Option.getD_some,
        Coding.stks_ix, update_self, update_idem]
      rw [← Coding.cod_cons, ← Coding.cod_cons, ← Coding.cod_cons, Coding.upd_ix]
      rfl)
    have := h1.trans h
    simp only [update_self, update_idem] at this
    have e : (encSnd (b :: y).reverse).map ein.symm ++ S tm.k₀ =
        (encSnd y.reverse).map ein.symm ++ ([true, b, false].map ein.symm ++ S tm.k₀) := by
      simp [encSnd]
    rw [e]
    exact this.of_eq (by simp; omega)

private theorem frame_out (x : List Bool) (hF : ∀ b, eo.symm b ∈ C.F tm.k₁) :
    ∀ (y : List Bool) (S : ∀ k, List (tm.Γ k)) (w : List Bool) (v),
    S tm.k₁ = (encSnd y).map eo.symm → ∃ v',
    Run (body tm C ein eo) (y.length + 1) ⟨some 2, v, C.stks S x w⟩
      ⟨some 3, v', C.stks (update S tm.k₁ []) x (y.reverse ++ w)⟩ := by
  have e : body tm C ein eo 2 = (C.popL tm.k₁ C.all <| .branch (fun v => (C.rb v 0).isSome)
      (C.popL tm.k₁ C.all <|
        .push 1 (fun v => ((C.dec tm.k₁ (C.rb v)).map eo).getD false) <|
        C.popL tm.k₁ C.all <| .goto fun _ => 2)
      (.goto fun _ => 3)) := by
    simp [body, Nat.mod_eq_of_lt]
  intro y
  induction y with
  | nil =>
    intro S w v hS
    have hS' : S tm.k₁ = [] := by simpa [encSnd] using hS
    obtain ⟨p, rfl⟩ := C.eM.surjective v
    obtain ⟨s, u⟩ := p
    obtain ⟨u', h1, -, h3, -⟩ := C.pop_sym tm.k₁ (.branch (fun v => (C.rb v 0).isSome)
      (C.popL tm.k₁ C.all <|
        .push 1 (fun v => ((C.dec tm.k₁ (C.rb v)).map eo).getD false) <|
        C.popL tm.k₁ C.all <| .goto fun _ => 2)
      (.goto fun _ => 3)) S (by simp [hS']) s u x w
    refine ⟨C.eM (s, u'), Run.single ?_⟩
    rw [e, h1]
    simp [TM2.stepAux, h3, hS']
  | cons b y ih =>
    intro S w v hS
    have hS' : S tm.k₁ = eo.symm true :: eo.symm b :: eo.symm false :: (encSnd y).map eo.symm := by
      rw [hS]; simp [encSnd]
    have hmem : ∀ l : List Bool, ∀ a ∈ l.map eo.symm, a ∈ C.F tm.k₁ := by
      intro l a ha
      obtain ⟨b, -, rfl⟩ := List.mem_map.1 ha
      exact hF b
    obtain ⟨p, rfl⟩ := C.eM.surjective v
    obtain ⟨s, u⟩ := p
    obtain ⟨u1, h1, -, h3, -⟩ := C.pop_sym tm.k₁ (.branch (fun v => (C.rb v 0).isSome)
      (C.popL tm.k₁ C.all <|
        .push 1 (fun v => ((C.dec tm.k₁ (C.rb v)).map eo).getD false) <|
        C.popL tm.k₁ C.all <| .goto fun _ => 2)
      (.goto fun _ => 3)) S (by rw [hS]; exact hmem _) s u x w
    obtain ⟨u2, g1, g2, -, -⟩ := C.pop_sym tm.k₁ (
        .push 1 (fun v => ((C.dec tm.k₁ (C.rb v)).map eo).getD false) <|
        C.popL tm.k₁ C.all <| .goto fun _ => 2) (update S tm.k₁ (S tm.k₁).tail)
        (by rw [update_self, hS]; intro a ha; exact hmem _ a (List.mem_of_mem_tail ha)) s u1 x w
    obtain ⟨u3, k1, -, -, -⟩ := C.pop_sym tm.k₁ (.goto fun _ => 2)
        (update S tm.k₁ (eo.symm false :: (encSnd y).map eo.symm))
        (by rw [update_self]; intro a ha; exact hmem (false :: encSnd y) a ha) s u2 x (b :: w)
    obtain ⟨v', h⟩ := ih (update S tm.k₁ ((encSnd y).map eo.symm)) (b :: w) (C.eM (s, u3)) (by simp)
    refine ⟨v', ?_⟩
    have hh : Run (body tm C ein eo) 1 ⟨some 2, C.eM (s, u), C.stks S x w⟩
        ⟨some 2, C.eM (s, u3), C.stks (update S tm.k₁ ((encSnd y).map eo.symm)) x (b :: w)⟩ :=
      Run.single (by
        rw [e, h1]
        simp only [TM2.stepAux, Coding.rb_eM, h3, hS', List.head?_cons, Option.isSome_some,
          Bool.cond_true]
        rw [hS'] at g1 g2
        rw [g1]
        simp only [update_self, List.tail_cons, update_idem, List.head?_cons] at g2 ⊢
        simp only [TM2.stepAux, Coding.rb_eM, g2, Option.map_some, Option.getD_some,
          Equiv.apply_symm_apply, Coding.stks_one, Coding.upd_one]
        rw [k1]
        simp [TM2.stepAux])
    have := hh.trans h
    rw [update_idem] at this
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    exact this.of_eq (by simp; omega)

private theorem sim_run (hs : ∀ l, Syms C.F (tm.m l)) (x y : List Bool) {t : ℕ} :
    ∀ {l s S d}, Run tm.m t ⟨some l, s, S⟩ d → d.l = none →
      (∀ k, ∀ a ∈ S k, a ∈ C.F k) → ∀ u, ∃ u',
      Run (body tm C ein eo) t ⟨some (C.lab l), C.eM (s, u), C.stks S x y⟩
        ⟨some 2, C.eM (d.var, u'), C.stks d.stk x y⟩ := by
  induction t with
  | zero =>
    intro l s S d h hd
    have : (⟨some l, s, S⟩ : tm.Cfg) = d := Option.some.inj h
    subst this; cases hd
  | succ t ih =>
    intro l s S d h hd hS u
    obtain ⟨c', h1, h2⟩ := Run.uncons h
    have h1' : TM2.stepAux (tm.m l) s S = c' := by simpa [TM2.step] using h1
    obtain ⟨u1, g1, g2⟩ := C.tr_sim x y (tm.m l) (hs l) s u S hS
    rw [h1'] at g1 g2
    have hh : Run (body tm C ein eo) 1 ⟨some (C.lab l), C.eM (s, u), C.stks S x y⟩
        ⟨some (c'.l.elim 2 C.lab), C.eM (c'.var, u1), C.stks c'.stk x y⟩ :=
      Run.single (by rw [body_lab]; exact g1)
    obtain ⟨l', s', S'⟩ := c'
    cases l' with
    | none =>
      cases t with
      | zero =>
        have : (⟨none, s', S'⟩ : tm.Cfg) = d := Option.some.inj h2
        subst this
        exact ⟨u1, hh⟩
      | succ t =>
        obtain ⟨c'', h3, -⟩ := Run.uncons h2
        simp [TM2.step] at h3
    | some l' =>
      obtain ⟨u', h3⟩ := ih h2 hd g2 u1
      exact ⟨u', (hh.trans h3).of_eq (by omega)⟩

end Prog

/-- **Iterating a polynomial-time map on a machine with binary stacks.** -/
private theorem loop_machine {f : List Bool → List Bool} (hf : IsPolyTime f) :
    ∃ (P : Machine) (p : Polynomial ℕ), ∀ (N L : ℕ) (g : ℕ → List Bool) (w out : List Bool),
      g 0 = true :: w →
      (∀ i < N, f (g i) = false :: g (i + 1)) → f (g N) = true :: out →
      (∀ i ≤ N, (g i).length ≤ L) → out.length ≤ L →
      ∃ T, Runs P w out T ∧ N ≤ T ∧ T ≤ (N + 1) * p.eval L := by
  obtain ⟨m⟩ := hf
  let tm := m.tm
  let ein : tm.Γ tm.k₀ ≃ Bool := m.inputAlphabet
  let eo : tm.Γ tm.k₁ ≃ Bool := m.outputAlphabet
  choose F0 hF0 hF1 using fun l => exists_syms (tm.m l)
  let F : ∀ k, Set (tm.Γ k) := fun k => (⋃ l, F0 l k) ∪
    ({_a | k = tm.k₀} ∪ {_a | k = tm.k₁})
  have hfin0 : Finite (tm.Γ tm.k₀) := Finite.of_equiv _ ein.symm
  have hfin1 : Finite (tm.Γ tm.k₁) := Finite.of_equiv _ eo.symm
  have hF : ∀ k, (F k).Finite := by
    intro k
    refine (Set.finite_iUnion fun l => hF0 l k).union (Set.Finite.union ?_ ?_)
    · by_cases h : k = tm.k₀
      · subst h; exact Set.toFinite _
      · convert Set.finite_empty using 1; ext a; simp [h]
    · by_cases h : k = tm.k₁
      · subst h; exact Set.toFinite _
      · convert Set.finite_empty using 1; ext a; simp [h]
  obtain ⟨C, hC⟩ := exists_coding (Λ := tm.Λ) (σ := tm.σ) F hF
  have hs : ∀ l, Syms C.F (tm.m l) := fun l => by
    rw [hC]
    exact Syms.mono (fun k => (Set.subset_iUnion (fun l => F0 l k) l).trans
      Set.subset_union_left) _ (hF1 l)
  have h0 : ∀ a, a ∈ C.F tm.k₀ := fun a => by rw [hC]; exact .inr (.inl rfl)
  have h1 : ∀ a, a ∈ C.F tm.k₁ := fun a => by rw [hC]; exact .inr (.inr rfl)
  have hm : 0 < C.m := (C.eM (tm.initialState, fun _ => none)).pos
  let P : Machine := ⟨C.a + 2, C.c + 6, C.m, by omega, by omega, hm, body tm C ein eo⟩
  let E : ∀ k, List (tm.Γ k) := fun _ => []
  have round : ∀ x v, ∃ t ≤ m.time.eval (3 * x.length), ∃ v',
      Run (body tm C ein eo) (2 * x.length + t + 2 * (f x).length + 4) ⟨some 5, v, C.stks E x []⟩
        ⟨some 4, v', C.stks E (f x) []⟩ := by
    intro x v
    obtain ⟨v1, r1⟩ := move_in (ein := ein) (eo := eo) E x [] v
    have r2 := frame_in (ein := ein) (eo := eo) (C := C) [] (x.reverse ++ []) E v1
    have ho : ∀ z z', BitstringEncoding.toEncoding.encode x = z →
        BitstringEncoding.toEncoding.encode (f x) = z' →
        Run tm.m (m.outputsFun x).steps (initList tm (z.map ein.symm))
          (haltList tm (z'.map eo.symm)) := by
      rintro _ _ rfl rfl; exact (m.outputsFun x).evals_in_steps
    have hle : ∀ z, BitstringEncoding.toEncoding.encode x = z →
        (m.outputsFun x).steps ≤ m.time.eval z.length := by
      rintro _ rfl; exact (m.outputsFun x).steps_le_m
    replace ho := ho _ _ (bitEncode_list x) (bitEncode_list (f x))
    replace hle := hle _ (bitEncode_list x)
    rw [← bitEncode_list, length_bitEncode_list] at hle
    let c0 : tm.Cfg := ⟨some tm.main, tm.initialState, update E tm.k₀ ((encSnd x).map ein.symm)⟩
    let c1 : tm.Cfg := ⟨none, tm.initialState, update E tm.k₁ ((encSnd (f x)).map eo.symm)⟩
    have i0 : initList tm ((encSnd x).map ein.symm) = c0 := by
      refine congrArg (fun S => (⟨some tm.main, tm.initialState, S⟩ : tm.Cfg)) (funext fun k => ?_)
      by_cases h : k = tm.k₀
      · subst h; simp
      · simp [h, E]
    have i1 : haltList tm ((encSnd (f x)).map eo.symm) = c1 := by
      refine congrArg (fun S => (⟨none, tm.initialState, S⟩ : tm.Cfg)) (funext fun k => ?_)
      by_cases h : k = tm.k₁
      · subst h; simp
      · simp [h, E]
    have ho' : Run tm.m (m.outputsFun x).steps c0 c1 := by
      rw [← i0, ← i1]; exact ho
    obtain ⟨u', r3⟩ := sim_run (ein := ein) (eo := eo) hs [] [] ho' rfl (by
      intro k a ha
      by_cases h : k = tm.k₀
      · subst h; exact h0 a
      · simp [h, E] at ha) (fun _ => none)
    obtain ⟨v4, r4⟩ := frame_out (ein := ein) (eo := eo) (C := C) [] (fun b => h1 _) (f x) c1.stk []
      (C.eM (c1.var, u')) (by simp [c1])
    obtain ⟨v5, r5⟩ := move_out (ein := ein) (eo := eo) (C := C) E ((f x).reverse ++ []) [] v4
    refine ⟨_, hle, v5, ?_⟩
    have e3 : update c1.stk tm.k₁ [] = E := by
      simp only [c1, update_idem]; exact update_eq_self _ _
    rw [e3] at r4
    have e4 : update E tm.k₀ ((encSnd (x.reverse ++ []).reverse).map ein.symm ++ E tm.k₀) =
        update E tm.k₀ ((encSnd x).map ein.symm) := by simp [E]
    rw [e4] at r2
    have := (((r1.trans r2).trans r3).trans r4).trans r5
    simp only [List.append_nil, List.reverse_reverse] at this
    exact this.of_eq (by simp; omega)
  have last : ∀ v b x, ∃ v', Run (body tm C ein eo) 1 ⟨some 4, v, C.stks E (b :: x) []⟩
      ⟨if b then none else some 5, v', C.stks E x []⟩ := by
    intro v b x
    refine ⟨bitBuf tm C (some b), Run.single ?_⟩
    cases b <;> simp [body, TM2.stepAux, bitBuf, Nat.mod_eq_of_lt]
  let p : Polynomial ℕ := m.time.comp (3 * Polynomial.X) + 4 * Polynomial.X + 8
  have hp : ∀ L, p.eval L = m.time.eval (3 * L) + 4 * L + 8 := by
    intro L; simp [p, Polynomial.eval_comp]
  refine ⟨P, p, fun N L g w out hg hstep hend hL hout => ?_⟩
  have main : ∀ j ≤ N, ∃ T v, Run (body tm C ein eo) T ⟨some 5, ⟨0, hm⟩, C.stks E (g 0) []⟩
      ⟨some 5, v, C.stks E (g j) []⟩ ∧ j ≤ T ∧ T ≤ j * p.eval L := by
    intro j hj
    induction j with
    | zero => exact ⟨0, _, Run.zero _, le_rfl, by simp⟩
    | succ j ih =>
      obtain ⟨T, v, r, h2, h3⟩ := ih (by omega)
      obtain ⟨t, ht, v', r'⟩ := round (g j) v
      rw [hstep j (by omega)] at r'
      obtain ⟨v'', r''⟩ := last v' false (g (j + 1))
      refine ⟨_, v'', (r.trans r').trans r'', by omega, ?_⟩
      have l1 := hL j (by omega)
      have l2 := hL (j + 1) hj
      have l3 : m.time.eval (3 * (g j).length) ≤ m.time.eval (3 * L) :=
        eval_mono _ (by omega)
      rw [Nat.succ_mul j, hp]
      rw [hp] at h3
      simp only [List.length_cons]
      omega
  obtain ⟨T, v, r, h2, h3⟩ := main N le_rfl
  obtain ⟨t, ht, v', r'⟩ := round (g N) v
  rw [hend] at r'
  obtain ⟨v'', r''⟩ := last v' true out
  have r0 : Run (body tm C ein eo) 1 ⟨some 0, ⟨0, hm⟩, C.stks E w []⟩
      ⟨some 5, ⟨0, hm⟩, C.stks E (g 0) []⟩ := Run.single (by
    simp [body, TM2.stepAux, hg])
  have rr := r0.trans ((r.trans r').trans r'')
  refine ⟨1 + (T + (2 * (g N).length + t + 2 * (true :: out).length + 4) + 1), ?_, by omega, ?_⟩
  rotate_left
  · have l1 := hL N le_rfl
    have l3 : m.time.eval (3 * (g N).length) ≤ m.time.eval (3 * L) :=
      eval_mono _ (by omega)
    rw [Nat.succ_mul N, hp]
    rw [hp] at h3
    simp only [List.length_cons]
    omega
  · have hi : P.initial w = ⟨some 0, ⟨0, hm⟩, C.stks E w []⟩ := by
      refine congrArg (fun S => (⟨some 0, ⟨0, hm⟩, S⟩ : TM2.Cfg (fun _ : Fin (C.a + 2) => Bool)
        (Fin (C.c + 6)) (Fin C.m))) (funext fun i => ?_)
      refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => ?_) i) i
      · simp
      · rfl
      · rfl
    obtain ⟨a1, a2⟩ := advance_run P rr
    refine ⟨?_, ?_, ?_⟩
    · rw [hi, a1]; rfl
    · rw [hi, a1]; rfl
    · rw [hi]; exact a2

end Loop

end

/-! ### The algorithm on encoded inputs -/

section

open MetaMathlibExt ComplexityTheory BitstringEncoding Computability
open Cslib.Complexity.PolynomialEncoding

namespace Raw

variable {γ δ : Type} [BitstringEncoding γ]

/-- A left fold that keeps the old accumulator unless the new encoded accumulator has length
strictly less than `p` (rejecting updates whose encoded length is `≥ p`). -/
private def cfold (p : ℕ) (f : γ → δ → γ) (l : List δ) (c : γ) : γ :=
  l.foldl (fun c x => if (bitEncode (f c x)).length < p then f c x else c) c

private theorem cfold_eq (p : ℕ) (f : γ → δ → γ) (l : List δ) (c : γ)
    (h : ∀ l₁ l₂, l = l₁ ++ l₂ → (bitEncode (l₁.foldl f c)).length < p) :
    cfold p f l c = l.foldl f c := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l x ih =>
    have h1 := ih fun l₁ l₂ e => h l₁ (l₂ ++ [x]) (by rw [e, List.append_assoc])
    have h2 := h (l ++ [x]) [] (by simp)
    rw [cfold] at h1 ⊢
    rw [List.foldl_append, h1]
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil] at h2 ⊢
    rw [ite_eq_left h2]

private theorem cfold_length (p : ℕ) (f : γ → δ → γ) (l : List δ) (c : γ) :
    (bitEncode (cfold p f l c)).length ≤ p + (bitEncode c).length := by
  induction l using List.reverseRecOn with
  | nil => simp [cfold]
  | append_singleton l x ih =>
    rw [cfold] at ih ⊢
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    split
    · omega
    · exact ih

end Raw

namespace Alg

/-- pairs of numbers -/
private abbrev PL := List (ℕ × ℕ)

/-- the numbers below `m`, when the list is long enough -/
private def rng (p : List Bool) (m : ℕ) : List ℕ := (List.range p.length).filter fun i => decide
    (i < m)

/-- one bit of a unary token list -/
private def tokStep (c : ℕ × List ℕ) (b : Bool) : ℕ × List ℕ :=
  if b = true then (c.1 + 1, c.2) else (0, c.2 ++ [c.1])

/-- unary token list -/
private def toks (p w : List Bool) : List ℕ := (Raw.cfold p.length tokStep w (0, [])).2

/-- expected sorts and emitted symbol of a token; sorts: state formula, path formula, atom of a
state formula, linear formula, atom of a linear formula -/
private def sTab (h t : ℕ) : List ℕ × PL :=
  if h = 2 then ([], [(0, t + t)]) else
  if h = 4 then ([], [(0, t)]) else
  if h = 0 then
    if t = 0 then ([2], []) else if t = 1 then ([], [(1, 0)]) else if t = 2 then ([0], [(2, 0)])
    else if t = 3 then ([0, 0], [(3, 0)]) else if t = 4 then ([1], [(6, 0)])
    else ([1], [(7, 0)]) else
  if h = 1 then
    if t = 0 then ([0], []) else if t = 1 then ([1], [(2, 0)])
    else if t = 2 then ([1, 1], [(3, 0)]) else if t = 3 then ([1], [(4, 0)])
    else ([1, 1], [(5, 0)]) else
  if t = 0 then ([4], []) else if t = 1 then ([], [(1, 0)]) else if t = 2 then ([3], [(2, 0)])
  else if t = 3 then ([3, 3], [(3, 0)]) else if t = 4 then ([3], [(4, 0)])
  else ([3, 3], [(5, 0)])

/-- first pass: symbols in reverse prefix order -/
private def sStep (c : List ℕ × PL) (t : ℕ) : List ℕ × PL :=
  ((sTab (c.1.getD 0 0) t).1 ++ c.1.drop 1, (sTab (c.1.getD 0 0) t).2 ++ c.2)

/-- second pass: postfix order -/
private def aStep (st : List PL) (x : ℕ × ℕ) : List PL :=
  if x.1 < 2 then [x] :: st
  else if x.1 = 3 then ((st.getD 0 [] ++ st.getD 1 []) ++ [x]) :: st.drop 2
  else if x.1 = 5 then ((st.getD 0 [] ++ st.getD 1 []) ++ [x]) :: st.drop 2
  else (st.getD 0 [] ++ [x]) :: st.drop 1

/-- third pass: compiled formulas with offsets, and queries -/
private def bStep (c : List PL × List PL) (x : ℕ × ℕ) : List PL × List PL :=
  if x.1 < 2 then ([x] :: c.1, c.2)
  else if x.1 = 6 then
    ([(0, (c.2.length + c.2.length) + 1)] :: c.1.drop 1, c.2 ++ [c.1.getD 0 []])
  else if x.1 = 7 then
    ([(2, 0), (0, (c.2.length + c.2.length) + 1)] :: c.1.drop 1, c.2 ++ [(2, 0) :: c.1.getD 0 []])
  else if x.1 = 3 then
    (((3, (c.1.getD 1 []).length) :: (c.1.getD 1 [] ++ c.1.getD 0 [])) :: c.1.drop 2, c.2)
  else if x.1 = 5 then
    (((5, (c.1.getD 1 []).length) :: (c.1.getD 1 [] ++ c.1.getD 0 [])) :: c.1.drop 2, c.2)
  else ((x :: c.1.getD 0 []) :: c.1.drop 1, c.2)

/-- compiled formula and queries of a token list -/
private def comp (p : List Bool) (srt : ℕ) (T : List ℕ) : PL × List PL :=
  let r := Raw.cfold p.length bStep
    ((Raw.cfold p.length aStep (Raw.cfold p.length sStep T ([srt], [])).2 []).getD 0 []) ([], [])
  (r.1.getD 0 [], r.2)

/-- membership of a pair -/
private def hasP (l : PL) (a b : ℕ) : Bool := l.any fun x => decide (x.1 = a) && decide (x.2 = b)

/-- All bit vectors of length `L.length`, when the pad `p` is long enough for every step of
`cfold`. -/
private def vecs (p : List Bool) (L : PL) : List (List Bool) :=
  Raw.cfold p.length (fun c _ => c.map (fun v => false :: v) ++ c.map (fun v => true :: v)) L [[]]

/-- positions of until nodes and of their right children -/
private def untils (L : PL) : PL :=
  ((L.zipIdx).filter fun x => decide (x.1.1 = 5)).map fun x => (x.2, (x.2 + 1) + x.1.2)

/-- local equation at one node -/
private def loc1 (V : PL) (s : ℕ) (v w : List Bool) (x : (ℕ × ℕ) × ℕ) : Bool :=
  if x.1.1 = 0 then v.getD x.2 false == hasP V s x.1.2
  else if x.1.1 = 1 then v.getD x.2 false
  else if x.1.1 = 2 then v.getD x.2 false == !(v.getD (x.2 + 1) false)
  else if x.1.1 = 3 then
    v.getD x.2 false == (v.getD (x.2 + 1) false && v.getD ((x.2 + 1) + x.1.2) false)
  else if x.1.1 = 4 then v.getD x.2 false == w.getD (x.2 + 1) false
  else v.getD x.2 false ==
    (v.getD ((x.2 + 1) + x.1.2) false || (v.getD (x.2 + 1) false && w.getD x.2 false))

/-- local equations -/
private def loc (V : PL) (s : ℕ) (L : PL) (v w : List Bool) : Bool := L.zipIdx.all (loc1 V s v w)

/-- counter update -/
private def adv (U : PL) (c : ℕ) (w : List Bool) : ℕ :=
  if c < U.length then
    if (!w.getD (U.getD c (0, 0)).1 false || w.getD (U.getD c (0, 0)).2 false) = true
      then c + 1 else c
  else 0

/-- a node of the product graph -/
private abbrev Nd := ℕ × List Bool × ℕ

/-- nodes of the product graph -/
private def nodes (p : List Bool) (R : List ℕ) (L : PL) : List Nd :=
  R.flatMap fun s => (vecs p L).flatMap fun v =>
    (List.range ((0, 0) :: untils L).length).map fun c => (s, v, c)

/-- edges of the product graph -/
private def edge (E V L : PL) (a b : Nd) : Bool :=
  (hasP E a.1 b.1 && loc V a.1 L a.2.1 b.2.1) && decide (b.2.2 = adv (untils L) a.2.2 b.2.1)

/-- the product graph on node numbers -/
private def graph (E V L : PL) (N : List Nd) : PL :=
  N.zipIdx.flatMap fun a => (N.zipIdx.filter fun b => edge E V L a.1 b.1).map fun b => (a.2, b.2)

/-- all pairs -/
private def prs (I J : List ℕ) : PL := I.flatMap fun x => J.map fun y => (x, y)

/-- one round of the transitive closure -/
private def wStep (I : List ℕ) (T : PL) (z : ℕ) : PL :=
  (prs I I).filter fun x => hasP T x.1 x.2 || (hasP T x.1 z && hasP T z x.2)

/-- Transitive closure of `G` on `I`, when the pad `p` is long enough for every step of
`cfold`. -/
private def clos (p : List Bool) (I : List ℕ) (G : PL) : PL := Raw.cfold p.length (wStep I) I G

/-- the lasso test in a graph with given closure -/
private def lassoT (N : List Nd) (u : ℕ) (T : PL) (s : ℕ) : Bool :=
  N.zipIdx.any fun a => ((decide (a.1.1 = s) && a.1.2.1.getD 0 false) && decide (a.1.2.2 = 0)) &&
    N.zipIdx.any fun b => (decide (b.1.2.2 = u) && (decide (a.2 = b.2) || hasP T a.2 b.2)) &&
      hasP T b.2 b.2

/-- Existence of a lasso path from `s` satisfying the compiled formula `L`, when the pad `p` is
long enough for the bounded folds. -/
private def lasso (p : List Bool) (R : List ℕ) (E V L : PL) (s : ℕ) : Bool :=
  lassoT (nodes p R L) (untils L).length
    (clos p (List.range (nodes p R L).length) (graph E V L (nodes p R L))) s

/-- pairs of a bit table that are true -/
private def tab (I J : List ℕ) (w : List Bool) : PL :=
  (((prs I J).zip w).filter fun x => x.2).map fun x => x.1

/-- When the pad `p` is long enough to decode both counts, parse an input header by consuming the
state and atom counts and returning the state indices, transition pairs, true label pairs, and
remaining input. -/
private def header (p w : List Bool) : (List ℕ × PL × PL) × List Bool :=
  let R := rng w ((toks p w).getD 0 0)
  let w1 := w.drop ((toks p w).getD 0 0 + 1)
  let K := rng w ((toks p w1).getD 0 0)
  let w2 := w1.drop ((toks p w1).getD 0 0 + 1)
  let w3 := w2.drop (prs R R).length
  ((R, tab R R w2, (tab R K w3).map fun x => (x.1, x.2 + x.2)), w3.drop (prs R K).length)

/-- valuation given by the rows -/
private def fresh (I R : List ℕ) (w : List Bool) : PL :=
  (tab I R w).map fun x => (x.2, (x.1 + x.1) + 1)

/-- the check performed by the checker -/
private def check (p w : List Bool) : ℕ × Bool :=
  let H := header p w
  let r := (toks p H.2).getD 0 0
  let I := rng w r
  let w5 := H.2.drop (r + 1)
  let w6 := w5.drop (prs I H.1.1).length
  let s := (toks p w6).getD 0 0
  let L := (comp p 3 (toks p (w6.drop (s + 1)))).1.drop 1
  (L.length, !lasso p H.1.1 H.1.2.1 (H.1.2.2 ++ fresh I H.1.1 w5) L s)

/-- evaluation of a propositional compiled formula, from the right -/
private def evStep (V : PL) (s : ℕ) (st : List Bool) (x : ℕ × ℕ) : List Bool :=
  if x.1 = 0 then hasP V s x.2 :: st else if x.1 = 1 then true :: st
  else if x.1 = 2 then (!st.getD 0 false) :: st.drop 1
  else (st.getD 0 false && st.getD 1 false) :: st.drop 2

/-- value of a propositional compiled formula -/
private def ev (p : List Bool) (V L : PL) (s : ℕ) : Bool :=
  (Raw.cfold p.length (evStep V s) (Raw.cfold p.length (fun c x => x :: c) L []) []).getD 0 false

/-- unary block -/
private def un (p : List Bool) (m : ℕ) : List Bool := (rng p m).map fun _ => true

/-- bit code of a compiled formula -/
private def cl (p : List Bool) (L : PL) : List Bool :=
  L.flatMap fun x => if x.1 = 0 then [false] ++ (un p x.2 ++ [false]) else un p x.1 ++ [false]

/-- one row -/
private def row (p : List Bool) (H : List ℕ × PL × PL) (rows : List (List Bool)) (q : PL) :
    List Bool :=
  H.1.map fun s => lasso p H.1 H.2.1 (H.2.2 ++ fresh (List.range rows.length) H.1 rows.flatten) q s

/-- all rows -/
private def rowsOf (p : List Bool) (H : List ℕ × PL × PL) (qs : List PL) : List (List Bool) :=
  Raw.cfold p.length (fun rows q => rows ++ [row p H rows q]) qs []

/-- output of the reducer -/
private def output (p : List Bool) (H : List ℕ × PL × PL) (c : PL × List PL) : List Bool :=
  let rows := rowsOf p H c.2
  H.1.map (fun s => ev p (H.2.2 ++ fresh (List.range rows.length) H.1 rows.flatten) c.1 s) ++
    (cl p c.1 ++ ((un p c.2.length ++ [false]) ++ (c.2.flatMap (cl p) ++ rows.flatten)))

/-- compiled input of the reducer -/
private def compiled (p w : List Bool) : PL × List PL := comp p 0 (toks p (header p w).2)

end Alg

end

/-! ### Polynomial-time building blocks -/

section

open MetaMathlibExt ComplexityTheory BitstringEncoding Computability
open Cslib.Complexity.PolynomialEncoding

namespace Raw

open Cslib.Complexity.PolynomialEncoding.StreamScan Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyEncode)

variable {α β γ δ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]
  [BitstringEncoding δ]

private theorem fst' {f : α → β × γ} (h : PolyRaw f) : PolyRaw fun a =>
    (f a).1 := h.comp PolyRaw.fst
private theorem snd' {f : α → β × γ} (h : PolyRaw f) : PolyRaw fun a =>
    (f a).2 := h.comp PolyRaw.snd

private theorem add' {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) : PolyRaw fun a => f a + g a :=
  (hf.pair hg).comp BinaryNatArith.natAdd_raw

private theorem lt' {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun a => decide (f a < g a) := (hf.pair hg).comp PolyRaw.natLt

private theorem eq' {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun a => decide (f a = g a) := (hf.pair hg).comp PolyRaw.natEq

private theorem and' {f g : α → Bool} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun a => f a && g a := PolyRaw.boolOp _ hf hg

private theorem or' {f g : α → Bool} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun a => f a || g a := PolyRaw.boolOp _ hf hg

private theorem not' {f : α → Bool} (hf : PolyRaw f) : PolyRaw fun a => !f a :=
  PolyRaw.boolOp (fun a _ => !a) hf hf

private theorem beq' {f g : α → Bool} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun a => f a == g a := PolyRaw.boolOp _ hf hg

private theorem ite' {p : α → Bool} {f g : α → β} (hp : PolyRaw p) (hf : PolyRaw f)
    (hg : PolyRaw g) :
    PolyRaw fun a => if p a = true then f a else g a := PolyRaw.ite hp hf hg

private theorem ited {p q : α → ℕ} {f g : α → β} (hp : PolyRaw p) (hq : PolyRaw q) (hf : PolyRaw f)
    (hg : PolyRaw g) : PolyRaw fun a => if p a = q a then f a else g a :=
  (PolyRaw.ite (eq' hp hq) hf hg).congr fun a => by simp

private theorem itel {p q : α → ℕ} {f g : α → β} (hp : PolyRaw p) (hq : PolyRaw q) (hf : PolyRaw f)
    (hg : PolyRaw g) : PolyRaw fun a => if p a < q a then f a else g a :=
  (PolyRaw.ite (lt' hp hq) hf hg).congr fun a => by simp

private theorem length' {f : α → List β} (hf : PolyRaw f) : PolyRaw fun a => (f a).length :=
  hf.comp PolyRaw.length

private theorem flatten' {f : α → List (List β)} (hf : PolyRaw f) : PolyRaw fun a =>
    (f a).flatten :=
  hf.comp PolyRaw.flatten

private theorem zipIdx' {f : α → List β} (hf : PolyRaw f) : PolyRaw fun a => (f a).zipIdx :=
  hf.comp PolyRaw.zipIdx

private theorem zip' {f : α → List β} {g : α → List γ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun a => (f a).zip (g a) := (hf.pair hg).comp PolyRaw.zip

private theorem range' {f : α → List β} (hf : PolyRaw f) : PolyRaw fun a => List.range
    (f a).length :=
  hf.comp PolyRaw.rangeLength

private theorem filter' {h : α → List δ} {p : α → δ → Bool} (hh : PolyRaw h)
    (hp : PolyRaw fun x : α × δ => p x.1 x.2) : PolyRaw fun a => (h a).filter (p a) := by
  refine (PolyRaw.listFlatMap (f := fun a d => if p a d = true then [d] else []) hh
    (PolyRaw.ite hp (PolyRaw.snd.singleton) PolyRaw.nil)).congr fun a => ?_
  induction h a with
  | nil => rfl
  | cons d l ih => by_cases hd : p a d = true <;> simp [hd, ih]

private theorem any' {h : α → List δ} {p : α → δ → Bool} (hh : PolyRaw h)
    (hp : PolyRaw fun x : α × δ => p x.1 x.2) : PolyRaw fun a => (h a).any (p a) := by
  refine (lt' (PolyRaw.const 0) (length' (filter' hh hp))).congr fun a => ?_
  rw [Bool.eq_iff_iff]
  simp [List.length_pos_iff_exists_mem]

private theorem all' {h : α → List δ} {p : α → δ → Bool} (hh : PolyRaw h)
    (hp : PolyRaw fun x : α × δ => p x.1 x.2) : PolyRaw fun a => (h a).all (p a) := by
  refine (not' (any' hh (p := fun a d => !p a d) (not' hp))).congr fun a => ?_
  simp [List.all_eq_not_any_not]

private theorem getD' {f : α → List β} {g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) (d : β) :
    PolyRaw fun a => (f a).getD (g a) d := by
  refine (hf.pair hg).comp (g := fun p : List β × ℕ => p.1.getD p.2 d) ?_
  refine ⟨fun x => if frameLt (afterFrame x) (firstFrame x) then
      frameAt (afterFrame x) (firstFrame x) else bitEncode d,
    polyIte (polyFrameLt polyAfterFrame polyFirstFrame)
      (polyFrameAt polyAfterFrame polyFirstFrame) (polyConst _), fun p => ?_⟩
  obtain ⟨m, i⟩ := p
  have hb : undelimitBlocks (bitEncode m) = some (m.map bitEncode) :=
    undelimitBlocks_flatten_delimit _
  simp only [PolyRaw.encode_pair, firstFrame_delimit, afterFrame_delimit, PolyRaw.encode_nat,
    frameLt, frameAt, hb]
  by_cases h : i < m.length
  · simp [h, decode_encodeNat]
  · simp [h, decode_encodeNat]

private theorem encode' {f : α → β} (hf : PolyRaw f) : PolyRaw fun a => bitEncode (f a) :=
  hf.comp ⟨bitEncode, polyEncode, fun _ => rfl⟩

private theorem fold' {f : α → γ → δ → γ} {l : α → List δ} {c : α → γ} {p : α → List Bool}
    (hf : PolyRaw fun x : α × γ × δ => f x.1 x.2.1 x.2.2) (hl : PolyRaw l) (hc : PolyRaw c)
    (hp : PolyRaw p) : PolyRaw fun a => cfold (p a).length (f a) (l a) (c a) := by
  have key : ∀ (s : (α × List Bool) × γ) (l : List δ),
      l.foldl (fun s x => (s.1, if (bitEncode (f s.1.1 s.2 x)).length < s.1.2.length then
        f s.1.1 s.2 x else s.2)) s = (s.1, cfold s.1.2.length (f s.1.1) l s.2) := by
    intro s l
    induction l generalizing s with
    | nil => rfl
    | cons x l ih => rw [List.foldl_cons, ih]; rfl
  have hstep : PolyRaw fun x : ((α × List Bool) × γ) × δ =>
      (x.1.1, if (bitEncode (f x.1.1.1 x.1.2 x.2)).length < x.1.1.2.length then
        f x.1.1.1 x.1.2 x.2 else x.1.2) := by
    have h1 : PolyRaw fun x : ((α × List Bool) × γ) × δ => f x.1.1.1 x.1.2 x.2 :=
      ((fst' (fst' (fst' PolyRaw.id))).pair ((snd' (fst' PolyRaw.id)).pair (snd' PolyRaw.id))).comp
        hf
    exact (fst' (fst' PolyRaw.id)).pair (itel (length' (encode' h1))
      (length' (snd' (fst' (fst' PolyRaw.id)))) h1 (snd' (fst' PolyRaw.id)))
  have h := PolyRaw.foldl (γ := (α × List Bool) × γ) (α := δ)
    (f := fun x => (x.1.1, if (bitEncode (f x.1.1.1 x.1.2 x.2)).length < x.1.1.2.length then
        f x.1.1.1 x.1.2 x.2 else x.1.2)) hstep (3 * Polynomial.X) (by
      intro s l
      rw [key]
      have h1 := cfold_length s.1.2.length (f s.1.1) l s.2
      have h2 : s.1.2.length ≤ (bitEncode s.1.2).length := PolyRaw.length_le_encode_list _
      obtain ⟨⟨a, p⟩, c⟩ := s
      simp only [PolyRaw.encode_pair, List.length_append, length_delimit, Polynomial.eval_mul,
        Polynomial.eval_X, Polynomial.eval_ofNat] at *
      omega)
  refine (((((PolyRaw.id.pair hp).pair hc).pair hl).comp h).comp PolyRaw.snd).congr fun a => ?_
  simp only [key]

end Raw

-- Prove that an explicit program is polynomial-time by applying the closure rules structurally.
local macro "raw" : tactic => `(tactic| repeat' first
  | with_reducible exact PolyRaw.id
  | with_reducible exact PolyRaw.const _
  | with_reducible assumption
  | with_reducible apply Raw.ited
  | with_reducible apply Raw.itel
  | with_reducible apply Raw.ite'
  | with_reducible apply Raw.fst'
  | with_reducible apply Raw.snd'
  | with_reducible apply Raw.add'
  | with_reducible apply Raw.lt'
  | with_reducible apply Raw.eq'
  | with_reducible apply Raw.and'
  | with_reducible apply Raw.or'
  | with_reducible apply Raw.not'
  | with_reducible apply Raw.beq'
  | with_reducible apply Raw.zipIdx'
  | with_reducible apply Raw.zip'
  | with_reducible apply Raw.range'
  | with_reducible apply Raw.length'
  | with_reducible apply Raw.flatten'
  | with_reducible apply Raw.filter'
  | with_reducible apply Raw.any'
  | with_reducible apply Raw.all'
  | with_reducible apply Raw.getD'
  | with_reducible apply PolyRaw.cons
  | with_reducible apply PolyRaw.append
  | with_reducible apply PolyRaw.listMap
  | with_reducible apply PolyRaw.listFlatMap
  | with_reducible apply PolyRaw.pair)

/-! ### The algorithm runs in polynomial time in its pad -/

namespace Raw

private theorem drop_eq {β : Type} (l : List β) (i : ℕ) :
    ((l.zipIdx).filter (fun x => !decide (x.2 < i))).map Prod.fst = l.drop i := by
  have key : ∀ (l : List β) (m : ℕ),
      ((l.zipIdx m).filter (fun x => !decide (x.2 < i))).map Prod.fst = l.drop (i - m) := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      intro m
      rw [List.zipIdx_cons]
      by_cases h : m < i
      · rw [List.filter_cons_of_neg (by simpa using h), ih, show i - m = (i - (m + 1)) + 1 by omega]
        rfl
      · rw [List.filter_cons_of_pos (by simpa using h), List.map_cons, ih,
          show i - m = 0 by omega, show i - (m + 1) = 0 by omega]
        rfl
  exact key l 0

variable {α β : Type} [BitstringEncoding α] [BitstringEncoding β]

private theorem drop' {f : α → List β} {g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun a => (f a).drop (g a) := by
  have : PolyRaw fun a => (((f a).zipIdx).filter (fun x => !decide (x.2 < g a))).map Prod.fst := by
    refine PolyRaw.listMap (f := fun _ x => x.1) (filter' (p := fun a x => !decide (x.2 < g a))
      (zipIdx' hf) (not' (lt' ?_ ?_))) ?_
    · exact snd' (snd' PolyRaw.id)
    · exact (fst' PolyRaw.id).comp hg
    · exact fst' (snd' PolyRaw.id)
  exact this.congr fun a => drop_eq _ _

end Raw

namespace Alg

/-! ### Polynomial time -/

variable {α : Type} [BitstringEncoding α]

section
variable {p w v : α → List Bool} {n m s : α → ℕ} {L E V U I0 : α → PL} {R I J : α → List ℕ}

private theorem r_rng (hp : PolyRaw p) (hn : PolyRaw n) : PolyRaw fun a => rng (p a) (n a) := by
  unfold rng; exact Raw.filter' (Raw.range' hp) (Raw.lt' (Raw.snd' PolyRaw.id)
    ((Raw.fst' PolyRaw.id).comp hn))

private theorem r_tokStep : PolyRaw fun x : (ℕ × List ℕ) × Bool => tokStep x.1 x.2 := by
  unfold tokStep; raw

private theorem r_toks (hp : PolyRaw p) (hw : PolyRaw w) : PolyRaw fun a => toks (p a) (w a) := by
  unfold toks
  exact Raw.snd' (Raw.fold' (f := fun _ => tokStep) ((Raw.snd' PolyRaw.id).comp r_tokStep) hw
    (PolyRaw.const _) hp)

private theorem r_sTab (hn : PolyRaw n) (hm : PolyRaw m) : PolyRaw fun a => sTab (n a) (m a) := by
  unfold sTab; raw

private theorem r_sStep : PolyRaw fun x : (List ℕ × PL) × ℕ => sStep x.1 x.2 := by
  unfold sStep
  have h : PolyRaw fun x : (List ℕ × PL) × ℕ => sTab (x.1.1.getD 0 0) x.2 :=
    r_sTab (by raw) (by raw)
  exact ((Raw.fst' h).append (Raw.drop' (by raw) (by raw))).pair ((Raw.snd' h).append (by raw))

private theorem r_aStep : PolyRaw fun x : List PL × (ℕ × ℕ) => aStep x.1 x.2 := by
  unfold aStep
  have h1 : PolyRaw fun x : List PL × (ℕ × ℕ) => x.1.drop 1 := Raw.drop' (by raw) (by raw)
  have h2 : PolyRaw fun x : List PL × (ℕ × ℕ) => x.1.drop 2 := Raw.drop' (by raw) (by raw)
  raw

private theorem r_bStep : PolyRaw fun x : (List PL × List PL) × (ℕ × ℕ) => bStep x.1 x.2 := by
  unfold bStep
  have h1 : PolyRaw fun x : (List PL × List PL) × (ℕ × ℕ) => x.1.1.drop 1 :=
    Raw.drop' (by raw) (by raw)
  have h2 : PolyRaw fun x : (List PL × List PL) × (ℕ × ℕ) => x.1.1.drop 2 :=
    Raw.drop' (by raw) (by raw)
  raw

private theorem r_comp (hp : PolyRaw p) (hn : PolyRaw n) (hR : PolyRaw R) :
    PolyRaw fun a => comp (p a) (n a) (R a) := by
  unfold comp
  have h1 : PolyRaw fun a => Raw.cfold (p a).length sStep (R a) ([n a], []) :=
    Raw.fold' (f := fun _ => sStep) ((Raw.snd' PolyRaw.id).comp r_sStep) hR (by raw) hp
  have h2 : PolyRaw fun a => Raw.cfold (p a).length aStep
      (Raw.cfold (p a).length sStep (R a) ([n a], [])).2 [] :=
    Raw.fold' (f := fun _ => aStep) ((Raw.snd' PolyRaw.id).comp r_aStep) (Raw.snd' h1) (by raw) hp
  have h3 : PolyRaw fun a => Raw.cfold (p a).length bStep ((Raw.cfold (p a).length aStep
      (Raw.cfold (p a).length sStep (R a) ([n a], [])).2 []).getD 0 []) ([], []) :=
    Raw.fold' (f := fun _ => bStep) ((Raw.snd' PolyRaw.id).comp r_bStep)
      (Raw.getD' h2 (by raw) _) (by raw) hp
  exact (Raw.getD' (Raw.fst' h3) (by raw) _).pair (Raw.snd' h3)

private theorem r_hasP (hL : PolyRaw L) (hn : PolyRaw n) (hm : PolyRaw m) :
    PolyRaw fun a => hasP (L a) (n a) (m a) := by
  unfold hasP
  have h1 := (Raw.fst' (β := α) (γ := ℕ × ℕ) PolyRaw.id).comp hn
  have h2 := (Raw.fst' (β := α) (γ := ℕ × ℕ) PolyRaw.id).comp hm
  exact Raw.any' hL (Raw.and' (Raw.eq' (by raw) h1) (Raw.eq' (by raw) h2))

private theorem r_vecs (hp : PolyRaw p) (hL : PolyRaw L) : PolyRaw fun a => vecs (p a) (L a) := by
  unfold vecs
  exact Raw.fold' (f := fun _ (c : List (List Bool)) (_ : ℕ × ℕ) =>
    c.map (fun v => false :: v) ++ c.map (fun v => true :: v)) (by raw) hL (by raw) hp

private theorem r_untils (hL : PolyRaw L) : PolyRaw fun a => untils (L a) := by
  unfold untils; raw

private theorem r_loc (hV : PolyRaw V) (hs : PolyRaw s) (hL : PolyRaw L) (hv : PolyRaw v)
    (hw : PolyRaw w) : PolyRaw fun a => loc (V a) (s a) (L a) (v a) (w a) := by
  unfold loc
  refine Raw.all' (Raw.zipIdx' hL) ?_
  have hV' := (Raw.fst' (β := α) (γ := (ℕ × ℕ) × ℕ) PolyRaw.id).comp hV
  have hs' := (Raw.fst' (β := α) (γ := (ℕ × ℕ) × ℕ) PolyRaw.id).comp hs
  have hv' := (Raw.fst' (β := α) (γ := (ℕ × ℕ) × ℕ) PolyRaw.id).comp hv
  have hw' := (Raw.fst' (β := α) (γ := (ℕ × ℕ) × ℕ) PolyRaw.id).comp hw
  have hh : PolyRaw fun x : α × ((ℕ × ℕ) × ℕ) => hasP (V x.1) (s x.1) x.2.1.2 :=
    r_hasP hV' hs' (by raw)
  unfold loc1; raw

private theorem r_adv (hU : PolyRaw U) (hn : PolyRaw n) (hw : PolyRaw w) :
    PolyRaw fun a => adv (U a) (n a) (w a) := by
  unfold adv; raw

private theorem r_nodes (hp : PolyRaw p) (hR : PolyRaw R) (hL : PolyRaw L) :
    PolyRaw fun a => nodes (p a) (R a) (L a) := by
  unfold nodes
  refine PolyRaw.listFlatMap hR (PolyRaw.listFlatMap ((Raw.fst' PolyRaw.id).comp (r_vecs hp hL))
    (PolyRaw.listMap (Raw.range' ((PolyRaw.const _).cons ?_)) (by raw)))
  exact (Raw.fst' (Raw.fst' PolyRaw.id)).comp (r_untils hL)

private theorem r_edge (hE : PolyRaw E) (hV : PolyRaw V) (hL : PolyRaw L) {x y : α → Nd}
    (hx : PolyRaw x) (hy : PolyRaw y) :
    PolyRaw fun a => edge (E a) (V a) (L a) (x a) (y a) := by
  unfold edge
  exact Raw.and' (Raw.and' (r_hasP hE (by raw) (by raw)) (r_loc hV (by raw) hL (by raw) (by raw)))
    (Raw.eq' (by raw) (r_adv (r_untils hL) (by raw) (by raw)))

private theorem r_graph (hE : PolyRaw E) (hV : PolyRaw V) (hL : PolyRaw L) {N : α → List Nd}
    (hN : PolyRaw N) : PolyRaw fun a => graph (E a) (V a) (L a) (N a) := by
  unfold graph
  have h : PolyRaw fun x : (α × (Nd × ℕ)) × (Nd × ℕ) => x.1.1 := by raw
  refine PolyRaw.listFlatMap (Raw.zipIdx' hN) (PolyRaw.listMap (Raw.filter'
    (Raw.zipIdx' ((Raw.fst' PolyRaw.id).comp hN))
    (r_edge (h.comp hE) (h.comp hV) (h.comp hL) (by raw) (by raw))) (by raw))

private theorem r_prs (hI : PolyRaw I) (hJ : PolyRaw J) : PolyRaw fun a => prs (I a) (J a) := by
  unfold prs
  exact PolyRaw.listFlatMap hI (PolyRaw.listMap ((Raw.fst' PolyRaw.id).comp hJ) (by raw))

private theorem r_clos (hp : PolyRaw p) (hI : PolyRaw I) (hL : PolyRaw L) :
    PolyRaw fun a => clos (p a) (I a) (L a) := by
  unfold clos
  refine Raw.fold' (f := fun a => wStep (I a)) ?_ hI hL hp
  have hI' := (Raw.fst' (β := α) (γ := PL × ℕ) PolyRaw.id).comp hI
  unfold wStep
  exact Raw.filter' (r_prs hI' hI') (Raw.or' (r_hasP (by raw) (by raw) (by raw))
    (Raw.and' (r_hasP (by raw) (by raw) (by raw)) (r_hasP (by raw) (by raw) (by raw))))

private theorem r_lasso (hp : PolyRaw p) (hR : PolyRaw R) (hE : PolyRaw E) (hV : PolyRaw V)
    (hL : PolyRaw L) (hs : PolyRaw s) :
    PolyRaw fun a => lasso (p a) (R a) (E a) (V a) (L a) (s a) := by
  unfold lasso
  have hN := r_nodes hp hR hL
  have hT := r_clos hp (Raw.range' hN) (r_graph hE hV hL hN)
  have hu := Raw.length' (r_untils hL)
  generalize (fun a => nodes (p a) (R a) (L a)) = N at *
  have key : ∀ {N : α → List Nd} {T : α → PL} {u : α → ℕ}, PolyRaw N → PolyRaw T → PolyRaw u →
      PolyRaw fun a => lassoT (N a) (u a) (T a) (s a) := by
    intro N T u hN hT hu
    unfold lassoT
    have h1 : PolyRaw fun x : α × (Nd × ℕ) => x.1 := by raw
    have h2 : PolyRaw fun x : (α × (Nd × ℕ)) × (Nd × ℕ) => x.1.1 := by raw
    refine Raw.any' (Raw.zipIdx' hN) (Raw.and' (Raw.and' (Raw.and' (Raw.eq' (by raw) (h1.comp hs))
      (by raw)) (by raw)) (Raw.any' (Raw.zipIdx' (h1.comp hN)) (Raw.and' (Raw.and'
        (Raw.eq' (by raw) (h2.comp hu)) (Raw.or' (by raw) (r_hasP (h2.comp hT) (by raw) (by raw))))
        (r_hasP (h2.comp hT) (by raw) (by raw)))))
  exact key (r_nodes hp hR hL) hT hu

private theorem r_tab (hI : PolyRaw I) (hJ : PolyRaw J) (hw : PolyRaw w) :
    PolyRaw fun a => tab (I a) (J a) (w a) := by
  unfold tab
  exact PolyRaw.listMap (Raw.filter' (Raw.zip' (r_prs hI hJ) hw) (by raw)) (by raw)

private theorem r_header (hp : PolyRaw p) (hw : PolyRaw w) : PolyRaw fun a => header (p a)
    (w a) := by
  unfold header
  have t1 := Raw.getD' (r_toks hp hw) (PolyRaw.const 0) 0
  have hR := r_rng hw t1
  have w1 := Raw.drop' hw (Raw.add' t1 (PolyRaw.const 1))
  have t2 := Raw.getD' (r_toks hp w1) (PolyRaw.const 0) 0
  have hK := r_rng hw t2
  have w2 := Raw.drop' w1 (Raw.add' t2 (PolyRaw.const 1))
  have w3 := Raw.drop' w2 (Raw.length' (r_prs hR hR))
  exact ((hR.pair ((r_tab hR hR w2).pair (PolyRaw.listMap (r_tab hR hK w3) (by raw)))).pair
    (Raw.drop' w3 (Raw.length' (r_prs hR hK))))

private theorem r_fresh (hI : PolyRaw I) (hR : PolyRaw R) (hw : PolyRaw w) :
    PolyRaw fun a => fresh (I a) (R a) (w a) := by
  unfold fresh
  exact PolyRaw.listMap (r_tab hI hR hw) (by raw)

private theorem r_check (hp : PolyRaw p) (hw : PolyRaw w) : PolyRaw fun a => check (p a) (w a) := by
  unfold check
  have hH := r_header hp hw
  have hr := Raw.getD' (r_toks hp (Raw.snd' hH)) (PolyRaw.const 0) 0
  have hI := r_rng hw hr
  have w5 := Raw.drop' (Raw.snd' hH) (Raw.add' hr (PolyRaw.const 1))
  have w6 := Raw.drop' w5 (Raw.length' (r_prs hI (Raw.fst' (Raw.fst' hH))))
  have hs := Raw.getD' (r_toks hp w6) (PolyRaw.const 0) 0
  have hL := Raw.drop' (Raw.fst' (r_comp hp (PolyRaw.const 3)
    (r_toks hp (Raw.drop' w6 (Raw.add' hs (PolyRaw.const 1)))))) (PolyRaw.const 1)
  exact (Raw.length' hL).pair (Raw.not' (r_lasso hp (Raw.fst' (Raw.fst' hH))
    (Raw.fst' (Raw.snd' (Raw.fst' hH))) ((Raw.snd' (Raw.snd' (Raw.fst' hH))).append
      (r_fresh hI (Raw.fst' (Raw.fst' hH)) w5)) hL hs))

private theorem r_ev (hp : PolyRaw p) (hV : PolyRaw V) (hL : PolyRaw L) (hs : PolyRaw s) :
    PolyRaw fun a => ev (p a) (V a) (L a) (s a) := by
  unfold ev
  refine Raw.getD' (Raw.fold' (f := fun a => evStep (V a) (s a)) ?_
    (Raw.fold' (f := fun _ (c : PL) x => x :: c) (by raw) hL (by raw) hp) (by raw) hp) (by raw) _
  have h1 : PolyRaw fun x : α × List Bool × (ℕ × ℕ) => x.1 := by raw
  have h2 : PolyRaw fun x : α × List Bool × (ℕ × ℕ) => x.2.1.drop 1 := Raw.drop' (by raw) (by raw)
  have h3 : PolyRaw fun x : α × List Bool × (ℕ × ℕ) => x.2.1.drop 2 := Raw.drop' (by raw) (by raw)
  have h4 : PolyRaw fun x : α × List Bool × (ℕ × ℕ) => hasP (V x.1) (s x.1) x.2.2.2 :=
    r_hasP (h1.comp hV) (h1.comp hs) (by raw)
  unfold evStep; raw

private theorem r_un (hp : PolyRaw p) (hn : PolyRaw n) : PolyRaw fun a => un (p a) (n a) := by
  unfold un; exact PolyRaw.listMap (r_rng hp hn) (PolyRaw.const _)

private theorem r_cl (hp : PolyRaw p) (hL : PolyRaw L) : PolyRaw fun a => cl (p a) (L a) := by
  unfold cl
  have h1 : PolyRaw fun x : α × (ℕ × ℕ) => x.1 := by raw
  have h2 : PolyRaw fun x : α × (ℕ × ℕ) => un (p x.1) x.2.2 := r_un (h1.comp hp) (by raw)
  have h3 : PolyRaw fun x : α × (ℕ × ℕ) => un (p x.1) x.2.1 := r_un (h1.comp hp) (by raw)
  refine PolyRaw.listFlatMap hL ?_
  raw

private theorem r_rowsOf (hp : PolyRaw p) {H : α → List ℕ × PL × PL} (hH : PolyRaw H)
    {Q : α → List PL} (hQ : PolyRaw Q) : PolyRaw fun a => rowsOf (p a) (H a) (Q a) := by
  unfold rowsOf
  refine Raw.fold' (f := fun a rows q => rows ++ [row (p a) (H a) rows q]) ?_ hQ (by raw) hp
  refine PolyRaw.append (by raw) (PolyRaw.singleton ?_)
  unfold row
  have h1 : PolyRaw fun x : (α × List (List Bool) × PL) × ℕ => x.1.1 := by raw
  have h2 : PolyRaw fun x : (α × List (List Bool) × PL) => x.1 := by raw
  exact PolyRaw.listMap (Raw.fst' (h2.comp hH)) (r_lasso (h1.comp hp) (Raw.fst' (h1.comp hH))
    (Raw.fst' (Raw.snd' (h1.comp hH))) ((Raw.snd' (Raw.snd' (h1.comp hH))).append
      (r_fresh (by raw) (Raw.fst' (h1.comp hH)) (by raw))) (by raw) (by raw))

private theorem r_output (hp : PolyRaw p) {H : α → List ℕ × PL × PL} (hH : PolyRaw H)
    {c : α → PL × List PL} (hc : PolyRaw c) : PolyRaw fun a => output (p a) (H a) (c a) := by
  unfold output
  have hr := r_rowsOf hp hH (Raw.snd' hc)
  have h1 : PolyRaw fun x : α × ℕ => x.1 := by raw
  have h2 : PolyRaw fun x : α × PL => x.1 := by raw
  exact (PolyRaw.listMap (Raw.fst' hH) (r_ev (h1.comp hp) ((Raw.snd' (Raw.snd' (h1.comp hH))).append
      (r_fresh (Raw.range' (h1.comp hr)) (Raw.fst' (h1.comp hH)) (Raw.flatten' (h1.comp hr))))
      (Raw.fst' (h1.comp hc)) (by raw))).append
    ((r_cl hp (Raw.fst' hc)).append (((r_un hp (Raw.length' (Raw.snd' hc))).append (by raw)).append
      ((PolyRaw.listFlatMap (Raw.snd' hc) (r_cl (h2.comp hp) (by raw))).append (Raw.flatten' hr))))

private theorem r_compiled (hp : PolyRaw p) (hw : PolyRaw w) : PolyRaw fun a => compiled (p a)
    (w a) := by
  unfold compiled
  exact r_comp hp (PolyRaw.const 0) (r_toks hp (Raw.snd' (r_header hp hw)))

end

end Alg

end

/-! ### Lengths of encodings -/

section

open MetaMathlibExt ComplexityTheory BitstringEncoding Computability Relation
open Cslib.Complexity.PolynomialEncoding
open Cslib.LTL (Formula)

namespace Alg

/-! ### Encoding lengths -/

private theorem enc_nat (m : ℕ) : (bitEncode m).length ≤ m := by
  rw [PolyRaw.encode_nat, BinaryNatEncoding.length_encodeNat]
  exact Nat.size_le.2 Nat.lt_two_pow_self

private theorem enc_pair {α β : Type} [BitstringEncoding α] [BitstringEncoding β] (a : α) (b : β) :
    (bitEncode (a, b)).length = 2 * (bitEncode a).length + 1 + (bitEncode b).length := by
  rw [PolyRaw.encode_pair, List.length_append, length_delimit]

private theorem enc_list {α : Type} [BitstringEncoding α] (l : List α) (B : ℕ)
    (h : ∀ a ∈ l, (bitEncode a).length ≤ B) : (bitEncode l).length ≤ l.length * (2 * B + 1) := by
  induction l with
  | nil => simp [PolyRaw.encode_nil]
  | cons a l ih =>
    have h1 := h a (by simp)
    have h2 := ih fun b hb => h b (by simp [hb])
    rw [PolyRaw.encode_cons, List.length_append, length_delimit, List.length_cons,
      Nat.succ_mul l.length]
    omega

/-! ### Compiled formulas -/

/-- number of an atom -/
private def atm {k : ℕ} : Fin k ⊕ ℕ → ℕ
  | .inl a => a.val + a.val
  | .inr i => (i + i) + 1

/-- compiled form of a linear formula -/
private def ops {k : ℕ} : Formula (Fin k ⊕ ℕ) → PL
  | .atom a => [(0, atm a)]
  | .top => [(1, 0)]
  | .not f => (2, 0) :: ops f
  | .and f g => (3, (ops f).length) :: (ops f ++ ops g)
  | .next f => (4, 0) :: ops f
  | .until f g => (5, (ops f).length) :: (ops f ++ ops g)

private theorem length_ops {k : ℕ} (f : Formula (Fin k ⊕ ℕ)) : (ops f).length = f.size := by
  induction f <;> simp_all [ops, Formula.size]

private theorem enc_bits (v : List Bool) : (bitEncode v).length ≤ 3 * v.length := by
  have := enc_list v 1 fun b _ => by rw [PolyRaw.encode_bool]; simp
  omega

end Alg

end

/-! ### The search for an accepting lasso -/

section

open MetaMathlibExt ComplexityTheory BitstringEncoding Computability Relation
open Cslib.Complexity.PolynomialEncoding
open Cslib.LTL (Formula)
open Cslib.LTL.Tableau (State)

namespace Alg

variable {k n : ℕ}

/-- the bit vector of an annotation -/
private def vec : (f : Formula (Fin k ⊕ ℕ)) → State f → List Bool
  | .atom _, b => [b]
  | .top, b => [b]
  | .not f, s => s.1 :: vec f s.2
  | .and f g, s => s.1 :: (vec f s.2.1 ++ vec g s.2.2)
  | .next f, s => s.1 :: vec f s.2
  | .until f g, s => s.1 :: (vec f s.2.1 ++ vec g s.2.2)

private theorem length_vec (f : Formula (Fin k ⊕ ℕ)) (s : State f) : (vec f s).length =
    (ops f).length := by
  induction f with
  | atom a => rfl
  | top => rfl
  | not f ih => simp [vec, ops, ih]
  | and f g ihf ihg => simp [vec, ops, ihf, ihg]
  | next f ih => simp [vec, ops, ih]
  | «until» f g ihf ihg => simp [vec, ops, ihf, ihg]

private theorem vec_inj (f : Formula (Fin k ⊕ ℕ)) : ∀ s t : State f, vec f s = vec f t → s = t := by
  induction f with
  | atom a => intro s t h; simpa [vec] using h
  | top => intro s t h; simpa [vec] using h
  | not f ih =>
    intro s t h
    simp only [vec, List.cons.injEq] at h
    exact Prod.ext h.1 (ih _ _ h.2)
  | next f ih =>
    intro s t h
    simp only [vec, List.cons.injEq] at h
    exact Prod.ext h.1 (ih _ _ h.2)
  | and f g ihf ihg =>
    intro s t h
    simp only [vec, List.cons.injEq] at h
    have h2 := List.append_inj h.2 (by rw [length_vec, length_vec])
    exact Prod.ext h.1 (Prod.ext (ihf _ _ h2.1) (ihg _ _ h2.2))
  | «until» f g ihf ihg =>
    intro s t h
    simp only [vec, List.cons.injEq] at h
    have h2 := List.append_inj h.2 (by rw [length_vec, length_vec])
    exact Prod.ext h.1 (Prod.ext (ihf _ _ h2.1) (ihg _ _ h2.2))

private theorem vec_surj (f : Formula (Fin k ⊕ ℕ)) :
    ∀ v : List Bool, v.length = (ops f).length → ∃ s, vec f s = v := by
  induction f with
  | atom a =>
    intro v hv
    obtain ⟨b, rfl⟩ := List.length_eq_one_iff.1 hv
    exact ⟨b, rfl⟩
  | top =>
    intro v hv
    obtain ⟨b, rfl⟩ := List.length_eq_one_iff.1 hv
    exact ⟨b, rfl⟩
  | not f ih =>
    intro v hv
    cases v with
    | nil => simp [ops] at hv
    | cons b v =>
      obtain ⟨s, rfl⟩ := ih v (by simpa [ops] using hv)
      exact ⟨(b, s), rfl⟩
  | next f ih =>
    intro v hv
    cases v with
    | nil => simp [ops] at hv
    | cons b v =>
      obtain ⟨s, rfl⟩ := ih v (by simpa [ops] using hv)
      exact ⟨(b, s), rfl⟩
  | and f g ihf ihg =>
    intro v hv
    cases v with
    | nil => simp [ops] at hv
    | cons b v =>
      have hv' : v.length = (ops f).length + (ops g).length := by simpa [ops] using hv
      obtain ⟨s, hs⟩ := ihf (v.take (ops f).length) (by simp; omega)
      obtain ⟨t, ht⟩ := ihg (v.drop (ops f).length) (by simp; omega)
      exact ⟨(b, s, t), by simp [vec, hs, ht]⟩
  | «until» f g ihf ihg =>
    intro v hv
    cases v with
    | nil => simp [ops] at hv
    | cons b v =>
      have hv' : v.length = (ops f).length + (ops g).length := by simpa [ops] using hv
      obtain ⟨s, hs⟩ := ihf (v.take (ops f).length) (by simp; omega)
      obtain ⟨t, ht⟩ := ihg (v.drop (ops f).length) (by simp; omega)
      exact ⟨(b, s, t), by simp [vec, hs, ht]⟩

private theorem value_vec (f : Formula (Fin k ⊕ ℕ)) (s : State f) :
    (vec f s).getD 0 false = LTL.Tableau.value f s := by
  cases f <;> rfl

/-- `l` agrees with the `false`-padded list `v` starting at offset `d`. -/
private def Occ (v : List Bool) (d : ℕ) (l : List Bool) : Prop :=
  ∀ j < l.length, v.getD (d + j) false = l.getD j false

private theorem occ_cons {v : List Bool} {d : ℕ} {b : Bool} {l : List Bool} (h : Occ v d (b :: l)) :
    v.getD d false = b ∧ Occ v (d + 1) l := by
  refine ⟨by simpa using h 0 (by simp), fun j hj => ?_⟩
  have := h (j + 1) (by simpa using hj)
  rw [show d + 1 + j = d + (j + 1) by omega, this]
  simp

private theorem occ_append {v : List Bool} {d : ℕ} {l m : List Bool} (h : Occ v d (l ++ m)) :
    Occ v d l ∧ Occ v (d + l.length) m := by
  refine ⟨fun j hj => ?_, fun j hj => ?_⟩
  · rw [h j (by simp; omega)]
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hj]
  · have := h (l.length + j) (by simpa using hj)
    rw [show d + l.length + j = d + (l.length + j) by omega, this]
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right _ _)]

private theorem occ_value {v : List Bool} {d : ℕ} {f : Formula (Fin k ⊕ ℕ)} {s : State f}
    (h : Occ v d (vec f s)) : v.getD d false = LTL.Tableau.value f s := by
  rw [← value_vec]
  have : 0 < (vec f s).length := by cases f <;> simp [vec]
  simpa using h 0 this

private theorem loc_iff (V : PL) (x : ℕ) {S : Type} (val : S → Fin k ⊕ ℕ → Prop)
    (y : S) (hV : ∀ a, hasP V x (atm a) = true ↔ val y a)
    (v w : List Bool) : ∀ (f : Formula (Fin k ⊕ ℕ)) (d : ℕ) (s t : State f),
      Occ v d (vec f s) → Occ w d (vec f t) →
      (((ops f).zipIdx d).all (loc1 V x v w) = true ↔ LTL.Tableau.step val f s y t) := by
  intro f
  induction f with
  | atom a =>
    intro d s t hv hw
    have h1 := (occ_cons hv).1
    have h2 : ((ops (.atom a)).zipIdx d).all (loc1 V x v w) = (s == hasP V x (atm a)) := by
      simp only [ops, List.zipIdx_cons, List.zipIdx_nil, List.all_cons, List.all_nil,
        Bool.and_true, loc1, ite_true, h1]
    change _ ↔ (s = true ↔ val y a)
    rw [h2, ← hV a, beq_iff_eq, Bool.eq_iff_iff]
  | top =>
    intro d s t hv hw
    have h1 := (occ_cons hv).1
    simp only [ops, List.zipIdx_cons, List.zipIdx_nil, List.all_cons, List.all_nil,
      Bool.and_true, loc1, LTL.Tableau.step, h1]
    simp
  | not f ih =>
    intro d s t hv hw
    obtain ⟨h1, h2⟩ := occ_cons hv
    obtain ⟨g1, g2⟩ := occ_cons hw
    have := ih (d + 1) s.2 t.2 h2 g2
    simp only [ops, List.zipIdx_cons, List.all_cons, Bool.and_eq_true, this, LTL.Tableau.step]
    refine and_congr ?_ Iff.rfl
    simp only [loc1, h1, occ_value h2]
    cases s.1 <;> cases LTL.Tableau.value f s.2 <;> simp
  | next f ih =>
    intro d s t hv hw
    obtain ⟨h1, h2⟩ := occ_cons hv
    obtain ⟨g1, g2⟩ := occ_cons hw
    have := ih (d + 1) s.2 t.2 h2 g2
    simp only [ops, List.zipIdx_cons, List.all_cons, Bool.and_eq_true, this, LTL.Tableau.step]
    refine and_congr ?_ Iff.rfl
    simp only [loc1, h1, occ_value g2]
    cases s.1 <;> cases LTL.Tableau.value f t.2 <;> simp
  | and f g ihf ihg =>
    intro d s t hv hw
    obtain ⟨h1, h2⟩ := occ_cons hv
    obtain ⟨g1, g2⟩ := occ_cons hw
    obtain ⟨h3, h4⟩ := occ_append h2
    obtain ⟨g3, g4⟩ := occ_append g2
    rw [length_vec] at h4 g4
    have i1 := ihf (d + 1) s.2.1 t.2.1 h3 g3
    have i2 := ihg (d + 1 + (ops f).length) s.2.2 t.2.2 h4 g4
    simp only [ops, List.zipIdx_cons, List.zipIdx_append, List.all_cons, List.all_append,
      Bool.and_eq_true, i1, i2, LTL.Tableau.step]
    refine and_congr ?_ Iff.rfl
    simp only [loc1, h1, occ_value h3, occ_value h4]
    cases s.1 <;> cases LTL.Tableau.value f s.2.1 <;> cases LTL.Tableau.value g s.2.2 <;> simp
  | «until» f g ihf ihg =>
    intro d s t hv hw
    obtain ⟨h1, h2⟩ := occ_cons hv
    obtain ⟨g1, g2⟩ := occ_cons hw
    obtain ⟨h3, h4⟩ := occ_append h2
    obtain ⟨g3, g4⟩ := occ_append g2
    rw [length_vec] at h4 g4
    have i1 := ihf (d + 1) s.2.1 t.2.1 h3 g3
    have i2 := ihg (d + 1 + (ops f).length) s.2.2 t.2.2 h4 g4
    simp only [ops, List.zipIdx_cons, List.zipIdx_append, List.all_cons, List.all_append,
      Bool.and_eq_true, i1, i2, LTL.Tableau.step]
    refine and_congr ?_ Iff.rfl
    simp only [loc1, h1, g1, occ_value h3, occ_value h4]
    cases s.1 <;> cases LTL.Tableau.value f s.2.1 <;> cases LTL.Tableau.value g s.2.2 <;>
      cases t.1 <;> simp

/-- until nodes with positions from `d` on -/
private def unt (d : ℕ) (L : PL) : PL :=
  ((L.zipIdx d).filter fun x => decide (x.1.1 = 5)).map fun x => (x.2, (x.2 + 1) + x.1.2)

private theorem unt_append (d : ℕ) (L M : PL) : unt d (L ++ M) = unt d L ++ unt
    (d + L.length) M := by
  simp [unt, List.zipIdx_append]

private theorem unt_cons (d : ℕ) (x : ℕ × ℕ) (L : PL) : unt d (x :: L) =
    if x.1 = 5 then (d, (d + 1) + x.2) :: unt (d + 1) L else unt (d + 1) L := by
  unfold unt
  rw [List.zipIdx_cons]
  by_cases h : x.1 = 5 <;> simp [h]

private theorem ofFn_addCases {X : Type} {a b : ℕ} (f : Fin a → X) (g : Fin b → X) :
    List.ofFn (fun i : Fin (a + b) => Fin.addCases (motive := fun _ => X) f g i) =
      List.ofFn f ++ List.ofFn g := by
  rw [List.ofFn_add]
  congr 1
  · congr 1; funext i; exact Fin.addCases_left i
  · congr 1; funext i; exact Fin.addCases_right i

private theorem obl_eq (w : List Bool) : ∀ (f : Formula (Fin k ⊕ ℕ)) (d : ℕ) (t : State f),
    Occ w d (vec f t) →
    List.ofFn (fun i => LTL.Tableau.obligation f i t) =
      (unt d (ops f)).map fun x => !w.getD x.1 false || w.getD x.2 false := by
  intro f
  induction f with
  | atom a => intro d t h; simp [ops, unt, LTL.Tableau.obligationCount]
  | top => intro d t h; simp [ops, unt, LTL.Tableau.obligationCount]
  | not f ih =>
    intro d t h
    rw [ops, unt_cons, ite_eq_right (by decide), ← ih _ t.2 (occ_cons h).2]
    rfl
  | next f ih =>
    intro d t h
    rw [ops, unt_cons, ite_eq_right (by decide), ← ih _ t.2 (occ_cons h).2]
    rfl
  | and f g ihf ihg =>
    intro d t h
    obtain ⟨h1, h2⟩ := occ_append (occ_cons h).2
    rw [length_vec] at h2
    rw [ops, unt_cons, ite_eq_right (by simp), unt_append, List.map_append, ← ihf _ t.2.1 h1,
      ← ihg _ t.2.2 h2]
    exact ofFn_addCases _ _
  | «until» f g ihf ihg =>
    intro d t h
    obtain ⟨h0, h'⟩ := occ_cons h
    obtain ⟨h1, h2⟩ := occ_append h'
    rw [length_vec] at h2
    rw [ops, unt_cons, ite_eq_left rfl, unt_append, List.map_cons, List.map_append,
      ← ihf _ t.2.1 h1,
      ← ihg _ t.2.2 h2, h0, occ_value h2, ← ofFn_addCases]
    exact List.ofFn_succ

private theorem occ_self (l : List Bool) : Occ l 0 l := fun j _ => by rw [Nat.zero_add]

private theorem untils_eq (L : PL) : untils L = unt 0 L := rfl

private theorem length_untils (f : Formula (Fin k ⊕ ℕ)) (t : State f) :
    (untils (ops f)).length = LTL.Tableau.obligationCount f := by
  have := congrArg List.length (obl_eq _ f 0 t (occ_self _))
  simpa [untils_eq] using this.symm

private theorem adv_eq (f : Formula (Fin k ⊕ ℕ)) (i : Fin (LTL.Tableau.obligationCount f + 1))
    (t : State f) : adv (untils (ops f)) i.val (vec f t) = (LTL.Tableau.advance f i t).val := by
  have hl := length_untils f t
  unfold adv LTL.Tableau.advance
  by_cases h : i.val < LTL.Tableau.obligationCount f
  · rw [ite_eq_left (by omega), dite_eq_left h]
    have h1 := obl_eq _ f 0 t (occ_self _)
    have h2 : LTL.Tableau.obligation f ⟨i.val, h⟩ t =
        (List.ofFn (fun i => LTL.Tableau.obligation f i t))[i.val]'(by simpa using h) := by simp
    have h3 : i.val < (untils (ops f)).length := by omega
    have h4 : LTL.Tableau.obligation f ⟨i.val, h⟩ t =
        (!(vec f t).getD ((untils (ops f)).getD i.val (0, 0)).1 false ||
          (vec f t).getD ((untils (ops f)).getD i.val (0, 0)).2 false) := by
      rw [h2]
      simp only [h1, List.getElem_map, ← untils_eq]
      rw [List.getD_eq_getElem _ _ h3]
    rw [h4]
    split <;> rfl
  · rw [ite_eq_right (by omega), dite_eq_right h]

/-! ### Pairs and closure -/

private theorem hasP_iff (l : PL) (a b : ℕ) : hasP l a b = true ↔ (a, b) ∈ l := by
  simp only [hasP, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨x, hx, rfl, rfl⟩; exact hx
  · intro h; exact ⟨_, h, rfl, rfl⟩

private theorem mem_prs (I J : List ℕ) (x : ℕ × ℕ) : x ∈ prs I J ↔ x.1 ∈ I ∧ x.2 ∈ J := by
  simp only [prs, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨ha, hb⟩
  · intro h; exact ⟨_, h.1, _, h.2, rfl⟩

private theorem length_prs (I J : List ℕ) : (prs I J).length = I.length * J.length := by
  simp [prs, List.length_flatMap]

private theorem mem_wStep (I : List ℕ) (T : PL) (z : ℕ) (x : ℕ × ℕ) : x ∈ wStep I T z ↔
    (x.1 ∈ I ∧ x.2 ∈ I) ∧ (x ∈ T ∨ ((x.1, z) ∈ T ∧ (z, x.2) ∈ T)) := by
  simp only [wStep, List.mem_filter, mem_prs, Bool.or_eq_true, Bool.and_eq_true, hasP_iff]

private theorem clos_fold (I : List ℕ) (G : PL) (hG : ∀ x ∈ G, x.1 ∈ I ∧ x.2 ∈ I) (l : List ℕ) :
    (∀ x ∈ l.foldl (wStep I) G, (x.1 ∈ I ∧ x.2 ∈ I) ∧ TransGen (fun a b => (a, b) ∈ G) x.1 x.2) ∧
    (∀ x ∈ G, x ∈ l.foldl (wStep I) G) ∧
    ∀ z ∈ l, ∀ x y, (x, z) ∈ l.foldl (wStep I) G → (z, y) ∈ l.foldl (wStep I) G →
      (x, y) ∈ l.foldl (wStep I) G := by
  induction l using List.reverseRecOn with
  | nil => exact ⟨fun x hx => ⟨hG x hx, .single hx⟩, fun _ h => h, by simp⟩
  | append_singleton l u ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    generalize l.foldl (wStep I) G = T at *
    refine ⟨fun x hx => ?_, fun x hx => ?_, fun z hz x y hx hy => ?_⟩
    · obtain ⟨hI, h | ⟨h, h'⟩⟩ := (mem_wStep ..).1 hx
      · exact ⟨hI, (h1 x h).2⟩
      · exact ⟨hI, (h1 _ h).2.trans (h1 _ h').2⟩
    · exact (mem_wStep ..).2 ⟨hG x hx, .inl (h2 x hx)⟩
    · obtain ⟨hI, hx⟩ := (mem_wStep ..).1 hx
      obtain ⟨hI', hy⟩ := (mem_wStep ..).1 hy
      refine (mem_wStep ..).2 ⟨⟨hI.1, hI'.2⟩, ?_⟩
      simp only at hx hy ⊢
      rcases List.mem_append.1 hz with hz | hz
      · rcases hx with hx | ⟨hx, hx'⟩ <;> rcases hy with hy | ⟨hy, hy'⟩
        · exact .inl (h3 z hz _ _ hx hy)
        · exact .inr ⟨h3 z hz _ _ hx hy, hy'⟩
        · exact .inr ⟨hx, h3 z hz _ _ hx' hy⟩
        · exact .inr ⟨hx, hy'⟩
      · rw [List.mem_singleton] at hz
        subst hz
        rcases hx with hx | ⟨hx, -⟩ <;> rcases hy with hy | ⟨-, hy⟩ <;> exact .inr ⟨hx, hy⟩

private theorem clos_iff (I : List ℕ) (G : PL) (hG : ∀ x ∈ G, x.1 ∈ I ∧ x.2 ∈ I) (x y : ℕ) :
    (x, y) ∈ I.foldl (wStep I) G ↔ TransGen (fun a b => (a, b) ∈ G) x y := by
  obtain ⟨h1, h2, h3⟩ := clos_fold I G hG I
  refine ⟨fun h => (h1 _ h).2, fun h => ?_⟩
  induction h with
  | single h => exact h2 _ h
  | tail _ h ih => exact h3 _ (hG _ h).1 _ _ ih (h2 _ h)

private theorem length_wfold (I : List ℕ) (G : PL) (hG : G.length ≤ I.length * I.length)
    (l : List ℕ) :
    (l.foldl (wStep I) G).length ≤ I.length * I.length := by
  induction l using List.reverseRecOn with
  | nil => exact hG
  | append_singleton l u ih =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact (List.length_filter_le _ _).trans (length_prs I I).le

private theorem clos_eq (p : List Bool) (m : ℕ) (G : PL)
    (hG : ∀ x ∈ G, x.1 ∈ List.range m ∧ x.2 ∈ List.range m) (hl : G.length ≤ m * m)
    (hp : m * m * (2 * (3 * m + 1) + 1) < p.length) :
    clos p (List.range m) G = (List.range m).foldl (wStep (List.range m)) G := by
  refine Raw.cfold_eq _ _ _ _ fun l₁ l₂ _ => lt_of_le_of_lt ?_ hp
  have h1 := (clos_fold (List.range m) G hG l₁).1
  have h2 := length_wfold (List.range m) G (by simpa using hl) l₁
  refine (enc_list _ (3 * m + 1) fun x hx => ?_).trans (Nat.mul_le_mul_right _ (by simpa using h2))
  obtain ⟨a, b⟩ := x
  have h3 := (h1 _ hx).1
  simp only [List.mem_range] at h3
  have := enc_nat a
  have := enc_nat b
  rw [enc_pair]; omega

/-! ### Vectors and nodes -/

private theorem vecs_fold (L : PL) (v : List Bool) :
    v ∈ L.foldl (fun (c : List (List Bool)) _ =>
      c.map (fun v => false :: v) ++ c.map (fun v => true :: v)) [[]] ↔ v.length = L.length := by
  induction L using List.reverseRecOn generalizing v with
  | nil => simp
  | append_singleton L x ih =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    simp only [List.mem_append, List.mem_map, ih, List.length_append, List.length_singleton]
    cases v with
    | nil => simp
    | cons b v => cases b <;> simp

private theorem vecs_length (L : PL) : (L.foldl (fun (c : List (List Bool)) _ =>
      c.map (fun v => false :: v) ++ c.map (fun v => true :: v)) [[]]).length = 2 ^ L.length := by
  induction L using List.reverseRecOn with
  | nil => simp
  | append_singleton L x ih =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    simp only [List.length_append, List.length_map, ih, List.length_singleton]
    ring

private theorem vecs_eq (p : List Bool) (L : PL)
    (hp : 2 ^ L.length * (2 * (3 * L.length) + 1) < p.length) :
    vecs p L = L.foldl (fun (c : List (List Bool)) _ =>
      c.map (fun v => false :: v) ++ c.map (fun v => true :: v)) [[]] := by
  refine Raw.cfold_eq _ _ _ _ fun l₁ l₂ e => lt_of_le_of_lt ?_ hp
  have hl : l₁.length ≤ L.length := by rw [e]; simp
  refine (enc_list _ (3 * L.length) fun v hv => ?_).trans (Nat.mul_le_mul_right _ ?_)
  · have := enc_bits v
    rw [vecs_fold] at hv
    omega
  · rw [vecs_length]; exact Nat.pow_le_pow_right (by norm_num) hl

private theorem mem_vecs (p : List Bool) (L : PL)
    (hp : 2 ^ L.length * (2 * (3 * L.length) + 1) < p.length) (v : List Bool) :
    v ∈ vecs p L ↔ v.length = L.length := by rw [vecs_eq p L hp, vecs_fold]

private theorem length_nodes (p : List Bool) (L : PL)
    (hp : 2 ^ L.length * (2 * (3 * L.length) + 1) < p.length) :
    (nodes p (List.range n) L).length = n * (2 ^ L.length * ((untils L).length + 1)) := by
  simp [nodes, List.length_flatMap, vecs_eq p L hp, vecs_length]

/-- the node of a product state -/
private def nd {f : Formula (Fin k ⊕ ℕ)}
    (x : Fin n × (State f × Fin (LTL.Tableau.obligationCount f + 1))) : Nd :=
  (x.1.val, vec f x.2.1, x.2.2.val)

private theorem nd_inj {f : Formula (Fin k ⊕ ℕ)} : Function.Injective (nd (n := n) (f := f)) := by
  rintro ⟨a, s, c⟩ ⟨b, t, d⟩ h
  simp only [nd, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  rw [Fin.ext h1, vec_inj f _ _ h2, Fin.ext h3]

private theorem mem_nodes (p : List Bool) (f : Formula (Fin k ⊕ ℕ))
    (hp : 2 ^ (ops f).length * (2 * (3 * (ops f).length) + 1) < p.length) (a : Nd) :
    a ∈ nodes p (List.range n) (ops f) ↔
      ∃ x : Fin n × (State f × Fin (LTL.Tableau.obligationCount f + 1)), nd x = a := by
  simp only [nodes, List.mem_flatMap, List.mem_map, List.mem_range, mem_vecs p _ hp]
  constructor
  · rintro ⟨s, hs, v, hv, c, hc, rfl⟩
    obtain ⟨t, rfl⟩ := vec_surj f v hv
    rw [List.length_cons, length_untils f t] at hc
    exact ⟨(⟨s, hs⟩, t, ⟨c, hc⟩), rfl⟩
  · rintro ⟨⟨s, t, c⟩, rfl⟩
    refine ⟨s, s.2, vec f t, length_vec f t, c, ?_, rfl⟩
    rw [List.length_cons, length_untils f t]; exact c.2

private theorem mem_zipIdx {X : Type} (N : List X) (a : X × ℕ) :
    a ∈ N.zipIdx ↔ N[a.2]? = some a.1 := by
  obtain ⟨a, i⟩ := a
  rw [List.mem_zipIdx_iff_getElem?]

/-- **The lasso test is correct.** -/
private theorem lasso_iff (M : Model n k) (p : List Bool) (E V : PL) (v : Fin n → Fin k ⊕ ℕ → Bool)
    (f : Formula (Fin k ⊕ ℕ)) (s : Fin n)
    (hE : ∀ a b : Fin n, (a.val, b.val) ∈ E ↔ M.transition a b = true)
    (hV : ∀ (a : Fin n) x, (a.val, atm x) ∈ V ↔ v a x = true)
    (hp1 : 2 ^ (ops f).length * (2 * (3 * (ops f).length) + 1) < p.length)
    (hp2 : ∀ m, m = n * (2 ^ (ops f).length * ((untils (ops f)).length + 1)) →
      m * m * (2 * (3 * m + 1) + 1) < p.length) :
    lasso p (List.range n) E V (ops f) s.val = existsB M.lts v f s := by
  classical
  have hsem : existsB M.lts v f s = true ↔ (LTL.ModelChecking.product M.lts {s}
      (LTL.Tableau.buchi (fun t a => v t a = true) f)).HasLasso := by
    rw [existsB_iff_run, ← Automata.NA.Buchi.language_nonempty_iff_hasLasso]
    constructor
    · rintro ⟨run, h0, h1, h2⟩
      exact ⟨⟨run⟩, (LTL.ModelChecking.mem_product_iff _ _ _ _).2
        ⟨(LTL.ModelChecking.isRun_iff _ _ _).2 ⟨h0, h1⟩, (LTL.Tableau.mem_buchi_iff _ _ _).2 h2⟩⟩
    · rintro ⟨w, hw⟩
      obtain ⟨h1, h2⟩ := (LTL.ModelChecking.mem_product_iff _ _ _ _).1 hw
      obtain ⟨h0, h1⟩ := (LTL.ModelChecking.isRun_iff _ _ _).1 h1
      exact ⟨w.get, h0, h1, (LTL.Tableau.mem_buchi_iff _ _ _).1 h2⟩
  rw [Bool.eq_iff_iff, hsem, Automata.NA.Buchi.hasLasso_iff_reachable]
  set A := LTL.ModelChecking.product M.lts {s}
      (LTL.Tableau.buchi (fun t a => v t a = true) f) with hA
  set N := nodes p (List.range n) (ops f) with hN
  have hNm := mem_nodes (n := n) p f hp1
  rw [← hN] at hNm
  have hNl : N.length = n * (2 ^ (ops f).length * ((untils (ops f)).length + 1)) :=
    length_nodes p _ hp1
  -- edges
  have hedge : ∀ x y, edge E V (ops f) (nd x) (nd y) = true ↔ A.Step x y := by
    rintro ⟨a, t, c⟩ ⟨b, t', c'⟩
    have h1 : hasP E a.val b.val = true ↔ ∃ action, M.lts.Tr a action b := by
      rw [hasP_iff, hE]; exact ⟨fun h => ⟨(), h⟩, fun ⟨_, h⟩ => h⟩
    have h2 : loc V a.val (ops f) (vec f t) (vec f t') = true ↔
        LTL.Tableau.step (fun t a => v t a = true) f t a t' := by
      exact loc_iff V a.val (fun t a => v t a = true) a (fun x => by rw [hasP_iff, hV])
        (vec f t) (vec f t') f 0 t t' (occ_self _) (occ_self _)
    have h3 : c'.val = adv (untils (ops f)) c.val (vec f t') ↔
        c' = LTL.Tableau.advance f c t' := by rw [adv_eq]; exact Fin.val_inj
    simp only [edge, nd, Bool.and_eq_true, h1, h2, decide_eq_true_eq, h3]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨a, rfl, h1, (LTL.Tableau.buchi_tr_iff _ _ _ _ _).2 ⟨h2, h3⟩⟩
    · rintro ⟨x, rfl, h1, h4⟩
      obtain ⟨h2, h3⟩ := (LTL.Tableau.buchi_tr_iff _ _ _ _ _).1 h4
      exact ⟨⟨h1, h2⟩, h3⟩
  -- graph
  set G := graph E V (ops f) N with hG
  have hGm : ∀ i j, (i, j) ∈ G ↔ ∃ a b, N[i]? = some a ∧ N[j]? = some b ∧
      edge E V (ops f) a b = true := by
    intro i j
    simp only [hG, graph, List.mem_flatMap, List.mem_map, List.mem_filter, mem_zipIdx]
    constructor
    · rintro ⟨⟨a, i'⟩, ha, ⟨b, j'⟩, ⟨hb, he⟩, h⟩
      cases h
      exact ⟨a, b, ha, hb, he⟩
    · rintro ⟨a, b, ha, hb, he⟩
      exact ⟨(a, i), ha, (b, j), ⟨hb, he⟩, rfl⟩
  have hGI : ∀ x ∈ G, x.1 ∈ List.range N.length ∧ x.2 ∈ List.range N.length := by
    rintro ⟨i, j⟩ hx
    obtain ⟨a, b, ha, hb, -⟩ := (hGm i j).1 hx
    exact ⟨List.mem_range.2 (List.getElem?_eq_some_iff.1 ha).1,
      List.mem_range.2 (List.getElem?_eq_some_iff.1 hb).1⟩
  have hGl : G.length ≤ N.length * N.length := by
    rw [hG, graph, List.length_flatMap]
    refine (List.sum_le_length_nsmul _ N.length ?_).trans (by simp)
    intro x hx
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx
    rw [List.length_map]
    exact (List.length_filter_le _ _).trans (by simp)
  have hT : ∀ i j, hasP (clos p (List.range N.length) G) i j = true ↔
      TransGen (fun a b => (a, b) ∈ G) i j := by
    intro i j
    rw [clos_eq p N.length G hGI hGl (hp2 _ hNl), hasP_iff, clos_iff _ _ hGI]
  have hto : ∀ i j, TransGen (fun a b => (a, b) ∈ G) i j → ∀ x y, N[i]? = some (nd x) →
      N[j]? = some (nd y) → TransGen A.Step x y := by
    intro i j h
    induction h with
    | single h =>
      intro x y hx hy
      obtain ⟨a, b, ha, hb, he⟩ := (hGm _ _).1 h
      rw [hx] at ha; rw [hy] at hb
      cases ha; cases hb
      exact .single ((hedge _ _).1 he)
    | tail _ h ih =>
      intro x y hx hy
      obtain ⟨a, b, ha, hb, he⟩ := (hGm _ _).1 h
      obtain ⟨z, rfl⟩ := (hNm a).1 (List.mem_of_getElem? ha)
      rw [hy] at hb
      cases hb
      exact (ih x z hx ha).tail ((hedge _ _).1 he)
  have hfrom : ∀ x y, TransGen A.Step x y → ∀ i j, N[i]? = some (nd x) →
      N[j]? = some (nd y) → TransGen (fun a b => (a, b) ∈ G) i j := by
    intro x y h
    induction h with
    | single h =>
      intro i j hi hj
      exact .single ((hGm _ _).2 ⟨_, _, hi, hj, (hedge _ _).2 h⟩)
    | tail _ h ih =>
      rename_i z y _
      intro i j hi hj
      obtain ⟨l, hl⟩ := List.mem_iff_getElem?.1 ((hNm (nd z)).2 ⟨z, rfl⟩)
      exact (ih i l hi hl).tail ((hGm _ _).2 ⟨_, _, hl, hj, (hedge _ _).2 h⟩)
  simp only [lasso, lassoT, List.any_eq_true, Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_eq, mem_zipIdx, hT, ← hN, ← hG]
  constructor
  · rintro ⟨⟨a, i⟩, ha, ⟨⟨h1, h2⟩, h3⟩, ⟨b, j⟩, hb, ⟨h4, h5⟩, h6⟩
    obtain ⟨x, rfl⟩ := (hNm a).1 (List.mem_of_getElem? ha)
    obtain ⟨y, rfl⟩ := (hNm b).1 (List.mem_of_getElem? hb)
    simp only at ha hb h5 h6
    refine ⟨x, ⟨Fin.ext h1, ?_, Fin.ext h3⟩, y, ?_, ?_, hto _ _ h6 _ _ hb hb⟩
    · change LTL.Tableau.value f x.2.1 = true
      rw [← value_vec]; exact h2
    · exact h4.trans (length_untils f y.2.1)
    · rcases h5 with rfl | h5
      · rw [ha] at hb
        have := nd_inj (Option.some.inj hb)
        subst this
        exact .refl
      · exact (hto _ _ h5 _ _ ha hb).to_reflTransGen
  · rintro ⟨x, ⟨h1, h2, h3⟩, y, h4, h5, h6⟩
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 ((hNm (nd y)).2 ⟨y, rfl⟩)
    have h2' : (vec f x.2.1).getD 0 false = true := by rw [value_vec]; exact h2
    have h4' : (nd y).2.2 = (untils (ops f)).length := by
      rw [length_untils f y.2.1]; exact h4
    rcases reflTransGen_iff_eq_or_transGen.1 h5 with rfl | h5
    · exact ⟨(nd y, j), hj, ⟨⟨congrArg Fin.val h1, h2'⟩, congrArg Fin.val h3⟩, (nd y, j), hj,
        ⟨h4', .inl rfl⟩, hfrom _ _ h6 _ _ hj hj⟩
    · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 ((hNm (nd x)).2 ⟨x, rfl⟩)
      exact ⟨(nd x, i), hi, ⟨⟨congrArg Fin.val h1, h2'⟩, congrArg Fin.val h3⟩, (nd y, j), hj,
        ⟨h4', .inr (hfrom _ _ h5 _ _ hi hj)⟩, hfrom _ _ h6 _ _ hj hj⟩

end Alg

end

/-! ### Parsing and compiling formulas -/

section

open MetaMathlibExt ComplexityTheory BitstringEncoding Computability CTLStar
open Cslib.Complexity.PolynomialEncoding
open Cslib.LTL (Formula)

namespace Alg

/-! ### Tokens -/

private theorem tok_code (m : ℕ) (c : ℕ) (out : List ℕ) :
    (codeNat m).foldl tokStep (c, out) = (0, out ++ [c + m]) := by
  induction m generalizing c with
  | zero => simp [codeNat, tokStep]
  | succ m ih =>
    have : codeNat (m + 1) = true :: codeNat m := by simp [codeNat, List.replicate_succ]
    rw [this, List.foldl_cons]
    simp only [tokStep, ite_true]
    rw [ih, show c + 1 + m = c + (m + 1) by omega]

private theorem tok_codes (T : List ℕ) (out : List ℕ) :
    (T.flatMap codeNat).foldl tokStep (0, out) = (0, out ++ T) := by
  induction T generalizing out with
  | nil => simp
  | cons m T ih => rw [List.flatMap_cons, List.foldl_append, tok_code, ih]; simp

private theorem tok_grow (w : List Bool) (c : ℕ) (out : List ℕ) :
    ∃ R, (w.foldl tokStep (c, out)).2 = out ++ R := by
  induction w generalizing c out with
  | nil => exact ⟨[], by simp⟩
  | cons b w ih =>
    cases b with
    | false =>
      obtain ⟨R, h⟩ := ih 0 (out ++ [c])
      exact ⟨c :: R, by simpa [tokStep] using h⟩
    | true =>
      obtain ⟨R, h⟩ := ih (c + 1) out
      exact ⟨R, by simpa [tokStep] using h⟩

private theorem tok_inv (w : List Bool) : (w.foldl tokStep (0, [])).1 ≤ w.length ∧
    (w.foldl tokStep (0, [])).2.length ≤ w.length ∧
    ∀ a ∈ (w.foldl tokStep (0, [])).2, a ≤ w.length := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w b ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    generalize w.foldl tokStep (0, []) = c at *
    cases b with
    | false =>
      simp only [tokStep, Bool.false_eq_true, ite_false, List.length_append, List.length_singleton,
        List.mem_append, List.mem_singleton]
      refine ⟨by omega, by omega, ?_⟩
      rintro a (ha | rfl)
      · have := h3 a ha; omega
      · omega
    | true =>
      simp only [tokStep, ite_true, List.length_append, List.length_singleton]
      exact ⟨by omega, by omega, fun a ha => by have := h3 a ha; omega⟩

private theorem toks_eq (p w : List Bool) (hp : 5 * (w.length + 1) ^ 2 < p.length) :
    toks p w = (w.foldl tokStep (0, [])).2 := by
  unfold toks
  rw [Raw.cfold_eq]
  intro l₁ l₂ e
  refine lt_of_le_of_lt ?_ hp
  have hl : l₁.length ≤ w.length := by rw [e]; simp
  obtain ⟨h1, h2, h3⟩ := tok_inv l₁
  generalize l₁.foldl tokStep (0, []) = c at *
  obtain ⟨a, T⟩ := c
  rw [enc_pair]
  have i1 := enc_nat a
  have i2 := enc_list T w.length fun a ha => (enc_nat a).trans ((h3 a ha).trans hl)
  have i3 : T.length * (2 * w.length + 1) ≤ w.length * (2 * w.length + 1) :=
    Nat.mul_le_mul_right _ (h2.trans hl)
  simp only at h1
  nlinarith

private theorem toks_codes (p : List Bool) (T : List ℕ)
    (hp : 5 * ((T.flatMap codeNat).length + 1) ^ 2 < p.length) :
    toks p (T.flatMap codeNat) = T := by
  rw [toks_eq p _ hp, tok_codes]; simp

private theorem toks_head (p : List Bool) (m : ℕ) (w : List Bool)
    (hp : 5 * ((codeNat m ++ w).length + 1) ^ 2 < p.length) :
    (toks p (codeNat m ++ w)).getD 0 0 = m := by
  rw [toks_eq p _ hp, List.foldl_append, tok_code]
  obtain ⟨R, h⟩ := tok_grow w 0 ([] ++ [0 + m])
  rw [h]; simp

/-! ### Formula tokens -/

variable {k n : ℕ}

mutual
/-- tokens of a state formula -/
private def tS : StateFormula (Fin k) → List ℕ
  | .atom a => [0, a.val]
  | .top => [1]
  | .not φ => 2 :: tS φ
  | .and φ ψ => 3 :: (tS φ ++ tS ψ)
  | .exists π => 4 :: tP π
  | .forall π => 5 :: tP π

/-- tokens of a path formula -/
private def tP : PathFormula (Fin k) → List ℕ
  | .state φ => 0 :: tS φ
  | .not π => 1 :: tP π
  | .and π ρ => 2 :: (tP π ++ tP ρ)
  | .next π => 3 :: tP π
  | .until π ρ => 4 :: (tP π ++ tP ρ)
end

/-- tokens of a linear formula -/
private def tL : Formula (Fin k ⊕ ℕ) → List ℕ
  | .atom a => [0, atm a]
  | .top => [1]
  | .not f => 2 :: tL f
  | .and f g => 3 :: (tL f ++ tL g)
  | .next f => 4 :: tL f
  | .until f g => 5 :: (tL f ++ tL g)

mutual
private theorem code_tS : ∀ φ : StateFormula (Fin k), codeState φ = (tS φ).flatMap codeNat
  | .atom a => by simp [codeState, tS]
  | .top => by simp [codeState, tS]
  | .not φ => by simp [codeState, tS, code_tS φ]
  | .and φ ψ => by simp [codeState, tS, code_tS φ, code_tS ψ]
  | .exists π => by simp [codeState, tS, code_tP π]
  | .forall π => by simp [codeState, tS, code_tP π]

private theorem code_tP : ∀ π : PathFormula (Fin k), codePath π = (tP π).flatMap codeNat
  | .state φ => by simp [codePath, tP, code_tS φ]
  | .not π => by simp [codePath, tP, code_tP π]
  | .and π ρ => by simp [codePath, tP, code_tP π, code_tP ρ]
  | .next π => by simp [codePath, tP, code_tP π]
  | .until π ρ => by simp [codePath, tP, code_tP π, code_tP ρ]
end

private theorem code_tL : ∀ f : Formula (Fin k ⊕ ℕ), codeLTL f = (tL f).flatMap codeNat
  | .atom (.inl a) => by simp [codeLTL, tL, atm, two_mul]
  | .atom (.inr i) => by simp [codeLTL, tL, atm, two_mul]
  | .top => by simp [codeLTL, tL]
  | .not f => by simp [codeLTL, tL, code_tL f]
  | .and f g => by simp [codeLTL, tL, code_tL f, code_tL g]
  | .next f => by simp [codeLTL, tL, code_tL f]
  | .until f g => by simp [codeLTL, tL, code_tL f, code_tL g]

mutual
/-- symbols of a state formula in reverse prefix order -/
private def rS : StateFormula (Fin k) → PL
  | .atom a => [(0, a.val + a.val)]
  | .top => [(1, 0)]
  | .not φ => rS φ ++ [(2, 0)]
  | .and φ ψ => rS ψ ++ (rS φ ++ [(3, 0)])
  | .exists π => rP π ++ [(6, 0)]
  | .forall π => rP π ++ [(7, 0)]

/-- symbols of a path formula in reverse prefix order -/
private def rP : PathFormula (Fin k) → PL
  | .state φ => rS φ
  | .not π => rP π ++ [(2, 0)]
  | .and π ρ => rP ρ ++ (rP π ++ [(3, 0)])
  | .next π => rP π ++ [(4, 0)]
  | .until π ρ => rP ρ ++ (rP π ++ [(5, 0)])
end

/-- symbols of a linear formula in reverse prefix order -/
private def rL : Formula (Fin k ⊕ ℕ) → PL
  | .atom a => [(0, atm a)]
  | .top => [(1, 0)]
  | .not f => rL f ++ [(2, 0)]
  | .and f g => rL g ++ (rL f ++ [(3, 0)])
  | .next f => rL f ++ [(4, 0)]
  | .until f g => rL g ++ (rL f ++ [(5, 0)])

mutual
/-- symbols of a state formula in postfix order -/
private def oS : StateFormula (Fin k) → PL
  | .atom a => [(0, a.val + a.val)]
  | .top => [(1, 0)]
  | .not φ => oS φ ++ [(2, 0)]
  | .and φ ψ => (oS φ ++ oS ψ) ++ [(3, 0)]
  | .exists π => oP π ++ [(6, 0)]
  | .forall π => oP π ++ [(7, 0)]

/-- symbols of a path formula in postfix order -/
private def oP : PathFormula (Fin k) → PL
  | .state φ => oS φ
  | .not π => oP π ++ [(2, 0)]
  | .and π ρ => (oP π ++ oP ρ) ++ [(3, 0)]
  | .next π => oP π ++ [(4, 0)]
  | .until π ρ => (oP π ++ oP ρ) ++ [(5, 0)]
end

/-- symbols of a linear formula in postfix order -/
private def oL : Formula (Fin k ⊕ ℕ) → PL
  | .atom a => [(0, atm a)]
  | .top => [(1, 0)]
  | .not f => oL f ++ [(2, 0)]
  | .and f g => (oL f ++ oL g) ++ [(3, 0)]
  | .next f => oL f ++ [(4, 0)]
  | .until f g => (oL f ++ oL g) ++ [(5, 0)]

mutual
private theorem s_S : ∀ (φ : StateFormula (Fin k)) (E : List ℕ) (out : PL),
    (tS φ).foldl sStep (0 :: E, out) = (E, rS φ ++ out)
  | .atom a, E, out => by simp [tS, rS, sStep, sTab]
  | .top, E, out => by simp [tS, rS, sStep, sTab]
  | .not φ, E, out => by
    have := s_S φ E ((2, 0) :: out)
    simpa [tS, rS, sStep, sTab] using this
  | .and φ ψ, E, out => by
    have h1 := s_S φ (0 :: E) ((3, 0) :: out)
    have h2 := s_S ψ E (rS φ ++ (3, 0) :: out)
    simp [tS, rS, sStep, sTab, List.foldl_append, h1, h2]
  | .exists π, E, out => by
    have := s_P π E ((6, 0) :: out)
    simpa [tS, rS, sStep, sTab] using this
  | .forall π, E, out => by
    have := s_P π E ((7, 0) :: out)
    simpa [tS, rS, sStep, sTab] using this

private theorem s_P : ∀ (π : PathFormula (Fin k)) (E : List ℕ) (out : PL),
    (tP π).foldl sStep (1 :: E, out) = (E, rP π ++ out)
  | .state φ, E, out => by
    have := s_S φ E out
    simpa [tP, rP, sStep, sTab] using this
  | .not π, E, out => by
    have := s_P π E ((2, 0) :: out)
    simpa [tP, rP, sStep, sTab] using this
  | .next π, E, out => by
    have := s_P π E ((4, 0) :: out)
    simpa [tP, rP, sStep, sTab] using this
  | .and π ρ, E, out => by
    have h1 := s_P π (1 :: E) ((3, 0) :: out)
    have h2 := s_P ρ E (rP π ++ (3, 0) :: out)
    simp [tP, rP, sStep, sTab, List.foldl_append, h1, h2]
  | .until π ρ, E, out => by
    have h1 := s_P π (1 :: E) ((5, 0) :: out)
    have h2 := s_P ρ E (rP π ++ (5, 0) :: out)
    simp [tP, rP, sStep, sTab, List.foldl_append, h1, h2]
end

private theorem s_L : ∀ (f : Formula (Fin k ⊕ ℕ)) (E : List ℕ) (out : PL),
    (tL f).foldl sStep (3 :: E, out) = (E, rL f ++ out)
  | .atom a, E, out => by simp [tL, rL, sStep, sTab]
  | .top, E, out => by simp [tL, rL, sStep, sTab]
  | .not f, E, out => by
    have := s_L f E ((2, 0) :: out)
    simpa [tL, rL, sStep, sTab] using this
  | .next f, E, out => by
    have := s_L f E ((4, 0) :: out)
    simpa [tL, rL, sStep, sTab] using this
  | .and f g, E, out => by
    have h1 := s_L f (3 :: E) ((3, 0) :: out)
    have h2 := s_L g E (rL f ++ (3, 0) :: out)
    simp [tL, rL, sStep, sTab, List.foldl_append, h1, h2]
  | .until f g, E, out => by
    have h1 := s_L f (3 :: E) ((5, 0) :: out)
    have h2 := s_L g E (rL f ++ (5, 0) :: out)
    simp [tL, rL, sStep, sTab, List.foldl_append, h1, h2]

mutual
private theorem a_S : ∀ (φ : StateFormula (Fin k)) (st : List PL),
    (rS φ).foldl aStep st = oS φ :: st
  | .atom a, st => by simp [rS, oS, aStep]
  | .top, st => by simp [rS, oS, aStep]
  | .not φ, st => by simp [rS, oS, aStep, a_S φ st]
  | .and φ ψ, st => by simp [rS, oS, aStep, a_S ψ st, a_S φ]
  | .exists π, st => by simp [rS, oS, aStep, a_P π st]
  | .forall π, st => by simp [rS, oS, aStep, a_P π st]

private theorem a_P : ∀ (π : PathFormula (Fin k)) (st : List PL),
    (rP π).foldl aStep st = oP π :: st
  | .state φ, st => a_S φ st
  | .not π, st => by simp [rP, oP, aStep, a_P π st]
  | .next π, st => by simp [rP, oP, aStep, a_P π st]
  | .and π ρ, st => by simp [rP, oP, aStep, a_P ρ st, a_P π]
  | .until π ρ, st => by simp [rP, oP, aStep, a_P ρ st, a_P π]
end

private theorem a_L : ∀ (f : Formula (Fin k ⊕ ℕ)) (st : List PL), (rL f).foldl aStep st = oL f :: st
  | .atom a, st => by simp [rL, oL, aStep]
  | .top, st => by simp [rL, oL, aStep]
  | .not f, st => by simp [rL, oL, aStep, a_L f st]
  | .next f, st => by simp [rL, oL, aStep, a_L f st]
  | .and f g, st => by simp [rL, oL, aStep, a_L g st, a_L f]
  | .until f g, st => by simp [rL, oL, aStep, a_L g st, a_L f]

private theorem b_L : ∀ (f : Formula (Fin k ⊕ ℕ)) (st qs : List PL),
    (oL f).foldl bStep (st, qs) = (ops f :: st, qs)
  | .atom a, st, qs => by simp [oL, ops, bStep]
  | .top, st, qs => by simp [oL, ops, bStep]
  | .not f, st, qs => by simp [oL, ops, bStep, b_L f st qs]
  | .next f, st, qs => by simp [oL, ops, bStep, b_L f st qs]
  | .and f g, st, qs => by simp [oL, ops, bStep, b_L f st qs, b_L g]
  | .until f g, st, qs => by simp [oL, ops, bStep, b_L f st qs, b_L g]

mutual
private theorem b_S (M : Model n k) : ∀ (φ : StateFormula (Fin k)) (r : Reduction n k)
    (st : List PL),
    r.rows.length = r.queries.length →
    (oS φ).foldl bStep (st, r.queries.map ops) =
      (ops (reduceState M φ r).formula :: st, (reduceState M φ r).queries.map ops) ∧
    (reduceState M φ r).rows.length = (reduceState M φ r).queries.length
  | .atom a, r, st, h => by simp [oS, ops, bStep, reduceState, atm, h]
  | .top, r, st, h => by simp [oS, ops, bStep, reduceState, h]
  | .not φ, r, st, h => by
    obtain ⟨h1, h2⟩ := b_S M φ r st h
    simp [oS, ops, bStep, reduceState, h1, h2]
  | .and φ ψ, r, st, h => by
    obtain ⟨h1, h2⟩ := b_S M φ r st h
    obtain ⟨h3, h4⟩ := b_S M ψ _ (ops (reduceState M φ r).formula :: st) h2
    simp [oS, ops, bStep, reduceState, h1, h3, h4]
  | .exists π, r, st, h => by
    obtain ⟨h1, h2⟩ := b_P M π r st h
    simp [oS, ops, bStep, reduceState, abstractPath, atm, h1, h2]
  | .forall π, r, st, h => by
    obtain ⟨h1, h2⟩ := b_P M π r st h
    simp [oS, ops, bStep, reduceState, abstractPath, atm, h1, h2]

private theorem b_P (M : Model n k) : ∀ (π : PathFormula (Fin k)) (r : Reduction n k)
    (st : List PL),
    r.rows.length = r.queries.length →
    (oP π).foldl bStep (st, r.queries.map ops) =
      (ops (reducePath M π r).formula :: st, (reducePath M π r).queries.map ops) ∧
    (reducePath M π r).rows.length = (reducePath M π r).queries.length
  | .state φ, r, st, h => by
    simpa [oP, reducePath] using b_S M φ r st h
  | .not π, r, st, h => by
    obtain ⟨h1, h2⟩ := b_P M π r st h
    simp [oP, ops, bStep, reducePath, h1, h2]
  | .next π, r, st, h => by
    obtain ⟨h1, h2⟩ := b_P M π r st h
    simp [oP, ops, bStep, reducePath, h1, h2]
  | .and π ρ, r, st, h => by
    obtain ⟨h1, h2⟩ := b_P M π r st h
    obtain ⟨h3, h4⟩ := b_P M ρ _ (ops (reducePath M π r).formula :: st) h2
    simp [oP, ops, bStep, reducePath, h1, h3, h4]
  | .until π ρ, r, st, h => by
    obtain ⟨h1, h2⟩ := b_P M π r st h
    obtain ⟨h3, h4⟩ := b_P M ρ _ (ops (reducePath M π r).formula :: st) h2
    simp [oP, ops, bStep, reducePath, h1, h3, h4]
end

/-! ### Size of the accumulators -/

/-- weight of a stack -/
private def wt : List PL → ℕ
  | [] => 0
  | l :: st => (l.length + 1) + wt st

private theorem wt_append (s t : List PL) : wt (s ++ t) = wt s + wt t := by
  induction s with
  | nil => simp [wt]
  | cons a s ih => simp [wt, ih]; omega

/-- all entries of a stack are bounded -/
private def Bd (V : ℕ) (st : List PL) : Prop := ∀ l ∈ st, ∀ x ∈ l, x.1 ≤ 7 ∧ x.2 ≤ V

private theorem enc_st (V : ℕ) (st : List PL) (h : Bd V st) :
    (bitEncode st).length ≤ wt st * (4 * V + 62) := by
  induction st with
  | nil => simp [PolyRaw.encode_nil]
  | cons l st ih =>
    have h1 := ih fun l hl => h l (by simp [hl])
    have h2 := enc_list l (15 + V) fun x hx => by
      obtain ⟨a, b⟩ := x
      have h3 := h l (by simp) _ hx
      have := enc_nat a
      have := enc_nat b
      rw [enc_pair]; simp only at h3; omega
    rw [PolyRaw.encode_cons, List.length_append, length_delimit, wt]
    nlinarith

private theorem wt_getD (st : List PL) : (st.getD 0 []).length + 1 + wt
    (st.drop 1) ≤ wt st + 1 := by
  cases st with
  | nil => simp [wt]
  | cons a st => simp [wt]

private theorem wt_getD2 (st : List PL) :
    (st.getD 0 []).length + (st.getD 1 []).length + 2 + wt (st.drop 2) ≤ wt st + 2 := by
  rcases st with _ | ⟨a, _ | ⟨b, st⟩⟩
  · simp [wt]
  · simp [wt]
  · simp [wt]; omega

private theorem Bd.getD {V : ℕ} {st : List PL} (h : Bd V st) (i : ℕ) :
    ∀ x ∈ st.getD i [], x.1 ≤ 7 ∧ x.2 ≤ V := by
  intro x hx
  by_cases hi : i < st.length
  · rw [List.getD_eq_getElem _ _ hi] at hx
    exact h _ (List.getElem_mem hi) x hx
  · rw [List.getD_eq_default _ _ (by omega)] at hx
    simp at hx

private theorem Bd.drop {V : ℕ} {st : List PL} (h : Bd V st) (i : ℕ) : Bd V (st.drop i) :=
  fun l hl => h l (List.mem_of_mem_drop hl)

private theorem Bd.cons {V : ℕ} {st : List PL} {l : PL} (h : Bd V st)
    (hl : ∀ x ∈ l, x.1 ≤ 7 ∧ x.2 ≤ V) : Bd V (l :: st) := by
  intro m hm
  rcases List.mem_cons.1 hm with rfl | hm
  · exact hl
  · exact h m hm

private theorem aStep_inv {V : ℕ} {st : List PL} {x : ℕ × ℕ} (h : Bd V st)
    (hx : x.1 ≤ 7 ∧ x.2 ≤ V) :
    Bd V (aStep st x) ∧ wt (aStep st x) ≤ wt st + 2 := by
  have h1 := wt_getD st
  have h2 := wt_getD2 st
  have g0 := h.getD 0
  have g1 := h.getD 1
  unfold aStep
  split_ifs
  · exact ⟨h.cons (by simpa using hx), by simp [wt]; omega⟩
  · refine ⟨(h.drop 2).cons fun y hy => ?_, by
      simp only [wt, List.length_append, List.length_singleton]; omega⟩
    simp only [List.mem_append, List.mem_singleton] at hy
    rcases hy with (hy | hy) | rfl
    · exact g0 y hy
    · exact g1 y hy
    · exact hx
  · refine ⟨(h.drop 2).cons fun y hy => ?_, by
      simp only [wt, List.length_append, List.length_singleton]; omega⟩
    simp only [List.mem_append, List.mem_singleton] at hy
    rcases hy with (hy | hy) | rfl
    · exact g0 y hy
    · exact g1 y hy
    · exact hx
  · refine ⟨(h.drop 1).cons fun y hy => ?_, by
      simp only [wt, List.length_append, List.length_singleton]; omega⟩
    simp only [List.mem_append, List.mem_singleton] at hy
    rcases hy with hy | rfl
    · exact g0 y hy
    · exact hx

private theorem length_le_wt (st : List PL) : st.length ≤ wt st := by
  induction st with
  | nil => simp
  | cons l st ih => simp [wt]; omega

private theorem bStep_inv {V : ℕ} {c : List PL × List PL} {x : ℕ × ℕ} (h : Bd V c.1) (h' : Bd V c.2)
    (hx : x.1 ≤ 7 ∧ x.2 ≤ V) (hV : 2 * (wt c.1 + wt c.2) + 1 ≤ V) :
    Bd V (bStep c x).1 ∧ Bd V (bStep c x).2 ∧
      wt (bStep c x).1 + wt (bStep c x).2 ≤ wt c.1 + wt c.2 + 5 := by
  have h1 := wt_getD c.1
  have h2 := wt_getD2 c.1
  have h3 := length_le_wt c.2
  have g0 := h.getD 0
  have g1 := h.getD 1
  have snoc : ∀ l : PL, (∀ x ∈ l, x.1 ≤ 7 ∧ x.2 ≤ V) → Bd V (c.2 ++ [l]) := by
    intro l hl m hm
    rcases List.mem_append.1 hm with hm | hm
    · exact h' m hm
    · rw [List.mem_singleton] at hm; subst hm; exact hl
  have bin : ∀ o ≤ 7, ∀ y ∈ (o, (c.1.getD 1 []).length) :: (c.1.getD 1 [] ++ c.1.getD 0 []),
      y.1 ≤ 7 ∧ y.2 ≤ V := by
    intro o ho y hy
    simp only [List.mem_cons, List.mem_append] at hy
    rcases hy with rfl | hy | hy
    · exact ⟨ho, by simp only; omega⟩
    · exact g1 y hy
    · exact g0 y hy
  unfold bStep
  split_ifs
  · exact ⟨h.cons (by simpa using hx), h', by simp [wt]; omega⟩
  · refine ⟨(h.drop 1).cons ?_, snoc _ g0, by
      simp only [wt, wt_append, List.length_singleton]; omega⟩
    simp only [List.mem_singleton, forall_eq]; omega
  · refine ⟨(h.drop 1).cons ?_, snoc _ ?_, by
      simp only [wt, wt_append, List.length_cons, List.length_nil]; omega⟩
    · intro y hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl <;> simp only <;> omega
    · intro y hy
      rcases List.mem_cons.1 hy with rfl | hy
      · simp
      · exact g0 y hy
  · exact ⟨(h.drop 2).cons (bin 3 (by omega)), h', by
      simp only [wt, List.length_cons, List.length_append]; omega⟩
  · exact ⟨(h.drop 2).cons (bin 5 (by omega)), h', by
      simp only [wt, List.length_cons, List.length_append]; omega⟩
  · refine ⟨(h.drop 1).cons fun y hy => ?_, h', by simp only [wt, List.length_cons]; omega⟩
    rcases List.mem_cons.1 hy with rfl | hy
    · exact hx
    · exact g0 y hy

private theorem sTab_inv (h t V : ℕ) (ht : 2 * t ≤ V) : (sTab h t).1.length ≤ 2 ∧
    (sTab h t).2.length ≤ 1 ∧
    (∀ a ∈ (sTab h t).1, a ≤ 4) ∧ ∀ x ∈ (sTab h t).2, x.1 ≤ 7 ∧ x.2 ≤ V := by
  have ite_P : ∀ (p : Prop) [Decidable p] (a b : List ℕ × PL),
      (a.1.length ≤ 2 ∧ a.2.length ≤ 1 ∧ (∀ x ∈ a.1, x ≤ 4) ∧ ∀ x ∈ a.2, x.1 ≤ 7 ∧ x.2 ≤ V) →
      (b.1.length ≤ 2 ∧ b.2.length ≤ 1 ∧ (∀ x ∈ b.1, x ≤ 4) ∧ ∀ x ∈ b.2, x.1 ≤ 7 ∧ x.2 ≤ V) →
      ((if p then a else b).1.length ≤ 2 ∧ (if p then a else b).2.length ≤ 1 ∧
        (∀ x ∈ (if p then a else b).1, x ≤ 4) ∧
        ∀ x ∈ (if p then a else b).2, x.1 ≤ 7 ∧ x.2 ≤ V) := by
    intro p _ a b ha hb
    split
    · exact ha
    · exact hb
  unfold sTab
  repeat' apply ite_P
  all_goals simp
  all_goals omega

private theorem s_inv (V srt : ℕ) (hs : srt ≤ 4) (T : List ℕ) (hT : ∀ t ∈ T, 2 * t ≤ V) :
    (T.foldl sStep ([srt], [])).1.length ≤ 1 + 2 * T.length ∧
    (T.foldl sStep ([srt], [])).2.length ≤ T.length ∧
    (∀ a ∈ (T.foldl sStep ([srt], [])).1, a ≤ 4) ∧
    ∀ x ∈ (T.foldl sStep ([srt], [])).2, x.1 ≤ 7 ∧ x.2 ≤ V := by
  induction T using List.reverseRecOn with
  | nil => simpa using hs
  | append_singleton T t ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih fun t ht => hT t (by simp [ht])
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    generalize T.foldl sStep ([srt], []) = c at *
    obtain ⟨g1, g2, g3, g4⟩ := sTab_inv (c.1.getD 0 0) t V (hT t (by simp))
    simp only [sStep, List.length_append, List.length_drop, List.length_singleton, List.mem_append]
    refine ⟨by omega, by omega, ?_, ?_⟩
    · rintro a (ha | ha)
      · exact g3 a ha
      · exact h3 a (List.mem_of_mem_drop ha)
    · rintro a (ha | ha)
      · exact g4 a ha
      · exact h4 a ha

/-- The three passes agree with the unbounded ones when the pad is long enough. -/
private theorem comp_eq (p : List Bool) (srt : ℕ) (hs : srt ≤ 4) (T : List ℕ) (Y : ℕ)
    (hY : T.length ≤ Y)
    (hT : ∀ t ∈ T, t ≤ Y) (hp : 2000 * (Y + 1) ^ 2 < p.length) (r o : PL) (st qs : List PL)
    (h1 : (T.foldl sStep ([srt], [])).2 = r) (h2 : r.foldl aStep [] = [o])
    (hlen : o.length ≤ 2 * Y)
    (h3 : o.foldl bStep ([], []) = (st, qs)) : comp p srt T = (st.getD 0 [], qs) := by
  have e1 : Raw.cfold p.length sStep T ([srt], []) = T.foldl sStep ([srt], []) := by
    refine Raw.cfold_eq _ _ _ _ fun l₁ l₂ e => lt_of_le_of_lt ?_ hp
    have hl : l₁.length ≤ Y := le_trans (by rw [e]; simp) hY
    obtain ⟨g1, g2, g3, g4⟩ := s_inv (2 * Y) srt hs l₁ fun t ht => by
      have := hT t (by rw [e]; simp [ht]); omega
    generalize l₁.foldl sStep ([srt], []) = c at *
    obtain ⟨a, b⟩ := c
    rw [enc_pair]
    have i1 := enc_list a 4 fun x hx => (enc_nat x).trans (g3 x hx)
    have i2 := enc_list b (15 + 2 * Y) fun x hx => by
      obtain ⟨u, v⟩ := x
      have := g4 _ hx
      have := enc_nat u
      have := enc_nat v
      rw [enc_pair]; simp only at *; omega
    have i3 : b.length * (2 * (15 + 2 * Y) + 1) ≤ Y * (2 * (15 + 2 * Y) + 1) :=
      Nat.mul_le_mul_right _ (g2.trans hl)
    simp only at g1
    nlinarith
  obtain ⟨g1, g2, g3, g4⟩ := s_inv (2 * Y) srt hs T fun t ht => by have := hT t ht; omega
  rw [h1] at g2 g4
  have a_inv : ∀ l₁ l₂, r = l₁ ++ l₂ → Bd (2 * Y) (l₁.foldl aStep []) ∧
      wt (l₁.foldl aStep []) ≤ 2 * l₁.length := by
    intro l₁
    induction l₁ using List.reverseRecOn with
    | nil => intro l₂ _; exact ⟨by intro l hl; simp at hl, by simp [wt]⟩
    | append_singleton l₁ x ih =>
      intro l₂ e
      obtain ⟨i1, i2⟩ := ih (x :: l₂) (by rw [e]; simp)
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      obtain ⟨j1, j2⟩ := aStep_inv i1 (g4 x (by rw [e]; simp))
      refine ⟨j1, ?_⟩
      simp only [List.length_append, List.length_singleton]; omega
  have e2 : Raw.cfold p.length aStep r [] = r.foldl aStep [] := by
    refine Raw.cfold_eq _ _ _ _ fun l₁ l₂ e => lt_of_le_of_lt ?_ hp
    have hl : l₁.length ≤ Y := le_trans (by rw [e]; simp) (g2.trans hY)
    obtain ⟨i1, i2⟩ := a_inv l₁ l₂ e
    have := enc_st _ _ i1
    have i3 : wt (l₁.foldl aStep []) * (4 * (2 * Y) + 62) ≤ 2 * Y * (4 * (2 * Y) + 62) :=
      Nat.mul_le_mul_right _ (by omega)
    nlinarith
  have ho : ∀ x ∈ o, x.1 ≤ 7 ∧ x.2 ≤ 2 * Y := by
    have := (a_inv r [] (by simp)).1
    rw [h2] at this
    exact this o (by simp)
  have b_inv : ∀ l₁ l₂, o = l₁ ++ l₂ → Bd (24 * Y + 1) (l₁.foldl bStep ([], [])).1 ∧
      Bd (24 * Y + 1) (l₁.foldl bStep ([], [])).2 ∧
      wt (l₁.foldl bStep ([], [])).1 + wt (l₁.foldl bStep ([], [])).2 ≤ 5 * l₁.length := by
    intro l₁
    induction l₁ using List.reverseRecOn with
    | nil => intro l₂ _; exact ⟨by intro l hl; simp at hl, by intro l hl; simp at hl, by simp [wt]⟩
    | append_singleton l₁ x ih =>
      intro l₂ e
      obtain ⟨i1, i2, i3⟩ := ih (x :: l₂) (by rw [e]; simp)
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hl : l₁.length + 1 ≤ 2 * Y := le_trans (by rw [e]; simp) hlen
      have hx := ho x (by rw [e]; simp)
      obtain ⟨j1, j2, j3⟩ := bStep_inv i1 i2 (x := x) ⟨hx.1, by omega⟩ (by omega)
      refine ⟨j1, j2, ?_⟩
      simp only [List.length_append, List.length_singleton]; omega
  have e3 : Raw.cfold p.length bStep o ([], []) = o.foldl bStep ([], []) := by
    refine Raw.cfold_eq _ _ _ _ fun l₁ l₂ e => lt_of_le_of_lt ?_ hp
    have hl : l₁.length ≤ 2 * Y := le_trans (by rw [e]; simp) hlen
    obtain ⟨i1, i2, i3⟩ := b_inv l₁ l₂ e
    generalize l₁.foldl bStep ([], []) = c at *
    obtain ⟨a, b⟩ := c
    rw [enc_pair]
    have j1 := enc_st _ _ i1
    have j2 := enc_st _ _ i2
    simp only at *
    have i4 : (wt a + wt b) * (4 * (24 * Y + 1) + 62) ≤ 10 * Y * (4 * (24 * Y + 1) + 62) :=
      Nat.mul_le_mul_right _ (by omega)
    nlinarith
  unfold comp
  simp only [e1, h1, e2, h2, List.getD_cons_zero, e3, h3]

private theorem length_oS_aux :
    (∀ φ : StateFormula (Fin k), (oS φ).length ≤ (tS φ).length) := fun φ => by
  exact StateFormula.rec (motive_1 := fun φ => (oS φ).length ≤ (tS φ).length)
    (motive_2 := fun π => (oP π).length ≤ (tP π).length)
    (by intro a; simp [oS, tS]) (by simp [oS, tS]) (by intro φ h; simpa [oS, tS] using h)
    (by intro φ ψ h h'; simp [oS, tS]; omega) (by intro φ h; simpa [oS, tS] using h)
    (by intro φ h; simpa [oS, tS] using h) (by intro φ h; simp [oP, tP]; omega)
    (by intro φ h; simpa [oP, tP] using h) (by intro φ ψ h h'; simp [oP, tP]; omega)
    (by intro φ h; simpa [oP, tP] using h) (by intro φ ψ h h'; simp [oP, tP]; omega) φ

private theorem length_oL : ∀ f : Formula (Fin k ⊕ ℕ), (oL f).length ≤ (tL f).length := by
  intro f
  induction f <;> simp [oL, tL] <;> omega

private theorem comp_state (M : Model n k) (φ : StateFormula (Fin k)) (p : List Bool) (Y : ℕ)
    (hY : (tS φ).length ≤ Y) (hT : ∀ t ∈ tS φ, t ≤ Y) (hp : 2000 * (Y + 1) ^ 2 < p.length) :
    comp p 0 (tS φ) = (ops (reduce M φ).formula, (reduce M φ).queries.map ops) := by
  have h3 := (b_S M φ ⟨.top, [], []⟩ [] rfl).1
  have := comp_eq p 0 (by omega) (tS φ) Y hY hT hp (rS φ) (oS φ) _ _
    (by rw [s_S φ [] []]; simp) (a_S φ []) ((length_oS_aux φ).trans (by omega)) h3
  simpa [reduce] using this

private theorem comp_ltl (f : Formula (Fin k ⊕ ℕ)) (p : List Bool) (Y : ℕ)
    (hY : (tL f).length ≤ Y) (hT : ∀ t ∈ tL f, t ≤ Y) (hp : 2000 * (Y + 1) ^ 2 < p.length) :
    comp p 3 (tL f) = (ops f, []) := by
  have := comp_eq p 3 (by omega) (tL f) Y hY hT hp (rL f) (oL f) _ _
    (by rw [s_L f [] []]; simp) (a_L f []) ((length_oL f).trans (by omega)) (b_L f [] [])
  simpa using this

end Alg

end

/-! ### The check of one query -/

section

open MetaMathlibExt ComplexityTheory BitstringEncoding Computability CTLStar
open Cslib.Complexity.PolynomialEncoding
open Cslib.LTL (Formula)

namespace Alg

variable {k n : ℕ}

private theorem rng_eq (p : List Bool) (m : ℕ) (h : m ≤ p.length) : rng p m = List.range m := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h
  rw [rng, hd, List.range_add, List.filter_append]
  have h1 : (List.range m).filter (fun i => decide (i < m)) = List.range m :=
    List.filter_eq_self.2 fun a ha => by simpa using ha
  have h2 : ((List.range d).map (m + ·)).filter (fun i => decide (i < m)) = [] :=
    List.filter_eq_nil_iff.2 fun a ha => by
      obtain ⟨b, -, rfl⟩ := List.mem_map.1 ha
      simp
  rw [h1, h2, List.append_nil]

/-- bits of a table in row order -/
private def bits (I J : List ℕ) (g : ℕ → ℕ → Bool) : List Bool := I.flatMap fun x => J.map (g x)

private theorem bits_eq (I J : List ℕ) (g : ℕ → ℕ → Bool) :
    bits I J g = (prs I J).map fun x => g x.1 x.2 := by
  simp [bits, prs, List.map_flatMap, Function.comp_def]

private theorem length_bits (I J : List ℕ) (g : ℕ → ℕ → Bool) :
    (bits I J g).length = (prs I J).length := by rw [bits_eq, List.length_map]

private theorem zip_map_append {X Y : Type} (l : List X) (h : X → Y) (r : List Y) :
    l.zip (l.map h ++ r) = l.map fun x => (x, h x) := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

private theorem mem_tab (I J : List ℕ) (g : ℕ → ℕ → Bool) (r : List Bool) (x : ℕ × ℕ) :
    x ∈ tab I J (bits I J g ++ r) ↔ (x.1 ∈ I ∧ x.2 ∈ J) ∧ g x.1 x.2 = true := by
  rw [tab, bits_eq, zip_map_append]
  simp only [List.mem_map, List.mem_filter, ← mem_prs]
  constructor
  · rintro ⟨y, ⟨⟨z, hz, rfl⟩, h⟩, rfl⟩; exact ⟨hz, h⟩
  · rintro ⟨h1, h2⟩; exact ⟨(x, g x.1 x.2), ⟨⟨x, h1, rfl⟩, h2⟩, rfl⟩

/-- a finite table as a function on numbers -/
private def ext {a b : ℕ} (f : Fin a → Fin b → Bool) (x y : ℕ) : Bool :=
  if h : x < a ∧ y < b then f ⟨x, h.1⟩ ⟨y, h.2⟩ else false

private theorem matrix_bits {a b : ℕ} (f : Fin a → Fin b → Bool) :
    (List.ofFn fun s : Fin a => List.ofFn fun t : Fin b => f s t).flatten =
      bits (List.range a) (List.range b) (ext f) := by
  have h1 : ∀ s : Fin a, (List.ofFn fun t : Fin b => f s t) =
      (List.range b).map (ext f s.val) := fun s => by
    refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    have hi : i < b := by simpa using h1
    simp [ext, hi]
  have h2 : (List.ofFn fun s : Fin a => (List.range b).map (ext f s.val)) =
      (List.range a).map fun x => (List.range b).map (ext f x) :=
    List.ext_getElem (by simp) fun i h1 h2 => by simp
  rw [funext h1, h2, bits, List.flatMap_def]

private theorem rows_bits (rows : List (List Bool)) (h : ∀ r ∈ rows, r.length = n) :
    rows.flatten = bits (List.range rows.length) (List.range n)
      fun i s => (rows.getD i []).getD s false := by
  rw [bits, List.flatMap_def]
  congr 1
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  have hr := h _ (List.getElem_mem h1)
  refine List.ext_getElem (by simp [hr]) fun j h3 h4 => ?_
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h3]

private theorem drop_code (m : ℕ) (w : List Bool) : (codeNat m ++ w).drop (m + 1) = w := by
  have : (codeNat m).length = m + 1 := by simp [codeNat]
  rw [← this, List.drop_left]

private theorem length_codeNat (m : ℕ) : (codeNat m).length = m + 1 := by simp [codeNat]

/-- transitions of a model as pairs -/
private def EOf (M : Model n k) (E : PL) : Prop :=
  ∀ a b : Fin n, (a.val, b.val) ∈ E ↔ M.transition a b = true

/-- labels of a model as pairs -/
private def VOf (M : Model n k) (V : PL) : Prop := ∀ x y, (x, y) ∈ V ↔
  ∃ (a : Fin n) (b : Fin k), x = a.val ∧ y = b.val + b.val ∧ M.label a b = true

private theorem header_eq (M : Model n k) (p w : List Bool)
    (hp : 5 * ((codeModel M ++ w).length + 1) ^ 2 < p.length) :
    ∃ E V, header p (codeModel M ++ w) = ((List.range n, E, V), w) ∧ EOf M E ∧ VOf M V := by
  set T := bits (List.range n) (List.range n) (ext M.transition) with hT
  set L := bits (List.range n) (List.range k) (ext M.label) with hL
  have e : codeModel M ++ w = codeNat n ++ (codeNat k ++ (T ++ (L ++ w))) := by
    simp only [codeModel, matrix_bits, List.append_assoc, hT, hL]
  have hlen : (codeModel M ++ w).length = (n + 1) + ((k + 1) + (T ++ (L ++ w)).length) := by
    rw [e]; simp only [List.length_append, length_codeNat]
  have h1 : (toks p (codeModel M ++ w)).getD 0 0 = n := by
    rw [e]; exact toks_head p n _ (by rw [← e]; exact hp)
  have h2 : (codeModel M ++ w).drop (n + 1) = codeNat k ++ (T ++ (L ++ w)) := by
    rw [e, drop_code]
  have h3 : (toks p (codeNat k ++ (T ++ (L ++ w)))).getD 0 0 = k := by
    refine toks_head p k _ (lt_of_le_of_lt ?_ hp)
    have : (codeNat k ++ (T ++ (L ++ w))).length ≤ (codeModel M ++ w).length := by
      rw [e]; simp
    gcongr
  have h4 : rng (codeModel M ++ w) n = List.range n := rng_eq _ _ (by omega)
  have h5 : rng (codeModel M ++ w) k = List.range k := rng_eq _ _ (by omega)
  refine ⟨tab (List.range n) (List.range n) (T ++ (L ++ w)),
    (tab (List.range n) (List.range k) (L ++ w)).map fun x => (x.1, x.2 + x.2), ?_, ?_, ?_⟩
  · simp only [header, h1, h2, h3, h4, h5, drop_code]
    rw [← length_bits (List.range n) (List.range n) (ext M.transition), ← hT, List.drop_left,
      ← length_bits (List.range n) (List.range k) (ext M.label), ← hL, List.drop_left]
  · intro a b
    rw [hT, mem_tab]
    simp [ext]
  · intro x y
    simp only [List.mem_map, hL]
    constructor
    · rintro ⟨⟨a, b⟩, h, h'⟩
      rw [mem_tab] at h
      simp only [Prod.mk.injEq] at h'
      obtain ⟨⟨ha, hb⟩, h⟩ := h
      simp only [List.mem_range] at ha hb
      refine ⟨⟨a, ha⟩, ⟨b, hb⟩, h'.1.symm, h'.2.symm, ?_⟩
      simpa [ext, ha, hb] using h
    · rintro ⟨a, b, rfl, rfl, h⟩
      refine ⟨(a.val, b.val), (mem_tab ..).2 ?_, rfl⟩
      simpa [ext] using h

private theorem val_iff (M : Model n k) (V : PL) (hV : VOf M V) (rows : List (List Bool))
    (hr : ∀ r ∈ rows, r.length = n) (rest : List Bool) (a : Fin n) (x : Fin k ⊕ ℕ) :
    (a.val, atm x) ∈ V ++ fresh (List.range rows.length) (List.range n) (rows.flatten ++ rest) ↔
      valuation M rows a x = true := by
  rw [List.mem_append, hV, rows_bits rows hr, fresh]
  simp only [List.mem_map, mem_tab, List.mem_range, Prod.mk.injEq]
  cases x with
  | inl b =>
    simp only [atm, valuation]
    constructor
    · rintro (⟨a', b', h1, h2, h3⟩ | ⟨y, -, -, h⟩)
      · rw [Fin.ext h1, show b = b' from Fin.ext (by omega)]; exact h3
      · omega
    · intro h; exact .inl ⟨a, b, rfl, rfl, h⟩
  | inr i =>
    simp only [atm, valuation]
    constructor
    · rintro (⟨a', b', h1, h2, h3⟩ | ⟨y, ⟨-, h1⟩, h2, h3⟩)
      · omega
      · rw [show i = y.1 by omega, ← h2]; exact h1
    · intro h
      have hi : i < rows.length := by
        by_contra hc
        have e : rows.getD i [] = [] := List.getD_eq_default _ _ (by omega)
        rw [e] at h
        simp at h
      exact .inr ⟨(i, a.val), ⟨⟨hi, a.2⟩, h⟩, rfl, rfl⟩

/-- all pads needed for one check -/
private theorem lasso_val (M : Model n k) (p : List Bool) (E V : PL) (hE : EOf M E) (hV : VOf M V)
    (rows : List (List Bool)) (hr : ∀ r ∈ rows, r.length = n) (rest : List Bool)
    (f : Formula (Fin k ⊕ ℕ)) (s : Fin n) (Q : ℕ) (hQ : (n + f.size + 1) ^ 2 * 2 ^ f.size ≤ Q)
    (hp : 100 * (Q + 1) ^ 3 < p.length) :
    lasso p (List.range n) E
      (V ++ fresh (List.range rows.length) (List.range n) (rows.flatten ++ rest)) (ops f) s.val =
        existsB M.lts (valuation M rows) f s := by
  have hu : (untils (ops f)).length ≤ f.size := by
    rw [untils, List.length_map]
    refine (List.length_filter_le _ _).trans ?_
    rw [List.length_zipIdx, length_ops]
  have h2 : 1 ≤ 2 ^ f.size := Nat.one_le_two_pow
  have hQ1 : (Q + 1) ≤ (Q + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
  refine lasso_iff M p E _ (valuation M rows) f s hE (val_iff M V hV rows hr rest) ?_ ?_
  · rw [length_ops]
    refine lt_of_le_of_lt ?_ hp
    have : 2 ^ f.size * (2 * (3 * f.size) + 1) ≤ 100 * Q := by
      calc 2 ^ f.size * (2 * (3 * f.size) + 1) ≤ 2 ^ f.size * (100 * (n + f.size + 1) ^ 2) := by
            gcongr
            have := Nat.le_self_pow two_ne_zero (n + f.size + 1)
            omega
        _ = 100 * ((n + f.size + 1) ^ 2 * 2 ^ f.size) := by ring
        _ ≤ 100 * Q := by gcongr
    nlinarith
  · intro m hm
    have hmQ : m ≤ Q := by
      refine le_trans ?_ hQ
      rw [hm, length_ops]
      calc n * (2 ^ f.size * ((untils (ops f)).length + 1))
          ≤ (n + f.size + 1) * (2 ^ f.size * (n + f.size + 1)) := by gcongr <;> omega
        _ = _ := by ring
    refine lt_of_le_of_lt ?_ hp
    calc m * m * (2 * (3 * m + 1) + 1) ≤ (Q + 1) * (Q + 1) * (100 * (Q + 1)) := by
          gcongr <;> omega
      _ = _ := by ring

private theorem flat_bound (T : List ℕ) : T.length ≤ (T.flatMap codeNat).length ∧
    ∀ t ∈ T, t ≤ (T.flatMap codeNat).length := by
  induction T with
  | nil => simp
  | cons a T ih =>
    rw [List.flatMap_cons, List.length_append, length_codeNat, List.length_cons]
    refine ⟨by omega, fun t ht => ?_⟩
    rcases List.mem_cons.1 ht with rfl | ht
    · omega
    · have := ih.2 t ht; omega

private theorem tL_bound (f : Formula (Fin k ⊕ ℕ)) : (tL f).length ≤ (codeLTL f).length ∧
    ∀ t ∈ tL f, t ≤ (codeLTL f).length := by
  rw [code_tL]
  exact flat_bound _

private theorem check_eq (M : Model n k) (rows : List (List Bool)) (hr : ∀ r ∈ rows, r.length = n)
    (f : Formula (Fin k ⊕ ℕ)) (s : Fin n) (p : List Bool)
    (hp0 : 2000 * ((codeCheck M rows f s).length + 1) ^ 2 < p.length) :
    (check p (codeCheck M rows f s)).1 = f.size ∧
    ∀ Q, (n + f.size + 1) ^ 2 * 2 ^ f.size ≤ Q → 100 * (Q + 1) ^ 3 < p.length →
      (check p (codeCheck M rows f s)).2 =
        LTL.ModelChecking.checkB M.lts {s} (fun t a => valuation M rows t a = true) (.not f) := by
  set w := codeCheck M rows f s with hw
  set tail := codeNat s.val ++ codeLTL (.not f) with htail
  have e : w = codeModel M ++ (codeNat rows.length ++ (rows.flatten ++ tail)) := by
    simp only [hw, codeCheck, htail, List.append_assoc]
  have hsub : ∀ u : List Bool, u.length ≤ w.length → 5 * (u.length + 1) ^ 2 < p.length := by
    intro u hu
    refine lt_of_le_of_lt ?_ hp0
    have : (u.length + 1) ^ 2 ≤ (w.length + 1) ^ 2 := by gcongr
    omega
  obtain ⟨E, V, hH, hE, hV⟩ := header_eq M p (codeNat rows.length ++ (rows.flatten ++ tail))
    (by rw [← e]; exact hsub w le_rfl)
  rw [← e] at hH
  have l1 : (codeNat rows.length ++ (rows.flatten ++ tail)).length ≤ w.length := by
    rw [e]; simp
  have l2 : tail.length ≤ w.length := by rw [e]; simp; omega
  have l3 : (codeLTL (.not f)).length ≤ w.length := le_trans (by simp [htail]) l2
  have h1 : (toks p (codeNat rows.length ++ (rows.flatten ++ tail))).getD 0 0 = rows.length :=
    toks_head p _ _ (hsub _ l1)
  have h2 : rng w rows.length = List.range rows.length := rng_eq _ _ (by
    refine le_trans ?_ l1
    simp only [List.length_append, length_codeNat]; omega)
  have h3 : (rows.flatten ++ tail).drop (prs (List.range rows.length) (List.range n)).length =
      tail := by
    rw [rows_bits rows hr, ← length_bits, List.drop_left]
  have h4 : (toks p tail).getD 0 0 = s.val := toks_head p _ _ (hsub _ l2)
  have h5 : toks p (codeLTL (.not f)) = tL (.not f) := by
    have := hsub _ l3
    rw [code_tL] at this ⊢
    exact toks_codes p _ this
  have h6 : comp p 3 (tL (.not f)) = (ops (.not f), []) := by
    have := tL_bound (.not f)
    exact comp_ltl _ p w.length (this.1.trans l3) (fun t ht => (this.2 t ht).trans l3) hp0
  have h7 : tail.drop (s.val + 1) = codeLTL (.not f) := drop_code _ _
  have key : check p w = (f.size, !lasso p (List.range n) E (V ++ fresh (List.range rows.length)
      (List.range n) (rows.flatten ++ tail)) (ops f) s.val) := by
    simp only [check, hH, h1, h2, drop_code, h3, h4, h7, h5, h6]
    simp [ops, length_ops]
  rw [key]
  refine ⟨rfl, fun Q hQ hp => ?_⟩
  simp only [lasso_val M p E V hE hV rows hr tail f s Q hQ hp, existsB, Bool.not_not]

end Alg

end

/-! ### The output of the reduction -/

section

open MetaMathlibExt ComplexityTheory BitstringEncoding Computability CTLStar
open Cslib.Complexity.PolynomialEncoding
open Cslib.LTL (Formula)

namespace Alg

variable {k n : ℕ}

/-! ### The reducer -/

private theorem ops_bound (R : ℕ) (f : Formula (Fin k ⊕ ℕ)) (h : referencesBefore R f) :
    ∀ x ∈ ops f, x.1 ≤ 7 ∧ x.2 ≤ 2 * k + 2 * R + f.size := by
  induction f with
  | atom a =>
    intro x hx
    simp only [ops, List.mem_singleton] at hx
    subst hx
    cases a with
    | inl a => have := a.2; simp [atm]; omega
    | inr i => have : i < R := h; simp [atm]; omega
  | top => simp [ops]
  | not f ih =>
    intro x hx
    simp only [ops, List.mem_cons] at hx
    rcases hx with rfl | hx
    · simp
    · have := ih h x hx; simp only [Formula.size]; omega
  | next f ih =>
    intro x hx
    simp only [ops, List.mem_cons] at hx
    rcases hx with rfl | hx
    · simp
    · have := ih h x hx; simp only [Formula.size]; omega
  | and f g ihf ihg =>
    intro x hx
    simp only [ops, List.mem_cons, List.mem_append] at hx
    simp only [Formula.size]
    rcases hx with rfl | hx | hx
    · simp [length_ops]; omega
    · have := ihf h.1 x hx; omega
    · have := ihg h.2 x hx; omega
  | «until» f g ihf ihg =>
    intro x hx
    simp only [ops, List.mem_cons, List.mem_append] at hx
    simp only [Formula.size]
    rcases hx with rfl | hx | hx
    · simp [length_ops]; omega
    · have := ihf h.1 x hx; omega
    · have := ihg h.2 x hx; omega

private theorem un_eq (p : List Bool) (m : ℕ) (h : m ≤ p.length) :
    un p m = List.replicate m true := by
  rw [un, rng_eq p m h, List.map_const', List.length_range]

private theorem cl_eq (p : List Bool) (hp : 7 ≤ p.length) : ∀ f : Formula (Fin k ⊕ ℕ),
    (∀ x ∈ ops f, x.2 ≤ p.length) → cl p (ops f) = codeLTL f := by
  have u : ∀ m ≤ 7, un p m = List.replicate m true := fun m hm => un_eq p m (by omega)
  have app : ∀ L M, cl p (L ++ M) = cl p L ++ cl p M := fun L M => by simp [cl]
  have con : ∀ o y L, 1 ≤ o → o ≤ 7 → cl p ((o, y) :: L) = codeNat o ++ cl p L := by
    intro o y L h1 h2
    simp only [cl, List.flatMap_cons, u o h2, codeNat]
    rw [ite_eq_right (by omega)]
  intro f
  induction f with
  | atom a =>
    intro h
    have := h (0, atm a) (by simp [ops])
    cases a with
    | inl a =>
      have e := un_eq p (a.val + a.val) this
      simp [ops, cl, codeLTL, codeNat, atm, two_mul, e]
    | inr i =>
      have e := un_eq p (i + i + 1) this
      simp [ops, cl, codeLTL, codeNat, atm, two_mul, e]
  | top => intro h; simp [ops, cl, codeLTL, codeNat, u 1 (by omega)]
  | not f ih =>
    intro h
    rw [ops, con _ _ _ (by omega) (by omega), ih fun x hx => h x (by simp [ops, hx])]; rfl
  | next f ih =>
    intro h
    rw [ops, con _ _ _ (by omega) (by omega), ih fun x hx => h x (by simp [ops, hx])]; rfl
  | and f g ihf ihg =>
    intro h
    rw [ops, con _ _ _ (by omega) (by omega), app, ihf fun x hx => h x (by simp [ops, hx]),
      ihg fun x hx => h x (by simp [ops, hx])]
    simp [codeLTL]
  | «until» f g ihf ihg =>
    intro h
    rw [ops, con _ _ _ (by omega) (by omega), app, ihf fun x hx => h x (by simp [ops, hx]),
      ihg fun x hx => h x (by simp [ops, hx])]
    simp [codeLTL]

private theorem rev_fold (L c : PL) : L.foldl (fun c x => x :: c) c = L.reverse ++ c := by
  induction L generalizing c with
  | nil => rfl
  | cons a L ih => simp [ih]

private theorem ev_fold (V : PL) (s : ℕ) (v : Fin k ⊕ ℕ → Bool)
    (hV : ∀ x, hasP V s (atm x) = v x) : ∀ (f : Formula (Fin k ⊕ ℕ)), propositional f →
      ∀ st, (ops f).reverse.foldl (evStep V s) st = evalLabels v f :: st := by
  intro f
  induction f with
  | atom a => intro _ st; simp [ops, evStep, evalLabels, hV]
  | top => intro _ st; simp [ops, evStep, evalLabels]
  | not f ih => intro h st; simp [ops, evStep, evalLabels, List.foldl_append, ih h]
  | and f g ihf ihg =>
    intro h st
    simp [ops, evStep, evalLabels, List.foldl_append, ihf h.1, ihg h.2]
  | next f ih => intro h; exact h.elim
  | «until» f g ihf ihg => intro h; exact h.elim

private theorem ev_eq (p : List Bool) (V : PL) (s : ℕ) (v : Fin k ⊕ ℕ → Bool)
    (hV : ∀ x, hasP V s (atm x) = v x) (f : Formula (Fin k ⊕ ℕ)) (hf : propositional f) (B : ℕ)
    (hB : ∀ x ∈ ops f, x.1 ≤ 7 ∧ x.2 ≤ B) (hp : f.size * (2 * (15 + B) + 1) < p.length) :
    ev p V (ops f) s = evalLabels v f := by
  have e1 : Raw.cfold p.length (fun (c : PL) x => x :: c) (ops f) [] = (ops f).reverse := by
    rw [Raw.cfold_eq, rev_fold, List.append_nil]
    intro l₁ l₂ e
    refine lt_of_le_of_lt ((enc_list _ (15 + B) fun x hx => ?_).trans
      (Nat.mul_le_mul_right _ ?_)) hp
    · rw [rev_fold, List.append_nil, List.mem_reverse] at hx
      obtain ⟨a, b⟩ := x
      have := hB _ (by rw [e]; exact List.mem_append_left _ hx)
      have := enc_nat a
      have := enc_nat b
      rw [enc_pair]; simp only at *; omega
    · rw [rev_fold, ← length_ops, e]; simp
  have st_len : ∀ l : PL, (l.foldl (evStep V s) []).length ≤ l.length := by
    intro l
    induction l using List.reverseRecOn with
    | nil => simp
    | append_singleton l x ih =>
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      generalize l.foldl (evStep V s) [] = st at *
      unfold evStep
      split_ifs <;> simp only [List.length_cons, List.length_drop, List.length_append,
        List.length_nil] <;> omega
  have e2 : Raw.cfold p.length (evStep V s) (ops f).reverse [] =
      (ops f).reverse.foldl (evStep V s) [] := by
    refine Raw.cfold_eq _ _ _ _ fun l₁ l₂ e => lt_of_le_of_lt ?_ hp
    have h1 := enc_bits (l₁.foldl (evStep V s) [])
    have h2 := st_len l₁
    have h3 : l₁.length ≤ f.size := by
      have := congrArg List.length e
      simp only [List.length_reverse, List.length_append, length_ops] at this
      omega
    nlinarith
  rw [ev, e1, e2, ev_fold V s v hV f hf]; rfl

private theorem rowsOf_eq (M : Model n k) (p : List Bool) (E V : PL) (hE : EOf M E) (hV : VOf M V)
    (B : ℕ) (r : Reduction n k) (hg : Good M B r) (Q : ℕ)
    (hQ : ∀ q ∈ r.queries, (n + q.size + 1) ^ 2 * 2 ^ q.size ≤ Q ∨ n = 0)
    (hp : 100 * (Q + 1) ^ 3 < p.length) (hp2 : r.queries.length * (6 * n + 1) < p.length) :
    rowsOf p (List.range n, E, V) (r.queries.map ops) = r.rows := by
  have key : ∀ i ≤ r.queries.length, ((r.queries.map ops).take i).foldl
      (fun rows q => rows ++ [row p (List.range n, E, V) rows q]) [] = r.rows.take i := by
    intro i
    induction i with
    | zero => intro _; simp
    | succ i ih =>
      intro hi
      have hi1 : i < (r.queries.map ops).length := by simp; omega
      have hi2 : i < r.rows.length := by rw [hg.len]; omega
      rw [List.take_succ_eq_append_getElem hi1, List.foldl_append, ih (by omega), List.foldl_cons,
        List.foldl_nil, List.take_succ_eq_append_getElem hi2]
      congr 2
      have hl : ∀ r' ∈ r.rows.take i, r'.length = n := fun r' h' =>
        hg.row _ (List.mem_of_mem_take h')
      refine List.ext_getElem (by simp [row, hg.row _ (List.getElem_mem hi2)]) fun s h1 h2 => ?_
      have hs : s < n := by simpa [row] using h1
      have hsp := (hg.spec i (by omega)).2 ⟨s, hs⟩
      have hQ' := (hQ _ (List.getElem_mem (by omega : i < r.queries.length))).resolve_right
        (by omega)
      have := lasso_val M p E V hE hV (r.rows.take i) hl [] r.queries[i] ⟨s, hs⟩ Q hQ' hp
      simp only [List.append_nil] at this
      simp only [row, List.getElem_map, List.getElem_range, this, ← hsp]
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2, List.getElem?_eq_getElem h2]
  have hall := key r.queries.length le_rfl
  rw [List.take_of_length_le (by simp), List.take_of_length_le hg.len.le] at hall
  rw [rowsOf, Raw.cfold_eq, hall]
  intro l₁ l₂ e
  refine lt_of_le_of_lt ?_ hp2
  have hl : l₁ = (r.queries.map ops).take l₁.length := by rw [e]; simp
  have hl2 : l₁.length ≤ r.queries.length := by
    have := congrArg List.length e; simp at this; omega
  rw [hl, key _ hl2]
  refine (enc_list _ (3 * n) fun x hx => ?_).trans ?_
  · have := enc_bits x
    rw [hg.row x (List.mem_of_mem_take hx)] at this; exact this
  · have : (r.rows.take l₁.length).length ≤ r.queries.length := by simp; omega
    calc _ ≤ r.queries.length * (2 * (3 * n) + 1) := Nat.mul_le_mul_right _ this
      _ = _ := by ring

private theorem output_eq (M : Model n k) (φ : StateFormula (Fin k)) (p : List Bool) (E V : PL)
    (hE : EOf M E) (hV : VOf M V) (Q : ℕ)
    (hQ : ∀ q ∈ (reduce M φ).queries, (n + q.size + 1) ^ 2 * 2 ^ q.size ≤ Q ∨ n = 0)
    (hp : 100 * (Q + 1) ^ 3 < p.length)
    (hp2 : 100 * (n + k + stateSize φ + 1) ^ 2 < p.length) :
    output p (List.range n, E, V) (ops (reduce M φ).formula, (reduce M φ).queries.map ops) =
      codeOutput M (reduce M φ) := by
  obtain ⟨h1, h2, -⟩ := reduce_main M φ
  have hsz := (state_main M (stateSize φ + 1) φ ⟨.top, [], []⟩ le_rfl
    ⟨rfl, by simp, by simp, by simp⟩).2.2.1
  change (reduce M φ).formula.size ≤ stateSize φ at hsz
  set r := reduce M φ with hr
  have hc : r.queries.length ≤ stateSize φ := by simpa using h1.count
  have hg := h1.good
  set X := n + k + stateSize φ + 1 with hX
  have hX1 : X ≤ X ^ 2 := Nat.le_self_pow (by norm_num) _
  have hrow : rowsOf p (List.range n, E, V) (r.queries.map ops) = r.rows := by
    refine rowsOf_eq M p E V hE hV _ r hg Q hQ hp (lt_of_le_of_lt ?_ hp2)
    calc r.queries.length * (6 * n + 1) ≤ X * (100 * X) := by gcongr <;> omega
      _ = _ := by ring
  have hb := ops_bound r.rows.length r.formula h1.refs
  have hbp : ∀ x ∈ ops r.formula, x.2 ≤ p.length := fun x hx => by
    have := (hb x hx).2
    rw [hg.len] at this
    omega
  have hqs : (r.queries.map ops).flatMap (cl p) = (r.queries.map codeLTL).flatten := by
    rw [List.flatMap_map, List.flatMap_def]
    congr 1
    refine List.map_congr_left fun q hq => cl_eq p (by omega) q fun x hx => ?_
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hq
    have := (ops_bound i _ (hg.spec i hi).1 x hx).2
    have := hg.size _ hq
    omega
  have hlab : (List.range n).map (fun s => ev p (V ++ fresh (List.range r.rows.length)
      (List.range n) r.rows.flatten) (ops r.formula) s) =
      List.ofFn fun s : Fin n => evalLabels (valuation M r.rows s) r.formula := by
    refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
    have hi : i < n := by simpa using hi1
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    refine ev_eq p _ i (valuation M r.rows ⟨i, hi⟩) (fun x => ?_) _ h2 _ hb
      (lt_of_le_of_lt ?_ hp2)
    · have := val_iff M V hV r.rows hg.row [] ⟨i, hi⟩ x
      rw [List.append_nil, ← hasP_iff] at this
      exact Bool.eq_iff_iff.2 this
    · rw [hg.len]
      calc r.formula.size * (2 * (15 + (2 * k + 2 * r.queries.length + r.formula.size)) + 1)
          ≤ X * (100 * X) := by gcongr <;> omega
        _ = _ := by ring
  simp only [output, hrow, hlab, hqs, List.length_map]
  rw [cl_eq p (by omega) _ hbp, un_eq p _ (by omega)]
  simp only [codeOutput, codeNat, List.append_assoc]

end Alg

end

/-! ### Lengths of codes -/

section

open MetaMathlibExt ComplexityTheory BitstringEncoding Computability CTLStar
open Cslib.Complexity.PolynomialEncoding
open Cslib.LTL (Formula)

namespace Alg

variable {k n : ℕ}

mutual
private theorem state_code : ∀ φ : StateFormula (Fin k), stateSize φ ≤ (codeState φ).length ∧
    (codeState φ).length ≤ stateSize φ * (k + 8)
  | .atom a => by
    have := a.2
    simp only [stateSize, codeState, List.length_append, length_codeNat]; omega
  | .top => by simp only [stateSize, codeState, length_codeNat]; omega
  | .not φ => by
    have h := state_code φ
    simp only [stateSize, codeState, List.length_append, length_codeNat, add_mul, one_mul]; omega
  | .and φ ψ => by
    have h := state_code φ
    have h' := state_code ψ
    simp only [stateSize, codeState, List.length_append, length_codeNat, add_mul, one_mul]; omega
  | .exists π => by
    have h := path_code π
    simp only [stateSize, codeState, List.length_append, length_codeNat, add_mul, one_mul]; omega
  | .forall π => by
    have h := path_code π
    simp only [stateSize, codeState, List.length_append, length_codeNat, add_mul, one_mul]; omega

private theorem path_code : ∀ π : PathFormula (Fin k), pathSize π ≤ (codePath π).length ∧
    (codePath π).length ≤ pathSize π * (k + 8)
  | .state φ => by
    have h := state_code φ
    simp only [pathSize, codePath, List.length_append, length_codeNat, add_mul, one_mul]; omega
  | .not π => by
    have h := path_code π
    simp only [pathSize, codePath, List.length_append, length_codeNat, add_mul, one_mul]; omega
  | .and π ρ => by
    have h := path_code π
    have h' := path_code ρ
    simp only [pathSize, codePath, List.length_append, length_codeNat, add_mul, one_mul]; omega
  | .next π => by
    have h := path_code π
    simp only [pathSize, codePath, List.length_append, length_codeNat, add_mul, one_mul]; omega
  | .until π ρ => by
    have h := path_code π
    have h' := path_code ρ
    simp only [pathSize, codePath, List.length_append, length_codeNat, add_mul, one_mul]; omega
end

private theorem length_codeLTL (R : ℕ) (f : Formula (Fin k ⊕ ℕ)) (h : referencesBefore R f) :
    (codeLTL f).length ≤ f.size * (2 * k + 2 * R + 9) := by
  induction f with
  | atom a =>
    cases a with
    | inl a =>
      have := a.2
      simp only [codeLTL, Formula.size, List.length_append, length_codeNat]; omega
    | inr i =>
      have : i < R := h
      simp only [codeLTL, Formula.size, List.length_append, length_codeNat]; omega
  | top => simp only [codeLTL, Formula.size, length_codeNat]; omega
  | not f ih =>
    have := ih h
    simp only [codeLTL, Formula.size, List.length_append, length_codeNat, add_mul, one_mul]; omega
  | next f ih =>
    have := ih h
    simp only [codeLTL, Formula.size, List.length_append, length_codeNat, add_mul, one_mul]; omega
  | and f g ihf ihg =>
    have := ihf h.1
    have := ihg h.2
    simp only [codeLTL, Formula.size, List.length_append, length_codeNat, add_mul, one_mul]; omega
  | «until» f g ihf ihg =>
    have := ihf h.1
    have := ihg h.2
    simp only [codeLTL, Formula.size, List.length_append, length_codeNat, add_mul, one_mul]; omega

end Alg

end

/-! ### The two loops -/

section

open MetaMathlibExt ComplexityTheory BitstringEncoding Computability CTLStar
open Cslib.Complexity.PolynomialEncoding
open Cslib.LTL (Formula)

namespace Alg

variable {k n : ℕ}

/-- a block of ones -/
private abbrev ones (m : ℕ) : List Bool := List.replicate m true

/-- `P` iterates the step `g` from the state `init w`, in the stated time. -/
private def Drives {α : Type} [BitstringEncoding α] (init : List Bool → α) (g : α → List Bool)
    (P : Machine) (c d : ℕ) : Prop :=
  ∀ (N L : ℕ) (s : ℕ → α) (w out : List Bool), s 0 = init w →
    (∀ i < N, g (s i) = false :: false :: bitEncode (s (i + 1))) → g (s N) = true :: out →
    (∀ i ≤ N, (bitEncode (s i)).length ≤ L) → w.length ≤ L → out.length ≤ L →
    ∃ T, Runs P w out T ∧ N ≤ T ∧ T ≤ (N + 2) * (c * (L + 2) ^ d)

/-- the polynomial of the pads -/
private noncomputable def padPoly : Polynomial ℕ :=
  2000 * (Polynomial.X ^ 3 + 1) ^ 3 + 2000 * (Polynomial.X + 1) ^ 2 + 1

/-- the pad of a state -/
private noncomputable def padOf (x : List Bool × List Bool) : List Bool :=
  ones (padPoly.eval (bitEncode x).length)

/-- states of the checker: phase, exponent, pad, countdown, input -/
private abbrev CS := Bool × List Bool × List Bool × List Bool × List Bool

/-- one round of the checker -/
private noncomputable def chkStep (e : ℕ) (x : CS) : List Bool :=
  if x.1 = true then
    if 0 < x.2.2.2.1.length then
      false :: false :: bitEncode ((true, x.2.1, x.2.2.1, x.2.2.2.1.drop 1, x.2.2.2.2) : CS)
    else [true, (check (padOf (x.2.2.1, x.2.2.2.2)) x.2.2.2.2).2]
  else if x.2.1.length < e * (check (padOf (x.2.2.1, x.2.2.2.2)) x.2.2.2.2).1 then
    false :: false :: bitEncode
      ((false, true :: x.2.1, x.2.2.1 ++ x.2.2.1, [], x.2.2.2.2) : CS)
  else false :: false :: bitEncode ((true, x.2.1, x.2.2.1, x.2.2.1, x.2.2.2.2) : CS)

/-- first state of the checker -/
private def chkInit (w : List Bool) : CS := (false, [], [true], [], w)

/-- states of the reducer: exponent, pad, input -/
private abbrev RS := List Bool × List Bool × List Bool

/-- first state of the reducer -/
private def redInit (w : List Bool) : RS := ([], [true], w)

/-- One round of the reducer: double the pad when the model has a state and some compiled query
is longer than the current exponent `x.1.length`; otherwise emit the output. -/
private noncomputable def redStep (x : RS) : List Bool :=
  if (decide (0 < (header (padOf ([], x.2.2)) x.2.2).1.1.length) &&
      (compiled (padOf ([], x.2.2)) x.2.2).2.any fun q => decide (x.1.length < q.length)) = true
  then false :: false :: bitEncode ((true :: x.1, x.2.1 ++ x.2.1, x.2.2) : RS)
  else true :: output (padOf (x.2.1, x.2.2)) (header (padOf ([], x.2.2)) x.2.2).1
    (compiled (padOf ([], x.2.2)) x.2.2)

end Alg

end

/-! ### Bounds on the pads -/

section

open MetaMathlibExt ComplexityTheory BitstringEncoding Computability CTLStar
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.DenseSAT.Converter (length_bitEncode_list)
open Cslib.LTL (Formula)

namespace Alg

variable {k n : ℕ}

private theorem length_padOf (x : List Bool × List Bool) : (padOf x).length =
    2000 * ((6 * x.1.length + 3 * x.2.length + 1) ^ 3 + 1) ^ 3 +
      2000 * (6 * x.1.length + 3 * x.2.length + 1 + 1) ^ 2 + 1 := by
  obtain ⟨a, b⟩ := x
  have : (bitEncode (a, b)).length = 6 * a.length + 3 * b.length + 1 := by
    rw [enc_pair, length_bitEncode_list, length_bitEncode_list]; ring
  rw [padOf, List.length_replicate, this]
  simp [padPoly]

private theorem two_pow_ones (i : ℕ) : ones (2 ^ i) ++ ones (2 ^ i) = ones (2 ^ (i + 1)) := by
  rw [ones, ← List.replicate_add, pow_succ, mul_two]

private theorem model_le (M : Model n k) : n + k + 2 ≤ (codeModel M).length := by
  simp only [codeModel, List.length_append, length_codeNat]; omega

private theorem cube_bound {x y X : ℕ} (hx : x ≤ X) (hy : y ≤ X) : x ^ 2 * y ≤ X ^ 3 := by
  calc x ^ 2 * y ≤ X ^ 2 * X := Nat.mul_le_mul (Nat.pow_le_pow_left hx 2) hy
    _ = X ^ 3 := by ring

private theorem pad_large (w v : List Bool) : 2000 * (w.length + 1) ^ 2 <
    (padOf (v, w)).length := by
  rw [length_padOf]
  have : (w.length + 1) ^ 2 ≤ (6 * v.length + 3 * w.length + 1 + 1) ^ 2 := by
    gcongr; omega
  simp only; omega

end Alg

end

/-! ### The checking machine -/

section

open MetaMathlibExt ComplexityTheory BitstringEncoding Computability CTLStar
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.DenseSAT.Converter (length_bitEncode_list)
open Cslib.LTL (Formula)

namespace Alg

variable {k n : ℕ}

private theorem length_CS (b : Bool) (i j l : ℕ) (w : List Bool) :
    (bitEncode ((b, ones i, ones j, ones l, w) : CS)).length =
      6 * i + 6 * j + 6 * l + 3 * w.length + 6 := by
  rw [enc_pair, enc_pair, enc_pair, enc_pair, length_bitEncode_list, length_bitEncode_list,
    length_bitEncode_list, length_bitEncode_list, PolyRaw.encode_bool]
  simp only [List.length_replicate, List.length_singleton]; ring

private theorem size_le_code (f : Formula (Fin k ⊕ ℕ)) : f.size ≤ (codeLTL f).length := by
  have h1 : (ops f).length ≤ (tL f).length := by
    induction f <;> simp [ops, tL] <;> omega
  rw [← length_ops]
  exact h1.trans (tL_bound f).1

private theorem checker_spec (e : ℕ) (he : 1 ≤ e) {P : Machine} {c d : ℕ}
    (h : Drives chkInit (chkStep e) P c d) (M : Model n k) (rows : List (List Bool))
    (hr : ∀ r ∈ rows, r.length = n) (f : Formula (Fin k ⊕ ℕ)) (s : Fin n) :
    ∃ T, Runs P (codeCheck M rows f s)
        [LTL.ModelChecking.checkB M.lts {s} (fun t a => valuation M rows t a = true) (.not f)] T ∧
      2 ^ (e * f.size) ≤ T ∧
      T ≤ 8 * (c * 40 ^ d) * ((codeCheck M rows f s).length + 1) ^ d *
        2 ^ (e * (d + 1) * f.size) := by
  set w := codeCheck M rows f s with hw
  set E := e * f.size with hE
  have hwl : n + f.size + 1 ≤ w.length := by
    have h1 := model_le M
    have h2 := size_le_code f
    have h3 : (codeLTL (.not f)).length = 3 + (codeLTL f).length := by
      simp [codeLTL, length_codeNat]
    simp only [hw, codeCheck, List.length_append, length_codeNat]; omega
  have hpad := pad_large w
  have hS : ∀ v, (check (padOf (v, w)) w).1 = f.size := fun v =>
    (check_eq M rows hr f s _ (hpad v)).1
  let st : ℕ → CS := fun i => if i ≤ E then (false, ones i, ones (2 ^ i), ones 0, w)
    else (true, ones E, ones (2 ^ E), ones (2 ^ E + E + 1 - i), w)
  have hN : 2 ^ E + E + 1 ≤ 3 * 2 ^ E := by
    have := Nat.lt_two_pow_self (n := E); omega
  obtain ⟨T, h1, h2, h3⟩ := h (2 ^ E + E + 1) (24 * (2 ^ E * (w.length + 1))) st w
    [LTL.ModelChecking.checkB M.lts {s} (fun t a => valuation M rows t a = true) (.not f)]
    (by simp [st, chkInit])
    (by
      intro i hi
      by_cases h1 : i < E
      · have e1 : st i = (false, ones i, ones (2 ^ i), ones 0, w) := by simp [st, h1.le]
        have e2 : st (i + 1) = (false, ones (i + 1), ones (2 ^ (i + 1)), ones 0, w) := by
          simp [st]; omega
        rw [e1, e2, chkStep]
        simp only [Bool.false_eq_true, ite_false, hS, List.length_replicate, ← hE, two_pow_ones]
        rw [ite_eq_left h1]; rfl
      · by_cases h2 : i = E
        · subst h2
          have e1 : st E = (false, ones E, ones (2 ^ E), ones 0, w) := by simp [st]
          have e2 : st (E + 1) = (true, ones E, ones (2 ^ E), ones (2 ^ E), w) := by
            simp only [st]; rw [ite_eq_right (by omega),
              show 2 ^ E + E + 1 - (E + 1) = 2 ^ E by omega]
          rw [e1, e2, chkStep]
          simp only [Bool.false_eq_true, ite_false, hS, List.length_replicate, ← hE]
          rw [ite_eq_right (by omega)]
        · have e1 : st i = (true, ones E, ones (2 ^ E), ones (2 ^ E + E + 1 - i), w) := by
            simp only [st]; rw [ite_eq_right (by omega)]
          have e2 : st (i + 1) =
              (true, ones E, ones (2 ^ E), ones (2 ^ E + E + 1 - (i + 1)), w) := by
            simp only [st]; rw [ite_eq_right (by omega)]
          rw [e1, e2, chkStep]
          simp only [ite_true, List.length_replicate]
          rw [ite_eq_left (by omega), ones, ones, ones, ones, List.drop_replicate]
          congr 5)
    (by
      have e1 : st (2 ^ E + E + 1) = (true, ones E, ones (2 ^ E), [], w) := by
        have : 0 < 2 ^ E := Nat.two_pow_pos E
        simp only [st]; rw [ite_eq_right (by omega), Nat.sub_self]; rfl
      rw [e1, chkStep]
      simp only [ite_true, List.length_nil, lt_self_iff_false, ite_false]
      have hQ := (check_eq M rows hr f s _ (hpad (ones (2 ^ E)))).2
        ((6 * 2 ^ E + 3 * w.length + 1) ^ 3) (by
          have h1 : 2 ^ f.size ≤ 2 ^ E := Nat.pow_le_pow_right (by norm_num)
            (by rw [hE]; exact Nat.le_mul_of_pos_left _ he)
          exact cube_bound (by omega) (by omega)) (by
          rw [length_padOf]; simp only [List.length_replicate]; omega)
      rw [hQ])
    (by
      intro i hi
      have h0 : 1 ≤ 2 ^ E := Nat.one_le_two_pow
      have h4 : 2 ^ E ≤ 2 ^ E * (w.length + 1) := Nat.le_mul_of_pos_right _ (by omega)
      have h5 : w.length + 1 ≤ 2 ^ E * (w.length + 1) := Nat.le_mul_of_pos_left _ (by omega)
      have h6 := Nat.lt_two_pow_self (n := E)
      by_cases h1 : i ≤ E
      · have e1 : st i = (false, ones i, ones (2 ^ i), ones 0, w) := by simp [st, h1]
        have : 2 ^ i ≤ 2 ^ E := Nat.pow_le_pow_right (by norm_num) h1
        rw [e1, length_CS]; omega
      · have e1 : st i = (true, ones E, ones (2 ^ E), ones (2 ^ E + E + 1 - i), w) := by
          simp only [st]; rw [ite_eq_right (by omega)]
        rw [e1, length_CS]; omega)
    (by
      have h5 : w.length + 1 ≤ 2 ^ E * (w.length + 1) :=
        Nat.le_mul_of_pos_left _ (Nat.two_pow_pos E)
      omega)
    (by
      have h5 : w.length + 1 ≤ 2 ^ E * (w.length + 1) :=
        Nat.le_mul_of_pos_left _ (Nat.two_pow_pos E)
      simp only [List.length_singleton]; omega)
  refine ⟨T, h1, by omega, h3.trans ?_⟩
  have h5 : w.length + 1 ≤ 2 ^ E * (w.length + 1) :=
    Nat.le_mul_of_pos_left _ (Nat.two_pow_pos E)
  calc (2 ^ E + E + 1 + 2) * (c * (24 * (2 ^ E * (w.length + 1)) + 2) ^ d)
      ≤ (4 * 2 ^ E * 2) * (c * (40 * (2 ^ E * (w.length + 1))) ^ d) := by
        gcongr <;> omega
    _ = 8 * (c * 40 ^ d) * (w.length + 1) ^ d * (2 ^ E * (2 ^ E) ^ d) := by
        rw [mul_pow, mul_pow]; ring
    _ = _ := by
        rw [← pow_mul, ← pow_add]
        congr 2
        rw [hE]; ring

end Alg

end

/-! ### The reducing machine -/

section

open MetaMathlibExt ComplexityTheory BitstringEncoding Computability CTLStar
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.DenseSAT.Converter (length_bitEncode_list)
open Cslib.LTL (Formula)

namespace Alg

variable {k n : ℕ}

private theorem length_codeOutput (M : Model n k) (φ : StateFormula (Fin k)) (X : ℕ)
    (hX : n + k + stateSize φ + 1 ≤ X) :
    (codeOutput M (reduce M φ)).length ≤ 21 * X ^ 3 := by
  obtain ⟨h1, -, -⟩ := reduce_main M φ
  have hsz := (state_main M (stateSize φ + 1) φ ⟨.top, [], []⟩ le_rfl
    ⟨rfl, by simp, by simp, by simp⟩).2.2.1
  change (reduce M φ).formula.size ≤ stateSize φ at hsz
  set r := reduce M φ
  have hc : r.queries.length ≤ stateSize φ := by simpa using h1.count
  have hg := h1.good
  have hlen := hg.len
  have b1 : (codeLTL r.formula).length ≤ X * (9 * X) :=
    (length_codeLTL _ _ h1.refs).trans (Nat.mul_le_mul (by omega) (by omega))
  have b2 : (r.queries.map codeLTL).flatten.length ≤ X * (X * (9 * X)) := by
    rw [List.length_flatten, List.map_map]
    refine (List.sum_le_length_nsmul _ (X * (9 * X)) fun x hx => ?_).trans ?_
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hq
      have := hg.size _ hq
      exact (length_codeLTL _ _ (hg.spec i hi).1).trans (Nat.mul_le_mul (by omega) (by omega))
    · rw [List.length_map, smul_eq_mul]
      exact Nat.mul_le_mul_right _ (by omega)
  have b3 : r.rows.flatten.length ≤ X * X := by
    rw [rows_bits r.rows hg.row, length_bits, length_prs, List.length_range, List.length_range]
    exact Nat.mul_le_mul (by omega) (by omega)
  have c1 : 1 ≤ X := by omega
  have c2 : X ≤ X ^ 3 := Nat.le_self_pow (by norm_num) _
  have c3 : X ^ 2 ≤ X ^ 3 := Nat.pow_le_pow_right c1 (by norm_num)
  have e1 : X * (9 * X) = 9 * X ^ 2 := by ring
  have e2 : X * (X * (9 * X)) = 9 * X ^ 3 := by ring
  have e3 : X * X = X ^ 2 := by ring
  rw [e2] at b2
  rw [e1] at b1
  rw [e3] at b3
  simp only [codeOutput, List.length_append, List.length_ofFn, length_codeNat]
  omega

private theorem exists_max (l : List ℕ) : ∃ S, (∀ q ∈ l, q ≤ S) ∧ ∀ i < S, ∃ q ∈ l, i < q := by
  induction l with
  | nil => exact ⟨0, by simp, by simp⟩
  | cons a l ih =>
    obtain ⟨S, h1, h2⟩ := ih
    refine ⟨max a S, ?_, fun i hi => ?_⟩
    · intro q hq
      rcases List.mem_cons.1 hq with rfl | hq
      · exact le_max_left _ _
      · exact (h1 q hq).trans (le_max_right _ _)
    · rcases lt_max_iff.1 hi with h | h
      · exact ⟨a, by simp, h⟩
      · obtain ⟨q, hq, h⟩ := h2 i h
        exact ⟨q, by simp [hq], h⟩

/-- the number of doublings of the reducer -/
private theorem exists_rounds (r : Reduction n k) : ∃ S, (n = 0 ∨ ∀ q ∈ r.queries, q.size ≤ S) ∧
    (∀ i < S, 0 < n ∧ ∃ q ∈ r.queries, i < q.size) ∧
    (S = 0 ∨ 0 < n ∧ ∃ q ∈ r.queries, S ≤ q.size) := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · exact ⟨0, .inl hn, by simp, .inl rfl⟩
  · obtain ⟨S, h1, h2⟩ := exists_max (r.queries.map Formula.size)
    have h3 : ∀ i < S, ∃ q ∈ r.queries, i < q.size := fun i hi => by
      obtain ⟨_, hq, h⟩ := h2 i hi
      obtain ⟨q, hq', rfl⟩ := List.mem_map.1 hq
      exact ⟨q, hq', h⟩
    refine ⟨S, .inr fun q hq => h1 _ (List.mem_map_of_mem hq), fun i hi => ⟨hn, h3 i hi⟩, ?_⟩
    rcases Nat.eq_zero_or_pos S with hS | hS
    · exact .inl hS
    · obtain ⟨q, hq, h⟩ := h3 (S - 1) (by omega)
      exact .inr ⟨hn, q, hq, by omega⟩

private theorem length_RS (i j : ℕ) (w : List Bool) :
    (bitEncode ((ones i, ones j, w) : RS)).length = 6 * i + 6 * j + 3 * w.length + 2 := by
  rw [enc_pair, enc_pair, length_bitEncode_list, length_bitEncode_list, length_bitEncode_list]
  simp only [List.length_replicate]; ring

private theorem reducer_spec {P : Machine} {c d : ℕ} (h : Drives redInit redStep P c d)
    (M : Model n k)
    (φ : StateFormula (Fin k)) : ∃ S T,
      Runs P (codeModel M ++ codeState φ) (codeOutput M (reduce M φ)) T ∧
      T ≤ 2 * (c * 102 ^ d) * (((codeModel M ++ codeState φ).length + 1) ^ 3) ^ d *
        2 ^ ((d + 1) * S) ∧
      (S = 0 ∨ 0 < n ∧ ∃ q ∈ (reduce M φ).queries, S ≤ q.size) := by
  set r := reduce M φ with hr
  set w := codeModel M ++ codeState φ with hw
  have hpad := pad_large w
  obtain ⟨E, V, hH, hE, hV⟩ := header_eq M (padOf ([], w)) (codeState φ) (by
    have := hpad []
    rw [← hw]; omega)
  rw [← hw] at hH
  have hm := model_le M
  have hs := (state_code φ).1
  have hwl : w.length = (codeModel M).length + (codeState φ).length := by
    rw [hw, List.length_append]
  have hc : compiled (padOf ([], w)) w = (ops r.formula, r.queries.map ops) := by
    have hl : (codeState φ).length ≤ w.length := by omega
    have hb := flat_bound (tS φ)
    rw [← code_tS] at hb
    have h5 : toks (padOf ([], w)) (codeState φ) = tS φ := by
      have h6 : 5 * ((codeState φ).length + 1) ^ 2 < (padOf ([], w)).length := by
        have h7 : ((codeState φ).length + 1) ^ 2 ≤ (w.length + 1) ^ 2 := by gcongr
        have := hpad []
        omega
      rw [code_tS] at h6 ⊢
      exact toks_codes _ _ h6
    rw [compiled, hH, h5]
    exact comp_state M φ _ w.length (hb.1.trans hl) (fun t ht => (hb.2 t ht).trans hl) (hpad [])
  obtain ⟨S, hS1, hS2, hS3⟩ := exists_rounds r
  have hpos : ∀ u v : List Bool, (0 < n ∧ ∃ q ∈ r.queries, u.length < q.size) →
      redStep (u, v, w) = false :: false :: bitEncode ((true :: u, v ++ v, w) : RS) := by
    intro u v hu
    simp only [redStep, hH, hc]
    exact ite_eq_left (by simpa [length_ops] using hu)
  have hneg : ∀ u v : List Bool, ¬ (0 < n ∧ ∃ q ∈ r.queries, u.length < q.size) →
      redStep (u, v, w) = true :: output (padOf (v, w)) (List.range n, E, V)
        (ops r.formula, r.queries.map ops) := by
    intro u v hu
    simp only [redStep, hH, hc]
    exact ite_eq_right (by simpa [length_ops] using hu)
  have hX0 : 1 ≤ 2 ^ S := Nat.one_le_two_pow
  have hX1 : w.length + 1 ≤ (w.length + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
  have hX2 : (w.length + 1) ^ 3 ≤ 2 ^ S * (w.length + 1) ^ 3 := Nat.le_mul_of_pos_left _ (by omega)
  have hX3 : 2 ^ S ≤ 2 ^ S * (w.length + 1) ^ 3 := Nat.le_mul_of_pos_right _ (by omega)
  have hS4 : S < 2 ^ S := Nat.lt_two_pow_self
  obtain ⟨T, h1, -, h3⟩ := h S (100 * (2 ^ S * (w.length + 1) ^ 3))
    (fun i => (ones i, ones (2 ^ i), w)) w (codeOutput M r) (by simp [redInit])
    (by
      intro i hi
      rw [hpos _ _ (by simpa using hS2 i hi), two_pow_ones]
      rfl)
    (by
      have hn : ¬ (0 < n ∧ ∃ q ∈ r.queries, (ones S).length < q.size) := by
        rintro ⟨hn, q, hq, h⟩
        rw [List.length_replicate] at h
        have := (hS1.resolve_left (by omega)) q hq
        omega
      rw [hneg _ _ hn]
      congr 1
      refine output_eq M φ _ E V hE hV ((6 * 2 ^ S + 3 * w.length + 1) ^ 3) (fun q hq => ?_) ?_ ?_
      · rcases hS1 with h0 | h0
        · exact .inr h0
        · left
          have h1 := h0 q hq
          have h2 : 2 ^ q.size ≤ 2 ^ S := Nat.pow_le_pow_right (by norm_num) h1
          exact cube_bound (by omega) (by omega)
      · rw [length_padOf]; simp only [List.length_replicate]; omega
      · have h1 : (n + k + stateSize φ + 1) ^ 2 ≤ (w.length + 1) ^ 2 := by gcongr; omega
        have := hpad (ones (2 ^ S))
        omega)
    (by
      intro i hi
      have : 2 ^ i ≤ 2 ^ S := Nat.pow_le_pow_right (by norm_num) hi
      rw [length_RS]; omega)
    (by omega)
    (by
      have := length_codeOutput M φ (w.length + 1) (by omega)
      rw [← hr] at this
      omega)
  refine ⟨S, T, h1, h3.trans ?_, hS3⟩
  calc (S + 2) * (c * (100 * (2 ^ S * (w.length + 1) ^ 3) + 2) ^ d)
      ≤ (2 * 2 ^ S) * (c * (102 * (2 ^ S * (w.length + 1) ^ 3)) ^ d) := by gcongr <;> omega
    _ = 2 * (c * 102 ^ d) * ((w.length + 1) ^ 3) ^ d * (2 ^ S * (2 ^ S) ^ d) := by
        rw [mul_pow, mul_pow]; ring
    _ = _ := by
        have e : 2 ^ S * (2 ^ S) ^ d = 2 ^ ((d + 1) * S) := by
          rw [← pow_mul, ← pow_add]
          congr 1
          ring
        rw [e]

end Alg

end

/-! ### Existence of the machines -/

section

open MetaMathlibExt ComplexityTheory BitstringEncoding Computability CTLStar
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.LTL (Formula)

namespace Alg

variable {k n : ℕ}

private theorem poly_le (p : Polynomial ℕ) : ∃ c d : ℕ, ∀ x, p.eval x ≤ c * (x + 1) ^ d := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨c, d, h⟩ := hp
    obtain ⟨c', d', h'⟩ := hq
    refine ⟨c + c', d + d', fun x => ?_⟩
    have h1 : (x + 1) ^ d ≤ (x + 1) ^ (d + d') := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : (x + 1) ^ d' ≤ (x + 1) ^ (d + d') := Nat.pow_le_pow_right (by omega) (by omega)
    rw [Polynomial.eval_add, add_mul]
    exact add_le_add ((h x).trans (Nat.mul_le_mul_left _ h1))
      ((h' x).trans (Nat.mul_le_mul_left _ h2))
  | monomial d c =>
    refine ⟨c, d, fun x => ?_⟩
    rw [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

/-- The tagged driver of a step function on decoded states. -/
private def drive {α : Type} [BitstringEncoding α] (init : List Bool → α) (g : α → List Bool)
    (x : List Bool) : List Bool :=
  if x.getD 0 false = true then false :: false :: bitEncode (init (x.drop 1))
  else (bitDecode (α := α) (x.drop 1)).elim [] g

private theorem drive_poly {α : Type} [BitstringEncoding α] (hc : PolyCanonical α)
    (hd : PolyDecodable α)
    {init : List Bool → α} (hi : PolyRaw init) {g : α → List Bool} (hg : PolyRaw g) :
    IsPolyTime (drive init g) := by
  have h1 : PolyRaw fun x : List Bool => x.drop 1 := Raw.drop' PolyRaw.id (PolyRaw.const 1)
  have h2 := PolyRaw.of_bits (PolyRaw.decodeElim hc hd hg [])
  exact PolyRaw.isPolyTime (Raw.ite' (Raw.getD' PolyRaw.id (PolyRaw.const 0) false)
    ((PolyRaw.const false).cons ((PolyRaw.const false).cons (Raw.encode' (h1.comp hi))))
    (h1.comp h2))

/-- **Machine of a loop on encoded states.** -/
private theorem machine_of {α : Type} [BitstringEncoding α] (hc : PolyCanonical α)
    (hd : PolyDecodable α)
    {init : List Bool → α} (hi : PolyRaw init) {g : α → List Bool} (hg : PolyRaw g) :
    ∃ (P : Machine) (c d : ℕ), Drives init g P c d := by
  obtain ⟨P, p, h⟩ := Loop.loop_machine (drive_poly hc hd hi hg)
  obtain ⟨c, d, hp⟩ := poly_le p
  refine ⟨P, c, d, fun N L s w out h0 h1 h2 h3 h4 h5 => ?_⟩
  have hdec : ∀ a : α, drive init g (false :: bitEncode a) = g a := fun a => by
    simp [drive, bitDecode_bitEncode]
  obtain ⟨T, r, hN, hT⟩ := h (N + 1) (L + 1)
    (fun i => match i with | 0 => true :: w | i + 1 => false :: bitEncode (s i)) w out rfl
    (by
      intro i hi
      cases i with
      | zero => simp [drive, h0]
      | succ i => simp only [hdec]; exact h1 i (by omega))
    (by simp only [hdec]; exact h2)
    (by
      intro i hi
      cases i with
      | zero => simp only [List.length_cons]; omega
      | succ i => have := h3 i (by omega); simp only [List.length_cons]; omega)
    (by omega)
  refine ⟨T, r, by omega, hT.trans ?_⟩
  exact Nat.mul_le_mul_left _ (hp _)

private theorem r_padOf {α : Type} [BitstringEncoding α] {a b : α → List Bool} (ha : PolyRaw a)
    (hb : PolyRaw b) : PolyRaw fun x => padOf (a x, b x) :=
  (ha.pair hb).comp (PolyRaw.replicateLength padPoly)

private theorem r_mulc {α : Type} [BitstringEncoding α] {f : α → ℕ} (hf : PolyRaw f) (e : ℕ) :
    PolyRaw fun x => e * f x := by
  induction e with
  | zero => exact (PolyRaw.const 0).congr fun a => by simp
  | succ e ih => exact (Raw.add' ih hf).congr fun a => by ring

private theorem r_chkStep (e : ℕ) : PolyRaw (chkStep e) := by
  have b : PolyRaw fun x : CS => x.1 := Raw.fst' PolyRaw.id
  have u : PolyRaw fun x : CS => x.2.1 := Raw.fst' (Raw.snd' PolyRaw.id)
  have v : PolyRaw fun x : CS => x.2.2.1 := Raw.fst' (Raw.snd' (Raw.snd' PolyRaw.id))
  have c : PolyRaw fun x : CS => x.2.2.2.1 := Raw.fst' (Raw.snd' (Raw.snd' (Raw.snd' PolyRaw.id)))
  have w : PolyRaw fun x : CS => x.2.2.2.2 := Raw.snd' (Raw.snd' (Raw.snd' (Raw.snd' PolyRaw.id)))
  have h := r_check (r_padOf v w) w
  have ff : ∀ {f : CS → CS}, PolyRaw f → PolyRaw fun x => false :: false :: bitEncode (f x) :=
    fun hf => (PolyRaw.const false).cons ((PolyRaw.const false).cons (Raw.encode' hf))
  unfold chkStep
  exact Raw.ite' b (Raw.itel (PolyRaw.const 0) (Raw.length' c)
    (ff ((PolyRaw.const true).pair (u.pair (v.pair ((Raw.drop' c (PolyRaw.const 1)).pair w)))))
    ((PolyRaw.const true).cons ((Raw.snd' h).cons PolyRaw.nil)))
    (Raw.itel (Raw.length' u) (r_mulc (Raw.fst' h) e)
      (ff ((PolyRaw.const false).pair (((PolyRaw.const true).cons u).pair ((v.append v).pair
        ((PolyRaw.const []).pair w)))))
      (ff ((PolyRaw.const true).pair (u.pair (v.pair (v.pair w))))))

private theorem canW : PolyCanonical (List Bool) := polyCanonical_list polyCanonical_bool
private theorem decW : PolyDecodable (List Bool) := polyDecodable_list polyDecodable_bool

private theorem chk_machine (e : ℕ) : ∃ (P : Machine) (c d : ℕ), Drives chkInit
    (chkStep e) P c d := by
  have hi : PolyRaw fun w : List Bool => ((false, [], [true], [], w) : CS) :=
    (PolyRaw.const false).pair ((PolyRaw.const []).pair ((PolyRaw.const [true]).pair
      ((PolyRaw.const []).pair PolyRaw.id)))
  exact machine_of
    (polyCanonical_prod polyCanonical_bool (polyCanonical_prod canW (polyCanonical_prod canW
      (polyCanonical_prod canW canW))))
    (polyDecodable_prod polyDecodable_bool (polyDecodable_prod decW (polyDecodable_prod decW
      (polyDecodable_prod decW decW)))) hi (r_chkStep e)

private theorem r_redStep : PolyRaw redStep := by
  have u : PolyRaw fun x : RS => x.1 := Raw.fst' PolyRaw.id
  have v : PolyRaw fun x : RS => x.2.1 := Raw.fst' (Raw.snd' PolyRaw.id)
  have w : PolyRaw fun x : RS => x.2.2 := Raw.snd' (Raw.snd' PolyRaw.id)
  have p0 : PolyRaw fun x : RS => padOf ([], x.2.2) := r_padOf (PolyRaw.const []) w
  have hH := Raw.fst' (r_header p0 w)
  have hc := r_compiled p0 w
  unfold redStep
  refine Raw.ite' (Raw.and' (Raw.lt' (PolyRaw.const 0) (Raw.length' (Raw.fst' hH)))
    (Raw.any' (Raw.snd' hc) (Raw.lt' (Raw.length' ((Raw.fst' PolyRaw.id).comp u))
      (Raw.length' (Raw.snd' PolyRaw.id))))) ?_ ?_
  · exact (PolyRaw.const false).cons ((PolyRaw.const false).cons
      (Raw.encode' (((PolyRaw.const true).cons u).pair ((v.append v).pair w))))
  · exact (PolyRaw.const true).cons (r_output (r_padOf v w) hH hc)

private theorem red_machine : ∃ (P : Machine) (c d : ℕ), Drives redInit redStep P c d :=
  machine_of (polyCanonical_prod canW (polyCanonical_prod canW canW))
    (polyDecodable_prod decW (polyDecodable_prod decW decW))
    ((PolyRaw.const []).pair ((PolyRaw.const [true]).pair PolyRaw.id)) r_redStep

end Alg

end

/-! ### Running times -/

section

open MetaMathlibExt ComplexityTheory BitstringEncoding Computability CTLStar
open Cslib.Complexity.PolynomialEncoding
open Cslib.LTL (Formula)

namespace Alg

variable {k n : ℕ}

private theorem size_pos (f : Formula (Fin k ⊕ ℕ)) : 1 ≤ f.size := by cases f <;> simp
    [Formula.size]

private theorem length_codeCheck (M : Model n k) (rows : List (List Bool))
    (hr : ∀ r ∈ rows, r.length = n)
    (f : Formula (Fin k ⊕ ℕ)) (hf : referencesBefore rows.length f) (s : Fin n) :
    (codeCheck M rows f s).length + 1 ≤
      40 * f.size * ((codeModel M).length + n * rows.length + 1) := by
  have h1 := length_codeLTL _ f hf
  have h2 := model_le M
  have h3 := size_pos f
  have h4 := s.2
  have h5 : rows.length ≤ n * rows.length := Nat.le_mul_of_pos_left _ (by omega)
  have h6 : rows.flatten.length = n * rows.length := by
    rw [rows_bits rows hr, length_bits, length_prs, List.length_range, List.length_range, mul_comm]
  set Y := (codeModel M).length + n * rows.length + 1 with hY
  have h7 : f.size * (2 * k + 2 * rows.length + 9) ≤ f.size * (9 * Y) :=
    Nat.mul_le_mul_left _ (by omega)
  have h8 : Y ≤ f.size * Y := Nat.le_mul_of_pos_left _ h3
  have e1 : f.size * (9 * Y) = 9 * (f.size * Y) := by ring
  have e2 : 40 * f.size * Y = 40 * (f.size * Y) := by ring
  rw [e1] at h7
  rw [e2]
  simp only [codeCheck, codeLTL, List.length_append, length_codeNat, h6]
  omega

/-- The bound on one check. -/
private theorem check_time (M : Model n k) (rows : List (List Bool)) (hr : ∀ r ∈ rows, r.length = n)
    (f : Formula (Fin k ⊕ ℕ)) (hf : referencesBefore rows.length f) (s : Fin n) (a d e : ℕ) :
    a * ((codeCheck M rows f s).length + 1) ^ d * 2 ^ (e * f.size) ≤
      a * 40 ^ d * ((codeModel M).length + n * rows.length + 1) ^ d * 2 ^ ((e + d) * f.size) := by
  set Y := (codeModel M).length + n * rows.length + 1 with hY
  calc a * ((codeCheck M rows f s).length + 1) ^ d * 2 ^ (e * f.size)
      ≤ a * (40 * 2 ^ f.size * Y) ^ d * 2 ^ (e * f.size) := by
        gcongr
        refine (length_codeCheck M rows hr f hf s).trans ?_
        gcongr
        exact Nat.lt_two_pow_self.le
    _ = a * 40 ^ d * Y ^ d * (2 ^ (f.size * d) * 2 ^ (e * f.size)) := by
        rw [mul_pow, mul_pow, ← pow_mul]; ring
    _ = _ := by
        rw [← pow_add]
        congr 2
        ring

private theorem length_input (M : Model n k) (φ : StateFormula (Fin k)) :
    (codeModel M ++ codeState φ).length + 1 ≤
      8 * (((codeModel M).length + 1) * (stateSize φ + 1)) := by
  have h1 := (state_code φ).2
  have h2 := model_le M
  have h3 : stateSize φ * (k + 8) ≤ stateSize φ * (8 * ((codeModel M).length + 1)) :=
    Nat.mul_le_mul_left _ (by omega)
  have e : 8 * (((codeModel M).length + 1) * (stateSize φ + 1)) =
      stateSize φ * (8 * ((codeModel M).length + 1)) + 8 * ((codeModel M).length + 1) := by ring
  rw [e, List.length_append]
  omega

/-- The reduction from CTL* to LTL runs on finite stack machines in the stated time. -/
private theorem main_of (hchk : ∀ e, ∃ (P : Machine) (c d : ℕ), Drives chkInit (chkStep e) P c d)
    (hred : ∃ (P : Machine) (c d : ℕ), Drives redInit redStep P c d) :
    ∃ (checker reducer : Machine) (C d e : ℕ), 0 < C ∧ 0 < e ∧
      ∀ (n k : ℕ) (M : Model n k) (φ : StateFormula (Fin k)),
        let r := reduce M φ
        ∃ (time : ℕ) (checkTime : Fin r.queries.length → Fin n → ℕ),
          Runs reducer (codeModel M ++ codeState φ) (codeOutput M r) time ∧
          (∀ (i : Fin r.queries.length) (s : Fin n),
            Runs checker (codeCheck M (r.rows.take i.val) (r.queries.get i) s)
              [LTL.ModelChecking.checkB M.lts {s}
                (fun t a => valuation M (r.rows.take i.val) t a = true)
                (.not (r.queries.get i))] (checkTime i s) ∧
            checkTime i s ≤ C * ((codeModel M).length + n * i.val + 1) ^ d *
              2 ^ (e * (r.queries.get i).size)) ∧
          time ≤ C * ((codeModel M).length + 1) ^ d * (stateSize φ + 1) ^ d +
            C * (List.ofFn fun i : Fin r.queries.length =>
              (List.ofFn fun s : Fin n => checkTime i s).sum).sum ∧
          time ≤ C * ((codeModel M).length + 1) ^ d * 2 ^ (e * stateSize φ) := by
  obtain ⟨R, cr, dr, hR⟩ := hred
  obtain ⟨K, cc, dc, hK⟩ := hchk (2 * (dr + 1))
  set A := 8 * (cc * 40 ^ dc) * 40 ^ dc with hA
  set B := 2 * (cr * 102 ^ dr) * 512 ^ dr with hB
  refine ⟨K, R, A + B ^ 2 + B * 2 ^ (dr + 1) + 1, dc + 6 * dr,
    2 * (dr + 1) * (dc + 1) + dc + (4 * dr + 1), by omega, by omega, fun n k M φ => ?_⟩
  intro r
  obtain ⟨h1, -, -⟩ := reduce_main M φ
  have hg := h1.good
  have hstep : ∀ (i : Fin r.queries.length) (s : Fin n), ∃ T,
      Runs K (codeCheck M (r.rows.take i.val) (r.queries.get i) s)
        [LTL.ModelChecking.checkB M.lts {s}
          (fun t a => valuation M (r.rows.take i.val) t a = true) (.not (r.queries.get i))] T ∧
      2 ^ (2 * (dr + 1) * (r.queries.get i).size) ≤ T ∧
      T ≤ A * ((codeModel M).length + n * i.val + 1) ^ dc *
        2 ^ ((2 * (dr + 1) * (dc + 1) + dc) * (r.queries.get i).size) := by
    intro i s
    have hrow : ∀ x ∈ r.rows.take i.val, x.length = n :=
      fun x hx => hg.row x (List.mem_of_mem_take hx)
    have hi : (r.rows.take i.val).length = i.val := by
      have h2 : r.rows.length = r.queries.length := hg.len
      have h3 := i.2
      rw [List.length_take]; omega
    obtain ⟨T, t1, t2, t3⟩ := checker_spec (2 * (dr + 1)) (by omega) hK M _ hrow
      (r.queries.get i) s
    refine ⟨T, t1, t2, t3.trans ?_⟩
    have := check_time M _ hrow (r.queries.get i) (by rw [hi]; exact (hg.spec i.val i.2).1) s
      (8 * (cc * 40 ^ dc)) dc (2 * (dr + 1) * (dc + 1))
    rw [hi] at this
    exact this
  choose checkTime hc1 hc2 hc3 using hstep
  obtain ⟨S, T, t1, t2, t3⟩ := reducer_spec hR M φ
  set W := (codeModel M).length + 1 with hW
  set F := stateSize φ + 1 with hF
  have hW1 : 1 ≤ W := by omega
  have hF1 : 1 ≤ F := by omega
  have hT : T ≤ B * W ^ (3 * dr) * F ^ (3 * dr) * 2 ^ ((dr + 1) * S) := by
    refine t2.trans ?_
    calc 2 * (cr * 102 ^ dr) * (((codeModel M ++ codeState φ).length + 1) ^ 3) ^ dr *
          2 ^ ((dr + 1) * S)
        ≤ 2 * (cr * 102 ^ dr) * ((8 * (W * F)) ^ 3) ^ dr * 2 ^ ((dr + 1) * S) := by
          gcongr
          exact length_input M φ
      _ = _ := by
          rw [mul_pow, mul_pow, mul_pow, mul_pow, ← pow_mul W, ← pow_mul F, hB]
          norm_num
          ring
  refine ⟨T, checkTime, t1, fun i s => ⟨hc1 i s, (hc3 i s).trans ?_⟩, ?_, ?_⟩
  · have e1 : dc ≤ dc + 6 * dr := by omega
    have e2 : 2 * (dr + 1) * (dc + 1) + dc ≤ 2 * (dr + 1) * (dc + 1) + dc + (4 * dr + 1) := by
      omega
    have e3 : A ≤ A + B ^ 2 + B * 2 ^ (dr + 1) + 1 := by omega
    exact Nat.mul_le_mul (Nat.mul_le_mul e3 (Nat.pow_le_pow_right (by omega) e1))
      (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ e2))
  · set Z := (List.ofFn fun i : Fin r.queries.length =>
      (List.ofFn fun s : Fin n => checkTime i s).sum).sum with hZ
    have ha : (B * W ^ (3 * dr) * F ^ (3 * dr)) ^ 2 ≤
        (A + B ^ 2 + B * 2 ^ (dr + 1) + 1) * W ^ (dc + 6 * dr) * F ^ (dc + 6 * dr) := by
      calc (B * W ^ (3 * dr) * F ^ (3 * dr)) ^ 2 = B ^ 2 * W ^ (6 * dr) * F ^ (6 * dr) := by
            rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]
            congr 2 <;> ring
        _ ≤ _ := by
            gcongr <;> omega
    generalize B * W ^ (3 * dr) * F ^ (3 * dr) = a at hT ha
    rcases t3 with rfl | ⟨hn, q, hq, hS⟩
    · rw [mul_zero, pow_zero, mul_one] at hT
      have : a ≤ a ^ 2 := Nat.le_self_pow two_ne_zero _
      exact (hT.trans (this.trans ha)).trans (Nat.le_add_right _ _)
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hq
      have hb : (2 ^ ((dr + 1) * S)) ^ 2 ≤ Z := by
        calc (2 ^ ((dr + 1) * S)) ^ 2 = 2 ^ (2 * (dr + 1) * S) := by
              rw [← pow_mul]; congr 1; ring
          _ ≤ 2 ^ (2 * (dr + 1) * (r.queries.get ⟨i, hi⟩).size) :=
              Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ hS)
          _ ≤ checkTime ⟨i, hi⟩ ⟨0, hn⟩ := hc2 _ _
          _ ≤ (List.ofFn fun s : Fin n => checkTime ⟨i, hi⟩ s).sum :=
              List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_ofFn.2 ⟨_, rfl⟩)
          _ ≤ Z := List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_ofFn.2 ⟨_, rfl⟩)
      generalize 2 ^ ((dr + 1) * S) = b at hT hb
      have h2 : a * b ≤ a ^ 2 + b ^ 2 := by
        rcases le_total a b with h | h <;> nlinarith
      have h3 : Z ≤ (A + B ^ 2 + B * 2 ^ (dr + 1) + 1) * Z :=
        Nat.le_mul_of_pos_left _ (by omega)
      omega
  · have hS : S ≤ stateSize φ + 1 := by
      rcases t3 with rfl | ⟨-, q, hq, hS⟩
      · omega
      · exact hS.trans (hg.size q hq)
    have hF2 : F ≤ 2 ^ stateSize φ := Nat.lt_two_pow_self
    calc T ≤ B * W ^ (3 * dr) * F ^ (3 * dr) * 2 ^ ((dr + 1) * S) := hT
      _ ≤ B * W ^ (3 * dr) * (2 ^ stateSize φ) ^ (3 * dr) * 2 ^ ((dr + 1) * (stateSize φ + 1)) := by
          gcongr
      _ = B * 2 ^ (dr + 1) * W ^ (3 * dr) * 2 ^ ((4 * dr + 1) * stateSize φ) := by
          have e1 : (dr + 1) * (stateSize φ + 1) = (dr + 1) * stateSize φ + (dr + 1) := by ring
          have e2 : (4 * dr + 1) * stateSize φ =
              stateSize φ * (3 * dr) + (dr + 1) * stateSize φ := by ring
          rw [e1, e2, pow_add, pow_add, ← pow_mul]; ring
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (by omega)
          (Nat.pow_le_pow_right (by omega) (by omega)))
          (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ (by omega)))

end Alg

end

open CTLStar

/-- **CTL* model checking by reduction to LTL.** On every finite total Kripke structure,
postorder abstraction terminates, leaves a propositional formula, and computes exactly
the states satisfying the input. Fresh rows contain precisely the existential answers to
the recorded LTL queries, and every query uses only earlier fresh propositions.

There are uniform finite stack machines for the reduction and its universal LTL checks.
Their exact halting times are polynomial in the explicit model size and exponential in
the CTL* syntax-tree size. The reduction's time is bounded by polynomial bookkeeping plus
the sum of the actual LTL-check times, with at most one batch of checks per state-subformula
occurrence. The finite proposition alphabet enumerates the input's relevant propositions;
it is a finite presentation, not a restriction on an ambient atom universe.

Source for the CTL* syntax and semantics and the path quantifiers: T. Willemse, *Algorithms for
Model Checking (2IW55)*, Lecture 1, “The temporal logics CTL*, CTL and LTL: syntax and
semantics”, Eindhoven University of Technology, 2008,
https://www.win.tue.nl/%7Etimw/teaching/amc/2008/week1.pdf.
The reduction combines the fresh-atom abstraction lemma with effective LTL model checking. -/
public theorem ctlstar_model_checking_wanted :
    ∃ (checker reducer : Machine) (C d e : ℕ), 0 < C ∧ 0 < e ∧
      ∀ (n k : ℕ) (M : Model n k) (φ : StateFormula (Fin k)), CTL.Serial M.lts →
        let r := reduce M φ
        propositional r.formula ∧ referencesBefore r.rows.length r.formula ∧
        r.rows.length = r.queries.length ∧ r.queries.length ≤ stateSize φ ∧
        (∀ row ∈ r.rows, row.length = n) ∧
        (∀ i : Fin r.queries.length,
          referencesBefore i.val (r.queries.get i) ∧
          (r.queries.get i).size ≤ stateSize φ + 1 ∧
          ∀ s : Fin n, (r.rows.getD i.val []).getD s.val false =
            existsB M.lts (valuation M (r.rows.take i.val)) (r.queries.get i) s) ∧
        (∀ s : Fin n, evalLabels (valuation M r.rows s) r.formula = true ↔
          StateSat M.lts (fun t a => M.label t a = true) φ s) ∧
        ∃ (time : ℕ) (checkTime : Fin r.queries.length → Fin n → ℕ),
          Runs reducer (codeModel M ++ codeState φ) (codeOutput M r) time ∧
          (∀ (i : Fin r.queries.length) (s : Fin n),
            Runs checker (codeCheck M (r.rows.take i.val) (r.queries.get i) s)
              [LTL.ModelChecking.checkB M.lts {s}
                (fun t a => valuation M (r.rows.take i.val) t a = true)
                (.not (r.queries.get i))] (checkTime i s) ∧
            checkTime i s ≤ C * ((codeModel M).length + n * i.val + 1) ^ d *
              2 ^ (e * (r.queries.get i).size)) ∧
          time ≤ C * ((codeModel M).length + 1) ^ d * (stateSize φ + 1) ^ d +
            C * (List.ofFn fun i : Fin r.queries.length =>
              (List.ofFn fun s : Fin n => checkTime i s).sum).sum ∧
          time ≤ C * ((codeModel M).length + 1) ^ d * 2 ^ (e * stateSize φ) := by
  obtain ⟨checker, reducer, C, d, e, hC, he, h⟩ := Alg.main_of Alg.chk_machine Alg.red_machine
  refine ⟨checker, reducer, C, d, e, hC, he, fun n k M φ _ => ?_⟩
  intro r
  obtain ⟨h1, h2, h3⟩ := reduce_main M φ
  have hg := h1.good
  exact ⟨h2, h1.refs, hg.len, by simpa using h1.count, hg.row, fun i =>
    ⟨(hg.spec i.val i.isLt).1, hg.size _ (List.get_mem _ i), (hg.spec i.val i.isLt).2⟩, h3,
    h n k M φ⟩

end Cslib.CTLStarModelCheckingWanted
