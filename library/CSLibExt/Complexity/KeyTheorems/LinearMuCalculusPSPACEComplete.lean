/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Computability.Complexity
public import MathlibExt.Computability.BinaryNatEncoding
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.Complexity.Classes
public import CSLibExt.Logics.Modal.LinearMuCalculus
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.Savitch
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Machines.Turing.MultiTape.TimeFromSpace
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Nat.Size
import Mathlib.Order.OrderIsoNat
import Mathlib.SetTheory.Ordinal.FixedPointApproximants
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import MathlibExt.Combinatorics.InfiniteRamsey
import MathlibExt.Computability.TuringMachine.Composition

/-!
# Model checking, satisfiability and validity of the linear modal μ-calculus are PSPACE-complete

The linear μ-calculus is interpreted over infinite words: a formula is evaluated at a position
`n : ℕ` of a word `val : ℕ → ℕ → Prop`, with `next` moving to the next position. The three decision
problems take bitstrings that decode to the token list of a formula, one token per connective, and
for model checking also to a finite total Kripke structure and a start world.

## Main definitions

* `MetaMathlibExt.Complexity.KeyTheorems.LinearMuCalculusPSPACEComplete.linearMuSat`:
  satisfiability of a formula.
* `MetaMathlibExt.Complexity.KeyTheorems.LinearMuCalculusPSPACEComplete.linearMuValid`:
  validity of a formula.
* `MetaMathlibExt.Complexity.KeyTheorems.LinearMuCalculusPSPACEComplete.linearMuModelCheck`:
  truth of a formula on every path of a structure from a start world.
* `MetaMathlibExt.Complexity.KeyTheorems.LinearMuCalculusPSPACEComplete.linearMuSatDec`,
  `MetaMathlibExt.Complexity.KeyTheorems.LinearMuCalculusPSPACEComplete.linearMuValidDec` and
  `MetaMathlibExt.Complexity.KeyTheorems.LinearMuCalculusPSPACEComplete.linearMuModelCheckDec`:
  the same as decision problems over bitstrings.

## Main results

* `linear_mu_calculus_pspace_complete`, in the namespace
  `MetaMathlibExt.Complexity.KeyTheorems.LinearMuCalculusPSPACEComplete`:
  each of the three problems is in PSPACE, and every
  problem in PSPACE reduces to it by a polynomial-time many-one reduction.

## Proof outline

*Membership.* While-programs over binary counters with values below `2 ^ p n`, for a polynomial `p`,
run in polynomial space, and the functions they compute are closed under composition, bounded
recursion, bounded quantifiers and, by the midpoint recursion, reachability among numbers. A closed
formula is satisfiable iff there is a lasso of letters: a letter records the choices at
disjunctions, the live subformulas and the paths of the evaluation game inside one position, and
the loop has a composition-closed (`Q² ⊆ Q`) path profile in which no least fixed point is
regenerated (obtained in completeness from Ramsey theory). Completeness
of lassos uses uniform positional strategies and the infinite Ramsey theorem. Validity and model
checking follow by dualizing the formula.

*Hardness.* The run of a polynomial-space machine is coded by a word over one atom, cut into blocks
of polynomial length. The formula describes the initial block, relates consecutive blocks under a
greatest fixed point, and asks for a given output symbol under a least fixed point. Validity and
model checking use the dual formula, the latter over the complete structure on two worlds.

Source: M. Y. Vardi, "A temporal fixpoint calculus", Proceedings of POPL 1988, 250-259
(not read; unverified); A. P. Sistla and E. M. Clarke, "The complexity of propositional linear
temporal logics", Journal of the ACM 32 (1985), 733-749 (not read; unverified).
-/

set_option linter.style.longFile 7200

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.LinearMuCalculusPSPACEComplete

open Cslib.Complexity.Classes
open MetaMathlibExt.ComplexityTheory

/-- A closed linear μ-calculus formula is satisfiable: some word and position
satisfy it under the empty environment. -/
def linearMuSat (φ : Cslib.Modal.LinearMuCalculus.LinearMuFormula ℕ) : Prop :=
  ∃ (val : ℕ → ℕ → Prop) (n : ℕ),
    Cslib.Modal.LinearMuCalculus.sat val (fun _ _ => False) φ n

/-- A closed linear μ-calculus formula is valid: every word and position satisfy
it under the empty environment. -/
def linearMuValid (φ : Cslib.Modal.LinearMuCalculus.LinearMuFormula ℕ) : Prop :=
  ∀ (val : ℕ → ℕ → Prop) (n : ℕ),
    Cslib.Modal.LinearMuCalculus.sat val (fun _ _ => False) φ n

/-- Model checking a linear μ-calculus formula against a finite Kripke structure:
every infinite path `π` from `start` following `edges` satisfies `φ` at
position `0`, where the path turns the structure's valuation `worldVal` into a
word valuation. -/
def linearMuModelCheck (edges : List (ℕ × ℕ)) (worldVal : ℕ → ℕ → Prop)
    (start : ℕ) (φ : Cslib.Modal.LinearMuCalculus.LinearMuFormula ℕ) : Prop :=
  ∀ π : ℕ → ℕ, π 0 = start ∧ (∀ t, (π t, π (t + 1)) ∈ edges) →
    Cslib.Modal.LinearMuCalculus.sat (fun t a => worldVal (π t) a)
      (fun _ _ => False) φ 0

open Classical in
/-- Satisfiability of the linear μ-calculus as a decision problem over bitstrings:
the input decodes to a formula token list, which decodes to a formula; the answer
is whether that formula is closed and satisfiable. -/
noncomputable def linearMuSatDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode (α := List ℕ) x with
  | some toks =>
    match Cslib.Modal.LinearMuCalculus.linearMuDecodeList toks with
    | some φ =>
      if Cslib.Modal.LinearMuCalculus.LinearMuFormula.Closed φ ∧ linearMuSat φ
      then true else false
    | none => false
  | none => false

open Classical in
/-- Validity of the linear μ-calculus as a decision problem over bitstrings. -/
noncomputable def linearMuValidDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode (α := List ℕ) x with
  | some toks =>
    match Cslib.Modal.LinearMuCalculus.linearMuDecodeList toks with
    | some φ =>
      if Cslib.Modal.LinearMuCalculus.LinearMuFormula.Closed φ ∧ linearMuValid φ
      then true else false
    | none => false
  | none => false

open Classical in
/-- Model checking of the linear μ-calculus as a decision problem over bitstrings:
the input decodes to `(n, edges, worldVals, start, tokens)`, where `worldVals`
lists, per world, the atoms true at that world; the answer is whether the
decoded formula is closed, the structure is well-formed and total (every world
has a successor world, so the path quantification is not vacuous at deadlocks),
and every path from `start` satisfies the formula. -/
noncomputable def linearMuModelCheckDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := ℕ × List (ℕ × ℕ) × List (List ℕ) × ℕ × List ℕ) x with
  | some (n, edges, worldVals, start, toks) =>
    match Cslib.Modal.LinearMuCalculus.linearMuDecodeList toks with
    | some φ =>
      if Cslib.Modal.LinearMuCalculus.LinearMuFormula.Closed φ ∧ start < n ∧
          (∀ e ∈ edges, e.1 < n ∧ e.2 < n) ∧
          (∀ w, w < n → ∃ v, v < n ∧ (w, v) ∈ edges) ∧
          linearMuModelCheck edges (fun w a => a ∈ worldVals.getD w []) start φ
      then true else false
    | none => false
  | none => false

end MetaMathlibExt.Complexity.KeyTheorems.LinearMuCalculusPSPACEComplete

end

namespace MetaMathlibExt.Complexity.KeyTheorems.LinearMuCalculusPSPACEComplete

open Cslib.Complexity.Classes
open MetaMathlibExt.ComplexityTheory

namespace LMu
open Function

private inductive Prog where
  | inc (i : ℕ)
  | dec (i : ℕ)
  | seq (P Q : Prog)
  | loop (i : ℕ) (P : Prog)

private inductive Exec (B : ℕ) : Prog → (ℕ → ℕ) → (ℕ → ℕ) → Prop
  | inc {i s} : s i < B → Exec B (.inc i) s (update s i (s i + 1))
  | dec {i s} : s i ≠ 0 → Exec B (.dec i) s (update s i (s i - 1))
  | seq {P Q s t u} : Exec B P s t → Exec B Q t u → Exec B (.seq P Q) s u
  | stop {i P s} : s i = 0 → Exec B (.loop i P) s s
  | step {i P s t u} : s i ≠ 0 → Exec B P s t → Exec B (.loop i P) t u → Exec B (.loop i P) s u

/-! binary lists -/

private def vl : List Bool → ℕ
  | [] => 0
  | b :: l => b.toNat + 2 * vl l

private def bmp : List Bool → List Bool
  | [] => [true]
  | false :: l => true :: l
  | true :: l => false :: bmp l

private def dcr : List Bool → List Bool
  | [] => []
  | false :: l => true :: dcr l
  | true :: l => false :: l

private theorem vl_bmp (l : List Bool) : vl (bmp l) = vl l + 1 := by
  induction l with
  | nil => rfl
  | cons b l ih => cases b <;> simp [bmp, vl, ih] <;> omega

private theorem vl_dcr {l : List Bool} (h : vl l ≠ 0) : vl (dcr l) = vl l - 1 := by
  induction l with
  | nil => exact absurd rfl h
  | cons b l ih =>
    cases b
    · have h' : vl l ≠ 0 := by simpa [vl] using h
      simp [dcr, vl, ih h']; omega
    · simp [dcr, vl]

private theorem length_dcr (l : List Bool) : (dcr l).length = l.length := by
  induction l with
  | nil => rfl
  | cons b l ih => cases b <;> simp [dcr, ih]

private theorem length_bmp (l : List Bool) :
    (bmp l).length = l.length ∨ ((bmp l).length = l.length + 1 ∧ vl l + 1 = 2 ^ l.length) := by
  induction l with
  | nil => right; simp [bmp, vl]
  | cons b l ih =>
    cases b
    · left; simp [bmp]
    · rcases ih with h | ⟨h, h'⟩
      · left; simp [bmp, h]
      · right; refine ⟨by simp [bmp, h], ?_⟩
        simp only [vl, List.length_cons, pow_succ, Bool.toNat_true]; omega

private theorem vl_append (u v : List Bool) : vl (u ++ v) = vl u + 2 ^ u.length * vl v := by
  induction u with
  | nil => simp [vl]
  | cons b u ih => simp only [List.cons_append, vl, ih, List.length_cons, pow_succ]; ring

private theorem vl_lt (u : List Bool) : vl u < 2 ^ u.length := by
  induction u with
  | nil => simp [vl]
  | cons b u ih => cases b <;> simp [vl, pow_succ] <;> omega

/-- the number coding a bit string -/
private def code (x : List Bool) : ℕ := vl (x ++ [true])

section Machine
open Turing Cslib.Turing.MultiTapeTM

private def Prog.width : Prog → ℕ
  | .inc i | .dec i => i
  | .seq P Q => max P.width Q.width
  | .loop i P => max i P.width

private def conts : Prog → List Prog → Set (List Prog)
  | .inc i, K => {.inc i :: K, K}
  | .dec i, K => {.dec i :: K, K}
  | .seq P Q, K => insert (.seq P Q :: K) (conts P (Q :: K) ∪ conts Q K)
  | .loop i P, K => insert (.loop i P :: K) (insert K (conts P (.loop i P :: K)))

private theorem conts_finite (P : Prog) (K : List Prog) : (conts P K).Finite := by
  induction P generalizing K with
  | inc i | dec i => simp [conts]
  | seq P Q hP hQ => exact ((hP _).union (hQ _)).insert _
  | loop i P hP => exact ((hP _).insert _).insert _

private theorem conts_self (P : Prog) (K : List Prog) : P :: K ∈ conts P K := by
  cases P <;> simp [conts]

private theorem conts_tail (P : Prog) (K : List Prog) : K ∈ conts P K := by
  induction P generalizing K with
  | inc i | dec i => simp [conts]
  | seq P Q hP hQ => exact Or.inr (Or.inr (hQ K))
  | loop i P hP => simp [conts]

private inductive Nx : List Prog → List Prog → Prop
  | inc {i K} : Nx (.inc i :: K) K
  | dec {i K} : Nx (.dec i :: K) K
  | seq {P Q K} : Nx (.seq P Q :: K) (P :: Q :: K)
  | stop {i P K} : Nx (.loop i P :: K) K
  | step {i P K} : Nx (.loop i P :: K) (P :: .loop i P :: K)

private theorem conts_next {P : Prog} {K c d : List Prog} (hc : c ∈ conts P K) (h : Nx c d) :
    d ∈ conts P K ∨ c = K := by
  induction P generalizing K c with
  | inc i | dec i =>
    rcases hc with rfl | rfl
    · cases h; exact Or.inl (conts_tail _ _)
    · exact Or.inr rfl
  | seq P Q hP hQ =>
    have key : ∀ c ∈ conts Q K, Nx c d → d ∈ conts (.seq P Q) K ∨ c = K := fun c hc h =>
      (hQ hc h).imp (fun h => Or.inr (Or.inr h)) id
    rcases hc with rfl | hc | hc
    · cases h; exact Or.inl (Or.inr (Or.inl (conts_self _ _)))
    · rcases hP hc h with h' | rfl
      · exact Or.inl (Or.inr (Or.inl h'))
      · exact key _ (conts_self _ _) h
    · exact key _ hc h
  | loop i P hP =>
    have key : Nx (.loop i P :: K) d → d ∈ conts (.loop i P) K := by
      intro h
      cases h
      · exact conts_tail _ _
      · exact Or.inr (Or.inr (conts_self _ _))
    rcases hc with rfl | rfl | hc
    · exact Or.inl (key h)
    · exact Or.inr rfl
    · rcases hP hc h with h' | rfl
      · exact Or.inl (Or.inr (Or.inr h'))
      · exact Or.inl (key h)

private theorem conts_closed {P : Prog} {c d : List Prog} (hc : c ∈ conts P []) (h : Nx c d) :
    d ∈ conts P [] :=
  (conts_next hc h).resolve_right (by rintro rfl; cases h)

private theorem conts_drop {P : Prog} {K c : List Prog} (hc : c ∈ conts P K) :
    c = K ∨ c.tail ∈ conts P K := by
  induction P generalizing K c with
  | inc i | dec i =>
    rcases hc with rfl | rfl
    · exact Or.inr (conts_tail _ _)
    · exact Or.inl rfl
  | seq P Q hP hQ =>
    have key : ∀ c ∈ conts Q K, c = K ∨ c.tail ∈ conts (.seq P Q) K := fun c hc =>
      (hQ hc).imp id (fun h => Or.inr (Or.inr h))
    rcases hc with rfl | hc | hc
    · exact Or.inr (conts_tail _ _)
    · rcases hP hc with rfl | h'
      · exact Or.inr (conts_tail _ _)
      · exact Or.inr (Or.inr (Or.inl h'))
    · exact key _ hc
  | loop i P hP =>
    rcases hc with rfl | rfl | hc
    · exact Or.inr (conts_tail _ _)
    · exact Or.inl rfl
    · rcases hP hc with rfl | h'
      · exact Or.inr (conts_tail _ _)
      · exact Or.inr (Or.inr (Or.inr h'))

private theorem conts_tail_mem {P A : Prog} {K : List Prog} (hc : A :: K ∈ conts P []) :
    K ∈ conts P [] := (conts_drop hc).resolve_left (by simp)

/-! tapes -/

private structure CompOps where
  tp : List Bool → ℤ → Option Bool
  dt : ℕ → ℕ
  dualT : ℕ → ℕ

private def co : CompOps where
  tp l z := if 0 ≤ z then l[z.toNat]? else none
  dt t :=
    if t < 5 then (if t = 0 then 1 else if t = 1 then 0 else if t = 3 then 4 else
      if t = 4 then 3 else t)
    else (if t = 5 then 6 else if t = 6 then 5 else if t = 8 then 9 else if t = 9 then 8 else t)
  dualT t :=
    if t = Nat.pair 0 0 then Nat.pair 1 0 else if t = Nat.pair 1 0 then Nat.pair 0 0 else
    if t = Nat.pair 3 0 then Nat.pair 4 0 else if t = Nat.pair 4 0 then Nat.pair 3 0 else
    if t = Nat.pair 5 0 then Nat.pair 6 0 else if t = Nat.pair 6 0 then Nat.pair 5 0 else
    if t = Nat.pair 8 0 then Nat.pair 9 0 else if t = Nat.pair 9 0 then Nat.pair 8 0 else t


private theorem tp_nil : co.tp [] = fun _ => none := by
  funext z; simp [co]

private theorem tp_at (u v : List Bool) : co.tp (u ++ v) u.length = v.head? := by
  simp [co, List.head?_eq_getElem?, List.getElem?_append_right]

private theorem tp_neg (l : List Bool) : co.tp l (-1) = none := by simp [co]

private theorem tp_some {l : List Bool} {n : ℕ} (h : n < l.length) : co.tp l n = some l[n] := by
  simp [co, h]

private theorem tp_set (u v : List Bool) (b b' : Bool) :
    update (co.tp (u ++ b :: v)) u.length (some b') = co.tp (u ++ b' :: v) := by
  funext z
  by_cases hz : z = u.length
  · subst hz; simp [tp_at]
  · rw [update_of_ne hz]
    dsimp only [co]
    split_ifs with h0
    · have : z.toNat ≠ u.length := by omega
      grind
    · rfl

private theorem tp_push (u : List Bool) (b' : Bool) :
    update (co.tp u) u.length (some b') = co.tp (u ++ [b']) := by
  funext z
  by_cases hz : z = u.length
  · subst hz; simp [tp_at]
  · rw [update_of_ne hz]
    dsimp only [co]
    split_ifs with h0
    · have : z.toNat ≠ u.length := by omega
      grind
    · rfl

/-! runs -/

private def Rch {α : Type*} (f : α → α) (W : α → Prop) (c d : α) : Prop :=
  ∃ t, f^[t] c = d ∧ ∀ u ≤ t, W (f^[u] c)

private theorem Rch.refl {α : Type*} {f : α → α} {W : α → Prop} {c : α} (h : W c) : Rch f W c c :=
  ⟨0, rfl, fun u hu => by obtain rfl := Nat.le_zero.mp hu; exact h⟩

private theorem Rch.head {α : Type*} {f : α → α} {W : α → Prop} {c c' d : α} (h : W c)
    (hf : f c = c')
    (h' : Rch f W c' d) : Rch f W c d := by
  subst hf
  obtain ⟨t, ht, hw⟩ := h'
  refine ⟨t + 1, by rwa [iterate_succ_apply], fun u hu => ?_⟩
  cases u with
  | zero => exact h
  | succ u => rw [iterate_succ_apply]; exact hw u (by omega)

private theorem Rch.trans {α : Type*} {f : α → α} {W : α → Prop} {c d e : α} (h : Rch f W c d)
    (h' : Rch f W d e) : Rch f W c e := by
  obtain ⟨t, rfl, hw⟩ := h
  obtain ⟨t', rfl, hw'⟩ := h'
  refine ⟨t' + t, by rw [iterate_add_apply], fun u hu => ?_⟩
  rcases le_total u t with h | h
  · exact hw u h
  · obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le' h
    rw [iterate_add_apply]; exact hw' v (by omega)

/-! the machine -/

private inductive Ph | load | run | incR | decR | tst | ret | fin

private instance instFinitePh : Finite Ph := by
  refine Finite.of_surjective (fun i : Fin 7 => match i with
    | 0 => Ph.load | 1 => .run | 2 => .incR | 3 => .decR | 4 => .tst | 5 => .ret | 6 => .fin) ?_
  intro p
  cases p
  exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩, ⟨4, rfl⟩, ⟨5, rfl⟩, ⟨6, rfl⟩]

variable {k : ℕ} {P : Prog}

private abbrev St (k : ℕ) (P : Prog) := Ph × Fin (k + 1) × {c // c ∈ conts P []}

private theorem finite_St : Finite (St k P) := by
  have := (conts_finite P []).to_subtype
  infer_instance

open Classical in
private noncomputable def mk (P : Prog) (c : List Prog) : {c // c ∈ conts P []} :=
  if h : c ∈ conts P [] then ⟨c, h⟩ else ⟨[P], conts_self P []⟩

private theorem mk_val {c : List Prog} (h : c ∈ conts P []) : (mk P c).1 = c := by simp [mk, h]

private theorem mk_eq (c : {c // c ∈ conts P []}) : mk P c.1 = c := by simp [mk, c.2]

private def act {Q : Type} (i : Fin (k + 1)) (mi : SignType) (w : Option (Option Bool))
    (m : SignType)
    (o : Option Bool) (q : Option Q) : Action (k + 1) Bool Q :=
  ⟨mi, update (fun _ => (none, 0)) i (w, m), o, q⟩

private def body : List Prog → List Prog
  | .loop i A :: K => A :: .loop i A :: K
  | c => c

private noncomputable def delta (q : St k P) (a : Option Bool) (w : Fin (k + 1) → Option Bool) :
    Action (k + 1) Bool (St k P) :=
  match q with
  | (.load, _, c) => match a with
    | some b => act 0 1 (some (some b)) 1 none (some (.load, 0, c))
    | none => act 0 0 (some (some true)) 0 none (some (.ret, 0, c))
  | (.run, _, c) => match c.1 with
    | [] => act 0 0 none 0 none (some (.fin, 0, c))
    | .inc j :: K => act 0 0 none 0 none (some (.incR, Fin.ofNat _ j, mk P K))
    | .dec j :: K => act 0 0 none 0 none (some (.decR, Fin.ofNat _ j, mk P K))
    | .seq A D :: K => act 0 0 none 0 none (some (.run, 0, mk P (A :: D :: K)))
    | .loop j _ :: _ => act 0 0 none 0 none (some (.tst, Fin.ofNat _ j, c))
  | (.incR, i, c) => match w i with
    | some true => act i 0 (some (some false)) 1 none (some (.incR, i, c))
    | _ => act i 0 (some (some true)) 0 none (some (.ret, i, c))
  | (.decR, i, c) => match w i with
    | some false => act i 0 (some (some true)) 1 none (some (.decR, i, c))
    | _ => act i 0 (some (some false)) 0 none (some (.ret, i, c))
  | (.tst, i, c) => match w i with
    | some false => act i 0 none 1 none (some (.tst, i, c))
    | some true => act i 0 none 0 none (some (.ret, i, mk P (body c.1)))
    | none => act i 0 none (-1) none (some (.ret, i, mk P c.1.tail))
  | (.ret, i, c) => match w i with
    | some _ => act i 0 none (-1) none (some (.ret, i, c))
    | none => act i 0 none 1 none (some (.run, 0, c))
  | (.fin, _, c) => match w 0 with
    | some false => act 0 0 none 1 none (some (.fin, 0, c))
    | some true => act 0 0 none 0 (some true) none
    | none => act 0 0 none 0 (some false) none

variable {x : List Bool}

private def Cf (q : Option (St k P)) (ip : Fin (x.length + 2)) (i : Fin (k + 1)) (z : ℤ)
    (L : Fin (k + 1) → List Bool) (o : List Bool) : Cfg (k + 1) Bool (St k P) x :=
  ⟨q, ip, fun j => co.tp (L j), update (fun _ => 0) i z, o⟩

private theorem Cf_zero (q : Option (St k P)) (ip : Fin (x.length + 2)) (i : Fin (k + 1))
    (L : Fin (k + 1) → List Bool) (o : List Bool) : Cf q ip i 0 L o = Cf q ip 0 0 L o := by
  simp [Cf]

private theorem Cf_read (q : Option (St k P)) (ip : Fin (x.length + 2)) (i : Fin (k + 1)) (z : ℤ)
    (L : Fin (k + 1) → List Bool) (o : List Bool) :
    (Cf q ip i z L o).workTapeSymbols i = co.tp (L i) z := by
  simp [Cf, Cfg.workTapeSymbols]

private theorem step_none {q : St k P} {ip : Fin (x.length + 2)} {i : Fin (k + 1)} {z : ℤ}
    {L : Fin (k + 1) → List Bool} {o : List Bool} {mi m : SignType} {o' : Option Bool}
    {q' : Option (St k P)}
    (h : delta q (Cf (some q) ip i z L o).inputSymbol (Cf (some q) ip i z L o).workTapeSymbols =
      act i mi none m o' q') :
    stepWith delta (Cf (some q) ip i z L o) =
      Cf q' (moveInputPos ip mi) i (z + m) L (o ++ o'.toList) := by
  change (delta q (Cf (some q) ip i z L o).inputSymbol
    (Cf (some q) ip i z L o).workTapeSymbols).apply _ = _
  rw [h]
  refine Cfg.ext rfl rfl ?_ ?_ rfl
  · funext j
    by_cases hj : j = i
    · subst hj; simp [Action.apply, act, Cf]
    · simp [Action.apply, act, Cf, hj]
  · funext j
    by_cases hj : j = i
    · subst hj; simp [Action.apply, act, Cf]
    · simp [Action.apply, act, Cf, hj]

private theorem step_some {q : St k P} {ip : Fin (x.length + 2)} {i : Fin (k + 1)} {z : ℤ}
    {L : Fin (k + 1) → List Bool} {o : List Bool} {mi m : SignType} {o' : Option Bool}
    {q' : Option (St k P)} {s : Option Bool} {l' : List Bool}
    (h : delta q (Cf (some q) ip i z L o).inputSymbol (Cf (some q) ip i z L o).workTapeSymbols =
      act i mi (some s) m o' q') (hl : update (co.tp (L i)) z s = co.tp l') :
    stepWith delta (Cf (some q) ip i z L o) =
      Cf q' (moveInputPos ip mi) i (z + m) (update L i l') (o ++ o'.toList) := by
  change (delta q (Cf (some q) ip i z L o).inputSymbol
    (Cf (some q) ip i z L o).workTapeSymbols).apply _ = _
  rw [h]
  refine Cfg.ext rfl rfl ?_ ?_ rfl
  · funext j
    by_cases hj : j = i
    · subst hj; simp [Action.apply, act, Cf, hl]
    · simp [Action.apply, act, Cf, hj]
  · funext j
    by_cases hj : j = i
    · subst hj; simp [Action.apply, act, Cf]
    · simp [Action.apply, act, Cf, hj]

private def Wn (N : ℕ) (c : Cfg (k + 1) Bool (St k P) x) : Prop := ∀ i, c.workTapePos i ∈ window N

private theorem Wn_Cf {N : ℕ} {q : Option (St k P)} {ip : Fin (x.length + 2)} {i : Fin (k + 1)}
    {z : ℤ}
    {L : Fin (k + 1) → List Bool} {o : List Bool} (h : z.natAbs ≤ N) :
    Wn N (Cf q ip i z L o) := by
  intro j
  rw [mem_window]
  by_cases hj : j = i
  · subst hj; simpa [Cf] using h
  · simp [Cf, hj]

private abbrev Go (N : ℕ) (c d : Cfg (k + 1) Bool (St k P) x) : Prop := Rch (stepWith delta) (Wn N)
    c d

private theorem go_ret {N : ℕ} {ip : Fin (x.length + 2)} {i : Fin (k + 1)}
    {c : {c // c ∈ conts P []}}
    {L : Fin (k + 1) → List Bool} {o : List Bool} (hN : (L i).length ≤ N) (hN0 : 0 < N) (n : ℕ)
    (hn : n ≤ (L i).length) :
    Go N (Cf (some (.ret, i, c)) ip i ((n : ℤ) - 1) L o) (Cf (some (.run, 0, c)) ip 0 0 L o) := by
  induction n with
  | zero =>
    refine Rch.head (Wn_Cf (by simp; omega)) (step_none (mi := 0) (m := 1) (o' := none)
      (q' := some (.run, 0, c)) ?_) ?_
    · simp [delta, Cf_read, tp_neg]
    · simp only [moveInputPos_zero, Option.toList_none, List.append_nil]
      rw [← Cf_zero _ _ i]
      simpa using Rch.refl (Wn_Cf (by simp))
  | succ n ih =>
    refine Rch.head (Wn_Cf (by simp; omega)) (step_none (mi := 0) (m := -1) (o' := none)
      (q' := some (.ret, i, c)) ?_) ?_
    · have h : co.tp (L i) (((n + 1 : ℕ) : ℤ) - 1) = some ((L i)[n]'(by omega)) := by
        rw [← tp_some]; congr 1; push_cast; ring
      simp only [delta, Cf_read, h]
    · simp only [moveInputPos_zero, Option.toList_none, List.append_nil]
      convert ih (by omega) using 2
      push_cast; simp; ring

private theorem go_inc {N : ℕ} {ip : Fin (x.length + 2)} {i : Fin (k + 1)}
    {c : {c // c ∈ conts P []}}
    {L : Fin (k + 1) → List Bool} {o : List Bool} (hN0 : 0 < N) (v u : List Bool)
    (hL : L i = u ++ v) (hN : (u ++ bmp v).length ≤ N) :
    Go N (Cf (some (.incR, i, c)) ip i u.length L o)
      (Cf (some (.run, 0, c)) ip 0 0 (update L i (u ++ bmp v)) o) := by
  induction v generalizing u L with
  | nil =>
    simp only [bmp, List.append_nil] at hL hN ⊢
    refine Rch.head (Wn_Cf (by simp at hN ⊢; omega)) (step_some (mi := 0) (m := 0) (o' := none)
      (q' := some (.ret, i, c)) (s := some true) (l' := u ++ [true]) ?_ ?_) ?_
    · have h : co.tp (L i) u.length = none := by rw [hL]; simpa using tp_at u []
      simp [delta, Cf_read, h]
    · rw [hL, tp_push]
    · simp only [moveInputPos_zero, Option.toList_none, List.append_nil]
      have := go_ret (ip := ip) (i := i) (c := c) (L := update L i (u ++ [true])) (o := o)
        (N := N) (by simpa using hN) hN0 (u.length + 1) (by simp)
      convert this using 2
      push_cast; simp
  | cons b v ih =>
    cases b
    · simp only [bmp] at hN ⊢
      refine Rch.head (Wn_Cf (by simp at hN ⊢; omega)) (step_some (mi := 0) (m := 0) (o' := none)
        (q' := some (.ret, i, c)) (s := some true) (l' := u ++ true :: v) ?_ ?_) ?_
      · have h : co.tp (L i) u.length = some false := by rw [hL]; simpa using tp_at u (false :: v)
        simp [delta, Cf_read, h]
      · rw [hL, tp_set]
      · simp only [moveInputPos_zero, Option.toList_none, List.append_nil]
        have := go_ret (ip := ip) (i := i) (c := c) (L := update L i (u ++ true :: v)) (o := o)
          (N := N) (by simpa using hN) hN0 (u.length + 1) (by simp)
        convert this using 2
        push_cast; simp
    · simp only [bmp] at hN ⊢
      refine Rch.head (Wn_Cf (by simp at hN ⊢; omega)) (step_some (mi := 0) (m := 1) (o' := none)
        (q' := some (.incR, i, c)) (s := some false) (l' := u ++ false :: v) ?_ ?_) ?_
      · have h : co.tp (L i) u.length = some true := by rw [hL]; simpa using tp_at u (true :: v)
        simp [delta, Cf_read, h]
      · rw [hL, tp_set]
      · simp only [moveInputPos_zero, Option.toList_none, List.append_nil]
        have := ih (L := update L i (u ++ false :: v)) (u ++ [false]) (by simp)
          (by simpa using hN)
        simpa [update_idem] using this

private theorem go_dec {N : ℕ} {ip : Fin (x.length + 2)} {i : Fin (k + 1)}
    {c : {c // c ∈ conts P []}}
    {L : Fin (k + 1) → List Bool} {o : List Bool} (hN0 : 0 < N) (v u : List Bool)
    (hL : L i = u ++ v) (hN : (u ++ v).length ≤ N) (hv : vl v ≠ 0) :
    Go N (Cf (some (.decR, i, c)) ip i u.length L o)
      (Cf (some (.run, 0, c)) ip 0 0 (update L i (u ++ dcr v)) o) := by
  induction v generalizing u L with
  | nil => exact absurd rfl hv
  | cons b v ih =>
    cases b
    · simp only [dcr] at hN ⊢
      refine Rch.head (Wn_Cf (by simp at hN ⊢; omega)) (step_some (mi := 0) (m := 1) (o' := none)
        (q' := some (.decR, i, c)) (s := some true) (l' := u ++ true :: v) ?_ ?_) ?_
      · have h : co.tp (L i) u.length = some false := by rw [hL]; simpa using tp_at u (false :: v)
        simp [delta, Cf_read, h]
      · rw [hL, tp_set]
      · simp only [moveInputPos_zero, Option.toList_none, List.append_nil]
        have := ih (L := update L i (u ++ true :: v)) (u ++ [true]) (by simp)
          (by simpa using hN) (by simpa [vl] using hv)
        simpa [update_idem] using this
    · simp only [dcr] at hN ⊢
      refine Rch.head (Wn_Cf (by simp at hN ⊢; omega)) (step_some (mi := 0) (m := 0) (o' := none)
        (q' := some (.ret, i, c)) (s := some false) (l' := u ++ false :: v) ?_ ?_) ?_
      · have h : co.tp (L i) u.length = some true := by rw [hL]; simpa using tp_at u (true :: v)
        simp [delta, Cf_read, h]
      · rw [hL, tp_set]
      · simp only [moveInputPos_zero, Option.toList_none, List.append_nil]
        have := go_ret (ip := ip) (i := i) (c := c) (L := update L i (u ++ false :: v)) (o := o)
          (N := N) (by simpa using hN) hN0 (u.length + 1) (by simp)
        convert this using 2
        push_cast; simp

private theorem go_tst {N : ℕ} {ip : Fin (x.length + 2)} {i : Fin (k + 1)}
    {c : {c // c ∈ conts P []}}
    {L : Fin (k + 1) → List Bool} {o : List Bool} (hN0 : 0 < N) (v u : List Bool)
    (hL : L i = u ++ v) (hN : (u ++ v).length ≤ N) :
    Go N (Cf (some (.tst, i, c)) ip i u.length L o)
      (Cf (some (.run, 0, if vl v = 0 then mk P c.1.tail else mk P (body c.1))) ip 0 0 L o) := by
  induction v generalizing u with
  | nil =>
    simp only [vl, ite_true, List.append_nil] at hL hN ⊢
    refine Rch.head (Wn_Cf (by simp at hN ⊢; omega)) (step_none (mi := 0) (m := -1) (o' := none)
      (q' := some (.ret, i, mk P c.1.tail)) ?_) ?_
    · have h : co.tp (L i) u.length = none := by rw [hL]; simpa using tp_at u []
      simp [delta, Cf_read, h]
    · simp only [moveInputPos_zero, Option.toList_none, List.append_nil]
      have := go_ret (ip := ip) (i := i) (c := mk P c.1.tail) (L := L) (o := o)
          (N := N) (by rw [hL]; simpa using hN) hN0 u.length (by simp [hL])
      convert this using 2
      simp [sub_eq_add_neg]
  | cons b v ih =>
    cases b
    · refine Rch.head (Wn_Cf (by simp at hN ⊢; omega)) (step_none (mi := 0) (m := 1) (o' := none)
        (q' := some (.tst, i, c)) ?_) ?_
      · have h : co.tp (L i) u.length = some false := by rw [hL]; simpa using tp_at u (false :: v)
        simp [delta, Cf_read, h]
      · simp only [moveInputPos_zero, Option.toList_none, List.append_nil]
        have := ih (u ++ [false]) (by simp [hL]) (by simpa using hN)
        simpa [vl] using this
    · refine Rch.head (Wn_Cf (by simp at hN ⊢; omega)) (step_none (mi := 0) (m := 0) (o' := none)
        (q' := some (.ret, i, mk P (body c.1))) ?_) ?_
      · have h : co.tp (L i) u.length = some true := by rw [hL]; simpa using tp_at u (true :: v)
        simp [delta, Cf_read, h]
      · simp only [moveInputPos_zero, Option.toList_none, List.append_nil]
        have := go_ret (ip := ip) (i := i) (c := mk P (body c.1)) (L := L) (o := o)
          (N := N) (by rw [hL]; simpa using hN) hN0 (u.length + 1) (by simp [hL])
        have h1 : vl (true :: v) ≠ 0 := by simp [vl]
        rw [ite_eq_right h1]
        convert this using 2
        push_cast; simp

private def Rep (N : ℕ) (L : Fin (k + 1) → List Bool) (s : ℕ → ℕ) : Prop :=
  ∀ j : Fin (k + 1), vl (L j) = s j ∧ (L j).length ≤ N

private theorem ofNat_val {i : ℕ} (hi : i ≤ k) : (Fin.ofNat (k + 1) i).val = i := by
  simp [Fin.ofNat, Nat.mod_eq_of_lt (Nat.lt_succ_of_le hi)]

private theorem Rep.set {N : ℕ} {L : Fin (k + 1) → List Bool} {s : ℕ → ℕ} (h : Rep N L s) {i : ℕ}
    (hi : i ≤ k) {l : List Bool} {v : ℕ} (hv : vl l = v) (hl : l.length ≤ N) :
    Rep N (update L (Fin.ofNat (k + 1) i) l) (update s i v) := by
  intro j
  by_cases hj : j = Fin.ofNat (k + 1) i
  · subst hj
    rw [update_self]
    refine ⟨?_, hl⟩
    conv_rhs => rw [ofNat_val hi]
    rw [update_self, hv]
  · have : (j : ℕ) ≠ i := fun e => hj (Fin.ext (by rw [ofNat_val hi, e]))
    rw [update_of_ne hj, update_of_ne this]
    exact h j

private theorem go_run {N : ℕ} {ip : Fin (x.length + 2)} {c d : {c // c ∈ conts P []}} {ph : Ph}
    {i : Fin (k + 1)} {L : Fin (k + 1) → List Bool} {o : List Bool}
    (h : ∀ a w, delta (k := k) (P := P) (.run, 0, c) a w = act 0 0 none 0 none (some (ph, i, d)))
    {e : Cfg (k + 1) Bool (St k P) x} (he : Go N (Cf (some (ph, i, d)) ip i 0 L o) e) :
    Go N (Cf (some (.run, 0, c)) ip 0 0 L o) e := by
  refine Rch.head (Wn_Cf (by simp)) (step_none (h _ _)) ?_
  rw [Cf_zero] at he
  simpa using he

private theorem sim {B : ℕ} (hB : 0 < B) {A : Prog} {s t : ℕ → ℕ} (h : Exec B A s t) :
    ∀ {K : List Prog} {L : Fin (k + 1) → List Bool} {ip : Fin (x.length + 2)}, A.width ≤ k →
      A :: K ∈ conts P [] → Rep B.size L s → ∃ L', Rep B.size L' t ∧
        Go B.size (Cf (some (.run, 0, mk P (A :: K))) ip 0 0 L [])
          (Cf (some (.run, 0, mk P K)) ip 0 0 L' []) := by
  have hN0 : 0 < B.size := Nat.size_pos.mpr hB
  induction h with
  | @inc i s hs =>
    intro K L ip hw hc hL
    have hi : i ≤ k := hw
    obtain ⟨h1, h2⟩ := hL (Fin.ofNat (k + 1) i)
    rw [ofNat_val hi] at h1
    have h3 : (bmp (L (Fin.ofNat (k + 1) i))).length ≤ B.size := by
      rcases length_bmp (L (Fin.ofNat (k + 1) i)) with h | ⟨h, h'⟩
      · omega
      · rw [h]
        exact Nat.lt_size.mpr (by omega)
    refine ⟨_, hL.set hi (l := bmp (L (Fin.ofNat (k + 1) i))) (by rw [vl_bmp, h1]) h3, ?_⟩
    refine go_run (d := mk P K) (ph := .incR) (i := Fin.ofNat (k + 1) i) ?_ ?_
    · intro a w; simp [delta, mk_val hc]
    · simpa using go_inc (ip := ip) (o := []) (c := mk P K) hN0 (L (Fin.ofNat (k + 1) i)) [] rfl
        (by simpa using h3)
  | @dec i s hs =>
    intro K L ip hw hc hL
    have hi : i ≤ k := hw
    obtain ⟨h1, h2⟩ := hL (Fin.ofNat (k + 1) i)
    rw [ofNat_val hi] at h1
    have h4 : vl (L (Fin.ofNat (k + 1) i)) ≠ 0 := by rw [h1]; exact hs
    refine ⟨_, hL.set hi (l := dcr (L (Fin.ofNat (k + 1) i))) (by rw [vl_dcr h4, h1])
      (by rw [length_dcr]; exact h2), ?_⟩
    refine go_run (d := mk P K) (ph := .decR) (i := Fin.ofNat (k + 1) i) ?_ ?_
    · intro a w; simp [delta, mk_val hc]
    · simpa using go_dec (ip := ip) (o := []) (c := mk P K) hN0 (L (Fin.ofNat (k + 1) i)) [] rfl
        (by simpa using h2) h4
  | @seq A D s t u h1 h2 ih1 ih2 =>
    intro K L ip hw hc hL
    have hc1 : A :: D :: K ∈ conts P [] := conts_closed hc .seq
    have hc2 : D :: K ∈ conts P [] := by
      have := conts_tail_mem hc1
      exact this
    obtain ⟨L1, hL1, g1⟩ := ih1 (ip := ip) ((le_max_left _ _).trans hw) hc1 hL
    obtain ⟨L2, hL2, g2⟩ := ih2 (ip := ip) ((le_max_right _ _).trans hw) hc2 hL1
    refine ⟨L2, hL2, go_run (d := mk P (A :: D :: K)) (ph := .run) (i := 0) ?_ (g1.trans g2)⟩
    intro a w; simp [delta, mk_val hc]
  | @stop i A s hs =>
    intro K L ip hw hc hL
    have hi : i ≤ k := (le_max_left _ _).trans hw
    obtain ⟨h1, h2⟩ := hL (Fin.ofNat (k + 1) i)
    rw [ofNat_val hi, hs] at h1
    refine ⟨L, hL, go_run (d := mk P (.loop i A :: K)) (ph := .tst) (i := Fin.ofNat (k + 1) i)
      ?_ ?_⟩
    · intro a w; simp [delta, mk_val hc]
    · have := go_tst (ip := ip) (o := []) (c := mk P (.loop i A :: K)) hN0
        (L (Fin.ofNat (k + 1) i)) [] rfl (by simpa using h2)
      rw [ite_eq_left h1, mk_val hc] at this
      simpa using this
  | @step i A s t u hs h1 h2 ih1 ih2 =>
    intro K L ip hw hc hL
    have hi : i ≤ k := (le_max_left _ _).trans hw
    obtain ⟨h1', h2'⟩ := hL (Fin.ofNat (k + 1) i)
    rw [ofNat_val hi] at h1'
    have hc1 : A :: .loop i A :: K ∈ conts P [] := conts_closed hc .step
    obtain ⟨L1, hL1, g1⟩ := ih1 (ip := ip) ((le_max_right _ _).trans hw) hc1 hL
    obtain ⟨L2, hL2, g2⟩ := ih2 (ip := ip) hw hc hL1
    refine ⟨L2, hL2, go_run (d := mk P (.loop i A :: K)) (ph := .tst) (i := Fin.ofNat (k + 1) i)
      ?_ (Rch.trans ?_ (g1.trans g2))⟩
    · intro a w; simp [delta, mk_val hc]
    · have := go_tst (ip := ip) (o := []) (c := mk P (.loop i A :: K)) hN0
        (L (Fin.ofNat (k + 1) i)) [] rfl (by simpa using h2')
      rw [ite_eq_right (by rw [h1']; exact hs), mk_val hc] at this
      simpa [body] using this

private theorem go_load {N : ℕ} (hN0 : 0 < N) {c : {c // c ∈ conts P []}} (hN : x.length + 1 ≤ N)
    (v u : List Bool) (hx : x = u ++ v) (L : Fin (k + 1) → List Bool) (hL : L 0 = u)
    (ip : Fin (x.length + 2)) (hip : ip.val = 1 + u.length) :
    ∃ ip', Go N (Cf (some (.load, 0, c)) ip 0 u.length L [])
      (Cf (some (.run, 0, c)) ip' 0 0 (update L 0 (x ++ [true])) []) := by
  induction v generalizing u L ip with
  | nil =>
    simp only [List.append_nil] at hx
    refine ⟨ip, Rch.head (Wn_Cf (by simp; subst hx; omega)) (step_some (mi := 0) (m := 0)
      (o' := none) (q' := some (.ret, 0, c)) (s := some true) (l' := x ++ [true]) ?_ ?_) ?_⟩
    · have h : (Cf (some (.load, 0, c)) ip 0 u.length L [] :
          Cfg (k + 1) Bool (St k P) x).inputSymbol = none :=
        inputSymbol_eq_none_of_boundary (Or.inr (by simp [Cf, hip, hx]; omega))
      simp [delta, h]
    · rw [hL, tp_push, hx]
    · simp only [moveInputPos_zero, Option.toList_none, List.append_nil]
      have := go_ret (ip := ip) (i := 0) (c := c) (L := update L 0 (x ++ [true])) (o := [])
        (N := N) (by simpa using hN) hN0 (u.length + 1) (by simp [hx])
      convert this using 2
      push_cast; simp
  | cons b v ih =>
    have hlt : u.length < x.length := by rw [hx]; simp
    obtain ⟨ip', h'⟩ := ih (u ++ [b]) (by simp [hx]) (update L 0 (u ++ [b])) (by simp)
      (moveInputPos ip 1) (by
        have := moveInputPos_pos_of_ne_right ip (by omega)
        rw [show (1 : SignType) = .pos from rfl, this]
        simp [hip]; omega)
    refine ⟨ip', Rch.head (Wn_Cf (by simp; omega)) (step_some (mi := 1) (m := 1)
      (o' := none) (q' := some (.load, 0, c)) (s := some b) (l' := u ++ [b]) ?_ ?_) ?_⟩
    · have h : (Cf (some (.load, 0, c)) ip 0 u.length L [] :
          Cfg (k + 1) Bool (St k P) x).inputSymbol = some b := by
        rw [inputSymbolInner u.length (by simpa [Cf] using hip) hlt]
        simp [hx]
      simp [delta, h]
    · rw [hL, tp_push]
    · simpa [update_idem] using h'

private theorem go_fin {N : ℕ} {ip : Fin (x.length + 2)} {c : {c // c ∈ conts P []}}
    {L : Fin (k + 1) → List Bool} (v u : List Bool) (hL : L 0 = u ++ v)
    (hN : (u ++ v).length ≤ N) :
    ∃ d : Cfg (k + 1) Bool (St k P) x, d.state = none ∧ d.output = [decide (vl v ≠ 0)] ∧
      Go N (Cf (some (.fin, 0, c)) ip 0 u.length L []) d := by
  induction v generalizing u with
  | nil =>
    refine ⟨Cf none ip 0 u.length L [false], rfl, by simp [Cf, vl],
      Rch.head (Wn_Cf (by simp at hN ⊢; omega)) (step_none (mi := 0) (m := 0) (o' := some false)
      (q' := none) ?_) ?_⟩
    · have h : co.tp (L 0) u.length = none := by rw [hL]; simpa using tp_at u []
      simp [delta, Cf_read, h]
    · simpa using Rch.refl (Wn_Cf (by simp at hN ⊢; omega))
  | cons b v ih =>
    cases b
    · obtain ⟨d, h1, h2, h3⟩ := ih (u ++ [false]) (by simp [hL]) (by simpa using hN)
      refine ⟨d, h1, by simpa [vl] using h2,
        Rch.head (Wn_Cf (by simp at hN ⊢; omega)) (step_none (mi := 0) (m := 1) (o' := none)
        (q' := some (.fin, 0, c)) ?_) ?_⟩
      · have h : co.tp (L 0) u.length = some false := by rw [hL]; simpa using tp_at u (false :: v)
        simp [delta, Cf_read, h]
      · simpa using h3
    · refine ⟨Cf none ip 0 u.length L [true], rfl, by simp [Cf, vl],
        Rch.head (Wn_Cf (by simp at hN ⊢; omega)) (step_none (mi := 0) (m := 0) (o' := some true)
        (q' := none) ?_) ?_⟩
      · have h : co.tp (L 0) u.length = some true := by rw [hL]; simpa using tp_at u (true :: v)
        simp [delta, Cf_read, h]
      · simpa using Rch.refl (Wn_Cf (by simp at hN ⊢; omega))

private noncomputable def tmOf (P : Prog) : MultiTapeTM (P.width + 1) Bool (St P.width P) :=
  MultiTapeTM.ofTr (.load, 0, mk P [P]) delta

private theorem tmOf_run {P : Prog} {B : ℕ} {x : List Bool} {t : ℕ → ℕ} (hx : code x ≤ B)
    (h : Exec B P (update (fun _ => 0) 0 (code x)) t) :
    (tmOf P).Computes x [decide (t 0 ≠ 0)] ∧
      (tmOf P).RunsInSpace x ((P.width + 1) * (2 * B.size + 1)) := by
  have hlen : x.length + 1 ≤ B.size := by
    refine Nat.lt_size.mpr (le_trans ?_ hx)
    rw [code, vl_append]; simp [vl]
  have hN0 : 0 < B.size := by omega
  have hB : 0 < B := Nat.size_pos.mp hN0
  obtain ⟨ip', g1⟩ := go_load (k := P.width) (P := P) hN0 (c := mk P [P]) hlen x [] rfl
    (fun _ => []) rfl 1 (by simp)
  have hr : Rep B.size (update (fun _ : Fin (P.width + 1) => ([] : List Bool)) 0 (x ++ [true]))
      (update (fun _ => 0) 0 (code x)) := by
    intro j
    by_cases hj : j = 0
    · subst hj; simp [code]; omega
    · have : (j : ℕ) ≠ 0 := fun e => hj (Fin.ext e)
      simp [hj, this, vl]
  obtain ⟨L', hL', g2⟩ := sim (k := P.width) (P := P) (x := x) (ip := ip') hB h le_rfl
    (conts_self P []) hr
  obtain ⟨d, h1, h2, g3⟩ := go_fin (P := P) (x := x) (N := B.size) (ip := ip') (c := mk P [])
    (L := L') (L' 0) [] rfl (by simpa using (hL' 0).2)
  have g4 : Go B.size (Cf (some (.run, 0, mk P [])) ip' 0 0 L' []) d := by
    refine go_run (d := mk P []) (ph := .fin) (i := 0) ?_ (by simpa using g3)
    intro a w; simp [delta, mk_val (conts_tail P [])]
  have g := (g1.trans g2).trans g4
  have hinit : (Cf (some (.load, 0, mk P [P])) 1 0 (([] : List Bool).length : ℤ)
      (fun _ => []) [] : Cfg (P.width + 1) Bool (St P.width P) x) = (tmOf P).initCfg x := by
    refine Cfg.ext rfl rfl ?_ ?_ rfl
    · funext j; simp [Cf, tp_nil]
    · funext j; by_cases hj : j = 0 <;> simp [Cf, hj]
  rw [hinit] at g
  obtain ⟨T, hT, hW⟩ := g
  have hrun : ∀ n, (tmOf P).runFrom ((tmOf P).initCfg x) n =
      (stepWith delta)^[n] ((tmOf P).initCfg x) := fun n => runFrom_ofTr _ _ _ _
  have hhalt : ((tmOf P).runFrom ((tmOf P).initCfg x) T).Halted := by rw [hrun, hT]; exact h1
  refine ⟨⟨T, hhalt, ?_⟩, ?_⟩
  · rw [hrun, hT, h2, (hL' 0).1]; rfl
  · intro p
    refine MultiTapeNTM.RunPath.InWindow.space_le (s := B.size) ?_
    rintro _ ⟨n, rfl⟩ i
    rw [MultiTapeTM.runPath_apply_eq_runFrom, p.head_eq]
    rcases le_total n.val T with hn | hn
    · rw [hrun]; exact hW _ hn i
    · rw [MultiTapeTM.runFrom_eq_of_halt _ _ hn hhalt, hrun]; exact hW _ le_rfl i

open Cslib.Complexity.Classes MetaMathlibExt.ComplexityTheory in
private theorem mem_PSPACE_of_exec {L : DecisionProblem} (P : Prog) (p : ℕ → ℕ) (c d : ℕ)
    (hp : ∀ n, p n ≤ c * n ^ d + c)
    (h : ∀ x, ∃ t, code x ≤ 2 ^ p x.length ∧
      Exec (2 ^ p x.length) P (update (fun _ => 0) 0 (code x)) t ∧ L x = decide (t 0 ≠ 0)) :
    L ∈ PSPACE := by
  have hfin : Finite (St P.width P) := finite_St
  refine Set.mem_iUnion.mpr ⟨d, mem_DSPACE_iff.mpr
    ⟨(P.width + 1) * (2 * c), (P.width + 1) * (2 * (c + 1) + 1), P.width + 1, _, hfin, tmOf P,
      ?_, ?_, ?_⟩⟩
  · intro x
    obtain ⟨t, h0, h1, h2⟩ := h x
    have := (tmOf_run h0 h1).1
    have hi : MultiTapeTM.indicator (langOf L) x = decide (t 0 ≠ 0) := by
      rw [← h2]
      cases hx : L x <;> simp [MultiTapeTM.indicator, langOf, hx]
    rwa [hi]
  · intro x
    obtain ⟨t, h0, h1, h2⟩ := h x
    refine (tmOf_run h0 h1).2.mono ?_
    rw [Nat.size_pow]
    have := hp x.length
    calc (P.width + 1) * (2 * (p x.length + 1) + 1)
        ≤ (P.width + 1) * (2 * (c * x.length ^ d + c + 1) + 1) := by gcongr
      _ = _ := by ring
  · obtain ⟨a, b, hb⟩ := exists_exponential_time_bound (tmOf P)
    refine ⟨fun n => (n + 2) * a * 2 ^ (b * ((P.width + 1) * (2 * (2 ^ p n).size + 1))),
      fun x => ?_⟩
    obtain ⟨t, h0, h1, h2⟩ := h x
    obtain ⟨⟨T, hT, _⟩, hs⟩ := tmOf_run h0 h1
    exact hb x _ hs ⟨T, hT⟩

end Machine

/-! ### The function algebra -/

private def Prog.ren (ρ : ℕ → ℕ) : Prog → Prog
  | .inc i => .inc (ρ i)
  | .dec i => .dec (ρ i)
  | .seq P Q => .seq (P.ren ρ) (Q.ren ρ)
  | .loop i P => .loop (ρ i) (P.ren ρ)

private theorem Exec.ren {B : ℕ} {P : Prog} {s t : ℕ → ℕ} (h : Exec B P s t) {ρ : ℕ → ℕ}
    (hρ : Injective ρ) : ∀ s' : ℕ → ℕ, (∀ i, s' (ρ i) = s i) →
      ∃ t' : ℕ → ℕ, Exec B (P.ren ρ) s' t' ∧ (∀ i, t' (ρ i) = t i) ∧
        ∀ j, (∀ i, ρ i ≠ j) → t' j = s' j := by
  induction h with
  | @inc i s h =>
    intro s' hs
    refine ⟨_, .inc (by rw [hs]; exact h), fun j => ?_, fun j hj => update_of_ne (hj i).symm _ _⟩
    by_cases hj : j = i
    · subst hj; simp [hs]
    · rw [update_of_ne hj, update_of_ne (fun e => hj (hρ e)), hs]
  | @dec i s h =>
    intro s' hs
    refine ⟨_, .dec (by rw [hs]; exact h), fun j => ?_, fun j hj => update_of_ne (hj i).symm _ _⟩
    by_cases hj : j = i
    · subst hj; simp [hs]
    · rw [update_of_ne hj, update_of_ne (fun e => hj (hρ e)), hs]
  | seq _ _ ih1 ih2 =>
    intro s' hs
    obtain ⟨t1, h1, h2, h3⟩ := ih1 s' hs
    obtain ⟨t2, h4, h5, h6⟩ := ih2 t1 h2
    exact ⟨t2, h1.seq h4, h5, fun j hj => (h6 j hj).trans (h3 j hj)⟩
  | stop h => exact fun s' hs => ⟨s', .stop (by rw [hs]; exact h), hs, fun _ _ => rfl⟩
  | step h _ _ ih1 ih2 =>
    intro s' hs
    obtain ⟨t1, h1, h2, h3⟩ := ih1 s' hs
    obtain ⟨t2, h4, h5, h6⟩ := ih2 t1 h2
    exact ⟨t2, .step (by rw [hs]; exact h) h1 h4, h5, fun j hj => (h6 j hj).trans (h3 j hj)⟩

/-- clear a register -/
private theorem exec_clear {B : ℕ} (i : ℕ) : ∀ (n : ℕ) (s : ℕ → ℕ), s i = n →
    Exec B (.loop i (.dec i)) s (update s i 0) := by
  intro n
  induction n with
  | zero => intro s h; rw [← h, update_eq_self]; exact .stop h
  | succ n ih =>
    intro s h
    refine .step (by omega) (.dec (by omega)) ?_
    have := ih (update s i (s i - 1)) (by simp [h])
    rwa [update_idem] at this

/-- move a register to an empty one -/
private theorem exec_move {B i j : ℕ} (hij : i ≠ j) : ∀ (n : ℕ) (s : ℕ → ℕ), s i = n → s i + s j ≤ B
    →
    Exec B (.loop i (.seq (.dec i) (.inc j))) s (update (update s i 0) j (s i + s j)) := by
  intro n
  induction n with
  | zero =>
    intro s h _
    have e : update (update s i 0) j (s i + s j) = s := by
      rw [h, zero_add]; nth_rw 1 [← h]; simp
    rw [e]; exact .stop h
  | succ n ih =>
    intro s h hB
    have h1 := ih (update (update s i (s i - 1)) j (s j + 1))
      (by rw [update_of_ne hij]; simp [h])
      (by rw [update_of_ne hij]; simp; omega)
    refine .step (by omega) (.seq (.dec (by omega)) (.inc (i := j) ?_)) ?_
    · rw [update_of_ne hij.symm]; omega
    · rw [update_of_ne hij.symm]
      convert h1 using 1
      funext l
      by_cases hl : l = j
      · subst hl; simp [update_of_ne hij]; omega
      · by_cases hl' : l = i
        · subst hl'; simp [update_of_ne hij]
        · simp [hl, hl']

/-- copy a register to an empty one through an empty scratch register -/
private def copyP (i j k : ℕ) : Prog :=
  .seq (.loop i (.seq (.dec i) (.seq (.inc j) (.inc k)))) (.loop k (.seq (.dec k) (.inc i)))

private theorem exec_copy {B i j k : ℕ} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) {s : ℕ → ℕ}
    (hj : s j = 0) (hk : s k = 0) (hB : s i ≤ B) :
    Exec B (copyP i j k) s (update s j (s i)) := by
  have h1 : ∀ (n : ℕ) (s : ℕ → ℕ), s i = n → s i + s j ≤ B → s i + s k ≤ B →
      Exec B (.loop i (.seq (.dec i) (.seq (.inc j) (.inc k)))) s
        (update (update (update s i 0) j (s i + s j)) k (s i + s k)) := by
    intro n
    induction n with
    | zero =>
      intro s h _ _
      have e : update (update (update s i 0) j (s i + s j)) k (s i + s k) = s := by
        funext l
        by_cases hl : l = k
        · subst hl; simp [h]
        by_cases hl' : l = j
        · subst hl'; simp [h, hl]
        by_cases hl2 : l = i
        · subst hl2; simp [h, hl, hl']
        · simp [hl, hl', hl2]
      rw [e]; exact .stop h
    | succ n ih =>
      intro s h hB hB'
      have h1 := ih (update (update (update s i (s i - 1)) j (s j + 1)) k (s k + 1))
        (by simp [hij, hik, h]) (by simp [hij, hik, hjk]; omega) (by simp [hij, hik]; omega)
      refine .step (by omega) (.seq (.dec (by omega)) (.seq (.inc (i := j) ?_)
        (.inc (i := k) ?_))) ?_
      · rw [update_of_ne hij.symm]; omega
      · simp [hik.symm, hjk.symm]; omega
      · convert h1 using 1
        · simp [hij.symm, hik.symm, hjk.symm]
        · funext l
          by_cases hl : l = k
          · subst hl; simp [hij, hik]; omega
          by_cases hl' : l = j
          · subst hl'; simp [hl, hij, hik]; omega
          by_cases hl2 : l = i
          · subst hl2; simp [hl, hl']
          · simp [hl, hl', hl2]
  refine .seq (h1 _ s rfl (by omega) (by omega)) ?_
  have h2 := exec_move (B := B) hik.symm (s i)
    (update (update (update s i 0) j (s i + s j)) k (s i + s k)) (by simp [hk])
    (by simp [hik, hij, hk]; omega)
  convert h2 using 1
  funext l
  by_cases hl : l = i
  · subst hl; simp [hij, hik, hk]
  by_cases hl' : l = k
  · subst hl'; simp [hl, hk, hjk.symm]
  by_cases hl2 : l = j
  · subst hl2; simp [hl, hl', hj]
  · simp [hl, hl', hl2]

/-- the store holding the first `n` variables -/
private def ld (n : ℕ) (e : ℕ → ℕ) : ℕ → ℕ := fun i => if i < n then e i else 0

/-- `P` computes `f` of the first `n` registers into register `n` under any bound `B ≥ 2 ^ q`
(where `Exec.inc` permits incrementing from `B - 1` up to `B`). -/
private structure Spec (f : (ℕ → ℕ) → ℕ) (n : ℕ) (P : Prog) (q : Polynomial ℕ) : Prop where
  dep : ∀ e e' : ℕ → ℕ, (∀ i < n, e i = e' i) → f e = f e'
  sz : ∀ (e : ℕ → ℕ) (M : ℕ), (∀ i < n, (e i).size ≤ M) → (f e).size ≤ q.eval M
  ex : ∀ (e : ℕ → ℕ) (M : ℕ), (∀ i < n, (e i).size ≤ M) → ∀ B, 2 ^ q.eval M ≤ B →
    Exec B P (ld n e) (update (ld n e) n (f e))

/-- polynomial space functions of finitely many variables -/
private def PS (f : (ℕ → ℕ) → ℕ) : Prop := ∃ n P q, Spec f n P q

/-- the store map of a call: arguments, output and scratch registers -/
private def pl (n : ℕ) (a : ℕ → ℕ) (o F : ℕ) (i : ℕ) : ℕ := if i < n then a i else if i = n then o
    else F + i

private theorem pl_inj {n : ℕ} {a : ℕ → ℕ} {o F : ℕ} (ha : ∀ i < n, ∀ j < n, a i = a j → i = j)
    (hF : ∀ i < n, a i < F) (ho : o < F) (hoa : ∀ i < n, a i ≠ o) : Injective (pl n a o F) := by
  intro i j h
  unfold pl at h
  split_ifs at h with h1 h2 h3 h4 h5 h6 h7
  · exact ha i h1 j h2 h
  · exact absurd h (hoa i h1)
  · have := hF i h1; omega
  · exact absurd h.symm (hoa j h5)
  · omega
  · omega
  · have := hF j h7; omega
  · omega
  · omega

private theorem Spec.call {f : (ℕ → ℕ) → ℕ} {n : ℕ} {P : Prog} {q : Polynomial ℕ} (h : Spec f n P q)
    {a : ℕ → ℕ} {o F : ℕ} (ha : ∀ i < n, ∀ j < n, a i = a j → i = j)
    (hF : ∀ i < n, a i < F) (ho : o < F) (hoa : ∀ i < n, a i ≠ o) {s : ℕ → ℕ} (hs : s o = 0)
    (hs' : ∀ j, F ≤ j → s j = 0) {M B : ℕ} (hM : ∀ i < n, (s (a i)).size ≤ M)
    (hB : 2 ^ q.eval M ≤ B) :
    Exec B (P.ren (pl n a o F)) s (update s o (f fun i => s (a i))) := by
  obtain ⟨t', h1, h2, h3⟩ := (h.ex (fun i => s (a i)) M hM B hB).ren (pl_inj ha hF ho hoa) s (by
    intro i
    unfold pl ld
    split_ifs with h1 h2
    · rfl
    · exact hs
    · exact hs' _ (by omega))
  convert h1 using 1
  funext j
  by_cases hj : ∃ i, pl n a o F i = j
  · obtain ⟨i, rfl⟩ := hj
    rw [h2]
    unfold pl ld
    split_ifs with h4 h5
    · rw [update_of_ne (hoa i h4), update_of_ne (by omega)]; simp [h4]
    · subst h5; simp
    · rw [update_of_ne (by omega), update_of_ne h5, hs' _ (by omega)]; simp [h4]
  · have hj' : ∀ i, pl n a o F i ≠ j := fun i hi => hj ⟨i, hi⟩
    rw [h3 j hj', update_of_ne]
    rintro rfl
    exact hj' n (by simp [pl])

private theorem eval_mono (q : Polynomial ℕ) : Monotone fun n => q.eval n := by
  intro a b h
  simp only [Polynomial.eval_eq_sum_range]
  gcongr

/-- registers: variables, output, and three temporaries -/
private def S5 (N : ℕ) (e : ℕ → ℕ) (x y x' y' : ℕ) : ℕ → ℕ := fun l =>
  if l < N then e l else if l = N then x else if l = N + 1 then y else if l = N + 2 then x'
  else if l = N + 3 then y' else 0

section
variable {N : ℕ} {e : ℕ → ℕ} {x y x' y' v : ℕ}

private theorem S5_ld : S5 N e 0 0 0 0 = ld N e := by funext l; unfold S5 ld; split_ifs <;> rfl
private theorem S5_out : S5 N e v 0 0 0 = update (ld N e) N v := by
  funext l; unfold S5 ld
  by_cases h : l = N
  · subst h; simp
  · rw [update_of_ne h]; split_ifs <;> rfl
private theorem S5_0 : update (S5 N e x y x' y') N v = S5 N e v y x' y' := by
  funext l
  by_cases h : l = N
  · subst h; simp [S5]
  · rw [update_of_ne h]; simp [S5, h]
private theorem S5_1 : update (S5 N e x y x' y') (N + 1) v = S5 N e x v x' y' := by
  funext l
  by_cases h : l = N + 1
  · subst h; simp [S5]
  · rw [update_of_ne h]; simp [S5, h]
private theorem S5_2 : update (S5 N e x y x' y') (N + 2) v = S5 N e x y v y' := by
  funext l
  by_cases h : l = N + 2
  · subst h; simp [S5]
  · rw [update_of_ne h]; simp [S5, h]
private theorem S5_3 : update (S5 N e x y x' y') (N + 3) v = S5 N e x y x' v := by
  funext l
  by_cases h : l = N + 3
  · subst h; simp [S5]
  · rw [update_of_ne h]; simp [S5, h]
private theorem S5_lt {l : ℕ} (h : l < N) : S5 N e x y x' y' l = e l := by simp [S5, h]
private theorem S5_r0 : S5 N e x y x' y' N = x := by simp [S5]
private theorem S5_r1 : S5 N e x y x' y' (N + 1) = y := by simp [S5]
private theorem S5_r2 : S5 N e x y x' y' (N + 2) = x' := by simp [S5]
private theorem S5_r3 : S5 N e x y x' y' (N + 3) = y' := by simp [S5]
private theorem S5_hi {l : ℕ} (h : N + 4 ≤ l) : S5 N e x y x' y' l = 0 := by
  unfold S5; split_ifs <;> omega
end

/-- extend an environment -/
private def cs (x : ℕ) (e : ℕ → ℕ) : ℕ → ℕ
  | 0 => x
  | i + 1 => e i

/-- drop the first variable -/
private abbrev tl (e : ℕ → ℕ) : ℕ → ℕ := fun i => e (i + 1)

private theorem pow_le_of_eval {q r : Polynomial ℕ} {M B : ℕ} (h : q.eval M ≤ r.eval M)
    (hB : 2 ^ r.eval M ≤ B) : 2 ^ q.eval M ≤ B :=
  (Nat.pow_le_pow_right (by norm_num) h).trans hB

private theorem PS.var (i : ℕ) : PS (fun e => e i) := by
  refine ⟨i + 1, copyP i (i + 1) (i + 2), Polynomial.X, ?_, ?_, ?_⟩
  · exact fun e e' h => h i (Nat.lt_succ_self i)
  · intro e M h; simpa using h i (Nat.lt_succ_self i)
  · intro e M h B hB
    have h1 := (Nat.size_le.mp (h i (Nat.lt_succ_self i))).le
    rw [Polynomial.eval_X] at hB
    have := exec_copy (B := B) (i := i) (j := i + 1) (k := i + 2) (s := ld (i + 1) e) (by omega)
      (by omega) (by omega) (by simp [ld]) (by simp [ld]) (by simp [ld]; simpa using h1.trans hB)
    simpa [ld] using this

private theorem PS.zero : PS (fun _ => 0) := by
  refine ⟨0, .loop 1 (.dec 1), 0, fun _ _ _ => rfl, by simp, fun e M h B hB => ?_⟩
  have : update (ld 0 e) 0 0 = ld 0 e := by funext l; by_cases h : l = 0 <;> simp [ld, update, h]
  rw [this]
  exact .stop (by simp [ld])

private theorem PS.succ0 : PS (fun e => e 0 + 1) := by
  refine ⟨1, .seq (copyP 0 1 2) (.inc 1), Polynomial.X + 1, ?_, ?_, ?_⟩
  · intro e e' h; simp only [h 0 (by omega)]
  · intro e M h
    have hs : (e 0 + 1).size ≤ (e 0).size + 1 := by
      rw [Nat.size_le, pow_succ]; have := Nat.lt_size_self (e 0); omega
    simpa using hs.trans (Nat.succ_le_succ (h 0 (by omega)))
  · intro e M h B hB
    have h0 : ld 1 e 0 = e 0 := by simp [ld]
    have h1 := (Nat.size_le.mp (h 0 (by omega)))
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one, pow_succ] at hB
    have := exec_copy (B := B) (i := 0) (j := 1) (k := 2) (s := ld 1 e) (by omega) (by omega)
      (by omega) (by simp [ld]) (by simp [ld]) (by rw [h0]; omega)
    refine this.seq ?_
    have h2 := Exec.inc (B := B) (i := 1) (s := update (ld 1 e) 1 (ld 1 e 0))
      (by simp [h0]; omega)
    simpa [h0] using h2

private theorem Spec.call5 {f : (ℕ → ℕ) → ℕ} {n : ℕ} {P : Prog} {q r : Polynomial ℕ}
    (h : Spec f n P q)
    {a : ℕ → ℕ} {o F N : ℕ} (ha : ∀ i < n, ∀ j < n, a i = a j → i = j)
    (hF : ∀ i < n, a i < F) (ho : o < F) (hoa : ∀ i < n, a i ≠ o) {e : ℕ → ℕ} {x y x' y' : ℕ}
    (hs : S5 N e x y x' y' o = 0) (hs' : ∀ j, F ≤ j → S5 N e x y x' y' j = 0) {M M' B : ℕ}
    {e' : ℕ → ℕ} (he : ∀ i < n, S5 N e x y x' y' (a i) = e' i)
    (hM : ∀ i < n, (e' i).size ≤ M') (hq : q.eval M' ≤ r.eval M) (hB : 2 ^ r.eval M ≤ B) :
    Exec B (P.ren (pl n a o F)) (S5 N e x y x' y') (update (S5 N e x y x' y') o (f e')) := by
  have := h.call ha hF ho hoa hs hs' (M := M') (B := B) (fun i hi => by rw [he i hi]; exact hM i hi)
    ((Nat.pow_le_pow_right (by norm_num) hq).trans hB)
  rwa [h.dep _ e' he] at this

private theorem PS.ren {f : (ℕ → ℕ) → ℕ} (hf : PS f) {r : ℕ → ℕ} (hr : Injective r) :
    PS (fun e => f fun i => e (r i)) := by
  obtain ⟨n, P, q, h⟩ := hf
  let N := ∑ i ∈ Finset.range n, (r i + 1)
  have hN : ∀ i < n, r i < N := fun i hi => by
    have := Finset.single_le_sum (f := fun i => r i + 1) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr hi)
    exact Nat.lt_of_succ_le this
  refine ⟨N, P.ren (pl n r N (N + 4)), q, ?_, ?_, ?_⟩
  · exact fun e e' he => h.dep _ _ fun i hi => he _ (hN i hi)
  · exact fun e M hM => h.sz _ M fun i hi => hM _ (hN i hi)
  · intro e M hM B hB
    rw [← S5_out, ← S5_0 (x := 0), ← S5_ld]
    exact h.call5 (r := q) (M := M) (M' := M) (fun i _ j _ hij => hr hij)
      (fun i hi => by have := hN i hi; omega) (by omega) (fun i hi => (hN i hi).ne) S5_r0
      (fun j hj => S5_hi hj) (fun i hi => S5_lt (hN i hi)) (fun i hi => hM _ (hN i hi)) le_rfl hB

private theorem PS.dr {f : (ℕ → ℕ) → ℕ} (hf : PS f) : PS (fun e => f (tl e)) :=
  hf.ren (r := fun i => i + 1) (fun _ _ h => Nat.succ_injective h)

/-- arguments of a function of one new variable -/
private def a1 (N : ℕ) : ℕ → ℕ
  | 0 => N + 1
  | i + 1 => i

private theorem PS.lt {f g : (ℕ → ℕ) → ℕ} (hf : PS f) (hg : PS g) : PS (fun e => f (cs (g e) e)) :=
    by
  obtain ⟨n, P, q, h⟩ := hf
  obtain ⟨n', P', q', h'⟩ := hg
  let N := n + n'
  let r := q' + q.comp (Polynomial.X + q')
  have hr : ∀ M, r.eval M = q'.eval M + q.eval (M + q'.eval M) := fun M => by simp [r]
  refine ⟨N, .seq (P'.ren (pl n' id (N + 1) (N + 4))) (.seq (P.ren (pl n (a1 N) N (N + 4)))
    (.loop (N + 1) (.dec (N + 1)))), r, ?_, ?_, ?_⟩
  · intro e e' he
    refine h.dep _ _ fun i hi => ?_
    cases i with
    | zero => exact h'.dep _ _ fun i hi => he i (by omega)
    | succ i => exact he i (by omega)
  · intro e M hM
    rw [hr]
    refine (h.sz _ (M + q'.eval M) fun i hi => ?_).trans (Nat.le_add_left _ _)
    cases i with
    | zero => exact (h'.sz e M fun i hi => hM i (by omega)).trans (Nat.le_add_left _ _)
    | succ i => exact (hM i (by omega)).trans (Nat.le_add_right _ _)
  · intro e M hM B hB
    have hM' : ∀ i < n, ((cs (g e) e) i).size ≤ M + q'.eval M := by
      intro i hi
      cases i with
      | zero => exact (h'.sz e M fun i hi => hM i (by omega)).trans (Nat.le_add_left _ _)
      | succ i => exact (hM i (by omega)).trans (Nat.le_add_right _ _)
    rw [← S5_out, ← S5_ld]
    have e1 := h'.call5 (r := r) (M := M) (M' := M) (a := id) (o := N + 1) (F := N + 4) (N := N)
      (e := e) (x := 0) (y := 0) (x' := 0) (y' := 0) (e' := e) (B := B) (fun i _ j _ hij => hij)
      (fun i hi => by simp only [id]; omega) (by omega) (fun i hi => by simp only [id]; omega) S5_r1
      (fun j hj => S5_hi hj) (fun i hi => S5_lt (by simp only [id]; omega))
      (fun i hi => hM i (by omega)) (by rw [hr]; exact Nat.le_add_right _ _) hB
    rw [S5_1] at e1
    have e2 := h.call5 (r := r) (M := M) (M' := M + q'.eval M) (a := a1 N) (o := N) (F := N + 4)
      (N := N) (e := e) (x := 0) (y := g e) (x' := 0) (y' := 0) (e' := cs (g e) e) (B := B)
      (by
        intro i hi j hj hij
        cases i <;> cases j <;> simp only [a1] at hij <;> omega)
      (by intro i hi; cases i <;> simp only [a1] <;> omega) (by omega)
      (by intro i hi; cases i <;> simp only [a1] <;> omega) S5_r0 (fun j hj => S5_hi hj)
      (by
        intro i hi
        cases i with
        | zero => exact S5_r1
        | succ i => exact S5_lt (l := i) (by omega)) hM' (by rw [hr]; exact Nat.le_add_left _ _) hB
    rw [S5_0] at e2
    have e3 := exec_clear (B := B) (N + 1) _ (S5 N e (f (cs (g e) e)) (g e) 0 0) rfl
    rw [S5_1] at e3
    exact e1.seq (e2.seq e3)

/-- arguments of a function of two new variables -/
private def a2 (N : ℕ) : ℕ → ℕ
  | 0 => N
  | 1 => N + 1
  | i + 2 => i

/-- functions with polynomially bounded values -/
private def VB (b : (ℕ → ℕ) → ℕ) : Prop :=
  ∃ n, ∃ q : Polynomial ℕ, ∀ e M, (∀ i < n, (e i).size ≤ M) → b e ≤ q.eval M

/-- **While loops** on two state variables, run until the second one vanishes. -/
private theorem PS.wh {g₁ g₂ h₁ h₂ f b : (ℕ → ℕ) → ℕ} (hg₁ : PS g₁) (hg₂ : PS g₂) (hh₁ : PS h₁)
    (hh₂ : PS h₂) (hb : VB b) (st : (ℕ → ℕ) → ℕ → ℕ × ℕ) (st0 : ∀ e, st e 0 = (g₁ e, g₂ e))
    (st1 : ∀ e j, st e (j + 1) =
      (h₁ (cs (st e j).1 (cs (st e j).2 e)), h₂ (cs (st e j).1 (cs (st e j).2 e))))
    (hres : ∀ e, ∃ j, (st e j).2 = 0 ∧ (∀ i < j, (st e i).2 ≠ 0) ∧
      (∀ i ≤ j, (st e i).1.size ≤ b e ∧ (st e i).2.size ≤ b e) ∧ f e = (st e j).1) : PS f := by
  obtain ⟨n1, P1, q1, k1⟩ := hg₁
  obtain ⟨n2, P2, q2, k2⟩ := hg₂
  obtain ⟨n3, P3, q3, k3⟩ := hh₁
  obtain ⟨n4, P4, q4, k4⟩ := hh₂
  obtain ⟨n5, q5, k5⟩ := hb
  let N := n1 + n2 + n3 + n4 + n5
  let r := q1 + q2 + q5 + q3.comp (Polynomial.X + q5) + q4.comp (Polynomial.X + q5)
  have hr : ∀ M, r.eval M = q1.eval M + q2.eval M + q5.eval M + q3.eval (M + q5.eval M) +
    q4.eval (M + q5.eval M) := fun M => by simp [r]
  have hdep : ∀ e e' : ℕ → ℕ, (∀ i < N, e i = e' i) → ∀ j, st e j = st e' j := by
    intro e e' he j
    induction j with
    | zero => rw [st0, st0, k1.dep e e' fun i hi => he i (by omega),
        k2.dep e e' fun i hi => he i (by omega)]
    | succ j ih =>
      have : ∀ i < N + 2, cs (st e j).1 (cs (st e j).2 e) i =
          cs (st e' j).1 (cs (st e' j).2 e') i := by
        intro i hi
        rw [ih]
        rcases i with _ | _ | i
        · rfl
        · rfl
        · exact he i (by omega)
      rw [st1, st1, k3.dep _ _ fun i hi => this i (by omega),
        k4.dep _ _ fun i hi => this i (by omega)]
  let body : Prog := .seq (P3.ren (pl n3 (a2 N) (N + 2) (N + 4)))
    (.seq (P4.ren (pl n4 (a2 N) (N + 3) (N + 4))) (.seq (.loop N (.dec N))
    (.seq (.loop (N + 1) (.dec (N + 1))) (.seq (.loop (N + 2) (.seq (.dec (N + 2)) (.inc N)))
      (.loop (N + 3) (.seq (.dec (N + 3)) (.inc (N + 1))))))))
  refine ⟨N, .seq (P1.ren (pl n1 id N (N + 4))) (.seq (P2.ren (pl n2 id (N + 1) (N + 4)))
    (.loop (N + 1) body)), r, ?_, ?_, ?_⟩
  · intro e e' he
    obtain ⟨j, h1, h2, -, h4⟩ := hres e
    obtain ⟨j', h1', h2', -, h4'⟩ := hres e'
    have hs := hdep e e' he
    have : j = j' := by
      rcases lt_trichotomy j j' with h | h | h
      · exact absurd (hs j ▸ h1) (h2' j h)
      · exact h
      · exact absurd ((hs j').symm ▸ h1') (h2 j' h)
    rw [h4, h4', hs, this]
  · intro e M hM
    obtain ⟨j, -, -, h3, h4⟩ := hres e
    have := k5 e M fun i hi => hM i (by omega)
    rw [h4, hr]
    have := (h3 j le_rfl).1
    omega
  · intro e M hM B hB
    obtain ⟨j, h1, h2, h3, h4⟩ := hres e
    have hbM := k5 e M fun i hi => hM i (by omega)
    have hB5 : ∀ v : ℕ, v.size ≤ b e → v ≤ B := fun v hv => by
      refine (Nat.size_le.mp (hv.trans hbM)).le.trans
          ((Nat.pow_le_pow_right (by norm_num) ?_).trans hB)
      rw [hr]; omega
    have hloop : ∀ d i, i + d = j → Exec B (.loop (N + 1) body)
        (S5 N e (st e i).1 (st e i).2 0 0) (S5 N e (st e j).1 0 0 0) := by
      intro d
      induction d with
      | zero =>
        intro i hi
        obtain rfl : i = j := hi
        rw [h1]
        exact .stop S5_r1
      | succ d ih =>
        intro i hi
        have hM' : ∀ l < N + 2, ((cs (st e i).1 (cs (st e i).2 e)) l).size ≤ M + q5.eval M := by
          intro l hl
          rcases l with _ | _ | l
          · exact ((h3 i (by omega)).1.trans hbM).trans (Nat.le_add_left _ _)
          · exact ((h3 i (by omega)).2.trans hbM).trans (Nat.le_add_left _ _)
          · exact (hM l (by omega)).trans (Nat.le_add_right _ _)
        have hS : ∀ x' y', ∀ l < N + 2, S5 N e (st e i).1 (st e i).2 x' y' (a2 N l) =
            (cs (st e i).1 (cs (st e i).2 e)) l := by
          intro x' y' l hl
          rcases l with _ | _ | l
          · exact S5_r0
          · exact S5_r1
          · exact S5_lt (l := l) (by omega)
        have ainj : ∀ i < N + 2, ∀ j < N + 2, a2 N i = a2 N j → i = j := by
          intro i hi j hj hij
          rcases i with _ | _ | i <;> rcases j with _ | _ | j <;> simp only [a2] at hij <;> omega
        have alt : ∀ i < N + 2, a2 N i < N + 2 := by
          intro i hi
          rcases i with _ | _ | i <;> simp only [a2] <;> omega
        have e1 := k3.call5 (r := r) (M := M) (M' := M + q5.eval M) (a := a2 N) (o := N + 2)
          (F := N + 4) (N := N) (e := e) (x := (st e i).1) (y := (st e i).2) (x' := 0) (y' := 0)
          (e' := cs (st e i).1 (cs (st e i).2 e)) (B := B)
          (fun i hi j hj => ainj i (by omega) j (by omega))
          (fun i hi => by have := alt i (by omega); omega) (by omega)
          (fun i hi => by have := alt i (by omega); omega) S5_r2 (fun j hj => S5_hi hj)
          (fun l hl => hS _ _ l (by omega)) (fun l hl => hM' l (by omega)) (by rw [hr]; omega) hB
        have e2 := k4.call5 (r := r) (M := M) (M' := M + q5.eval M) (a := a2 N) (o := N + 3)
          (F := N + 4) (N := N) (e := e) (x := (st e i).1) (y := (st e i).2)
          (x' := (st e (i + 1)).1) (y' := 0)
          (e' := cs (st e i).1 (cs (st e i).2 e)) (B := B)
          (fun i hi j hj => ainj i (by omega) j (by omega))
          (fun i hi => by have := alt i (by omega); omega) (by omega)
          (fun i hi => by have := alt i (by omega); omega) S5_r3 (fun j hj => S5_hi hj)
          (fun l hl => hS _ _ l (by omega)) (fun l hl => hM' l (by omega)) (by rw [hr]; omega) hB
        have s1 : h₁ (cs (st e i).1 (cs (st e i).2 e)) = (st e (i + 1)).1 := by rw [st1]
        have s2 : h₂ (cs (st e i).1 (cs (st e i).2 e)) = (st e (i + 1)).2 := by rw [st1]
        rw [S5_2, s1] at e1
        rw [S5_3, s2] at e2
        have b1 := h3 (i + 1) (by omega)
        have e3 := exec_clear (B := B) N _
          (S5 N e (st e i).1 (st e i).2 (st e (i + 1)).1 (st e (i + 1)).2) rfl
        rw [S5_0] at e3
        have e4 := exec_clear (B := B) (N + 1) _
          (S5 N e 0 (st e i).2 (st e (i + 1)).1 (st e (i + 1)).2) rfl
        rw [S5_1] at e4
        have e5 := exec_move (B := B) (i := N + 2) (j := N) (by omega) _
          (S5 N e 0 0 (st e (i + 1)).1 (st e (i + 1)).2) rfl
          (by rw [S5_r2, S5_r0]; exact hB5 _ b1.1)
        rw [S5_2, S5_0, S5_r2, S5_r0, add_zero] at e5
        have e6 := exec_move (B := B) (i := N + 3) (j := N + 1) (by omega) _
          (S5 N e (st e (i + 1)).1 0 0 (st e (i + 1)).2) rfl
          (by rw [S5_r3, S5_r1]; exact hB5 _ b1.2)
        rw [S5_3, S5_1, S5_r3, S5_r1, add_zero] at e6
        exact .step (by rw [S5_r1]; exact h2 i (by omega))
          (e1.seq (e2.seq (e3.seq (e4.seq (e5.seq e6))))) (ih (i + 1) (by omega))
    rw [← S5_out, ← S5_ld]
    have e1 := k1.call5 (r := r) (M := M) (M' := M) (a := id) (o := N) (F := N + 4) (N := N)
      (e := e) (x := 0) (y := 0) (x' := 0) (y' := 0) (e' := e) (B := B) (fun i _ j _ hij => hij)
      (fun i hi => by simp only [id]; omega) (by omega) (fun i hi => by simp only [id]; omega) S5_r0
      (fun j hj => S5_hi hj) (fun i hi => S5_lt (by simp only [id]; omega))
      (fun i hi => hM i (by omega)) (by rw [hr]; omega) hB
    have e2 := k2.call5 (r := r) (M := M) (M' := M) (a := id) (o := N + 1) (F := N + 4) (N := N)
      (e := e) (x := g₁ e) (y := 0) (x' := 0) (y' := 0) (e' := e) (B := B) (fun i _ j _ hij => hij)
      (fun i hi => by simp only [id]; omega) (by omega) (fun i hi => by simp only [id]; omega) S5_r1
      (fun j hj => S5_hi hj) (fun i hi => S5_lt (by simp only [id]; omega))
      (fun i hi => hM i (by omega)) (by rw [hr]; omega) hB
    rw [S5_0] at e1
    rw [S5_1] at e2
    have e3 := hloop j 0 (by omega)
    rw [st0] at e3
    rw [h4]
    exact e1.seq (e2.seq e3)

/-! ### Derived closure properties -/

private theorem PS.congr {f g : (ℕ → ℕ) → ℕ} (hf : PS f) (h : ∀ e, f e = g e) : PS g := by
  rwa [show g = f from funext fun e => (h e).symm]

private theorem PS.shift {f : (ℕ → ℕ) → ℕ} (hf : PS f) (k : ℕ) : PS (fun e => f fun i => e (i + k))
    :=
  hf.ren (r := fun i => i + k) (fun _ _ h => Nat.add_right_cancel h)

/-- closure under substitution -/
private theorem PS.subst {f : (ℕ → ℕ) → ℕ} (hf : PS f) {a : ℕ → (ℕ → ℕ) → ℕ} (ha : ∀ i, PS (a i)) :
    PS (fun e => f fun i => a i e) := by
  obtain ⟨n, P, q, h⟩ := id hf
  have key : ∀ k ≤ n, PS (fun e => f fun i => if i < k then a i (fun j => e (j + (n - k)))
      else e (i - k)) := by
    intro k
    induction k with
    | zero => intro _; simpa using hf
    | succ k ih =>
      intro hk
      refine ((ih (by omega)).lt ((ha k).shift (n - (k + 1)))).congr fun e => ?_
      congr 1
      funext i
      rcases lt_trichotomy i k with hi | rfl | hi
      · rw [ite_eq_left hi, ite_eq_left (by omega)]
        congr 1
        funext j
        rw [show j + (n - k) = j + (n - (k + 1)) + 1 by omega]
        rfl
      · simp [cs]
      · rw [ite_eq_right (by omega), ite_eq_right (by omega),
          show i - k = i - (k + 1) + 1 by omega]
        rfl
  refine (key n le_rfl).congr fun e => h.dep _ _ fun i hi => ?_
  simp [hi]

private theorem PS.comp1 {F : ℕ → ℕ} (hF : PS fun e => F (e 0)) {a : (ℕ → ℕ) → ℕ} (ha : PS a) :
    PS fun e => F (a e) := hF.lt ha

private theorem PS.comp2 {F : ℕ → ℕ → ℕ} (hF : PS fun e => F (e 0) (e 1)) {a b : (ℕ → ℕ) → ℕ}
    (ha : PS a) (hb : PS b) : PS fun e => F (a e) (b e) :=
  hF.subst (a := fun i => match i with | 0 => a | _ => b) (by intro i; cases i <;> assumption)

private theorem PS.comp3 {F : ℕ → ℕ → ℕ → ℕ} (hF : PS fun e => F (e 0) (e 1) (e 2))
    {a b c : (ℕ → ℕ) → ℕ} (ha : PS a) (hb : PS b) (hc : PS c) : PS fun e => F (a e) (b e) (c e) :=
  hF.subst (a := fun i => match i with | 0 => a | 1 => b | _ => c)
    (by intro i; rcases i with _ | _ | i <;> assumption)

/-- insert an unused variable after the first one -/
private theorem PS.skip {F : ℕ → (ℕ → ℕ) → ℕ} (hF : PS fun e => F (e 0) (tl e)) :
    PS fun e => F (e 0) (tl (tl e)) :=
  hF.ren (r := fun i => if i = 0 then 0 else i + 1)
      (by intro i j h; simp only at h; split_ifs at h <;> omega)

private theorem PS.succ {a : (ℕ → ℕ) → ℕ} (ha : PS a) : PS fun e => a e + 1 := PS.succ0.comp1 ha

private theorem PS.const (n : ℕ) : PS fun _ => n := by
  induction n with
  | zero => exact PS.zero
  | succ n ih => exact ih.succ

private theorem PS.pred {a : (ℕ → ℕ) → ℕ} (ha : PS a) : PS fun e => a e - 1 := by
  refine PS.comp1 (F := fun x => x - 1) ?_ ha
  refine ⟨1, .seq (copyP 0 1 2) (.seq (.loop 1 (.seq (.dec 1) (.loop 1 (.seq (.dec 1) (.inc 2)))))
    (.loop 2 (.seq (.dec 2) (.inc 1)))), Polynomial.X, ?_, ?_, ?_⟩
  · intro e e' h; simp only [h 0 (by omega)]
  · intro e M h
    rw [Polynomial.eval_X]
    exact (Nat.size_le_size (Nat.sub_le _ _)).trans (h 0 (by omega))
  · intro e M h B hB
    have h1 := (Nat.size_le.mp (h 0 (by omega))).le
    rw [Polynomial.eval_X] at hB
    have h0 : ld 1 e 0 = e 0 := by simp [ld]
    have e1 := exec_copy (B := B) (i := 0) (j := 1) (k := 2) (s := ld 1 e) (by omega) (by omega)
      (by omega) (by simp [ld]) (by simp [ld]) (by rw [h0]; omega)
    rw [h0] at e1
    refine e1.seq ?_
    rcases hv : e 0 with _ | v
    · exact (Exec.stop (by simp)).seq (.stop (by simp [ld]))
    · have e2 := exec_move (B := B) (i := 1) (j := 2) (by omega) _
        (update (update (ld 1 e) 1 (v + 1)) 1 (v + 1 - 1)) rfl (by simp [ld]; omega)
      have e3 := exec_move (B := B) (i := 2) (j := 1) (by omega) _
        (update (update (update (update (ld 1 e) 1 (v + 1)) 1 (v + 1 - 1)) 1 0) 2 v) rfl
        (by simp; omega)
      have hd := Exec.dec (B := B) (i := 1) (s := update (ld 1 e) 1 (v + 1)) (by simp)
      rw [update_self] at hd
      have h2 : (ld 1 e) 2 = 0 := by simp [ld]
      refine (Exec.step (by simp) (hd.seq e2) (.stop (by simp))).seq ?_
      convert e3 using 1
      · simp [h2]
      · funext l
        by_cases hl : l = 1
        · subst hl; simp
        · by_cases hl2 : l = 2
          · subst hl2; simp [h2]
          · simp [hl, hl2]

/-! bounds -/

private theorem VB.mono {b b' : (ℕ → ℕ) → ℕ} (h : VB b') (hb : ∀ e, b e ≤ b' e) : VB b := by
  obtain ⟨n, q, h⟩ := h
  exact ⟨n, q, fun e M hM => (hb e).trans (h e M hM)⟩

private theorem VB.of {f : (ℕ → ℕ) → ℕ} (h : PS f) : VB fun e => (f e).size := by
  obtain ⟨n, P, q, h⟩ := h
  exact ⟨n, q, h.sz⟩

private theorem VB.const (c : ℕ) : VB fun _ => c := ⟨0, Polynomial.C c, by simp⟩

private theorem VB.add {b b' : (ℕ → ℕ) → ℕ} (h : VB b) (h' : VB b') : VB fun e => b e + b' e := by
  obtain ⟨n, q, h⟩ := h
  obtain ⟨n', q', h'⟩ := h'
  refine ⟨n + n', q + q', fun e M hM => ?_⟩
  rw [Polynomial.eval_add]
  exact Nat.add_le_add (h e M fun i hi => hM i (by omega)) (h' e M fun i hi => hM i (by omega))

private theorem VB.mul {b b' : (ℕ → ℕ) → ℕ} (h : VB b) (h' : VB b') : VB fun e => b e * b' e := by
  obtain ⟨n, q, h⟩ := h
  obtain ⟨n', q', h'⟩ := h'
  refine ⟨n + n', q * q', fun e M hM => ?_⟩
  rw [Polynomial.eval_mul]
  exact Nat.mul_le_mul (h e M fun i hi => hM i (by omega)) (h' e M fun i hi => hM i (by omega))

/-- **Iteration**. -/
private theorem PS.iterate {g c b : (ℕ → ℕ) → ℕ} {H : ℕ → (ℕ → ℕ) → ℕ} (hg : PS g) (hc : PS c)
    (hH : PS fun e => H (e 0) (tl e)) (hb : VB b)
    (h : ∀ e, ∀ j ≤ c e, ((fun x => H x e)^[j] (g e)).size ≤ b e) :
    PS fun e => (fun x => H x e)^[c e] (g e) := by
  refine PS.wh (h₁ := fun e => H (e 0) (tl (tl e))) (h₂ := fun e => e 1 - 1) hg hc hH.skip
    (PS.var 1).pred (hb.add (VB.of hc)) (fun e j => ((fun x => H x e)^[j] (g e), c e - j))
    (fun e => rfl) (fun e j => ?_) (fun e => ⟨c e, by simp, fun i hi => ?_, fun i hi => ?_, rfl⟩)
  · rw [iterate_succ_apply']
    simp only [cs, Prod.mk.injEq]
    exact ⟨rfl, by omega⟩
  · simp only; omega
  · exact ⟨(h e i hi).trans (Nat.le_add_right _ _),
      (Nat.size_le_size (Nat.sub_le _ _)).trans (Nat.le_add_left _ _)⟩

private theorem lt_two_pow_size (n : ℕ) : n < 2 ^ n.size := Nat.size_le.mp le_rfl

private theorem PS.add {a b : (ℕ → ℕ) → ℕ} (ha : PS a) (hb : PS b) : PS fun e => a e + b e := by
  refine PS.comp2 (F := fun x y => x + y) ?_ ha hb
  have h : ∀ (x j : ℕ), (fun x => x + 1)^[j] x = x + j := by
    intro x j
    induction j with
    | zero => rfl
    | succ j ih => rw [iterate_succ_apply', ih]; rfl
  refine (PS.iterate (H := fun x _ => x + 1) (PS.var 0) (PS.var 1) (PS.var 0).succ
    (b := fun e => (e 0).size + (e 1).size + 1)
    (((VB.of (PS.var 0)).add (VB.of (PS.var 1))).add (VB.const 1)) fun e j hj => ?_).congr
      fun e => h _ _
  rw [h, Nat.size_le]
  have h1 := lt_two_pow_size (e 0)
  have h2 := lt_two_pow_size (e 1)
  have h3 : 2 ^ (e 0).size ≤ 2 ^ ((e 0).size + (e 1).size) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have h4 : 2 ^ (e 1).size ≤ 2 ^ ((e 0).size + (e 1).size) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [pow_succ]
  omega

private theorem PS.sub {a b : (ℕ → ℕ) → ℕ} (ha : PS a) (hb : PS b) : PS fun e => a e - b e := by
  refine PS.comp2 (F := fun x y => x - y) ?_ ha hb
  have h : ∀ (x j : ℕ), (fun x => x - 1)^[j] x = x - j := by
    intro x j
    induction j with
    | zero => rfl
    | succ j ih => rw [iterate_succ_apply', ih]; omega
  refine (PS.iterate (H := fun x _ => x - 1) (PS.var 0) (PS.var 1) (PS.var 0).pred
    (VB.of (PS.var 0)) fun e j hj => ?_).congr fun e => h _ _
  rw [h]
  exact Nat.size_le_size (Nat.sub_le _ _)

private theorem PS.mul {a b : (ℕ → ℕ) → ℕ} (ha : PS a) (hb : PS b) : PS fun e => a e * b e := by
  refine PS.comp2 (F := fun x y => x * y) ?_ ha hb
  have h : ∀ (y j : ℕ), (fun x => x + y)^[j] 0 = j * y := by
    intro y j
    induction j with
    | zero => simp
    | succ j ih => rw [iterate_succ_apply', ih, Nat.succ_mul]
  refine (PS.iterate (H := fun x e => x + e 1) (PS.const 0) (PS.var 0)
    ((PS.var 0).add (PS.var 2)) ((VB.of (PS.var 0)).add (VB.of (PS.var 1)))
    fun e j hj => ?_).congr fun e => h _ _
  rw [h]
  have hm : (j * e 1).size ≤ j.size + (e 1).size := by
    rw [Nat.size_le, pow_add]; exact Nat.mul_lt_mul'' (lt_two_pow_size j) (lt_two_pow_size (e 1))
  exact hm.trans (Nat.add_le_add_right (Nat.size_le_size hj) _)

/-! ### Predicates -/

open Classical in
private noncomputable def ind (p : Prop) : ℕ := if p then 1 else 0

private theorem ind_t {p : Prop} (h : p) : ind p = 1 := by simp [ind, h]
private theorem ind_f {p : Prop} (h : ¬ p) : ind p = 0 := by simp [ind, h]
private theorem ind_le (p : Prop) : ind p ≤ 1 := by unfold ind; split_ifs <;> omega
private theorem ind_ne {p : Prop} : ind p ≠ 0 ↔ p := by unfold ind; split_ifs <;> simp_all

private def PP (p : (ℕ → ℕ) → Prop) : Prop := PS fun e => ind (p e)

section
variable {p q : (ℕ → ℕ) → Prop} {f g : (ℕ → ℕ) → ℕ}

private theorem PP.congr (hp : PP p) (h : ∀ e, p e ↔ q e) : PP q :=
  PS.congr hp fun e => by rw [propext (h e)]

private theorem PP.not (hp : PP p) : PP fun e => ¬ p e :=
  ((PS.const 1).sub hp).congr fun e => by by_cases h : p e <;> simp [ind, h]

private theorem PP.and (hp : PP p) (hq : PP q) : PP fun e => p e ∧ q e :=
  (PS.mul hp hq).congr fun e => by by_cases h : p e <;> by_cases h' : q e <;> simp [ind, h, h']

private theorem PP.or (hp : PP p) (hq : PP q) : PP fun e => p e ∨ q e :=
  (hp.not.and hq.not).not.congr fun e => by tauto

private theorem PP.imp (hp : PP p) (hq : PP q) : PP fun e => p e → q e :=
  (hp.not.or hq).congr fun e => by tauto

private theorem PP.iff (hp : PP p) (hq : PP q) : PP fun e => p e ↔ q e :=
  ((hp.imp hq).and (hq.imp hp)).congr fun e => by tauto

private theorem PP.nz (hf : PS f) : PP fun e => f e ≠ 0 :=
  ((PS.const 1).sub ((PS.const 1).sub hf)).congr fun e => by
    by_cases h : f e = 0
    · simp [ind, h]
    · simp only [ind, h, ne_eq, not_false_eq_true, ite_true]; omega

private theorem PP.lt (hf : PS f) (hg : PS g) : PP fun e => f e < g e :=
  (PP.nz (hg.sub hf)).congr fun e => by omega

private theorem PP.le (hf : PS f) (hg : PS g) : PP fun e => f e ≤ g e :=
  (PP.lt hf hg.succ).congr fun e => by omega

private theorem PP.eq (hf : PS f) (hg : PS g) : PP fun e => f e = g e :=
  ((PP.le hf hg).and (PP.le hg hf)).congr fun e => by omega

private theorem PS.ite [∀ e, Decidable (p e)] (hp : PP p) (hf : PS f) (hg : PS g) :
    PS fun e => if p e then f e else g e :=
  ((PS.mul hp hf).add (PS.mul hp.not hg)).congr fun e => by by_cases h : p e <;> simp [ind, h]
end

/-- **Bounded recursion**. -/
private theorem PS.recN {g c b : (ℕ → ℕ) → ℕ} {H : ℕ → ℕ → (ℕ → ℕ) → ℕ} (R : ℕ → (ℕ → ℕ) → ℕ)
    (hg : PS g)
    (hc : PS c) (hH : PS fun e => H (e 0) (e 1) (tl (tl e))) (hb : VB b)
    (h0 : ∀ e, R 0 e = g e) (h1 : ∀ e n, n < c e → R (n + 1) e = H n (R n e) e)
    (h : ∀ e, ∀ j ≤ c e, (R j e).size ≤ b e) : PS fun e => R (c e) e := by
  let st : (ℕ → ℕ) → ℕ → ℕ × ℕ := fun e j =>
    Nat.rec (g e, c e) (fun _ s => (H (c e - s.2) s.1 e, s.2 - 1)) j
  have hst : ∀ e, ∀ j ≤ c e, st e j = (R j e, c e - j) := by
    intro e j
    induction j with
    | zero => intro _; rw [h0]; rfl
    | succ j ih =>
      intro hj
      change (H (c e - (st e j).2) (st e j).1 e, (st e j).2 - 1) = _
      rw [ih (by omega), h1 e j (by omega)]
      simp only [Prod.mk.injEq]
      exact ⟨by rw [show c e - (c e - j) = j by omega], by omega⟩
  have hh : PS fun e => H (c (tl (tl e)) - e 1) (e 0) (tl (tl e)) :=
    hH.subst (a := fun i => match i with
      | 0 => fun e => c (tl (tl e)) - e 1 | 1 => fun e => e 0 | i + 2 => fun e => e (i + 2)) (by
      intro i
      rcases i with _ | _ | i
      · exact hc.dr.dr.sub (PS.var 1)
      · exact PS.var 0
      · exact PS.var (i + 2))
  refine PS.wh (h₁ := fun e => H (c (tl (tl e)) - e 1) (e 0) (tl (tl e))) (h₂ := fun e => e 1 - 1)
    hg hc hh (PS.var 1).pred (hb.add (VB.of hc)) st (fun e => rfl) (fun e j => rfl)
    (fun e => ⟨c e, by rw [hst e _ le_rfl]; simp, fun i hi => ?_, fun i hi => ?_, by
      rw [hst e _ le_rfl]⟩)
  · rw [hst e i hi.le]; simp only; omega
  · rw [hst e i hi]
    exact ⟨(h e i hi).trans (Nat.le_add_right _ _),
      (Nat.size_le_size (Nat.sub_le _ _)).trans (Nat.le_add_left _ _)⟩

private theorem size_ind_le (p : Prop) : (ind p).size ≤ 1 :=
  Nat.size_le.mpr (by have := ind_le p; omega)

private theorem PP.ex {b : (ℕ → ℕ) → ℕ} {q : ℕ → (ℕ → ℕ) → Prop} (hb : PS b)
    (hq : PP fun e => q (e 0) (tl e)) : PP fun e => ∃ x, x < b e ∧ q x e := by
  refine PS.recN (H := fun n r e => ind (r ≠ 0 ∨ q n e)) (fun n e => ind (∃ x, x < n ∧ q x e))
    (PS.const 0) hb ?_ (VB.const 1) (fun e => ind_f (by simp)) (fun e n _ => ?_)
    (fun e j _ => size_ind_le _)
  · exact PP.or (PP.nz (PS.var 1)) (PS.skip (F := fun x e => ind (q x e)) hq)
  · congr 1
    rw [ind_ne]
    apply propext
    constructor
    · rintro ⟨x, hx, h⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hx with h1 | rfl
      · exact Or.inl ⟨x, h1, h⟩
      · exact Or.inr h
    · rintro (⟨x, hx, h⟩ | h)
      · exact ⟨x, by omega, h⟩
      · exact ⟨n, by omega, h⟩

private theorem PP.all {b : (ℕ → ℕ) → ℕ} {q : ℕ → (ℕ → ℕ) → Prop} (hb : PS b)
    (hq : PP fun e => q (e 0) (tl e)) : PP fun e => ∀ x, x < b e → q x e :=
  (PP.ex (q := fun x e => ¬ q x e) hb hq.not).not.congr fun e =>
      by simp only [not_exists, not_and, not_not]

open Classical in
/-- a bounded function with a definable graph -/
private theorem PS.graph {f b : (ℕ → ℕ) → ℕ} (hb : PS b) (hf : PP fun e => f (tl e) = e 0)
    (h : ∀ e, f e ≤ b e) : PS f := by
  refine (PS.recN (b := fun e => (b e).size)
    (H := fun n r e => if f e = n then n else r) (fun n e => if f e < n then f e else 0)
    (PS.const 0) hb.succ ?_ (VB.of hb) (fun e => by simp) (fun e n _ => ?_)
    (fun e j _ => ?_)).congr fun e => by rw [ite_eq_left (Nat.lt_succ_of_le (h e))]
  · exact PS.ite (PS.skip (F := fun x e => ind (f e = x)) hf) (PS.var 0) (PS.var 1)
  · rcases lt_trichotomy (f e) n with h1 | h1 | h1
    · simp [h1, h1.ne, Nat.lt_succ_of_lt h1]
    · simp [h1]
    · simp [h1.ne', Nat.not_lt.mpr h1.le, Nat.not_lt.mpr h1]
  · refine Nat.size_le_size ?_
    split_ifs
    · exact h e
    · exact Nat.zero_le _

/-! ### Arithmetic -/

section
variable {a b c : (ℕ → ℕ) → ℕ}

private theorem PS.div (ha : PS a) (hb : PS b) : PS fun e => a e / b e := by
  refine PS.comp2 (F := fun x y => x / y) ?_ ha hb
  refine PS.graph (PS.var 0) (PP.congr (p := fun e => (e 2 = 0 ∧ e 0 = 0) ∨
    (e 2 ≠ 0 ∧ e 2 * e 0 ≤ e 1 ∧ e 1 < e 2 * (e 0 + 1))) ?_ fun e => ?_) fun e => Nat.div_le_self _
        _
  · exact ((PP.eq (PS.var 2) (PS.const 0)).and (PP.eq (PS.var 0) (PS.const 0))).or
      ((PP.nz (PS.var 2)).and ((PP.le ((PS.var 2).mul (PS.var 0)) (PS.var 1)).and
        (PP.lt (PS.var 1) ((PS.var 2).mul (PS.var 0).succ))))
  · change _ ↔ e 1 / e 2 = e 0
    rcases Nat.eq_zero_or_pos (e 2) with h | h
    · simp [h, eq_comm]
    · constructor
      · rintro (⟨h1, _⟩ | ⟨_, h1, h2⟩)
        · omega
        · exact Nat.div_eq_of_lt_le (by rwa [mul_comm]) (by rwa [mul_comm])
      · intro h1
        rw [← h1]
        exact Or.inr ⟨h.ne', Nat.mul_div_le _ _, Nat.lt_mul_div_succ _ h⟩

private theorem PS.mod (ha : PS a) (hb : PS b) : PS fun e => a e % b e :=
  (ha.sub (hb.mul (ha.div hb))).congr fun _ => (Nat.mod_eq_sub_mul_div).symm

private theorem iter_div (B x : ℕ) (j : ℕ) : (fun x => x / B)^[j] x = x / B ^ j := by
  induction j with
  | zero => simp
  | succ j ih => rw [iterate_succ_apply', ih, Nat.div_div_eq_div_mul, pow_succ]

/-- the `i`-th digit of `Y` in base `B` -/
private def dg (Y B i : ℕ) : ℕ := Y / B ^ i % B

private theorem PS.dg (ha : PS a) (hb : PS b) (hc : PS c) : PS fun e => LMu.dg (a e) (b e) (c e) :=
    by
  refine PS.comp3 (F := LMu.dg) ?_ ha hb hc
  refine ((PS.iterate (H := fun x e => x / e 1) (PS.var 0) (PS.var 2)
    ((PS.var 0).div (PS.var 2)) (VB.of (PS.var 0)) fun e j _ => ?_).congr
      fun e => iter_div _ _ _).mod (PS.var 1)
  rw [iter_div]
  exact Nat.size_le_size (Nat.div_le_self _ _)

private theorem PS.size (ha : PS a) : PS fun e => (a e).size := by
  refine PS.comp1 (F := Nat.size) ?_ ha
  have hs : PS fun e => e 0 / 2 ^ e 1 := by
    refine (PS.iterate (H := fun x e => x / 2) (PS.var 0) (PS.var 1)
      ((PS.var 0).div (PS.const 2)) (VB.of (PS.var 0)) fun e j _ => ?_).congr
        fun e => iter_div _ _ _
    rw [iter_div]
    exact Nat.size_le_size (Nat.div_le_self _ _)
  refine PS.graph (PS.var 0) (PP.congr (p := fun e => e 1 / 2 ^ e 0 = 0 ∧
    ∀ z, z < e 0 → ¬ e 1 / 2 ^ z = 0) ?_ fun e => ?_) fun e => ?_
  · have hs' := fun {a b : (ℕ → ℕ) → ℕ} => PS.comp2 (F := fun x y => x / 2 ^ y) (a := a) (b := b) hs
    exact (PP.eq (hs' (PS.var 1) (PS.var 0)) (PS.const 0)).and
      (PP.all (q := fun z e => ¬ e 1 / 2 ^ z = 0) (PS.var 0)
        (PP.eq (hs' (PS.var 2) (PS.var 0)) (PS.const 0)).not)
  · change _ ↔ (e 1).size = e 0
    have h : ∀ z, e 1 / 2 ^ z = 0 ↔ (e 1).size ≤ z := fun z => by
      rw [Nat.div_eq_zero_iff_lt (by positivity), Nat.size_le]
    simp only [h]
    constructor
    · rintro ⟨h1, h2⟩
      by_contra h3
      exact h2 (e 1).size (by omega) le_rfl
    · rintro h1
      exact ⟨h1.le, fun z hz => by omega⟩
  · exact Nat.size_le.mpr Nat.lt_two_pow_self

private theorem PS.powsz (ha : PS a) (hb : PS b) : PS fun e => a e ^ (b e).size := by
  refine PS.comp2 (F := fun x y => x ^ y.size) ?_ ha hb
  have h : ∀ (y j : ℕ), (fun x => x * y)^[j] 1 = y ^ j := by
    intro y j
    induction j with
    | zero => simp
    | succ j ih => rw [iterate_succ_apply', ih, pow_succ]
  refine (PS.iterate (H := fun x e => x * e 0) (PS.const 1) (PS.var 1).size
    ((PS.var 0).mul (PS.var 1)) (b := fun e => (e 0).size * (e 1).size + 1)
    (((VB.of (PS.var 0)).mul (VB.of (PS.var 1))).add (VB.const 1))
    fun e j hj => ?_).congr fun e => h _ _
  rw [h, Nat.size_le]
  calc e 0 ^ j ≤ (2 ^ (e 0).size) ^ j := Nat.pow_le_pow_left (lt_two_pow_size _).le j
    _ = 2 ^ ((e 0).size * j) := (pow_mul _ _ _).symm
    _ < 2 ^ ((e 0).size * (e 1).size + 1) :=
      Nat.pow_lt_pow_right (by norm_num) (by have := Nat.mul_le_mul_left (e 0).size hj; omega)

private theorem PS.pow2 (ha : PS a) (k : ℕ) : PS fun e => 2 ^ (a e).size ^ k := by
  induction k with
  | zero => exact PS.const 2
  | succ k ih => exact (ih.powsz ha).congr fun e => by rw [← pow_mul, pow_succ]
end

/-- automation for closure goals -/
local macro "pps" : tactic => `(tactic| repeat' first
  | assumption
  | exact PS.var _
  | exact PS.const _
  | refine PP.and ?_ ?_
  | refine PP.or ?_ ?_
  | refine PP.iff ?_ ?_
  | refine PP.not ?_
  | refine PP.ex ?_ ?_
  | refine PP.all ?_ ?_
  | refine PP.lt ?_ ?_
  | refine PP.le ?_ ?_
  | refine PP.eq ?_ ?_
  | refine PP.nz ?_
  | refine PP.imp ?_ ?_
  | refine PS.succ ?_
  | refine PS.add ?_ ?_
  | refine PS.sub ?_ ?_
  | refine PS.mul ?_ ?_
  | refine PS.div ?_ ?_
  | refine PS.mod ?_ ?_
  | refine PS.dg ?_ ?_ ?_
  | refine PS.powsz ?_ ?_
  | refine PS.size ?_
  | refine PS.ite ?_ ?_ ?_)

local syntax "ppw" "[" term,* "]" : tactic
local macro_rules
  | `(tactic| ppw [$ts,*]) => `(tactic| repeat' first
    | exact PS.var _
    | exact PS.const _
    | exact fun _ => PS.var _
    | (first $[| apply $ts]*)
    | refine PP.and ?_ ?_
    | refine PP.or ?_ ?_
    | refine PP.iff ?_ ?_
    | refine PP.not ?_
    | refine PP.ex ?_ ?_
    | refine PP.all ?_ ?_
    | refine PP.lt ?_ ?_
    | refine PP.le ?_ ?_
    | refine PP.eq ?_ ?_
    | refine PP.nz ?_
    | refine PP.imp ?_ ?_
    | refine PS.succ ?_
    | refine PS.add ?_ ?_
    | refine PS.sub ?_ ?_
    | refine PS.mul ?_ ?_
    | refine PS.div ?_ ?_
    | refine PS.mod ?_ ?_
    | refine PS.dg ?_ ?_ ?_
    | refine PS.powsz ?_ ?_
    | refine PS.size ?_
    | refine PS.ite ?_ ?_ ?_)

/-- calls with parameters read in an enlarged environment -/
private theorem PS.app {F : ℕ → (ℕ → ℕ) → ℕ} (hF : PS fun e => F (e 0) (tl e)) {a : (ℕ → ℕ) → ℕ}
    {c : (ℕ → ℕ) → ℕ → ℕ} (ha : PS a) (hc : ∀ i, PS fun e => c e i) : PS fun e => F (a e) (c e) :=
  hF.subst (a := fun i => match i with | 0 => a | i + 1 => fun e => c e i) (by
    intro i
    rcases i with _ | i
    · exact ha
    · exact hc i)

private theorem PS.app0 {F : (ℕ → ℕ) → ℕ} (hF : PS F) {c : (ℕ → ℕ) → ℕ → ℕ}
    (hc : ∀ i, PS fun e => c e i) : PS fun e => F (c e) := hF.subst (a := fun i e => c e i) hc

private theorem PS.app2 {F : ℕ → ℕ → (ℕ → ℕ) → ℕ} (hF : PS fun e => F (e 0) (e 1) (tl (tl e)))
    {a b : (ℕ → ℕ) → ℕ} {c : (ℕ → ℕ) → ℕ → ℕ} (ha : PS a) (hb : PS b)
    (hc : ∀ i, PS fun e => c e i) : PS fun e => F (a e) (b e) (c e) :=
  hF.subst (a := fun i => match i with | 0 => a | 1 => b | i + 2 => fun e => c e i) (by
    intro i
    rcases i with _ | _ | i
    · exact ha
    · exact hb
    · exact hc i)

/-! ### Depth-first evaluation of game trees -/

/-- `f` leads from `c` to `d` through points satisfying `W` -/
private def Rn {α : Type*} (f : α → α) (W : α → Prop) (c d : α) : Prop :=
  ∃ t, f^[t] c = d ∧ ∀ u < t, W (f^[u] c)

private theorem Rn.head {α : Type*} {f : α → α} {W : α → Prop} {c d : α} (h : W c)
    (h' : Rn f W (f c) d) : Rn f W c d := by
  obtain ⟨t, ht, hw⟩ := h'
  refine ⟨t + 1, by rwa [iterate_succ_apply], fun u hu => ?_⟩
  cases u with
  | zero => exact h
  | succ u => rw [iterate_succ_apply]; exact hw u (by omega)

private theorem Rn.refl {α : Type*} {f : α → α} {W : α → Prop} (c : α) : Rn f W c c :=
  ⟨0, rfl, fun u hu => absurd hu (Nat.not_lt_zero u)⟩

private theorem Rn.trans {α : Type*} {f : α → α} {W : α → Prop} {c d e : α} (h : Rn f W c d)
    (h' : Rn f W d e) : Rn f W c e := by
  obtain ⟨t, rfl, hw⟩ := h
  obtain ⟨t', rfl, hw'⟩ := h'
  refine ⟨t' + t, by rw [iterate_add_apply], fun u hu => ?_⟩
  rcases Nat.lt_or_ge u t with h | h
  · exact hw u h
  · obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le' h
    rw [iterate_add_apply]; exact hw' v (by omega)

section Dfs
variable (W K : ℕ) (ch : ℕ → ℕ → ℕ → ℕ) (par idx : ℕ → ℕ) (φ : ℕ → Prop)

/-- code of a search state: node, level, and phase (0: open, 1: false, 2: true) -/
private def pk (y j r : ℕ) : ℕ := (y * (K + 1) + j) * 3 + r

private structure NxtOp where
  nxt : (W K : ℕ) → (ℕ → ℕ → ℕ → ℕ) → (ℕ → ℕ) → (ℕ → ℕ) → (ℕ → Prop) → ℕ → ℕ

open Classical in
/-- one search step -/
private noncomputable def so : NxtOp where
  nxt W K ch par idx φ x :=
    let y := x / 3 / (K + 1)
    let j := x / 3 % (K + 1)
    if x % 3 = 0 then
      if j = 0 then (if φ y then pk K y 0 2 else pk K y 0 1)
      else pk K (ch (j - 1) y 0) (j - 1) 0
    else if x % 3 = 2 then pk K (par y) (j + 1) 1
    else if idx y + 1 < W then pk K (ch j (par y) (idx y + 1)) j 0
    else pk K (par y) (j + 1) 2

/-- the value of a node: `φ y` at leaf level `0`, and true at `j + 1` iff all children at level
`j` are false -/
private def Vl : ℕ → ℕ → Prop
  | 0, y => φ y
  | j + 1, y => ∀ m < W, ¬ Vl j (ch j y m)

/-- final states -/
private def Fin' (x : ℕ) : Prop := x / 3 % (K + 1) = K ∧ x % 3 ≠ 0

variable {K} in
private theorem pk_dec {y j r : ℕ} (hj : j ≤ K) (hr : r < 3) :
    pk K y j r % 3 = r ∧ pk K y j r / 3 % (K + 1) = j ∧ pk K y j r / 3 / (K + 1) = y := by
  have h1 : pk K y j r % 3 = r := by unfold pk; omega
  have h2 : pk K y j r / 3 = y * (K + 1) + j := by unfold pk; omega
  refine ⟨h1, ?_, ?_⟩
  · rw [h2, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  · rw [h2, Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]

variable {W K ch par idx φ}

open Classical in
private theorem dfs_run (hW : 0 < W) (hpar : ∀ j y m, m < W → par (ch j y m) = y)
    (hidx : ∀ j y m, m < W → idx (ch j y m) = m) (I : ℕ → ℕ → Prop) {D : ℕ}
    (hI : ∀ j y m, j < K → I (j + 1) y → m < W → I j (ch j y m))
    (hD : ∀ j y, I j y → y ≤ D) : ∀ j ≤ K, ∀ y, I j y →
      Rn (so.nxt W K ch par idx φ) (fun x => ¬ Fin' K x ∧ x ≤ pk K D K 2) (pk K y j 0)
        (pk K y j (if Vl W ch φ j y then 2 else 1)) := by
  have bd : ∀ j y r, j ≤ K → I j y → r < 3 → pk K y j r ≤ pk K D K 2 := by
    intro j y r hj hy hr
    have := Nat.mul_le_mul_right (K + 1) (hD j y hy)
    unfold pk; omega
  intro j
  induction j with
  | zero =>
    intro _ y hy
    obtain ⟨h1, h2, h3⟩ := pk_dec (K := K) (y := y) (j := 0) (r := 0) (by omega) (by omega)
    refine Rn.head ⟨fun h => h.2 h1, bd 0 y 0 (by omega) hy (by omega)⟩ ?_
    have : so.nxt W K ch par idx φ (pk K y 0 0) = pk K y 0 (if Vl W ch φ 0 y then 2 else 1) := by
      dsimp only [so]
      rw [ite_eq_left h1, ite_eq_left h2, h3]
      by_cases h : φ y
      · rw [ite_eq_left h, ite_eq_left (show Vl W ch φ 0 y from h)]
      · rw [ite_eq_right h, ite_eq_right (show ¬ Vl W ch φ 0 y from h)]
    rw [this]
    exact Rn.refl _
  | succ j ih =>
    intro hj y hy
    have key : ∀ d m, m + d + 1 = W → (∀ m' < m, ¬ Vl W ch φ j (ch j y m')) →
        Rn (so.nxt W K ch par idx φ) (fun x => ¬ Fin' K x ∧ x ≤ pk K D K 2) (pk K (ch j y m) j 0)
          (pk K y (j + 1) (if Vl W ch φ (j + 1) y then 2 else 1)) := by
      intro d
      induction d with
      | zero =>
        intro m hm hall
        have hmW : m < W := by omega
        have hc := hI j y m (by omega) hy hmW
        refine (ih (by omega) _ hc).trans ?_
        by_cases hv : Vl W ch φ j (ch j y m)
        · obtain ⟨h1, h2, h3⟩ := pk_dec (K := K) (y := ch j y m) (j := j) (r := 2) (by omega)
            (by omega)
          rw [ite_eq_left hv]
          refine Rn.head ⟨fun h => by have := h.1; omega, bd _ _ _ (by omega) hc (by omega)⟩ ?_
          have hV : ¬ Vl W ch φ (j + 1) y := fun h => h m hmW hv
          rw [ite_eq_right hV]
          have : so.nxt W K ch par idx φ (pk K (ch j y m) j 2) = pk K y (j + 1) 1 := by
            dsimp only [so]
            rw [ite_eq_right (by omega), ite_eq_left h1, h2, h3, hpar j y m hmW]
          rw [this]
          exact Rn.refl _
        · obtain ⟨h1, h2, h3⟩ := pk_dec (K := K) (y := ch j y m) (j := j) (r := 1) (by omega)
            (by omega)
          rw [ite_eq_right hv]
          refine Rn.head ⟨fun h => by have := h.1; omega, bd _ _ _ (by omega) hc (by omega)⟩ ?_
          have hV : Vl W ch φ (j + 1) y := fun m' hm' => by
            rcases Nat.lt_succ_iff_lt_or_eq.mp (show m' < m + 1 by omega) with h | rfl
            · exact hall m' h
            · exact hv
          rw [ite_eq_left hV]
          have : so.nxt W K ch par idx φ (pk K (ch j y m) j 1) = pk K y (j + 1) 2 := by
            dsimp only [so]
            rw [ite_eq_right (by omega), ite_eq_right (by omega), h2, h3, hpar j y m hmW,
              hidx j y m hmW, ite_eq_right (by omega)]
          rw [this]
          exact Rn.refl _
      | succ d ihd =>
        intro m hm hall
        have hmW : m < W := by omega
        have hc := hI j y m (by omega) hy hmW
        refine (ih (by omega) _ hc).trans ?_
        by_cases hv : Vl W ch φ j (ch j y m)
        · obtain ⟨h1, h2, h3⟩ := pk_dec (K := K) (y := ch j y m) (j := j) (r := 2) (by omega)
            (by omega)
          rw [ite_eq_left hv]
          refine Rn.head ⟨fun h => by have := h.1; omega, bd _ _ _ (by omega) hc (by omega)⟩ ?_
          have hV : ¬ Vl W ch φ (j + 1) y := fun h => h m hmW hv
          rw [ite_eq_right hV]
          have : so.nxt W K ch par idx φ (pk K (ch j y m) j 2) = pk K y (j + 1) 1 := by
            dsimp only [so]
            rw [ite_eq_right (by omega), ite_eq_left h1, h2, h3, hpar j y m hmW]
          rw [this]
          exact Rn.refl _
        · obtain ⟨h1, h2, h3⟩ := pk_dec (K := K) (y := ch j y m) (j := j) (r := 1) (by omega)
            (by omega)
          rw [ite_eq_right hv]
          refine Rn.head ⟨fun h => by have := h.1; omega, bd _ _ _ (by omega) hc (by omega)⟩ ?_
          have : so.nxt W K ch par idx φ (pk K (ch j y m) j 1) = pk K (ch j y (m + 1)) j 0 := by
            dsimp only [so]
            rw [ite_eq_right (by omega), ite_eq_right (by omega), h2, h3, hpar j y m hmW,
              hidx j y m hmW, ite_eq_left (by omega)]
          rw [this]
          refine ihd (m + 1) (by omega) fun m' hm' => ?_
          rcases Nat.lt_succ_iff_lt_or_eq.mp hm' with h | rfl
          · exact hall m' h
          · exact hv
    obtain ⟨h1, h2, h3⟩ := pk_dec (K := K) (y := y) (j := j + 1) (r := 0) hj (by omega)
    refine Rn.head ⟨fun h => h.2 h1, bd _ _ _ hj hy (by omega)⟩ ?_
    have : so.nxt W K ch par idx φ (pk K y (j + 1) 0) = pk K (ch j y 0) j 0 := by
      dsimp only [so]
      rw [ite_eq_left h1, ite_eq_right (by omega), h2, h3]; rfl
    rw [this]
    exact key (W - 1) 0 (by omega) (fun m' hm' => absurd hm' (Nat.not_lt_zero _))

end Dfs

private theorem PP.dfs {W K D root : (ℕ → ℕ) → ℕ} {ch : (ℕ → ℕ) → ℕ → ℕ → ℕ → ℕ}
    {par idx : (ℕ → ℕ) → ℕ → ℕ} {φ : (ℕ → ℕ) → ℕ → Prop} (hWp : PS W) (hKp : PS K) (hDp : PS D)
    (hrp : PS root) (hcp : PS fun e => ch (tl (tl (tl e))) (e 0) (e 1) (e 2))
    (hpp : PS fun e => par (tl e) (e 0)) (hip : PS fun e => idx (tl e) (e 0))
    (hφ : PP fun e => φ (tl e) (e 0)) (I : (ℕ → ℕ) → ℕ → ℕ → Prop) (hW : ∀ e, 0 < W e)
    (hpar : ∀ e j y m, m < W e → par e (ch e j y m) = y)
    (hidx : ∀ e j y m, m < W e → idx e (ch e j y m) = m)
    (hI : ∀ e j y m, j < K e → I e (j + 1) y → m < W e → I e j (ch e j y m))
    (hD : ∀ e j y, I e j y → y ≤ D e) (hr : ∀ e, I e (K e) (root e)) :
    PP fun e => Vl (W e) (ch e) (φ e) (K e) (root e) := by
  classical
  let N : (ℕ → ℕ) → ℕ → ℕ := fun e => so.nxt (W e) (K e) (ch e) (par e) (idx e) (φ e)
  have hc3 : ∀ {a b c : (ℕ → ℕ) → ℕ}, PS a → PS b → PS c →
      PS fun e => ch (tl e) (a e) (b e) (c e) := by
    intro a b c ha hb hc
    exact hcp.subst (a := fun i => match i with
      | 0 => a | 1 => b | 2 => c | i + 3 => fun e => e (i + 1)) (by
      intro i
      rcases i with _ | _ | _ | i
      · exact ha
      · exact hb
      · exact hc
      · exact PS.var (i + 1))
  have h1 : ∀ {a : (ℕ → ℕ) → ℕ} {F : (ℕ → ℕ) → ℕ → ℕ}, PS (fun e => F (tl e) (e 0)) → PS a →
      PS fun e => F (tl e) (a e) := by
    intro a F hF ha
    exact hF.subst (a := fun i => match i with | 0 => a | i + 1 => fun e => e (i + 1)) (by
      intro i
      rcases i with _ | i
      · exact ha
      · exact PS.var (i + 1))
  have hKt := hKp.dr
  have hWt := hWp.dr
  have hpk : ∀ {a b c : (ℕ → ℕ) → ℕ}, PS a → PS b → PS c →
      PS fun e => pk (K (tl e)) (a e) (b e) (c e) := by
    intro a b c ha hb hc
    unfold pk; pps
  have hN : PS fun e => N (tl e) (e 0) := by
    have hr0 : PS fun e => e 0 % 3 := by pps
    have hj0 : PS fun e => e 0 / 3 % (K (tl e) + 1) := by pps
    have hy0 : PS fun e => e 0 / 3 / (K (tl e) + 1) := by pps
    have hP := h1 (F := par) hpp hy0
    have hX := h1 (F := idx) hip hy0
    have hF : PP fun e => φ (tl e) (e 0 / 3 / (K (tl e) + 1)) :=
      h1 (F := fun e y => ind (φ e y)) hφ hy0
    refine PS.ite (PP.eq hr0 (PS.const 0)) (PS.ite (PP.eq hj0 (PS.const 0)) (PS.ite hF
      (hpk hy0 (PS.const 0) (PS.const 2)) (hpk hy0 (PS.const 0) (PS.const 1)))
      (hpk (hc3 hj0.pred hy0 (PS.const 0)) hj0.pred (PS.const 0)))
      (PS.ite (PP.eq hr0 (PS.const 2)) (hpk hP hj0.succ (PS.const 1)) (PS.ite (PP.lt hX.succ hWt)
      (hpk (hc3 hj0 hP hX.succ) hj0 (PS.const 0)) (hpk hP hj0.succ (PS.const 2)))) |>.congr
      fun e => ?_
    simp only [N, so]
  have hfl : PS fun e => ind (¬ Fin' (K (tl e)) (e 0)) := by
    change PP _
    unfold Fin'; pps
  have hrun := fun e => dfs_run (hW e) (hpar e) (hidx e) (I e) (hI e) (hD e) (φ := φ e) (K e)
    le_rfl _ (hr e)
  let x0 : (ℕ → ℕ) → ℕ := fun e => pk (K e) (root e) (K e) 0
  have hx0 : PS x0 := by unfold x0 pk; pps
  have hB : PS fun e => pk (K e) (D e) (K e) 2 := by unfold pk; pps
  have hf : PS fun e => pk (K e) (root e) (K e) (if Vl (W e) (ch e) (φ e) (K e) (root e)
      then 2 else 1) := by
    refine PS.wh (g₁ := x0) (g₂ := fun e => ind (¬ Fin' (K e) (x0 e)))
      (h₁ := fun e => N (tl (tl e)) (e 0)) (h₂ := fun e => ind (¬ Fin' (K (tl (tl e)))
        (N (tl (tl e)) (e 0)))) (b := fun e => (pk (K e) (D e) (K e) 2).size + 1) hx0
      (hfl.lt hx0) (PS.skip (F := fun x e => N e x) hN) ?_ ((VB.of hB).add (VB.const 1))
      (fun e j => ((N e)^[j] (x0 e), ind (¬ Fin' (K e) ((N e)^[j] (x0 e)))))
      (fun e => rfl) (fun e j => ?_) (fun e => ?_)
    · refine PS.skip (F := fun x e => ind (¬ Fin' (K e) (N e x))) ?_
      exact h1 (F := fun e y => ind (¬ Fin' (K e) y)) hfl hN
    · rw [iterate_succ_apply']; rfl
    · obtain ⟨t, ht, hw⟩ := hrun e
      refine ⟨t, ?_, fun i hi => ?_, fun i hi => ⟨?_, ?_⟩, ht.symm⟩
      · refine ind_f (not_not.mpr ?_)
        change Fin' _ ((so.nxt (W e) (K e) (ch e) (par e) (idx e) (φ e))^[t] _)
        rw [ht]
        have := pk_dec (K := K e) (y := root e) (j := K e)
          (r := if Vl (W e) (ch e) (φ e) (K e) (root e) then 2 else 1) le_rfl
          (by split_ifs <;> omega)
        exact ⟨this.2.1, by rw [this.1]; split_ifs <;> omega⟩
      · exact ind_ne.mpr (hw i hi).1
      · refine (Nat.size_le_size ?_).trans (Nat.le_succ _)
        rcases Nat.lt_or_eq_of_le hi with hi | rfl
        · exact (hw i hi).2
        · change (so.nxt (W e) (K e) (ch e) (par e) (idx e) (φ e))^[i] _ ≤ _
          rw [ht]
          have := Nat.mul_le_mul_right (K e + 1) (hD e _ _ (hr e))
          unfold pk
          split_ifs <;> omega
      · exact (size_ind_le _).trans (Nat.le_add_left _ _)
  refine (PP.eq (hf.mod (PS.const 3)) (PS.const 2)).congr fun e => ?_
  rw [(pk_dec (K := K e) (y := root e) (j := K e)
    (r := if Vl (W e) (ch e) (φ e) (K e) (root e) then 2 else 1) le_rfl
    (by split_ifs <;> omega)).1]
  split_ifs with h <;> simp [h]

/-! ### Savitch: reachability among exponentially many numbers -/

section Reach
variable (N : ℕ) (R : ℕ → ℕ → Prop)

/-- midpoint recursion -/
private def Mid : ℕ → ℕ → ℕ → Prop
  | 0, c, d => c = d ∨ R c d
  | j + 1, c, d => ∃ m < N, Mid j c m ∧ Mid j m d

variable {N R}

private theorem Mid.sound : ∀ {j c d : ℕ}, Mid N R j c d → Relation.ReflTransGen R c d := by
  intro j
  induction j with
  | zero =>
    rintro c d (rfl | h)
    · exact .refl
    · exact .single h
  | succ j ih =>
    rintro c d ⟨m, _, h1, h2⟩
    exact (ih h1).trans (ih h2)

private theorem Mid.complete (hR : ∀ x y, R x y → x < N ∧ y < N) : ∀ (j n : ℕ) {c d : ℕ}, c < N → d
    < N →
    n ≤ 2 ^ j → Relation.RelatesInSteps R c d n → Mid N R j c d := by
  intro j
  induction j with
  | zero =>
    intro n c d _ _ hn h
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by simpa using hn) with rfl | rfl
    · exact Or.inl h.zero
    · obtain ⟨t, ht, h1⟩ := h.succ
      obtain rfl := ht.zero
      exact Or.inr h1
  | succ j ih =>
    intro n c d hc hd hn h
    rw [pow_succ] at hn
    rcases Nat.le_total n (2 ^ j) with h1 | h1
    · exact ⟨d, hd, ih n hc hd h1 h, ih 0 hd hd (Nat.zero_le _) (.refl d)⟩
    · obtain ⟨z, p1, p2⟩ := Cslib.Complexity.Savitch.relatesInSteps_split h (2 ^ j) h1
      have hz : z < N := by
        have h2 : Relation.ReflTransGen R c z := p1.reflTransGen
        rcases Relation.ReflTransGen.cases_tail h2 with h3 | ⟨y, _, h3⟩
        · rw [h3]; exact hc
        · exact (hR _ _ h3).2
      exact ⟨z, hz, ih _ hc hz le_rfl p1, ih _ hz hd (by omega) p2⟩

private theorem mid_iff (hR : ∀ x y, R x y → x < N ∧ y < N) {c d : ℕ} (hc : c < N) (hd : d < N) :
    Mid N R N.size c d ↔ Relation.ReflTransGen R c d := by
  refine ⟨Mid.sound, fun h => ?_⟩
  obtain ⟨n, hn, hlt⟩ := h.relatesInSteps_lt_encard
  refine Mid.complete hR _ n hc hd ?_ hn
  have h1 : {z | Relation.ReflTransGen R c z} ⊆ (Finset.range N : Set ℕ) := by
    intro z hz
    rcases Relation.ReflTransGen.cases_tail hz with h3 | ⟨y, _, h3⟩
    · subst h3; simpa using hc
    · simpa using (hR _ _ h3).2
  have h2 := hlt.trans_le (Set.encard_le_encard h1)
  rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_range] at h2
  have h3 : n < N := by exact_mod_cast h2
  exact (h3.trans (lt_two_pow_size N)).le

/-- labels of the search tree: two end points and an index below the code of the parent -/
private def lb (N y c d m : ℕ) : ℕ := ((y * N + c) * N + d) * N + m

private theorem lb_dec {y c d m : ℕ} (hc : c < N) (hd : d < N) (hm : m < N) :
    lb N y c d m % N = m ∧ lb N y c d m / N % N = d ∧ lb N y c d m / N / N % N = c ∧
      lb N y c d m / N / N / N = y := by
  have key : ∀ a b : ℕ, b < N → (a * N + b) % N = b ∧ (a * N + b) / N = a := by
    intro a b hb
    rw [Nat.mul_comm a N]
    exact ⟨by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hb],
      by rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hb, add_zero]⟩
  unfold lb
  obtain ⟨h1, h2⟩ := key ((y * N + c) * N + d) m hm
  obtain ⟨h3, h4⟩ := key (y * N + c) d hd
  obtain ⟨h5, h6⟩ := key y c hc
  exact ⟨h1, by rw [h2, h3], by rw [h2, h4, h5], by rw [h2, h4, h6]⟩

private theorem lb_lt {y c d m B : ℕ} (hc : c < N) (hd : d < N) (hm : m < N) (hy : y < B) :
    lb N y c d m < B * N ^ 3 := by
  have h1 : y * N + c < B * N := by nlinarith [Nat.mul_le_mul_right N (Nat.succ_le_of_lt hy)]
  have h2 : (y * N + c) * N + d < B * N * N := by
    nlinarith [Nat.mul_le_mul_right N (Nat.succ_le_of_lt h1)]
  have h3 : ((y * N + c) * N + d) * N + m < B * N * N * N := by
    nlinarith [Nat.mul_le_mul_right N (Nat.succ_le_of_lt h2)]
  calc _ < B * N * N * N := h3
    _ = B * N ^ 3 := by ring

open Classical in
/-- children in the search tree for the midpoint recursion -/
private noncomputable def chS (N j y i : ℕ) : ℕ :=
  if j % 2 = 1 then lb N y (y / N / N % N) (y / N % N) i
  else if i = 0 then lb N y (y / N / N % N) (y % N) i else lb N y (y % N) (y / N % N) i

private theorem chS_dec (hN : 0 < N) {j y i : ℕ} (hi : i < N) :
    chS N j y i % N = i ∧ chS N j y i / N / N / N = y := by
  have h : ∀ x, x % N < N := fun x => Nat.mod_lt _ hN
  unfold chS
  split_ifs
  all_goals
    obtain ⟨h1, -, -, h4⟩ := lb_dec (y := y) (h _) (h _) hi
    exact ⟨h1, h4⟩

private theorem vl_mid (hN : 2 ≤ N) : ∀ j y,
    (Vl N (chS N) (fun y => ¬ (y / N / N % N = y / N % N ∨ R (y / N / N % N) (y / N % N)))
      (2 * j) y ↔ ¬ Mid N R j (y / N / N % N) (y / N % N)) ∧
    (Vl N (chS N) (fun y => ¬ (y / N / N % N = y / N % N ∨ R (y / N / N % N) (y / N % N)))
      (2 * j + 1) y ↔ Mid N R j (y / N / N % N) (y % N) ∧ Mid N R j (y % N) (y / N % N)) := by
  have hm : ∀ x, x % N < N := fun x => Nat.mod_lt _ (by omega)
  have step : ∀ j, (∀ y, Vl N (chS N) (fun y => ¬ (y / N / N % N = y / N % N ∨
      R (y / N / N % N) (y / N % N))) (2 * j) y ↔ ¬ Mid N R j (y / N / N % N) (y / N % N)) →
      ∀ y, Vl N (chS N) (fun y => ¬ (y / N / N % N = y / N % N ∨ R (y / N / N % N) (y / N % N)))
      (2 * j + 1) y ↔ Mid N R j (y / N / N % N) (y % N) ∧ Mid N R j (y % N) (y / N % N) := by
    intro j h y
    have h0 : ¬ (2 * j) % 2 = 1 := by omega
    have e : ∀ i, i < N → (¬ Vl N (chS N) (fun y => ¬ (y / N / N % N = y / N % N ∨
        R (y / N / N % N) (y / N % N))) (2 * j) (chS N (2 * j) y i) ↔
        if i = 0 then Mid N R j (y / N / N % N) (y % N) else Mid N R j (y % N) (y / N % N)) := by
      intro i hi
      rw [h, not_not]
      unfold chS
      rw [ite_eq_right h0]
      by_cases h1 : i = 0
      · obtain ⟨-, h2, h3, -⟩ := lb_dec (N := N) (y := y) (hm (y / N / N)) (hm y) hi
        rw [ite_eq_left h1, ite_eq_left h1, h2, h3]
      · obtain ⟨-, h2, h3, -⟩ := lb_dec (N := N) (y := y) (hm y) (hm (y / N)) hi
        rw [ite_eq_right h1, ite_eq_right h1, h2, h3]
    constructor
    · intro hv
      exact ⟨by simpa using (e 0 (by omega)).mp (hv 0 (by omega)),
        by simpa using (e 1 (by omega)).mp (hv 1 (by omega))⟩
    · rintro ⟨h1, h2⟩ i hi
      refine (e i hi).mpr ?_
      split_ifs
      · exact h1
      · exact h2
  intro j
  induction j with
  | zero => intro y; exact ⟨Iff.rfl, step 0 (fun y => Iff.rfl) y⟩
  | succ j ih =>
    have h2 : ∀ y, Vl N (chS N) (fun y => ¬ (y / N / N % N = y / N % N ∨
        R (y / N / N % N) (y / N % N))) (2 * (j + 1)) y ↔
        ¬ Mid N R (j + 1) (y / N / N % N) (y / N % N) := by
      intro y
      have h1 : (2 * j + 1) % 2 = 1 := by omega
      change (∀ i < N, ¬ Vl N (chS N) _ (2 * j + 1) (chS N (2 * j + 1) y i)) ↔ _
      simp only [Mid, not_exists, not_and]
      refine forall_congr' fun i => forall_congr' fun hi => ?_
      rw [(ih _).2]
      unfold chS
      rw [ite_eq_left h1]
      obtain ⟨h5, h6, h3, -⟩ := lb_dec (N := N) (y := y) (hm (y / N / N)) (hm (y / N)) hi
      rw [h5, h6, h3, not_and]
    intro y
    exact ⟨h2 y, step (j + 1) h2 y⟩

end Reach

private theorem PP.reach {R : (ℕ → ℕ) → ℕ → ℕ → Prop} {W a b : (ℕ → ℕ) → ℕ}
    (hR : PP fun e => R (tl (tl e)) (e 0) (e 1)) (hW : PS W) (ha : PS a) (hb : PS b) :
    PP fun e => a e < W e ∧ b e < W e ∧
      Relation.ReflTransGen (fun x y => x < W e ∧ y < W e ∧ R e x y) (a e) (b e) := by
  classical
  let N : (ℕ → ℕ) → ℕ := fun e => W e + 2
  have hN : PS N := by unfold N; pps
  have hNp : ∀ e, 0 < N e := fun e => Nat.succ_pos _
  have hNt := hN.dr
  have hWt := hW.dr
  have hNt3 := hN.dr.dr.dr
  have hRl : ∀ {a b : (ℕ → ℕ) → ℕ}, PS a → PS b → PP fun e => R (tl e) (a e) (b e) := by
    intro a b ha hb
    exact PS.subst (f := fun e => ind (R (tl (tl e)) (e 0) (e 1))) hR (a := fun i => match i with
      | 0 => a | 1 => b | i + 2 => fun e => e (i + 1)) (by
      intro i
      rcases i with _ | _ | i
      · exact ha
      · exact hb
      · exact PS.var (i + 1))
  have hlb : ∀ {n y c d m : (ℕ → ℕ) → ℕ}, PS n → PS y → PS c → PS d → PS m →
      PS fun e => lb (n e) (y e) (c e) (d e) (m e) := by
    intro n y c d m _ _ _ _ _
    unfold lb; pps
  let S : (ℕ → ℕ) → ℕ → ℕ → Prop := fun e x y => x < W e ∧ y < W e ∧ R e x y
  let c' : (ℕ → ℕ) → ℕ := fun e => e 0 / N (tl e) / N (tl e) % N (tl e)
  let d' : (ℕ → ℕ) → ℕ := fun e => e 0 / N (tl e) % N (tl e)
  have hc' : PS c' := by unfold c'; pps
  have hd' : PS d' := by unfold d'; pps
  have h3 : ∀ e x, x % N e < N e := fun e x => Nat.mod_lt _ (by simp only [N]; omega)
  have hD : PS fun e => ((N e ^ 3) ^ (N e).size) ^ 2 * N e ^ 3 := by
    have h1 : PS fun e => N e ^ 3 := ((hN.mul hN).mul hN).congr fun e => by ring
    have h2 := h1.powsz hN
    exact ((h2.mul h2).mul h1).congr fun e => by ring
  have hr : PS fun e => lb (N e) 0 (min (a e) (N e - 1)) (min (b e) (N e - 1)) 0 := by
    refine hlb hN (PS.const 0) ?_ ?_ (PS.const 0)
    · refine (PS.ite (PP.le ha hN.pred) ha hN.pred).congr fun e => ?_
      simp only [min_def]
    · refine (PS.ite (PP.le hb hN.pred) hb hN.pred).congr fun e => ?_
      simp only [min_def]
  have key := PP.dfs (W := N) (K := fun e => 2 * (N e).size)
    (D := fun e => ((N e ^ 3) ^ (N e).size) ^ 2 * N e ^ 3)
    (root := fun e => lb (N e) 0 (min (a e) (N e - 1)) (min (b e) (N e - 1)) 0)
    (ch := fun e => chS (N e)) (par := fun e y => y / N e / N e / N e) (idx := fun e y => y % N e)
    (φ := fun e y => ¬ (y / N e / N e % N e = y / N e % N e ∨
      S e (y / N e / N e % N e) (y / N e % N e))) hN (by pps) hD hr ?_ (by pps) (by pps) ?_
    (fun e j y => j ≤ 2 * (N e).size ∧ y < (N e ^ 3) ^ (2 * (N e).size - j) * N e ^ 3)
    (fun e => by simp only [N]; omega) (fun e j y m hm => (chS_dec (by omega) hm).2)
    (fun e j y m hm => (chS_dec (by omega) hm).1) ?_ ?_ ?_
  · refine ((PP.lt ha hW).and ((PP.lt hb hW).and key.not)).congr fun e => ?_
    refine and_congr_right fun h1 => and_congr_right fun h2 => ?_
    have e1 : min (a e) (N e - 1) = a e := min_eq_left (by simp only [N]; omega)
    have e2 : min (b e) (N e - 1) = b e := min_eq_left (by simp only [N]; omega)
    have h4 : a e < N e := by simp only [N]; omega
    have h5 : b e < N e := by simp only [N]; omega
    rw [(vl_mid (N := N e) (R := S e) (by simp only [N]; omega) _ _).1, not_not, e1, e2]
    obtain ⟨-, h6, h7, -⟩ := lb_dec (y := 0) h4 h5 (show 0 < N e by omega)
    rw [h6, h7]
    exact mid_iff (fun x y h => by have := h.1; have := h.2.1; simp only [N]; omega) h4 h5
  · unfold chS
    have hN3 : PS fun e => N (tl (tl (tl e))) := hNt3
    refine PS.ite (by pps) (hlb hN3 (PS.var 1) (by pps) (by pps) (PS.var 2)) (PS.ite (by pps)
      (hlb hN3 (PS.var 1) (by pps) (by pps) (PS.var 2))
      (hlb hN3 (PS.var 1) (by pps) (by pps) (PS.var 2)))
  · refine ((PP.eq hc' hd').or ((PP.lt hc' hWt).and ((PP.lt hd' hWt).and (hRl hc' hd')))).not
  · rintro e j y m hj ⟨_, hy⟩ hm
    refine ⟨hj.le, ?_⟩
    have h4 : (N e ^ 3) ^ (2 * (N e).size - j) * N e ^ 3 =
        ((N e ^ 3) ^ (2 * (N e).size - (j + 1)) * N e ^ 3) * N e ^ 3 := by
      rw [show 2 * (N e).size - j = 2 * (N e).size - (j + 1) + 1 by omega, pow_succ]
    rw [h4]
    unfold chS
    split_ifs
    all_goals exact lb_lt (h3 e _) (h3 e _) hm hy
  · rintro e j y ⟨_, hy⟩
    refine hy.le.trans (Nat.mul_le_mul_right _ ?_)
    rw [← pow_mul (N e ^ 3) (N e).size 2]
    exact Nat.pow_le_pow_right (Nat.pow_pos (hNp e)) (by omega)
  · intro e
    refine ⟨le_rfl, ?_⟩
    simp only [Nat.sub_self, pow_zero]
    have hp := hNp e
    exact lb_lt (by omega) (by omega) hp Nat.one_pos

section Logic
open Cslib.Modal.LinearMuCalculus

/-- Token-level syntax: tag of node `i`, and its argument (atom, binder, or second child). -/
private structure Syn where
  tg : ℕ → ℕ
  ar : ℕ → ℕ

/-- node `i` carries the formula `φ` whose enclosing binders are listed by `β`, up to `j`. -/
private def Str (S : Syn) : LinearMuFormula ℕ → ℕ → ℕ → (ℕ → ℕ) → Prop
  | .atom a, i, j, _ => S.tg i = 0 ∧ S.ar i = a ∧ j = i + 1
  | .natom a, i, j, _ => S.tg i = 1 ∧ S.ar i = a ∧ j = i + 1
  | .var n, i, j, β => S.tg i = 2 ∧ S.ar i = β n ∧ j = i + 1
  | .bot, i, j, _ => S.tg i = 3 ∧ j = i + 1
  | .top, i, j, _ => S.tg i = 4 ∧ j = i + 1
  | .and φ ψ, i, j, β => S.tg i = 5 ∧ Str S φ (i + 1) (S.ar i) β ∧ Str S ψ (S.ar i) j β
  | .or φ ψ, i, j, β => S.tg i = 6 ∧ Str S φ (i + 1) (S.ar i) β ∧ Str S ψ (S.ar i) j β
  | .next φ, i, j, β => S.tg i = 7 ∧ Str S φ (i + 1) j β
  | .mu φ, i, j, β => S.tg i = 8 ∧ Str S φ (i + 1) j (fun n => Nat.casesOn n i β)
  | .nu φ, i, j, β => S.tg i = 9 ∧ Str S φ (i + 1) j (fun n => Nat.casesOn n i β)

private theorem Str.lt {S : Syn} {φ : LinearMuFormula ℕ} : ∀ {i j : ℕ} {β : ℕ → ℕ},
    Str S φ i j β → i < j := by
  induction φ with
  | atom a | natom a | var n => intro i j β h; have := h.2.2; omega
  | bot | top => intro i j β h; have := h.2; omega
  | and φ ψ h1 h2 | or φ ψ h1 h2 =>
    intro i j β h; have := h1 h.2.1; have := h2 h.2.2; omega
  | next φ ih | mu φ ih | nu φ ih => intro i j β h; have := ih h.2; omega

/-- one step of the evaluation game, or-nodes resolved by `σ` (position, node). -/
private def Mv (S : Syn) (σ : ℕ → ℕ → Prop) (x y : ℕ × ℕ) : Prop :=
  (S.tg x.2 = 2 ∧ y = (x.1, S.ar x.2)) ∨
  (S.tg x.2 = 5 ∧ (y = (x.1, x.2 + 1) ∨ y = (x.1, S.ar x.2))) ∨
  (S.tg x.2 = 6 ∧ ((σ x.1 x.2 ∧ y = (x.1, x.2 + 1)) ∨ (¬ σ x.1 x.2 ∧ y = (x.1, S.ar x.2)))) ∨
  (S.tg x.2 = 7 ∧ y = (x.1 + 1, x.2 + 1)) ∨
  ((S.tg x.2 = 8 ∨ S.tg x.2 = 9) ∧ y = (x.1, x.2 + 1))

/-- nonempty paths, with the least node visited. -/
private inductive MP (S : Syn) (σ : ℕ → ℕ → Prop) : ℕ × ℕ → ℕ × ℕ → ℕ → Prop
  | single {x y} : Mv S σ x y → MP S σ x y (min x.2 y.2)
  | trans {x y z w w'} : MP S σ x y w → MP S σ y z w' → MP S σ x z (min w w')

/-- possibly empty paths whose nodes are all at least `b`. -/
private def RP (S : Syn) (σ : ℕ → ℕ → Prop) (b : ℕ) (x y : ℕ × ℕ) : Prop :=
  b ≤ x.2 ∧ (x = y ∨ ∃ w, b ≤ w ∧ MP S σ x y w)

/-- loops at the binder `b`. -/
private def LP (S : Syn) (σ : ℕ → ℕ → Prop) (b p' p : ℕ) : Prop := MP S σ (p, b) (p', b) b

variable {S : Syn} {σ : ℕ → ℕ → Prop}

private theorem MP.le_left {x y : ℕ × ℕ} {w : ℕ} (h : MP S σ x y w) : w ≤ x.2 := by
  induction h with
  | single _ => exact min_le_left _ _
  | trans _ _ h1 _ => exact (min_le_left _ _).trans h1

private theorem MP.le_right {x y : ℕ × ℕ} {w : ℕ} (h : MP S σ x y w) : w ≤ y.2 := by
  induction h with
  | single _ => exact min_le_right _ _
  | trans _ _ _ h1 => exact (min_le_right _ _).trans h1

private theorem RP.refl {b : ℕ} {x : ℕ × ℕ} (h : b ≤ x.2) : RP S σ b x x := ⟨h, Or.inl rfl⟩

private theorem RP.le_right {b : ℕ} {x y : ℕ × ℕ} (h : RP S σ b x y) : b ≤ y.2 := by
  obtain ⟨h1, rfl | ⟨w, h2, h3⟩⟩ := h
  · exact h1
  · exact h2.trans h3.le_right

private theorem RP.trans {b : ℕ} {x y z : ℕ × ℕ} (h : RP S σ b x y) (h' : RP S σ b y z) :
    RP S σ b x z := by
  refine ⟨h.1, ?_⟩
  obtain ⟨h1, rfl | ⟨w, h2, h3⟩⟩ := h
  · exact h'.2
  · obtain ⟨h1', rfl | ⟨w', h2', h3'⟩⟩ := h'
    · exact Or.inr ⟨w, h2, h3⟩
    · exact Or.inr ⟨_, le_min h2 h2', h3.trans h3'⟩

private theorem RP.mono {b b' : ℕ} {x y : ℕ × ℕ} (h : RP S σ b x y) (hb : b' ≤ b) : RP S σ b' x y :=
  ⟨hb.trans h.1, h.2.imp id fun ⟨w, h1, h2⟩ => ⟨w, hb.trans h1, h2⟩⟩

private theorem RP.single {b : ℕ} {x y : ℕ × ℕ} (h : Mv S σ x y) (hx : b ≤ x.2) (hy : b ≤ y.2) :
    RP S σ b x y := ⟨hx, Or.inr ⟨_, le_min hx hy, .single h⟩⟩

private theorem LP.of_RP {b p p' : ℕ} {y : ℕ × ℕ} (h : Mv S σ (p, b) y) (h' : RP S σ b y (p', b)) :
    LP S σ b p' p := by
  obtain ⟨h1, h2 | ⟨w, h2, h3⟩⟩ := h'
  · subst h2; simpa [LP] using MP.single h
  · have := (MP.single h).trans h3
    have e : min (min (p, b).2 y.2) w = b := by simp; omega
    rwa [e] at this

/-- **Soundness**: a live, well-founded system satisfies its formulas. -/
private theorem sound {val : ℕ → ℕ → Prop} {Lv : ℕ × ℕ → Prop}
    (hstep : ∀ x y, Lv x → Mv S σ x y → Lv y)
    (h0 : ∀ p i, Lv (p, i) → S.tg i = 0 → val p (S.ar i))
    (h1 : ∀ p i, Lv (p, i) → S.tg i = 1 → ¬ val p (S.ar i))
    (h3 : ∀ p i, Lv (p, i) → S.tg i ≠ 3)
    (hw : ∀ p b, Lv (p, b) → S.tg b = 8 → Acc (LP S σ b) p) :
    ∀ (φ : LinearMuFormula ℕ) (i j : ℕ) (β : ℕ → ℕ) (env : ℕ → ℕ → Prop) (p : ℕ),
      Str S φ i j β → Lv (p, i) →
      (∀ p' i' k, RP S σ i (p, i) (p', i') → S.tg i' = 2 → S.ar i' = β k → env k p') →
      sat val env φ p := by
  have live : ∀ x y w, MP S σ x y w → Lv x → Lv y := by
    intro x y w h
    induction h with
    | single h => exact fun hx => hstep _ _ hx h
    | trans _ _ h1 h2 => exact fun hx => h2 (h1 hx)
  have live' : ∀ b x y, RP S σ b x y → Lv x → Lv y := by
    rintro b x y ⟨_, rfl | ⟨w, _, h⟩⟩ hx
    · exact hx
    · exact live _ _ _ h hx
  intro φ
  induction φ with
  | atom a => rintro i j β env p ⟨h, rfl, -⟩ hl _; exact h0 p i hl h
  | natom a => rintro i j β env p ⟨h, rfl, -⟩ hl _; exact h1 p i hl h
  | var n => rintro i j β env p ⟨h, h', -⟩ hl he; exact he p i n (RP.refl le_rfl) h h'
  | bot => rintro i j β env p ⟨h, -⟩ hl _; exact absurd h (h3 p i hl)
  | top => intros; trivial
  | and φ ψ ih1 ih2 =>
    rintro i j β env p ⟨h, s1, s2⟩ hl he
    have m1 : Mv S σ (p, i) (p, i + 1) := Or.inr (Or.inl ⟨h, Or.inl rfl⟩)
    have m2 : Mv S σ (p, i) (p, S.ar i) := Or.inr (Or.inl ⟨h, Or.inr rfl⟩)
    have hlt := s1.lt
    exact ⟨ih1 _ _ β env p s1 (hstep _ _ hl m1) fun p' i' k hr => he p' i' k
        ((RP.single m1 le_rfl (by simp)).trans (hr.mono (by omega))),
      ih2 _ _ β env p s2 (hstep _ _ hl m2) fun p' i' k hr => he p' i' k
        ((RP.single m2 le_rfl (by simp; omega)).trans (hr.mono (by omega)))⟩
  | or φ ψ ih1 ih2 =>
    rintro i j β env p ⟨h, s1, s2⟩ hl he
    have hlt := s1.lt
    by_cases hs : σ p i
    · have m1 : Mv S σ (p, i) (p, i + 1) := Or.inr (Or.inr (Or.inl ⟨h, Or.inl ⟨hs, rfl⟩⟩))
      exact Or.inl (ih1 _ _ β env p s1 (hstep _ _ hl m1) fun p' i' k hr => he p' i' k
        ((RP.single m1 le_rfl (by simp)).trans (hr.mono (by omega))))
    · have m2 : Mv S σ (p, i) (p, S.ar i) := Or.inr (Or.inr (Or.inl ⟨h, Or.inr ⟨hs, rfl⟩⟩))
      exact Or.inr (ih2 _ _ β env p s2 (hstep _ _ hl m2) fun p' i' k hr => he p' i' k
        ((RP.single m2 le_rfl (by simp; omega)).trans (hr.mono (by omega))))
  | next φ ih =>
    rintro i j β env p ⟨h, s1⟩ hl he
    have m1 : Mv S σ (p, i) (p + 1, i + 1) := Or.inr (Or.inr (Or.inr (Or.inl ⟨h, rfl⟩)))
    exact ih _ _ β env (p + 1) s1 (hstep _ _ hl m1) fun p' i' k hr => he p' i' k
      ((RP.single m1 le_rfl (by simp)).trans (hr.mono (by omega)))
  | mu φ ih =>
    rintro i j β env p ⟨h, s1⟩ hl he T hT
    have hacc := hw p i hl h
    induction hacc with
    | intro p _ ihp =>
      apply hT
      have m1 : Mv S σ (p, i) (p, i + 1) :=
        Or.inr (Or.inr (Or.inr (Or.inr ⟨Or.inl h, rfl⟩)))
      refine ih _ _ _ _ p s1 (hstep _ _ hl m1) fun p' i' k hr ht hk => ?_
      have hr' := (RP.single m1 le_rfl (by simp)).trans (hr.mono (Nat.le_succ i))
      cases k with
      | succ k => exact he p' i' k hr' ht hk
      | zero =>
        have hk : S.ar i' = i := hk
        have m2 : Mv S σ (p', i') (p', i) := Or.inl ⟨ht, by rw [← hk]⟩
        have hloop : LP S σ i p' p := LP.of_RP m1
          ((hr.mono (Nat.le_succ i)).trans (RP.single m2 hr'.le_right le_rfl))
        refine ihp p' hloop (live' _ _ _ (hr'.trans (RP.single m2 hr'.le_right le_rfl)) hl) ?_
        exact fun p'' i'' k hr2 => he p'' i'' k
          ((hr'.trans (RP.single m2 hr'.le_right le_rfl)).trans hr2)
  | nu φ ih =>
    rintro i j β env p ⟨h, s1⟩ hl he
    refine ⟨fun q => RP S σ i (p, i) (q, i), fun q hq => ?_, RP.refl le_rfl⟩
    have m1 : Mv S σ (q, i) (q, i + 1) :=
      Or.inr (Or.inr (Or.inr (Or.inr ⟨Or.inr h, rfl⟩)))
    refine ih _ _ _ _ q s1 (hstep _ _ (live' _ _ _ hq hl) m1) fun p' i' k hr ht hk => ?_
    have hr' := hq.trans ((RP.single m1 le_rfl (by simp)).trans (hr.mono (Nat.le_succ i)))
    cases k with
    | succ k => exact he p' i' k hr' ht hk
    | zero =>
      have hk : S.ar i' = i := hk
      have m2 : Mv S σ (p', i') (p', i) := Or.inl ⟨ht, by rw [← hk]⟩
      exact hr'.trans (RP.single m2 hr'.le_right le_rfl)

private theorem MP.head {x y : ℕ × ℕ} {w : ℕ} (h : MP S σ x y w) : ∀ b ≤ w,
    ∃ z, Mv S σ x z ∧ RP S σ b z y := by
  induction h with
  | single h => exact fun b hb => ⟨_, h, RP.refl (hb.trans (min_le_right _ _))⟩
  | trans _ h2 ih1 _ =>
    intro b hb
    obtain ⟨z, h3, h4⟩ := ih1 b (hb.trans (min_le_left _ _))
    exact ⟨z, h3, h4.trans ⟨h4.le_right, Or.inr ⟨_, hb.trans (min_le_right _ _), h2⟩⟩⟩

private theorem RP.head {b : ℕ} {x y : ℕ × ℕ} (h : RP S σ b x y) :
    x = y ∨ ∃ z, Mv S σ x z ∧ RP S σ b z y := by
  obtain ⟨_, rfl | ⟨w, h2, h3⟩⟩ := h
  · exact Or.inl rfl
  · exact Or.inr (h3.head b h2)

/-- moves stay in the range of a subformula, or go to an enclosing binder. -/
private theorem Str.range {φ : LinearMuFormula ℕ} : ∀ {i j d : ℕ} {β : ℕ → ℕ}, Str S φ i j β →
    LinearMuFormula.ClosedAt d φ → ∀ x y, i ≤ x.2 → x.2 < j → Mv S σ x y →
      (i ≤ y.2 ∧ y.2 < j) ∨ (S.tg x.2 = 2 ∧ ∃ k < d, S.ar x.2 = β k ∧ y = (x.1, β k)) := by
  have leaf : ∀ {i j : ℕ} (x y : ℕ × ℕ), i ≤ x.2 → x.2 < j → j = i + 1 →
      (S.tg i = 0 ∨ S.tg i = 1 ∨ S.tg i = 3 ∨ S.tg i = 4) → Mv S σ x y → False := by
    intro i j x y h1 h2 h3 h4 h5
    have h : x.2 = i := by omega
    unfold Mv at h5
    rw [h] at h5
    omega
  induction φ with
  | atom a => intro i j d β h _ x y h1 h2 h3; exact (leaf x y h1 h2 h.2.2 (by simp [h.1]) h3).elim
  | natom a => intro i j d β h _ x y h1 h2 h3; exact (leaf x y h1 h2 h.2.2 (by simp [h.1]) h3).elim
  | bot => intro i j d β h _ x y h1 h2 h3; exact (leaf x y h1 h2 h.2 (by simp [h.1]) h3).elim
  | top => intro i j d β h _ x y h1 h2 h3; exact (leaf x y h1 h2 h.2 (by simp [h.1]) h3).elim
  | var n =>
    rintro i j d β ⟨h, h', rfl⟩ hc x y h1 h2 h3
    have hx : x.2 = i := by omega
    unfold Mv at h3
    rw [hx] at h3 ⊢
    refine Or.inr ⟨h, n, hc, h', ?_⟩
    rcases h3 with h3 | h3 | h3 | h3 | h3
    · rw [h3.2, h']
    all_goals omega
  | and φ ψ ih1 ih2 | or φ ψ ih1 ih2 =>
    rintro i j d β ⟨h, s1, s2⟩ hc x y h1 h2 h3
    have l1 := s1.lt
    have l2 := s2.lt
    rcases Nat.eq_or_lt_of_le h1 with hx | hx
    · left
      unfold Mv at h3
      rw [← hx] at h3
      rcases h3 with h3 | h3 | h3 | h3 | h3 <;> try omega
      rcases h3.2 with h3 | h3 <;> first
        | (rw [h3]; simp only; omega)
        | (rw [h3.2]; simp only; omega)
    · rcases lt_or_ge x.2 (S.ar i) with hm | hm
      · exact (ih1 s1 hc.1 x y hx hm h3).imp (fun h => by omega) id
      · exact (ih2 s2 hc.2 x y hm h2 h3).imp (fun h => by omega) id
  | next φ ih =>
    rintro i j d β ⟨h, s1⟩ hc x y h1 h2 h3
    have l1 := s1.lt
    rcases Nat.eq_or_lt_of_le h1 with hx | hx
    · left
      unfold Mv at h3
      rw [← hx] at h3
      rcases h3 with h3 | h3 | h3 | h3 | h3 <;> try omega
      rw [h3.2]; simp only; omega
    · exact (ih s1 hc x y hx h2 h3).imp (fun h => by omega) id
  | mu φ ih | nu φ ih =>
    rintro i j d β ⟨h, s1⟩ hc x y h1 h2 h3
    have l1 := s1.lt
    rcases Nat.eq_or_lt_of_le h1 with hx | hx
    · left
      unfold Mv at h3
      rw [← hx] at h3
      rcases h3 with h3 | h3 | h3 | h3 | h3 <;> try omega
      rw [h3.2]; simp only; omega
    · rcases ih s1 hc x y hx h2 h3 with h4 | ⟨h4, k, h5, h6, h7⟩
      · left; omega
      · cases k with
        | zero => left; rw [h7]; exact ⟨le_rfl, by have := s1.lt; exact Nat.lt_of_succ_lt this⟩
        | succ k => exact Or.inr ⟨h4, k, by omega, h6, h7⟩

private theorem MP.transfer {σ' : ℕ → ℕ → Prop} {b : ℕ} {R : ℕ × ℕ → Prop}
    (hR : ∀ x y, R x → Mv S σ x y → b ≤ y.2 → R y ∧ Mv S σ' x y) {x y : ℕ × ℕ} {w : ℕ}
    (h : MP S σ x y w) (hx : R x) (hb : b ≤ w) : R y ∧ MP S σ' x y w := by
  induction h with
  | single h =>
    have := hR _ _ hx h (hb.trans (min_le_right _ _))
    exact ⟨this.1, .single this.2⟩
  | trans _ _ ih1 ih2 =>
    have h1 := ih1 hx (hb.trans (min_le_left _ _))
    have h2 := ih2 h1.1 (hb.trans (min_le_right _ _))
    exact ⟨h2.1, h1.2.trans h2.2⟩

private theorem RP.transfer {σ' : ℕ → ℕ → Prop} {b : ℕ} {R : ℕ × ℕ → Prop}
    (hR : ∀ x y, R x → Mv S σ x y → b ≤ y.2 → R y ∧ Mv S σ' x y) {x y : ℕ × ℕ}
    (h : RP S σ b x y) (hx : R x) : R y ∧ RP S σ' b x y := by
  obtain ⟨h1, rfl | ⟨w, h2, h3⟩⟩ := h
  · exact ⟨hx, RP.refl h1⟩
  · have := h3.transfer hR hx h2
    exact ⟨this.1, h1, Or.inr ⟨w, h2, this.2⟩⟩

/-- local correctness at a node -/
private def Ok (S : Syn) (σ : ℕ → ℕ → Prop) (val : ℕ → ℕ → Prop) (env : ℕ → ℕ → Prop) (β : ℕ → ℕ)
    (d : ℕ) (y : ℕ × ℕ) : Prop :=
  (S.tg y.2 = 0 → val y.1 (S.ar y.2)) ∧ (S.tg y.2 = 1 → ¬ val y.1 (S.ar y.2)) ∧ S.tg y.2 ≠ 3 ∧
  (S.tg y.2 = 2 → ∀ k < d, S.ar y.2 = β k → env k y.1) ∧
  (S.tg y.2 = 8 → Acc (LP S σ y.2) y.1)

private def Gd (S : Syn) (σ : ℕ → ℕ → Prop) (val : ℕ → ℕ → Prop) (env : ℕ → ℕ → Prop) (β : ℕ → ℕ)
    (d b : ℕ) (x : ℕ × ℕ) : Prop :=
  ∀ y, RP S σ b x y → Ok S σ val env β d y

private theorem Mv.congr {σ' : ℕ → ℕ → Prop} {x y : ℕ × ℕ} (h : Mv S σ x y)
    (he : σ x.1 x.2 ↔ σ' x.1 x.2) : Mv S σ' x y := by
  unfold Mv at h ⊢
  rwa [← he]

/-- transfer of goodness from the strategy of a subformula to a strategy extending it. -/
private theorem Gd.transfer {φ : LinearMuFormula ℕ} {i j d b : ℕ} {β : ℕ → ℕ}
    {val env : ℕ → ℕ → Prop}
    {σ' : ℕ → ℕ → Prop} (hs : Str S φ i j β) (hc : LinearMuFormula.ClosedAt d φ)
    (hβ : ∀ k < d, β k < b) (hb : b ≤ i) (he : ∀ p q, i ≤ q → q < j → (σ' p q ↔ σ p q))
    {x : ℕ × ℕ} (hx : i ≤ x.2) (hxj : x.2 < j) (h : Gd S σ val env β d i x) :
    Gd S σ' val env β d b x := by
  have hR : ∀ x y, (i ≤ x.2 ∧ x.2 < j) → Mv S σ' x y → b ≤ y.2 →
      (i ≤ y.2 ∧ y.2 < j) ∧ Mv S σ x y := by
    intro x y hx hm hy
    refine ⟨?_, hm.congr (he _ _ hx.1 hx.2)⟩
    rcases hs.range hc x y hx.1 hx.2 hm with h | ⟨_, k, hk, _, rfl⟩
    · exact h
    · exact absurd (hβ k hk) (by simpa using hy)
  intro y hy
  obtain ⟨h1, h2⟩ := hy.transfer hR ⟨hx, hxj⟩
  have h3 : RP S σ i x y := by
    refine ⟨hx, ?_⟩
    obtain ⟨_, rfl | ⟨w, hw, hp⟩⟩ := hy
    · exact Or.inl rfl
    · right
      -- every node of the path lies in the range, hence so does its minimum
      have key : ∀ x y w, MP S σ' x y w → (i ≤ x.2 ∧ x.2 < j) → b ≤ w →
          (i ≤ y.2 ∧ y.2 < j) ∧ i ≤ w := by
        intro x y w h
        induction h with
        | single h =>
          intro hx hb
          have := (hR _ _ hx h (hb.trans (min_le_right _ _))).1
          exact ⟨this, le_min hx.1 this.1⟩
        | trans _ _ ih1 ih2 =>
          intro hx hb
          have h1 := ih1 hx (hb.trans (min_le_left _ _))
          have h2 := ih2 h1.1 (hb.trans (min_le_right _ _))
          exact ⟨h2.1, le_min h1.2 h2.2⟩
      exact ⟨w, (key _ _ _ hp ⟨hx, hxj⟩ hw).2, (hp.transfer hR ⟨hx, hxj⟩ hw).2⟩
  obtain ⟨o1, o2, o3, o4, o5⟩ := h y h3
  refine ⟨o1, o2, o3, o4, fun ht => ?_⟩
  refine Subrelation.accessible (r := LP S σ y.2) ?_ (o5 ht)
  intro p' p hl
  exact (MP.transfer (b := y.2) (R := fun x => i ≤ x.2 ∧ x.2 < j)
    (fun x z hx hm hz => hR x z hx hm (hb.trans (h1.1.trans hz))) hl h1 le_rfl).2

private theorem RP.inv {b : ℕ} {R : ℕ × ℕ → Prop}
    (hR : ∀ x y, R x → Mv S σ x y → b ≤ y.2 → R y) {x y : ℕ × ℕ}
    (h : RP S σ b x y) (hx : R x) : R y :=
  (h.transfer (σ' := σ) (fun x y h1 h2 h3 => ⟨hR x y h1 h2 h3, h2⟩) hx).1

private theorem approx_step {f : (ℕ → Prop) →o (ℕ → Prop)} {a : Ordinal.{0}} {m : ℕ}
    (h : OrdinalApprox.lfpApprox f ⊥ a m) :
    ∃ c < a, f (OrdinalApprox.lfpApprox f ⊥ c) m := by
  rw [OrdinalApprox.lfpApprox.eq_def] at h
  simpa using h

private theorem approx_lfp {f : (ℕ → Prop) →o (ℕ → Prop)} {m : ℕ} (h : f.lfp m) :
    ∃ a : Ordinal.{0}, f (OrdinalApprox.lfpApprox f ⊥ a) m := by
  obtain ⟨a, ha⟩ := OrdinalApprox.lfp_mem_range_lfpApprox f
  refine ⟨a, ?_⟩
  rw [ha, f.map_lfp]
  exact h

private theorem approx_le {f : (ℕ → Prop) →o (ℕ → Prop)} (a : Ordinal.{0}) :
    OrdinalApprox.lfpApprox f ⊥ a ≤ f.lfp :=
  OrdinalApprox.lfpApprox_le_of_mem_fixedPoints f (x := ⊥) f.map_lfp bot_le a

/-- the uniform strategy statement for one formula -/
private def Unif (S : Syn) (val : ℕ → ℕ → Prop) (φ : LinearMuFormula ℕ) (i d : ℕ) (β : ℕ → ℕ) : Prop
    :=
  ∀ (A : Type 1) [LinearOrder A] [WellFoundedLT A] (env : A → ℕ → ℕ → Prop),
    (∀ a b, a ≤ b → ∀ k, env a k ≤ env b k) →
    ∃ σ : ℕ → ℕ → Prop, ∀ a p, sat val (env a) φ p → Gd S σ val (env a) β d i (p, i)

private theorem cons_lt {β : ℕ → ℕ} {d i : ℕ} (hβ : ∀ k < d, β k < i) :
    ∀ k < d + 1, (fun n => Nat.casesOn n i β : ℕ → ℕ) k < i + 1 := by
  intro k hk
  cases k with
  | zero => exact Nat.lt_succ_self i
  | succ k => exact (hβ k (by omega)).trans (Nat.lt_succ_self i)

private theorem cons_inj {β : ℕ → ℕ} {d i : ℕ} (hβ : ∀ k < d, β k < i)
    (hi : ∀ k < d, ∀ l < d, β k = β l → k = l) :
    ∀ k < d + 1, ∀ l < d + 1, (fun n => Nat.casesOn n i β : ℕ → ℕ) k =
      (fun n => Nat.casesOn n i β : ℕ → ℕ) l → k = l := by
  intro k hk l hl h
  cases k with
  | zero =>
    cases l with
    | zero => rfl
    | succ l => exact absurd h (Nat.ne_of_gt (hβ l (by omega)))
  | succ k =>
    cases l with
    | zero => exact absurd h (Nat.ne_of_lt (hβ k (by omega)))
    | succ l => rw [hi k (by omega) l (by omega) h]

private theorem unif_nu {val : ℕ → ℕ → Prop} {φ : LinearMuFormula ℕ} {i j d : ℕ} {β : ℕ → ℕ}
    (h : S.tg i = 9) (s1 : Str S φ (i + 1) j (fun n => Nat.casesOn n i β))
    (hc : LinearMuFormula.ClosedAt (d + 1) φ) (hβ : ∀ k < d, β k < i)
    (ih : Unif S val φ (i + 1) (d + 1) (fun n => Nat.casesOn n i β)) :
    Unif S val (.nu φ) i d β := by
  intro A _ _ env hm
  let env' : A → ℕ → ℕ → Prop := fun a => extendEnv (env a) (sat val (env a) (.nu φ))
  have hm' : ∀ a b, a ≤ b → ∀ k, env' a k ≤ env' b k := by
    intro a b hab k
    cases k with
    | zero => exact sat_mono_env val (.nu φ) (hm a b hab)
    | succ k => exact hm a b hab k
  obtain ⟨σ, hσ⟩ := ih A env' hm'
  have l1 := s1.lt
  refine ⟨σ, fun a p hp y hy => ?_⟩
  let R : ℕ × ℕ → Prop := fun y => (y.2 = i ∧ sat val (env a) (.nu φ) y.1) ∨
    ((i + 1 ≤ y.2 ∧ y.2 < j) ∧ ∃ q, sat val (env' a) φ q ∧ RP S σ (i + 1) (q, i + 1) y)
  have hR : ∀ x y, R x → Mv S σ x y → i ≤ y.2 → R y := by
    rintro ⟨q, u⟩ y (⟨hu, hq⟩ | ⟨hr, q', hq', hq⟩) hv hy
    · obtain rfl : i = u := hu.symm
      right
      have : y = (q, i + 1) := by
        unfold Mv at hv; simp only at hv
        rcases hv with hv | hv | hv | hv | hv <;> first | omega | exact hv.2
      subst this
      exact ⟨⟨le_rfl, l1⟩, q, nu_post_fixed val (env a) φ q hq, RP.refl le_rfl⟩
    · rcases s1.range hc _ y hr.1 hr.2 hv with h4 | ⟨h4, k, hk, h5, h6⟩
      · exact Or.inr ⟨h4, q', hq', hq.trans (RP.single hv hr.1 h4.1)⟩
      · cases k with
        | zero =>
          left
          rw [h6]
          exact ⟨rfl, (hσ a q' hq' _ hq).2.2.2.1 h4 0 (Nat.succ_pos d) h5⟩
        | succ k =>
          exact absurd (hβ k (by omega)) (by rw [h6] at hy; simpa using hy)
  rcases hy.inv hR (Or.inl ⟨rfl, hp⟩) with ⟨h1, _⟩ | ⟨h1, q, hq, h2⟩
  · unfold Ok; rw [h1, h]; simp
  · obtain ⟨o1, o2, o3, o4, o5⟩ := hσ a q hq y h2
    exact ⟨o1, o2, o3, fun ht k hk he => o4 ht (k + 1) (by omega) he, o5⟩

private theorem unif_mu {val : ℕ → ℕ → Prop} {φ : LinearMuFormula ℕ} {i j d : ℕ} {β : ℕ → ℕ}
    (h : S.tg i = 8) (s1 : Str S φ (i + 1) j (fun n => Nat.casesOn n i β))
    (hc : LinearMuFormula.ClosedAt (d + 1) φ) (hβ : ∀ k < d, β k < i)
    (ih : Unif S val φ (i + 1) (d + 1) (fun n => Nat.casesOn n i β)) :
    Unif S val (.mu φ) i d β := by
  intro A _ _ env hm
  let ap : A → Ordinal.{0} → ℕ → Prop := fun a o => OrdinalApprox.lfpApprox (muOp val (env a) φ) ⊥ o
  let T : A → ℕ → Prop := fun a => sat val (env a) (.mu φ)
  have hT : ∀ a b, a ≤ b → T a ≤ T b := fun a b hab => sat_mono_env val (.mu φ) (hm a b hab)
  have hap : ∀ a o, ap a o ≤ T a := fun a o => by
    change _ ≤ sat val (env a) (.mu φ)
    rw [sat_mu_eq_lfp]; exact approx_le o
  let env' : A ×ₗ Ordinal.{0} → ℕ → ℕ → Prop := fun c =>
    extendEnv (env (ofLex c).1) (fun q => ap (ofLex c).1 (ofLex c).2 q ∨ ∃ a < (ofLex c).1, T a q)
  have hm' : ∀ a b, a ≤ b → ∀ k, env' a k ≤ env' b k := by
    intro a b hab k
    have h1 := (Prod.Lex.le_iff (x := a) (y := b)).mp hab
    cases k with
    | zero =>
      rintro q (hq | ⟨a', ha', hq⟩)
      · rcases h1 with h1 | ⟨h1, h2⟩
        · exact Or.inr ⟨_, h1, hap _ _ q hq⟩
        · left
          rw [← h1]
          exact OrdinalApprox.lfpApprox_mono_right (muOp val (env (ofLex a).1) φ) h2 q hq
      · rcases h1 with h1 | ⟨h1, h2⟩
        · exact Or.inr ⟨a', ha'.trans h1, hq⟩
        · exact Or.inr ⟨a', h1 ▸ ha', hq⟩
    | succ k =>
      rcases h1 with h1 | ⟨h1, h2⟩
      · exact hm _ _ h1.le k
      · exact hm _ _ h1.le k
  obtain ⟨σ, hσ⟩ := ih (A ×ₗ Ordinal.{0}) env' hm'
  have l1 := s1.lt
  -- every point of the least fixed point has a stage
  have stage : ∀ a q, T a q → ∃ o, sat val (env' (toLex (a, o))) φ q := by
    intro a q hq
    change sat val (env a) (.mu φ) q at hq
    rw [sat_mu_eq_lfp] at hq
    obtain ⟨o, ho⟩ := approx_lfp hq
    exact ⟨o, sat_mono_extend val (fun q hq => Or.inl hq) φ q ho⟩
  have down : ∀ c q, env' c 0 q → ∃ c' < c, sat val (env' c') φ q := by
    rintro c q (hq | ⟨a, ha, hq⟩)
    · obtain ⟨o, ho, hq⟩ := approx_step hq
      refine ⟨toLex ((ofLex c).1, o), Prod.Lex.lt_iff.mpr (Or.inr ⟨rfl, ho⟩), ?_⟩
      exact sat_mono_extend val (fun q hq => Or.inl hq) φ q hq
    · obtain ⟨o, ho⟩ := stage a q hq
      exact ⟨toLex (a, o), Prod.Lex.lt_iff.mpr (Or.inl ha), ho⟩
  have mv_i : ∀ q y, Mv S σ (q, i) y → y = (q, i + 1) := by
    intro q y hv
    unfold Mv at hv; simp only at hv
    rcases hv with hv | hv | hv | hv | hv <;> first | omega | exact hv.2
  have acc : ∀ c q, sat val (env' c) φ q → Acc (LP S σ i) q := by
    intro c
    induction c using WellFoundedLT.induction with
    | ind c ihc =>
      intro q hq
      constructor
      intro q' hl
      let R : ℕ × ℕ → Prop := fun y => ((i + 1 ≤ y.2 ∧ y.2 < j) ∧ RP S σ (i + 1) (q, i + 1) y) ∨
        ∃ q1, Acc (LP S σ i) q1 ∧ RP S σ i (q1, i) y
      have hR : ∀ x y, R x → Mv S σ x y → i ≤ y.2 → R y := by
        rintro x y (⟨hr, hq1⟩ | ⟨q1, hq1, hr⟩) hv hy
        · rcases s1.range hc _ y hr.1 hr.2 hv with h4 | ⟨h4, k, hk, h5, h6⟩
          · exact Or.inl ⟨h4, hq1.trans (RP.single hv hr.1 h4.1)⟩
          · cases k with
            | zero =>
              right
              obtain ⟨c', hc', h7⟩ := down c _ ((hσ c q hq _ hq1).2.2.2.1 h4 0 (Nat.succ_pos d) h5)
              exact ⟨x.1, ihc c' hc' _ h7, by rw [h6]; exact RP.refl le_rfl⟩
            | succ k => exact absurd (hβ k (by omega)) (by rw [h6] at hy; simpa using hy)
        · exact Or.inr ⟨q1, hq1, hr.trans (RP.single hv hr.le_right hy)⟩
      obtain ⟨z, hz, hz'⟩ := MP.head hl i le_rfl
      rw [mv_i _ _ hz] at hz'
      rcases hz'.inv hR (Or.inl ⟨⟨le_rfl, l1⟩, RP.refl le_rfl⟩) with ⟨h1, _⟩ | ⟨q1, h1, _, h2⟩
      · simp only at h1; omega
      · rcases h2 with h2 | ⟨w, hw, h2⟩
        · have h3 : q1 = q' := (Prod.ext_iff.mp h2).1
          exact h3 ▸ h1
        · obtain rfl : w = i := le_antisymm h2.le_right hw
          exact h1.inv h2
  refine ⟨σ, fun a p hp y hy => ?_⟩
  let R : ℕ × ℕ → Prop := fun y => (y.2 = i ∧ T a y.1) ∨
    ((i + 1 ≤ y.2 ∧ y.2 < j) ∧ ∃ q c, (ofLex c).1 ≤ a ∧ sat val (env' c) φ q ∧
      RP S σ (i + 1) (q, i + 1) y)
  have hR : ∀ x y, R x → Mv S σ x y → i ≤ y.2 → R y := by
    rintro ⟨q, u⟩ y (⟨hu, hq⟩ | ⟨hr, q', c, hca, hq', hq⟩) hv hy
    · obtain rfl : i = u := hu.symm
      right
      obtain rfl := mv_i _ _ hv
      obtain ⟨o, ho⟩ := stage a q hq
      exact ⟨⟨le_rfl, l1⟩, q, toLex (a, o), le_rfl, ho, RP.refl le_rfl⟩
    · rcases s1.range hc _ y hr.1 hr.2 hv with h4 | ⟨h4, k, hk, h5, h6⟩
      · exact Or.inr ⟨h4, q', c, hca, hq', hq.trans (RP.single hv hr.1 h4.1)⟩
      · cases k with
        | zero =>
          left
          rw [h6]
          refine ⟨rfl, ?_⟩
          rcases (hσ c q' hq' _ hq).2.2.2.1 h4 0 (Nat.succ_pos d) h5 with h7 | ⟨a', ha', h7⟩
          · exact hT _ _ hca _ (hap _ _ _ h7)
          · exact hT _ _ (ha'.le.trans hca) _ h7
        | succ k =>
          exact absurd (hβ k (by omega)) (by rw [h6] at hy; simpa using hy)
  rcases hy.inv hR (Or.inl ⟨rfl, hp⟩) with ⟨h1, h2⟩ | ⟨h1, q, c, hca, hq, h2⟩
  · obtain ⟨o, ho⟩ := stage a _ h2
    unfold Ok; rw [h1, h]
    exact ⟨by simp, by simp, by simp, by simp, fun _ => acc _ _ ho⟩
  · obtain ⟨o1, o2, o3, o4, o5⟩ := hσ c q hq y h2
    exact ⟨o1, o2, o3, fun ht k hk he => hm _ _ hca k _ (o4 ht (k + 1) (by omega) he), o5⟩

/-- **Completeness**: a uniform positional strategy winning from every position of truth. -/
private theorem complete {val : ℕ → ℕ → Prop} :
    ∀ (φ : LinearMuFormula ℕ) (i j d : ℕ) (β : ℕ → ℕ),
      Str S φ i j β → LinearMuFormula.ClosedAt d φ → (∀ k < d, β k < i) →
      (∀ k < d, ∀ l < d, β k = β l → k = l) → Unif S val φ i d β := by
  classical
  have leaf : ∀ {i j d : ℕ} {β : ℕ → ℕ} {φ : LinearMuFormula ℕ} (σ : ℕ → ℕ → Prop) (p : ℕ)
      (y : ℕ × ℕ), Str S φ i j β → LinearMuFormula.ClosedAt d φ → (∀ k < d, β k < i) →
      j = i + 1 → RP S σ i (p, i) y → y = (p, i) := by
    intro i j d β φ σ p y hs hc hβ hj hr
    rcases hr.head with h | ⟨z, hm, hz⟩
    · exact h.symm
    · exfalso
      have hzi := hz.1
      rcases hs.range hc (p, i) z le_rfl hs.lt hm with h | ⟨_, k, hk, _, rfl⟩
      · have h1 : z.2 = i := by omega
        cases φ <;> simp only [Str] at hs <;> unfold Mv at hm <;> simp only [hs.1] at hm
        case var n =>
          rcases hm with hm | hm | hm | hm | hm <;> try omega
          have h2 : z.2 = S.ar i := by rw [hm.2]
          have := hβ _ hc
          omega
        case and φ ψ => have := hs.2.1.lt; have := hs.2.2.lt; omega
        case or φ ψ => have := hs.2.1.lt; have := hs.2.2.lt; omega
        case next φ => have := hs.2.lt; omega
        case mu φ => have := hs.2.lt; omega
        case nu φ => have := hs.2.lt; omega
        all_goals omega
      · exact absurd (hβ k hk) (by simpa using hzi)
  intro φ
  induction φ with
  | atom a =>
    intro i j d β hs hc hβ _ A _ _ env hm
    refine ⟨fun _ _ => True, fun b p hp y hy => ?_⟩
    obtain rfl := leaf _ p y hs hc hβ hs.2.2 hy
    have := hs.1; have h2 := hs.2.1
    simp only [Ok, this, h2]; simpa using hp
  | natom a =>
    intro i j d β hs hc hβ _ A _ _ env hm
    refine ⟨fun _ _ => True, fun b p hp y hy => ?_⟩
    obtain rfl := leaf _ p y hs hc hβ hs.2.2 hy
    have := hs.1; have h2 := hs.2.1
    simp only [Ok, this, h2]; simpa using hp
  | bot =>
    intro i j d β hs hc hβ _ A _ _ env hm; exact ⟨fun _ _ => True, fun b p hp => hp.elim⟩
  | top =>
    intro i j d β hs hc hβ _ A _ _ env hm
    refine ⟨fun _ _ => True, fun b p hp y hy => ?_⟩
    obtain rfl := leaf _ p y hs hc hβ hs.2 hy
    simp [Ok, hs.1]
  | var n =>
    intro i j d β hs hc hβ hi A _ _ env hm
    refine ⟨fun _ _ => True, fun b p hp y hy => ?_⟩
    obtain rfl := leaf _ p y hs hc hβ hs.2.2 hy
    have := hs.1; have h2 := hs.2.1
    simp only [Ok, this, h2]
    refine ⟨by simp, by simp, by simp, fun _ k hk he => ?_, by simp⟩
    rw [← hi n hc k hk he]; exact hp
  | and φ ψ ih1 ih2 =>
    rintro i j d β ⟨h, s1, s2⟩ hc hβ hi A _ _ env hm
    have l1 := s1.lt
    have l2 := s2.lt
    obtain ⟨σ1, h1⟩ := ih1 _ _ d β s1 hc.1
      (fun k hk => (hβ k hk).trans (Nat.lt_succ_self _)) hi A env hm
    obtain ⟨σ2, h2⟩ := ih2 _ _ d β s2 hc.2 (fun k hk => (hβ k hk).trans (by omega)) hi A env hm
    let σ : ℕ → ℕ → Prop := fun p q => if q < S.ar i then σ1 p q else σ2 p q
    refine ⟨σ, fun a p hp y hy => ?_⟩
    have g1 : Gd S σ val (env a) β d i (p, i + 1) := Gd.transfer s1 hc.1 hβ (Nat.le_succ i)
      (fun p q _ hq => by simp [σ, hq]) le_rfl l1 (h1 a p hp.1)
    have g2 : Gd S σ val (env a) β d i (p, S.ar i) := Gd.transfer s2 hc.2 hβ (by omega)
      (fun p q hq _ => by simp [σ, Nat.not_lt.mpr hq]) le_rfl l2 (h2 a p hp.2)
    rcases hy.head with rfl | ⟨z, hv, hz⟩
    · simp [Ok, h]
    · unfold Mv at hv
      simp only at hv
      rcases hv with hv | ⟨_, rfl | rfl⟩ | hv | hv | hv
      · omega
      · exact g1 y hz
      · exact g2 y hz
      all_goals omega
  | or φ ψ ih1 ih2 =>
    rintro i j d β ⟨h, s1, s2⟩ hc hβ hi A _ _ env hm
    have l1 := s1.lt
    have l2 := s2.lt
    obtain ⟨σ1, h1⟩ := ih1 _ _ d β s1 hc.1
      (fun k hk => (hβ k hk).trans (Nat.lt_succ_self _)) hi A env hm
    obtain ⟨σ2, h2⟩ := ih2 _ _ d β s2 hc.2 (fun k hk => (hβ k hk).trans (by omega)) hi A env hm
    -- choose the disjunct true at the least stage
    let σ : ℕ → ℕ → Prop := fun p q => if q = i then
      (∃ a, sat val (env a) φ p ∧ ∀ b < a, ¬ sat val (env b) (.or φ ψ) p) else
      if q < S.ar i then σ1 p q else σ2 p q
    refine ⟨σ, fun a p hp y hy => ?_⟩
    have g1 : sat val (env a) φ p → Gd S σ val (env a) β d i (p, i + 1) := fun hp =>
      Gd.transfer s1 hc.1 hβ (Nat.le_succ i)
      (fun p q h' hq => by simp [σ, hq, show q ≠ i by omega]) le_rfl l1 (h1 a p hp)
    have g2 : sat val (env a) ψ p → Gd S σ val (env a) β d i (p, S.ar i) := fun hp =>
      Gd.transfer s2 hc.2 hβ (by omega)
      (fun p q hq _ => by simp [σ, Nat.not_lt.mpr hq, show q ≠ i by omega]) le_rfl l2 (h2 a p hp)
    obtain ⟨m, hmin1, hmin2⟩ := WellFounded.has_min (wellFounded_lt (α := A))
      (Set.ofPred fun a => sat val (env a) (.or φ ψ) p) ⟨a, hp⟩
    have hma : m ≤ a := not_lt.mp (fun hlt => hmin2 a hp hlt)
    rcases hy.head with rfl | ⟨z, hv, hz⟩
    · simp [Ok, h]
    · unfold Mv at hv
      simp only at hv
      rcases hv with hv | hv | ⟨_, ⟨h4, rfl⟩ | ⟨h4, rfl⟩⟩ | hv | hv
      · omega
      · omega
      · have h4 : ∃ a, sat val (env a) φ p ∧ ∀ b < a, ¬ sat val (env b) (.or φ ψ) p := by
          simpa [σ] using h4
        obtain ⟨a', h5, h6⟩ := h4
        have : a' ≤ m := not_lt.mp (fun hlt => h6 m hlt hmin1)
        exact g1 (sat_mono_env val φ (hm _ _ (this.trans hma)) p h5) y hz
      · have h4 : ¬ ∃ a, sat val (env a) φ p ∧ ∀ b < a, ¬ sat val (env b) (.or φ ψ) p := by
          simpa only [σ, ite_true] using h4
        have h5 : sat val (env m) ψ p := by
          rcases hmin1 with h5 | h5
          · exact absurd ⟨m, h5, fun b hb hb' => hmin2 b hb' hb⟩ h4
          · exact h5
        exact g2 (sat_mono_env val ψ (hm _ _ hma) p h5) y hz
      all_goals omega
  | next φ ih =>
    rintro i j d β ⟨h, s1⟩ hc hβ hi A _ _ env hm
    have l1 := s1.lt
    obtain ⟨σ1, h1⟩ := ih _ _ d β s1 hc
      (fun k hk => (hβ k hk).trans (Nat.lt_succ_self _)) hi A env hm
    refine ⟨σ1, fun a p hp y hy => ?_⟩
    have g1 : Gd S σ1 val (env a) β d i (p + 1, i + 1) := Gd.transfer s1 hc hβ (Nat.le_succ i)
      (fun p q _ hq => Iff.rfl) le_rfl l1 (h1 a _ hp)
    rcases hy.head with rfl | ⟨z, hv, hz⟩
    · simp [Ok, h]
    · unfold Mv at hv
      simp only at hv
      rcases hv with hv | hv | hv | ⟨_, rfl⟩ | hv
      · omega
      · omega
      · omega
      · exact g1 y hz
      · omega
  | mu φ ih =>
    rintro i j d β ⟨h, s1⟩ hc hβ hi
    exact unif_mu h s1 hc hβ (ih _ _ (d + 1) _ s1 hc (cons_lt hβ) (cons_inj hβ hi))
  | nu φ ih =>
    rintro i j d β ⟨h, s1⟩ hc hβ hi
    exact unif_nu h s1 hc hβ (ih _ _ (d + 1) _ s1 hc (cons_lt hβ) (cons_inj hβ hi))

/-! ### Lassos -/

/-- moves within one position -/
private def Em (S : Syn) (u : ℕ → Prop) (i j : ℕ) : Prop :=
  (S.tg i = 2 ∧ j = S.ar i) ∨ (S.tg i = 5 ∧ (j = i + 1 ∨ j = S.ar i)) ∨
  (S.tg i = 6 ∧ ((u i ∧ j = i + 1) ∨ (¬ u i ∧ j = S.ar i))) ∨
  ((S.tg i = 8 ∨ S.tg i = 9) ∧ j = i + 1)

private theorem mv_iff {p i p' j : ℕ} : Mv S σ (p, i) (p', j) ↔
    (p' = p ∧ Em S (σ p) i j) ∨ (p' = p + 1 ∧ S.tg i = 7 ∧ j = i + 1) := by
  unfold Mv Em
  simp only [Prod.mk.injEq]
  tauto

/-- conditions on one letter: choices and atoms `u`, live nodes `T`, one-position paths `E` -/
private def Loc (S : Syn) (m : ℕ) (u T : ℕ → Prop) (E : ℕ → ℕ → ℕ → Prop) : Prop :=
  (∀ i < m, T i → (S.tg i = 0 → u i) ∧ (S.tg i = 1 → ¬ u i) ∧ S.tg i ≠ 3) ∧
  (∀ i < m, ∀ j < m, T i → Em S u i j → T j ∧ E (min i j) i j) ∧
  (∀ w < m, ∀ i < m, ∀ k < m, ∀ j < m, E w i k → Em S u k j → E (min w j) i j) ∧
  (∀ b < m, ∀ i < m, S.tg b = 8 → ¬ E b i i)

private def Trn (S : Syn) (m : ℕ) (T : ℕ → Prop) (P : ℕ → ℕ → ℕ → Prop) (u' T' : ℕ → Prop)
    (P' : ℕ → ℕ → ℕ → Prop) : Prop :=
  (∀ i < m, T i → S.tg i = 7 → T' (i + 1)) ∧
  (∀ w < m, ∀ i < m, ∀ k < m, P w i k → S.tg k = 7 → P' (min w (k + 1)) i (k + 1)) ∧
  (∀ w < m, ∀ i < m, ∀ k < m, ∀ j < m, P' w i k → Em S u' k j → P' (min w j) i j)

private def Bas (m : ℕ) (T : ℕ → Prop) (P : ℕ → ℕ → ℕ → Prop) : Prop := ∀ i < m, T i → P i i i

private def Bas' (S : Syn) (m : ℕ) (u : ℕ → Prop) (P : ℕ → ℕ → ℕ → Prop) : Prop :=
  ∀ w < m, ∀ i < m, ∀ k < m, ∀ j < m, P w i k → Em S u k j → P (min w j) i j

private def Idm (S : Syn) (m : ℕ) (Q : ℕ → ℕ → ℕ → Prop) : Prop :=
  (∀ w < m, ∀ v < m, ∀ i < m, ∀ k < m, ∀ j < m, Q w i k → Q v k j → Q (min w v) i j) ∧
  (∀ b < m, ∀ k < m, S.tg b = 8 → ¬ Q b k k)

private theorem MP.pos_le {x y : ℕ × ℕ} {w : ℕ} (h : MP S σ x y w) : x.1 ≤ y.1 := by
  induction h with
  | @single x y h =>
    obtain ⟨p, i⟩ := x; obtain ⟨p', j⟩ := y
    rcases mv_iff.mp h with ⟨h, _⟩ | ⟨h, _⟩ <;> simp only <;> omega
  | trans _ _ h1 h2 => exact h1.trans h2

/-- paths or equalities, with the least node visited -/
private def PE (S : Syn) (σ : ℕ → ℕ → Prop) (x y : ℕ × ℕ) (w : ℕ) : Prop :=
  (x = y ∧ w = x.2) ∨ MP S σ x y w

private theorem PE.le_left {x y : ℕ × ℕ} {w : ℕ} (h : PE S σ x y w) : w ≤ x.2 := by
  rcases h with ⟨_, rfl⟩ | h
  · exact le_rfl
  · exact h.le_left

private theorem PE.le_right {x y : ℕ × ℕ} {w : ℕ} (h : PE S σ x y w) : w ≤ y.2 := by
  rcases h with ⟨rfl, rfl⟩ | h
  · exact le_rfl
  · exact h.le_right

private theorem PE.pos_le {x y : ℕ × ℕ} {w : ℕ} (h : PE S σ x y w) : x.1 ≤ y.1 := by
  rcases h with ⟨rfl, rfl⟩ | h
  · exact le_rfl
  · exact h.pos_le

private theorem PE.trans {x y z : ℕ × ℕ} {w v : ℕ} (h : PE S σ x y w) (h' : PE S σ y z v) :
    PE S σ x z (min w v) := by
  have h1 := h.le_right
  have h2 := h'.le_left
  rcases h with ⟨rfl, rfl⟩ | h
  · rw [min_eq_right h2]; exact h'
  · rcases h' with ⟨rfl, rfl⟩ | h'
    · rw [min_eq_left h1]; exact Or.inr h
    · exact Or.inr (h.trans h')

private theorem MP.cross {x y : ℕ × ℕ} {w : ℕ} (h : MP S σ x y w) : ∀ c, x.1 ≤ c → c ≤ y.1 →
    ∃ k w1 w2, PE S σ x (c, k) w1 ∧ PE S σ (c, k) y w2 ∧ w = min w1 w2 := by
  induction h with
  | @single x y h =>
    intro c h1 h2
    obtain ⟨p, i⟩ := x; obtain ⟨p', j⟩ := y
    simp only at h1 h2
    have h3 : c = p ∨ c = p' := by rcases mv_iff.mp h with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
    rcases h3 with rfl | rfl
    · exact ⟨i, i, _, Or.inl ⟨rfl, rfl⟩, Or.inr (.single h), by simp⟩
    · exact ⟨j, _, j, Or.inr (.single h), Or.inl ⟨rfl, rfl⟩, by simp⟩
  | @trans x y z w v h h' ih ih' =>
    intro c h1 h2
    rcases le_total c y.1 with hc | hc
    · obtain ⟨k, w1, w2, h3, h4, h5⟩ := ih c h1 hc
      exact ⟨k, w1, min w2 v, h3, h4.trans (Or.inr h'), by rw [h5, min_assoc]⟩
    · obtain ⟨k, w1, w2, h3, h4, h5⟩ := ih' c hc h2
      exact ⟨k, min w w1, w2, PE.trans (Or.inr h) h3, h4, by rw [h5, min_assoc]⟩

/-- the least node of a path is visited -/
private theorem PE.visit {x y : ℕ × ℕ} {w : ℕ} (h : PE S σ x y w) :
    ∃ q, PE S σ x (q, w) w ∧ PE S σ (q, w) y w := by
  rcases h with ⟨rfl, rfl⟩ | h
  · exact ⟨x.1, Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩
  induction h with
  | @single x y h =>
    rcases le_total x.2 y.2 with h1 | h1
    · rw [min_eq_left h1]
      refine ⟨x.1, Or.inl ⟨rfl, rfl⟩, Or.inr ?_⟩
      have := MP.single h
      rwa [min_eq_left h1] at this
    · rw [min_eq_right h1]
      refine ⟨y.1, Or.inr ?_, Or.inl ⟨rfl, rfl⟩⟩
      have := MP.single h
      rwa [min_eq_right h1] at this
  | @trans x y z w v h h' ih ih' =>
    rcases le_total w v with h1 | h1
    · rw [min_eq_left h1]
      obtain ⟨q, h2, h3⟩ := ih
      refine ⟨q, h2, ?_⟩
      have := h3.trans (Or.inr h')
      rwa [min_eq_left h1] at this
    · rw [min_eq_right h1]
      obtain ⟨q, h2, h3⟩ := ih'
      refine ⟨q, ?_, h3⟩
      have := PE.trans (Or.inr h) h2
      rwa [min_eq_right h1] at this

private theorem Acc.no_chain {α : Type*} {r : α → α → Prop} {x : α} (h : Acc r x) :
    ∀ f : ℕ → α, f 0 = x → (∀ n, r (f (n + 1)) (f n)) → False := by
  induction h with
  | intro x _ ih =>
    intro f h0 hf
    exact ih (f 1) (h0 ▸ hf 0) (fun n => f (n + 1)) rfl (fun n => hf (n + 1))

private theorem exists_chain {α : Type*} {r : α → α → Prop} {x : α} (h : ¬ Acc r x) :
    ∃ f : ℕ → α, f 0 = x ∧ ∀ n, r (f (n + 1)) (f n) := by
  have key : ∀ y : {y // ¬ Acc r y}, ∃ z : {y // ¬ Acc r y}, r z.1 y.1 := by
    rintro ⟨y, hy⟩
    by_contra hc
    exact hy ⟨y, fun z hz => by_contra fun hz' => hc ⟨⟨z, hz'⟩, hz⟩⟩
  choose g hg using key
  refine ⟨fun n => (g^[n] ⟨x, h⟩).1, rfl, fun n => ?_⟩
  simp only [Function.iterate_succ_apply']
  exact hg _

section LassoSound

variable {m : ℕ} {T : ℕ → ℕ → Prop} {E : ℕ → ℕ → ℕ → ℕ → Prop}

/-- the moves of a closed formula stay among its nodes -/
private def Inn (S : Syn) (m : ℕ) : Prop :=
  ∀ i < m, (S.tg i = 2 → S.ar i < m) ∧ (S.tg i = 5 ∨ S.tg i = 6 → i + 1 < m ∧ S.ar i < m) ∧
    (S.tg i = 7 ∨ S.tg i = 8 ∨ S.tg i = 9 → i + 1 < m)

private theorem Inn.em (hI : Inn S m) {u : ℕ → Prop} {i j : ℕ} (hi : i < m) (h : Em S u i j) : j < m
    := by
  obtain ⟨h1, h2, h3⟩ := hI i hi
  rcases h with ⟨h, rfl⟩ | ⟨h, rfl | rfl⟩ | ⟨h, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ | ⟨h, rfl⟩
  · exact h1 h
  · exact (h2 (Or.inl h)).1
  · exact (h2 (Or.inl h)).2
  · exact (h2 (Or.inr h)).1
  · exact (h2 (Or.inr h)).2
  · exact h3 (Or.inr h)

private theorem live_path (hI : Inn S m) (hloc : ∀ p, Loc S m (σ p) (T p) (E p))
    (hnx : ∀ p, ∀ i < m, T p i → S.tg i = 7 → T (p + 1) (i + 1)) {x y : ℕ × ℕ} {w : ℕ}
    (h : MP S σ x y w) (hx : x.2 < m) (ht : T x.1 x.2) : y.2 < m ∧ T y.1 y.2 := by
  induction h with
  | @single x y h =>
    obtain ⟨p, i⟩ := x; obtain ⟨p', j⟩ := y
    rcases mv_iff.mp h with ⟨rfl, h1⟩ | ⟨rfl, h1, rfl⟩
    · have := hI.em hx h1
      exact ⟨this, ((hloc p').2.1 i hx j this ht h1).1⟩
    · exact ⟨(hI i hx).2.2 (Or.inl h1), hnx p i hx ht h1⟩
  | trans _ _ h1 h2 =>
    have := h1 hx ht
    exact h2 this.1 this.2

private theorem MP.lt_of (hI : Inn S m) {x y : ℕ × ℕ} {w : ℕ} (h : MP S σ x y w) (hx : x.2 < m) :
    y.2 < m := by
  induction h with
  | @single x y h =>
    obtain ⟨p, k⟩ := x; obtain ⟨p', j⟩ := y
    rcases mv_iff.mp h with ⟨rfl, h1⟩ | ⟨rfl, h1, rfl⟩
    · exact hI.em hx h1
    · exact (hI k hx).2.2 (Or.inl h1)
  | trans h h' ih1 ih2 => exact ih2 (ih1 hx)

/-- extension of a profile along a path -/
private theorem ext_path (hI : Inn S m) {a b : ℕ} {P : ℕ → ℕ → ℕ → ℕ → Prop}
    (h1 : ∀ p, a ≤ p → p < b → ∀ w < m, ∀ i < m, ∀ k < m, P p w i k → S.tg k = 7 →
      P (p + 1) (min w (k + 1)) i (k + 1))
    (h2 : ∀ p, a ≤ p → p ≤ b → ∀ w < m, ∀ i < m, ∀ k < m, ∀ j < m, P p w i k → Em S (σ p) k j →
      P p (min w j) i j) {x y : ℕ × ℕ} {v : ℕ} (h : MP S σ x y v) :
    ∀ w i, a ≤ x.1 → y.1 ≤ b → x.2 < m → i < m → w ≤ x.2 → P x.1 w i x.2 →
      P y.1 (min w v) i y.2 := by
  induction h with
  | @single x y h =>
    intro w i ha hb hx hi hw hP
    obtain ⟨p, k⟩ := x; obtain ⟨p', j⟩ := y
    simp only at *
    rw [← min_assoc, min_eq_left hw]
    rcases mv_iff.mp h with ⟨rfl, h3⟩ | ⟨rfl, h3, rfl⟩
    · exact h2 p' ha hb w (by omega) i hi k hx j (hI.em hx h3) hP h3
    · exact h1 p ha (by omega) w (by omega) i hi k hx hP h3
  | @trans x y z v v' h h' ih ih' =>
    intro w i ha hb hx hi hw hP
    have h3 := ih w i ha (h'.pos_le.trans hb) hx hi hw hP
    have hy : y.2 < m := h.lt_of hI hx
    have := ih' _ i (ha.trans h.pos_le) hb hy hi ((min_le_right _ _).trans h.le_right) h3
    rwa [min_assoc] at this

/-- a one-position path is recorded in `E` -/
private theorem loc_path (hI : Inn S m) (hloc : ∀ p, Loc S m (σ p) (T p) (E p)) {x y : ℕ × ℕ}
    {v : ℕ}
    (h : MP S σ x y v) : x.1 = y.1 → x.2 < m → T x.1 x.2 → E x.1 v x.2 y.2 := by
  induction h with
  | @single x y h =>
    intro he hx ht
    obtain ⟨p, k⟩ := x; obtain ⟨p', j⟩ := y
    rcases mv_iff.mp h with ⟨rfl, h1⟩ | ⟨rfl, h1, rfl⟩
    · exact ((hloc p').2.1 k hx j (hI.em hx h1) ht h1).2
    · simp only at he; omega
  | @trans x y z v v' h h' ih ih' =>
    intro he hx ht
    have h1 := h.pos_le
    have h2 := h'.pos_le
    have h3 : x.1 = y.1 := by omega
    have h4 := ih h3 hx ht
    have := ext_path (b := y.1) (a := y.1) (P := E) hI (fun p h5 h6 => by omega)
      (fun p _ _ => (hloc p).2.2.1) h' v x.2 le_rfl (by omega) (h.lt_of hI hx) hx h.le_right
      (h3 ▸ h4)
    rwa [show z.1 = x.1 by omega] at this

/-- **Lassos are sound**: a periodic system whose period has a composition-closed (`Idm`)
profile without minimal loops satisfies the formula. -/
private theorem lasso_sound (hI : Inn S m) (hloc : ∀ p, Loc S m (σ p) (T p) (E p))
    (hnx : ∀ p, ∀ i < m, T p i → S.tg i = 7 → T (p + 1) (i + 1))
    {A : ℕ → ℕ} (hA : StrictMono A) {Q : ℕ → ℕ → ℕ → Prop} (hQ : Idm S m Q)
    (hblock : ∀ s i j w, i < m → T (A s) i → PE S σ (A s, i) (A (s + 1), j) w → Q w i j)
    {φ : LinearMuFormula ℕ} {β : ℕ → ℕ} (hs : Str S φ 0 m β) (hc : LinearMuFormula.ClosedAt 0 φ)
    {val env : ℕ → ℕ → Prop} (h0 : T 0 0)
    (hv : ∀ p, ∀ i < m, T p i → (S.tg i = 0 ∨ S.tg i = 1) → (σ p i ↔ val p (S.ar i))) :
    sat val env φ 0 := by
  have hm : 0 < m := hs.lt
  -- blocks compose
  have multi : ∀ d s i j w, i < m → T (A s) i → PE S σ (A s, i) (A (s + d + 1), j) w →
      Q w i j := by
    intro d
    induction d with
    | zero => exact fun s i j w hi ht h => hblock s i j w hi ht h
    | succ d ih =>
      intro s i j w hi ht h
      have hlt : A s < A (s + d + 1) := hA (by omega)
      have hlt' : A (s + d + 1) < A (s + (d + 1) + 1) := hA (by omega)
      rcases h with ⟨h, _⟩ | h
      · have := (Prod.ext_iff.mp h).1; simp only at this; omega
      obtain ⟨k, w1, w2, h1, h2, rfl⟩ := h.cross (A (s + d + 1)) hlt.le hlt'.le
      have hk : k < m ∧ T (A (s + d + 1)) k := by
        rcases h1 with ⟨h1, _⟩ | h1
        · have := (Prod.ext_iff.mp h1).1; simp only at this; omega
        · exact live_path hI hloc hnx h1 hi ht
      have hj : j < m := h.lt_of hI hi
      have q1 := ih s i k w1 hi ht h1
      have q2 := hblock (s + d + 1) k j w2 hk.1 hk.2 h2
      exact hQ.1 w1 (h1.le_left.trans_lt hi) w2 (h2.le_left.trans_lt hk.1) i hi k hk.1 j hj q1 q2
  rw [sat_closed_env val φ 0 (env' := fun _ _ => True) hc
      (fun n hn => absurd hn (Nat.not_lt_zero n))]
  refine sound (S := S) (σ := σ) (Lv := fun x => x.2 < m ∧ T x.1 x.2) ?_ ?_ ?_ ?_ ?_ φ 0 m β _ 0
    hs ⟨hm, h0⟩ ?_
  · exact fun x y hx h => live_path hI hloc hnx (.single h) hx.1 hx.2
  · exact fun p i hl ht => (hv p i hl.1 hl.2 (Or.inl ht)).mp (((hloc p).1 i hl.1 hl.2).1 ht)
  · exact fun p i hl ht h => ((hloc p).1 i hl.1 hl.2).2.1 ht
      ((hv p i hl.1 hl.2 (Or.inr ht)).mpr h)
  · exact fun p i hl => ((hloc p).1 i hl.1 hl.2).2.2
  · intro p b hl hb
    by_contra hacc
    obtain ⟨f, hf0, hf⟩ := exists_chain hacc
    have hbm : b < m := hl.1
    have flive : ∀ n, T (f n) b := by
      intro n
      induction n with
      | zero => rw [hf0]; exact hl.2
      | succ n ih => exact (live_path hI hloc hnx (hf n) hbm ih).2
    have fpath : ∀ d n, MP S σ (f n, b) (f (n + d + 1), b) b := by
      intro d
      induction d with
      | zero => exact fun n => hf n
      | succ d ih =>
        intro n
        have := (ih n).trans (hf (n + d + 1))
        rwa [min_self] at this
    have fpe : ∀ n n', n ≤ n' → PE S σ (f n, b) (f n', b) b := by
      intro n n' h
      rcases Nat.eq_or_lt_of_le h with rfl | h
      · exact Or.inl ⟨rfl, rfl⟩
      · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h
        exact Or.inr (fpath d n)
    have fmono : ∀ n n', n ≤ n' → f n ≤ f n' := fun n n' h => (fpe n n' h).pos_le
    have fstrict : ∀ n, f n < f (n + 1) := by
      intro n
      refine lt_of_le_of_ne (fmono _ _ (Nat.le_succ n)) fun he => ?_
      have := loc_path hI hloc (hf n) he hbm (flive n)
      exact (hloc (f n)).2.2.2 b hbm b hbm hb this
    have fsm : StrictMono f := strictMono_nat_of_lt_succ fstrict
    -- each step of the chain crosses a later block boundary
    have key : ∀ n, ∃ N s k, n < N ∧ f n < A s ∧ A s ≤ f N ∧ k < m ∧ T (A s) k ∧
        PE S σ (f n, b) (A s, k) b ∧ PE S σ (A s, k) (f N, b) b := by
      intro n
      have h1 : f n < A (f n + 1) := lt_of_lt_of_le (Nat.lt_succ_self _) hA.le_apply
      have h2 : A (f n + 1) ≤ f (n + A (f n + 1) + 1) :=
        le_trans (by omega) (fsm.le_apply (x := n + A (f n + 1) + 1))
      obtain ⟨k, w1, w2, h3, h4, h5⟩ := (fpath (A (f n + 1)) n).cross (A (f n + 1)) h1.le h2
      have h6 := h3.le_left
      have h7 := h4.le_right
      simp only at h6 h7
      have e1 : w1 = b := by omega
      have e2 : w2 = b := by omega
      subst e1
      rw [e2] at h4
      have h8 : k < m ∧ T (A (f n + 1)) k := by
        rcases h3 with ⟨h3, _⟩ | h3
        · have := (Prod.ext_iff.mp h3).1; simp only at this; omega
        · exact live_path hI hloc hnx h3 hbm (flive n)
      exact ⟨_, _, k, by omega, h1, h2, h8.1, h8.2, h3, h4⟩
    choose N s k hN h1 h2 hk ht h3 h4 using key
    let g : ℕ → ℕ := fun r => N^[r] 0
    have hg : ∀ r, g (r + 1) = N (g r) := fun r => Function.iterate_succ_apply' _ _ _
    have gm : StrictMono g := strictMono_nat_of_lt_succ fun r => by rw [hg]; exact hN _
    obtain ⟨r, r', hne, he⟩ := Finite.exists_ne_map_eq_of_infinite
      (fun r => (⟨k (g r), hk _⟩ : Fin m))
    have main : ∀ r r', r < r' → k (g r) = k (g r') → False := by
      intro r r' hr he
      have h5 : g (r + 1) ≤ g r' := gm.monotone hr
      have p1 := (h4 (g r)).trans
          ((fpe (N (g r)) (g r') (by rw [← hg]; exact h5)).trans (h3 (g r')))
      rw [min_self, min_self] at p1
      have h6 : A (s (g r)) < A (s (g r')) :=
        (h2 (g r)).trans_lt ((fmono _ _ (by rw [← hg]; exact h5)).trans_lt (h1 (g r')))
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt (hA.lt_iff_lt.mp h6)
      rw [hd, ← he] at p1
      exact hQ.2 b hbm (k (g r)) (hk _) hb (multi d _ _ _ _ (hk _) (ht _) p1)
    have he' : k (g r) = k (g r') := congrArg Fin.val he
    rcases lt_or_gt_of_ne hne with h | h
    · exact main r r' h he'
    · exact main r' r h he'.symm
  · exact fun _ _ _ _ _ _ => trivial

end LassoSound

/-! ### Completeness of lassos -/

/-- the profile of the segment from `a` to `p` -/
private def Prf (S : Syn) (σ : ℕ → ℕ → Prop) (T : ℕ → ℕ → Prop) (a p w i j : ℕ) : Prop :=
  T a i ∧ PE S σ (a, i) (p, j) w

private theorem Str.inn {φ : LinearMuFormula ℕ} {m : ℕ} {β : ℕ → ℕ} (hs : Str S φ 0 m β)
    (hc : LinearMuFormula.ClosedAt 0 φ) : Inn S m := by
  have key : ∀ i j (u : ℕ → Prop), i < m → Mv S (fun _ => u) (0, i) j → j.2 < m := by
    intro i j u hi h
    rcases hs.range hc (0, i) j (Nat.zero_le _) hi h with h | ⟨_, k, hk, _⟩
    · exact h.2
    · exact absurd hk (Nat.not_lt_zero _)
  intro i hi
  refine ⟨fun h => ?_, fun h => ⟨?_, ?_⟩, fun h => ?_⟩
  · exact key i (0, S.ar i) (fun _ => True) hi (mv_iff.mpr (Or.inl ⟨rfl, Or.inl ⟨h, rfl⟩⟩))
  · refine key i (0, i + 1) (fun _ => True) hi (mv_iff.mpr (Or.inl ⟨rfl, ?_⟩))
    rcases h with h | h
    · exact Or.inr (Or.inl ⟨h, Or.inl rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h, Or.inl ⟨trivial, rfl⟩⟩))
  · refine key i (0, S.ar i) (fun _ => False) hi (mv_iff.mpr (Or.inl ⟨rfl, ?_⟩))
    rcases h with h | h
    · exact Or.inr (Or.inl ⟨h, Or.inr rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h, Or.inr ⟨id, rfl⟩⟩))
  · rcases h with h | h
    · exact key i (1, i + 1) (fun _ => True) hi (mv_iff.mpr (Or.inr ⟨rfl, h, rfl⟩))
    · exact key i (0, i + 1) (fun _ => True) hi
        (mv_iff.mpr (Or.inl ⟨rfl, Or.inr (Or.inr (Or.inr ⟨h, rfl⟩))⟩))

/-- **Lassos are complete**: a true closed formula has choices, live nodes and one-position paths
satisfying the local conditions, and two positions with equal letters whose segment has a
composition-closed (`Idm`) profile without minimal loops. -/
private theorem lasso_complete {φ : LinearMuFormula ℕ} {m : ℕ} {β : ℕ → ℕ} (hs : Str S φ 0 m β)
    (hc : LinearMuFormula.ClosedAt 0 φ) {val env : ℕ → ℕ → Prop} (hsat : sat val env φ 0)
    {ι : Type} [Finite ι] (lab : ℕ → ι) :
    ∃ (u T : ℕ → ℕ → Prop) (E : ℕ → ℕ → ℕ → ℕ → Prop) (a b : ℕ), a < b ∧ T 0 0 ∧
      (∀ p, Loc S m (u p) (T p) (E p)) ∧
      (∀ p, ∀ i < m, T p i → S.tg i = 7 → T (p + 1) (i + 1)) ∧
      (∀ p, ∀ i < m, (S.tg i = 0 ∨ S.tg i = 1) → (u p i ↔ val p (S.ar i))) ∧
      lab a = lab b ∧
      (∀ i < m, (u a i ↔ u b i) ∧ (T a i ↔ T b i)) ∧
      (∀ w < m, ∀ i < m, ∀ j < m, E a w i j ↔ E b w i j) ∧
      Bas m (T a) (Prf S u T a a) ∧ Bas' S m (u a) (Prf S u T a a) ∧
      (∀ p, a ≤ p → Trn S m (T p) (Prf S u T a p) (u (p + 1)) (T (p + 1)) (Prf S u T a (p + 1))) ∧
      Idm S m (Prf S u T a b) := by
  classical
  have hI := hs.inn hc
  have hm : 0 < m := hs.lt
  obtain ⟨σ, hσ⟩ := complete (S := S) (val := val) φ 0 m 0 β hs hc (by simp) (by simp)
    PUnit.{2} (fun _ => env) (fun _ _ _ _ => le_rfl)
  have hG := hσ PUnit.unit 0 hsat
  let u : ℕ → ℕ → Prop := fun p i => if S.tg i = 0 ∨ S.tg i = 1 then val p (S.ar i) else σ p i
  have hu : ∀ x y, Mv S σ x y ↔ Mv S u x y := by
    rintro ⟨p, i⟩ ⟨p', j⟩
    rw [mv_iff, mv_iff]
    have : Em S (σ p) i j ↔ Em S (u p) i j := by
      unfold Em
      by_cases h : S.tg i = 6
      · have : u p i ↔ σ p i := by simp [u, h]
        rw [this]
      · simp [h]
    rw [this]
  have hMP : ∀ x y w, MP S σ x y w ↔ MP S u x y w := by
    intro x y w
    constructor <;> intro h
    · induction h with
      | single h => exact .single ((hu _ _).mp h)
      | trans _ _ h1 h2 => exact h1.trans h2
    · induction h with
      | single h => exact .single ((hu _ _).mpr h)
      | trans _ _ h1 h2 => exact h1.trans h2
  let T : ℕ → ℕ → Prop := fun p i => i < m ∧ RP S σ 0 (0, 0) (p, i)
  let E : ℕ → ℕ → ℕ → ℕ → Prop := fun p w i j => T p i ∧ MP S u (p, i) (p, j) w
  have hTmv : ∀ x y, T x.1 x.2 → Mv S u x y → T y.1 y.2 := by
    rintro ⟨p, i⟩ ⟨p', j⟩ ⟨h1, h2⟩ h
    exact ⟨(MP.single h).lt_of hI h1, h2.trans (RP.single ((hu _ _).mpr h) (Nat.zero_le _)
      (Nat.zero_le _))⟩
  have hacc : ∀ p b, T p b → S.tg b = 8 → Acc (LP S u b) p := by
    intro p b h hb
    refine Subrelation.accessible (r := LP S σ b) ?_ ((hG _ h.2).2.2.2.2 hb)
    exact fun h => (hMP _ _ _).mpr h
  -- a repeated loop through a least node with tag 8 is impossible
  have hloop : ∀ (g : ℕ → ℕ) b k, S.tg b = 8 → k < m → T (g 0) k →
      (∀ r, MP S u (g r, k) (g (r + 1), k) b) → False := by
    intro g b k hb hk ht h
    have hT : ∀ x y w, MP S u x y w → T x.1 x.2 → T y.1 y.2 := by
      intro x y w h
      induction h with
      | single h => exact fun hx => hTmv _ _ hx h
      | trans _ _ h1 h2 => exact fun hx => h2 (h1 hx)
    choose q h1 h2 using fun r => PE.visit (Or.inr (h r))
    have hq0 : T (q 0) b := by
      rcases h1 0 with ⟨e, _⟩ | h3
      · rw [Prod.mk.injEq] at e; rw [← e.1, ← e.2]; exact ht
      · exact hT _ _ _ h3 ht
    refine LMu.Acc.no_chain (hacc (q 0) b hq0 hb) (fun r => q (2 * r)) rfl fun r => ?_
    have h3 := (h2 (2 * r)).trans (PE.trans (Or.inr (h (2 * r + 1))) (h1 (2 * r + 1 + 1)))
    rw [min_self, min_self] at h3
    -- the middle part is a nonempty path
    change MP S u (q (2 * r), b) (q (2 * (r + 1)), b) b
    have h4 := h (2 * r + 1)
    have h5 : ∀ x y z w : ℕ × ℕ, PE S u x y b → MP S u y z b → PE S u z w b → MP S u x w b := by
      intro x y z w h1 h2 h3
      have h4 : MP S u x z b := by
        rcases h1 with ⟨rfl, _⟩ | h1
        · exact h2
        · have := h1.trans h2; rwa [min_self] at this
      rcases h3 with ⟨rfl, _⟩ | h3
      · exact h4
      · have := h4.trans h3; rwa [min_self] at this
    exact h5 _ _ _ _ (h2 (2 * r)) h4 (h1 (2 * r + 1 + 1))
  have hloc : ∀ p, Loc S m (u p) (T p) (E p) := by
    intro p
    refine ⟨fun i hi ht => ?_, fun i hi j hj ht h => ?_, fun w hw i hi k hk j hj h h' => ?_,
      fun b hb i hi h8 h => ?_⟩
    · obtain ⟨o1, o2, o3, -, -⟩ := hG _ ht.2
      refine ⟨fun h => ?_, fun h => ?_, o3⟩
      · simpa [u, h] using o1 h
      · simpa [u, h] using o2 h
    · have h1 : Mv S u (p, i) (p, j) := mv_iff.mpr (Or.inl ⟨rfl, h⟩)
      exact ⟨hTmv _ _ ht h1, ht, .single h1⟩
    · have h1 : Mv S u (p, k) (p, j) := mv_iff.mpr (Or.inl ⟨rfl, h'⟩)
      have h2 := h.2.trans (.single h1)
      rw [← min_assoc, min_eq_left h.2.le_right] at h2
      exact ⟨h.1, h2⟩
    · exact hloop (fun _ => p) b i h8 hi h.1 fun _ => h.2
  have hTrn : ∀ a p, a ≤ p → Trn S m (T p) (Prf S u T a p) (u (p + 1)) (T (p + 1))
      (Prf S u T a (p + 1)) := by
    intro a p hap
    refine ⟨fun i hi ht h => ?_, fun w hw i hi k hk h h' => ?_, fun w hw i hi k hk j hj h h' => ?_⟩
    · exact hTmv _ _ ht (mv_iff.mpr (Or.inr ⟨rfl, h, rfl⟩))
    · have h1 : Mv S u (p, k) (p + 1, k + 1) := mv_iff.mpr (Or.inr ⟨rfl, h', rfl⟩)
      have h2 := h.2.trans (Or.inr (.single h1))
      rw [← min_assoc, min_eq_left h.2.le_right] at h2
      exact ⟨h.1, h2⟩
    · have h1 : Mv S u (p + 1, k) (p + 1, j) := mv_iff.mpr (Or.inl ⟨rfl, h'⟩)
      have h2 := h.2.trans (Or.inr (.single h1))
      rw [← min_assoc, min_eq_left h.2.le_right] at h2
      exact ⟨h.1, h2⟩
  -- Ramsey
  let Col := (Fin m → Fin m → Fin m → Prop) × (Fin m → Prop) × (Fin m → Prop) ×
    (Fin m → Fin m → Fin m → Prop) × ι
  let col : (Fin 2 → ℕ) → Col := fun t => (fun w i j => Prf S u T (t 0) (t 1) w i j,
    fun i => u (t 0) i, fun i => T (t 0) i, fun w i j => E (t 0) w i j, lab (t 0))
  have hfin : Finite Col := by
    have h1 : Finite (Fin m → Prop) := inferInstance
    have h2 : Finite (Fin m → Fin m → Fin m → Prop) := inferInstance
    exact inferInstanceAs (Finite (_ × _ × _ × _ × _))
  obtain ⟨g, hg, -, hcol⟩ := Set.infinite_univ.exists_strictMono_homogeneous (ι := Unit)
    (α := fun _ => Col) (fun _ => 2) (fun _ => col)
  obtain ⟨c0, hc0⟩ := hcol ()
  have hcol2 : ∀ r r', r < r' → col ![g r, g r'] = c0 := by
    intro r r' h
    have := hc0 ![r, r'] (by
      intro x y hxy
      fin_cases x <;> fin_cases y <;> simp_all)
    rw [← this]
    congr 1
    funext x
    fin_cases x <;> rfl
  have hprf : ∀ r r' s s', r < r' → s < s' → ∀ w < m, ∀ i < m, ∀ j < m,
      (Prf S u T (g r) (g r') w i j ↔ Prf S u T (g s) (g s') w i j) := by
    intro r r' s s' h h' w hw i hi j hj
    have h1 := congrArg Prod.fst ((hcol2 r r' h).trans (hcol2 s s' h').symm)
    have := congrFun (congrFun (congrFun h1 ⟨w, hw⟩) ⟨i, hi⟩) ⟨j, hj⟩
    simpa [col] using this
  have hlet := congrArg Prod.snd ((hcol2 0 1 (by omega)).trans (hcol2 1 2 (by omega)).symm)
  simp only [col, Matrix.cons_val_zero, Prod.mk.injEq] at hlet
  obtain ⟨l1, l2, l3, l4⟩ := hlet
  refine ⟨u, T, E, g 0, g 1, hg (by omega), ⟨hm, RP.refl le_rfl⟩, hloc,
    fun p => (hTrn p p le_rfl).1, fun p i hi h => by simp [u, h], l4,
    fun i hi => ⟨iff_of_eq (congrFun l1 ⟨i, hi⟩), iff_of_eq (congrFun l2 ⟨i, hi⟩)⟩,
    fun w hw i hi j hj => iff_of_eq (congrFun (congrFun (congrFun l3 ⟨w, hw⟩) ⟨i, hi⟩) ⟨j, hj⟩),
    fun i hi ht => ⟨ht, Or.inl ⟨rfl, rfl⟩⟩, ?_, fun p hp => hTrn _ p hp, ?_, ?_⟩
  · intro w hw i hi k hk j hj h h'
    have h1 : Mv S u (g 0, k) (g 0, j) := mv_iff.mpr (Or.inl ⟨rfl, h'⟩)
    have h2 := h.2.trans (Or.inr (.single h1))
    rw [← min_assoc, min_eq_left h.2.le_right] at h2
    exact ⟨h.1, h2⟩
  · intro w hw v hv i hi k hk j hj h h'
    have h1 := (hprf 0 1 1 2 (by omega) (by omega) v hv k hk j hj).mp h'
    exact (hprf 0 2 0 1 (by omega) (by omega) _ (by omega) i hi j hj).mp
      ⟨h.1, h.2.trans h1.2⟩
  · intro b hb k hk h8 h
    refine hloop g b k h8 hk h.1 fun r => ?_
    have h1 := (hprf 0 1 r (r + 1) (by omega) (by omega) b hb k hk k hk).mp h
    rcases h1.2 with ⟨e, _⟩ | h2
    · have : g r = g (r + 1) := (Prod.mk.inj e).1
      have := hg (show r < r + 1 by omega)
      omega
    · exact h2

end Logic

/-! ### Strings as numbers -/

private theorem code_pos (x : List Bool) : 0 < code x := by
  induction x with
  | nil => simp [code, vl]
  | cons b x ih => simp only [code, List.cons_append, vl] at ih ⊢; omega

private theorem code_cons (b : Bool) (x : List Bool) : code (b :: x) = b.toNat + 2 * code x := rfl
private theorem code_nil : code [] = 1 := rfl

private theorem code_inj : ∀ {x y : List Bool}, code x = code y → x = y := by
  intro x
  induction x with
  | nil =>
    intro y h
    cases y with
    | nil => rfl
    | cons b y => have := code_pos y; rw [code_nil, code_cons] at h; omega
  | cons a x ih =>
    intro y h
    cases y with
    | nil => have := code_pos x; rw [code_nil, code_cons] at h; omega
    | cons b y =>
      rw [code_cons, code_cons] at h
      have h1 : a = b := by cases a <;> cases b <;> simp at h ⊢ <;> omega
      subst h1
      have h2 : code x = code y := by omega
      rw [ih h2]

private theorem code_surj : ∀ n : ℕ, 0 < n → ∃ x, code x = n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rcases Nat.lt_or_ge n 2 with h | h
    · exact ⟨[], by rw [code_nil]; omega⟩
    · obtain ⟨x, hx⟩ := ih (n / 2) (by omega) (by omega)
      refine ⟨(n % 2 == 1) :: x, ?_⟩
      rw [code_cons, hx]
      rcases Nat.mod_two_eq_zero_or_one n with h1 | h1 <;> simp [h1] <;> omega

private theorem size_code (x : List Bool) : (code x).size = x.length + 1 := by
  apply le_antisymm
  · rw [Nat.size_le]
    have := vl_lt (x ++ [true])
    simpa [code] using this
  · refine Nat.lt_size.mpr ?_
    rw [code, vl_append]; simp [vl]

open MetaMathlibExt.BitstringEncoding

/-- code of `delimit p ++ r` from the codes of `p` and `r` -/
private def dl (p r : ℕ) : ℕ :=
  if p ≤ 1 then 2 * r else 1 + 2 * (p % 2) + 4 * dl (p / 2) r
termination_by p
decreasing_by omega

private theorem dl_code (p r : List Bool) : dl (code p) (code r) = code (delimit p ++ r) := by
  induction p with
  | nil => rw [dl, code_nil]; simp [delimit, code_cons]
  | cons b p ih =>
    have h := code_pos p
    rw [dl, code_cons, ite_eq_right (by omega)]
    have h1 : (b.toNat + 2 * code p) / 2 = code p := by cases b <;> simp; omega
    have h2 : (b.toNat + 2 * code p) % 2 = b.toNat := by cases b <;> simp
    rw [h1, h2, ih]
    simp only [delimit, List.cons_append, code_cons, Bool.toNat_true]
    ring

private theorem dl_le (p r : ℕ) : r ≤ dl p r ∧ (1 ≤ p → 1 ≤ r → p ≤ dl p r) := by
  induction p using Nat.strong_induction_on with
  | _ p ih =>
    rw [dl]
    split_ifs with h
    · exact ⟨by omega, fun _ _ => by omega⟩
    · have := ih (p / 2) (by omega)
      exact ⟨by omega, fun _ h2 => by have := this.2 (by omega) h2; omega⟩

/-- `dl` computed from the top bit down -/
private theorem dl_rec (p r : ℕ) (hp : 0 < p) : ∀ n < p.size, dl (p / 2 ^ (p.size - 1 - n)) r =
    Nat.rec (2 * r) (fun n v => 1 + 2 * (p / 2 ^ (p.size - 1 - (n + 1)) % 2) + 4 * v) n := by
  have hs : 0 < p.size := Nat.size_pos.mpr hp
  intro n
  induction n with
  | zero =>
    intro _
    have h1 : p < 2 ^ (p.size - 1 + 1) := by
      rw [Nat.sub_add_cancel hs]; exact lt_two_pow_size p
    rw [pow_succ, mul_comm] at h1
    have : p / 2 ^ (p.size - 1) < 2 := by rw [Nat.div_lt_iff_lt_mul (by positivity)]; exact h1
    rw [dl, ite_eq_left (by change p / 2 ^ (p.size - 1) ≤ 1; omega)]
    rfl
  | succ n ih =>
    intro hn
    have h1 := ih (by omega)
    have h2 : p / 2 ^ (p.size - 1 - n) = p / 2 ^ (p.size - 1 - (n + 1)) / 2 := by
      rw [Nat.div_div_eq_div_mul, ← pow_succ]
      congr 2; omega
    have h3 : 2 ≤ p / 2 ^ (p.size - 1 - (n + 1)) := by
      rw [Nat.le_div_iff_mul_le (by positivity), mul_comm, ← pow_succ]
      exact Nat.lt_size.mp (by omega)
    rw [dl, ite_eq_right (by omega), ← h2, h1]

private theorem size_dl_le (p r : ℕ) : (dl p r).size ≤ 2 * p.size + r.size + 1 := by
  rw [Nat.size_le]
  induction p using Nat.strong_induction_on with
  | _ p ih =>
    have h0 := lt_two_pow_size r
    rw [dl]
    split_ifs with h
    · calc 2 * r < 2 * 2 ^ r.size := by omega
        _ = 2 ^ (r.size + 1) := by rw [pow_succ]; ring
        _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
    · have h1 := ih (p / 2) (by omega)
      have h2 : (p / 2).size + 1 ≤ p.size := by
        have h3 : 0 < p.size := Nat.size_pos.mpr (by omega)
        have : (p / 2).size ≤ p.size - 1 := by
          rw [Nat.size_le, Nat.div_lt_iff_lt_mul (by norm_num), ← pow_succ,
            Nat.sub_add_cancel h3]
          exact lt_two_pow_size p
        omega
      have h3 : 2 ^ (2 * (p / 2).size + r.size + 1) * 4 ≤ 2 ^ (2 * p.size + r.size + 1) := by
        rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add]
        exact Nat.pow_le_pow_right (by norm_num) (by omega)
      omega

private theorem PS.dl {a b : (ℕ → ℕ) → ℕ} (ha : PS a) (hb : PS b) : PS fun e => LMu.dl (a e) (b e)
    := by
  refine PS.comp2 (F := LMu.dl) ?_ ha hb
  have hd : ∀ {x y z : (ℕ → ℕ) → ℕ}, PS x → PS y → PS z → PS fun e => x e / 2 ^ (y e - 1 - z e) :=
      by
    intro x y z hx hy hz
    refine PS.comp2 (F := fun u v => u / 2 ^ v) ?_ hx (hy.pred.sub hz)
    refine (PS.iterate (H := fun x e => x / 2) (PS.var 0) (PS.var 1)
      ((PS.var 0).div (PS.const 2)) (VB.of (PS.var 0)) fun e j _ => ?_).congr
        fun e => iter_div _ _ _
    rw [iter_div]
    exact Nat.size_le_size (Nat.div_le_self _ _)
  have h := PS.recN (g := fun e => 2 * e 1) (c := fun e => (e 0).size - 1)
    (b := fun e => 2 * (e 0).size + (e 1).size + 1)
    (H := fun n v e => 1 + 2 * (e 0 / 2 ^ ((e 0).size - 1 - (n + 1)) % 2) + 4 * v)
    (fun n e => Nat.rec (2 * e 1)
      (fun n v => 1 + 2 * (e 0 / 2 ^ ((e 0).size - 1 - (n + 1)) % 2) + 4 * v) n)
    (by pps) (by pps) (by
      have h1 := (hd (PS.var 2) (PS.var 2).size (PS.var 0).succ).mod (PS.const 2)
      exact (((PS.const 1).add ((PS.const 2).mul h1)).add ((PS.const 4).mul (PS.var 1))))
    ((((VB.const 2).mul (VB.of (PS.var 0))).add (VB.of (PS.var 1))).add (VB.const 1))
    (fun e => rfl) (fun e n _ => rfl) (fun e j hj => ?_)
  · refine (PS.ite (PP.eq (PS.var 0) (PS.const 0)) ((PS.const 2).mul (PS.var 1)) h).congr
      fun e => ?_
    split_ifs with h0
    · rw [h0, LMu.dl]; simp
    · have hs : 0 < (e 0).size := Nat.size_pos.mpr (by omega)
      have := dl_rec (e 0) (e 1) (by omega) ((e 0).size - 1) (by omega)
      rw [← this]; simp
  · rcases Nat.eq_zero_or_pos (e 0) with h0 | h0
    · rw [h0] at hj ⊢
      simp only [Nat.size_zero, Nat.zero_sub, Nat.le_zero] at hj
      subst hj
      have h3 : (2 * e 1).size ≤ (e 1).size + 1 := by
        rw [Nat.size_le, pow_succ]; have := lt_two_pow_size (e 1); omega
      change (2 * e 1).size ≤ _
      omega
    · have hs : 0 < (e 0).size := Nat.size_pos.mpr h0
      have h1 := dl_rec (e 0) (e 1) h0 j (by omega)
      rw [← h1]
      refine (size_dl_le _ _).trans ?_
      have := Nat.size_le_size (Nat.div_le_self (e 0) (2 ^ ((e 0).size - 1 - j)))
      omega

private theorem undelimit_eq {l p r : List Bool} : undelimit l = some (p, r) ↔ l = delimit p ++ r :=
    by
  constructor
  · intro h
    induction l using undelimit.induct generalizing p with
    | case1 rest => simp only [undelimit, Option.some.injEq, Prod.mk.injEq] at h
                    obtain ⟨rfl, rfl⟩ := h; rfl
    | case2 b input ih =>
      simp only [undelimit, Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at h
      obtain ⟨p', r', h1, rfl, rfl⟩ := h
      rw [ih h1]; rfl
    | case3 t h1 h2 => rw [undelimit] at h <;> simp_all
  · rintro rfl; exact undelimit_delimit p r

open Classical in
/-- code of the first block -/
private noncomputable def hdN (z : ℕ) : ℕ :=
  if h : ∃ p r : List Bool, z = code (delimit p ++ r) then code h.choose else 0

open Classical in
/-- code of the rest -/
private noncomputable def tlN (z : ℕ) : ℕ :=
  if h : ∃ p r : List Bool, z = code (delimit p ++ r) then code h.choose_spec.choose else 0

private theorem hdN_tlN (p r : List Bool) :
    hdN (code (delimit p ++ r)) = code p ∧ tlN (code (delimit p ++ r)) = code r := by
  have h : ∃ p' r' : List Bool, code (delimit p ++ r) = code (delimit p' ++ r') := ⟨p, r, rfl⟩
  have h1 := h.choose_spec.choose_spec
  have h2 := undelimit_eq.mpr (code_inj h1)
  rw [undelimit_delimit] at h2
  simp only [Option.some.injEq, Prod.mk.injEq] at h2
  unfold hdN tlN
  rw [dite_eq_left h, dite_eq_left h]
  exact ⟨congrArg code h2.1.symm, congrArg code h2.2.symm⟩

private theorem hdN_none {z : ℕ} (h : ¬ ∃ p r : List Bool, z = code (delimit p ++ r)) :
    hdN z = 0 ∧ tlN z = 0 := by
  unfold hdN tlN
  rw [dite_eq_right h, dite_eq_right h]
  exact ⟨rfl, rfl⟩

private theorem blk_iff (z : ℕ) : (∃ p r : List Bool, z = code (delimit p ++ r)) ↔
    ∃ p, p < z + 1 ∧ ∃ r, r < z + 1 ∧ (0 < p ∧ 0 < r ∧ z = dl p r) := by
  constructor
  · rintro ⟨p, r, h⟩
    have h1 := dl_le (code p) (code r)
    have h2 := code_pos p
    have h3 := code_pos r
    rw [← dl_code] at h
    have := h1.2 h2 h3
    exact ⟨code p, by omega, code r, by omega, h2, h3, h⟩
  · rintro ⟨p, _, r, _, hp, hr, h⟩
    obtain ⟨p, rfl⟩ := code_surj p hp
    obtain ⟨r, rfl⟩ := code_surj r hr
    exact ⟨p, r, by rw [h, dl_code]⟩

private theorem hdN_le (z : ℕ) : hdN z ≤ z ∧ tlN z ≤ z := by
  by_cases h : ∃ p r : List Bool, z = code (delimit p ++ r)
  · obtain ⟨p, r, rfl⟩ := h
    rw [(hdN_tlN p r).1, (hdN_tlN p r).2, ← dl_code]
    have h1 := dl_le (code p) (code r)
    exact ⟨h1.2 (code_pos p) (code_pos r), h1.1⟩
  · rw [(hdN_none h).1, (hdN_none h).2]; exact ⟨Nat.zero_le _, Nat.zero_le _⟩

private theorem PS.hdN {a : (ℕ → ℕ) → ℕ} (ha : PS a) : PS fun e => LMu.hdN (a e) := by
  refine PS.comp1 (F := LMu.hdN) (PS.graph (PS.var 0) (PP.congr (p := fun e =>
    (0 < e 0 ∧ ∃ r, r < e 1 + 1 ∧ (0 < r ∧ e 1 = LMu.dl (e 0) r)) ∨ (e 0 = 0 ∧
      ¬ ∃ p, p < e 1 + 1 ∧ ∃ r, r < e 1 + 1 ∧ (0 < p ∧ 0 < r ∧ e 1 = LMu.dl p r))) ?_ fun e => ?_)
      fun e => (hdN_le _).1) ha
  · refine PP.or (PP.and (by pps) (PP.ex (by pps) (PP.and (by pps)
      (PP.eq (by pps) (PS.dl (by pps) (by pps)))))) (PP.and (by pps) (PP.not (PP.ex (by pps)
      (PP.ex (by pps) (PP.and (by pps) (PP.and (by pps) (PP.eq (by pps)
      (PS.dl (by pps) (by pps)))))))))
  · change _ ↔ LMu.hdN (e 1) = e 0
    rw [← blk_iff]
    constructor
    · rintro (⟨h1, r, _, h2, h3⟩ | ⟨h1, h2⟩)
      · obtain ⟨p, hp⟩ := code_surj _ h1
        obtain ⟨r, rfl⟩ := code_surj _ h2
        rw [h3, ← hp, dl_code, (hdN_tlN p r).1]
      · rw [(hdN_none h2).1, h1]
    · intro h
      by_cases h1 : ∃ p r : List Bool, e 1 = code (delimit p ++ r)
      · obtain ⟨p, r, h2⟩ := h1
        rw [h2, (hdN_tlN p r).1] at h
        have h3 := (dl_le (code p) (code r)).1
        rw [dl_code, ← h2] at h3
        exact Or.inl ⟨h ▸ code_pos p, code r, by omega, code_pos r, by rw [← h, dl_code, h2]⟩
      · rw [(hdN_none h1).1] at h
        exact Or.inr ⟨h.symm, h1⟩

private theorem PS.tlN {a : (ℕ → ℕ) → ℕ} (ha : PS a) : PS fun e => LMu.tlN (a e) := by
  refine PS.comp1 (F := LMu.tlN) (PS.graph (PS.var 0) (PP.congr (p := fun e =>
    (0 < e 0 ∧ ∃ p, p < e 1 + 1 ∧ (0 < p ∧ e 1 = LMu.dl p (e 0))) ∨ (e 0 = 0 ∧
      ¬ ∃ p, p < e 1 + 1 ∧ ∃ r, r < e 1 + 1 ∧ (0 < p ∧ 0 < r ∧ e 1 = LMu.dl p r))) ?_ fun e => ?_)
      fun e => (hdN_le _).2) ha
  · refine PP.or (PP.and (by pps) (PP.ex (by pps) (PP.and (by pps)
      (PP.eq (by pps) (PS.dl (by pps) (by pps)))))) (PP.and (by pps) (PP.not (PP.ex (by pps)
      (PP.ex (by pps) (PP.and (by pps) (PP.and (by pps) (PP.eq (by pps)
      (PS.dl (by pps) (by pps)))))))))
  · change _ ↔ LMu.tlN (e 1) = e 0
    rw [← blk_iff]
    constructor
    · rintro (⟨h1, p, _, h2, h3⟩ | ⟨h1, h2⟩)
      · obtain ⟨r, hr⟩ := code_surj _ h1
        obtain ⟨p, rfl⟩ := code_surj _ h2
        rw [h3, ← hr, dl_code, (hdN_tlN p r).2]
      · rw [(hdN_none h2).2, h1]
    · intro h
      by_cases h1 : ∃ p r : List Bool, e 1 = code (delimit p ++ r)
      · obtain ⟨p, r, h2⟩ := h1
        rw [h2, (hdN_tlN p r).2] at h
        have h3 := (dl_le (code p) (code r)).2 (code_pos p) (code_pos r)
        rw [dl_code, ← h2] at h3
        exact Or.inl ⟨h ▸ code_pos r, code p, by omega, code_pos p, by rw [← h, dl_code, h2]⟩
      · rw [(hdN_none h1).2] at h
        exact Or.inr ⟨h.symm, h1⟩

section Syntax
open Cslib.Modal.LinearMuCalculus

/-! ### Parse trees by local equations -/

/-- the local equations of a parse tree at token `i`: `en i` is the end of the subtree at `i`, and
`sc i` is one more than the innermost binder above `i`, or `0`. -/
private def Loq (tk en sc : ℕ → ℕ) (B i : ℕ) : Prop :=
  i < en i ∧ en i ≤ B ∧ sc i ≤ B ∧ (tk i).unpair.1 ≤ 9 ∧
  ((tk i).unpair.1 ≤ 4 → en i = i + 1) ∧
  ((tk i).unpair.1 = 5 ∨ (tk i).unpair.1 = 6 → i + 1 < B ∧ en (i + 1) < B ∧ i + 1 < en (i + 1) ∧
    en i = en (en (i + 1)) ∧ sc (i + 1) = sc i ∧ sc (en (i + 1)) = sc i) ∧
  ((tk i).unpair.1 = 7 → i + 1 < B ∧ en i = en (i + 1) ∧ sc (i + 1) = sc i) ∧
  ((tk i).unpair.1 = 8 ∨ (tk i).unpair.1 = 9 → i + 1 < B ∧ en i = en (i + 1) ∧ sc (i + 1) = i + 1)

private def Arr (tk en sc : ℕ → ℕ) (nt : ℕ) : Prop :=
  0 < nt ∧ en 0 = nt ∧ sc 0 = 0 ∧ ∀ i < nt, Loq tk en sc nt i

/-- the enclosing binder of a binder -/
private def up (sc : ℕ → ℕ) (s : ℕ) : ℕ := if s = 0 then 0 else sc (s - 1)

/-- the syntax read off the arrays -/
private def Sy (tk en sc : ℕ → ℕ) : Syn where
  tg i := (tk i).unpair.1
  ar i := if (tk i).unpair.1 ≤ 1 then (tk i).unpair.2 else
    if (tk i).unpair.1 = 2 then (up sc)^[(tk i).unpair.2] (sc i) - 1 else en (i + 1)

/-- every variable has a binder -/
private def Bnd (tk sc : ℕ → ℕ) (i : ℕ) : Prop :=
  (tk i).unpair.1 = 2 → (up sc)^[(tk i).unpair.2] (sc i) ≠ 0

private def Ch (sc : ℕ → ℕ) (s d : ℕ) (β : ℕ → ℕ) : Prop :=
  ∀ n, (up sc)^[n] s = if n < d then β n + 1 else 0

private theorem up_zero (sc : ℕ → ℕ) (n : ℕ) : (up sc)^[n] 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply', ih]; rfl

private theorem Ch.nil (sc : ℕ → ℕ) (β : ℕ → ℕ) : Ch sc 0 0 β := fun n => by simp [up_zero]

private theorem Ch.cons {sc : ℕ → ℕ} {i d : ℕ} {β : ℕ → ℕ} (h : Ch sc (sc i) d β) :
    Ch sc (i + 1) (d + 1) (fun n => Nat.casesOn n i β) := by
  intro n
  cases n with
  | zero => simp
  | succ n =>
    rw [iterate_succ_apply, show up sc (i + 1) = sc i by simp [up], h n]
    simp

private theorem arr_node {tk en sc : ℕ → ℕ} {nt : ℕ} {toks : List ℕ} (hlen : toks.length = nt)
    (htk : ∀ i (h : i < toks.length), toks[i] = tk i) (hA : ∀ i < nt, Loq tk en sc nt i) :
    ∀ k i, nt - i ≤ k → i < nt → ∃ φ, (∀ f, en i - i ≤ f →
      linearMuParseFuel f (toks.drop i) = some (φ, toks.drop (en i))) ∧
      ∀ d β, Ch sc (sc i) d β → (LinearMuFormula.ClosedAt d φ → Str (Sy tk en sc) φ i (en i) β) ∧
        (LinearMuFormula.ClosedAt d φ ↔ ∀ l, i ≤ l → l < en i → Bnd tk sc l) := by
  intro k
  induction k with
  | zero => intro i h1 h2; omega
  | succ k ih =>
    intro i h1 h2
    obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ := hA i h2
    have hdrop : toks.drop i = tk i :: toks.drop (i + 1) := by
      rw [List.drop_eq_getElem_cons (by omega), htk]
    obtain ⟨t, a, hta⟩ : ∃ t a, (tk i).unpair = (t, a) := ⟨_, _, rfl⟩
    have ht : (tk i).unpair.1 = t := by rw [hta]
    have ha : (tk i).unpair.2 = a := by rw [hta]
    rw [ht] at g4 g5 g6 g7 g8
    have hfuel : ∀ f, en i - i ≤ f → ∃ f', f = f' + 1 ∧ en i - i ≤ f' + 1 := by
      intro f hf
      exact ⟨f - 1, by omega, by omega⟩
    have leaf : ∀ {φ : LinearMuFormula ℕ} {d : ℕ}, t ≤ 4 → t ≠ 2 →
        LinearMuFormula.ClosedAt d φ →
        (LinearMuFormula.ClosedAt d φ ↔ ∀ l, i ≤ l → l < en i → Bnd tk sc l) := by
      intro φ d h h' hc
      refine ⟨fun _ l hl1 hl2 hl3 => ?_, fun _ => hc⟩
      have := g5 h
      obtain rfl : l = i := by omega
      omega
    have un : ∀ {φ ψ : LinearMuFormula ℕ} {d d' : ℕ}, t ≠ 2 → en i = en (i + 1) →
        (LinearMuFormula.ClosedAt d' ψ ↔ LinearMuFormula.ClosedAt d φ) →
        (LinearMuFormula.ClosedAt d φ ↔ ∀ l, i + 1 ≤ l → l < en (i + 1) → Bnd tk sc l) →
        (LinearMuFormula.ClosedAt d' ψ ↔ ∀ l, i ≤ l → l < en i → Bnd tk sc l) := by
      intro φ ψ d d' h h' e1 e2
      rw [e1, e2, h']
      refine ⟨fun h3 l hl1 hl2 => ?_, fun h3 l hl1 hl2 => h3 l (by omega) hl2⟩
      rcases Nat.eq_or_lt_of_le hl1 with rfl | hl
      · intro h4; omega
      · exact h3 l hl hl2
    have bin : ∀ {φ ψ χ : LinearMuFormula ℕ} {d : ℕ}, t ≠ 2 → en i = en (en (i + 1)) →
        i + 1 < en (i + 1) → en (i + 1) < en (en (i + 1)) →
        (LinearMuFormula.ClosedAt d χ ↔ LinearMuFormula.ClosedAt d φ ∧
          LinearMuFormula.ClosedAt d ψ) →
        (LinearMuFormula.ClosedAt d φ ↔ ∀ l, i + 1 ≤ l → l < en (i + 1) → Bnd tk sc l) →
        (LinearMuFormula.ClosedAt d ψ ↔ ∀ l, en (i + 1) ≤ l → l < en (en (i + 1)) →
          Bnd tk sc l) →
        (LinearMuFormula.ClosedAt d χ ↔ ∀ l, i ≤ l → l < en i → Bnd tk sc l) := by
      intro φ ψ χ d h h' h3 h4 e1 e2 e3
      rw [e1, e2, e3, h']
      constructor
      · rintro ⟨h5, h6⟩ l hl1 hl2
        rcases Nat.eq_or_lt_of_le hl1 with rfl | hl
        · intro h4; omega
        · rcases Nat.lt_or_ge l (en (i + 1)) with h7 | h7
          · exact h5 l hl h7
          · exact h6 l h7 hl2
      · exact fun h5 => ⟨fun l hl1 hl2 => h5 l (by omega) (by omega),
          fun l hl1 hl2 => h5 l (by omega) hl2⟩
    have hy : (Sy tk en sc).tg i = t := ht
    rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9
      by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨.atom a, fun f hf => ?_, fun d β _ =>
        ⟨fun _ => ⟨hy, by simp [Sy, hta], g5 (by omega)⟩,
        leaf (by omega) (by omega) trivial⟩⟩
      obtain ⟨f, rfl, _⟩ := hfuel f hf
      rw [hdrop, linearMuParseFuel, hta, g5 (by omega)]
      rfl
    · refine ⟨.natom a, fun f hf => ?_, fun d β _ =>
        ⟨fun _ => ⟨hy, by simp [Sy, hta], g5 (by omega)⟩,
        leaf (by omega) (by omega) trivial⟩⟩
      obtain ⟨f, rfl, _⟩ := hfuel f hf
      rw [hdrop, linearMuParseFuel, hta, g5 (by omega)]
      rfl
    · refine ⟨.var a, fun f hf => ?_, fun d β hch => ⟨fun h5 => ⟨hy, ?_, g5 (by omega)⟩, ?_⟩⟩
      · obtain ⟨f, rfl, _⟩ := hfuel f hf
        rw [hdrop, linearMuParseFuel, hta, g5 (by omega)]
        rfl
      · have h3 := hch a
        rw [ite_eq_left (show a < d from h5)] at h3
        simp [Sy, hta, h3]
      · have h3 := hch a
        rw [g5 (by omega)]
        change a < d ↔ _
        constructor
        · intro h5 l hl1 hl2 _
          obtain rfl : l = i := by omega
          rw [ha, h3, ite_eq_left h5]; omega
        · intro h5
          have := h5 i le_rfl (by omega) ht
          rw [ha, h3] at this
          by_contra h6
          simp [h6] at this
    · refine ⟨.bot, fun f hf => ?_, fun d β _ => ⟨fun _ => ⟨hy, g5 (by omega)⟩,
        leaf (by omega) (by omega) trivial⟩⟩
      obtain ⟨f, rfl, _⟩ := hfuel f hf
      rw [hdrop, linearMuParseFuel, hta, g5 (by omega)]
      rfl
    · refine ⟨.top, fun f hf => ?_, fun d β _ => ⟨fun _ => ⟨hy, g5 (by omega)⟩,
        leaf (by omega) (by omega) trivial⟩⟩
      obtain ⟨f, rfl, _⟩ := hfuel f hf
      rw [hdrop, linearMuParseFuel, hta, g5 (by omega)]
      rfl
    · obtain ⟨b1, b2, b3, b4, b5, b6⟩ := g6 (Or.inl rfl)
      obtain ⟨φ, p1, q1⟩ := ih (i + 1) (by omega) b1
      obtain ⟨ψ, p2, q2⟩ := ih (en (i + 1)) (by omega) b2
      have b7 := (hA _ b2).1
      refine ⟨.and φ ψ, fun f hf => ?_, fun d β hch => ?_⟩
      · obtain ⟨f, rfl, hf'⟩ := hfuel f hf
        rw [hdrop, linearMuParseFuel, hta]
        simp only
        rw [p1 f (by omega)]
        simp only
        rw [p2 f (by omega), b4]
      · obtain ⟨s1, c1⟩ := q1 d β (b5 ▸ hch)
        obtain ⟨s2, c2⟩ := q2 d β (b6 ▸ hch)
        have h3 : (Sy tk en sc).ar i = en (i + 1) := by simp [Sy, hta]
        exact ⟨fun h => ⟨hy, h3 ▸ s1 h.1, by rw [h3, b4]; exact s2 h.2⟩,
          bin (by omega) b4 b3 b7 Iff.rfl c1 c2⟩
    · obtain ⟨b1, b2, b3, b4, b5, b6⟩ := g6 (Or.inr rfl)
      obtain ⟨φ, p1, q1⟩ := ih (i + 1) (by omega) b1
      obtain ⟨ψ, p2, q2⟩ := ih (en (i + 1)) (by omega) b2
      have b7 := (hA _ b2).1
      refine ⟨.or φ ψ, fun f hf => ?_, fun d β hch => ?_⟩
      · obtain ⟨f, rfl, hf'⟩ := hfuel f hf
        rw [hdrop, linearMuParseFuel, hta]
        simp only
        rw [p1 f (by omega)]
        simp only
        rw [p2 f (by omega), b4]
      · obtain ⟨s1, c1⟩ := q1 d β (b5 ▸ hch)
        obtain ⟨s2, c2⟩ := q2 d β (b6 ▸ hch)
        have h3 : (Sy tk en sc).ar i = en (i + 1) := by simp [Sy, hta]
        exact ⟨fun h => ⟨hy, h3 ▸ s1 h.1, by rw [h3, b4]; exact s2 h.2⟩,
          bin (by omega) b4 b3 b7 Iff.rfl c1 c2⟩
    · obtain ⟨b1, b4, b5⟩ := g7 rfl
      obtain ⟨φ, p1, q1⟩ := ih (i + 1) (by omega) b1
      refine ⟨.next φ, fun f hf => ?_, fun d β hch => ?_⟩
      · obtain ⟨f, rfl, hf'⟩ := hfuel f hf
        rw [hdrop, linearMuParseFuel, hta]
        simp only
        rw [p1 f (by omega), b4]
      · obtain ⟨s1, c1⟩ := q1 d β (b5 ▸ hch)
        exact ⟨fun h => ⟨hy, by rw [b4]; exact s1 h⟩, un (by omega) b4 Iff.rfl c1⟩
    · obtain ⟨b1, b4, b5⟩ := g8 (Or.inl rfl)
      obtain ⟨φ, p1, q1⟩ := ih (i + 1) (by omega) b1
      refine ⟨.mu φ, fun f hf => ?_, fun d β hch => ?_⟩
      · obtain ⟨f, rfl, hf'⟩ := hfuel f hf
        rw [hdrop, linearMuParseFuel, hta]
        simp only
        rw [p1 f (by omega), b4]
      · obtain ⟨s1, c1⟩ := q1 (d + 1) _ (b5 ▸ hch.cons)
        exact ⟨fun h => ⟨hy, by rw [b4]; exact s1 h⟩, un (by omega) b4 Iff.rfl c1⟩
    · obtain ⟨b1, b4, b5⟩ := g8 (Or.inr rfl)
      obtain ⟨φ, p1, q1⟩ := ih (i + 1) (by omega) b1
      refine ⟨.nu φ, fun f hf => ?_, fun d β hch => ?_⟩
      · obtain ⟨f, rfl, hf'⟩ := hfuel f hf
        rw [hdrop, linearMuParseFuel, hta]
        simp only
        rw [p1 f (by omega), b4]
      · obtain ⟨s1, c1⟩ := q1 (d + 1) _ (b5 ▸ hch.cons)
        exact ⟨fun h => ⟨hy, by rw [b4]; exact s1 h⟩, un (by omega) b4 Iff.rfl c1⟩

private theorem Loq.congr {tk en sc en' sc' : ℕ → ℕ} {B B' i : ℕ} (h : Loq tk en sc B i)
    (hB : B ≤ B')
    (hi : i < B) (he : ∀ x, i ≤ x → x < B → en' x = en x ∧ sc' x = sc x) : Loq tk en' sc' B' i := by
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ := h
  have e0 := he i le_rfl hi
  refine ⟨by omega, by omega, by omega, g4, fun h => by rw [e0.1]; exact g5 h, fun h => ?_,
    fun h => ?_, fun h => ?_⟩
  · obtain ⟨b1, b2, b3, b4, b5, b6⟩ := g6 h
    have e1 := he (i + 1) (by omega) b1
    have e2 := he (en (i + 1)) (by omega) b2
    rw [e1.1, e1.2, e2.1, e2.2, e0.1, e0.2]
    exact ⟨by omega, by omega, b3, b4, b5, b6⟩
  · obtain ⟨b1, b2, b3⟩ := g7 h
    have e1 := he (i + 1) (by omega) b1
    rw [e1.1, e1.2, e0.1, e0.2]
    exact ⟨by omega, b2, b3⟩
  · obtain ⟨b1, b2, b3⟩ := g8 h
    have e1 := he (i + 1) (by omega) b1
    rw [e1.1, e1.2, e0.1]
    exact ⟨by omega, b2, b3⟩

/-- a successful parse yields the arrays -/
private theorem parse_arr {tk : ℕ → ℕ} {toks : List ℕ}
    (htk : ∀ i (h : i < toks.length), toks[i] = tk i) :
    ∀ f i φ rest, i ≤ toks.length → linearMuParseFuel f (toks.drop i) = some (φ, rest) →
      ∃ j, i < j ∧ j ≤ toks.length ∧ rest = toks.drop j ∧ ∀ s ≤ i, ∃ en sc : ℕ → ℕ, en i = j ∧
        sc i = s ∧ ∀ l, i ≤ l → l < j → Loq tk en sc j l := by
  intro f
  induction f with
  | zero => intro i φ rest _ h; simp [linearMuParseFuel] at h
  | succ f ih =>
    intro i φ rest hi h
    rcases Nat.eq_or_lt_of_le hi with rfl | hi
    · simp [linearMuParseFuel] at h
    have hdrop : toks.drop i = tk i :: toks.drop (i + 1) := by
      rw [List.drop_eq_getElem_cons hi, htk]
    obtain ⟨t, a, hta⟩ : ∃ t a, (tk i).unpair = (t, a) := ⟨_, _, rfl⟩
    have ht : (tk i).unpair.1 = t := by rw [hta]
    rw [hdrop, linearMuParseFuel, hta] at h
    have leaf : t ≤ 4 → ∀ s ≤ i, ∃ en sc : ℕ → ℕ, en i = i + 1 ∧
        sc i = s ∧ ∀ l, i ≤ l → l < i + 1 → Loq tk en sc (i + 1) l := by
      intro h4 s hs
      refine ⟨fun l => l + 1, fun _ => s, rfl, rfl, fun l hl1 hl2 => ?_⟩
      obtain rfl : l = i := by omega
      unfold Loq
      beta_reduce
      rw [ht]
      exact ⟨by omega, by omega, by omega, by omega, fun _ => rfl, fun _ => by omega,
        fun _ => by omega, fun _ => by omega⟩
    have un : ∀ {r : List ℕ} {ψ : LinearMuFormula ℕ}, 7 ≤ t → t ≤ 9 →
        linearMuParseFuel f (toks.drop (i + 1)) = some (ψ, r) →
        ∃ j, i < j ∧ j ≤ toks.length ∧ r = toks.drop j ∧ ∀ s ≤ i, ∃ en sc : ℕ → ℕ, en i = j ∧
        sc i = s ∧ ∀ l, i ≤ l → l < j → Loq tk en sc j l := by
      intro r ψ h7 h9 h1
      obtain ⟨j, j1, j2, j3, j4⟩ := ih (i + 1) ψ r hi h1
      refine ⟨j, by omega, j2, j3, fun s hs => ?_⟩
      obtain ⟨en, sc, e1, e2, e3⟩ := j4 (if t = 7 then s else i + 1) (by split_ifs <;> omega)
      refine ⟨fun l => if l = i then j else en l, fun l => if l = i then s else sc l, by simp,
        by simp, fun l hl1 hl2 => ?_⟩
      rcases Nat.eq_or_lt_of_le hl1 with rfl | hl
      · unfold Loq
        rw [ht]
        simp only [ite_true, Nat.succ_ne_self, ite_false, e1, e2]
        refine ⟨by omega, le_rfl, by omega, h9, fun _ => by omega, fun _ => by omega, fun h => ?_,
          fun h => ?_⟩
        · exact ⟨j1, trivial, by simp [h]⟩
        · exact ⟨j1, trivial, by rw [ite_eq_right (by omega)]⟩
      · refine (e3 l hl hl2).congr le_rfl hl2 fun x hx _ => ?_
        simp only [show x ≠ i by omega, ite_false, and_self]
    have bin : ∀ {r r' : List ℕ} {ψ ψ' : LinearMuFormula ℕ}, t = 5 ∨ t = 6 →
        linearMuParseFuel f (toks.drop (i + 1)) = some (ψ, r) →
        linearMuParseFuel f r = some (ψ', r') →
        ∃ j, i < j ∧ j ≤ toks.length ∧ r' = toks.drop j ∧ ∀ s ≤ i, ∃ en sc : ℕ → ℕ, en i = j ∧
        sc i = s ∧ ∀ l, i ≤ l → l < j → Loq tk en sc j l := by
      intro r r' ψ ψ' h5 h1 h2
      obtain ⟨k, k1, k2, k3, k4⟩ := ih (i + 1) ψ r hi h1
      rw [k3] at h2
      obtain ⟨j, j1, j2, j3, j4⟩ := ih k ψ' r' k2 h2
      refine ⟨j, by omega, j2, j3, fun s hs => ?_⟩
      obtain ⟨en, sc, e1, e2, e3⟩ := k4 s (by omega)
      obtain ⟨en', sc', e1', e2', e3'⟩ := j4 s (by omega)
      refine ⟨fun l => if l = i then j else if l < k then en l else en' l,
        fun l => if l = i then s else if l < k then sc l else sc' l, by simp,
        by simp, fun l hl1 hl2 => ?_⟩
      rcases Nat.eq_or_lt_of_le hl1 with rfl | hl
      · unfold Loq
        rw [ht]
        have n1 : k ≠ i := by omega
        have n2 : ¬ k < k := lt_irrefl k
        simp only [ite_true, Nat.succ_ne_self, ite_false, k1, e1, e2, n1, n2, e1', e2']
        exact ⟨by omega, le_rfl, by omega, by omega, fun _ => by omega,
          fun _ => ⟨by omega, j1, trivial, trivial, trivial, trivial⟩, fun h => by omega,
          fun h => by omega⟩
      · rcases Nat.lt_or_ge l k with hk | hk
        · refine (e3 l hl hk).congr j1.le hk fun x hx hx' => ?_
          simp only [show x ≠ i by omega, hx', ite_false, ite_true, and_self]
        · refine (e3' l hk hl2).congr le_rfl hl2 fun x hx _ => ?_
          simp only [show x ≠ i by omega, show ¬ x < k by omega, ite_false, and_self]
    rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨
      10 ≤ t by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | h10
    iterate 5
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        exact ⟨i + 1, by omega, hi, h.2.symm, leaf (by omega)⟩
    iterate 2
      · simp only at h
        rcases h1 : linearMuParseFuel f (toks.drop (i + 1)) with _ | ⟨ψ, r⟩
        · simp [h1] at h
        · simp only [h1] at h
          rcases h2 : linearMuParseFuel f r with _ | ⟨ψ', r'⟩
          · simp [h2] at h
          · simp only [h2, Option.some.injEq, Prod.mk.injEq] at h
            rw [← h.2]
            exact bin (by omega) h1 h2
    iterate 3
      · simp only at h
        rcases h1 : linearMuParseFuel f (toks.drop (i + 1)) with _ | ⟨ψ, r⟩
        · simp [h1] at h
        · simp only [h1, Option.some.injEq, Prod.mk.injEq] at h
          rw [← h.2]
          exact un (by omega) (by omega) h1
    · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' h10
      simp at h

/-- **Decoding by arrays**. -/
private theorem decode_iff {tk : ℕ → ℕ} {toks : List ℕ}
    (htk : ∀ i (h : i < toks.length), toks[i] = tk i) :
    (∀ en sc, Arr tk en sc toks.length → ∃ φ, linearMuDecodeList toks = some φ ∧
      (LinearMuFormula.Closed φ → ∀ β, Str (Sy tk en sc) φ 0 toks.length β) ∧
      (LinearMuFormula.Closed φ ↔ ∀ l < toks.length, Bnd tk sc l)) ∧
    ((linearMuDecodeList toks).isSome → ∃ en sc, Arr tk en sc toks.length ∧
      ∀ i < toks.length, en i < toks.length + 1 ∧ sc i < toks.length + 1) := by
  constructor
  · rintro en sc ⟨h0, h1, h2, h3⟩
    obtain ⟨φ, p1, p2⟩ := arr_node rfl htk h3 toks.length 0 (by omega) h0
    refine ⟨φ, ?_, fun hc β => ?_, ?_⟩
    · have := p1 (toks.length + 1) (by omega)
      rw [List.drop_zero, h1, List.drop_length] at this
      rw [linearMuDecodeList, this]
    · have := (p2 0 β (by rw [h2]; exact Ch.nil _ _)).1 hc
      rwa [h1] at this
    · have := (p2 0 (fun _ => 0) (by rw [h2]; exact Ch.nil _ _)).2
      rw [h1] at this
      exact this.trans ⟨fun h l hl => h l (Nat.zero_le _) hl, fun h l _ hl => h l hl⟩
  · intro h
    rw [linearMuDecodeList] at h
    rcases h1 : linearMuParseFuel (toks.length + 1) toks with _ | ⟨φ, r⟩
    · simp [h1] at h
    · have h2 : linearMuParseFuel (toks.length + 1) (toks.drop 0) = some (φ, r) := by simpa using h1
      obtain ⟨j, j1, j2, j3, j4⟩ := parse_arr htk _ 0 φ r (Nat.zero_le _) h2
      have h3 : r = [] := by
        rcases r with _ | ⟨c, r⟩
        · rfl
        · simp [h1] at h
      have h4 : j = toks.length := by
        rw [h3] at j3
        have := List.drop_eq_nil_iff.mp j3.symm
        omega
      subst h4
      obtain ⟨en, sc, e1, e2, e3⟩ := j4 0 le_rfl
      exact ⟨en, sc, ⟨j1, e1, e2, fun i hi => e3 i (Nat.zero_le _) hi⟩, fun i hi => by
        have := e3 i (Nat.zero_le _) hi
        exact ⟨Nat.lt_succ_of_le this.2.1, Nat.lt_succ_of_le this.2.2.1⟩⟩

private theorem Str.neg {S : Syn} : ∀ {φ : LinearMuFormula ℕ} {i j : ℕ} {β : ℕ → ℕ}, Str S φ i j β →
    Str ⟨fun i => co.dt (S.tg i), S.ar⟩ (LinearMuFormula.neg φ) i j β := by
  intro φ
  induction φ with
  | atom a | natom a | var n => intro i j β h; exact ⟨by simp [h.1, co], h.2.1, h.2.2⟩
  | bot | top => intro i j β h; exact ⟨by simp [h.1, co], h.2⟩
  | and φ ψ h1 h2 | or φ ψ h1 h2 =>
    intro i j β h; exact ⟨by simp [h.1, co], h1 h.2.1, h2 h.2.2⟩
  | next φ ih | mu φ ih | nu φ ih => intro i j β h; exact ⟨by simp [h.1, co], ih h.2⟩

private theorem closedAt_neg : ∀ {φ : LinearMuFormula ℕ} {d : ℕ},
    LinearMuFormula.ClosedAt d φ → LinearMuFormula.ClosedAt d (LinearMuFormula.neg φ) := by
  intro φ
  induction φ with
  | atom a | natom a | bot | top => intro d _; trivial
  | var n => intro d h; exact h
  | and φ ψ h1 h2 | or φ ψ h1 h2 => intro d h; exact ⟨h1 h.1, h2 h.2⟩
  | next φ ih | mu φ ih | nu φ ih => intro d h; exact ih h

/-- numbers store finite sequences of digits -/
private theorem exists_dg {B : ℕ} : ∀ (n : ℕ) (f : ℕ → ℕ), (∀ i < n, f i < B) →
    ∃ Y < B ^ n, ∀ i < n, dg Y B i = f i := by
  intro n
  induction n with
  | zero => exact fun f _ => ⟨0, by simp, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | succ n ih =>
    intro f hf
    obtain ⟨Y, hY, h⟩ := ih (fun i => f (i + 1)) fun i hi => hf (i + 1) (by omega)
    have h0 := hf 0 (by omega)
    refine ⟨f 0 + B * Y, ?_, fun i hi => ?_⟩
    · calc f 0 + B * Y < B + B * Y := by omega
        _ = B * (Y + 1) := by ring
        _ ≤ B * B ^ n := Nat.mul_le_mul_left _ hY
        _ = _ := by rw [pow_succ, mul_comm]
    · cases i with
      | zero => simp [dg, Nat.mod_eq_of_lt h0]
      | succ i =>
        rw [← h i (by omega), dg, dg, pow_succ, mul_comm (B ^ i), ← Nat.div_div_eq_div_mul,
          Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt h0, zero_add]
end Syntax

section Conf
open Cslib.Modal.LinearMuCalculus

/-! ### Lassos through numbered configurations -/

/-- bit `i` of `b` is one -/
private def bt (b i : ℕ) : Prop := dg b 2 i = 1

/-- position of a triple -/
private def tri (m w i j : ℕ) : ℕ := (w * m + i) * m + j

private theorem tri_dec {m w i j : ℕ} (hi : i < m) (hj : j < m) :
    tri m w i j / m / m = w ∧ tri m w i j / m % m = i ∧ tri m w i j % m = j := by
  have key : ∀ a b : ℕ, b < m → (a * m + b) % m = b ∧ (a * m + b) / m = a := by
    intro a b hb
    rw [Nat.mul_comm a m]
    exact ⟨by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hb],
      by rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hb, add_zero]⟩
  unfold tri
  obtain ⟨h1, h2⟩ := key (w * m + i) j hj
  obtain ⟨h3, h4⟩ := key w i hi
  exact ⟨by rw [h2, h4], by rw [h2, h3], h1⟩

private theorem tri_lt {m w i j : ℕ} (hw : w < m) (hi : i < m) (hj : j < m) : tri m w i j < m ^ 3 :=
    by
  have h1 : w * m + i < m * m := by nlinarith [Nat.mul_le_mul_right m (Nat.succ_le_of_lt hw)]
  unfold tri
  calc _ < m * m * m := by nlinarith [Nat.mul_le_mul_right m (Nat.succ_le_of_lt h1)]
    _ = m ^ 3 := by ring

private def cU (Q c i : ℕ) : Prop := bt (c % Q) i
private def cT (m Q c i : ℕ) : Prop := bt (c % Q) (m + i)
private def cE (m Q c w i j : ℕ) : Prop := bt (c % Q) (2 * m + tri m w i j)
private def cP (m Q c w i j : ℕ) : Prop := bt (c % Q) (2 * m + m * m * m + tri m w i j)

private theorem exists_conf {m Q : ℕ} (hQ : 2 ^ (2 * m + 2 * m ^ 3) ≤ Q) (w0 : ℕ) (u T : ℕ → Prop)
    (E P : ℕ → ℕ → ℕ → Prop) : ∃ c, c < (w0 + 1) * Q ∧ c / Q = w0 ∧
      (∀ i < m, cU Q c i ↔ u i) ∧ (∀ i < m, cT m Q c i ↔ T i) ∧
      (∀ w < m, ∀ i < m, ∀ j < m, cE m Q c w i j ↔ E w i j) ∧
      (∀ w < m, ∀ i < m, ∀ j < m, cP m Q c w i j ↔ P w i j) := by
  let f : ℕ → ℕ := fun k => if k < m then ind (u k) else if k < 2 * m then ind (T (k - m)) else
    if k < 2 * m + m * m * m then ind (E ((k - 2 * m) / m / m) ((k - 2 * m) / m % m)
      ((k - 2 * m) % m)) else
    ind (P ((k - (2 * m + m * m * m)) / m / m) ((k - (2 * m + m * m * m)) / m % m)
      ((k - (2 * m + m * m * m)) % m))
  have hf : ∀ i < 2 * m + 2 * m ^ 3, f i < 2 := by
    intro i _
    simp only [f]
    split_ifs <;> exact Nat.lt_succ_of_le (ind_le _)
  have h3 : m ^ 3 = m * m * m := by ring
  obtain ⟨Y, hY, h⟩ := exists_dg _ f hf
  have hYQ := hY.trans_le hQ
  have hQ0 : 0 < Q := by omega
  have e1 : (w0 * Q + Y) % Q = Y := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hYQ]
  have one : ∀ p : Prop, ind p = 1 ↔ p := fun p => by unfold ind; split_ifs <;> simp_all
  refine ⟨w0 * Q + Y, by rw [Nat.succ_mul]; omega, ?_, fun i hi => ?_, fun i hi => ?_,
    fun w hw i hi j hj => ?_, fun w hw i hi j hj => ?_⟩
  · rw [Nat.mul_comm, Nat.mul_add_div hQ0, Nat.div_eq_of_lt hYQ, add_zero]
  · unfold cU bt
    rw [e1, h i (by omega)]
    simp only [f, hi, ite_true, one]
  · unfold cT bt
    rw [e1, h (m + i) (by omega)]
    simp only [f, show ¬ m + i < m by omega, show m + i < 2 * m by omega, ite_true, ite_false,
      Nat.add_sub_cancel_left, one]
  · unfold cE bt
    have h1 := tri_lt hw hi hj
    have h2 := tri_dec (w := w) hi hj
    rw [e1, h _ (by omega)]
    simp only [f, show ¬ 2 * m + tri m w i j < m by omega,
      show ¬ 2 * m + tri m w i j < 2 * m by omega,
      show 2 * m + tri m w i j < 2 * m + m * m * m by omega, ite_true, ite_false,
      Nat.add_sub_cancel_left, one, h2]
  · unfold cP bt
    have h1 := tri_lt hw hi hj
    have h2 := tri_dec (w := w) hi hj
    rw [e1, h _ (by omega)]
    simp only [f, show ¬ 2 * m + m * m * m + tri m w i j < m by omega,
      show ¬ 2 * m + m * m * m + tri m w i j < 2 * m by omega,
      show ¬ 2 * m + m * m * m + tri m w i j < 2 * m + m * m * m by omega, ite_false,
      Nat.add_sub_cancel_left, one, h2]

variable {S : Syn} {m : ℕ}

private theorem Em.congr {u u' : ℕ → Prop} {i j : ℕ} (h : Em S u i j) (hu : u i ↔ u' i) : Em S u' i
    j := by
  unfold Em at h ⊢
  rwa [← hu]

private theorem Loc.congr {u u' T T' : ℕ → Prop} {E E' : ℕ → ℕ → ℕ → Prop} (h : Loc S m u T E)
    (hu : ∀ i < m, u' i ↔ u i) (hT : ∀ i < m, T' i ↔ T i)
    (hE : ∀ w < m, ∀ i < m, ∀ j < m, E' w i j ↔ E w i j) : Loc S m u' T' E' := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨fun i hi ht => ?_, fun i hi j hj ht he => ?_, fun w hw i hi k hk j hj h he => ?_,
    fun b hb i hi ht h => ?_⟩
  · rw [hu i hi]; exact h1 i hi ((hT i hi).mp ht)
  · have := h2 i hi j hj ((hT i hi).mp ht) (he.congr (hu i hi))
    exact ⟨(hT j hj).mpr this.1, (hE _ (by omega) i hi j hj).mpr this.2⟩
  · exact (hE _ (by omega) i hi j hj).mpr
      (h3 w hw i hi k hk j hj ((hE w hw i hi k hk).mp h) (he.congr (hu k hk)))
  · exact h4 b hb i hi ht ((hE b hb i hi i hi).mp h)

/-- the data of a search for lassos -/
private structure Prb where
  S : Syn
  m : ℕ
  Q : ℕ
  D : ℕ
  Adm : ℕ → ℕ → Prop
  Con : ℕ → (ℕ → Prop) → Prop
  s0 : ℕ

variable (p : Prb)

private def Prb.Good (c : ℕ) : Prop :=
  Loc p.S p.m (cU p.Q c) (cT p.m p.Q c) (cE p.m p.Q c) ∧ p.Con (c / p.Q) (cU p.Q c)

private def Prb.Stp (c c' : ℕ) : Prop :=
  p.Good c' ∧ p.Adm (c / p.Q) (c' / p.Q) ∧ Trn p.S p.m (cT p.m p.Q c) (cP p.m p.Q c) (cU p.Q c')
    (cT p.m p.Q c') (cP p.m p.Q c')

private def Prb.Same (c c' : ℕ) : Prop :=
  c / p.Q = c' / p.Q ∧ ∀ i < p.m, (cU p.Q c i ↔ cU p.Q c' i) ∧ (cT p.m p.Q c i ↔ cT p.m p.Q c' i)

private def Prb.Rch (c c' : ℕ) : Prop :=
  c < p.D * p.Q ∧ c' < p.D * p.Q ∧
    Relation.ReflTransGen (fun x y => x < p.D * p.Q ∧ y < p.D * p.Q ∧ p.Stp x y) c c'

private def Prb.Las : Prop :=
  let B := p.D * p.Q
  ∃ c0 < B, ∃ c1 < B, ∃ d0 < B, ∃ d1 < B, ∃ d2 < B,
    (p.Good c0 ∧ c0 / p.Q = p.s0 ∧ cT p.m p.Q c0 0) ∧ p.Rch c0 c1 ∧ p.Same c1 d0 ∧
    Bas p.m (cT p.m p.Q c1) (cP p.m p.Q d0) ∧ Bas' p.S p.m (cU p.Q c1) (cP p.m p.Q d0) ∧
    p.Stp d0 d1 ∧ p.Rch d1 d2 ∧ p.Same c1 d2 ∧ Idm p.S p.m (cP p.m p.Q d2)

private theorem exists_seq {α : Type*} {r : α → α → Prop} {a b : α}
    (h : Relation.ReflTransGen r a b) :
    ∃ (n : ℕ) (f : ℕ → α), f 0 = a ∧ f n = b ∧ ∀ i < n, r (f i) (f (i + 1)) := by
  induction h with
  | refl => exact ⟨0, fun _ => a, rfl, rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | @tail b c _ h ih =>
    obtain ⟨n, f, h0, h1, h2⟩ := ih
    refine ⟨n + 1, fun i => if i ≤ n then f i else c, by simp [h0], by simp, fun i hi => ?_⟩
    rcases Nat.lt_or_ge i n with h3 | h3
    · simp only [h3.le, show i + 1 ≤ n by omega, ite_true]; exact h2 i h3
    · obtain rfl : i = n := by omega
      simp only [le_rfl, ite_true, show ¬ i + 1 ≤ i by omega, ite_false, h1]; exact h

variable {p}

private theorem las_sound {φ : LinearMuFormula ℕ} {β : ℕ → ℕ} (hs : Str p.S φ 0 p.m β)
    (hc : LinearMuFormula.ClosedAt 0 φ) {Cp : (ℕ → ℕ) → (ℕ → ℕ → Prop) → Prop}
    (hcon : ∀ (π : ℕ → ℕ) (us : ℕ → ℕ → Prop), (∀ q, p.Con (π q) (us q)) → ∃ val, Cp π val ∧
      ∀ q, ∀ i < p.m, (p.S.tg i = 0 ∨ p.S.tg i = 1) → (us q i ↔ val q (p.S.ar i)))
    (h : p.Las) (env : ℕ → ℕ → Prop) :
    ∃ π val, π 0 = p.s0 ∧ (∀ t, p.Adm (π t) (π (t + 1))) ∧ Cp π val ∧ sat val env φ 0 := by
  obtain ⟨c0, _, c1, _, d0, _, d1, _, d2, _, ⟨g0, w0, t0⟩, ⟨_, _, r1⟩, s1, b1, b2, st, ⟨_, _, r2⟩,
    s2, id2⟩ := h
  obtain ⟨n1, f, f0, f1, f2⟩ := exists_seq r1
  obtain ⟨n2, g', g0', g1', g2'⟩ := exists_seq r2
  -- the loop
  let g : ℕ → ℕ := fun r => if r = 0 then d0 else g' (r - 1)
  have gz : g 0 = d0 := rfl
  have ge : g (n2 + 1) = d2 := by simp [g, g1']
  have gs : ∀ r < n2 + 1, p.Stp (g r) (g (r + 1)) := by
    intro r hr
    rcases r with _ | r
    · simpa [g, g0'] using st
    · simpa [g] using (g2' r (by omega)).2.2
  have fg : ∀ i ≤ n1, p.Good (f i) := by
    intro i hi
    rcases i with _ | i
    · rw [f0]; exact g0
    · exact (f2 i (by omega)).2.2.1
  let n := n2 + 1
  have hn : 0 < n := Nat.succ_pos _
  let conf : ℕ → ℕ := fun q => if q < n1 then f q else if (q - n1) % n = 0 then c1
    else g ((q - n1) % n)
  let A : ℕ → ℕ := fun s => n1 + s * n
  have cg : ∀ q, p.Good (conf q) := by
    intro q
    simp only [conf]
    split_ifs with h1 h2
    · exact fg q h1.le
    · rw [← f1]; exact fg n1 le_rfl
    · have h3 := Nat.mod_lt (q - n1) hn
      obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero h2
      rw [hr]
      exact (gs r (by omega)).1
  have same_symm : ∀ {c c'}, p.Same c c' → p.Same c' c := fun h =>
    ⟨h.1.symm, fun i hi => ⟨(h.2 i hi).1.symm, (h.2 i hi).2.symm⟩⟩
  have cr : ∀ s r, r ≤ n → p.Same (conf (A s + r)) (g r) := by
    intro s r hr
    have h1 : ¬ A s + r < n1 := by simp only [A]; omega
    have h2 : (A s + r - n1) % n = r % n := by
      rw [show A s + r - n1 = r + s * n by simp only [A]; omega, Nat.add_mul_mod_self_right]
    simp only [conf, h1, ite_false, h2]
    rcases Nat.eq_or_lt_of_le hr with rfl | hr
    · rw [Nat.mod_self, ite_eq_left rfl]
      change p.Same c1 (g (n2 + 1))
      rw [ge]; exact s2
    · rw [Nat.mod_eq_of_lt hr]
      split_ifs with h3
      · rw [h3, gz]; exact s1
      · exact ⟨rfl, fun i _ => ⟨Iff.rfl, Iff.rfl⟩⟩
  have dec : ∀ q, n1 ≤ q → ∃ s r, r < n ∧ q = A s + r := by
    intro q hq
    refine ⟨(q - n1) / n, (q - n1) % n, Nat.mod_lt _ hn, ?_⟩
    have := Nat.div_add_mod (q - n1) n
    rw [mul_comm] at this
    simp only [A]; omega
  have cn : ∀ q, p.Adm (conf q / p.Q) (conf (q + 1) / p.Q) ∧
      ∀ i < p.m, cT p.m p.Q (conf q) i → p.S.tg i = 7 → i + 1 < p.m →
        cT p.m p.Q (conf (q + 1)) (i + 1) := by
    intro q
    rcases Nat.lt_or_ge q n1 with h1 | h1
    · have h2 : conf (q + 1) = f (q + 1) := by
        rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt h1) with h3 | h3
        · have h3 : q + 1 = n1 := h3
          simp only [conf, h3, lt_irrefl, ite_false, Nat.sub_self, Nat.zero_mod, ite_true, f1]
        · have h3 : q + 1 < n1 := h3
          simp only [conf, h3, ite_true]
      have h3 := (f2 q h1).2.2
      rw [h2, show conf q = f q by simp only [conf, h1, ite_true]]
      exact ⟨h3.2.1, fun i hi ht h7 _ => h3.2.2.1 i hi ht h7⟩
    · obtain ⟨s, r, hr, rfl⟩ := dec q h1
      have e1 := cr s r hr.le
      have e2 := cr s (r + 1) hr
      have h3 := gs r hr
      rw [show A s + r + 1 = A s + (r + 1) by omega, e1.1, e2.1]
      exact ⟨h3.2.1, fun i hi ht h7 h8 => (e2.2 _ h8).2.mpr
        (h3.2.2.1 i hi ((e1.2 i hi).2.mp ht) h7)⟩
  obtain ⟨val, hv1, hv2⟩ := hcon (fun q => conf q / p.Q) (fun q => cU p.Q (conf q))
    fun q => (cg q).2
  have hI := hs.inn hc
  have hm : 0 < p.m := hs.lt
  have h00 : p.Same (conf 0) c0 := by
    rcases Nat.eq_zero_or_pos n1 with h1 | h1
    · have : conf 0 = c1 := by simp [conf, h1]
      rw [this, ← f1, h1, f0]; exact ⟨rfl, fun i _ => ⟨Iff.rfl, Iff.rfl⟩⟩
    · have : conf 0 = c0 := by simp [conf, h1, f0]
      rw [this]; exact ⟨rfl, fun i _ => ⟨Iff.rfl, Iff.rfl⟩⟩
  refine ⟨fun q => conf q / p.Q, val, h00.1.trans w0, fun q => (cn q).1, hv1, ?_⟩
  refine lasso_sound (S := p.S) (σ := fun q => cU p.Q (conf q)) (T := fun q => cT p.m p.Q (conf q))
    (E := fun q => cE p.m p.Q (conf q)) hI (fun q => (cg q).1)
    (fun q i hi ht h7 => (cn q).2 i hi ht h7 ((hI i hi).2.2 (Or.inl h7))) (A := A)
    (strictMono_nat_of_lt_succ fun s => by simp only [A]; rw [Nat.succ_mul]; omega) id2 ?_ hs hc
    ((h00.2 0 hm).2.mpr t0) (fun q i hi _ ht => hv2 q i hi ht)
  intro s i j w hi ht hpe
  have hAs : A (s + 1) = A s + n := by simp only [A]; rw [Nat.succ_mul]; omega
  rcases hpe with ⟨h1, _⟩ | hpe
  · have := (Prod.mk.inj h1).1; omega
  have key := ext_path (S := p.S) (σ := fun q => cU p.Q (conf q)) hI (a := A s) (b := A (s + 1))
    (P := fun q => cP p.m p.Q (g (q - A s))) ?_ ?_ hpe i i le_rfl le_rfl hi hi le_rfl ?_
  · simp only at key
    rw [hAs, Nat.add_sub_cancel_left, min_eq_right hpe.le_left] at key
    change cP p.m p.Q (g (n2 + 1)) w i j at key
    rwa [ge] at key
  · intro q h1 h2 w hw i hi k hk hP h7
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h1
    rw [Nat.add_sub_cancel_left] at hP
    rw [show A s + r + 1 - A s = r + 1 by omega]
    exact (gs r (by omega)).2.2.2.1 w hw i hi k hk hP h7
  · intro q h1 h2 w hw i hi k hk j hj hP he
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h1
    rw [Nat.add_sub_cancel_left] at hP ⊢
    have e1 := cr s r (by omega)
    have he' := he.congr (e1.2 k hk).1
    rcases r with _ | r
    · exact b2 w hw i hi k hk j hj hP (he'.congr (s1.2 k hk).1.symm)
    · exact (gs r (by omega)).2.2.2.2 w hw i hi k hk j hj hP he'
  · simp only [Nat.sub_self]
    have e1 := cr s 0 (Nat.zero_le _)
    exact b1 i hi ((s1.2 i hi).2.mpr ((e1.2 i hi).2.mp ht))

private theorem las_complete {φ : LinearMuFormula ℕ} {β : ℕ → ℕ} (hs : Str p.S φ 0 p.m β)
    (hc : LinearMuFormula.ClosedAt 0 φ) (hQ : 2 ^ (2 * p.m + 2 * p.m ^ 3) ≤ p.Q)
    {Cp : (ℕ → ℕ) → (ℕ → ℕ → Prop) → Prop}
    (hcon : ∀ π val, Cp π val → ∀ q u, (∀ i < p.m, (p.S.tg i = 0 ∨ p.S.tg i = 1) →
      (u i ↔ val q (p.S.ar i))) → p.Con (π q) u)
    (hs0 : p.s0 < p.D) (hD : ∀ w w', p.Adm w w' → w' < p.D) {π : ℕ → ℕ} {val env : ℕ → ℕ → Prop}
    (h0 : π 0 = p.s0) (ha : ∀ t, p.Adm (π t) (π (t + 1))) (hcp : Cp π val) (h : sat val env φ 0) :
    p.Las := by
  have hπ : ∀ t, π t < p.D := by
    intro t
    cases t with
    | zero => rw [h0]; exact hs0
    | succ t => exact hD _ _ (ha t)
  obtain ⟨u, T, E, a, b, hab, t0, hloc, hnx, hu, hl, hut, _, hb1, hb2, htr, hid⟩ :=
    lasso_complete hs hc h (fun t => (⟨π t, hπ t⟩ : Fin p.D))
  have hl' : π a = π b := congrArg Fin.val hl
  choose cf cf1 cf2 cf3 cf4 cf5 cf6 using fun (q : ℕ) (P : ℕ → ℕ → ℕ → Prop) =>
    exists_conf hQ (π q) (u q) (T q) (E q) P
  have cW : ∀ q P, cf q P < p.D * p.Q := fun q P =>
    (cf1 q P).trans_le (Nat.mul_le_mul_right _ (hπ q))
  have good : ∀ q P, p.Good (cf q P) := fun q P =>
    ⟨(hloc q).congr (cf3 q P) (cf4 q P) (cf5 q P), by
      rw [cf2]
      exact hcon π val hcp q _ fun i hi ht => (cf3 q P i hi).trans (hu q i hi ht)⟩
  have hI := hs.inn hc
  have hm : 0 < p.m := hs.lt
  have stp : ∀ q P P', Trn p.S p.m (T q) P (u (q + 1)) (T (q + 1)) P' →
      p.Stp (cf q P) (cf (q + 1) P') := by
    intro q P P' ⟨h1, h2, h3⟩
    refine ⟨good _ _, by rw [cf2, cf2]; exact ha q, fun i hi ht h7 => ?_,
      fun w hw i hi k hk hP h7 => ?_, fun w hw i hi k hk j hj hP he => ?_⟩
    · exact (cf4 _ _ _ ((hI i hi).2.2 (Or.inl h7))).mpr (h1 i hi ((cf4 _ _ _ hi).mp ht) h7)
    · have hk' := (hI k hk).2.2 (Or.inl h7)
      exact (cf6 _ _ _ (by omega) _ hi _ hk').mpr
        (h2 w hw i hi k hk ((cf6 _ _ _ hw _ hi _ hk).mp hP) h7)
    · exact (cf6 _ _ _ (by omega) _ hi _ hj).mpr
        (h3 w hw i hi k hk j hj ((cf6 _ _ _ hw _ hi _ hk).mp hP) (he.congr (cf3 _ _ _ hk)))
  have chain : ∀ (Pf : ℕ → ℕ → ℕ → ℕ → Prop) (l r : ℕ), l ≤ r →
      (∀ q, l ≤ q → q < r → Trn p.S p.m (T q) (Pf q) (u (q + 1)) (T (q + 1)) (Pf (q + 1))) →
      p.Rch (cf l (Pf l)) (cf r (Pf r)) := by
    intro Pf l r hlr hq
    refine ⟨cW _ _, cW _ _, ?_⟩
    induction r, hlr using Nat.le_induction with
    | base => exact .refl
    | succ r hr ih =>
      exact (ih fun q h1 h2 => hq q h1 (by omega)).tail
        ⟨cW _ _, cW _ _, stp r _ _ (hq r hr (by omega))⟩
  have same : ∀ q q' P P', π q = π q' → (∀ i < p.m, (u q i ↔ u q' i) ∧ (T q i ↔ T q' i)) →
      p.Same (cf q P) (cf q' P') := by
    intro q q' P P' h1 h2
    refine ⟨by rw [cf2, cf2, h1], fun i hi => ⟨?_, ?_⟩⟩
    · exact (cf3 _ _ _ hi).trans ((h2 i hi).1.trans (cf3 _ _ _ hi).symm)
    · exact (cf4 _ _ _ hi).trans ((h2 i hi).2.trans (cf4 _ _ _ hi).symm)
  let F : ℕ → ℕ → ℕ → ℕ → Prop := fun _ _ _ _ => True
  let G : ℕ → ℕ → ℕ → ℕ → Prop := fun q => Prf p.S u T a q
  refine ⟨cf 0 (F 0), cW _ _, cf a (F a), cW _ _, cf a (G a), cW _ _, cf (a + 1) (G (a + 1)),
    cW _ _, cf b (G b), cW _ _, ⟨good _ _, by rw [cf2, h0], (cf4 _ _ _ hm).mpr t0⟩,
    chain F 0 a (Nat.zero_le _) fun q _ _ => ⟨hnx q, fun _ _ _ _ _ _ _ _ => trivial,
      fun _ _ _ _ _ _ _ _ _ _ => trivial⟩, same _ _ _ _ rfl fun i _ => ⟨Iff.rfl, Iff.rfl⟩,
    fun i hi ht => ?_, fun w hw i hi k hk j hj hP he => ?_, stp a _ _ (htr a le_rfl),
    chain G (a + 1) b hab fun q hq _ => htr q (by omega), same _ _ _ _ hl' hut, ?_, ?_⟩
  · exact (cf6 _ _ _ hi _ hi _ hi).mpr (hb1 i hi ((cf4 _ _ _ hi).mp ht))
  · exact (cf6 _ _ _ (by omega) _ hi _ hj).mpr
      (hb2 w hw i hi k hk j hj ((cf6 _ _ _ hw _ hi _ hk).mp hP) (he.congr (cf3 _ _ _ hk)))
  · intro w hw v hv i hi k hk j hj h1 h2
    exact (cf6 _ _ _ (by omega) _ hi _ hj).mpr
      (hid.1 w hw v hv i hi k hk j hj ((cf6 _ _ _ hw _ hi _ hk).mp h1)
        ((cf6 _ _ _ hv _ hk _ hj).mp h2))
  · intro b hb k hk h8 h1
    exact hid.2 b hb k hk h8 ((cf6 _ _ _ hb _ hk _ hk).mp h1)

end Conf

section Member

private theorem PS.min {a b : (ℕ → ℕ) → ℕ} (ha : PS a) (hb : PS b) : PS fun e => Min.min (a e) (b e)
    := by
  classical
  exact (PS.ite (PP.le ha hb) ha hb).congr fun e => by simp only [min_def]

section
variable {a b c d f g : (ℕ → ℕ) → ℕ}

private theorem PP.bt (ha : PS a) (hb : PS b) : PP fun e => LMu.bt (a e) (b e) :=
  PP.eq (PS.dg ha (PS.const 2) hb) (PS.const 1)

private theorem PP.cU (ha : PS a) (hb : PS b) (hc : PS c) : PP fun e => LMu.cU (a e) (b e) (c e) :=
  PP.bt (hb.mod ha) hc

private theorem PP.cT (ha : PS a) (hb : PS b) (hc : PS c) (hd : PS d) :
    PP fun e => LMu.cT (a e) (b e) (c e) (d e) := PP.bt (hc.mod hb) (ha.add hd)

private theorem PP.cE (ha : PS a) (hb : PS b) (hc : PS c) (hd : PS d) (hf : PS f) (hg : PS g) :
    PP fun e => LMu.cE (a e) (b e) (c e) (d e) (f e) (g e) :=
  PP.bt (hc.mod hb) (((PS.const 2).mul ha).add ((((hd.mul ha).add hf).mul ha).add hg))

private theorem PP.cP (ha : PS a) (hb : PS b) (hc : PS c) (hd : PS d) (hf : PS f) (hg : PS g) :
    PP fun e => LMu.cP (a e) (b e) (c e) (d e) (f e) (g e) :=
  PP.bt (hc.mod hb) ((((PS.const 2).mul ha).add ((ha.mul ha).mul ha)).add
    ((((hd.mul ha).add hf).mul ha).add hg))
end

/-- the search for lassos is in polynomial space -/
private theorem PP.las {p : (ℕ → ℕ) → Prb} (htg : PS fun e => (p (tl e)).S.tg (e 0))
    (har : PS fun e => (p (tl e)).S.ar (e 0)) (hm : PS fun e => (p e).m) (hQ : PS fun e => (p e).Q)
    (hD : PS fun e => (p e).D) (hs : PS fun e => (p e).s0)
    (hA : PP fun e => (p (tl (tl e))).Adm (e 0) (e 1))
    (hC : PP fun e => (p (tl (tl e))).Con (e 0) (LMu.cU (p (tl (tl e))).Q (e 1))) :
    PP fun e => (p e).Las := by
  have gtg : ∀ {a : (ℕ → ℕ) → ℕ} {c : (ℕ → ℕ) → ℕ → ℕ}, PS a → (∀ i, PS fun e => c e i) →
      PS fun e => (p (c e)).S.tg (a e) := fun ha hc =>
    PS.app (F := fun x e => (p e).S.tg x) htg ha hc
  have gar : ∀ {a : (ℕ → ℕ) → ℕ} {c : (ℕ → ℕ) → ℕ → ℕ}, PS a → (∀ i, PS fun e => c e i) →
      PS fun e => (p (c e)).S.ar (a e) := fun ha hc =>
    PS.app (F := fun x e => (p e).S.ar x) har ha hc
  have gm : ∀ {c : (ℕ → ℕ) → ℕ → ℕ}, (∀ i, PS fun e => c e i) → PS fun e => (p (c e)).m :=
    fun hc => PS.app0 (F := fun e => (p e).m) hm hc
  have gQ : ∀ {c : (ℕ → ℕ) → ℕ → ℕ}, (∀ i, PS fun e => c e i) → PS fun e => (p (c e)).Q :=
    fun hc => PS.app0 (F := fun e => (p e).Q) hQ hc
  have gD : ∀ {c : (ℕ → ℕ) → ℕ → ℕ}, (∀ i, PS fun e => c e i) → PS fun e => (p (c e)).D :=
    fun hc => PS.app0 (F := fun e => (p e).D) hD hc
  have gs : ∀ {c : (ℕ → ℕ) → ℕ → ℕ}, (∀ i, PS fun e => c e i) → PS fun e => (p (c e)).s0 :=
    fun hc => PS.app0 (F := fun e => (p e).s0) hs hc
  have gA : ∀ {a b : (ℕ → ℕ) → ℕ} {c : (ℕ → ℕ) → ℕ → ℕ}, PS a → PS b →
      (∀ i, PS fun e => c e i) → PP fun e => (p (c e)).Adm (a e) (b e) := fun ha hb hc =>
    PS.app2 (F := fun x y e => ind ((p e).Adm x y)) hA ha hb hc
  have gC : ∀ {a b : (ℕ → ℕ) → ℕ} {c : (ℕ → ℕ) → ℕ → ℕ}, PS a → PS b →
      (∀ i, PS fun e => c e i) → PP fun e => (p (c e)).Con (a e) (LMu.cU (p (c e)).Q (b e)) :=
    fun ha hb hc => PS.app2 (F := fun x y e => ind ((p e).Con x (LMu.cU (p e).Q y))) hC ha hb hc
  have hG : PP fun e => (p (tl e)).Good (e 0) := by
    unfold Prb.Good Loc Em
    ppw [gC, gtg, gar, gm, gQ, PP.cU, PP.cT, PP.cE, PS.min]
  have gG : ∀ {a : (ℕ → ℕ) → ℕ} {c : (ℕ → ℕ) → ℕ → ℕ}, PS a → (∀ i, PS fun e => c e i) →
      PP fun e => (p (c e)).Good (a e) := fun ha hc =>
    PS.app (F := fun x e => ind ((p e).Good x)) hG ha hc
  have hS : PP fun e => (p (tl (tl e))).Stp (e 0) (e 1) := by
    unfold Prb.Stp Trn Em
    ppw [gG, gA, gtg, gar, gm, gQ, PP.cU, PP.cT, PP.cP, PS.min]
  have gS : ∀ {a b : (ℕ → ℕ) → ℕ} {c : (ℕ → ℕ) → ℕ → ℕ}, PS a → PS b →
      (∀ i, PS fun e => c e i) → PP fun e => (p (c e)).Stp (a e) (b e) := fun ha hb hc =>
    PS.app2 (F := fun x y e => ind ((p e).Stp x y)) hS ha hb hc
  have hR : PP fun e => (p (tl (tl e))).Rch (e 0) (e 1) := by
    unfold Prb.Rch
    exact PP.reach (R := fun e x y => (p (tl (tl e))).Stp x y)
      (W := fun e => (p (tl (tl e))).D * (p (tl (tl e))).Q) (a := fun e => e 0)
      (b := fun e => e 1) (gS (PS.var 0) (PS.var 1) (fun i => PS.var (i + 1 + 1 + 1 + 1)))
      ((gD fun i => PS.var (i + 1 + 1)).mul (gQ fun i => PS.var (i + 1 + 1))) (PS.var 0) (PS.var 1)
  have gR : ∀ {a b : (ℕ → ℕ) → ℕ} {c : (ℕ → ℕ) → ℕ → ℕ}, PS a → PS b →
      (∀ i, PS fun e => c e i) → PP fun e => (p (c e)).Rch (a e) (b e) := fun ha hb hc =>
    PS.app2 (F := fun x y e => ind ((p e).Rch x y)) hR ha hb hc
  unfold Prb.Las Prb.Same Bas Bas' Idm Em
  ppw [gR, gG, gS, gtg, gar, gm, gQ, gD, gs, PP.cU, PP.cT, PP.cP, PS.min]

end Member

section Decode
open MetaMathlibExt.BitstringEncoding Computability

/-! ### Decoding on numbers -/

/-- the number written in a block -/
private def dcN (c : ℕ) : ℕ :=
  if c ≤ 1 then 0 else if 2 ^ c.size / 2 ≤ 2 * (c - 2 ^ c.size / 2) then c - 2 ^ c.size / 2 else c

private theorem code_eq (l : List Bool) : code l = vl l + 2 ^ l.length := by
  rw [code, vl_append]; simp [vl]

private theorem decodePosNum_eq (l : List Bool) : ((decodePosNum l : PosNum) : ℕ) =
    if 2 ^ l.length ≤ 2 * vl l then vl l else vl l + 2 ^ l.length := by
  induction l with
  | nil => simp [decodePosNum, vl]
  | cons b l ih =>
    cases b
    · rw [decodePosNum, PosNum.cast_bit0, ih]
      simp only [vl, List.length_cons, pow_succ, Bool.toNat_false]
      split_ifs <;> omega
    · rw [decodePosNum]
      by_cases h : l = []
      · subst h; simp [vl]
      · rw [ite_eq_right h, PosNum.cast_bit1, ih]
        obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (mt List.length_eq_zero_iff.mp h)
        simp only [vl, List.length_cons, hn, Nat.succ_eq_add_one, pow_succ, Bool.toNat_true]
        split_ifs <;> omega

private theorem dcN_code (l : List Bool) : dcN (code l) = decodeNat l := by
  have h1 : 2 ^ (code l).size / 2 = 2 ^ l.length := by rw [size_code, pow_succ]; omega
  have h0 := code_pos l
  unfold dcN
  rw [h1, code_eq, Nat.add_sub_cancel]
  rcases l with _ | ⟨b, l⟩
  · simp [vl, decodeNat, decodeNum]
  · have h2 : 2 ≤ 2 ^ (b :: l).length := by
      rw [List.length_cons, pow_succ]; have := Nat.one_le_two_pow (n := l.length); omega
    rw [ite_eq_right (by omega), ← decodePosNum_eq]
    simp [decodeNat, decodeNum]

private theorem PS.dcN {a : (ℕ → ℕ) → ℕ} (ha : PS a) : PS fun e => LMu.dcN (a e) := by
  have h : PS fun e => 2 ^ (a e).size / 2 := (PS.powsz (PS.const 2) ha).div (PS.const 2)
  unfold LMu.dcN
  exact PS.ite (PP.le ha (PS.const 1)) (PS.const 0)
    (PS.ite (PP.le h ((PS.const 2).mul (ha.sub h))) (ha.sub h) ha)

/-- the `i`-th block of a list -/
private noncomputable def it (z i : ℕ) : ℕ := hdN (tlN^[i] z)

/-- `z` codes a list of `n` blocks -/
private def Lst (z n : ℕ) : Prop := tlN^[n] z = 1

private theorem tlN_le (z i : ℕ) : tlN^[i] z ≤ z := by
  induction i with
  | zero => exact le_rfl
  | succ i ih => rw [iterate_succ_apply']; exact (hdN_le _).2.trans ih

private theorem PS.tlI {a b : (ℕ → ℕ) → ℕ} (ha : PS a) (hb : PS b) :
    PS fun e => LMu.tlN^[b e] (a e) :=
  PS.iterate (H := fun x _ => LMu.tlN x) ha hb (PS.tlN (PS.var 0)) (VB.of ha)
    fun _ _ _ => Nat.size_le_size (tlN_le _ _)

private theorem PS.it {a b : (ℕ → ℕ) → ℕ} (ha : PS a) (hb : PS b) : PS fun e => LMu.it (a e) (b e)
    :=
  PS.hdN (PS.tlI ha hb)

private theorem PP.lst {a b : (ℕ → ℕ) → ℕ} (ha : PS a) (hb : PS b) : PP fun e => Lst (a e) (b e) :=
  PP.eq (PS.tlI ha hb) (PS.const 1)

private theorem blocks_eq {x : List Bool} {ps : List (List Bool)} :
    undelimitBlocks x = some ps ↔ x = (ps.map delimit).flatten := by
  have key : ∀ f x ps, undelimitBlocksAux f x = some ps → x = (ps.map delimit).flatten := by
    intro f
    induction f with
    | zero =>
      intro x ps h
      rcases x with _ | ⟨b, x⟩
      · obtain rfl : [] = ps := Option.some.inj h
        rfl
      · exact absurd h (by simp [undelimitBlocksAux])
    | succ f ih =>
      intro x ps h
      rcases x with _ | ⟨b, x⟩
      · obtain rfl : [] = ps := Option.some.inj h
        rfl
      · rw [undelimitBlocksAux, Option.bind_eq_some_iff] at h
        · obtain ⟨⟨p, r⟩, h1, h2⟩ := h
          rw [Option.map_eq_some_iff] at h2
          obtain ⟨qs, h2, rfl⟩ := h2
          obtain rfl : r = _ := ih _ _ h2
          rw [undelimit_eq.mp h1]; simp
        · simp
  exact ⟨key _ _ _, by rintro rfl; exact undelimitBlocks_flatten_delimit ps⟩

private theorem tl_flat (ps : List (List Bool)) (i : ℕ) (hi : i ≤ ps.length) :
    tlN^[i] (code (ps.map delimit).flatten) = code ((ps.drop i).map delimit).flatten := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [iterate_succ_apply', ih (by omega), List.drop_eq_getElem_cons (show i < ps.length from hi),
      List.map_cons, List.flatten_cons, (hdN_tlN _ _).2]

private theorem it_flat (ps : List (List Bool)) (i : ℕ) (hi : i < ps.length) :
    it (code (ps.map delimit).flatten) i = code ps[i] := by
  rw [it, tl_flat ps i hi.le, List.drop_eq_getElem_cons hi, List.map_cons, List.flatten_cons,
    (hdN_tlN _ _).1]

private theorem lst_iff {x : List Bool} {n : ℕ} :
    Lst (code x) n ↔ ∃ ps : List (List Bool), x = (ps.map delimit).flatten ∧ ps.length = n := by
  constructor
  · induction n generalizing x with
    | zero => intro h; exact ⟨[], code_inj h, rfl⟩
    | succ n ih =>
      intro h
      rw [Lst, iterate_succ_apply] at h
      by_cases h1 : ∃ p r : List Bool, code x = code (delimit p ++ r)
      · obtain ⟨p, r, h2⟩ := h1
        rw [h2, (hdN_tlN p r).2] at h
        obtain ⟨ps, rfl, rfl⟩ := ih h
        exact ⟨p :: ps, by rw [code_inj h2]; simp, rfl⟩
      · rw [(hdN_none h1).2] at h
        have := tlN_le 0 n
        omega
  · rintro ⟨ps, rfl, rfl⟩
    rw [Lst, tl_flat ps _ le_rfl]; simp [code_nil]

private theorem lst_lt {x : List Bool} {n : ℕ} (h : Lst (code x) n) : n + 1 ≤ (code x).size := by
  obtain ⟨ps, rfl, rfl⟩ := lst_iff.mp h
  rw [size_code]
  exact Nat.succ_le_succ (length_le_length_flatten_delimit ps)

private theorem mapM_iff {α β : Type} {f : α → Option β} : ∀ {ps : List α} {l : List β},
    ps.mapM f = some l ↔ ps.length = l.length ∧
      ∀ i (h : i < ps.length) (h' : i < l.length), f ps[i] = some l[i] := by
  intro ps
  induction ps with
  | nil => intro l; cases l <;> simp
  | cons a ps ih =>
    intro l
    rw [List.mapM_cons]
    cases l with
    | nil => simp [Option.bind_eq_some_iff]
    | cons b l =>
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
        List.cons.injEq, List.length_cons, Nat.add_right_cancel_iff]
      constructor
      · rintro ⟨b', h1, l', h2, rfl, rfl⟩
        obtain ⟨h3, h4⟩ := ih.mp h2
        refine ⟨h3, fun i h h' => ?_⟩
        cases i with
        | zero => exact h1
        | succ i => exact h4 i (by simpa using h) (by simpa using h')
      · rintro ⟨h3, h4⟩
        exact ⟨b, h4 0 (by simp) (by simp), l, ih.mpr ⟨h3, fun i h h' =>
          h4 (i + 1) (by simpa using h) (by simpa using h')⟩, rfl, rfl⟩

private theorem listDec {α : Type} [MetaMathlibExt.BitstringEncoding α] {x : List Bool} {l : List α}
    :
    bitDecode (α := List α) x = some l ↔ Lst (code x) l.length ∧
      ∀ i (h : i < l.length), ∃ b, it (code x) i = code b ∧ bitDecode b = some l[i] := by
  change (undelimitBlocks x).bind (fun ps => ps.mapM bitDecode) = some l ↔ _
  rw [Option.bind_eq_some_iff]
  constructor
  · rintro ⟨ps, h1, h2⟩
    rw [blocks_eq] at h1
    obtain ⟨h3, h4⟩ := mapM_iff.mp h2
    subst h1
    exact ⟨lst_iff.mpr ⟨ps, rfl, h3⟩, fun i h => ⟨ps[i], it_flat ps i (by omega), h4 i _ h⟩⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨ps, rfl, h3⟩ := lst_iff.mp h1
    refine ⟨ps, blocks_eq.mpr rfl, mapM_iff.mpr ⟨h3, fun i h h' => ?_⟩⟩
    obtain ⟨b, h4, h5⟩ := h2 i h'
    rw [it_flat ps i h] at h4
    rw [code_inj h4]; exact h5

private theorem listDec_ex {α : Type} [MetaMathlibExt.BitstringEncoding α] {x : List Bool} {n : ℕ}
    (h : Lst (code x) n) (h' : ∀ i < n, ∃ b, it (code x) i = code b ∧
      ∃ a : α, bitDecode b = some a) : ∃ l : List α, bitDecode x = some l ∧ l.length = n := by
  choose! b h1 a h2 using h'
  refine ⟨List.ofFn fun i : Fin n => a i i.2, listDec.mpr ⟨by simpa using h, fun i hi => ?_⟩,
    by simp⟩
  have hi' : i < n := by simpa using hi
  exact ⟨b i, h1 i hi', by rw [h2 i hi']; simp⟩

private theorem natDec (b : List Bool) : bitDecode (α := ℕ) b = some (dcN (code b)) := by
  rw [dcN_code]; rfl

private theorem it_code {x : List Bool} {n i : ℕ} (h : Lst (code x) n) (hi : i < n) :
    ∃ b, it (code x) i = code b := by
  obtain ⟨ps, rfl, rfl⟩ := lst_iff.mp h
  exact ⟨_, it_flat ps i hi⟩

private theorem natsDec_ex {x : List Bool} {n : ℕ} (h : Lst (code x) n) :
    ∃ l : List ℕ, bitDecode x = some l ∧ l.length = n ∧
      ∀ i (h : i < l.length), l[i] = dcN (it (code x) i) := by
  obtain ⟨l, h1, h2⟩ := listDec_ex (α := ℕ) h fun i hi => by
    obtain ⟨b, hb⟩ := it_code h hi
    exact ⟨b, hb, _, natDec b⟩
  refine ⟨l, h1, h2, fun i hi => ?_⟩
  obtain ⟨b, h3, h4⟩ := (listDec.mp h1).2 i hi
  rw [natDec] at h4
  rw [h3]; exact (Option.some.inj h4).symm

private theorem lst_uniq {x : List Bool} {n n' : ℕ} (h : Lst (code x) n) (h' : Lst (code x) n') :
    n = n' := by
  obtain ⟨l, h1, h2, _⟩ := natsDec_ex h
  obtain ⟨l', h1', h2', _⟩ := natsDec_ex h'
  rw [h1] at h1'
  rw [← h2, ← h2', Option.some.inj h1']

private theorem pairDec {α β : Type} [MetaMathlibExt.BitstringEncoding α]
    [MetaMathlibExt.BitstringEncoding β] {x : List Bool} {a : α} {b : β} :
    bitDecode (α := α × β) x = some (a, b) ↔
      ∃ p r, x = delimit p ++ r ∧ bitDecode p = some a ∧ bitDecode r = some b := by
  constructor
  · intro h
    change (match undelimit x with
      | none => none
      | some (block, rest) => match bitDecode (α := α) block, bitDecode (α := β) rest with
        | some a, some b => some (a, b)
        | _, _ => none) = some (a, b) at h
    rcases h1 : undelimit x with _ | ⟨p, r⟩
    · simp [h1] at h
    · rw [h1] at h
      simp only at h
      rcases h2 : bitDecode (α := α) p with _ | a'
      · simp [h2] at h
      · rcases h3 : bitDecode (α := β) r with _ | b'
        · simp [h2, h3] at h
        · simp only [h2, h3, Option.some.injEq, Prod.mk.injEq] at h
          exact ⟨p, r, undelimit_eq.mp h1, h.1 ▸ h2, h.2 ▸ h3⟩
  · rintro ⟨p, r, rfl, h1, h2⟩
    change (match undelimit (delimit p ++ r) with
      | none => none
      | some (block, rest) => match bitDecode (α := α) block, bitDecode (α := β) rest with
        | some a, some b => some (a, b)
        | _, _ => none) = some (a, b)
    rw [undelimit_delimit]
    simp only [h1, h2]

private theorem split_code {x : List Bool} (h : tlN (code x) ≠ 0) :
    ∃ p r, x = delimit p ++ r ∧ hdN (code x) = code p ∧ tlN (code x) = code r := by
  by_cases h1 : ∃ p r : List Bool, code x = code (delimit p ++ r)
  · obtain ⟨p, r, h2⟩ := h1
    obtain rfl := code_inj h2
    exact ⟨p, r, rfl, hdN_tlN p r⟩
  · exact absurd (hdN_none h1).2 h

end Decode

section Assemble
open Cslib.Modal.LinearMuCalculus MetaMathlibExt.BitstringEncoding

/-! ### The membership predicates -/

private theorem PS.pair {a b : (ℕ → ℕ) → ℕ} (ha : PS a) (hb : PS b) : PS fun e => Nat.pair (a e)
    (b e) := by
  unfold Nat.pair
  exact PS.ite (PP.lt ha hb) ((hb.mul hb).add ha) (((ha.mul ha).add ha).add hb)

private theorem PS.fst {a : (ℕ → ℕ) → ℕ} (ha : PS a) : PS fun e => (a e).unpair.1 := by
  refine PS.comp1 (F := fun n => n.unpair.1) (PS.graph (PS.var 0) (PP.congr (p := fun e =>
    ∃ b, b < e 1 + 1 ∧ Nat.pair (e 0) b = e 1) (PP.ex (PS.var 1).succ
      (PP.eq (PS.pair (PS.var 1) (PS.var 0)) (PS.var 2))) fun e => ?_)
      fun e => Nat.unpair_left_le _) ha
  constructor
  · rintro ⟨b, _, h⟩; change (e 1).unpair.1 = _; rw [← h, Nat.unpair_pair]
  · intro h
    change (e 1).unpair.1 = _ at h
    exact ⟨(e 1).unpair.2, Nat.lt_succ_of_le (Nat.unpair_right_le _), by rw [← h, Nat.pair_unpair]⟩

private theorem PS.snd {a : (ℕ → ℕ) → ℕ} (ha : PS a) : PS fun e => (a e).unpair.2 := by
  refine PS.comp1 (F := fun n => n.unpair.2) (PS.graph (PS.var 0) (PP.congr (p := fun e =>
    ∃ b, b < e 1 + 1 ∧ Nat.pair b (e 0) = e 1) (PP.ex (PS.var 1).succ
      (PP.eq (PS.pair (PS.var 0) (PS.var 1)) (PS.var 2))) fun e => ?_)
      fun e => Nat.unpair_right_le _) ha
  constructor
  · rintro ⟨b, _, h⟩; change (e 1).unpair.2 = _; rw [← h, Nat.unpair_pair]
  · intro h
    change (e 1).unpair.2 = _ at h
    exact ⟨(e 1).unpair.1, Nat.lt_succ_of_le (Nat.unpair_left_le _), by rw [← h, Nat.pair_unpair]⟩

private theorem PS.comp4 {F : ℕ → ℕ → ℕ → ℕ → ℕ} (hF : PS fun e => F (e 0) (e 1) (e 2) (e 3))
    {a b c d : (ℕ → ℕ) → ℕ} (ha : PS a) (hb : PS b) (hc : PS c) (hd : PS d) :
    PS fun e => F (a e) (b e) (c e) (d e) :=
  hF.subst (a := fun i => match i with | 0 => a | 1 => b | 2 => c | _ => d) (by
    intro i
    rcases i with _ | _ | _ | i
    · exact ha
    · exact hb
    · exact hc
    · exact hd)

private theorem dg_le (Y B i : ℕ) : dg Y B i ≤ Y := (Nat.mod_le _ _).trans (Nat.div_le_self _ _)

private theorem PS.ups {a b c d : (ℕ → ℕ) → ℕ} (ha : PS a) (hb : PS b) (hc : PS c) (hd : PS d) :
    PS fun e => (up (LMu.dg (a e) (b e)))^[c e] (d e) := by
  refine PS.comp4 (F := fun a b c d => (up (LMu.dg a b))^[c] d) ?_ ha hb hc hd
  refine PS.iterate (g := fun e => e 3) (c := fun e => e 2)
    (H := fun x e => up (LMu.dg (e 0) (e 1)) x) (PS.var 3) (PS.var 2) ?_
    ((VB.of (PS.var 3)).add (VB.of (PS.var 0))) fun e j _ => ?_
  · unfold up
    exact PS.ite (PP.eq (PS.var 0) (PS.const 0)) (PS.const 0)
      (PS.dg (PS.var 1) (PS.var 2) (PS.var 0).pred)
  · have h : (up (LMu.dg (e 0) (e 1)))^[j] (e 3) ≤ e 3 ∨ (up (LMu.dg (e 0) (e 1)))^[j] (e 3) ≤ e 0
      := by
      cases j with
      | zero => exact Or.inl le_rfl
      | succ j =>
        right
        rw [iterate_succ_apply']
        unfold up
        split_ifs
        · exact Nat.zero_le _
        · exact dg_le _ _ _
    rcases h with h | h
    · exact (Nat.size_le_size h).trans (Nat.le_add_right _ _)
    · exact (Nat.size_le_size h).trans (Nat.le_add_left _ _)

private theorem PS.dt {a : (ℕ → ℕ) → ℕ} (ha : PS a) : PS fun e => co.dt (a e) := by
  dsimp only [co]
  refine PS.ite (PP.lt ha (PS.const 5)) ?_ ?_ <;>
    repeat' first | exact ha | exact PS.const _ | refine PS.ite (PP.eq ha (PS.const _)) ?_ ?_

/-- token `i` of the list coded by `T` -/
private noncomputable def tkN (T i : ℕ) : ℕ := dcN (it T i)

private theorem PS.tkN {a b : (ℕ → ℕ) → ℕ} (ha : PS a) (hb : PS b) : PS fun e => LMu.tkN (a e) (b e)
    :=
  PS.dcN (PS.it ha hb)

/-- the syntax read off numbers; `b = 1` negates -/
private noncomputable def syB (b T nt Ye Ys : ℕ) : Syn where
  tg i := if b = 0 then (tkN T i).unpair.1 else co.dt (tkN T i).unpair.1
  ar i := if (tkN T i).unpair.1 ≤ 1 then (tkN T i).unpair.2 else
    if (tkN T i).unpair.1 = 2 then (up (dg Ys (nt + 1)))^[(tkN T i).unpair.2] (dg Ys (nt + 1) i) - 1
    else dg Ye (nt + 1) (i + 1)

private theorem syB_zero (T nt Ye Ys : ℕ) :
    syB 0 T nt Ye Ys = Sy (tkN T) (dg Ye (nt + 1)) (dg Ys (nt + 1)) := rfl

private theorem syB_one (T nt Ye Ys : ℕ) : syB 1 T nt Ye Ys =
    ⟨fun i => co.dt ((Sy (tkN T) (dg Ye (nt + 1)) (dg Ys (nt + 1))).tg i),
      (Sy (tkN T) (dg Ye (nt + 1)) (dg Ys (nt + 1))).ar⟩ := rfl

section
variable {b T n Y Z i : (ℕ → ℕ) → ℕ}

private theorem PS.syT (hb : PS b) (hT : PS T) (hi : PS i) :
    PS fun e => (syB (b e) (T e) (n e) (Y e) (Z e)).tg (i e) :=
  PS.ite (PP.eq hb (PS.const 0)) (PS.fst (PS.tkN hT hi)) (PS.dt (PS.fst (PS.tkN hT hi)))

private theorem PS.syA (hT : PS T) (hn : PS n) (hY : PS Y) (hZ : PS Z) (hi : PS i) :
    PS fun e => (syB (b e) (T e) (n e) (Y e) (Z e)).ar (i e) :=
  PS.ite (PP.le (PS.fst (PS.tkN hT hi)) (PS.const 1)) (PS.snd (PS.tkN hT hi))
    (PS.ite (PP.eq (PS.fst (PS.tkN hT hi)) (PS.const 2))
      (PS.ups hZ hn.succ (PS.snd (PS.tkN hT hi)) (PS.dg hZ hn.succ hi)).pred
      (PS.dg hY hn.succ hi.succ))

private def ArB (T nt Ye Ys : ℕ) : Prop := Arr (tkN T) (dg Ye (nt + 1)) (dg Ys (nt + 1)) nt ∧
  ∀ l, l < nt → Bnd (tkN T) (dg Ys (nt + 1)) l

private theorem PP.arB (hT : PS T) (hn : PS n) (hY : PS Y) (hZ : PS Z) :
    PP fun e => ArB (T e) (n e) (Y e) (Z e) := by
  refine PS.comp4 (F := fun a b c d => ind (ArB a b c d)) ?_ hT hn hY hZ
  change PP _
  unfold ArB Arr Loq Bnd
  ppw [PS.dg, PS.ups, PS.fst, PS.snd, PS.tkN]
end

private theorem Arr.congr {tk en sc en' sc' : ℕ → ℕ} {nt : ℕ} (h : Arr tk en sc nt)
    (he : ∀ x < nt, en' x = en x ∧ sc' x = sc x) : Arr tk en' sc' nt :=
  ⟨h.1, by rw [(he 0 h.1).1, h.2.1], by rw [(he 0 h.1).2, h.2.2.1],
    fun i hi => (h.2.2.2 i hi).congr le_rfl hi fun x _ hx => he x hx⟩

/-- quantification over formulas as quantification over arrays -/
private theorem toks_iff {x : List Bool} {P : ℕ → ℕ → ℕ → Prop} {R : LinearMuFormula ℕ → Prop}
    (h : ∀ nt Ye Ys φ, nt + 1 ≤ (code x).size →
      (∀ β, Str (Sy (tkN (code x)) (dg Ye (nt + 1)) (dg Ys (nt + 1))) φ 0 nt β) →
      LinearMuFormula.Closed φ → (P nt Ye Ys ↔ R φ)) :
    (∃ nt, nt < code x + 1 ∧ (Lst (code x) nt ∧ ∃ Ye, Ye < (nt + 1) ^ (code x).size ∧
      ∃ Ys, Ys < (nt + 1) ^ (code x).size ∧ (ArB (code x) nt Ye Ys ∧ P nt Ye Ys))) ↔
    ∃ toks φ, bitDecode (α := List ℕ) x = some toks ∧ linearMuDecodeList toks = some φ ∧
      LinearMuFormula.Closed φ ∧ R φ := by
  constructor
  · rintro ⟨nt, _, h1, Ye, _, Ys, _, ⟨h2, h3⟩, h4⟩
    obtain ⟨toks, t1, rfl, t3⟩ := natsDec_ex h1
    obtain ⟨φ, f1, f2, f3⟩ := (decode_iff (tk := tkN (code x)) t3).1 _ _ h2
    have hc := f3.mpr h3
    exact ⟨toks, φ, t1, f1, hc, (h _ _ _ φ (lst_lt h1) (f2 hc) hc).mp h4⟩
  · rintro ⟨toks, φ, h1, h2, hc, h4⟩
    have hl := (listDec.mp h1).1
    obtain ⟨toks', t1, _, t3⟩ := natsDec_ex hl
    obtain rfl : toks = toks' := by rw [h1] at t1; exact Option.some.inj t1
    have hd := decode_iff (tk := tkN (code x)) t3
    obtain ⟨en, sc, a1, a2⟩ := hd.2 (by rw [h2]; rfl)
    obtain ⟨Ye, y1, y2⟩ := exists_dg toks.length en fun i hi => (a2 i hi).1
    obtain ⟨Ys, z1, z2⟩ := exists_dg toks.length sc fun i hi => (a2 i hi).2
    have a3 := a1.congr fun i hi => ⟨y2 i hi, z2 i hi⟩
    obtain ⟨φ', f1, f2, f3⟩ := hd.1 _ _ a3
    obtain rfl : φ = φ' := by rw [h2] at f1; exact Option.some.inj f1
    have hlt := lst_lt hl
    have hp : (toks.length + 1) ^ toks.length ≤ (toks.length + 1) ^ (code x).size :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)
    have hsz : (code x).size ≤ code x := Nat.size_le.mpr Nat.lt_two_pow_self
    exact ⟨toks.length, by omega, hl, Ye, y1.trans_le hp, Ys, z1.trans_le hp, ⟨a3, f3.mp hc⟩,
      (h _ _ _ φ hlt (f2 hc) hc).mpr h4⟩

private theorem las_iff {p : Prb} {φ : LinearMuFormula ℕ} (hs : ∀ β, Str p.S φ 0 p.m β)
    (hc : LinearMuFormula.ClosedAt 0 φ) (hQ : 2 ^ (2 * p.m + 2 * p.m ^ 3) ≤ p.Q)
    (Cp : (ℕ → ℕ) → (ℕ → ℕ → Prop) → Prop)
    (h1 : ∀ (π : ℕ → ℕ) (us : ℕ → ℕ → Prop), (∀ q, p.Con (π q) (us q)) → ∃ val, Cp π val ∧
      ∀ q, ∀ i < p.m, (p.S.tg i = 0 ∨ p.S.tg i = 1) → (us q i ↔ val q (p.S.ar i)))
    (h2 : ∀ π val, Cp π val → ∀ q u, (∀ i < p.m, (p.S.tg i = 0 ∨ p.S.tg i = 1) →
      (u i ↔ val q (p.S.ar i))) → p.Con (π q) u)
    (hs0 : p.s0 < p.D) (hD : ∀ w w', p.Adm w w' → w' < p.D) (env : ℕ → ℕ → Prop) :
    p.Las ↔ ∃ π val, π 0 = p.s0 ∧ (∀ t, p.Adm (π t) (π (t + 1))) ∧ Cp π val ∧ sat val env φ 0 :=
  ⟨fun h => las_sound (hs fun _ => 0) hc h1 h env, fun ⟨_, _, a, b, c, d⟩ =>
    las_complete (hs fun _ => 0) hc hQ h2 hs0 hD a b c d⟩

private theorem sat_shift {val : ℕ → ℕ → Prop} (n : ℕ) : ∀ (φ : LinearMuFormula ℕ)
    (env : ℕ → ℕ → Prop)
    (p : ℕ), sat (fun t => val (t + n)) (fun k t => env k (t + n)) φ p ↔ sat val env φ (p + n) := by
  have ext : ∀ (env : ℕ → ℕ → Prop) (S : ℕ → Prop), extendEnv (fun k t => env k (t + n))
      (fun t => S (t + n)) = fun k t => extendEnv env S k (t + n) := by
    intro env S; funext k; cases k <;> rfl
  intro φ
  induction φ with
  | atom a | natom a | var k | bot | top => intro env p; exact Iff.rfl
  | and φ ψ h1 h2 => intro env p; exact and_congr (h1 env p) (h2 env p)
  | or φ ψ h1 h2 => intro env p; exact or_congr (h1 env p) (h2 env p)
  | next φ ih =>
    intro env p
    rw [sat_next, sat_next, ih, show p + 1 + n = p + n + 1 by omega]
  | mu φ ih =>
    intro env p
    rw [sat_mu, sat_mu]
    constructor
    · intro h S hS
      refine h (fun t => S (t + n)) fun m hm => hS _ ?_
      rw [ext] at hm
      exact (ih _ m).mp hm
    · intro h S hS
      have h3 := h (fun t => n ≤ t → S (t - n)) fun m hm hn => ?_
      · simpa using h3 (Nat.le_add_left _ _)
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
        refine hS _ ?_
        have h4 := (ih _ m).mpr hm
        rw [← ext] at h4
        simpa using h4
  | nu φ ih =>
    intro env p
    rw [sat_nu, sat_nu]
    constructor
    · rintro ⟨S, hS, h⟩
      refine ⟨fun t => n ≤ t ∧ S (t - n), fun m hm => ?_, Nat.le_add_left _ _, by simpa using h⟩
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hm.1
      refine (ih _ m).mp ?_
      rw [← ext]
      simpa using hS m (by simpa using hm.2)
    · rintro ⟨S, hS, h⟩
      refine ⟨fun t => S (t + n), fun m hm => ?_, h⟩
      rw [ext]
      exact (ih _ m).mpr (hS _ hm)

private theorem exists_sat_iff {φ : LinearMuFormula ℕ} :
    (∃ (val : ℕ → ℕ → Prop) (n : ℕ), sat val (fun _ _ => False) φ n) ↔
      ∃ val, sat val (fun _ _ => False) φ 0 :=
  ⟨fun ⟨val, n, h⟩ => ⟨fun t => val (t + n), (sat_shift n φ (fun _ _ => False) 0).mpr
    (by simpa using h)⟩, fun ⟨val, h⟩ => ⟨val, 0, h⟩⟩

private theorem sat_neg' {val : ℕ → ℕ → Prop} {φ : LinearMuFormula ℕ}
    (hc : LinearMuFormula.Closed φ)
    (n : ℕ) : sat val (fun _ _ => False) (LinearMuFormula.neg φ) n ↔
      ¬ sat val (fun _ _ => False) φ n := by
  rw [← sat_neg val φ (fun _ _ => False) n]
  exact iff_of_eq (congrFun (sat_closed_env val _ 0 (closedAt_neg hc)
    fun n hn => absurd hn (Nat.not_lt_zero n)) n)

/-- the search for one word -/
private noncomputable def prS (b T nt Ye Ys Q : ℕ) : Prb where
  S := syB b T nt Ye Ys
  m := nt
  Q := Q
  D := 1
  Adm _ w' := w' < 1
  Con _ u := ∀ i, i < nt → ∀ j, j < nt → (syB b T nt Ye Ys).tg i ≤ 1 →
    (syB b T nt Ye Ys).tg j ≤ 1 → (syB b T nt Ye Ys).ar i = (syB b T nt Ye Ys).ar j → (u i ↔ u j)
  s0 := 0

private def SatP (b z : ℕ) : Prop :=
  ∃ nt, nt < z + 1 ∧ (Lst z nt ∧ ∃ Ye, Ye < (nt + 1) ^ z.size ∧ ∃ Ys, Ys < (nt + 1) ^ z.size ∧
    (ArB z nt Ye Ys ∧ (prS b z nt Ye Ys (2 ^ z.size ^ 4)).Las))

private theorem PP.satP (b : ℕ) : PP fun e => SatP b (e 0) := by
  have h : PP fun e => (prS b (e 3) (e 2) (e 1) (e 0) (2 ^ (e 3).size ^ 4)).Las := by
    refine PP.las (p := fun e => prS b (e 3) (e 2) (e 1) (e 0) (2 ^ (e 3).size ^ 4))
      (PS.syT (PS.const b) (PS.var 4) (PS.var 0))
      (PS.syA (PS.var 4) (PS.var 3) (PS.var 2) (PS.var 1) (PS.var 0)) (PS.var 2)
      (PS.pow2 (PS.var 3) 4) (PS.const 1) (PS.const 0) (PP.lt (PS.var 1) (PS.const 1)) ?_
    have hU : ∀ {a : (ℕ → ℕ) → ℕ}, PS a →
        PP fun e => LMu.cU (2 ^ (e 7).size ^ 4) (e 3) (a e) := fun ha =>
      PP.cU (PS.pow2 (PS.var 7) 4) (PS.var 3) ha
    have hT : ∀ {a : (ℕ → ℕ) → ℕ}, PS a → PS fun e => (syB b (e 7) (e 6) (e 5) (e 4)).tg (a e) :=
      fun ha => PS.syT (PS.const b) (PS.var 7) ha
    have hA : ∀ {a : (ℕ → ℕ) → ℕ}, PS a → PS fun e => (syB b (e 7) (e 6) (e 5) (e 4)).ar (a e) :=
      fun ha => PS.syA (PS.var 7) (PS.var 6) (PS.var 5) (PS.var 4) ha
    exact PP.all (PS.var 4) (PP.all (PS.var 5) (PP.imp (PP.le (hT (PS.var 1)) (PS.const 1))
      (PP.imp (PP.le (hT (PS.var 0)) (PS.const 1)) (PP.imp (PP.eq (hA (PS.var 1)) (hA (PS.var 0)))
        (PP.iff (hU (PS.var 1)) (hU (PS.var 0)))))))
  exact PP.ex (PS.var 0).succ (PP.and (PP.lst (PS.var 1) (PS.var 0))
    (PP.ex (PS.powsz (PS.var 0).succ (PS.var 1)) (PP.ex (PS.powsz (PS.var 1).succ (PS.var 2))
      (PP.and (PP.arB (PS.var 3) (PS.var 2) (PS.var 1) (PS.var 0)) h))))

private theorem Q_le {m s : ℕ} (h : m + 1 ≤ s) : 2 ^ (2 * m + 2 * m ^ 3) ≤ 2 ^ s ^ 4 := by
  refine Nat.pow_le_pow_right (by norm_num) (le_trans ?_ (Nat.pow_le_pow_left h 4))
  have : (m + 1) ^ 4 = m ^ 4 + 4 * m ^ 3 + 6 * m ^ 2 + 4 * m + 1 := by ring
  omega

private theorem prS_iff {b T nt Ye Ys Q : ℕ} {φ : LinearMuFormula ℕ}
    (hs : ∀ β, Str (syB b T nt Ye Ys) φ 0 nt β) (hc : LinearMuFormula.ClosedAt 0 φ)
    (hQ : 2 ^ (2 * nt + 2 * nt ^ 3) ≤ Q) : (prS b T nt Ye Ys Q).Las ↔
      ∃ val, sat val (fun _ _ => False) φ 0 := by
  rw [las_iff (p := prS b T nt Ye Ys Q) hs hc hQ (fun _ _ => True) ?_ ?_ Nat.one_pos
    (fun _ _ h => h) (fun _ _ => False)]
  · constructor
    · rintro ⟨_, val, _, _, _, h⟩; exact ⟨val, h⟩
    · rintro ⟨val, h⟩; exact ⟨fun _ => 0, val, rfl, fun _ => Nat.one_pos, trivial, h⟩
  · intro π us h
    refine ⟨fun q a => ∃ i, i < nt ∧ (syB b T nt Ye Ys).tg i ≤ 1 ∧ (syB b T nt Ye Ys).ar i = a ∧
      us q i, trivial, fun q i hi ht => ⟨fun hu => ⟨i, hi, ?_, rfl, hu⟩, ?_⟩⟩
    · change (syB b T nt Ye Ys).tg i = 0 ∨ (syB b T nt Ye Ys).tg i = 1 at ht
      omega
    · rintro ⟨j, hj, h1, h2, h3⟩
      change (syB b T nt Ye Ys).tg i = 0 ∨ (syB b T nt Ye Ys).tg i = 1 at ht
      exact (h q j hj i hi h1 (by omega) h2).mp h3
  · intro π val _ q u hu i hi j hj h1 h2 h3
    have e1 := hu i hi (Nat.le_one_iff_eq_zero_or_eq_one.mp h1)
    have e2 := hu j hj (Nat.le_one_iff_eq_zero_or_eq_one.mp h2)
    change _ ↔ val q ((syB b T nt Ye Ys).ar i) at e1
    change _ ↔ val q ((syB b T nt Ye Ys).ar j) at e2
    rw [e1, e2, h3]

private theorem satP_zero (x : List Bool) : SatP 0 (code x) ↔
    ∃ toks φ, bitDecode (α := List ℕ) x = some toks ∧ linearMuDecodeList toks = some φ ∧
      LinearMuFormula.Closed φ ∧ ∃ val, sat val (fun _ _ => False) φ 0 :=
  toks_iff (P := fun nt Ye Ys => (prS 0 (code x) nt Ye Ys (2 ^ (code x).size ^ 4)).Las)
    (R := fun φ => ∃ val, sat val (fun _ _ => False) φ 0)
    fun _ _ _ _ h1 h2 h3 => prS_iff h2 h3 (Q_le h1)

private theorem satP_one (x : List Bool) : SatP 1 (code x) ↔
    ∃ toks φ, bitDecode (α := List ℕ) x = some toks ∧ linearMuDecodeList toks = some φ ∧
      LinearMuFormula.Closed φ ∧ ∃ val, ¬ sat val (fun _ _ => False) φ 0 :=
  toks_iff (P := fun nt Ye Ys => (prS 1 (code x) nt Ye Ys (2 ^ (code x).size ^ 4)).Las)
    (R := fun φ => ∃ val, ¬ sat val (fun _ _ => False) φ 0)
    fun nt Ye Ys _ h1 h2 h3 => (prS_iff (b := 1) (T := code x) (nt := nt) (Ye := Ye) (Ys := Ys)
      (fun β => (h2 β).neg) (closedAt_neg h3) (Q_le h1)).trans
      (exists_congr fun _ => sat_neg' h3 0)

open Cslib.Complexity.Classes MetaMathlibExt.ComplexityTheory in
private theorem mem_PSPACE_of_PP {L : DecisionProblem} {P : ℕ → Prop} (hP : PP fun e => P (e 0))
    (h : ∀ x, L x = true ↔ P (code x)) : L ∈ PSPACE := by
  obtain ⟨n, A, q, hA⟩ := hP
  have hpoly : ∀ r : Polynomial ℕ, ∃ c d, ∀ m, r.eval m ≤ c * m ^ d + c := by
    intro r
    refine ⟨∑ i ∈ Finset.range (r.natDegree + 1), r.coeff i, r.natDegree, fun m => ?_⟩
    rw [Polynomial.eval_eq_sum_range, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i hi => ?_
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rcases Nat.eq_zero_or_pos i with rfl | hi'
      · simp
      · simp [Nat.pos_iff_ne_zero.mp hi']
    · refine le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hm ?_)) (Nat.le_add_right _ _)
      exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  obtain ⟨c, d, hcd⟩ := hpoly (q.comp (Polynomial.X + 1) + Polynomial.X + 1)
  have hev : ∀ m, (q.comp (Polynomial.X + 1) + Polynomial.X + 1).eval m = q.eval (m + 1) + m + 1 :=
      by
    intro m; simp [Polynomial.eval_comp]
  refine mem_PSPACE_of_exec (.seq (A.ren (pl n (fun i => i) (n + 1) (n + 2)))
    (.seq (.loop 0 (.dec 0)) (.loop (n + 1) (.seq (.dec (n + 1)) (.inc 0)))))
    (fun m => q.eval (m + 1) + m + 1) c d (fun m => (hev m) ▸ hcd m) fun x => ?_
  let s : ℕ → ℕ := update (fun _ => 0) 0 (code x)
  have hB : 2 ^ q.eval (x.length + 1) ≤ 2 ^ (q.eval (x.length + 1) + x.length + 1) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have hcx : code x < 2 ^ (x.length + 1) := by rw [← size_code]; exact lt_two_pow_size _
  have hcB : 2 ^ (x.length + 1) ≤ 2 ^ (q.eval (x.length + 1) + x.length + 1) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have hs0 : ∀ j, j ≠ 0 → s j = 0 := fun j hj => by simp [s, hj]
  have e1 := hA.call (a := fun i => i) (o := n + 1) (F := n + 2) (fun _ _ _ _ h => h)
    (fun i hi => by omega) (by omega) (fun i hi => by omega) (s := s) (hs0 _ (by omega))
    (fun j hj => hs0 j (by omega)) (M := x.length + 1) (fun i _ => by
      by_cases hi : i = 0
      · subst hi; simp [s, size_code]
      · rw [hs0 i hi]; simp) hB
  have hv : ind (P (s 0)) = ind (P (code x)) := by simp [s]
  simp only [hv] at e1
  let s1 := update s (n + 1) (ind (P (code x)))
  have e2 := exec_clear (B := 2 ^ (q.eval (x.length + 1) + x.length + 1)) 0 _ s1 rfl
  let s2 := update s1 0 0
  have h2 : s2 (n + 1) = ind (P (code x)) := by simp [s2, s1]
  have e3 := exec_move (B := 2 ^ (q.eval (x.length + 1) + x.length + 1)) (i := n + 1) (j := 0)
    (by omega) _ s2 rfl (by
      rw [h2, show s2 0 = 0 by simp [s2]]; exact (ind_le _).trans Nat.one_le_two_pow)
  refine ⟨_, hcx.le.trans hcB, Exec.seq e1 (Exec.seq e2 e3), ?_⟩
  rw [update_self, h2, show s2 0 = 0 by simp [s2], add_zero]
  by_cases hp : P (code x)
  · rw [(h x).mpr hp]; simp [ind_t hp]
  · rw [Bool.eq_false_iff.mpr (mt (h x).mp hp)]; simp [ind_f hp]

end Assemble

section ModelCheck
open Cslib.Modal.LinearMuCalculus MetaMathlibExt.BitstringEncoding

/-! ### Model checking -/

private def Edg (E w v : ℕ) : Prop := ∃ ne, ne < E + 1 ∧ (Lst E ne ∧ ∃ i, i < ne ∧
  (dcN (hdN (it E i)) = w ∧ dcN (tlN (it E i)) = v))

private def VW (W w a : ℕ) : Prop := ∃ nw, nw < W + 1 ∧ (Lst W nw ∧ (w < nw ∧ ∃ m, m < it W w + 1 ∧
  (Lst (it W w) m ∧ ∃ j, j < m ∧ dcN (it (it W w) j) = a)))

private theorem PP.edg {a b c : (ℕ → ℕ) → ℕ} (ha : PS a) (hb : PS b) (hc : PS c) :
    PP fun e => Edg (a e) (b e) (c e) := by
  refine PS.comp3 (F := fun a b c => ind (Edg a b c)) ?_ ha hb hc
  change PP _
  unfold Edg
  ppw [PP.lst, PS.it, PS.dcN, PS.hdN, PS.tlN]

private theorem PP.vw {a b c : (ℕ → ℕ) → ℕ} (ha : PS a) (hb : PS b) (hc : PS c) :
    PP fun e => VW (a e) (b e) (c e) := by
  refine PS.comp3 (F := fun a b c => ind (VW a b c)) ?_ ha hb hc
  change PP _
  unfold VW
  ppw [PP.lst, PS.it, PS.dcN]

/-- the search for a falsifying path -/
private noncomputable def prM (T nt Ye Ys Q n E W st : ℕ) : Prb where
  S := syB 1 T nt Ye Ys
  m := nt
  Q := Q
  D := n
  Adm w w' := w' < n ∧ Edg E w w'
  Con w u := ∀ i, i < nt → (syB 1 T nt Ye Ys).tg i ≤ 1 → (u i ↔ VW W w ((syB 1 T nt Ye Ys).ar i))
  s0 := st

private def McB (T E W n st : ℕ) : Prop :=
  T ≠ 0 ∧ (∃ ne, ne < E + 1 ∧ (Lst E ne ∧ ∀ i, i < ne → (tlN (it E i) ≠ 0 ∧
    (dcN (hdN (it E i)) < n ∧ dcN (tlN (it E i)) < n)))) ∧
  (∃ nw, nw < W + 1 ∧ (Lst W nw ∧ ∀ i, i < nw → ∃ m, m < it W i + 1 ∧ Lst (it W i) m)) ∧
  st < n ∧ (∀ w, w < n → ∃ v, v < n ∧ Edg E w v) ∧
  ∃ nt, nt < T + 1 ∧ (Lst T nt ∧ ∃ Ye, Ye < (nt + 1) ^ T.size ∧ ∃ Ys, Ys < (nt + 1) ^ T.size ∧
    (ArB T nt Ye Ys ∧ ¬ (prM T nt Ye Ys (2 ^ T.size ^ 4) n E W st).Las))

private theorem PP.mcB : PP fun e => McB (e 0) (e 1) (e 2) (e 3) (e 4) := by
  have h : PP fun e => (prM (e 3) (e 2) (e 1) (e 0) (2 ^ (e 3).size ^ 4) (e 6) (e 4) (e 5)
      (e 7)).Las := by
    refine PP.las (p := fun e => prM (e 3) (e 2) (e 1) (e 0) (2 ^ (e 3).size ^ 4) (e 6) (e 4) (e 5)
      (e 7)) (PS.syT (PS.const 1) (PS.var 4) (PS.var 0))
      (PS.syA (PS.var 4) (PS.var 3) (PS.var 2) (PS.var 1) (PS.var 0)) (PS.var 2)
      (PS.pow2 (PS.var 3) 4) (PS.var 6) (PS.var 7)
      (PP.and (PP.lt (PS.var 1) (PS.var 8)) (PP.edg (PS.var 6) (PS.var 0) (PS.var 1))) ?_
    have hT : PS fun e => (syB 1 (e 6) (e 5) (e 4) (e 3)).tg (e 0) :=
      PS.syT (PS.const 1) (PS.var 6) (PS.var 0)
    have hA : PS fun e => (syB 1 (e 6) (e 5) (e 4) (e 3)).ar (e 0) :=
      PS.syA (PS.var 6) (PS.var 5) (PS.var 4) (PS.var 3) (PS.var 0)
    exact PP.all (PS.var 4) (PP.imp (PP.le hT (PS.const 1))
      (PP.iff (PP.cU (PS.pow2 (PS.var 6) 4) (PS.var 2) (PS.var 0))
        (PP.vw (PS.var 8) (PS.var 1) hA)))
  have h1 : PP fun e => ∃ nt, nt < e 0 + 1 ∧ (Lst (e 0) nt ∧ ∃ Ye, Ye < (nt + 1) ^ (e 0).size ∧
      ∃ Ys, Ys < (nt + 1) ^ (e 0).size ∧ (ArB (e 0) nt Ye Ys ∧
        ¬ (prM (e 0) nt Ye Ys (2 ^ (e 0).size ^ 4) (e 3) (e 1) (e 2) (e 4)).Las)) :=
    PP.ex (PS.var 0).succ (PP.and (PP.lst (PS.var 1) (PS.var 0))
      (PP.ex (PS.powsz (PS.var 0).succ (PS.var 1)) (PP.ex (PS.powsz (PS.var 1).succ (PS.var 2))
        (PP.and (PP.arB (PS.var 3) (PS.var 2) (PS.var 1) (PS.var 0)) h.not))))
  unfold McB
  refine PP.and (PP.nz (PS.var 0)) (PP.and ?_ (PP.and ?_ (PP.and (PP.lt (PS.var 4) (PS.var 3))
    (PP.and ?_ h1))))
  all_goals ppw [PP.lst, PP.edg, PS.it, PS.dcN, PS.hdN, PS.tlN]

private def McP (z : ℕ) : Prop := McB (tlN (tlN (tlN (tlN z)))) (hdN (tlN z)) (hdN (tlN (tlN z)))
  (dcN (hdN z)) (dcN (hdN (tlN (tlN (tlN z)))))

private theorem PP.mcP : PP fun e => McP (e 0) := by
  have h0 := PS.var 0
  refine PS.subst (f := fun e => ind (McB (e 0) (e 1) (e 2) (e 3) (e 4))) PP.mcB
    (a := fun i e => match i with
      | 0 => tlN (tlN (tlN (tlN (e 0))))
      | 1 => hdN (tlN (e 0))
      | 2 => hdN (tlN (tlN (e 0)))
      | 3 => dcN (hdN (e 0))
      | _ => dcN (hdN (tlN (tlN (tlN (e 0)))))) fun i => ?_
  rcases i with _ | _ | _ | _ | i
  · exact PS.tlN (PS.tlN (PS.tlN (PS.tlN h0)))
  · exact PS.hdN (PS.tlN h0)
  · exact PS.hdN (PS.tlN (PS.tlN h0))
  · exact PS.dcN (PS.hdN h0)
  · exact PS.dcN (PS.hdN (PS.tlN (PS.tlN (PS.tlN h0))))

private theorem lst_lt' {x : List Bool} {n : ℕ} (h : Lst (code x) n) : n < code x + 1 := by
  have h1 := lst_lt h
  have hsz : (code x).size ≤ code x := Nat.size_le.mpr Nat.lt_two_pow_self
  omega

private theorem pair_it {b : List Bool} {a : ℕ × ℕ} (h : bitDecode b = some a) :
    tlN (code b) ≠ 0 ∧ a = (dcN (hdN (code b)), dcN (tlN (code b))) := by
  obtain ⟨p, r, rfl, h1, h2⟩ := pairDec.mp (show bitDecode b = some (a.1, a.2) from h)
  rw [natDec] at h1 h2
  rw [(hdN_tlN p r).1, (hdN_tlN p r).2]
  exact ⟨(code_pos r).ne', Prod.ext (Option.some.inj h1).symm (Option.some.inj h2).symm⟩

private theorem edge_iff {y : List Bool} {edges : List (ℕ × ℕ)} (h : bitDecode y = some edges)
    (w v : ℕ) :
    (w, v) ∈ edges ↔ Edg (code y) w v := by
  obtain ⟨h1, h2⟩ := listDec.mp h
  constructor
  · intro hm
    obtain ⟨i, hi, h3⟩ := List.getElem_of_mem hm
    obtain ⟨b, h4, h5⟩ := h2 i hi
    have h6 := (pair_it h5).2
    rw [h3, Prod.mk.injEq, ← h4] at h6
    exact ⟨_, lst_lt' h1, h1, i, hi, h6.1.symm, h6.2.symm⟩
  · rintro ⟨ne, _, h3, i, hi, h4, h5⟩
    obtain rfl := lst_uniq h1 h3
    obtain ⟨b, h6, h7⟩ := h2 i hi
    have h8 := (pair_it h7).2
    rw [← h6, h4, h5] at h8
    rw [← h8]; exact List.getElem_mem hi

private theorem nats_iff {b : List Bool} {l : List ℕ} (h : bitDecode b = some l) (a : ℕ) :
    a ∈ l ↔ ∃ m, m < code b + 1 ∧ (Lst (code b) m ∧ ∃ j, j < m ∧ dcN (it (code b) j) = a) := by
  have h1 := (listDec.mp h).1
  obtain ⟨l', h2, _, h4⟩ := natsDec_ex h1
  obtain rfl : l = l' := by rw [h] at h2; exact Option.some.inj h2
  constructor
  · intro hm
    obtain ⟨i, hi, h3⟩ := List.getElem_of_mem hm
    exact ⟨_, lst_lt' h1, h1, i, hi, by rw [← h4 i hi, h3]⟩
  · rintro ⟨m, _, h3, i, hi, h5⟩
    obtain rfl := lst_uniq h1 h3
    rw [← h5, ← h4 i hi]; exact List.getElem_mem hi

private theorem vals_iff {y : List Bool} {vals : List (List ℕ)} (h : bitDecode y = some vals)
    (w a : ℕ) :
    a ∈ vals.getD w [] ↔ VW (code y) w a := by
  obtain ⟨h1, h2⟩ := listDec.mp h
  by_cases hw : w < vals.length
  · obtain ⟨b, h4, h5⟩ := h2 w hw
    rw [List.getD_eq_getElem _ _ hw, nats_iff h5 a, ← h4]
    constructor
    · intro h6; exact ⟨_, lst_lt' h1, h1, hw, h6⟩
    · rintro ⟨_, _, _, _, h6⟩; exact h6
  · rw [List.getD_eq_default _ _ (by omega)]
    refine iff_of_false (by simp) ?_
    rintro ⟨nw, _, h3, h4, _⟩
    exact hw (lst_uniq h1 h3 ▸ h4)

private theorem prM_iff {T nt Ye Ys Q n E W st : ℕ} {φ : LinearMuFormula ℕ}
    (hs : ∀ β, Str (syB 1 T nt Ye Ys) φ 0 nt β) (hc : LinearMuFormula.ClosedAt 0 φ)
    (hQ : 2 ^ (2 * nt + 2 * nt ^ 3) ≤ Q) (hst : st < n) :
    (prM T nt Ye Ys Q n E W st).Las ↔ ∃ π : ℕ → ℕ, π 0 = st ∧
      (∀ t, π (t + 1) < n ∧ Edg E (π t) (π (t + 1))) ∧
      sat (fun t a => VW W (π t) a) (fun _ _ => False) φ 0 := by
  rw [las_iff (p := prM T nt Ye Ys Q n E W st) hs hc hQ (fun π val => val = fun t a => VW W (π t) a)
    ?_ ?_ hst (fun _ _ h => h.1) (fun _ _ => False)]
  · constructor
    · rintro ⟨π, val, h1, h2, rfl, h⟩; exact ⟨π, h1, h2, h⟩
    · rintro ⟨π, h1, h2, h⟩; exact ⟨π, _, h1, h2, rfl, h⟩
  · intro π us h
    exact ⟨_, rfl, fun q i hi ht => h q i hi (Nat.le_one_iff_eq_zero_or_eq_one.mpr ht)⟩
  · rintro π _ rfl q u hu i hi ht
    exact hu i hi (Nat.le_one_iff_eq_zero_or_eq_one.mp ht)

private theorem mcP_iff (x : List Bool) : McP (code x) ↔ ∃ (n : ℕ) (edges : List (ℕ × ℕ))
    (vals : List (List ℕ)) (start : ℕ) (toks : List ℕ) (φ : LinearMuFormula ℕ),
      bitDecode x = some (n, edges, vals, start, toks) ∧ linearMuDecodeList toks = some φ ∧
      LinearMuFormula.Closed φ ∧ start < n ∧ (∀ e ∈ edges, e.1 < n ∧ e.2 < n) ∧
      (∀ w, w < n → ∃ v, v < n ∧ (w, v) ∈ edges) ∧
      linearMuModelCheck edges (fun w a => a ∈ vals.getD w []) start φ := by
  have key : ∀ (p1 p2 p3 p4 y : List Bool) (edges : List (ℕ × ℕ)) (vals : List (List ℕ)),
      bitDecode p2 = some edges → bitDecode p3 = some vals → dcN (code p4) < dcN (code p1) →
      (∀ e ∈ edges, e.1 < dcN (code p1) ∧ e.2 < dcN (code p1)) →
      ((∃ nt, nt < code y + 1 ∧ (Lst (code y) nt ∧ ∃ Ye, Ye < (nt + 1) ^ (code y).size ∧
        ∃ Ys, Ys < (nt + 1) ^ (code y).size ∧ (ArB (code y) nt Ye Ys ∧
          ¬ (prM (code y) nt Ye Ys (2 ^ (code y).size ^ 4) (dcN (code p1)) (code p2) (code p3)
            (dcN (code p4))).Las))) ↔
      ∃ toks φ, bitDecode (α := List ℕ) y = some toks ∧ linearMuDecodeList toks = some φ ∧
        LinearMuFormula.Closed φ ∧
        linearMuModelCheck edges (fun w a => a ∈ vals.getD w []) (dcN (code p4)) φ) := by
    intro p1 p2 p3 p4 y edges vals he hv hst hb
    refine toks_iff (P := fun nt Ye Ys => ¬ (prM (code y) nt Ye Ys (2 ^ (code y).size ^ 4)
      (dcN (code p1)) (code p2) (code p3) (dcN (code p4))).Las)
      (R := fun φ => linearMuModelCheck edges (fun w a => a ∈ vals.getD w []) (dcN (code p4)) φ)
      fun nt Ye Ys φ h1 h2 h3 => ?_
    rw [prM_iff (fun β => (h2 β).neg) (closedAt_neg h3) (Q_le h1) hst]
    unfold linearMuModelCheck
    simp only [not_exists, not_and]
    refine forall_congr' fun π => ?_
    have e1 : (fun t a => VW (code p3) (π t) a) = fun t a => a ∈ vals.getD (π t) [] := by
      funext t a; exact propext (vals_iff hv _ _).symm
    rw [and_imp]
    refine forall_congr' fun h0 => ?_
    have e2 : (∀ t, π (t + 1) < dcN (code p1) ∧ Edg (code p2) (π t) (π (t + 1))) ↔
        ∀ t, (π t, π (t + 1)) ∈ edges :=
      forall_congr' fun t => ⟨fun h => (edge_iff he _ _).mpr h.2,
        fun h => ⟨(hb _ h).2, (edge_iff he _ _).mp h⟩⟩
    rw [e2]
    refine forall_congr' fun _ => ?_
    rw [e1, sat_neg' h3, not_not]
  have h00 : tlN 0 = 0 := Nat.le_zero.mp (hdN_le 0).2
  constructor
  · rintro ⟨h1, ⟨ne, _, h2, h3⟩, ⟨nw, _, h4, h5⟩, h6, h7, h8⟩
    have g3 : tlN (tlN (tlN (code x))) ≠ 0 := fun h => h1 (by rw [h, h00])
    have g2 : tlN (tlN (code x)) ≠ 0 := fun h => g3 (by rw [h, h00])
    have g1 : tlN (code x) ≠ 0 := fun h => g2 (by rw [h, h00])
    obtain ⟨p1, y1, rfl, a1, b1⟩ := split_code g1
    rw [b1] at g2 g3 h1 h2 h3 h4 h5 h6 h7 h8
    obtain ⟨p2, y2, rfl, a2, b2⟩ := split_code g2
    rw [b2] at g3 h1 h4 h5 h6 h8
    obtain ⟨p3, y3, rfl, a3, b3⟩ := split_code g3
    rw [b3] at h1 h6 h8
    obtain ⟨p4, y, rfl, a4, b4⟩ := split_code h1
    simp only [a1, a2, a3, a4, b4] at h2 h3 h4 h5 h6 h7 h8
    obtain ⟨edges, he, hl⟩ := listDec_ex (α := ℕ × ℕ) h2 fun i hi => by
      obtain ⟨b, hb⟩ := it_code h2 hi
      have h9 := (h3 i hi).1
      rw [hb] at h9
      obtain ⟨u, w, rfl, _, _⟩ := split_code h9
      exact ⟨_, hb, _, pairDec.mpr ⟨u, w, rfl, natDec u, natDec w⟩⟩
    obtain ⟨vals, hv, _⟩ := listDec_ex (α := List ℕ) h4 fun i hi => by
      obtain ⟨b, hb⟩ := it_code h4 hi
      obtain ⟨m, _, h9⟩ := h5 i hi
      rw [hb] at h9
      obtain ⟨l, h10, _⟩ := natsDec_ex h9
      exact ⟨b, hb, l, h10⟩
    have hb : ∀ e ∈ edges, e.1 < dcN (code p1) ∧ e.2 < dcN (code p1) := by
      rintro ⟨w, v⟩ hm
      obtain ⟨ne', _, h9, i, hi, h10, h11⟩ := (edge_iff he w v).mp hm
      obtain rfl := lst_uniq h2 h9
      have := (h3 i hi).2
      rw [h10, h11] at this; exact this
    obtain ⟨toks, φ, t1, t2, t3, t4⟩ := (key p1 p2 p3 p4 y edges vals he hv h6 hb).mp h8
    refine ⟨_, edges, vals, _, toks, φ, pairDec.mpr ⟨p1, _, rfl, natDec p1, pairDec.mpr
      ⟨p2, _, rfl, he, pairDec.mpr ⟨p3, _, rfl, hv, pairDec.mpr ⟨p4, _, rfl, natDec p4, t1⟩⟩⟩⟩,
      t2, t3, h6, hb, fun w hw => ?_, t4⟩
    obtain ⟨v, hv1, hv2⟩ := h7 w hw
    exact ⟨v, hv1, (edge_iff he w v).mpr hv2⟩
  · rintro ⟨n, edges, vals, start, toks, φ, h1, h2, h3, h4, h5, h6, h7⟩
    obtain ⟨p1, y1, rfl, a1, h11⟩ := pairDec.mp h1
    obtain ⟨p2, y2, rfl, a2, h12⟩ := pairDec.mp h11
    obtain ⟨p3, y3, rfl, a3, h13⟩ := pairDec.mp h12
    obtain ⟨p4, y, rfl, a4, h14⟩ := pairDec.mp h13
    rw [natDec] at a1 a4
    obtain rfl := Option.some.inj a1
    obtain rfl := Option.some.inj a4
    unfold McP
    simp only [(hdN_tlN _ _).1, (hdN_tlN _ _).2]
    obtain ⟨l1, l2⟩ := listDec.mp a2
    obtain ⟨m1, m2⟩ := listDec.mp a3
    refine ⟨(code_pos y).ne', ⟨_, lst_lt' l1, l1, fun i hi => ?_⟩,
        ⟨_, lst_lt' m1, m1, fun i hi => ?_⟩,
      h4, fun w hw => ?_, (key p1 p2 p3 p4 y edges vals a2 a3 h4 h5).mpr ⟨toks, φ, h14, h2, h3, h7⟩⟩
    · obtain ⟨b, b1, b2⟩ := l2 i hi
      obtain ⟨b3, b4⟩ := pair_it b2
      have b5 := h5 _ (List.getElem_mem hi)
      rw [b4] at b5
      rw [b1]; exact ⟨b3, b5⟩
    · obtain ⟨b, b1, b2⟩ := m2 i hi
      have b3 := (listDec.mp b2).1
      rw [b1]; exact ⟨_, lst_lt' b3, b3⟩
    · obtain ⟨v, hv1, hv2⟩ := h6 w hw
      exact ⟨v, hv1, (edge_iff a2 w v).mp hv2⟩

end ModelCheck

section Emit
open Cslib.Modal.LinearMuCalculus MetaMathlibExt.BitstringEncoding
    Cslib.Complexity.PolynomialEncoding

/-! ### Emitting formulas in polynomial time -/

private abbrev Fm := LinearMuFormula ℕ

private def nx : ℕ → Fm → Fm
  | 0, φ => φ
  | n + 1, φ => .next (nx n φ)

private def bA {κ : Type} : List κ → (κ → Fm) → Fm
  | [], _ => .top
  | i :: l, F => .and (F i) (bA l F)

private def bO {κ : Type} : List κ → (κ → Fm) → Fm
  | [], _ => .bot
  | i :: l, F => .or (F i) (bO l F)

section
variable {val : ℕ → ℕ → Prop} {env : ℕ → ℕ → Prop}

private theorem sat_nx {φ : Fm} (n : ℕ) : ∀ p, sat val env (nx n φ) p ↔ sat val env φ (p + n) := by
  induction n with
  | zero => intro p; exact Iff.rfl
  | succ n ih => intro p; rw [nx, sat_next, ih, show p + 1 + n = p + (n + 1) by omega]

private theorem sat_nxk {φ : Fm} (n k : ℕ) : ∀ p, sat val env ((nx n)^[k] φ) p ↔
    sat val env φ (p + k * n) := by
  induction k with
  | zero => intro p; simp
  | succ k ih =>
    intro p
    rw [iterate_succ_apply', sat_nx, ih, show p + n + k * n = p + (k + 1) * n by ring]

private theorem sat_bA {κ : Type} {l : List κ} {F : κ → Fm} {p : ℕ} :
    sat val env (bA l F) p ↔ ∀ i ∈ l, sat val env (F i) p := by
  induction l with
  | nil => simp [bA]
  | cons a l ih => rw [bA, sat_and, ih]; simp

private theorem sat_bO {κ : Type} {l : List κ} {F : κ → Fm} {p : ℕ} :
    sat val env (bO l F) p ↔ ∃ i ∈ l, sat val env (F i) p := by
  induction l with
  | nil => simp [bO]
  | cons a l ih => rw [bO, sat_or, ih]; simp

private theorem sat_ite {P : Prop} [Decidable P] {φ ψ : Fm} {p : ℕ} :
    sat val env (if P then φ else ψ) p ↔ (P ∧ sat val env φ p) ∨ (¬ P ∧ sat val env ψ p) := by
  split_ifs with h <;> simp [h]

private theorem sat_G {ψ : Fm} (hψ : LinearMuFormula.ClosedAt 0 ψ) {N T p : ℕ} :
    sat val env (.nu (.and ψ ((nx N)^[T] (.var 0)))) p ↔
      ∀ t, sat val env ψ (p + t * (T * N)) := by
  have he : ∀ env' : ℕ → ℕ → Prop, sat val env' ψ = sat val env ψ := fun env' =>
    sat_closed_env val ψ 0 hψ fun n hn => absurd hn (Nat.not_lt_zero n)
  rw [sat_nu]
  constructor
  · rintro ⟨S, hS, h⟩
    have h1 : ∀ t, S (p + t * (T * N)) := by
      intro t
      induction t with
      | zero => simpa using h
      | succ t ih =>
        have h2 := (hS _ ih).2
        rw [sat_nxk] at h2
        rw [show p + (t + 1) * (T * N) = p + t * (T * N) + T * N by ring]
        exact h2
    intro t
    have h2 := (hS _ (h1 t)).1
    rwa [he] at h2
  · intro h
    refine ⟨fun m => ∀ t, sat val env ψ (m + t * (T * N)), fun m hm => ⟨?_, ?_⟩, h⟩
    · rw [he]; simpa using hm 0
    · rw [sat_nxk]
      intro t
      rw [show m + T * N + t * (T * N) = m + (t + 1) * (T * N) by ring]
      exact hm (t + 1)

private theorem sat_Fe {ψ : Fm} (hψ : LinearMuFormula.ClosedAt 0 ψ) {N T p : ℕ} :
    sat val env (.mu (.or ψ ((nx N)^[T] (.var 0)))) p ↔
      ∃ t, sat val env ψ (p + t * (T * N)) := by
  have he : ∀ env' : ℕ → ℕ → Prop, sat val env' ψ = sat val env ψ := fun env' =>
    sat_closed_env val ψ 0 hψ fun n hn => absurd hn (Nat.not_lt_zero n)
  rw [sat_mu]
  constructor
  · intro h
    refine h (fun m => ∃ t, sat val env ψ (m + t * (T * N))) fun m hm => ?_
    rcases hm with hm | hm
    · rw [he] at hm; exact ⟨0, by simpa using hm⟩
    · rw [sat_nxk] at hm
      obtain ⟨t, ht⟩ := hm
      exact ⟨t + 1, by rwa [show m + (t + 1) * (T * N) = m + T * N + t * (T * N) by ring]⟩
  · rintro ⟨t, h⟩ S hS
    induction t generalizing p with
    | zero => exact hS _ (Or.inl (by rw [he]; simpa using h))
    | succ t ih =>
      refine hS _ (Or.inr ?_)
      rw [sat_nxk]
      exact ih (by rwa [show p + T * N + t * (T * N) = p + (t + 1) * (T * N) by ring])
end

/-! tokens -/

/-- formulas closed at binder depth `d` over atom `0` whose dual is computed token by token -/
private def Nice (d : ℕ) (φ : Fm) : Prop := LinearMuFormula.ClosedAt d φ ∧
  linearMuTokens (LinearMuFormula.neg φ) = (linearMuTokens φ).map co.dualT

private theorem Nice.and {d : ℕ} {φ ψ : Fm} (h : Nice d φ) (h' : Nice d ψ) : Nice d (.and φ ψ) :=
  ⟨⟨h.1, h'.1⟩, by
    simp only [LinearMuFormula.neg, linearMuTokens, h.2, h'.2, List.cons_append, List.map_cons,
      List.map_append]
    rfl⟩

private theorem Nice.or {d : ℕ} {φ ψ : Fm} (h : Nice d φ) (h' : Nice d ψ) : Nice d (.or φ ψ) :=
  ⟨⟨h.1, h'.1⟩, by
    simp only [LinearMuFormula.neg, linearMuTokens, h.2, h'.2, List.cons_append, List.map_cons,
      List.map_append]
    rfl⟩

private theorem Nice.next {d : ℕ} {φ : Fm} (h : Nice d φ) : Nice d (.next φ) :=
  ⟨h.1, by simp only [LinearMuFormula.neg, linearMuTokens, h.2, List.map_cons]; rfl⟩

private theorem Nice.mu {d : ℕ} {φ : Fm} (h : Nice (d + 1) φ) : Nice d (.mu φ) :=
  ⟨h.1, by simp only [LinearMuFormula.neg, linearMuTokens, h.2, List.map_cons]; rfl⟩

private theorem Nice.nu {d : ℕ} {φ : Fm} (h : Nice (d + 1) φ) : Nice d (.nu φ) :=
  ⟨h.1, by simp only [LinearMuFormula.neg, linearMuTokens, h.2, List.map_cons]; rfl⟩

private theorem Nice.top {d : ℕ} : Nice d .top := ⟨trivial, rfl⟩
private theorem Nice.bot {d : ℕ} : Nice d .bot := ⟨trivial, rfl⟩
private theorem Nice.atom {d : ℕ} : Nice d (.atom 0) := ⟨trivial, rfl⟩
private theorem Nice.natom {d : ℕ} : Nice d (.natom 0) := ⟨trivial, rfl⟩
private theorem Nice.var {d : ℕ} : Nice (d + 1) (.var 0) := ⟨Nat.succ_pos _, rfl⟩

private theorem Nice.nx {d : ℕ} {φ : Fm} (h : Nice d φ) (n : ℕ) : Nice d (LMu.nx n φ) := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih.next

private theorem Nice.nxk {d : ℕ} {φ : Fm} (h : Nice d φ) (n k : ℕ) : Nice d ((LMu.nx n)^[k] φ) := by
  induction k with
  | zero => exact h
  | succ k ih => rw [iterate_succ_apply']; exact ih.nx n

private theorem Nice.bA {d : ℕ} {κ : Type} {l : List κ} {F : κ → Fm} (h : ∀ i, Nice d (F i)) :
    Nice d (LMu.bA l F) := by
  induction l with
  | nil => exact Nice.top
  | cons a l ih => exact (h a).and ih

private theorem Nice.bO {d : ℕ} {κ : Type} {l : List κ} {F : κ → Fm} (h : ∀ i, Nice d (F i)) :
    Nice d (LMu.bO l F) := by
  induction l with
  | nil => exact Nice.bot
  | cons a l ih => exact (h a).or ih

private theorem Nice.ite {d : ℕ} {P : Prop} [Decidable P] {φ ψ : Fm} (h : Nice d φ) (h' : Nice d ψ)
    :
    Nice d (if P then φ else ψ) := by split_ifs <;> assumption

section
variable {α β : Type} [MetaMathlibExt.BitstringEncoding α] [MetaMathlibExt.BitstringEncoding β]

/-- polynomial-time tests -/
private def PT (P : α → Prop) : Prop := ∃ t : α → Bool, PolyRaw t ∧ ∀ a, t a = true ↔ P a

private theorem PT.const (p : Prop) : PT fun _ : α => p := by
  classical
  exact ⟨fun _ => decide p, PolyRaw.const _, fun _ => by simp⟩

private theorem PT.eq {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) : PT fun a => f a = g a :=
  ⟨_, PolyRaw.comp (PolyRaw.pair hf hg) PolyRaw.natEq, fun a => by simp⟩

private theorem PT.lt {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) : PT fun a => f a < g a :=
  ⟨_, PolyRaw.comp (PolyRaw.pair hf hg) PolyRaw.natLt, fun a => by simp⟩

private theorem PT.and {P Q : α → Prop} (hP : PT P) (hQ : PT Q) : PT fun a => P a ∧ Q a := by
  obtain ⟨p, h1, h2⟩ := hP
  obtain ⟨q, h3, h4⟩ := hQ
  exact ⟨_, PolyRaw.boolOp Bool.and h1 h3, fun a => by simp [h2, h4]⟩

private theorem PT.or {P Q : α → Prop} (hP : PT P) (hQ : PT Q) : PT fun a => P a ∨ Q a := by
  obtain ⟨p, h1, h2⟩ := hP
  obtain ⟨q, h3, h4⟩ := hQ
  exact ⟨_, PolyRaw.boolOp Bool.or h1 h3, fun a => by simp [h2, h4]⟩

private theorem PT.not {P : α → Prop} (hP : PT P) : PT fun a => ¬ P a := by
  obtain ⟨p, h1, h2⟩ := hP
  exact ⟨_, PolyRaw.boolOp (fun a _ => !a) h1 h1, fun a => by simp [← h2]⟩

private theorem PT.congr {P Q : α → Prop} (hP : PT P) (h : ∀ a, P a ↔ Q a) : PT Q := by
  obtain ⟨p, h1, h2⟩ := hP
  exact ⟨p, h1, fun a => (h2 a).trans (h a)⟩

private theorem PolyRaw_ite {P : α → Prop} [∀ a, Decidable (P a)] (hP : PT P) {f g : α → β}
    (hf : PolyRaw f) (hg : PolyRaw g) : PolyRaw fun a => if P a then f a else g a := by
  obtain ⟨p, h1, h2⟩ := hP
  refine (PolyRaw.ite h1 hf hg).congr fun a => ?_
  by_cases h : P a
  · simp [h, (h2 a).mpr h]
  · have : p a = false := by rw [Bool.eq_false_iff]; exact mt (h2 a).mp h
    simp [h, this]

private def PF (F : α → Fm) : Prop := PolyRaw fun a => linearMuTokens (F a)

/-- polynomially bounded numbers -/
private def Bd (g : α → ℕ) : Prop :=
  PolyRaw g ∧ ∃ r : Polynomial ℕ, ∀ a, g a ≤ r.eval (bitEncode a).length

private theorem Bd.fst {g : α → ℕ} (h : Bd g) : Bd fun q : α × β => g q.1 := by
  obtain ⟨h1, r, h2⟩ := h
  refine ⟨PolyRaw.comp PolyRaw.fst h1, r, fun q => (h2 _).trans (eval_mono r ?_)⟩
  change _ ≤ (delimit (bitEncode q.1) ++ bitEncode q.2).length
  rw [List.length_append, length_delimit]; omega

private theorem PF.const (φ : Fm) : PF fun _ : α => φ := PolyRaw.const _

variable {F G : α → Fm}

private theorem PF.and (hF : PF F) (hG : PF G) : PF fun a => .and (F a) (G a) :=
  PolyRaw.cons (PolyRaw.const (Nat.pair 5 0)) (PolyRaw.append hF hG)

private theorem PF.or (hF : PF F) (hG : PF G) : PF fun a => .or (F a) (G a) :=
  PolyRaw.cons (PolyRaw.const (Nat.pair 6 0)) (PolyRaw.append hF hG)

private theorem PF.next (hF : PF F) : PF fun a => .next (F a) :=
  PolyRaw.cons (PolyRaw.const (Nat.pair 7 0)) hF

private theorem PF.mu (hF : PF F) : PF fun a => .mu (F a) :=
  PolyRaw.cons (PolyRaw.const (Nat.pair 8 0)) hF

private theorem PF.nu (hF : PF F) : PF fun a => .nu (F a) :=
  PolyRaw.cons (PolyRaw.const (Nat.pair 9 0)) hF

private theorem PF.ite {P : α → Prop} [∀ a, Decidable (P a)] (hP : PT P) (hF : PF F) (hG : PF G) :
    PF fun a => if P a then F a else G a :=
  (PolyRaw_ite hP hF hG).congr fun a => by by_cases h : P a <;> simp [h]

private theorem PF.nx {g : α → ℕ} (hg : Bd g) (hF : PF F) : PF fun a => LMu.nx (g a) (F a) := by
  obtain ⟨h1, r, h2⟩ := hg
  refine (PolyRaw.append (PolyRaw.listMap (f := fun _ _ => Nat.pair 7 0)
    (PolyRaw.range h1 r h2) (PolyRaw.const _)) hF).congr fun a => ?_
  change List.map (fun _ => Nat.pair 7 0) (List.range (g a)) ++ linearMuTokens (F a) =
    linearMuTokens (LMu.nx (g a) (F a))
  rw [List.map_const', List.length_range]
  generalize g a = n
  induction n with
  | zero => rfl
  | succ n ih => rw [LMu.nx, linearMuTokens, ← ih, List.replicate_succ, List.cons_append]

private theorem PF.nxk {g : α → ℕ} (hg : Bd g) (hF : PF F) (k : ℕ) :
    PF fun a => (LMu.nx (g a))^[k] (F a) := by
  induction k with
  | zero => exact hF
  | succ k ih =>
    refine (PF.nx hg ih).congr fun a => ?_
    change _ = linearMuTokens ((LMu.nx (g a))^[k + 1] (F a))
    rw [iterate_succ_apply']

private theorem PF.bA {g : α → ℕ} (hg : Bd g) {H : α → ℕ → Fm} (hH : PF fun q : α × ℕ => H q.1 q.2)
    :
    PF fun a => LMu.bA (List.range (g a)) (H a) := by
  obtain ⟨h1, r, h2⟩ := hg
  refine (PolyRaw.append
      (PolyRaw.listFlatMap (f := fun a i => Nat.pair 5 0 :: linearMuTokens (H a i))
    (PolyRaw.range h1 r h2) (PolyRaw.cons (PolyRaw.const _) hH))
    (PolyRaw.const [Nat.pair 4 0])).congr fun a => ?_
  change _ = linearMuTokens (LMu.bA (List.range (g a)) (H a))
  induction List.range (g a) with
  | nil => rfl
  | cons i l ih => rw [LMu.bA, linearMuTokens, ← ih]; simp

private theorem PF.cA {κ : Type} (l : List κ) {H : α → κ → Fm} (hH : ∀ i, PF fun a => H a i) :
    PF fun a => LMu.bA l (H a) := by
  induction l with
  | nil => exact PF.const _
  | cons i l ih => exact (hH i).and ih

private theorem PF.cO {κ : Type} (l : List κ) {H : α → κ → Fm} (hH : ∀ i, PF fun a => H a i) :
    PF fun a => LMu.bO l (H a) := by
  induction l with
  | nil => exact PF.const _
  | cons i l ih => exact (hH i).or ih

private theorem PF.neg (hF : PF F) (h : ∀ a, Nice 0 (F a)) : PF fun a => LinearMuFormula.neg (F a)
    := by
  refine (PolyRaw.listMap (f := fun _ t => co.dualT t) hF ?_).congr fun a => (h a).2.symm
  dsimp only [co]
  repeat' first
    | exact PolyRaw.snd
    | exact PolyRaw.const _
    | refine PolyRaw_ite (PT.eq PolyRaw.snd (PolyRaw.const _)) ?_ ?_
end

/-- bit `i` of track `τ` -/
private def lit (N τ i : ℕ) : Fm := (nx N)^[τ] (nx (if i < N then i else 0) (.atom 0))
private def nlit (N τ i : ℕ) : Fm := (nx N)^[τ] (nx (if i < N then i else 0) (.natom 0))

private theorem sat_lit {val env : ℕ → ℕ → Prop} {N τ i p : ℕ} (h : i < N) :
    sat val env (lit N τ i) p ↔ val (p + τ * N + i) 0 := by
  rw [lit, sat_nxk, sat_nx, ite_eq_left h, sat_atom]

private theorem sat_nlit {val env : ℕ → ℕ → Prop} {N τ i p : ℕ} (h : i < N) :
    sat val env (nlit N τ i) p ↔ ¬ val (p + τ * N + i) 0 := by
  rw [nlit, sat_nxk, sat_nx, ite_eq_left h, sat_natom]

private theorem Nice.lit {d N τ i : ℕ} : Nice d (LMu.lit N τ i) := (Nice.atom.nx _).nxk _ _
private theorem Nice.nlit {d N τ i : ℕ} : Nice d (LMu.nlit N τ i) := (Nice.natom.nx _).nxk _ _

section
variable {α : Type} [MetaMathlibExt.BitstringEncoding α] {N g : α → ℕ}

private theorem Bd.guard (hN : Bd N) (hg : PolyRaw g) : Bd fun a => if g a < N a then g a else 0 :=
    by
  obtain ⟨h1, r, h2⟩ := hN
  refine ⟨PolyRaw_ite (PT.lt hg h1) hg (PolyRaw.const 0), r, fun a => ?_⟩
  change (if g a < N a then g a else 0) ≤ _
  split_ifs with h
  · exact h.le.trans (h2 a)
  · exact Nat.zero_le _

private theorem PF.lit (hN : Bd N) (hg : PolyRaw g) (τ : ℕ) : PF fun a => LMu.lit (N a) τ (g a) :=
  PF.nxk hN (PF.nx (hN.guard hg) (PF.const _)) τ

private theorem PF.nlit (hN : Bd N) (hg : PolyRaw g) (τ : ℕ) : PF fun a => LMu.nlit (N a) τ (g a) :=
  PF.nxk hN (PF.nx (hN.guard hg) (PF.const _)) τ
end

end Emit

section Run
open Cslib.Modal.LinearMuCalculus MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.PolynomialEncoding Turing Cslib.Turing.MultiTapeTM

/-! ### Runs of machines as words -/

variable {k : ℕ} {Q : Type}

/-- the input symbol at head position `i`, as a list -/
private def sy (x : List Bool) (i : ℕ) : List Bool := if i = 0 then [] else
    ((false :: x).drop i).take 1

private theorem sy_eq {x : List Bool} (c : Cfg k Bool Q x) : sy x c.inputPos.val =
    c.inputSymbol.toList := by
  have hp := c.inputPos.isLt
  unfold sy
  rcases Nat.eq_zero_or_pos c.inputPos.val with h | h
  · rw [ite_eq_left h, inputSymbol_eq_none_of_boundary (Or.inl h)]; rfl
  · rw [ite_eq_right (by omega), List.take_one, List.head?_drop]
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_lt h
    have hj' : c.inputPos.val = j + 1 := by omega
    rw [hj', List.getElem?_cons_succ]
    rcases Nat.lt_or_ge j x.length with h2 | h2
    · rw [inputSymbolInner j (by omega) h2, List.getElem?_eq_getElem h2]
    · rw [inputSymbol_eq_none_of_boundary (Or.inr (by omega)), List.getElem?_eq_none h2]

private theorem toList_inj {a b : Option Bool} : a.toList = b.toList ↔ a = b := by
  cases a <;> cases b <;> simp

private def th (r : ℕ) (j : Fin k) : ℕ := r + 1 + 3 * j.val
private def ts (r : ℕ) (j : Fin k) (b : Bool) : ℕ := r + 2 + 3 * j.val + b.toNat

/-- effect of an input move on clamped positions -/
private def tI (m : SignType) (n i i' : ℕ) : Prop :=
  (m = 0 ∧ i' = i) ∨ (m = 1 ∧ ((i = n + 1 ∧ i' = i) ∨ (i ≠ n + 1 ∧ i' = i + 1))) ∨
    (m = -1 ∧ ((i = 0 ∧ i' = 0) ∨ (i ≠ 0 ∧ i' + 1 = i)))

/-- effect of a work head move -/
private def mW (m : SignType) (i i' : ℕ) : Prop :=
  (m = 0 ∧ i' = i) ∨ (m = 1 ∧ i' = i + 1) ∨ (m = -1 ∧ i' + 1 = i)

private theorem tI_iff {n : ℕ} (p : Fin (n + 2)) (m : SignType) (i' : ℕ) :
    tI m n p.val i' ↔ i' = (moveInputPos p m).val := by
  have h := val_moveInputPos_eq p m
  have hp := p.isLt
  have hc : (m = 0 ∧ (m.cast : ℤ) = 0) ∨ (m = 1 ∧ (m.cast : ℤ) = 1) ∨
      (m = -1 ∧ (m.cast : ℤ) = -1) := by cases m <;> decide
  unfold tI
  rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h2] at h <;> clear h2 <;>
    generalize (moveInputPos p m).val = q at h ⊢ <;> subst h1 <;>
    simp (decide := true) only [true_and, false_and, false_or, or_false] <;> omega

private theorem mW_iff {m : SignType} {i i' S : ℕ} {z : ℤ} (h : (i : ℤ) = z + S) :
    mW m i i' ↔ (i' : ℤ) = z + (m : ℤ) + S := by
  unfold mW
  cases m <;> simp <;> omega

section Sem
variable (x : List Bool) (N r S : ℕ) (e : Q → ℕ) (v v' : ℕ → ℕ → Prop)

private def cellIs (j : Fin k) (i : ℕ) : Option Bool → Prop
  | none => ¬ v (ts r j true) i ∧ ¬ v (ts r j false) i
  | some b => v (ts r j b) i

private abbrev Ky (k : ℕ) (Q : Type) := Q × Option Bool × (Fin k → Option Bool)

private def Cnd (κ : Ky k Q) : Prop :=
  v (e κ.1) 0 ∧ (∃ i, i < N ∧ v r i ∧ sy x i = κ.2.1.toList) ∧
    ∀ j, ∃ i, i < N ∧ v (th r j) i ∧ cellIs r v j i (κ.2.2 j)

private def cnew (w : Option (Option Bool)) (j : Fin k) (b : Bool) (i : ℕ) : Prop :=
  match w with
  | none => v (ts r j b) i
  | some s => (v (th r j) i ∧ s = some b) ∨ (¬ v (th r j) i ∧ v (ts r j b) i)

private def Nxt (n : ℕ) (a : Action k Bool Q) : Prop :=
  (∀ q, v' (e q) 0 ↔ a.state = some q) ∧
  (∀ i, i < N → v r i → ∀ i', i' < N → (v' r i' ↔ tI a.inputTape n i i')) ∧
  (∀ j, ∀ i, i < N → v (th r j) i → ∀ i', i' < N → (v' (th r j) i' ↔ mW (a.workTapes j).2 i i')) ∧
  (∀ j b, ∀ i, i < N → (v' (ts r j b) i ↔ cnew r v (a.workTapes j).1 j b i))

private structure Enc (c : Cfg k Bool Q x) : Prop where
  s : ∀ q, v (e q) 0 ↔ c.state = some q
  i : ∀ i, i < N → (v r i ↔ i = c.inputPos.val)
  h : ∀ j, ∀ i, i < N → (v (th r j) i ↔ (i : ℤ) = c.workTapePos j + S)
  t : ∀ j b, ∀ i, i < N → (v (ts r j b) i ↔ c.workTapes j (i - S) = some b)

variable {x N r S e v v'}

private theorem Enc.pos {c : Cfg k Bool Q x} (hS : 2 * S + 1 ≤ N)
    (hw : ∀ j, (c.workTapePos j).natAbs ≤ S)
    (j : Fin k) : ∃ i, i < N ∧ (i : ℤ) = c.workTapePos j + S :=
  ⟨(c.workTapePos j + S).toNat, by have := hw j; omega, by have := hw j; omega⟩

private theorem Enc.cnd {c : Cfg k Bool Q x} (h : Enc x N r S e v c) (hx : x.length + 2 ≤ N)
    (hS : 2 * S + 1 ≤ N) (hw : ∀ j, (c.workTapePos j).natAbs ≤ S) (κ : Ky k Q) :
    Cnd x N r e v κ ↔ c.state = some κ.1 ∧ c.inputSymbol = κ.2.1 ∧ c.workTapeSymbols = κ.2.2 := by
  have hp := c.inputPos.isLt
  refine and_congr (h.s _) (and_congr ?_ ?_)
  · constructor
    · rintro ⟨i, hi, h1, h2⟩
      rw [(h.i i hi).mp h1, sy_eq] at h2
      exact toList_inj.mp h2
    · intro h1
      exact ⟨c.inputPos.val, by omega, (h.i _ (by omega)).mpr rfl, by rw [sy_eq, h1]⟩
  · rw [funext_iff]
    refine forall_congr' fun j => ?_
    have key : ∀ i, i < N → (i : ℤ) = c.workTapePos j + S →
        (cellIs r v j i (κ.2.2 j) ↔ c.workTapeSymbols j = κ.2.2 j) := by
      intro i hi h1
      have h2 : ∀ b, v (ts r j b) i ↔ c.workTapeSymbols j = some b := by
        intro b
        rw [h.t j b i hi, show (i : ℤ) - S = c.workTapePos j by omega]; rfl
      cases κ.2.2 j with
      | some b => exact h2 b
      | none =>
        change ¬ _ ∧ ¬ _ ↔ _
        rw [h2, h2]
        rcases c.workTapeSymbols j with _ | _ | _ <;> simp
    constructor
    · rintro ⟨i, hi, h1, h2⟩
      exact (key i hi ((h.h j i hi).mp h1)).mp h2
    · intro h1
      obtain ⟨i, hi, h2⟩ := Enc.pos hS hw j
      exact ⟨i, hi, (h.h j i hi).mpr h2, (key i hi h2).mpr h1⟩

private theorem Enc.nxt {c : Cfg k Bool Q x} (h : Enc x N r S e v c) (hx : x.length + 2 ≤ N)
    (hS : 2 * S + 1 ≤ N) (hw : ∀ j, (c.workTapePos j).natAbs ≤ S) (a : Action k Bool Q) :
    Nxt N r e v v' x.length a ↔ Enc x N r S e v' (a.apply c) := by
  have hp := c.inputPos.isLt
  have hc : ∀ j b, ∀ i, i < N → (cnew r v (a.workTapes j).1 j b i ↔
      (a.apply c).workTapes j (i - S) = some b) := by
    intro j b i hi
    simp only [Action.apply_workTapes]
    rcases (a.workTapes j).1 with _ | s
    · exact h.t j b i hi
    · simp only [cnew, h.h j i hi, h.t j b i hi]
      by_cases h1 : (i : ℤ) = c.workTapePos j + S
      · have h2 : (i : ℤ) - S = c.workTapePos j := by omega
        simp [h1]
      · have h2 : (i : ℤ) - S ≠ c.workTapePos j := by omega
        simp [h1, update_of_ne h2]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨h1, fun i hi => ?_, fun j i hi => ?_, fun j b i hi => (h4 j b i hi).trans (hc j b i hi)⟩
    · exact (h2 _ (by omega) ((h.i _ (by omega)).mpr rfl) i hi).trans (tI_iff _ _ _)
    · obtain ⟨i0, h5, h6⟩ := Enc.pos hS hw j
      exact (h3 j i0 h5 ((h.h j i0 h5).mpr h6) i hi).trans (mW_iff h6)
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨h1, fun i hi h5 i' hi' => ?_, fun j i hi h5 i' hi' => ?_,
      fun j b i hi => (h4 j b i hi).trans (hc j b i hi).symm⟩
    · rw [(h.i i hi).mp h5]
      exact (h2 i' hi').trans (tI_iff _ _ _).symm
    · exact (h3 j i' hi').trans (mW_iff ((h.h j i hi).mp h5)).symm
end Sem

/-! formulas -/

section Form

variable (x : List Bool) (N r S T : ℕ) (e : Q → ℕ)

private noncomputable def ncell (j : Fin k) (i : ℕ) : Option Bool → Fm
  | none => .or (lit N (ts r j true) i) (lit N (ts r j false) i)
  | some b => nlit N (ts r j b) i

private noncomputable def ncond (κ : Ky k Q) : Fm :=
  .or (nlit N (e κ.1) 0) (.or
    (bA (List.range N) fun i => .or (nlit N r i) (if sy x i = κ.2.1.toList then .bot else .top))
    (bO (List.finRange k) fun j => bA (List.range N) fun i =>
      .or (nlit N (th r j) i) (ncell N r j i (κ.2.2 j))))

open Classical in
/-- bit `i` of track `τ` equals the truth value of `P` -/
private noncomputable def litP (P : Prop) (τ i : ℕ) : Fm := if P then lit N τ i else nlit N τ i

private noncomputable def iffF (τ τ' i : ℕ) : Fm :=
  .or (.and (lit N τ i) (lit N τ' i)) (.and (nlit N τ i) (nlit N τ' i))

private noncomputable def cellF (w : Option (Option Bool)) (j : Fin k) (b : Bool) (i : ℕ) : Fm :=
  match w with
  | none => iffF N (T + ts r j b) (ts r j b) i
  | some s => .or (.and (lit N (th r j) i) (litP N (s = some b) (T + ts r j b) i))
      (.and (nlit N (th r j) i) (iffF N (T + ts r j b) (ts r j b) i))

variable [Fintype Q]

private noncomputable def nxtF (a : Action k Bool Q) : Fm :=
  .and (bA Finset.univ.toList fun q => litP N (a.state = some q) (T + e q) 0)
  (.and (bA (List.range N) fun i => .or (nlit N r i)
    (bA (List.range N) fun i' => litP N (tI a.inputTape x.length i i') (T + r) i'))
  (.and (bA (List.finRange k) fun j => bA (List.range N) fun i => .or (nlit N (th r j) i)
    (bA (List.range N) fun i' => litP N (mW (a.workTapes j).2 i i') (T + th r j) i'))
  (bA (List.finRange k) fun j => bA [true, false] fun b => bA (List.range N) fun i =>
    cellF N r T (a.workTapes j).1 j b i)))

private noncomputable def stepF (tr : Ky k Q → Action k Bool Q) : Fm :=
  .and (bA Finset.univ.toList fun κ => .or (ncond x N r e κ) (nxtF x N r T e (tr κ)))
    (.or (bO Finset.univ.toList fun q => lit N (e q) 0)
      (bA Finset.univ.toList fun q => nlit N (T + e q) 0))

private noncomputable def accF (tr : Ky k Q → Action k Bool Q) (o : Bool) : Fm :=
  .and (bO Finset.univ.toList fun q => lit N (e q) 0)
    (bA Finset.univ.toList fun κ => if (tr κ).output = some o then .top else ncond x N r e κ)

private noncomputable def initF (k : ℕ) (q₀ : Q) : Fm :=
  .and (bA Finset.univ.toList fun q => litP N (q₀ = q) (e q) 0)
  (.and (bA (List.range N) fun i => litP N (i = 1) r i)
  (.and (bA (List.finRange k) fun j => bA (List.range N) fun i => litP N (i = S) (th r j) i)
  (bA (List.finRange k) fun j => bA [true, false] fun b => bA (List.range N) fun i =>
    nlit N (ts r j b) i)))

private noncomputable def runF (tr : Ky k Q → Action k Bool Q) (q₀ : Q) (o : Bool) : Fm :=
  .and (initF N r S e k q₀) (.and
    (.nu (.and (stepF x N r T e tr) ((nx N)^[T] (.var 0))))
    (.mu (.or (accF x N r e tr o) ((nx N)^[T] (.var 0)))))

variable {x N r S T e} {val env : ℕ → ℕ → Prop} {p : ℕ}

private theorem sat_litP {P : Prop} {τ i : ℕ} (h : i < N) :
    sat val env (litP N P τ i) p ↔ (val (p + τ * N + i) 0 ↔ P) := by
  unfold litP
  split_ifs with hP
  · rw [sat_lit h]; simp [hP]
  · rw [sat_nlit h]; simp [hP]

private theorem sat_iffF {τ τ' i : ℕ} (h : i < N) : sat val env (iffF N τ τ' i) p ↔
    (val (p + τ * N + i) 0 ↔ val (p + τ' * N + i) 0) := by
  unfold iffF
  rw [sat_or, sat_and, sat_and, sat_lit h, sat_lit h, sat_nlit h, sat_nlit h]
  tauto

omit [Fintype Q] in
private theorem sat_ncond {κ : Ky k Q} (h0 : 0 < N) : sat val env (ncond x N r e κ) p ↔
    ¬ Cnd x N r e (fun τ i => val (p + τ * N + i) 0) κ := by
  unfold ncond Cnd
  rw [sat_or, sat_or, sat_nlit h0, sat_bA, sat_bO, not_and_or, not_and_or]
  refine or_congr Iff.rfl (or_congr ?_ ?_)
  · simp only [not_exists, not_and, List.mem_range]
    refine forall_congr' fun i => forall_congr' fun hi => ?_
    rw [sat_or, sat_nlit hi, sat_ite]
    simp only [sat_bot, sat_top]
    tauto
  · simp only [not_forall, not_exists, not_and, List.mem_finRange, true_and]
    refine exists_congr fun j => ?_
    rw [sat_bA]
    simp only [List.mem_range]
    refine forall_congr' fun i => forall_congr' fun hi => ?_
    rw [sat_or, sat_nlit hi]
    have : sat val env (ncell N r j i (κ.2.2 j)) p ↔
        ¬ cellIs r (fun τ i => val (p + τ * N + i) 0) j i (κ.2.2 j) := by
      cases κ.2.2 j with
      | some b => exact sat_nlit hi
      | none =>
        change sat val env (.or _ _) p ↔ ¬ (¬ _ ∧ ¬ _)
        rw [sat_or, sat_lit hi, sat_lit hi]; tauto
    rw [this]; tauto

private theorem sat_nxtF {a : Action k Bool Q} (h0 : 0 < N) : sat val env (nxtF x N r T e a) p ↔
    Nxt N r e (fun τ i => val (p + τ * N + i) 0) (fun τ i => val (p + (T + τ) * N + i) 0)
      x.length a := by
  unfold nxtF Nxt
  rw [sat_and, sat_and, sat_and, sat_bA, sat_bA, sat_bA, sat_bA]
  simp only [List.mem_range, List.mem_finRange, Finset.mem_toList, Finset.mem_univ, true_imp_iff]
  refine and_congr ?_ (and_congr ?_ (and_congr ?_ ?_))
  · exact forall_congr' fun q => sat_litP h0
  · refine forall_congr' fun i => forall_congr' fun hi => ?_
    rw [sat_or, sat_nlit hi, sat_bA, ← imp_iff_not_or]
    simp only [List.mem_range]
    exact forall_congr' fun _ => forall_congr' fun i' => forall_congr' fun hi' => sat_litP hi'
  · refine forall_congr' fun j => ?_
    rw [sat_bA]
    simp only [List.mem_range]
    refine forall_congr' fun i => forall_congr' fun hi => ?_
    rw [sat_or, sat_nlit hi, sat_bA, ← imp_iff_not_or]
    simp only [List.mem_range]
    exact forall_congr' fun _ => forall_congr' fun i' => forall_congr' fun hi' => sat_litP hi'
  · refine forall_congr' fun j => ?_
    have hb : ∀ b, sat val env (bA (List.range N) fun i => cellF N r T (a.workTapes j).1 j b i) p ↔
        ∀ i, i < N → (val (p + (T + ts r j b) * N + i) 0 ↔
          cnew r (fun τ i => val (p + τ * N + i) 0) (a.workTapes j).1 j b i) := by
      intro b
      rw [sat_bA]
      simp only [List.mem_range]
      refine forall_congr' fun i => forall_congr' fun hi => ?_
      rcases (a.workTapes j).1 with _ | s
      · exact sat_iffF hi
      · change sat val env (.or (.and _ _) (.and _ _)) p ↔ _
        rw [sat_or, sat_and, sat_and, sat_lit hi, sat_nlit hi, sat_iffF hi, sat_litP hi]
        change _ ↔ (_ ↔ (_ ∧ _) ∨ (¬ _ ∧ _))
        tauto
    rw [sat_bA]
    simp only [hb]
    simp

private theorem sat_stepF {tr : Ky k Q → Action k Bool Q} (h0 : 0 < N) :
    sat val env (stepF x N r T e tr) p ↔
      (∀ κ, Cnd x N r e (fun τ i => val (p + τ * N + i) 0) κ →
        Nxt N r e (fun τ i => val (p + τ * N + i) 0) (fun τ i => val (p + (T + τ) * N + i) 0)
          x.length (tr κ)) ∧
      ((∃ q, val (p + e q * N + 0) 0) ∨ ∀ q, ¬ val (p + (T + e q) * N + 0) 0) := by
  unfold stepF
  rw [sat_and, sat_or, sat_bA, sat_bA, sat_bO]
  simp only [Finset.mem_toList, Finset.mem_univ, true_imp_iff, true_and, sat_or, sat_ncond h0,
    sat_nxtF h0, sat_lit h0, sat_nlit h0, ← imp_iff_not_or]

private theorem sat_accF {tr : Ky k Q → Action k Bool Q} {o : Bool} (h0 : 0 < N) :
    sat val env (accF x N r e tr o) p ↔ (∃ q, val (p + e q * N + 0) 0) ∧
      ∀ κ, Cnd x N r e (fun τ i => val (p + τ * N + i) 0) κ → (tr κ).output = some o := by
  unfold accF
  rw [sat_and, sat_bA, sat_bO]
  simp only [Finset.mem_toList, Finset.mem_univ, true_imp_iff, true_and, sat_lit h0]
  refine and_congr Iff.rfl (forall_congr' fun κ => ?_)
  rw [sat_ite, sat_ncond h0, sat_top]
  tauto

private theorem sat_initF {q₀ : Q} (h0 : 0 < N) : sat val env (initF N r S e k q₀) p ↔
    Enc x N r S e (fun τ i => val (p + τ * N + i) 0) (Cfg.init (k := k) q₀ x) := by
  unfold initF
  rw [sat_and, sat_and, sat_and, sat_bA, sat_bA, sat_bA, sat_bA]
  simp only [List.mem_range, List.mem_finRange, Finset.mem_toList, Finset.mem_univ, true_imp_iff,
    sat_bA]
  have hb : ∀ {A : Bool → Prop}, (∀ b ∈ [true, false], A b) ↔ ∀ b, A b := by
    intro A; simp
  simp only [hb]
  have e1 : ((1 : Fin (x.length + 2)) : ℕ) = 1 := by simp
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨fun q => ?_, fun i hi => ?_, fun j i hi => ?_, fun j b i hi => ?_⟩
    · exact ((sat_litP h0).mp (h1 q)).trans (by simp)
    · exact ((sat_litP hi).mp (h2 i hi)).trans
        (by change _ ↔ i = ((1 : Fin (x.length + 2)) : ℕ); rw [e1])
    · refine ((sat_litP hi).mp (h3 j i hi)).trans ?_
      change _ ↔ (i : ℤ) = 0 + S
      omega
    · exact iff_of_false ((sat_nlit hi).mp (h4 j b i hi)) (by simp)
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨fun q => (sat_litP h0).mpr ((h1 q).trans (by simp)), fun i hi => (sat_litP hi).mpr
      ((h2 i hi).trans (by change i = ((1 : Fin (x.length + 2)) : ℕ) ↔ _; rw [e1])),
      fun j i hi => (sat_litP hi).mpr ((h3 j i hi).trans ?_), fun j b i hi => (sat_nlit hi).mpr
      fun h => by simpa using (h4 j b i hi).mp h⟩
    change (i : ℤ) = 0 + S ↔ _
    omega

end Form
end Run

section Reduce
open Cslib.Modal.LinearMuCalculus MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.PolynomialEncoding Turing Cslib.Turing.MultiTapeTM

variable {k : ℕ} {Q : Type}

/-! ### The word of a run -/

private def Bt {x : List Bool} (r S : ℕ) (e : Q → ℕ) (c : Cfg k Bool Q x) (τ i : ℕ) : Prop :=
  (∃ q, τ = e q ∧ c.state = some q) ∨ (τ = r ∧ i = c.inputPos.val) ∨
  (∃ j : Fin k, τ = th r j ∧ (i : ℤ) = c.workTapePos j + S) ∨
  (∃ (j : Fin k) (b : Bool), τ = ts r j b ∧ c.workTapes j (i - S) = some b)

private theorem enc_Bt {x : List Bool} {N r S : ℕ} {e : Q → ℕ} (he : ∀ q, e q < r)
    (hi : Injective e)
    (c : Cfg k Bool Q x) : Enc x N r S e (Bt r S e c) c := by
  have hb : ∀ b : Bool, b.toNat ≤ 1 := fun b => by cases b <;> simp
  refine ⟨fun q => ⟨?_, fun h => Or.inl ⟨q, rfl, h⟩⟩, fun i _ =>
      ⟨?_, fun h => Or.inr (Or.inl ⟨rfl, h⟩)⟩,
    fun j i _ => ⟨?_, fun h => Or.inr (Or.inr (Or.inl ⟨j, rfl, h⟩))⟩,
    fun j b i _ => ⟨?_, fun h => Or.inr (Or.inr (Or.inr ⟨j, b, rfl, h⟩))⟩⟩
  · have h0 := he q
    rintro (⟨q', h1, h2⟩ | ⟨h1, _⟩ | ⟨j, h1, _⟩ | ⟨j, b, h1, _⟩)
    · rw [hi h1]; exact h2
    · omega
    · unfold th at h1; omega
    · unfold ts at h1; omega
  · rintro (⟨q', h1, h2⟩ | ⟨h1, h2⟩ | ⟨j, h1, _⟩ | ⟨j, b, h1, _⟩)
    · have := he q'; omega
    · exact h2
    · unfold th at h1; omega
    · unfold ts at h1; omega
  · rintro (⟨q', h1, h2⟩ | ⟨h1, h2⟩ | ⟨j', h1, h2⟩ | ⟨j', b, h1, _⟩)
    · have := he q'; unfold th at h1; omega
    · unfold th at h1; omega
    · have : j = j' := by unfold th at h1; exact Fin.ext (by omega)
      rw [this]; exact h2
    · have := hb b; unfold th ts at h1; omega
  · rintro (⟨q', h1, h2⟩ | ⟨h1, h2⟩ | ⟨j', h1, h2⟩ | ⟨j', b', h1, h2⟩)
    · have := he q'; unfold ts at h1; omega
    · unfold ts at h1; omega
    · have := hb b; unfold th ts at h1; omega
    · have h3 := hb b
      have h4 := hb b'
      unfold ts at h1
      have h5 : j = j' := Fin.ext (by omega)
      have h6 : b = b' := by cases b <;> cases b' <;> simp at h1 ⊢ <;> omega
      rw [h5, h6]; exact h2

private theorem Enc.congr {x : List Bool} {N r S T : ℕ} {e : Q → ℕ} {v v' : ℕ → ℕ → Prop}
    {c : Cfg k Bool Q x} (h : Enc x N r S e v c) (h0 : 0 < N) (he : ∀ q, e q < r)
    (hT : T = r + 1 + 3 * k) (hv : ∀ τ < T, ∀ i < N, v' τ i ↔ v τ i) : Enc x N r S e v' c := by
  have hb : ∀ b : Bool, b.toNat ≤ 1 := fun b => by cases b <;> simp
  refine ⟨fun q => (hv _ (by have := he q; omega) _ h0).trans (h.s q),
    fun i hi => (hv _ (by omega) _ hi).trans (h.i i hi),
    fun j i hi => (hv _ (by have := j.isLt; unfold th; omega) _ hi).trans (h.h j i hi),
    fun j b i hi => (hv _ (by have := j.isLt; have := hb b; unfold ts; omega) _ hi).trans
      (h.t j b i hi)⟩

/-- the word coding a run -/
private def wd {x : List Bool} (N r S T : ℕ) (e : Q → ℕ) (c : ℕ → Cfg k Bool Q x) (m : ℕ) : Prop :=
  Bt r S e (c (m / (T * N))) (m % (T * N) / N) (m % (T * N) % N)

private theorem wd_at {x : List Bool} {N r S T : ℕ} {e : Q → ℕ} {c : ℕ → Cfg k Bool Q x} {t τ i : ℕ}
    (hτ : τ < T) (hi : i < N) : wd N r S T e c (t * (T * N) + τ * N + i) ↔ Bt r S e (c t) τ i := by
  have h1 : τ * N + i < T * N := by nlinarith [Nat.mul_le_mul_right N (Nat.succ_le_of_lt hτ)]
  have h2 : (t * (T * N) + τ * N + i) / (T * N) = t := by
    rw [Nat.add_assoc, Nat.mul_comm t, Nat.mul_add_div (by omega), Nat.div_eq_of_lt h1, add_zero]
  have h3 : (t * (T * N) + τ * N + i) % (T * N) = τ * N + i := by
    rw [Nat.add_assoc, Nat.mul_comm t, Nat.mul_add_mod, Nat.mod_eq_of_lt h1]
  unfold wd
  rw [h2, h3, Nat.mul_comm τ, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hi, add_zero,
    Nat.mul_add_mod, Nat.mod_eq_of_lt hi]

section
variable [Fintype Q] (tm : MultiTapeTM k Bool Q) {x : List Bool} {N r S T : ℕ} {e : Q → ℕ}

private noncomputable def rn (x : List Bool) (t : ℕ) : Cfg k Bool Q x := tm.runFrom (tm.initCfg x) t

private noncomputable def trF (κ : Ky k Q) : Action k Bool Q := tm.tr κ.1 κ.2.1 κ.2.2

/-- the machine emits `o` in step `t` -/
private def Em' (x : List Bool) (o : Bool) (t : ℕ) : Prop := ∃ q, (rn tm x t).state = some q ∧
  (tm.tr q (rn tm x t).inputSymbol (rn tm x t).workTapeSymbols).output = some o

omit [Fintype Q] in
private theorem rn_succ (t : ℕ) : rn tm x (t + 1) = tm.step (rn tm x t) := by
  unfold rn MultiTapeTM.runFrom
  rw [iterate_succ_apply']

private theorem runF_sound {val env : ℕ → ℕ → Prop} {p : ℕ} {o : Bool} (hx : x.length + 2 ≤ N)
    (hS : 2 * S + 1 ≤ N) (hw : ∀ t j, ((rn tm x t).workTapePos j).natAbs ≤ S)
    (hG : LinearMuFormula.ClosedAt 0 (stepF x N r T e (trF tm)))
    (hA : LinearMuFormula.ClosedAt 0 (accF x N r e (trF tm) o))
    (h : sat val env (runF x N r S T e (trF tm) tm.q₀ o) p) : ∃ t, Em' tm x o t := by
  have h0 : 0 < N := by omega
  unfold runF at h
  rw [sat_and, sat_and, sat_initF (x := x) h0, sat_G hG, sat_Fe hA] at h
  obtain ⟨h1, h2, t, h3⟩ := h
  let v : ℕ → ℕ → ℕ → Prop := fun t τ i => val (p + t * (T * N) + τ * N + i) 0
  have hv : ∀ t, (fun τ i => val (p + t * (T * N) + (T + τ) * N + i) 0) = v (t + 1) := by
    intro t; funext τ i; simp only [v]; congr 1; ring
  have inv : ∀ t, ((rn tm x t).state ≠ none → Enc x N r S e (v t) (rn tm x t)) ∧
      ((rn tm x t).state = none → ∀ q, ¬ v t (e q) 0) := by
    intro t
    induction t with
    | zero =>
      have h4 : Enc x N r S e (v 0) (rn tm x 0) := by
        have : v 0 = fun τ i => val (p + τ * N + i) 0 := by funext τ i; simp [v]
        rw [this]; exact h1
      exact ⟨fun _ => h4, fun h5 q h6 => by rw [(h4.s q).mp h6] at h5; exact absurd h5 (by simp)⟩
    | succ t ih =>
      obtain ⟨h4, h5⟩ := (sat_stepF h0).mp (h2 t)
      rw [hv] at h4
      have h5' : (∃ q, v t (e q) 0) ∨ ∀ q, ¬ v (t + 1) (e q) 0 := by rw [← hv]; exact h5
      rcases hs : (rn tm x t).state with _ | q
      · have h6 : rn tm x (t + 1) = rn tm x t := by rw [rn_succ, MultiTapeTM.step_of_halt hs]
        refine ⟨fun h7 => absurd (by rw [h6, hs]) h7, fun _ => ?_⟩
        exact h5'.resolve_left fun ⟨q, hq⟩ => ih.2 hs q hq
      · have h6 := ih.1 (by rw [hs]; simp)
        have h7 := h4 (q, (rn tm x t).inputSymbol, (rn tm x t).workTapeSymbols)
          ((h6.cnd hx hS (hw t) _).mpr ⟨hs, rfl, rfl⟩)
        have h8 := (h6.nxt hx hS (hw t) _).mp h7
        have h9 : rn tm x (t + 1) = (tm.tr q (rn tm x t).inputSymbol
            (rn tm x t).workTapeSymbols).apply (rn tm x t) := by
          rw [rn_succ, MultiTapeTM.step_of_state hs]
        have h10 : Enc x N r S e (v (t + 1)) (rn tm x (t + 1)) := by rw [h9]; exact h8
        exact ⟨fun _ => h10, fun h11 q' h12 => by
          rw [(h10.s q').mp h12] at h11; exact absurd h11 (by simp)⟩
  obtain ⟨⟨q, h4⟩, h5⟩ := (sat_accF h0).mp h3
  have hs : (rn tm x t).state ≠ none := fun h6 => (inv t).2 h6 q h4
  have h6 := (inv t).1 hs
  have h7 := (h6.s q).mp h4
  exact ⟨t, q, h7, h5 (q, (rn tm x t).inputSymbol, (rn tm x t).workTapeSymbols)
    ((h6.cnd hx hS (hw t) _).mpr ⟨h7, rfl, rfl⟩)⟩

private theorem runF_complete {o : Bool} (hx : x.length + 2 ≤ N) (he : ∀ q, e q < r)
    (hi : Injective e)
    (hT : T = r + 1 + 3 * k)
    (hS : 2 * S + 1 ≤ N) (hw : ∀ t j, ((rn tm x t).workTapePos j).natAbs ≤ S)
    (hG : LinearMuFormula.ClosedAt 0 (stepF x N r T e (trF tm)))
    (hA : LinearMuFormula.ClosedAt 0 (accF x N r e (trF tm) o)) {t : ℕ} (h : Em' tm x o t)
    {val env : ℕ → ℕ → Prop} {p : ℕ} (hval : ∀ m, val (p + m) 0 ↔ wd N r S T e (rn tm x) m) :
    sat val env (runF x N r S T e (trF tm) tm.q₀ o) p := by
  have h0 : 0 < N := by omega
  let v : ℕ → ℕ → ℕ → Prop := fun t τ i => val (p + t * (T * N) + τ * N + i) 0
  have hv : ∀ t, (fun τ i => val (p + t * (T * N) + (T + τ) * N + i) 0) = v (t + 1) := by
    intro t; funext τ i; simp only [v]; congr 1; ring
  have henc : ∀ t, Enc x N r S e (v t) (rn tm x t) := by
    intro t
    refine (enc_Bt he hi (rn tm x t)).congr h0 he hT fun τ hτ i hi => ?_
    rw [← wd_at (c := rn tm x) (t := t) hτ hi, ← hval]
    simp only [v, Nat.add_assoc]
  have real : ∀ t κ, Cnd x N r e (v t) κ → (rn tm x t).state = some κ.1 ∧
      trF tm κ = tm.tr κ.1 (rn tm x t).inputSymbol (rn tm x t).workTapeSymbols := by
    intro t κ hκ
    obtain ⟨h1, h2, h3⟩ := ((henc t).cnd hx hS (hw t) κ).mp hκ
    exact ⟨h1, by rw [h2, h3]; rfl⟩
  unfold runF
  rw [sat_and, sat_and, sat_initF (x := x) h0, sat_G hG, sat_Fe hA]
  refine ⟨?_, fun t => (sat_stepF h0).mpr ⟨?_, ?_⟩, t, (sat_accF h0).mpr ⟨?_, ?_⟩⟩
  · have : v 0 = fun τ i => val (p + τ * N + i) 0 := by funext τ i; simp [v]
    rw [← this]; exact henc 0
  · intro κ hκ
    obtain ⟨h1, h2⟩ := real t κ hκ
    rw [hv]
    refine ((henc t).nxt hx hS (hw t) _).mpr ?_
    rw [h2, ← MultiTapeTM.step_of_state h1, ← rn_succ]
    exact henc (t + 1)
  · rcases hs : (rn tm x t).state with _ | q
    · right
      intro q hq
      have h1 : v (t + 1) (e q) 0 := by rw [← hv]; exact hq
      have h2 := ((henc (t + 1)).s q).mp h1
      rw [rn_succ, MultiTapeTM.step_of_halt hs, hs] at h2
      exact absurd h2 (by simp)
    · exact Or.inl ⟨q, ((henc t).s q).mpr hs⟩
  · obtain ⟨q, h1, _⟩ := h
    exact ⟨q, ((henc t).s q).mpr h1⟩
  · intro κ hκ
    obtain ⟨h1, h2⟩ := real t κ hκ
    obtain ⟨q, h3, h4⟩ := h
    rw [h1] at h3
    rw [h2, Option.some.inj h3]; exact h4

omit [Fintype Q] in
private theorem mem_output (o : Bool) (u : ℕ) : o ∈ (rn tm x u).output ↔ ∃ t < u, Em' tm x o t := by
  induction u with
  | zero => simp [rn, MultiTapeTM.runFrom, MultiTapeNTM.initCfg]
  | succ u ih =>
    have h1 : o ∈ (rn tm x (u + 1)).output ↔ o ∈ (rn tm x u).output ∨ Em' tm x o u := by
      rw [rn_succ]
      rcases hs : (rn tm x u).state with _ | q
      · rw [MultiTapeTM.step_of_halt hs]
        exact ⟨Or.inl, fun h => h.resolve_right fun ⟨q, h2, _⟩ => by rw [hs] at h2; simp at h2⟩
      · rw [MultiTapeTM.step_of_state hs, Action.apply_output, List.mem_append]
        refine or_congr Iff.rfl ⟨fun h => ⟨q, hs, by simpa using h⟩, fun ⟨q', h2, h3⟩ => ?_⟩
        rw [hs] at h2
        rw [Option.some.inj h2]; simpa using h3
    rw [h1, ih]
    constructor
    · rintro (⟨t, h, h2⟩ | h2)
      · exact ⟨t, by omega, h2⟩
      · exact ⟨u, by omega, h2⟩
    · rintro ⟨t, h, h2⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp h with h3 | rfl
      · exact Or.inl ⟨t, h3, h2⟩
      · exact Or.inr h2

omit [Fintype Q] in
private theorem emits_iff {b o : Bool} (h : tm.Computes x [b]) : (∃ t, Em' tm x o t) ↔ o = b := by
  obtain ⟨u, h1, h2⟩ := h
  have h3 : o ∈ (rn tm x u).output ↔ o = b := by
    change o ∈ (tm.runFrom (tm.initCfg x) u).output ↔ _
    rw [h2]; simp
  rw [← h3, mem_output]
  refine ⟨fun ⟨t, ht⟩ => ⟨t, ?_, ht⟩, fun ⟨t, _, ht⟩ => ⟨t, ht⟩⟩
  by_contra h4
  obtain ⟨q, h5, _⟩ := ht
  have h6 : rn tm x t = rn tm x u := MultiTapeTM.runFrom_eq_of_halt _ _ (by omega) h1
  have h7 : (rn tm x u).state = none := h1
  rw [h6, h7] at h5; simp at h5

omit [Fintype Q] in
private theorem pos_le {s : ℕ} (h : tm.RunsInSpace x s) (t : ℕ) (j : Fin k) :
    ((rn tm x t).workTapePos j).natAbs ≤ s := by
  have h1 := h (MultiTapeNTM.ComputationPath.ofDeterministic tm x t)
  have h2 := MultiTapeNTM.RunPath.inWindow_of_space_le
    (p := (MultiTapeNTM.ComputationPath.ofDeterministic tm x t).toRunPath) (fun _ => rfl) h1
  exact mem_window.mp (h2 (rn tm x t) ⟨Fin.last _, rfl⟩ j)
end

/-! ### Emission -/

section
variable [Fintype Q] {r T : ℕ} {e : Q → ℕ} {N S : List Bool → ℕ}

private theorem nice_ncell {d N r : ℕ} {j : Fin k} {i : ℕ} (s : Option Bool) :
    Nice d (ncell N r j i s) := by
  cases s with
  | none => exact Nice.lit.or Nice.lit
  | some b => exact Nice.nlit

omit [Fintype Q] in
private theorem nice_ncond {d N r : ℕ} {x : List Bool} (κ : Ky k Q) : Nice d (ncond x N r e κ) :=
  Nice.nlit.or ((Nice.bA fun _ => Nice.nlit.or (Nice.ite Nice.bot Nice.top)).or
    (Nice.bO fun _ => Nice.bA fun _ => Nice.nlit.or (nice_ncell _)))

open Classical in
private theorem nice_litP {d N τ i : ℕ} {P : Prop} : Nice d (litP N P τ i) := Nice.ite Nice.lit
    Nice.nlit

private theorem nice_iffF {d N τ τ' i : ℕ} : Nice d (iffF N τ τ' i) :=
  (Nice.lit.and Nice.lit).or (Nice.nlit.and Nice.nlit)

private theorem nice_cellF {d N r T i : ℕ} {j : Fin k} {b : Bool} (w : Option (Option Bool)) :
    Nice d (cellF N r T w j b i) := by
  cases w with
  | none => exact nice_iffF
  | some s => exact (Nice.lit.and nice_litP).or (Nice.nlit.and nice_iffF)

private theorem nice_nxtF {d N : ℕ} {x : List Bool} (a : Action k Bool Q) :
    Nice d (nxtF x N r T e a) :=
  (Nice.bA fun _ => nice_litP).and ((Nice.bA fun _ => Nice.nlit.or (Nice.bA fun _ => nice_litP)).and
    ((Nice.bA fun _ => Nice.bA fun _ => Nice.nlit.or (Nice.bA fun _ => nice_litP)).and
      (Nice.bA fun _ => Nice.bA fun _ => Nice.bA fun _ => nice_cellF _)))

private theorem nice_stepF {d N : ℕ} {x : List Bool} (tr : Ky k Q → Action k Bool Q) :
    Nice d (stepF x N r T e tr) :=
  (Nice.bA fun κ => (nice_ncond κ).or (nice_nxtF _)).and
    ((Nice.bO fun _ => Nice.lit).or (Nice.bA fun _ => Nice.nlit))

private theorem nice_accF {d N : ℕ} {x : List Bool} (tr : Ky k Q → Action k Bool Q) (o : Bool) :
    Nice d (accF x N r e tr o) :=
  (Nice.bO fun _ => Nice.lit).and (Nice.bA fun κ => Nice.ite Nice.top (nice_ncond κ))

private theorem nice_runF {N S : ℕ} {x : List Bool} (tr : Ky k Q → Action k Bool Q) (q₀ : Q)
    (o : Bool) :
    Nice 0 (runF x N r S T e tr q₀ o) :=
  ((Nice.bA fun _ => nice_litP).and ((Nice.bA fun _ => nice_litP).and
    ((Nice.bA fun _ => Nice.bA fun _ => nice_litP).and
      (Nice.bA fun _ => Nice.bA fun _ => Nice.bA fun _ => Nice.nlit)))).and
  (((nice_stepF tr).and (Nice.var.nxk _ _)).nu.and ((nice_accF tr o).or (Nice.var.nxk _ _)).mu)

private theorem PT.sy (a : Option Bool) : PT fun q : List Bool × ℕ => LMu.sy q.1 q.2 = a.toList :=
    by
  have h1 : PolyRaw fun q : List Bool × ℕ => LMu.sy q.1 q.2 :=
    PolyRaw_ite (PT.eq PolyRaw.snd (PolyRaw.const 0)) (PolyRaw.const [])
      (PolyRaw.comp (g := fun p : List Bool × ℕ => (p.1.drop p.2).take 1)
        (PolyRaw.pair (PolyRaw.cons (PolyRaw.const false) PolyRaw.fst) PolyRaw.snd)
        PolyRaw.dropTakeOne)
  have h2 : ∀ q : List Bool × ℕ, LMu.sy q.1 q.2 = [] ∨ ∃ c, LMu.sy q.1 q.2 = [c] := by
    intro q
    unfold LMu.sy
    split_ifs
    · exact Or.inl rfl
    · rw [List.take_one]
      rcases ((false :: q.1).drop q.2).head? with _ | c
      · exact Or.inl rfl
      · exact Or.inr ⟨c, rfl⟩
  have h3 : ∀ b : Bool, PT fun p : (List Bool × ℕ) × Bool => p.2 = b := by
    have h4 : PT fun p : (List Bool × ℕ) × Bool => p.2 = true := ⟨_, PolyRaw.snd, fun _ => Iff.rfl⟩
    intro b
    cases b
    · exact h4.not.congr fun p => by simp
    · exact h4
  rcases a with _ | b
  · exact (PT.eq (PolyRaw.comp h1 PolyRaw.length) (PolyRaw.const 0)).congr fun q => by simp
  · refine (PT.eq (PolyRaw.comp (PolyRaw.listFlatMap (f := fun _ c => if c = b then [true] else [])
      h1 (PolyRaw_ite (h3 b) (PolyRaw.const [true]) (PolyRaw.const []))) PolyRaw.length)
      (PolyRaw.const 1)).congr fun q => ?_
    rcases h2 q with h | ⟨c, h⟩
    · simp [h]
    · rw [h]
      by_cases h5 : c = b <;> simp [h5]

section
variable {α : Type} [MetaMathlibExt.BitstringEncoding α] {f g h : α → ℕ}

private theorem PT.tI (m : SignType) (hf : PolyRaw f) (hg : PolyRaw g) (hh : PolyRaw h) :
    PT fun a => LMu.tI m (f a) (g a) (h a) :=
  ((PT.const _).and (PT.eq hh hg)).or (((PT.const _).and
    (((PT.eq hg (PolyRaw.comp hf PolyRaw.succ)).and (PT.eq hh hg)).or
      ((PT.eq hg (PolyRaw.comp hf PolyRaw.succ)).not.and
          (PT.eq hh (PolyRaw.comp hg PolyRaw.succ))))).or
    ((PT.const _).and (((PT.eq hg (PolyRaw.const 0)).and (PT.eq hh (PolyRaw.const 0))).or
      ((PT.eq hg (PolyRaw.const 0)).not.and (PT.eq (PolyRaw.comp hh PolyRaw.succ) hg)))))

private theorem PT.mW (m : SignType) (hg : PolyRaw g) (hh : PolyRaw h) :
    PT fun a => LMu.mW m (g a) (h a) :=
  ((PT.const _).and (PT.eq hh hg)).or
      (((PT.const _).and (PT.eq hh (PolyRaw.comp hg PolyRaw.succ))).or
    ((PT.const _).and (PT.eq (PolyRaw.comp hh PolyRaw.succ) hg)))

open Classical in
private theorem PF.litP {N g : α → ℕ} (hN : Bd N) (hg : PolyRaw g) {P : α → Prop} (hP : PT P)
    (τ : ℕ) :
    PF fun a => LMu.litP (N a) (P a) τ (g a) :=
  PF.ite hP (PF.lit hN hg τ) (PF.nlit hN hg τ)

private theorem PF.iffF {N g : α → ℕ} (hN : Bd N) (hg : PolyRaw g) (τ τ' : ℕ) :
    PF fun a => LMu.iffF (N a) τ τ' (g a) :=
  ((PF.lit hN hg τ).and (PF.lit hN hg τ')).or ((PF.nlit hN hg τ).and (PF.nlit hN hg τ'))
end

omit [Fintype Q] in
private theorem PF.ncond (hN : Bd N) (κ : Ky k Q) : PF fun x => LMu.ncond x (N x) r e κ := by
  refine (PF.nlit hN (PolyRaw.const 0) _).or ((PF.bA hN (H := fun x i => .or (LMu.nlit (N x) r i)
    (if LMu.sy x i = κ.2.1.toList then .bot else .top)) ((PF.nlit hN.fst PolyRaw.snd r).or
      (PF.ite (PT.sy _) (PF.const _) (PF.const _)))).or (PF.cO _ fun j => PF.bA hN
      (H := fun x i => .or (LMu.nlit (N x) (th r j) i) (ncell (N x) r j i (κ.2.2 j)))
      ((PF.nlit hN.fst PolyRaw.snd _).or ?_)))
  rcases κ.2.2 j with _ | b
  · exact (PF.lit hN.fst PolyRaw.snd _).or (PF.lit hN.fst PolyRaw.snd _)
  · exact PF.nlit hN.fst PolyRaw.snd _

private theorem PF.nxtF (hN : Bd N) (a : Action k Bool Q) : PF fun x => LMu.nxtF x (N x) r T e a :=
    by
  have hi : PolyRaw fun q : (List Bool × ℕ) × ℕ => q.1.2 := PolyRaw.comp PolyRaw.fst PolyRaw.snd
  have hn : PolyRaw fun q : (List Bool × ℕ) × ℕ => q.1.1.length :=
    PolyRaw.comp (PolyRaw.comp PolyRaw.fst PolyRaw.fst) PolyRaw.length
  refine (PF.cA _ fun q => PF.litP hN (PolyRaw.const 0) (PT.const _) _).and
    ((PF.bA hN (H := fun x i => .or (LMu.nlit (N x) r i) (LMu.bA (List.range (N x)) fun i' =>
      LMu.litP (N x) (LMu.tI a.inputTape x.length i i') (T + r) i'))
      ((PF.nlit hN.fst PolyRaw.snd r).or (PF.bA hN.fst (H := fun q i' =>
        LMu.litP (N q.1) (LMu.tI a.inputTape q.1.length q.2 i') (T + r) i')
        (PF.litP hN.fst.fst PolyRaw.snd (PT.tI _ hn hi PolyRaw.snd) _)))).and
    ((PF.cA _ fun j => PF.bA hN (H := fun x i => .or (LMu.nlit (N x) (th r j) i)
      (LMu.bA (List.range (N x)) fun i' =>
        LMu.litP (N x) (LMu.mW (a.workTapes j).2 i i') (T + th r j) i'))
      ((PF.nlit hN.fst PolyRaw.snd _).or (PF.bA hN.fst (H := fun q i' =>
        LMu.litP (N q.1) (LMu.mW (a.workTapes j).2 q.2 i') (T + th r j) i')
        (PF.litP hN.fst.fst PolyRaw.snd (PT.mW _ hi PolyRaw.snd) _)))).and
    (PF.cA _ fun j => PF.cA _ fun b => PF.bA hN
      (H := fun x i => cellF (N x) r T (a.workTapes j).1 j b i) ?_)))
  rcases (a.workTapes j).1 with _ | s
  · exact PF.iffF hN.fst PolyRaw.snd _ _
  · exact ((PF.lit hN.fst PolyRaw.snd _).and (PF.litP hN.fst PolyRaw.snd (PT.const _) _)).or
      ((PF.nlit hN.fst PolyRaw.snd _).and (PF.iffF hN.fst PolyRaw.snd _ _))

private theorem PF.runF (hN : Bd N) (hS : Bd S) (tr : Ky k Q → Action k Bool Q) (q₀ : Q) (o : Bool)
    :
    PF fun x => LMu.runF x (N x) r (S x) T e tr q₀ o := by
  have hv : PF fun x : List Bool => (LMu.nx (N x))^[T] (.var 0) := PF.nxk hN (PF.const _) T
  refine PF.and ((PF.cA _ fun q => PF.litP hN (PolyRaw.const 0) (PT.const _) _).and
    ((PF.bA hN (H := fun x i => LMu.litP (N x) (i = 1) r i)
      (PF.litP hN.fst PolyRaw.snd (PT.eq PolyRaw.snd (PolyRaw.const 1)) _)).and
    ((PF.cA _ fun j => PF.bA hN (H := fun x i => LMu.litP (N x) (i = S x) (th r j) i)
      (PF.litP hN.fst PolyRaw.snd (PT.eq PolyRaw.snd (hS.fst (β := ℕ)).1) _)).and
    (PF.cA _ fun j => PF.cA _ fun b => PF.bA hN (H := fun x i => LMu.nlit (N x) (ts r j b) i)
      (PF.nlit hN.fst PolyRaw.snd _))))) (PF.and (PF.nu (PF.and ?_ hv)) (PF.mu (PF.or ?_ hv)))
  · exact (PF.cA _ fun κ => (PF.ncond hN κ).or (PF.nxtF hN _)).and
      ((PF.cO _ fun q => PF.lit hN (PolyRaw.const 0) _).or
        (PF.cA _ fun q => PF.nlit hN (PolyRaw.const 0) _))
  · refine (PF.cO _ fun q => PF.lit hN (PolyRaw.const 0) _).and (PF.cA _ fun κ => ?_)
    exact PF.ite (PT.const _) (PF.const _) (PF.ncond hN κ)
end

private theorem Bd.poly (q : Polynomial ℕ) : Bd fun x : List Bool => q.eval x.length := by
  refine ⟨(PolyRaw.comp (PolyRaw.of_bits (polyReplicate q)) PolyRaw.length).congr fun x => by simp,
    q, fun x => eval_mono q (PolyRaw.length_le_encode_list x)⟩

open Cslib.Complexity.Classes MetaMathlibExt.ComplexityTheory in
/-- **Hardness.** Every problem in polynomial space reduces to satisfiability, by formulas whose
models can be read off the atom `0`. -/
private theorem hard {L : DecisionProblem} (hL : L ∈ PSPACE) (o : Bool) : ∃ F : List Bool → Fm, PF F
    ∧
    (∀ x, Nice 0 (F x)) ∧
    (∀ x val env p, sat val env (F x) p → L x = o) ∧
    ∀ x, L x = o → ∃ w : ℕ → Prop, ∀ (val env : ℕ → ℕ → Prop) (p : ℕ),
      (∀ m, val (p + m) 0 ↔ w m) → sat val env (F x) p := by
  classical
  obtain ⟨d, hd⟩ := Set.mem_iUnion.mp hL
  obtain ⟨c₁, c₂, k, Q, hQ, tm, h1, h2, _⟩ := mem_DSPACE_iff.mp hd
  let instLocalAuto1 : Fintype Q := Fintype.ofFinite Q
  let qS : Polynomial ℕ := Polynomial.C c₁ * Polynomial.X ^ d + Polynomial.C c₂
  let qN : Polynomial ℕ := 2 * qS + Polynomial.X + 3
  let S : List Bool → ℕ := fun x => qS.eval x.length
  let N : List Bool → ℕ := fun x => qN.eval x.length
  have hNS : ∀ x, N x = 2 * S x + x.length + 3 := fun x => by simp [N, S, qN]
  let r := Fintype.card Q
  let T := r + 1 + 3 * k
  let e : Q → ℕ := fun q => (Fintype.equivFin Q q).val
  have he : ∀ q, e q < r := fun q => (Fintype.equivFin Q q).isLt
  have hi : Injective e := fun a b h => (Fintype.equivFin Q).injective (Fin.ext h)
  have hw : ∀ x t j, ((rn tm x t).workTapePos j).natAbs ≤ S x := fun x t j => by
    have := pos_le tm (h2 x) t j
    simpa [S, qS] using this
  have hem : ∀ x, (∃ t, Em' tm x o t) ↔ L x = o := fun x => by
    have hind : MultiTapeTM.indicator (langOf L) x = L x := by
      cases hx : L x <;> simp [MultiTapeTM.indicator, langOf, hx]
    have h3 := h1 x
    rw [hind] at h3
    rw [emits_iff tm h3, eq_comm]
  refine ⟨fun x => runF x (N x) r (S x) T e (trF tm) tm.q₀ o, PF.runF (Bd.poly qN) (Bd.poly qS) _ _
      _,
    fun x => nice_runF _ _ _, fun x val env p h => (hem x).mp ?_, fun x hx => ?_⟩
  · exact runF_sound tm (by rw [hNS]; omega) (by rw [hNS]; omega) (hw x) (nice_stepF _).1
      (nice_accF _ _).1 h
  · obtain ⟨t, ht⟩ := (hem x).mpr hx
    exact ⟨_, fun val env p hv => runF_complete tm (by rw [hNS]; omega) he hi rfl
      (by rw [hNS]; omega) (hw x) (nice_stepF _).1 (nice_accF _ _).1 ht hv⟩

end Reduce

section Final
open Cslib.Modal.LinearMuCalculus MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.Classes MetaMathlibExt.ComplexityTheory

private theorem satDec_iff (x : List Bool) : linearMuSatDec x = true ↔
    ∃ toks φ, bitDecode (α := List ℕ) x = some toks ∧ linearMuDecodeList toks = some φ ∧
      LinearMuFormula.Closed φ ∧ linearMuSat φ := by
  unfold linearMuSatDec
  rcases h1 : bitDecode (α := List ℕ) x with _ | toks
  · simp
  · rcases h2 : linearMuDecodeList toks with _ | φ
    · simp [h2]
    · simp [h2]

private theorem validDec_iff (x : List Bool) : linearMuValidDec x = true ↔
    ∃ toks φ, bitDecode (α := List ℕ) x = some toks ∧ linearMuDecodeList toks = some φ ∧
      LinearMuFormula.Closed φ ∧ linearMuValid φ := by
  unfold linearMuValidDec
  rcases h1 : bitDecode (α := List ℕ) x with _ | toks
  · simp
  · rcases h2 : linearMuDecodeList toks with _ | φ
    · simp [h2]
    · simp [h2]

private theorem mcDec_iff (x : List Bool) : linearMuModelCheckDec x = true ↔ ∃ (n : ℕ)
    (edges : List (ℕ × ℕ)) (vals : List (List ℕ)) (start : ℕ) (toks : List ℕ)
    (φ : LinearMuFormula ℕ),
      bitDecode x = some (n, edges, vals, start, toks) ∧ linearMuDecodeList toks = some φ ∧
      LinearMuFormula.Closed φ ∧ start < n ∧ (∀ e ∈ edges, e.1 < n ∧ e.2 < n) ∧
      (∀ w, w < n → ∃ v, v < n ∧ (w, v) ∈ edges) ∧
      linearMuModelCheck edges (fun w a => a ∈ vals.getD w []) start φ := by
  unfold linearMuModelCheckDec
  rcases h1 : bitDecode (α := ℕ × List (ℕ × ℕ) × List (List ℕ) × ℕ × List ℕ) x with
    _ | ⟨n, edges, vals, start, toks⟩
  · simp
  · rcases h2 : linearMuDecodeList toks with _ | φ
    · simp only [h2, Option.some.injEq, Prod.mk.injEq]
      refine iff_of_false (by simp) ?_
      rintro ⟨_, _, _, _, _, _, ⟨rfl, rfl, rfl, rfl, rfl⟩, h3, _⟩
      rw [h2] at h3; simp at h3
    · simp only [h2, Option.some.injEq, Prod.mk.injEq]
      constructor
      · intro h
        split_ifs at h with h3
        exact ⟨_, _, _, _, _, φ, ⟨rfl, rfl, rfl, rfl, rfl⟩, h2, h3⟩
      · rintro ⟨_, _, _, _, _, _, ⟨rfl, rfl, rfl, rfl, rfl⟩, h3, h4⟩
        rw [h2] at h3
        obtain rfl := Option.some.inj h3
        rw [ite_eq_left h4]

private theorem sat_mem : linearMuSatDec ∈ PSPACE :=
  mem_PSPACE_of_PP (PP.satP 0) fun x => by
    rw [satDec_iff, satP_zero]
    unfold linearMuSat
    simp only [exists_sat_iff]

private theorem valid_mem : linearMuValidDec ∈ PSPACE := by
  refine mem_PSPACE_of_PP (P := fun z => (∃ nt, nt < z + 1 ∧ (Lst z nt ∧
    ∃ Ye, Ye < (nt + 1) ^ z.size ∧ ∃ Ys, Ys < (nt + 1) ^ z.size ∧ (ArB z nt Ye Ys ∧ True))) ∧
      ¬ SatP 1 z) ?_ fun x => ?_
  · exact PP.and (PP.ex (PS.var 0).succ (PP.and (PP.lst (PS.var 1) (PS.var 0))
      (PP.ex (PS.powsz (PS.var 0).succ (PS.var 1)) (PP.ex (PS.powsz (PS.var 1).succ (PS.var 2))
        (PP.and (PP.arB (PS.var 3) (PS.var 2) (PS.var 1) (PS.var 0))
          ((PP.eq (PS.const 0) (PS.const 0)).congr fun _ => by simp)))))) (PP.satP 1).not
  · rw [validDec_iff, satP_one, toks_iff (P := fun _ _ _ => True) (R := fun _ => True)
      fun _ _ _ _ _ _ _ => Iff.rfl]
    have key : ∀ φ : LinearMuFormula ℕ, LinearMuFormula.Closed φ →
        (linearMuValid φ ↔ ¬ ∃ val, ¬ sat val (fun _ _ => False) φ 0) := by
      intro φ hc
      unfold linearMuValid
      have h1 := exists_sat_iff (φ := LinearMuFormula.neg φ)
      simp only [sat_neg' hc] at h1
      rw [← h1]; push Not; rfl
    constructor
    · rintro ⟨toks, φ, h1, h2, h3, h4⟩
      refine ⟨⟨toks, φ, h1, h2, h3, trivial⟩, ?_⟩
      rintro ⟨toks', φ', h1', h2', _, h4'⟩
      rw [h1] at h1'
      obtain rfl := Option.some.inj h1'
      rw [h2] at h2'
      obtain rfl := Option.some.inj h2'
      exact (key φ h3).mp h4 h4'
    · rintro ⟨⟨toks, φ, h1, h2, h3, _⟩, h4⟩
      exact ⟨toks, φ, h1, h2, h3, (key φ h3).mpr fun h => h4 ⟨toks, φ, h1, h2, h3, h⟩⟩

private theorem mc_mem : linearMuModelCheckDec ∈ PSPACE :=
  mem_PSPACE_of_PP PP.mcP fun x => by rw [mcDec_iff, mcP_iff]

private theorem dec_tokens {φ : LinearMuFormula ℕ} {P : LinearMuFormula ℕ → Prop} :
    (∃ toks ψ, bitDecode (α := List ℕ) (bitEncode (linearMuTokens φ)) = some toks ∧
      linearMuDecodeList toks = some ψ ∧ P ψ) ↔ P φ := by
  rw [bitDecode_bitEncode]
  constructor
  · rintro ⟨toks, ψ, h1, h2, h3⟩
    obtain rfl := Option.some.inj h1
    rw [linearMuDecodeList_tokens] at h2
    obtain rfl := Option.some.inj h2
    exact h3
  · exact fun h => ⟨_, φ, rfl, linearMuDecodeList_tokens φ, h⟩

private theorem red_of {α : Type} [MetaMathlibExt.BitstringEncoding α] {L L' : DecisionProblem}
    {f : List Bool → α} (hf : PolyRaw f) (h : ∀ x, L x = true ↔ L' (bitEncode (f x)) = true) :
    Cslib.CookLevin.PolyManyOneRed L L' := by
  exact ⟨fun x => bitEncode (f x),
    (PolyRaw.isPolyTime hf).comp MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode,
    fun x => Bool.eq_iff_iff.mpr (h x)⟩

private theorem sat_hard {L : DecisionProblem} (hL : L ∈ PSPACE) :
    Cslib.CookLevin.PolyManyOneRed L linearMuSatDec := by
  obtain ⟨F, h1, h2, h3, h4⟩ := hard hL true
  refine red_of (f := fun x => linearMuTokens (F x)) h1 fun x => ?_
  rw [satDec_iff, dec_tokens (P := fun φ => LinearMuFormula.Closed φ ∧ linearMuSat φ)]
  constructor
  · intro h
    obtain ⟨w, hw⟩ := h4 x h
    exact ⟨(h2 x).1, fun m _ => w m, 0, hw _ _ 0 fun m => by simp⟩
  · rintro ⟨_, val, n, h⟩
    exact h3 x val _ n h

private theorem valid_hard {L : DecisionProblem} (hL : L ∈ PSPACE) :
    Cslib.CookLevin.PolyManyOneRed L linearMuValidDec := by
  obtain ⟨F, h1, h2, h3, h4⟩ := hard hL false
  refine red_of (f := fun x => linearMuTokens (LinearMuFormula.neg (F x))) (PF.neg h1 h2)
    fun x => ?_
  rw [validDec_iff, dec_tokens (P := fun φ => LinearMuFormula.Closed φ ∧ linearMuValid φ)]
  constructor
  · intro h
    refine ⟨closedAt_neg (h2 x).1, fun val n => (sat_neg' (h2 x).1 n).mpr fun h5 => ?_⟩
    have h6 := h3 x val _ n h5
    rw [h] at h6; simp at h6
  · rintro ⟨_, h⟩
    by_contra h5
    obtain ⟨w, hw⟩ := h4 x (Bool.eq_false_iff.mpr h5)
    exact (sat_neg' (h2 x).1 0).mp (h (fun m _ => w m) 0) (hw _ _ 0 fun m => by simp)

private theorem mc_hard {L : DecisionProblem} (hL : L ∈ PSPACE) :
    Cslib.CookLevin.PolyManyOneRed L linearMuModelCheckDec := by
  obtain ⟨F, h1, h2, h3, h4⟩ := hard hL false
  refine red_of (α := ℕ × List (ℕ × ℕ) × List (List ℕ) × ℕ × List ℕ)
    (f := fun x => (2, [(0, 0), (0, 1), (1, 0), (1, 1)], [[], [0]], 0,
      linearMuTokens (.next (LinearMuFormula.neg (F x)))))
    (PolyRaw.pair (PolyRaw.const _) (PolyRaw.pair (PolyRaw.const _) (PolyRaw.pair (PolyRaw.const _)
      (PolyRaw.pair (PolyRaw.const _) (PF.next (PF.neg h1 h2)))))) fun x => ?_
  rw [mcDec_iff, bitDecode_bitEncode]
  constructor
  · intro h
    refine ⟨_, _, _, _, _, _, rfl, linearMuDecodeList_tokens _, closedAt_neg (h2 x).1, by norm_num,
      by simp, fun w hw => ⟨0, by norm_num, by interval_cases w <;> simp⟩, fun π _ => ?_⟩
    rw [sat_next, sat_neg' (h2 x).1]
    intro h5
    have h6 := h3 x _ _ _ h5
    rw [h] at h6; simp at h6
  · rintro ⟨n, edges, vals, start, toks, φ, h5, h6, _, _, _, _, h7⟩
    simp only [Option.some.injEq, Prod.mk.injEq] at h5
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h5
    rw [linearMuDecodeList_tokens] at h6
    obtain rfl := Option.some.inj h6
    by_contra h8
    obtain ⟨w, hw⟩ := h4 x (Bool.eq_false_iff.mpr h8)
    classical
    let π : ℕ → ℕ := fun t => if t = 0 then 0 else if w (t - 1) then 1 else 0
    have hπ : ∀ t, π t = 0 ∨ π t = 1 := by
      intro t; simp only [π]; split_ifs <;> simp
    have h9 := h7 π ⟨by simp [π], fun t => by
      rcases hπ t with h | h <;> rcases hπ (t + 1) with h' | h' <;> simp [h, h']⟩
    rw [sat_next, sat_neg' (h2 x).1] at h9
    refine h9 (hw _ _ _ fun m => ?_)
    have h10 : π (0 + 1 + m) = if w m then 1 else 0 := by
      simp only [π, show 0 + 1 + m ≠ 0 by omega, ite_false, show 0 + 1 + m - 1 = m by omega]
    simp only [h10]
    split_ifs with h11 <;> simp [h11]

end Final

end LMu

/-- **The model checking, satisfiability and validity problems of the linear modal
μ-calculus are PSPACE-complete**, like for linear temporal logic. Source:
M. Y. Vardi, "A temporal fixpoint calculus", POPL 1988, 250-259; cf. A. P. Sistla
and E. M. Clarke, "The complexity of propositional linear temporal logics",
JACM 32 (1985), 733-749. -/
public theorem linear_mu_calculus_pspace_complete :
    (linearMuSatDec ∈ PSPACE ∧ ∀ L : MetaMathlibExt.ComplexityTheory.DecisionProblem,
      L ∈ PSPACE → Cslib.CookLevin.PolyManyOneRed L linearMuSatDec) ∧
    (linearMuValidDec ∈ PSPACE ∧ ∀ L : MetaMathlibExt.ComplexityTheory.DecisionProblem,
      L ∈ PSPACE → Cslib.CookLevin.PolyManyOneRed L linearMuValidDec) ∧
    (linearMuModelCheckDec ∈ PSPACE ∧
      ∀ L : MetaMathlibExt.ComplexityTheory.DecisionProblem,
      L ∈ PSPACE → Cslib.CookLevin.PolyManyOneRed L linearMuModelCheckDec) :=
  ⟨⟨LMu.sat_mem, fun _ => LMu.sat_hard⟩, ⟨LMu.valid_mem, fun _ => LMu.valid_hard⟩,
    ⟨LMu.mc_mem, fun _ => LMu.mc_hard⟩⟩

end MetaMathlibExt.Complexity.KeyTheorems.LinearMuCalculusPSPACEComplete
