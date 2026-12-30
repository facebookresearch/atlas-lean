/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.FirstOrder.NonAbelianVarietyElementaryTheoryKourovka4Problem63.Incidence
public import CSLibExt.TheoryOfComputation.CounterMachineHalting

/-!
# Counter programs in interpreted relations

Use one successor table and one table of reachable register tuples for each instruction.
All other program counters have the empty table. A path from the chosen zero supplies the
input. The clauses only demand totality of successor and closure of the tables: arbitrary
interpretations need not give functions, or even a well-defined quotient on the numbers.
-/

@[expose] public section

namespace Cslib.GroupInterpretation.Machine

open Cslib.Decidability Cslib.CounterMachineEquivalenceWanted Tables

variable (P : List CounterInstr) {G : Type} [Group G]

/-- The registers retained in a configuration. -/
abbrev Reg := Fin (regBound P)

/-- The successor symbol has two arguments. The state predicates take one per register. -/
def Args : Option (Fin P.length) → Type
  | none => Bool
  | some _ => Reg P

instance instFiniteArgs (r : Option (Fin P.length)) : Finite (Args P r) := by
  cases r <;> unfold Args <;> infer_instance

/-- Parameter indices for the root and color guards. -/
abbrev Param := Option (Color (Args P))

variable {P} (g : Param P → G)

/-- Successor, including the requirement that the new endpoint is a number. -/
def Next (x y : G) : Prop :=
  Atom g none y ∧ Reads g none (fun b : Bool ↦ if b then y else x)

/-- A halted state is not allowed in any of the tables. -/
def Reach (pc : ℕ) (v : Reg P → G) : Prop :=
  if h : pc < P.length then Reads g (some ⟨pc, h⟩) v else False

/-- The closure clause for one instruction, with the accessed register `r` in range. -/
def Rule (z : G) (pc : ℕ) (r : Reg P) (v : Reg P → G) : CounterInstr → Prop
  | .inc _ => ∀ y, Next g (v r) y → Reach g (pc + 1) (Function.update v r y)
  | .dec _ => (Overlap (v r) z → Reach g (pc + 1) v) ∧
      ∀ y, Atom g none y → Next g y (v r) → Reach g (pc + 1) (Function.update v r y)
  | .jz _ q => (Overlap (v r) z → Reach g q v) ∧
      ∀ y, Atom g none y → Next g y (v r) → Reach g (pc + 1) v

variable (P) in
/-- The register mentioned at the given program counter. -/
def reg (i : Fin P.length) : Reg P :=
  ⟨instrReg P[i], instrReg_lt (List.getElem_mem _)⟩

/-- Conditions under which every genuine run must be represented. -/
def Legal (z : G) : Prop :=
  Atom g none z ∧ Overlap z z ∧ (∀ x, Atom g none x → ∃ y, Next g x y) ∧
    ∀ i : Fin P.length, ∀ v : Reg P → G, (∀ j, Atom g none (v j)) →
      Reach g i.val v → Rule g z i.val (reg P i) v P[i]

/-- Register zero holds the input, and all others start at zero. -/
def initial (P : List CounterInstr) (z x : G) (j : Reg P) : G := if j.val = 0 then x else z

/-- No path of this length from `x` ends in an initial tuple in a legal interpretation. -/
def Avoid (z : G) : ℕ → G → Prop
  | 0, x => ¬ (Legal g z ∧ Reach g 0 (initial P z x))
  | n + 1, x => ∀ y, ¬ Next g x y ∨ Avoid z n y

private theorem path {z x : G} {n : ℕ} (hx : Atom g none x) (h : ¬ Avoid g z n x) :
    Legal g z ∧ ∃ f : ℕ → G, f 0 = x ∧ (∀ i, Next g (f i) (f (i + 1))) ∧
      Reach g 0 (initial P z (f n)) := by
  classical
  induction n generalizing x with
  | zero =>
    simp only [Avoid, not_not] at h
    choose next hn using h.1.2.2.1
    let step (u : {y // Atom g none y}) : {y // Atom g none y} :=
      ⟨next u.val u.property, (hn u.val u.property).1⟩
    let f (i : ℕ) := step^[i] ⟨x, hx⟩
    refine ⟨h.1, fun i ↦ (f i).val, rfl, fun i ↦ ?_, h.2⟩
    simp only [f, Function.iterate_succ_apply']
    exact hn _ _
  | succ n ih =>
    rw [Avoid, not_forall] at h
    obtain ⟨y, hy⟩ := h
    have hxy := not_not.mp (not_or.mp hy).1
    obtain ⟨hl, f, hf, hs, hr⟩ := ih hxy.1 (not_or.mp hy).2
    refine ⟨hl, fun i ↦ Nat.casesOn (motive := fun _ ↦ G) i x f, rfl, ?_, hr⟩
    rintro (_ | i)
    · change Next g x (f 0)
      rwa [hf]
    · exact hs i

private theorem advance {z : G} {f : ℕ → G} (hf : f 0 = z) (hz : Overlap z z)
    (hn : ∀ i, Atom g none (f i)) (hs : ∀ i, Next g (f i) (f (i + 1)))
    (s : CounterState) (ins : CounterInstr) (r : Reg P) (he : P[s.pc]? = some ins)
    (hr : instrReg ins = r.val)
    (h : Rule g z s.pc r (fun j ↦ f (s.regs j.val)) ins) :
    Reach g (counterStep P s).pc (fun j ↦ f ((counterStep P s).regs j.val)) := by
  have upd (a : ℕ) : (fun j : Reg P ↦ f (Function.update s.regs r.val a j.val)) =
      Function.update (fun j : Reg P ↦ f (s.regs j.val)) r (f a) :=
    (congrArg (f ∘ ·) (Function.update_comp_eq_of_injective s.regs Fin.val_injective r a)).trans
      (Function.comp_update f (s.regs ∘ Fin.val) r a)
  have zero (h0 : s.regs r.val = 0) : Overlap (f (s.regs r.val)) z := by rwa [h0, hf]
  cases ins with
  | inc k =>
    change k = r.val at hr
    subst k
    simp only [counterStep, he, upd]
    exact h _ (hs _)
  | dec k =>
    change k = r.val at hr
    subst k
    rw [Rule] at h
    simp only [counterStep, he, upd]
    cases hv : s.regs r.val with
    | zero =>
      have hu : Function.update (fun j : Reg P ↦ f (s.regs j.val)) r (f (0 - 1)) =
          (fun j : Reg P ↦ f (s.regs j.val)) := by
        funext j
        by_cases hj : j = r
        · subst j; simp [hv]
        · exact Function.update_of_ne hj _ _
      rw [hu]
      exact h.1 (zero hv)
    | succ m => exact h.2 _ (hn m) (by rw [hv]; exact hs m)
  | jz k q =>
    change k = r.val at hr
    subst k
    rw [Rule] at h
    simp only [counterStep, he]
    cases hv : s.regs r.val with
    | zero => exact h.1 (zero hv)
    | succ m => exact h.2 _ (hn m) (by rw [hv]; exact hs m)

/-- A halting run excludes a bad path in every interpretation, including ones with branching
successor or intersecting number representatives. -/
theorem avoid_of_halt {n : ℕ} (h : (counterEval P [n]).Dom) (z : G) : Avoid g z n z := by
  classical
  by_contra bad
  have legal {i : ℕ} {x : G} (e : ¬ Avoid g z i x) : Legal g z := by
    induction i generalizing x with
    | zero => rw [Avoid, not_not] at e; exact e.1
    | succ i ih =>
      rw [Avoid, not_forall] at e
      obtain ⟨y, hy⟩ := e
      exact ih (not_or.mp hy).2
  obtain ⟨hl, f, hf, hs, hr⟩ := path g (legal bad).1 bad
  have hn (i : ℕ) : Atom g none (f i) := by
    cases i with
    | zero => rw [hf]; exact hl.1
    | succ i => exact (hs i).1
  let run (t : ℕ) := counterExecN P t (counterInit [n])
  have all (t : ℕ) : Reach g (run t).pc (fun j ↦ f ((run t).regs j.val)) := by
    induction t with
    | zero =>
      change Reach g 0 (fun j ↦ f ([n].getD j.val 0))
      convert hr using 1
      funext j
      cases hj : j.val <;> simp [initial, hj, hf]
    | succ t ih =>
      have lt : (run t).pc < P.length := by
        by_contra hlt
        simp [Reach, hlt] at ih
      let i : Fin P.length := ⟨(run t).pc, lt⟩
      have hc := hl.2.2.2 i _ (fun j ↦ hn ((run t).regs j.val)) ih
      change Reach g (counterExecN P (t + 1) _).pc _
      simp only [run, counterExecN, Function.iterate_succ_apply']
      exact advance g hf hl.2.1 hn hs (run t) P[i] (reg P i)
        (List.getElem?_eq_getElem lt) rfl hc
  obtain ⟨t, ht⟩ := counterEval_dom_iff.mp h
  have impossible := all t
  simp [run, Reach, Nat.not_lt.mpr ht] at impossible

/-! ### The countermodel for nonhalting input -/

open MathlibExt.GroupTheory.FormationVarietyPGroupsKourovka11Problem21Wanted (SatisfiesLaws)

variable {B : Type} [Group B] {n : ℕ}

private def state (P : List CounterInstr) (n t : ℕ) := counterExecN P t (counterInit [n])

private def data (P : List CounterInstr) (n : ℕ) : ∀ r, (Args P r → ℕ) → Prop
  | none, a => a true = a false + 1
  | some i, a => ∃ t, (state P n t).pc = i.val ∧ ∀ j : Reg P, a j = (state P n t).regs j.val

private noncomputable abbrev guards (P : List CounterInstr) (n : ℕ) (c : Coeff B) :=
  (graph (data P n)).guards c

variable {c : Coeff B}

private theorem next_iff {x y : (graph (data P n)).Model c} {a b : ℕ}
    (hx : Number x a) (hy : Number y b) : Next (guards P n c) x y ↔ b = a + 1 := by
  have code : ∀ i : Bool, Number (if i then y else x) (if i then b else a) := by
    rintro (_ | _)
    · exact hx
    · exact hy
  exact (and_iff_right (number_iff.mpr ⟨b, hy⟩)).trans
    (reads_iff (T := data P n) (r := none) (x := fun i : Bool ↦ if i then y else x)
      (a := fun i : Bool ↦ if i then b else a) code)

private theorem reach_state (nh : ¬ (counterEval P [n]).Dom) (t : ℕ)
    {v : Reg P → (graph (data P n)).Model c}
    (hv : ∀ j, Number (v j) ((state P n t).regs j.val)) :
    Reach (guards P n c) (state P n t).pc v := by
  have lt : (state P n t).pc < P.length :=
    Nat.lt_of_not_ge fun h ↦ nh (counterEval_dom_iff.mpr ⟨t, h⟩)
  rw [Reach, dite_eq_left lt]
  exact (reads_iff (T := data P n) (r := some ⟨_, lt⟩) (x := v)
    (a := fun j : Reg P ↦ (state P n t).regs j.val) hv).mpr ⟨t, rfl, fun _ ↦ rfl⟩

private theorem closed_step {z : (graph (data P n)).Model c} (hz : Number z 0)
    (s : CounterState) (ins : CounterInstr) (r : Reg P) (he : P[s.pc]? = some ins)
    (hr : instrReg ins = r.val) (v : Reg P → (graph (data P n)).Model c)
    (hv : ∀ j, Number (v j) (s.regs j.val))
    (go : ∀ w : Reg P → (graph (data P n)).Model c,
      (∀ j, Number (w j) ((counterStep P s).regs j.val)) →
        Reach (guards P n c) (counterStep P s).pc w) :
    Rule (guards P n c) z s.pc r v ins := by
  have upd {y : (graph (data P n)).Model c} {a : ℕ} (hy : Number y a) (j : Reg P) :
      Number (Function.update v r y j) (Function.update s.regs r.val a j.val) := by
    by_cases hj : j = r
    · subst j; simpa using hy
    · rw [Function.update_of_ne hj, Function.update_of_ne (mt Fin.ext hj)]
      exact hv j
  cases ins with
  | inc k =>
    change k = r.val at hr
    subst k
    simp only [counterStep, he] at go
    intro y hy
    obtain ⟨m, hm⟩ := number_iff.mp hy.1
    exact go _ (upd ((next_iff (hv r) hm).mp hy ▸ hm))
  | dec k =>
    change k = r.val at hr
    subst k
    simp only [counterStep, he] at go
    constructor
    · intro h
      have h0 := (number_eq (hv r) hz).mp h
      have e : Function.update s.regs r.val (s.regs r.val - 1) = s.regs := by
        rw [show s.regs r.val - 1 = s.regs r.val by simp [h0], Function.update_eq_self]
      rw [e] at go
      exact go v hv
    · intro y hy h
      obtain ⟨m, hm⟩ := number_iff.mp hy
      have heq := (next_iff hm (hv r)).mp h
      apply go
      rw [heq]
      exact upd hm
  | jz k q =>
    change k = r.val at hr
    subst k
    simp only [counterStep, he] at go
    constructor
    · intro h
      rw [ite_eq_left ((number_eq (hv r) hz).mp h)] at go
      exact go v hv
    · intro y hy h
      obtain ⟨m, hm⟩ := number_iff.mp hy
      have heq := (next_iff hm (hv r)).mp h
      rw [ite_eq_right (show s.regs r.val ≠ 0 by omega)] at go
      exact go v hv

private theorem legal_model (nh : ¬ (counterEval P [n]).Dom)
    {z : (graph (data P n)).Model c} (hz : Number z 0) : Legal (guards P n c) z := by
  refine ⟨number_iff.mpr ⟨_, hz⟩, (number_eq hz hz).mpr rfl, ?_, ?_⟩
  · intro x hx
    obtain ⟨m, hm⟩ := number_iff.mp hx
    obtain ⟨y, hy⟩ := (graph (data P n)).exists_rep c (.number (m + 1))
    exact ⟨y, (next_iff hm hy).mpr rfl⟩
  · intro i v hv h
    choose a ha using fun j ↦ number_iff.mp (hv j)
    rw [Reach, dite_eq_left i.isLt] at h
    obtain ⟨t, ht, hr⟩ := (reads_iff (T := data P n) (r := some i) (x := v) (a := a) ha).mp h
    rw [← ht]
    refine closed_step hz (state P n t) P[i] (reg P i) ?_ rfl v ?_ ?_
    · rw [ht]; exact List.getElem?_eq_getElem i.isLt
    · intro j; rw [← hr j]; exact ha j
    · intro w hw
      have e : counterStep P (state P n t) = state P n (t + 1) := by
        simp only [state, counterExecN, Function.iterate_succ_apply']
      rw [e] at hw ⊢
      exact reach_state nh (t + 1) hw

/-- For nonhalting input, actual reachable tuples give a countermodel in every variety
with a coefficient group. -/
theorem countermodel {W : Set (FreeGroup ℕ)} (h : SatisfiesLaws W B) (c : Coeff B)
    (nh : ¬ (counterEval P [n]).Dom) : ∃ (H : Type) (_ : Group H), SatisfiesLaws W H ∧
      ∃ (g : Param P → H) (z : H), ¬ Avoid g z n z := by
  let d := graph (data P n)
  choose f hf using fun m ↦ d.exists_rep c (.number m)
  refine ⟨d.Model c, inferInstance, laws_power h _, guards P n c, f 0, ?_⟩
  suffices ∀ i k, i + k = n → ¬ Avoid (guards P n c) (f 0) k (f i) from this 0 n (by simp)
  intro i k
  induction k generalizing i with
  | zero =>
    intro e
    rw [Nat.add_zero] at e
    subst i
    rw [Avoid, not_not]
    refine ⟨legal_model nh (hf 0), reach_state nh 0 ?_⟩
    intro j
    change Number (initial P (f 0) (f n) j) ([n].getD j.val 0)
    cases hj : j.val with
    | zero => simpa [initial, hj] using hf n
    | succ m => simpa [initial, hj] using hf 0
  | succ k ih =>
    intro e hbad
    exact (hbad (f (i + 1))).elim (fun hno ↦ hno ((next_iff (hf i) (hf (i + 1))).mpr rfl))
      (ih (i + 1) (by omega))

end Cslib.GroupInterpretation.Machine
