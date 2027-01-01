/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Fintype.Basic
public import Mathlib.Logic.Function.Basic
import Mathlib.Tactic

/-! # Canonical partial actions of addressed Boolean tape scripts -/

@[expose] public section
namespace GuardTape

/-- **A local effect is identity, a constant write, a guarded input-output pair or failure.**
A guarded pair with equal bits need not write. A constant write accepts both bits.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, tape symbols and addressed cells, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
tape symbols. The local effects are specified separately. Defined here. -/
inductive Cell where | keep | put (b : Bool) | only (a b : Bool) | dead
  deriving DecidableEq, Repr

/-- **A local effect returns the output bit precisely on its successful inputs.**

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, tape symbols and addressed cells, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
individual tape cells. Defined here. -/
def act : Cell → Bool → Option Bool
  | .keep,b => some b | .put a,_ => some a | .only a v,b => if a=b then some v else none
  | .dead,_ => none

/-- **A script executes addressed writes and rejecting equality checks in order.**
Each instruction is an address, a Boolean write flag and a bit. A false flag checks
rather than writes; after a mismatch the entire run is absent.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, tape symbols and addressed cells, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture gives
tape cells and their symbols. Defined here. -/
def run {I : Type*} [DecidableEq I] : List (I × Bool × Bool) → (I → Bool) → Option (I → Bool)
  | [],t => some t
  | (i,true,b)::s,t => run s (Function.update t i b)
  | (i,false,b)::s,t => if t i=b then run s t else none

/-- **The row at a tape address records its full partial Boolean action.**
Untouched cells have the identity row. A later check can reject a prior write.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, tape symbols and addressed cells, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
the tape model. Defined here. -/
def row {I : Type*} [DecidableEq I] : List (I × Bool × Bool) → I → Cell
  | [],_ => .keep
  | (i,f,b)::s,j => if i≠j then row s j else match act (row s j) b with
    | none => .dead | some v => if f then .put v else .only b v

/-- **Normalization collapses any script with a dead row to global failure.**
Otherwise its canonical table records exactly the successful input and output behavior.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, tape symbols and addressed cells, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
tape cells. The canonical action is local. Defined here. -/
def normal {I : Type*} [Fintype I] [DecidableEq I] (s : List (I × Bool × Bool)) :=
  if ∀ i,row s i≠.dead then some (row s) else none

private theorem distinguish (c d : Cell)
    (h : ∀ a b, act c a = some b ↔ act d a = some b) : c=d := by
  cases c <;> cases d <;> (try casesm* Bool) <;> simp_all [act,Bool.forall_bool]

/-- **Checked scripts agree on all tapes exactly when their normalized actions agree.**
A successful result is characterized independently at every cell. A nonempty domain
allows a collision of two different initial tapes exactly when an unguarded constant
write erases its original bit; a dead action is vacuously injective on successes.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, tape symbols and addressed cells, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies tape addresses and symbols. Proved here. -/
theorem canonical {I : Type*} [Fintype I] [DecidableEq I] (s t : List (I × Bool × Bool)) :
    (∀ x y,run s x=some y ↔ ∀ i,act (row s i) (x i)=some (y i)) ∧
    ((∀ x,run s x=run t x) ↔ normal s=normal t) ∧
    ((∀ x z y,run s x=some y → run s z=some y → x=z) ↔
      normal s=none ∨ ∀ i b,row s i≠.put b) := by
  classical
  have spec (s : List (I × Bool × Bool)) (x y : I → Bool) : run s x=some y ↔
      ∀ i,act (row s i) (x i)=some (y i) := by
    induction s generalizing x with
    | nil => simp [run,row,act,funext_iff]
    | cons e s ih => obtain ⟨i,f,b⟩ := e; cases f with
      | true => rw [run,ih]; constructor <;> intro h j <;> by_cases e : i=j
                all_goals first | subst j; specialize h i; cases k : act (row s i) b <;>
                                    simp_all [row,act]
                                | specialize h j; simp_all [row,Function.update_of_ne,Ne.symm]
      | false => rw [run]; split_ifs with eq
                 · rw [ih]; constructor <;> intro h j <;> by_cases e : i=j
                   all_goals first | subst j; specialize h i; cases k : act (row s i) b <;>
                                    simp_all [row,act]
                                   | specialize h j; simp_all [row]
                 · simp only [false_iff]; intro h; specialize h i
                   cases k : act (row s i) b <;> simp_all [row,act,Ne.symm]
  have feasible (v : Cell) (h : v≠.dead) : ∃ a b,act v a=some b := by cases v <;> simp_all [act]
  have live {s : List (I × Bool × Bool)} (h : ∀ i,row s i≠.dead) : ∃ x y,run s x=some y := by
    choose x y eq using fun i => feasible _ (h i); exact ⟨x,y,(spec ..).2 eq⟩
  have dead {s : List (I × Bool × Bool)} (h : ¬∀ i,row s i≠.dead) (x) : run s x=none := by
    push Not at h; obtain ⟨i,e⟩ := h; cases r : run s x with
    | none => rfl
    | some y => have bad := (spec ..).1 r i; simp [e,act] at bad
  have patch {s : List (I × Bool × Bool)} {x y} (ok : run s x=some y) (i a b)
      (e : act (row s i) a=some b) :
      run s (Function.update x i a)=some (Function.update y i b) := by
    apply (spec ..).2; intro j; by_cases eq : j=i; · subst j; simpa using e
    simpa [Function.update_of_ne eq] using (spec ..).1 ok j
  have localEq {s t : List (I × Bool × Bool)} (h : ∀ i,row s i≠.dead) (eq : ∀ x,run s x=run t x) :
      row s=row t := by
    obtain ⟨x,y,ok⟩ := live h; have ot : run t x=some y := (eq x).symm.trans ok
    funext i
    have graph (a b) : act (row s i) a=some b ↔ act (row t i) a=some b := by
      constructor
      · intro e; have v := patch ok i a b e; rw [eq] at v; simpa using (spec ..).1 v i
      · intro e; have v := patch ot i a b e; rw [←eq] at v; simpa using (spec ..).1 v i
    exact distinguish _ _ graph
  refine ⟨spec s,?_,?_⟩
  · constructor
    · intro eq; by_cases h : ∀ i,row s i≠.dead
      · simp [normal,localEq h eq]
      · by_cases g : ∀ i,row t i≠.dead
        · obtain ⟨x,y,ok⟩ := live g
          have bad := (dead h x).symm.trans ((eq x).trans ok); contradiction
        · simp [normal,h,g]
    · intro eq x; by_cases h : ∀ i,row s i≠.dead
      · by_cases g : ∀ i,row t i≠.dead
        · have er : row s=row t := by simpa [normal,h,g] using eq
          have both (y) : run s x=some y ↔ run t x=some y := by rw [spec,spec,er]
          cases e : run s x with
          | some y => exact ((both y).1 e).symm
          | none => cases f : run t x with
            | none => rfl
            | some z => have bad := (both z).2 f; rw [e] at bad; contradiction
        · simp [normal,h,g] at eq
      · by_cases g : ∀ i,row t i≠.dead
        · simp [normal,h,g] at eq
        · rw [dead h,dead g]
  · constructor
    · intro unique; by_cases h : ∀ i,row s i≠.dead
      · right; intro i b unit; obtain ⟨x,y,ok⟩ := live h
        have p := patch ok i false b (by simp [unit,act])
        have q := patch ok i true b (by simp [unit,act])
        have same := congrFun (unique _ _ _ p q) i; simp at same
      · left; simp [normal,h]
    · rintro (no|local') x z y a b
      · have h := (spec ..).1 a; by_cases g : ∀ i,row s i≠.dead
        · simp [normal,g] at no
        · rw [dead g] at a; contradiction
      · funext i; have p := (spec ..).1 a i; have q := (spec ..).1 b i; have ex := local' i
        cases e : row s i <;> simp_all [act]

end GuardTape
