/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic

/-! # First-stop prefixes and bounded exhaustive binary advice -/

@[expose] public section
namespace StopFrontier

/-- **Read successive advice bits until exhaustion or the first terminal decision.**
A result of none denotes a live configuration when the input runs out. The classifier is
consulted before consuming the next bit, including at the initial and final configurations.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 9, §§9.4–9.5, pp. 2–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. This models a
binary choice per transition in the bounded replay procedure. -/
def replay {Q : Type*} (stop : Q → Option Bool) (next : Q → Bool → Q) (q : Q) :
    List Bool → Option Bool
  | [] => stop q
  | b::w => match stop q with | some v => some v | none => replay stop next (next q b) w

/-- **Index terminal cylinders and live leaves at a fixed horizon.**
A terminal node is recorded once, with its consumed prefix and answer. A live node at the
horizon has tag none. Tags on all shorter records are therefore definitive answers.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 9, §§9.4–9.5, pp. 2–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. This compressed
account represents many fixed-length advice strings by one record. -/
def frontier {Q : Type*} (stop : Q → Option Bool) (next : Q → Bool → Q) :
    Nat → Q → List (List Bool × Option Bool)
  | 0,q => [([],stop q)]
  | t+1,q => match stop q with
    | some v => [([],some v)]
    | none => (frontier stop next t (next q false)).map (fun (w,v) => (false::w,v)) ++
              (frontier stop next t (next q true)).map (fun (w,v) => (true::w,v))

/-- **All binary tapes of the given horizon in prefix-block order.**
There is one empty tape at horizon zero; a positive horizon partitions by the first bit.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 9, §§9.4–9.5, pp. 2–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. This is the
exhaustive layer against which the compressed records are checked. -/
def tapes : Nat → List (List Bool)
  | 0 => [[]]
  | t+1 => (tapes t).map (false::·) ++ (tapes t).map (true::·)

/-- **Weigh each selected record by the number of its unused suffixes.**
For any test on the answer or live tag, the weighted sum over the frontier exactly equals
the exhaustive number of passing tapes. Thus testing for positive accepting mass and for
absence of live mass gives the two bounded replay decisions. Every live record uses the
entire horizon. This statement allows repeated configurations and does not assume halting.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 9, §§9.4–9.5, pp. 2–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture tests
acceptance and completion by exhaustive replay. The exact multiplicities after shortening
tapes at first halt are proved here. -/
theorem count {Q : Type*} (stop : Q → Option Bool) (next : Q → Bool → Q) (t : Nat) (q : Q)
    (P : Option Bool → Bool) :
    ((tapes t).map (fun w => (P (replay stop next q w)).toNat)).sum =
      ((frontier stop next t q).map (fun (w,v) => (P v).toNat*2^(t-w.length))).sum ∧
    ∀ w v, (w,v) ∈ frontier stop next t q → w.length ≤ t ∧ (v=none → w.length=t) := by
  have size (n) : (tapes n).length=2^n := by
    induction n with | zero => rfl | succ n ih => simp [tapes,ih,pow_succ]; omega
  induction t generalizing q with
  | zero => simp [tapes,frontier,replay]
  | succ t ih =>
    cases e : stop q with
    | some v =>
      have term (w : List Bool) : replay stop next q w=some v := by cases w <;> simp [replay,e]
      simp [frontier,e,term,size,Nat.mul_comm]
    | none =>
      obtain ⟨a,pa⟩ := ih (next q false); obtain ⟨b,pb⟩ := ih (next q true)
      constructor
      · simpa [tapes,frontier,e,List.map_map,Function.comp_def,replay] using congrArg₂ (·+·) a b
      · intro w v h; simp only [frontier,e,List.mem_append,List.mem_map,Prod.exists] at h
        rcases h with ⟨w',v',m,h⟩|⟨w',v',m,h⟩ <;> cases h
        · have z := pa _ _ m; exact ⟨Nat.succ_le_succ z.1,fun h => congrArg Nat.succ (z.2 h)⟩
        · have z := pb _ _ m; exact ⟨Nat.succ_le_succ z.1,fun h => congrArg Nat.succ (z.2 h)⟩

end StopFrontier
