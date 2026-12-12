/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic

/-! # Binary tape read-report consistency under predetermined writes -/

@[expose] public section
namespace ReadRepair
open Finset

/-- **Each trace entry is a known write or a claimed read of one binary cell.**
The event list is fixed. A wrong read report does not change any later address or write.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, tape reads and writes, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text specifies
tape reads and writes. Defined here. -/
inductive Event (I : Type*) where
  | write (i : I) (b : Bool) | report (i : I) (b : Bool)

/-- **The loss on an initial tape counts incorrect claimed read symbols.**
Known writes have no cost and replace the addressed cell.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, tape reads and writes, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text specifies
tape reads and writes. Defined here. -/
def loss {I : Type*} [DecidableEq I] (t : I → Bool) : List (Event I) → Nat
  | [] => 0 | .write i b::s => loss (Function.update t i b) s
  | .report i b::s => (decide (t i≠b)).toNat+loss t s

/-- **A report summary has a forced-error count and one pair of free-report counts per cell.**
The initial table records which cells already have known values. A report after a known
write contributes only to forced error. Before the first write to a cell the two counts
record claims of false and true respectively.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, tape reads and writes, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text specifies
tape reads and writes. Defined here. -/
def summary {I : Type*} [DecidableEq I] (known : I → Option Bool) :
    List (Event I) → Nat × (I → Bool → Nat)
  | [] => (0,fun _ _ => 0)
  | .write i b::s => summary (Function.update known i (some b)) s
  | .report i b::s => let (k,f) := summary known s
                      match known i with
                      | some c => (k+(decide (c≠b)).toNat,f)
                      | none => (k,fun j c => f j c+(decide (j=i ∧ c=b)).toNat)

/-- **The best initial tape uses a report majority at each unwritten cell.**
For a finite address type, the minimum number of mistakes is forced error plus the sum
of minority report counts. Either initial bit is optimal at a tie, including an unobserved
cell. All other cells have exactly one optimal value, so the number of optimal initial
tapes is two to the number of ties.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, tape reads and writes, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text specifies
tape reads and writes. Proved here. -/
theorem optimal {I : Type*} [Fintype I] [DecidableEq I] (s : List (Event I)) :
    let (base,f) := summary (fun _ => none) s
    let best := base+∑ i, min (f i false) (f i true)
    (∀ t, best≤loss t s) ∧
    (∀ t, loss t s=best ↔ ∀ i, f i (!(t i))=min (f i false) (f i true)) ∧
    Nat.card {t : I → Bool // loss t s=best}=2^(univ.filter fun i => f i false=f i true).card := by
  classical
  have law (ops : List (Event I)) (u : I → Option Bool) (t : I → Bool) :
      loss (fun i => (u i).getD (t i)) ops=
      (summary u ops).1+∑ i, (summary u ops).2 i (!(t i)) := by
    induction ops generalizing u with
    | nil => simp [loss,summary]
    | cons op ops ih => cases op with
      | write i b =>
        have eq : Function.update (fun j => (u j).getD (t j)) i b=
            fun j => ((Function.update u i (some b)) j).getD (t j) := by
          funext j; by_cases e : j=i <;> simp [e]
        simpa only [loss,summary,eq] using ih (Function.update u i (some b))
      | report i b => cases e : u i with
        | some c => simp [loss,summary,e,ih]; omega
        | none =>
          have masks : (∑ j, (decide (j=i ∧ (!(t j))=b)).toNat)=(decide (t i≠b)).toNat := by
            rw [sum_eq_single i] <;> simp_all; cases h : t i <;> cases b <;> simp_all
          simp only [loss,summary,e,Option.getD_none,ih,sum_add_distrib,masks]; omega
  rcases e : summary (fun _ : I => none) s with ⟨base,f⟩; dsimp only
  have exactLoss (t : I → Bool) : loss t s=base+∑ i,f i (!(t i)) := by
    simpa only [e,Option.getD_none] using law s (fun _ => none) t
  let m (i : I) := min (f i false) (f i true)
  have le (t : I → Bool) (i : I) : m i≤f i (!(t i)) := by cases t i <;> simp [m]
  have cond (t : I → Bool) : loss t s=base+∑ i,m i ↔ ∀ i,f i (!(t i))=m i := by
    rw [exactLoss,Nat.add_left_cancel_iff,eq_comm,sum_eq_sum_iff_of_le (fun i _ => le t i)]
    simp [eq_comm]
  refine ⟨fun t => by rw [exactLoss]; exact Nat.add_le_add_left (sum_le_sum fun i _ => le t i) _,
    cond,?_⟩
  let U := univ.filter (fun i => f i false=f i true)
  let restore (g : U → Bool) (i : I) := if h : i ∈ U then g ⟨i,h⟩ else decide (f i false<f i true)
  have ok (g : U → Bool) : loss (restore g) s=base+∑ i,m i := by
    apply (cond _).2; intro i; by_cases h : i ∈ U
    · have eq : f i false=f i true := by simpa [U] using h
      cases c : (restore g i) <;> simp [m,eq]
    · by_cases lt : f i false<f i true <;> simp [restore,h,m,lt] <;> omega
  let iso : {t : I → Bool // loss t s=base+∑ i,m i} ≃ (U → Bool) := {
    toFun := fun t i => t.val i
    invFun := fun g => ⟨restore g,ok g⟩
    left_inv := by intro t; apply Subtype.ext; funext i; by_cases h : i ∈ U
                   · simp [restore,h]
                   · have eq := (cond _).1 t.property i
                     have ne : f i false≠f i true := by simpa [U] using h
                     cases b : t.val i <;> simp_all [restore,m]; omega
    right_inv := by intro g; funext i; simp [restore,i.property] }
  rw [Nat.card_congr iso,Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_bool,
    Fintype.card_coe]

end ReadRepair
