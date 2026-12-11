/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Basic
import Mathlib.Tactic

/-! # Zero-gap coordinates for binary words -/

@[expose] public section
namespace ZeroGaps

/-- **Render a list of completed zero gaps and a final zero tail.**
Each completed length emits that many zeros followed by one, even for a zero-length gap.
The final length emits only zeros. In particular the empty word has no completed gap and
final length zero.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 2,
§2.3, p. 4, <https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The
source expression repeats bounded gaps ending in one, then emits a final gap. -/
def render (gs : List Nat) (tail : Nat) : List Bool := match gs with
  | [] => List.replicate tail false
  | n::ns => List.replicate n false ++ true :: render ns tail

/-- **Parse the gap lengths, including empty initial and trailing gaps.**
Scan left to right with the current run length. A one commits a completed gap and resets
the counter. At end of input return the final count separately; the public input to the
scan can include zeros already counted on the left.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 2,
§2.3, p. 4, <https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. This
parser implements the expression's factorization. -/
def scan : Nat → List Bool → List Nat × Nat
  | n, [] => ([],n)
  | n, false::w => scan (n+1) w
  | n, true::w => let r := scan 0 w; (n::r.1,r.2)

private theorem back (w : List Bool) (n : Nat) :
    render (scan n w).1 (scan n w).2 = List.replicate n false ++ w := by
  induction w generalizing n with
  | nil => simp [scan,render]
  | cons b w ih => cases b with
    | false => rw [scan,ih,List.replicate_succ']; simp [List.append_assoc]
    | true => simp [scan,render,ih]

private theorem advance (k n : Nat) (w : List Bool) :
    scan n (List.replicate k false ++ w) = scan (n+k) w := by
  induction k generalizing n with
  | zero => simp
  | succ k ih => simp only [List.replicate_succ,List.cons_append,scan,ih]; congr 1; omega

private theorem inverse (gs : List Nat) (t : Nat) : scan 0 (render gs t) = (gs,t) := by
  induction gs with
  | nil => simpa [render,scan] using advance t 0 []
  | cons n ns ih => simp [render,advance,scan,ih]

private def safe (k : Nat) : Nat → List Bool → Bool
  | n, [] => decide (n < k)
  | n, false::w => safe k (n+1) w
  | n, true::w => decide (n < k) && safe k 0 w

private theorem gapSafe (k : Nat) (w : List Bool) (n : Nat) : safe k n w = true ↔
    (∀ m ∈ (scan n w).1, m < k) ∧ (scan n w).2 < k := by
  induction w generalizing n with
  | nil => simp [scan,safe]
  | cons b w ih => cases b <;> simp [scan,safe,ih,and_assoc]

private theorem factor_step {k : Nat} (pos : 0 < k) (n : Nat) (w : List Bool) :
    (∃ a b : List Bool, List.replicate n false ++ true::w = a ++ List.replicate k false ++ b) ↔
      k ≤ n ∨ ∃ a b : List Bool, w = a ++ List.replicate k false ++ b := by
  induction n with
  | zero =>
    simp only [List.replicate_zero,List.nil_append]; constructor
    · rintro ⟨a,b,e⟩; cases a with
      | nil => cases k with
        | zero => omega
        | succ k => simp [List.replicate_succ] at e
      | cons x a => exact Or.inr ⟨a,b,(List.cons.inj e).2⟩
    · rintro (h|⟨a,b,rfl⟩); · omega
      exact ⟨true::a,b,rfl⟩
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append]; constructor
    · rintro ⟨a,b,e⟩; cases a with
      | nil =>
        have pre : (List.replicate k false).IsPrefix (List.replicate (n+1) false ++ true::w) :=
          ⟨b,by simpa [List.replicate_succ] using e.symm⟩
        by_contra! no
        obtain ⟨less,_⟩ := no
        have ix := congrArg (fun u : List Bool => u[n+1]?) pre.choose_spec
        have hlen : n+1 < (List.replicate k false).length := by simpa using less
        simp only [List.getElem?_append_left hlen,List.getElem?_replicate,less,↓reduceIte] at ix
        simp at ix
      | cons x a => rcases ih.1 ⟨a,b,(List.cons.inj e).2⟩ with h | h
                    · exact Or.inl (by omega)
                    · exact Or.inr h
    · rintro (h|⟨a,b,e⟩)
      · refine ⟨[],List.replicate (n+1-k) false ++ true::w,?_⟩
        rw [←List.cons_append,←List.replicate_succ]; simp [←List.append_assoc,h]
      · exact ⟨false :: (List.replicate n false ++ true::a),b,by simp [e,List.append_assoc]⟩

/-- **Bounded gap coordinates for the four-zero avoidance expression.**
A word has exactly one representation as zero runs separated by ones. In that representation
it belongs to the gap expression with bound three exactly when all completed gaps and the
final tail are shorter than four. The same test works for any positive cutoff $k$: no
contiguous copy of $k$ zeros occurs precisely when all these lengths are less than $k$.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 2,
§2.3, p. 4, <https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The
cutoff four is the source example; the uniqueness and general cutoff are proved here. -/
theorem coordinates (w : List Bool) (k : Nat) (hk : 0 < k) :
    (∀ gs t, render gs t = w ↔ (gs,t) = scan 0 w) ∧
    ((¬∃ a b : List Bool, w = a ++ List.replicate k false ++ b) ↔
      (∀ n ∈ (scan 0 w).1, n < k) ∧ (scan 0 w).2 < k) := by
  constructor
  · intro gs t; constructor
    · rintro rfl; exact (inverse gs t).symm
    · intro e; rw [←show render (scan 0 w).1 (scan 0 w).2 = w by simpa using back w 0]
      exact congrArg (fun p : List Nat × Nat => render p.1 p.2) e
  · generalize h : scan 0 w = pair
    obtain ⟨gs,t⟩ := pair
    have hw : w = render gs t := by have e := back w 0; simpa [h] using e.symm
    rw [hw]; clear hw h w
    induction gs with
    | nil =>
      simp only [render,List.not_mem_nil,false_implies,forall_const,true_and]
      constructor
      · intro no; by_contra! large; apply no; exact ⟨[],List.replicate (t-k) false,by simp [large]⟩
      · rintro small ⟨a,b,e⟩; have := congrArg List.length e; simp at this; omega
    | cons n gs ih => rw [render,factor_step hk]; simp_all [and_assoc]

end ZeroGaps
