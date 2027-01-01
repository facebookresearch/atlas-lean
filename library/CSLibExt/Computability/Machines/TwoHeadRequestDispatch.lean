/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Group.Abs
public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Order.Bounds.Basic
import Mathlib.Tactic

/-! # Minimum total movement of two tape heads with ordered cell requests -/

@[expose] public section
namespace HeadDispatch

/-- **A served trace lists both head positions at each request time.**
At least one position must equal the requested address. The other head may move too,
and the two heads may occupy the same cell.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, multiple heads, pp. 11–12,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
describes independently moving tape heads. Defined here. -/
def Serves : List Int → List (Int × Int) → Prop
  | [],[] => True | x::s,p::ps => (p.1=x ∨ p.2=x) ∧ Serves s ps | _,_ => False

/-- **Total motion adds both heads' travelled distances between consecutive snapshots.**
Addresses lie on a two-sided integer line. Motion of the two heads is charged separately,
including simultaneous motion; the objective is not elapsed clock time.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, multiple heads, pp. 11–12,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
head positions on a tape. Defined here. -/
def motion (a b : Int) : List (Int × Int) → Int
  | [] => 0 | (c,d)::ps => |a-c|+|b-d|+motion c d ps

/-- **A lazy trace takes the chosen head straight to the request and leaves its partner still.**
A false bit chooses the first head. A list of choices of the same length as the requests
fully determines the trace; shorter lists truncate the construction.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, multiple heads, pp. 11–12,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text describes
multiple heads. Defined here. -/
def lazyTrace (a b : Int) : List Int → List Bool → List (Int × Int)
  | x::s,false::bs => (x,b)::lazyTrace x b s bs | x::s,true::bs => (a,x)::lazyTrace a x s bs
  | _,_ => []

/-- **The optimal value compares the two possible serving heads at the next requested address.** In
each lazy branch of this recurrence, after the first request one current position is that address;
the other position is the initial or last assigned location of the idle head.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, multiple heads, pp. 11–12,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source
describes the tape-head model. Defined here. -/
def best (a b : Int) : List Int → Int
  | [] => 0 | x::s => min (|a-x|+best x b s) (|b-x|+best a x s)

/-- **An optimal lazy trace has the same minimum cost as arbitrary feasible repositioning.**
The request order and both initial positions are fixed. Repositioning either head before
it is needed cannot improve the optimum, including when requests repeat or are empty.
The returned choices certify actual attainment, not just an infimum over costs.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, multiple heads, pp. 11–12,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
the multihead setting. Proved here. -/
theorem optimum (a b : Int) (rs : List Int) :
    (∃ bits : List Bool,bits.length=rs.length ∧ Serves rs (lazyTrace a b rs bits) ∧
      motion a b (lazyTrace a b rs bits)=best a b rs) ∧
    IsLeast {c | ∃ ps,Serves rs ps ∧ motion a b ps=c} (best a b rs) := by
  have attain (s : List Int) (c d : Int) : ∃ bits : List Bool,bits.length=s.length ∧
      Serves s (lazyTrace c d s bits) ∧ motion c d (lazyTrace c d s bits)=best c d s := by
    induction s generalizing c d with
    | nil => exact ⟨[],rfl,trivial,rfl⟩
    | cons x s ih => by_cases l : |c-x|+best x d s≤|d-x|+best c x s
                     · obtain ⟨bs,len,ok,m⟩ := ih x d; refine ⟨false::bs,by simp [len],?_⟩
                       simp [lazyTrace,Serves,motion,best,min_eq_left l,ok,m]
                     · obtain ⟨bs,len,ok,m⟩ := ih c x; refine ⟨true::bs,by simp [len],?_⟩
                       simp [lazyTrace,Serves,motion,best,min_eq_right (le_of_not_ge l),ok,m]
  have bound (s : List Int) (ps : List (Int × Int)) (x y c d : Int) (ok : Serves s ps) :
      best x y s≤|x-c|+|y-d|+motion c d ps := by
    induction s generalizing ps x y c d with
    | nil => cases ps with
      | nil => change 0≤|x-c|+|y-d|+0; positivity
      | cons p ps => contradiction
    | cons z s ih => cases ps with
      | nil => contradiction
      | cons p ps => obtain ⟨u,v⟩ := p; obtain ⟨chosen,valid⟩ := ok; rcases chosen with rfl|rfl
                     · have next := ih ps u y u v valid
                       simp only [sub_self,abs_zero,zero_add] at next
                       apply (min_le_left _ _).trans; change _≤_+(_+_+_)
                       linarith [abs_sub_le x c u,abs_sub_le y d v]
                     · have next := ih ps x v u v valid
                       simp only [sub_self,abs_zero,add_zero] at next
                       apply (min_le_right _ _).trans; change _≤_+(_+_+_)
                       linarith [abs_sub_le x c u,abs_sub_le y d v]
  obtain ⟨bs,len,ok,m⟩ := attain rs a b; refine ⟨⟨bs,len,ok,m⟩,⟨_,ok,m⟩,?_⟩
  rintro c ⟨ps,h,rfl⟩; simpa using bound rs ps a b a b h

end HeadDispatch
