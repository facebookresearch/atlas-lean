/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Languages.InorderRegisterSpineRotationIslands
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.List.Basic
import Mathlib.Tactic

/-! # Balanced batches of ordered parse orientations -/

@[expose] public section
namespace TurnReplay
open Finset

/-- **A full binary shape keeps its fork and leaf occurrences distinct.**

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies binary parse shapes. We use the ordered trees of `RegisterIslands`. -/
abbrev Shape := RegisterIslands.Tree

namespace Shape
export RegisterIslands.Tree (leaf fork)
end Shape

/-- **Each terminal occurrence counts once in the size of a child block.**

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The notes supply
binary parse shapes. The leaf count is `RegisterIslands.size`. -/
abbrev count : Shape → Nat := RegisterIslands.size

/-- **Pooled leaf ranks are indexed by their original occurrence, not by their new order.**
For a batch of $M$ orientations, give the number of flips at each fork address
and the pooled starting position. All leaves in the left child gain the size of
the right child on each flip, and right leaves gain the left size on nonflips.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies ordered full forks. The pooled-rank map is local. Defined here. -/
def profile : Shape → Nat → (List Bool → Nat) → Nat → List Nat
  | .leaf,_,_,off => [off]
  | .fork l r,M,c,off => profile l M (fun s => c (false::s)) (off+c []*count r) ++
      profile r M (fun s => c (true::s)) (off+(M-c [])*count l)

/-- **A path of addressed forks uses a single shared batch clock.**
For $M>0$ and $0\le c\le M$, `give` is a bit. At offset $s$ an occurrence gets a flip
exactly when its assigned block crosses a multiple of the batch size. The starting offset is
the sum of the flip totals of strict ancestors, so two leaves sharing a fork always use the
same decision.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
ancestor paths. The batch allocation is local. Defined here. -/
def give (M s a c : Nat) := (a+s+c)/M-(a+s)/M

/-- **Two assignments agree on the fork occurrences of a specified shape.**

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies fork occurrences. The comparison predicate is local. Defined here. -/
def same : Shape → (List Bool → Nat) → (List Bool → Nat) → Prop
  | .leaf,_,_ => True
  | .fork l r,c,d => c []=d [] ∧ same l (fun s => c (false::s)) (fun s => d (false::s)) ∧
    same r (fun s => c (true::s)) (fun s => d (true::s))

/-- **Summing an actual batch of oriented leaf ranks gives the pooled profile.**
A rank in a single orientation starts at its own offset. Pooling these ranks for
the same named leaf over all runs depends only on the fork counts and the total
offset. The orientations in different runs and at different forks need not be
independent.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies binary fork order. The batch aggregation identity is local. Proved here. -/
theorem pool (T : Shape) (M : Nat) (b : Nat → List Bool → Nat) (o : Nat → Nat)
    (bit : ∀ s < M, ∀ a, b s a ≤ 1) (i : Nat) :
    ((profile T M (fun a => ∑ s ∈ range M,b s a) (∑ s ∈ range M,o s))[i]?).getD 0=
      ∑ s ∈ range M,((profile T 1 (b s) (o s))[i]?).getD 0 := by
  have len t N v off : (profile t N v off).length=count t := by
    induction t generalizing v off <;> simp_all [profile, count, RegisterIslands.size]
  induction T generalizing b o i with
  | leaf => cases i <;> simp [profile]
  | fork l r il ir =>
    simp only [profile,List.getElem?_append,len]
    by_cases h : i<count l
    · simp only [h,ite_true]; have e:=il (fun s a => b s (false::a))
        (fun s => o s+b s []*count r) (fun s hs a => bit s hs _) i
      simpa only [sum_add_distrib,←sum_mul] using e
    · simp only [h,ite_false]
      have halves := sum_congr (s₁:=range M) rfl (fun s m =>
        Nat.sub_add_cancel (bit s (mem_range.mp m) []))
      rw [sum_add_distrib] at halves; simp only [sum_const,card_range,smul_eq_mul,mul_one] at halves
      have diff : (∑ s ∈ range M,(1-b s []))=M-∑ s ∈ range M,b s [] := by omega
      have e:=ir (fun s a => b s (true::a)) (fun s => o s+(1-b s [])*count l)
        (fun s hs a => bit s hs _) (i-count l)
      simpa only [sum_add_distrib,←sum_mul,diff] using e

/-- **Leaf rank totals force all fork flip totals, and every path can be balanced at once.**
Two batches of $M$ runs on the same shape with the same total starting offset give identical
observed rank sums precisely when their flip totals agree at every internal address. Using
$M\ge1$ runs, replay those totals with one common clock over all paths. Each fork is flipped
in exactly its prescribed number of runs. The load in every run on a path of total $T$ is a
floor or a ceiling of $T/M$. In particular the least possible worst load is attained on
all paths simultaneously, not by choosing a different orientation batch for
each leaf.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
full binary parses. The inverse and balanced replay are local. Proved here. -/
theorem replay (M : Nat) (mp : 0 < M) :
    (∀ T c d off,(∀ a,c a≤M) → (∀ a,d a≤M) → (profile T M c off=profile T M d off ↔ same T c d)) ∧
      (∀ a c,c≤M → (∑ s ∈ range M,give M s a c)=c ∧ ∀ s,give M s a c≤1) ∧
      ∀ xs : List Nat,∀ s<M,
        let total := ((xs.foldl (fun z c => (z.1+c,z.2+give M s z.1 c)) (0,0)).2)
        xs.sum/M≤total ∧ total≤(xs.sum+(M-1))/M := by
  have pos t : 0<count t := by induction t <;> simp_all [count, RegisterIslands.size]
  have len t c off : (profile t M c off).length=count t := by
    induction t generalizing c off <;> simp_all [profile, count, RegisterIslands.size]
  have moment t c off (bound : ∀ a,c a≤M) :
      2*(profile t M c off).sum+M*count t=2*count t*off+M*(count t)^2 := by
    induction t generalizing c off with
    | leaf => simp [profile, count, RegisterIslands.size]
    | fork l r il ir =>
      have hl := il (fun s => c (false::s)) (off+c []*count r) (fun _ => bound _)
      have hr := ir (fun s => c (true::s)) (off+(M-c [])*count l) (fun _ => bound _)
      have low:=bound []
      simp only [profile, List.sum_append, count, RegisterIslands.size] at hl hr ⊢
      zify [low] at hl hr ⊢; nlinarith only [hl,hr]
  constructor
  · intro t; induction t with
    | leaf => simp [profile,same]
    | fork l r il ir =>
      intro c d off cb db; change _ ↔ c []=d [] ∧ _ ∧ _
      constructor
      · intro eq; have ll := List.append_inj_left eq (by rw [len,len])
        have rr := List.append_inj_right eq (by rw [len,len])
        have cm:=moment l (fun s => c (false::s)) (off+c []*count r) (fun _ => cb _)
        have dm:=moment l (fun s => d (false::s)) (off+d []*count r) (fun _ => db _)
        rw [ll] at cm
        have e : c []=d [] := by
          have mul : 2*count l*(off+c []*count r)=2*count l*(off+d []*count r) := by omega
          have h:=Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (by decide) (pos l)) mul
          exact Nat.eq_of_mul_eq_mul_right (pos r) (Nat.add_left_cancel h)
        rw [e] at ll rr; exact ⟨e,(il _ _ _ (fun _ => cb _) (fun _ => db _)).1 ll,
          (ir _ _ _ (fun _ => cb _) (fun _ => db _)).1 rr⟩
      · rintro ⟨e,el,er⟩; dsimp [profile]; rw [e,(il _ _ _ (fun _ => cb _) (fun _ => db _)).2 el,
          (ir _ _ _ (fun _ => cb _) (fun _ => db _)).2 er]
  · have floorSum n : (∑ s ∈ range M,(n+s)/M)=n := by
      induction n with
      | zero => apply sum_eq_zero; intro s sm; simp [Nat.div_eq_of_lt (mem_range.mp sm)]
      | succ n ih =>
        have eq:=sum_range_succ' (fun s => (n+s)/M) M
        rw [sum_range_succ,ih,Nat.add_div_right _ mp,Nat.add_zero] at eq
        have f : (∑ j ∈ range M,(n+(j+1))/M)=∑ j ∈ range M,(n+1+j)/M := by
          apply sum_congr rfl; intro j _; congr 1; omega
        rw [f] at eq; simp only [Nat.add_zero] at eq; omega
    constructor
    · intro a c cap; have law s : give M s a c+(a+s)/M=(a+c+s)/M := by
        rw [give,Nat.sub_add_cancel (Nat.div_le_div_right (by omega))]; congr 1; omega
      have sum := sum_congr (s₁:=range M) rfl (fun s _ => law s)
      rw [sum_add_distrib,floorSum,floorSum] at sum; refine ⟨by omega,?_⟩; intro s
      have le := Nat.div_le_div_right (c:=M) (show a+s+c≤a+s+M by omega)
      rw [Nat.add_div_right _ mp] at le; unfold give; omega
    · intro xs s sm
      have path (ls : List Nat) a b : ls.foldl (fun z c => (z.1+c,z.2+give M s z.1 c)) (a,b)=
          (a+ls.sum,b+((a+s+ls.sum)/M-(a+s)/M)) := by
        induction ls generalizing a b with
        | nil => simp
        | cons c t ih =>
          simp only [List.foldl_cons,List.sum_cons]; rw [ih]; dsimp only [give]
          have u:=Nat.div_le_div_right (c:=M) (show a+s≤a+s+c by omega)
          have v:=Nat.div_le_div_right (c:=M) (show a+s+c≤a+s+c+t.sum by omega)
          rw [show a+c+s=a+s+c by omega,show a+s+(c+t.sum)=a+s+c+t.sum by omega]
          congr 1 <;> omega
      rw [path]; simp only [zero_add,Nat.div_eq_of_lt sm,Nat.sub_zero]
      exact ⟨Nat.div_le_div_right (by omega),Nat.div_le_div_right (by omega)⟩

end TurnReplay
