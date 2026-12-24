/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.List.Perm.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! # Shortest adjacent repairs of departure rows subject to complete Euler replay -/

@[expose] public section
namespace DeparturePaths
open Finset
variable {I : Type*} [DecidableEq I] [Fintype I]

/-- **Full replay consumes each local departure in its recorded row order.**
Each occurrence rank in a named row has a fixed destination symbol. Reading a nonempty row
removes its first entry and moves to that destination. Successful replay consumes every entry
and ends at the specified terminal, where the empty table requires no move. Ranks distinguish
occurrences in a row, even when their successor symbols coincide.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indexed string positions and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies ordered words. The departure-row replay used here is local. Defined here. -/
inductive Replay (d : I → ℕ → I) (t : I) : I → (I → List ℕ) → Prop
  | stop : Replay d t t (fun _ => [])
  | take {x u a l} : u x = a :: l → Replay d t (d x a) (Function.update u x l) → Replay d t x u

/-- **A balance certificate records the two endpoints and each name's total incoming stock.**
On a finite roster, the length of each departure row and the total number of arrivals at that
name differ by the start and terminal indicators. Equal successor symbols contribute with
their full multiplicities. This condition alone need not guarantee a full replay.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indexed string positions and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies indexed symbols. The local balance convention is used here. Defined here. -/
def balance (d : I → ℕ → I) (s t : I) (u : I → List ℕ) := ∀ x,
  (u x).length + (if x = t then 1 else 0) =
    (∑ j, (u j).countP (fun a => decide (d j a = x))) + (if x = s then 1 else 0)

/-- **Last exits have a descending route toward the terminal.**
A natural rank is assigned to each name. From each nonterminal row with a last departure, its
destination is the terminal or has smaller rank. The terminal row has no last-exit constraint.
Empty rows give no obligation. Different valid tables may use different certificates.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indexed string positions and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies finite word positions. This last-exit certificate is background. Defined here. -/
def exits (d : I → ℕ → I) (t : I) (u : I → List ℕ) := ∃ r : I → ℕ,
  ∀ i k, i ≠ t → (u i).getLast? = some k → d i k = t ∨ r (d i k) < r i

private theorem replaceSum (g : I → List ℕ → ℕ) (u : I → List ℕ) (i : I) (l : List ℕ) :
    (∑ x, g x (Function.update u i l x)) + g i (u i) = (∑ x, g x (u x)) + g i l := by
  classical
  have old:=sum_erase_add (s:=univ) (fun x => g x (u x)) (mem_univ i)
  have new:=sum_erase_add (s:=univ) (fun x => g x (Function.update u i l x)) (mem_univ i)
  have eq : (∑ x ∈ univ.erase i,g x (Function.update u i l x))=∑ x ∈ univ.erase i,g x (u x) := by
    apply sum_congr rfl; intro x h; rw [Function.update_of_ne (mem_erase.mp h).1]
  rw [eq,Function.update_self] at new; omega

private theorem executable (d : I → ℕ → I) (s t : I) (u : I → List ℕ) (bal : balance d s t u)
    (routed : exits d t u) : Replay d t s u := by
  classical
  obtain ⟨r,rt⟩:=routed; generalize size : (∑ j, (u j).length) = n
  induction n using Nat.strong_induction_on generalizing s u with
  | ind n ih =>
    by_cases empty : u s = []
    · have st : s = t := by
        by_contra ne; have e:=bal s; rw [empty] at e; simp [ne] at e
      subst t; suffices done' : ∀ x, u x = [] by rw [funext done']; exact .stop
      by_contra! no
      let busy:=univ.filter (fun x => u x ≠ [])
      have has : busy.Nonempty := by obtain ⟨x,h⟩:=no; exact ⟨x,by simp [busy,h]⟩
      obtain ⟨i,mem,low⟩:=exists_min_image busy r has
      have yes : u i ≠ [] := (mem_filter.mp mem).2; let a:=(u i).getLast yes
      have inside : a ∈ u i := List.getLast_mem yes
      have pos : 0 < (u i).countP (fun k => decide (d i k = d i a)) :=
        List.countP_pos_iff.mpr ⟨a,inside,by simp⟩
      have total:=single_le_sum (s:=univ)
        (f:=fun j => (u j).countP (fun k => decide (d j k = d i a)))
        (fun _ _ => Nat.zero_le _) (mem_univ i)
      have next : u (d i a) ≠ []  := by
        intro e; have b:=bal (d i a); rw [e] at b; simp only [List.length_nil] at b; omega
      have ne : i ≠ s := fun eq => yes (eq ▸ empty)
      rcases rt i a ne (List.getLast?_eq_some_getLast yes) with eq|lt
      · exact next (eq ▸ empty)
      · exact lt.not_ge (low _ (by simp [busy,next]))
    · obtain ⟨a,l,row⟩:=List.exists_cons_of_ne_nil empty; let v:=Function.update u s l
      apply Replay.take row; apply ih (∑ j, (v j).length) _ (d s a) v _ _ rfl
      · have diff:=replaceSum (fun _ l => l.length) u s l
        rw [row] at diff; dsimp only [v]; simp at diff; omega
      · intro x; have b:=bal x
        have eq:=replaceSum (fun j l => l.countP (fun k => decide (d j k = x))) u s l
        rw [row,List.countP_cons] at eq
        change (v x).length + _ = (∑ j, (v j).countP _) + _
        have len : (v x).length + (if x = s then 1 else 0) = (u x).length := by
          by_cases xs : x = s
          · subst x; simp [v,row]
          · simp [v,xs]
        have inc : (∑ j, (v j).countP (fun k => decide (d j k = x)))+
            (if x = d s a then 1 else 0)=∑ j, (u j).countP (fun k => decide (d j k = x)) := by
          change (∑ j, (v j).countP _) + (_ + _) = _ + _ at eq
          by_cases ax : x = d s a
          · have z : (decide (d s a = x)) = true := decide_eq_true ax.symm
            rw [ite_eq_left ax]; simp only [z,↓reduceIte] at eq; omega
          · have z : (decide (d s a = x)) = false := decide_eq_false (Ne.symm ax)
            rw [ite_eq_right ax]; simp only [z,Bool.false_eq_true,↓reduceIte] at eq; omega
        omega
      · intro i k ne last; apply rt i k ne; by_cases eq : i = s
        · subst i; rw [row]; have h : l.getLast? = some k := by simpa [v] using last
          obtain ⟨w,rfl⟩:=List.getLast?_eq_some_iff.mp h
          exact List.getLast?_eq_some_iff.mpr ⟨a :: w,rfl⟩
        · simpa [v,eq] using last

/-- **Stable target ranks count unresolved adjacent departure comparisons.**
Every successor occurrence in a row has its target rank. Count the pairs in which a larger
rank is currently earlier. Equal successors may have different occurrence ranks; their ranks
are supplied in their common occurrence order when comparing unlabeled successor queues.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indexed string positions and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies ordered occurrences. The row inversion bill is local. Defined here. -/
def inversions : List ℕ → ℕ
  | [] => 0
  | a :: q => q.countP (fun b => decide (b < a)) + inversions q

/-- **A legal repair script swaps adjacent distinct successor symbols and always drains.**
At each step only one departure row changes. Two neighboring target-ranked entries exchange
places and must have different destination symbols. The table before each swap and the final
table all replay completely from the same start to the same terminal. The length counts swaps,
not the number of letters inspected on replay.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indexed string positions and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies adjacent word positions. The constrained repair relation is local. Defined here. -/
inductive Script (d : I → ℕ → I) (s t : I) : (I → List ℕ) → (I → List ℕ) → ℕ → Prop
  | stay {u} : Replay d t s u → Script d s t u u 0
  | swap {u z n} (i : I) (p q : List ℕ) (a b : ℕ) : u i = p ++ a :: b :: q → d i a ≠ d i b →
      Replay d t s u → Script d s t (Function.update u i (p ++ b :: a :: q)) z n →
      Script d s t u z (n + 1)

private theorem changeBill (p q : List ℕ) (a b : ℕ) :
    inversions (p ++ a :: b :: q) + (if a < b then 1 else 0)=
      inversions (p ++ b :: a :: q) + (if b < a then 1 else 0) := by
  induction p with
  | nil => simp only [List.nil_append,inversions,List.countP_cons,decide_eq_true_eq]; omega
  | cons x p ih =>
    have perm : (p ++ a :: b :: q).Perm (p ++ b :: a :: q) := (List.Perm.swap b a q).append_left p
    simp only [List.cons_append,inversions]; rw [perm.countP_eq (fun j => decide (j < x))]; omega

private theorem sortedCost {l : List ℕ} (h : l.Pairwise (· ≤ ·)) : inversions l = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨head,tail⟩:=List.pairwise_cons.mp h; rw [inversions,ih tail]
    have zero : l.countP (fun b => decide (b < a)) = 0 := by
      by_contra! pos; obtain ⟨x,mem,lt⟩:=List.countP_pos_iff.mp
        (show 0 < l.countP (fun b => decide (b < a)) by omega)
      have bound:=head x mem; exact bound.not_gt (of_decide_eq_true lt)
    omega

private theorem breakRow (l : List ℕ) (bad : ¬l.Pairwise (· ≤ ·)) :
    ∃ p a b q, l = p ++ a :: b :: q ∧ b < a ∧ (q = [] → ∀ x ∈ l,x ≤ a) := by
  induction l using List.reverseRecOn with
  | nil => simp at bad
  | append_singleton l b ih =>
    by_cases old : l.Pairwise (· ≤ ·)
    · have ne : l ≠ [] := by rintro rfl; simp at bad
      let a:=l.getLast ne; let p:=l.dropLast
      have eq : p ++ [a]=l := List.dropLast_append_getLast ne
      have top : ∀ x ∈ l,x ≤ a := by
        rw [←eq] at old ⊢; obtain ⟨_,_,end'⟩:=List.pairwise_append.mp old
        intro x mem; rcases List.mem_append.mp mem with h|h
        · exact end' x h a (by simp)
        · simpa using List.mem_singleton.mp h |>.le
      have below : b < a := by
        by_contra! ab; apply bad; apply List.pairwise_append.mpr
        exact ⟨old,by simp,fun x hx y hy => (List.mem_singleton.mp hy) ▸ (top x hx).trans ab⟩
      refine ⟨p,a,b,[],by rw [←eq]; simp,below,?_⟩
      intro _ x hx; rcases List.mem_append.mp hx with z|z; · exact top _ z
      simpa only [List.mem_singleton.mp z] using below.le
    · obtain ⟨p,a,c,q,e,lt,_⟩:=ih old
      exact ⟨p,a,c,q ++ [b],by rw [e]; simp,lt,by simp⟩

private theorem swapOrdered {R : ℕ → ℕ → Prop} {p q : List ℕ} {a b : ℕ}
    (h : (p ++ a :: b :: q).Pairwise R) (ba : R b a) : (p ++ b :: a :: q).Pairwise R := by
  induction p with
  | nil => simp only [List.nil_append,List.pairwise_cons] at *; grind
  | cons x p ih =>
    obtain ⟨first,rest⟩:=List.pairwise_cons.mp h; apply List.pairwise_cons.mpr
    exact ⟨fun j mem => first j (((List.Perm.swap b a q).append_left p).mem_iff.mpr mem),ih rest⟩

omit [DecidableEq I] [Fintype I] in
private theorem swapExit {d : I → ℕ → I} {t i : I} {u v T : I → List ℕ}
    (same : ∀ x, x ≠ i → v x = u x) (source : exits d t u) (r : I → ℕ)
    (target : ∀ x k, x ≠ t → (T x).getLast? = some k → d x k = t ∨ r (d x k) < r x)
    (doneBefore : ∀ x, r x < r i → u x = T x)
    (change : (v i).getLast? = (u i).getLast? ∨ (v i).getLast? = (T i).getLast?) : exits d t v := by
  classical
  obtain ⟨h,old⟩:=source; rcases change with prev|now
  · refine ⟨h,?_⟩; intro x k ne out; apply old x k ne
    by_cases eq : x = i; · subst x; rwa [←prev]
    rwa [←same _ eq]
  · let small:=fun x => x = i ∨ r x < r i
    let rank:=fun x => if small x then r x else r i + 1 + h x
    refine ⟨rank,?_⟩; intro x k ne out; by_cases l : small x
    · have ref : (T x).getLast? = some k := by
        rcases l with eq|lo; · subst x; rwa [←now]
        have xi : x ≠ i := fun e => by subst x; omega
        rwa [←doneBefore _ lo,←same _ xi]
      rcases target _ _ ne ref with e|lt; · exact Or.inl e
      right; have cap : r x ≤ r i := l.elim (fun eq => eq ▸ le_rfl) le_of_lt
      have child : small (d x k) := Or.inr (lt.trans_le cap); simpa [rank,l,child] using lt
    · have xi : x ≠ i := fun e => l (Or.inl e); rw [same _ xi] at out
      rcases old _ _ ne out with e|lt; · exact Or.inl e
      right; by_cases child : small (d x k)
      · have cap : r (d x k) ≤ r i := child.elim (fun eq => eq ▸ le_rfl) le_of_lt
        simp only [rank,l,child,↓reduceIte]; omega
      · simp [rank,l,child,lt]

/-- **A complete Euler-word fiber attains the summed source-row inversion counts, and no legal
script is shorter.**
Fix a finite alphabet, a start and terminal, and two tables with the same occurrences in each
row. Each row's target occurrence ranks are in nondecreasing order in the target table. Equal
successor symbols in a source row already appear in the relative order of their target ranks.
The source inventory balances at the two endpoints and both tables have last-exit certificates.
There is a script of exactly the summed source-row inversion counts, all of whose tables replay
to complete words. No legal script is shorter. Repeated successor symbols do not require any
swap merely to exchange bookkeeping names.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indexed string positions and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies ordered occurrences. The constrained row geodesic is local. Proved here. -/
theorem geodesic (d : I → ℕ → I) (s t : I) (D T : I → List ℕ) (bal : balance d s t D)
    (src : exits d t D) (dest : exits d t T) (perm : ∀ i, (D i).Perm (T i))
    (sorted : ∀ i, (T i).Pairwise (· ≤ ·))
    (stable : ∀ i, (D i).Pairwise (fun a b => d i a = d i b → a ≤ b)) :
    Script d s t D T (∑ i, inversions (D i)) ∧
      ∀ n, Script d s t D T n → (∑ i, inversions (D i)) ≤ n := by
  classical
  obtain ⟨r,target⟩:=dest
  have route (u : I → List ℕ) (same : ∀ i, (u i).Perm (T i)) (valid : exits d t u)
      (order : ∀ i, (u i).Pairwise (fun a b => d i a = d i b → a ≤ b)) :
      Script d s t u T (∑ i, inversions (u i)) := by
    generalize e : (∑ i, inversions (u i)) = n
    induction n using Nat.strong_induction_on generalizing u with
    | ind n ih =>
      have rows i := (same i).trans (perm i).symm
      have balanceU : balance d s t u := by
        intro x; have eq (j : I) := (rows j).countP_eq (fun k => decide (d j k = x))
        simpa only [(rows x).length_eq,eq] using bal x
      have real:=executable d s t u balanceU valid
      by_cases atTarget : u = T
      · subst u; simp only [fun i => sortedCost (sorted i),sum_const_zero] at e; subst n
        exact .stay real
      · let wrong:=univ.filter (fun x => u x ≠ T x)
        have nz : wrong.Nonempty := by
          by_contra! no; apply atTarget; funext x; by_contra h
          have hit : x ∈ wrong := by simp [wrong,h]
          rw [no] at hit; exact (notMem_empty _ hit)
        obtain ⟨i,mem,early⟩:=exists_min_image wrong r nz; have notEq:=(mem_filter.mp mem).2
        have bad : ¬(u i).Pairwise (· ≤ ·) := fun ok => notEq
          ((same i).eq_of_pairwise (fun _ _ _ _ => le_antisymm) ok (sorted i))
        obtain ⟨p,a,b,q,row,lt,top⟩:=breakRow (u i) bad
        let l:=p ++ b :: a :: q; let v:=Function.update u i l
        have pe : (u i).Perm l := row ▸ (List.Perm.swap b a q).append_left p
        have per x : (u x).Perm (v x) := by by_cases z : x = i <;> simp_all [v]
        have haveOrder:=order i; rw [row] at haveOrder
        have inside:= (List.pairwise_cons.mp (List.pairwise_append.mp haveOrder).2.1).1 b (by simp)
        have different : d i a ≠ d i b := fun eq => lt.not_ge (inside eq)
        have orderedV x : (v x).Pairwise (fun a b => d x a = d x b → a ≤ b) := by
          by_cases z : x = i
          · subst x; rw [show v i = l by simp [v]]
            exact swapOrdered haveOrder (fun _ => lt.le)
          · simpa [v,z] using order x
        have last : l.getLast? = (u i).getLast? ∨ l.getLast? = (T i).getLast? := by
          by_cases tail : q = []
          · right; subst q; have m : a ∈ T i := (same i).mem_iff.mp (by simp [row])
            have non : T i ≠ [] := by rintro eq; simp [eq] at m
            let k:=(T i).getLast non
            have end' : (T i).getLast? = some k := (T i).getLast?_eq_some_getLast non
            obtain ⟨z,hz⟩:=List.getLast?_eq_some_iff.mp end'
            have ak : a ≤ k := by
              have sort:=sorted i; rw [hz] at m sort; rcases List.mem_append.mp m with inZ|one
              · exact (List.pairwise_append.mp sort).2.2 a inZ k (by simp)
              · exact (List.mem_singleton.mp one).le
            have ka:=top rfl k ((same i).mem_iff.mpr (List.getLast_mem non))
            have equal : a = k := le_antisymm ak ka; simp [l,end',equal]
          · left; obtain ⟨z,c,eq⟩:=(show ∃ z c,q = z ++ [c] from
              ⟨q.dropLast,q.getLast tail,(List.dropLast_append_getLast tail).symm⟩)
            rw [row]; change (p ++ b :: a :: q).getLast? = (p ++ a :: b :: q).getLast?
            rw [eq]; simp only [←List.cons_append,←List.append_assoc,List.getLast?_concat]
        have next : exits d t v := by
          apply swapExit (i:=i) (T:=T) (fun x h => Function.update_of_ne h ..) valid r target
          · intro x smaller; by_contra wrongX
            exact smaller.not_ge (early _ (by simp [wrong,wrongX]))
          · simpa [v] using last
        have sum:=replaceSum (fun _ => inversions) u i l; have localBill:=changeBill p q a b
        rw [←row] at localBill; simp only [lt,lt.asymm,↓reduceIte,add_zero] at localBill
        have sub : (∑ x, inversions (v x)) + 1 = n := by dsimp only [v]; dsimp only [l] at *; omega
        rw [←sub]; exact Script.swap i p q a b row different real
          (ih _ (by omega) v (fun x => (per x).symm.trans (same x)) next orderedV rfl)
  refine ⟨route D perm src stable,?_⟩; intro n h
  have cost {u z : I → List ℕ} {m} (w : Script d s t u z m) :
      (∑ i, inversions (u i)) ≤ (∑ i, inversions (z i)) + m := by
    induction w with
    | stay => omega
    | @swap u z n i p q a b row _ _ ih step =>
      have eq:=changeBill p q a b; rw [←row] at eq
      have sum:=replaceSum (fun _ => inversions) u i (p ++ b :: a :: q)
      split_ifs at eq <;> omega
  simpa only [fun i => sortedCost (sorted i),sum_const_zero,zero_add] using cost h

end DeparturePaths
