/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Logic.Equiv.Basic
public import MathlibExt.GameTheory.SocialChoice.CondorcetCycle
import Mathlib.Tactic

/-! # Unrestricted position exchanges on three letters -/

@[expose] public section
namespace ThreeSwap
open MathlibExt.GameTheory.SocialChoice.CondorcetCycle (crank)
open Finset Equiv

/-- **A script exchanges the letters at two named positions per step.**
There is no adjacency restriction. Repetitions of the same letter are not tagged.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indexed letters in a word, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
indexed letters. The transposition model is local. Defined here. -/
inductive Script {I : Type*} [DecidableEq I] : Nat → (I → Fin 3) → (I → Fin 3) → Prop where
  | done (u) : Script 0 u u
  | move {k u v} (i j : I) : Script k (u ∘ swap i j) v → Script (k+1) u v

/-- **Directed cost measures clockwise steps on the three-letter cycle.**
Its two directional totals differentiate reciprocal errors from directed triples.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indexed letters in a word, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture gives
finite alphabets. This cost is local. Defined here. -/
abbrev arc (a b : Fin 3) : Nat := crank a b

/-- **The longer of the two cyclic step totals, divided by three, is the exact swap distance.**
Assume identical input and target letter populations. A reciprocal pair can be fixed
at once. When one cyclic total dominates, two consecutive errors oriented the other
way can be changed to one reciprocal error. In either case a swap lowers the maximum
by exactly three. No position exchange can lower it by more, and the proposed budget
is attained on the actual words.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indexed letters in a word, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
indexed word positions. The ternary distance formula is local. Proved here. -/
theorem distance {I : Type*} [Fintype I] [DecidableEq I] (u v : I → Fin 3)
    (balanced : ∀ a, (univ.filter (fun i => u i = a)).card =
      (univ.filter (fun i => v i = a)).card) :
    let F := fun (x y : I → Fin 3) => ∑ i,arc (x i) (y i)
    let D := fun x => max (F x v) (F v x)
    IsLeast {k | Script k u v} (D u/3) ∧ 3*(D u/3)=D u := by
  classical
  intro F D
  let total (c : Fin 3 → Fin 3 → Nat) (x : I → Fin 3) := ∑ i,c (x i) (v i)
  have changeSum (c) (x : I → Fin 3) (i j : I) (ne : i≠j) :
      total c (x ∘ swap i j)+(c (x i) (v i)+c (x j) (v j))=
        total c x+(c (x j) (v i)+c (x i) (v j)) := by
    let U := (univ : Finset I).erase i; have jm : j ∈ U := mem_erase.mpr ⟨Ne.symm ne,mem_univ _⟩
    have rem : (∑ z ∈ U.erase j,c ((x ∘ swap i j) z) (v z))=∑ z ∈ U.erase j,c (x z) (v z) := by
      apply sum_congr rfl; intro z zm; have zj := (mem_erase.mp zm).1
      have zi := (mem_erase.mp (mem_erase.mp zm).2).1; simp [swap_apply_of_ne_of_ne zi zj]
    have peel y : total c y=(∑ z ∈ U.erase j,c (y z) (v z))+c (y j) (v j)+c (y i) (v i) := by
      rw [sum_erase_add _ _ jm,sum_erase_add _ _ (mem_univ i)]
    rw [peel,peel,rem]; simp; omega
  have delta (x : I → Fin 3) i j (ne : i≠j) := And.intro (changeSum arc x i j ne)
    (changeSum (fun a b => arc b a) x i j ne)
  have lower (x : I → Fin 3) i j : D x ≤ D (x ∘ swap i j)+3 := by
    by_cases same : i=j
    · subst j; simp
    · obtain ⟨a,b⟩ := delta x i j same
      have lim : ∀ a b c d : Fin 3,arc a c+arc b d ≤ arc b c+arc a d+3 := by decide
      have l := lim (x i) (x j) (v i) (v j); have r := lim (v i) (v j) (x i) (x j)
      dsimp only [D,F,total] at *; omega
  have self (x : I → Fin 3) : F x x=0 := by
    have eq : ∀ a : Fin 3,arc a a=0 := by decide
    simp [F,eq]
  have bound {k x y} (s : Script k x y) : y=v → D x ≤ 3*k := by
    induction s with
    | done x => rintro rfl; simp [D,self]
    | @move k x y i j h ih => intro eq; have a := ih eq; have b := lower x i j; omega
  have progress (x : I → Fin 3) (bal : ∀ a,(univ.filter (fun i => x i=a)).card=
      (univ.filter (fun i => v i=a)).card) (nz : D x≠0) : ∃ i j,D x=D (x ∘ swap i j)+3 := by
    let M (a b : Fin 3) := (univ.filter (fun i => x i=a ∧ v i=b)).card
    have group (c) : total c x=∑ a,∑ b,M a b*c a b := by
      rw [←Fintype.sum_prod_type (fun (p : Fin 3 × Fin 3) => M p.1 p.2*c p.1 p.2)]
      let pair := fun i => (x i,v i)
      have e := sum_fiberwise_of_maps_to (s:=(univ : Finset I)) (t:=univ) (g:=pair)
        (fun _ _ => mem_univ _) (fun i => c (x i) (v i))
      dsimp only [total]; rw [←e]; apply sum_congr rfl; rintro ⟨a,b⟩ _
      let S := univ.filter (fun i => x i=a ∧ v i=b)
      change (∑ i ∈ univ.filter (fun i => pair i=(a,b)),c (x i) (v i))=S.card*c a b
      simp only [pair,Prod.mk.injEq]; calc _ = ∑ _ ∈ S,c a b := sum_congr rfl (fun i m => by
        obtain ⟨l,r⟩ := (mem_filter.mp m).2; rw [l,r])
                                          _ = _ := by simp
    have row (a : Fin 3) : ∑ b,M a b=∑ b,M b a := by
      have l := card_eq_sum_card_fiberwise (s:=univ.filter (fun i => x i=a)) (t:=univ) (f:=v)
        (fun _ _ => mem_univ _)
      have r := card_eq_sum_card_fiberwise (s:=univ.filter (fun i => v i=a)) (t:=univ) (f:=x)
        (fun _ _ => mem_univ _)
      simpa [M,filter_filter,and_comm] using l.symm.trans ((bal a).trans r)
    have r0 := row 0; have r1 := row 1
    have f := group arc; have g := group (fun a b => arc b a)
    change F x v=_ at f; change F v x=_ at g
    simp only [Fin.sum_univ_three] at r0 r1 f g
    norm_num [arc, crank] at f g
    have choosePair (a b c d : Fin 3) (ab : 0 < M a b) (cd : 0 < M c d) (ne : a≠c)
        (win : ∀ A B : Nat,A+(arc a b+arc c d)=F x v+(arc c b+arc a d) →
          B+(arc b a+arc d c)=F v x+(arc b c+arc d a) → D x=max A B+3) :
        ∃ i j,D x=D (x ∘ swap i j)+3 := by
      obtain ⟨i,im⟩ := card_pos.mp ab; obtain ⟨j,jm⟩ := card_pos.mp cd
      obtain ⟨ia,ib⟩ := (mem_filter.mp im).2; obtain ⟨jc,jd⟩ := (mem_filter.mp jm).2
      have distinct : i≠j := fun e => ne (ia.symm.trans ((congrArg x e).trans jc))
      obtain ⟨l,r⟩ := delta x i j distinct
      refine ⟨i,j,win (F (x ∘ swap i j) v) (F v (x ∘ swap i j)) ?_ ?_⟩ <;>
        first | simpa only [ia,ib,jc,jd] using l | simpa only [ia,ib,jc,jd] using r
    dsimp only [D] at nz
    by_cases forward : F x v < F v x
    · apply choosePair 0 1 1 2 (by omega) (by omega) (by decide)
      intro A B; norm_num [arc,crank,D]; omega
    by_cases back : F v x < F x v
    · apply choosePair 2 1 1 0 (by omega) (by omega) (by decide)
      intro A B; norm_num [arc,crank,D]; omega
    by_cases a : 0 < M 0 1
    · apply choosePair 0 1 1 0 a (by omega) (by decide)
      intro A B; norm_num [arc,crank,D]; omega
    by_cases b : 0 < M 1 2
    · apply choosePair 1 2 2 1 b (by omega) (by decide)
      intro A B; norm_num [arc,crank,D]; omega
    apply choosePair 2 0 0 2 (by omega) (by omega) (by decide)
    intro A B; norm_num [arc,crank,D]; omega
  have achieve (k) (x : I → Fin 3) (size : D x=k)
      (bal : ∀ a,(univ.filter (fun i => x i=a)).card=(univ.filter (fun i => v i=a)).card) :
      ∃ m,Script m x v ∧ k=3*m := by
    induction k using Nat.strong_induction_on generalizing x with | ind k ih =>
      by_cases z : D x=0
      · have eq : x=v := by
          funext i
          have b := single_le_sum (f:=fun j => arc (x j) (v j)) (fun _ _ => Nat.zero_le _)
            (mem_univ i)
          have le : F x v ≤ D x := le_max_left ..
          have eq : arc (x i) (v i)=0 := by change _ ≤ F x v at b; omega
          exact (show ∀ a b : Fin 3,arc a b=0 → a=b by decide) _ _ eq
        subst x; exact ⟨0,.done _,by omega⟩
      · obtain ⟨i,j,sm⟩ := progress x bal z
        obtain ⟨m,s,e⟩ := ih _ (by omega) (x ∘ swap i j) rfl (fun a => by
          rw [←bal a,card_filter,card_filter]; symm
          exact Fintype.sum_equiv (swap i j) _ _ (fun _ => by simp))
        exact ⟨m+1,.move i j s,by omega⟩
  obtain ⟨m,s,e⟩ := achieve _ u rfl balanced; have div : D u/3=m := by omega
  rw [div]; exact ⟨⟨s,fun k hk => by have b := bound hk rfl; omega⟩,e.symm⟩

end ThreeSwap
