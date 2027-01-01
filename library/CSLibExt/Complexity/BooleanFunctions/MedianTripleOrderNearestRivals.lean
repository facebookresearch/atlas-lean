/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic

/-! # Closest changes of a triple-median transcript -/

@[expose] public section
namespace MedianAudit
open Finset

/-- **The betweenness bit tells whether the second name is the reported median.**
The three names in a query are distinct. Reversing the entire ranking changes
none of its answers.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, decision trees and input queries, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book gives finite queries. The
ternary query convention is local. Defined here. -/
def middle {n : Nat} (r : Equiv.Perm (Fin n)) (i j k : Fin n) :=
  (r i < r j ∧ r j < r k) ∨ (r k < r j ∧ r j < r i)

/-- **Only a single exceptional comparison can attain minimum positive median-report distance.**
Compare two rankings on at least five names. Color a pair by whether the ranks
reverse its comparison. The middle status of a name in a queried triple changes
exactly when its two incident comparisons have different colors. Count mixed
neighbor pairs at each possible middle: their sum counts each changed triple
twice. A nonzero sum is at least twice the population minus four. Equality holds
precisely when all pairs except one have one common color and the exceptional
pair has the opposite color. For total orders this is an adjacent exchange up
to reversing the entire order; the bound is attained by exchanging the first
two names. Neither orientation is assumed known to the observer.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, decision trees and input queries, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The textbook supplies the query model.
The nearest-rival characterization is local. Proved here. -/
theorem closest {n : Nat} (hn : 5 ≤ n) (p q : Equiv.Perm (Fin n)) :
    let edge := fun i j => decide (p i < p j ↔ ¬q i < q j)
    let red := fun i => (univ.erase i).filter (fun j => edge i j=true)
    let blue := fun i => (univ.erase i).filter (fun j => edge i j=false)
    let cost := ∑ i,(red i).card*(blue i).card
    let single := ∃ a b : Fin n,a≠b ∧ ∀ i j,i≠j →
      (edge i j=edge a b ↔ (i=a ∧ j=b) ∨ (i=b ∧ j=a))
    (∀ i j k,i≠j → j≠k → i≠k →
      ((middle p i j k ↔ middle q i j k) ↔ edge j i=edge j k)) ∧
      (0 < cost → 2*(n-2)≤cost) ∧ (cost=2*(n-2) ↔ single) := by
  classical
  intro edge red blue cost single
  have ord (r : Equiv.Perm (Fin n)) {a b : Fin n} (ne : a≠b) : r a < r b ↔ ¬r b < r a := by
    have e := r.injective.ne ne; omega
  have sym {i j} (ne : i≠j) : edge i j=edge j i := by
    have a := ord p ne; have b := ord q ne; dsimp only [edge]; congr 1; apply propext; tauto
  refine ⟨?_,?_⟩
  · intro i j k a b _
    dsimp only [middle,edge]
    rw [ord p a,ord p (Ne.symm b),ord q a,ord q (Ne.symm b)]
    by_cases h : p j < p i <;> by_cases v : p j < p k <;>
      by_cases z : q j < q i <;> by_cases w : q j < q k <;> simp [h,v,z,w]
  let mixed := univ.filter (fun i => (red i).Nonempty ∧ (blue i).Nonempty)
  have part i : (red i).card+(blue i).card=n-1 := by
    have e := card_filter_add_card_filter_not (s:=univ.erase i) (fun j => edge i j=true)
    simpa [red,blue] using e
  have heavy i (m : i ∈ mixed) : n-2≤(red i).card*(blue i).card := by
    have r := card_pos.mpr (mem_filter.mp m).2.1; have b := card_pos.mpr (mem_filter.mp m).2.2
    obtain ⟨v,ev⟩ := Nat.exists_eq_succ_of_ne_zero r.ne'
    obtain ⟨w,ew⟩ := Nat.exists_eq_succ_of_ne_zero b.ne'
    have sum := part i; rw [ev,ew] at sum ⊢; have e : n-2=v+w+1 := by omega
    rw [e]; nlinarith
  have uniform {i} (m : i ∉ mixed) {a b} (ha : a≠i) (hb : b≠i) : edge i a=edge i b := by
    by_contra e; apply m; apply mem_filter.mpr; refine ⟨mem_univ _,?_⟩
    have A := mem_erase.mpr ⟨ha,mem_univ _⟩; have B := mem_erase.mpr ⟨hb,mem_univ _⟩
    cases u : edge i a <;> cases v : edge i b <;> first | (rw [u,v] at e; contradiction) | exact
      ⟨⟨a,mem_filter.mpr ⟨A,u⟩⟩,⟨b,mem_filter.mpr ⟨B,v⟩⟩⟩ | exact
      ⟨⟨b,mem_filter.mpr ⟨B,v⟩⟩,⟨a,mem_filter.mpr ⟨A,u⟩⟩⟩
  have witness i (m : i ∈ mixed) : ∃ a b,a≠i ∧ b≠i ∧ edge i a≠edge i b := by
    obtain ⟨⟨a,am⟩,⟨b,bm⟩⟩ := (mem_filter.mp m).2
    simp only [red,blue,mem_filter,mem_erase,mem_univ,and_true] at am bm
    exact ⟨a,b,am.1,bm.1,by rw [am.2,bm.2]; decide⟩
  have two (pos : 0 < cost) : 2≤mixed.card := by
    by_contra! small
    have ex : mixed.Nonempty := by
      by_contra none; apply (Nat.ne_of_gt pos); apply sum_eq_zero; intro i _
      by_contra nz; apply none; have nonzero := Nat.mul_ne_zero_iff.mp nz
      exact ⟨i,mem_filter.mpr ⟨mem_univ _,card_pos.mp (Nat.pos_of_ne_zero nonzero.1),
        card_pos.mp (Nat.pos_of_ne_zero nonzero.2)⟩⟩
    obtain ⟨i,im⟩ := ex; obtain ⟨a,b,ai,bi,ab⟩ := witness i im
    have lone j (ne : j≠i) : j ∉ mixed := by
      intro jm; have u := one_lt_card.mpr ⟨j,jm,i,im,ne⟩; omega
    have ne : a≠b := fun e => ab (congrArg (edge i) e)
    exact ab ((sym ai.symm).trans ((uniform (lone _ ai) ai.symm ne.symm).trans
      ((sym ne).trans ((uniform (lone _ bi) ne bi.symm).trans (sym bi)))))
  have lb : mixed.card*(n-2)≤cost := calc
    _ = ∑ _i ∈ mixed,(n-2) := by simp
    _ ≤ ∑ i ∈ mixed,(red i).card*(blue i).card := sum_le_sum heavy
    _ ≤ _ := sum_le_sum_of_subset (subset_univ _)
  refine ⟨fun pos => (Nat.mul_le_mul_right _ (two pos)).trans lb,?_⟩
  constructor
  · intro eq; have pos : 0 < cost := by omega
    have cc : mixed.card=2 := by
      have c := two pos; by_contra! ne
      nlinarith [Nat.mul_le_mul_right (n-2) (show 3≤mixed.card by omega)]
    obtain ⟨a,am,b,bm,ab⟩ := one_lt_card.mp (by omega : 1 < mixed.card)
    have whole : {a,b}=mixed := eq_of_subset_of_card_le
      (insert_subset am (singleton_subset_iff.mpr bm)) (by simp [cc,ab])
    obtain ⟨z,zm⟩ : (univ \ mixed).Nonempty := card_pos.mp (by
      rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,cc]; omega)
    have out := (mem_sdiff.mp zm).2; let color := edge z a
    have za : z≠a := fun e => out (e ▸ am); have zb : z≠b := fun e => out (e ▸ bm)
    have common i j (ni : i ∉ mixed) (ij : i≠j) : edge i j=color := by
      by_cases iz : i=z
      · subst i; exact uniform out ij.symm za.symm
      · exact (uniform ni ij.symm (Ne.symm iz)).trans ((sym iz).trans (uniform out iz za.symm))
    have other i j (ij : i≠j) (notpair : ¬((i=a ∧ j=b) ∨ (i=b ∧ j=a))) : edge i j=color := by
      by_cases m : i ∈ mixed
      · have nj : j ∉ mixed := by rw [←whole] at m ⊢; simp at m ⊢; grind
        exact (sym ij).trans (common j i nj ij.symm)
      · exact common i j m ij
    have rare : edge a b≠color := by
      intro e; obtain ⟨k,l,ka,la,h⟩ := witness a am; apply h
      have all j (ja : j≠a) : edge a j=color := by
        by_cases jb : j=b; · simpa [jb] using e
        exact other a j ja.symm (by grind)
      exact (all k ka).trans (all l la).symm
    refine ⟨a,b,ab,?_⟩; intro i j ij; constructor
    · intro e; by_contra h; exact rare (e.symm.trans (other _ _ ij h))
    · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩); · rfl
      exact sym ab.symm
  · rintro ⟨a,b,ab,h⟩
    let rare := fun i => (univ.erase i).filter (fun j => edge i j=edge a b)
    have sizes i : (rare i).card=if i=a ∨ i=b then 1 else 0 := by
      by_cases ia : i=a
      · subst i; have eq : rare a={b} := by ext j; simp [rare]; grind
        simp [eq]
      · by_cases ib : i=b
        · subst i; have eq : rare b={a} := by ext j; simp [rare]; grind
          simp [eq]
        · have eq : rare i=∅ := by ext j; simp [rare]; grind
          simp [eq,ia,ib]
    have val i : (red i).card*(blue i).card=(if i=a then n-2 else 0)+(if i=b then n-2 else 0) := by
      have e := sizes i; have k := part i
      have g (s t : Nat) (sum : s+t=n-1)
          (v : s=if i=a ∨ i=b then 1 else 0) :
          s*t=(if i=a then n-2 else 0)+(if i=b then n-2 else 0) := by
        by_cases ia : i=a <;> by_cases ib : i=b <;> simp_all <;> omega
      cases c : edge a b
      · have same : rare i=blue i := by dsimp only [rare,blue]; rw [c]
        rw [same] at e; rw [Nat.mul_comm]; exact g _ _ (by omega) e
      · have same : rare i=red i := by dsimp only [rare,red]; rw [c]
        rw [same] at e; exact g _ _ k e
    dsimp [cost]; simp_rw [val]; rw [sum_add_distrib]; simp; omega

/-- **Exchanging the first two ranks attains the nearest-rival boundary at every size.**
Every incident comparison outside their mutual pair keeps its orientation. In
particular the lower bound for complete median transcripts is not only a bound
on abstract edge colorings.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, decision trees and input queries, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text supplies comparison queries.
The attaining family is local. Proved here. -/
theorem attain (k : Nat) :
    let n := k+5
    let q := Equiv.swap (0 : Fin n) 1
    let e := fun i j : Fin n => decide (i < j ↔ ¬q i < q j)
    (∑ i : Fin n,((univ.erase i).filter (fun j => e i j=true)).card*
      ((univ.erase i).filter (fun j => e i j=false)).card)=2*(n-2) := by
  intro n q e
  apply (closest (n:=n) (by dsimp [n]; omega) (Equiv.refl _) q).2.2.2
  have val1 : ((1:Fin n).val)=1 := by simp [n]
  have neq : (0:Fin n)≠1 := by intro eq; have := congrArg Fin.val eq; simp [n] at this
  refine ⟨0,1,neq,?_⟩; intro i j ij
  have ig (z : Fin n) (a : z≠0) (b : z≠1) : 1<z.val := by
    have h : z.val≠0 := fun e => a (Fin.ext e)
    have h' : z.val≠1 := fun e => b (Fin.ext (e.trans val1.symm)); omega
  change (decide (i < j ↔ ¬q i < q j)=decide ((0:Fin n)<1 ↔ ¬q 0 < q 1)) ↔ _
  have pos : (0:Fin n)<1 := by apply Fin.lt_def.mpr; rw [val1]; simp
  have tr z : (z=0 ∧ q z=1) ∨ (z=1 ∧ q z=0) ∨ (1<z ∧ q z=z) := by
    by_cases a : z=0; · left; simp [q,a]
    by_cases b : z=1; · right; left; simp [q,b]
    right; right; exact ⟨Fin.lt_def.mpr (val1 ▸ ig _ a b),by simp [q,Equiv.swap_apply_def,a,b]⟩
  have z := Equiv.swap_apply_left (0:Fin n) 1; have o := Equiv.swap_apply_right (0:Fin n) 1
  change q 0=1 at z; change q 1=0 at o; rw [z,o]; have x:=tr i; have y:=tr j
  simp only [decide_eq_decide]; grind [lt_asymm,lt_trans]

end MedianAudit
