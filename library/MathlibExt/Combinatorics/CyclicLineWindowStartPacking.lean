/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic

/-!
# Cyclic entry phases that produce an entire design block

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012 version, *Foundations and Trends in Theoretical Computer Science*, Vol. 7,
Nos. 1–3 (2011), 1–336, §3.5.4, Definition 3.29, p. 71. Vadhan describes samplers emitting lists of
positions. The restriction on complete blocks in sliding windows on a cyclic schedule is studied
here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.CyclicLineWindowStartPacking
open Finset

/-- **Positions visited in one cyclic window.**
On slots numbered from zero to $N-1$, start at $a$ and visit $k$ consecutive slots,
wrapping around the end. The displayed formula is for $k≤N$ and records the set of
visited positions, not an ordered tuple of output labels.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012 version, *Foundations and Trends in Theoretical Computer Science*,
Vol. 7, Nos. 1–3 (2011), 1–336, §3.5.4, Definition 3.29, p. 71. Vadhan describes a sampler by its
list of outputs. These particular outputs are successive slots on one cyclic layout. -/
def win {N : ℕ} (k : ℕ) (a : Fin N) : Finset (Fin N) :=
  univ.filter fun x ↦ (a.val ≤ x.val ∧ x.val < a.val+k) ∨ x.val+N < a.val+k

private theorem gap {k N : ℕ} (hk : 3 ≤ k) (big : 3 * (k - 1) < N) (a b : Fin N) (ab : a < b) :
    win k a ≠ win k b ∧ ((win k a ∩ win k b).card=1 →
      b.val=a.val+(k-1) ∨ b.val+(k-1)=a.val+N) := by
  have ha := a.isLt; have hb := b.isLt; change a.val<b.val at ab
  have at' (u x : Fin N) : x∈win k u ↔ (u.val≤x.val ∧ x.val<u.val+k) ∨ x.val+N<u.val+k := by
    simp [win]
  have own (u : Fin N) : u∈win k u := (at' _ _).mpr (.inl ⟨le_rfl,by omega⟩)
  constructor
  · intro eq; have p := own a; have q := own b; rw [eq] at p; rw [←eq] at q
    rw [at'] at p q; omega
  · intro size; obtain ⟨x,hx⟩ := card_eq_one.mp size
    have uniq (u v : Fin N) (hu : u∈win k a ∧ u∈win k b) (hv : v∈win k a ∧ v∈win k b) : u=v := by
      have h := mem_inter.mpr hu
      have g := mem_inter.mpr hv
      rw [hx,mem_singleton] at h g
      exact h.trans g.symm
    have one := (mem_inter.mp (show x∈win k a ∩ win k b by rw [hx]; exact mem_singleton_self _))
    obtain ⟨xa,xb⟩ := one; rw [at'] at xa xb; have hxN := x.isLt
    by_contra! both
    by_cases h : b.val < a.val+k-1
    · let c : Fin N := if h : b.val+1<N then ⟨b.val+1,h⟩ else ⟨0,by omega⟩
      have val : c.val=b.val+1 ∨ (c.val=0 ∧ b.val+1=N) := by dsimp only [c]; split <;> simp; omega
      have mem : b∈win k a := (at' _ _).mpr (by omega)
      have eq := uniq b c ⟨mem,own _⟩ ⟨(at' _ _).mpr (by omega),(at' _ _).mpr (by omega)⟩
      have e := congrArg Fin.val eq; omega
    · let c : Fin N := ⟨a.val+1,by omega⟩
      have cv : c.val=a.val+1 := rfl
      have mem : a∈win k b := (at' _ _).mpr (by omega)
      have eq := uniq a c ⟨own _,mem⟩ ⟨(at' _ _).mpr (by omega),(at' _ _).mpr (by omega)⟩
      have e := congrArg Fin.val eq; omega

private theorem matchPair {I : Type*} [Finite I] [DecidableEq I] (A B C D : Finset I)
    (ac : A.card = C.card) (bd : B.card = D.card) (meet : (A ∩ B).card = (C ∩ D).card) :
    ∃ e : Equiv.Perm I,A.image e=C ∧ B.image e=D := by
  classical
  let _ := Fintype.ofFinite I
  let tag := fun (S T : Finset I) x ↦ (decide (x∈S),decide (x∈T))
  have cell (S T : Finset I) (j : Bool × Bool) :
      Fintype.card {x // tag S T x=j}=(match j with
        | (true,true) => S∩T | (true,false) => S\T | (false,true) => T\S | (false,false) =>
            (S∪T)ᶜ).card := by
    rw [Fintype.card_subtype]; congr 1; ext x; rcases j with ⟨i,j⟩
    cases i <;> cases j <;> simp [tag,Prod.ext_iff,and_comm]
  have equ j : Fintype.card {x // tag A B x=j}=Fintype.card {x // tag C D x=j} := by
    rw [cell,cell]; rcases j with ⟨i,j⟩; cases i <;> cases j
    · simp only [card_compl]; have l := card_union_add_card_inter A B
      have r := card_union_add_card_inter C D; omega
    · simp only [card_sdiff,bd,meet]
    · rw [card_sdiff,card_sdiff,inter_comm B A,inter_comm D C,ac,meet]
    · exact meet
  let E := fun j ↦ Fintype.equivOfCardEq (equ j)
  let e := Equiv.ofFiberEquiv E
  have map x : tag C D (e x)=tag A B x := Equiv.ofFiberEquiv_map E x
  refine ⟨e,?_,?_⟩
  · ext y; obtain ⟨x,rfl⟩ := e.surjective y; rw [mem_image]; have m := congrArg Prod.fst (map x)
    simp only [tag,decide_eq_decide] at m; simp [e.injective.eq_iff,m]
  · ext y; obtain ⟨x,rfl⟩ := e.surjective y; rw [mem_image]; have m := congrArg Prod.snd (map x)
    simp only [tag,decide_eq_decide] at m; simp [e.injective.eq_iff,m]

/-- **Any two prescribed lines can be scheduled, but no cyclic layout can schedule three.**
Let $k≥3$, $N>3(k-1)$, and let a family of $k$-element blocks on $N$ labels have
exactly one common label per pair of distinct blocks. In any permutation of the labels,
at most two starting phases see a block in a window of length $k$. If two do, their
separation around the circle in one direction is $k-1$. Conversely any two prescribed
distinct blocks can be scheduled together at starts zero and $k-1$ in some layout.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012 version, *Foundations and Trends in Theoretical Computer Science*,
Vol. 7, Nos. 1–3 (2011), 1–336, §3.5.4, Definition 3.29, p. 71. Vadhan defines samplers with a
list of outputs. The pairwise intersection hypothesis here imposes a simultaneous restriction on
the successful phases of a cyclic sampler. -/
theorem packing (k N : ℕ) (hk : 3 ≤ k) (big : 3 * (k - 1) < N) (F : Finset (Finset (Fin N)))
    (uniform : ∀ A ∈ F, A.card = k) (linear : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → (A ∩ B).card = 1) :
    let block := fun (e : Equiv.Perm (Fin N)) a ↦ (win k a).image e
    let good := fun e ↦ univ.filter (fun a ↦ block e a∈F)
    (∀ e,(good e).card≤2 ∧ ∀ a∈good e,∀ b∈good e,a<b →
      b.val=a.val+(k-1) ∨ b.val+(k-1)=a.val+N) ∧
      ∀ A∈F,∀ B∈F,A≠B → ∃ e,block e ⟨0,by omega⟩=A ∧ block e ⟨k-1,by omega⟩=B := by
  classical
  intro block good
  constructor
  · intro e; have sep (a b : Fin N) (pa : a∈good e) (pb : b∈good e) (ab : a<b) := by
      have A := (mem_filter.mp pa).2; have B := (mem_filter.mp pb).2
      have ne := (gap hk big a b ab).1
      have li := linear _ A _ B (fun eq ↦ ne (image_injective e.injective eq))
      have im : block e a∩block e b=(win k a∩win k b).image e := by
        ext y; obtain ⟨x,rfl⟩ := e.surjective y; simp [block,e.injective.eq_iff]
      rw [im,card_image_of_injective _ e.injective] at li; exact (gap hk big a b ab).2 li
    refine ⟨?_,fun a pa b pb ab ↦ sep a b pa pb ab⟩
    by_contra! three; obtain ⟨a,pa,b,pb,c,pc,ab,ac,bc⟩ := two_lt_card.mp three
    have unordered (u v : Fin N) (pu : u∈good e) (pv : v∈good e) (ne : u≠v) :
        v.val=u.val+(k-1) ∨ v.val+(k-1)=u.val+N ∨ u.val=v.val+(k-1) ∨ u.val+(k-1)=v.val+N := by
      rcases lt_or_gt_of_ne ne with lt|gt
      · rcases sep _ _ pu pv lt with h|h <;> omega
      · rcases sep _ _ pv pu gt with h|h <;> omega
    have h := unordered _ _ pa pb ab
    have j := unordered _ _ pa pc ac
    have l := unordered _ _ pb pc bc
    have u := a.isLt; have v := b.isLt; have w := c.isLt; simp only [Ne,Fin.ext_iff] at ab ac bc
    omega
  · intro A a B b ne; let z : Fin N := ⟨0,by omega⟩; let t : Fin N := ⟨k-1,by omega⟩
    let d : Fin N := ⟨k-1+(k-1),by omega⟩
    have zz : win k z=Icc z t := by ext x; simp [win,z,t,Fin.le_def]; omega
    have tt : win k t=Icc t d := by ext x; simp [win,t,d,Fin.le_def]; omega
    have meet : win k z∩win k t={t} := by
      rw [zz,tt]; ext x; simp only [mem_inter,mem_Icc,mem_singleton,Fin.le_def,Fin.ext_iff]
      dsimp only [z,t,d]; omega
    have ac : (win k z).card=A.card := by rw [uniform A a,zz,Fin.card_Icc]; dsimp [z,t]; omega
    have bd : (win k t).card=B.card := by rw [uniform B b,tt,Fin.card_Icc]; dsimp [t,d]; omega
    exact matchPair _ _ _ _ ac bd (by rw [meet,linear _ a _ b ne,card_singleton])

end MathlibExt.Combinatorics.CyclicLineWindowStartPacking
