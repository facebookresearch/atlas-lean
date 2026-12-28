/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.CommunicationComplexity.Deterministic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Computability.CommunicationComplexity

open Finset
open scoped BigOperators

open Protocol

private def askBob {X Y : Type*} : (e : ℕ) → (Y → Fin e → Bool) →
    ((Fin e → Bool) → Protocol X Y) → Protocol X Y
  | 0,_,K => K Fin.elim0
  | e+1,b,K => .bob (fun y => b y 0)
      (askBob e (fun y i => b y i.succ) (fun m => K (Fin.cons false m)))
      (askBob e (fun y i => b y i.succ) (fun m => K (Fin.cons true m)))
private lemma bobSpec {X Y : Type*} (e d : ℕ) (b : Y → Fin e → Bool)
    (K : (Fin e → Bool) → Protocol X Y)
    (dep : ∀ m, (K m).depth ≤ d) : (askBob e b K).depth≤e+d ∧
      ∀ x y,(askBob e b K).eval x y=(K (b y)).eval x y := by
  induction e with
  | zero => exact ⟨by simpa [askBob] using dep Fin.elim0,fun x y => by
      simp [askBob,Subsingleton.elim (b y) Fin.elim0]⟩
  | succ e ih =>
    have H a := ih (fun y i => b y i.succ) (fun m => K (Fin.cons a m)) (fun m => dep _)
    constructor
    · simp only [askBob,depth]; have := (H true).1; have := (H false).1; omega
    · intro x y; simp only [askBob,eval]; split <;> rename_i h
      · rw [(H true).2 x y, ← h,
          show Fin.cons (b y 0) (fun i => b y i.succ)=b y from Fin.cons_self_tail _]
      · rw [(H false).2 x y]; have eq : b y 0=false := Bool.eq_false_iff.mpr h
        rw [← eq,show Fin.cons (b y 0) (fun i => b y i.succ)=b y from Fin.cons_self_tail _]

/-- **Two monochromatic rectangle covers give a short deterministic protocol.**
Let a total Boolean function on two input sets have its false and true fibers
covered exactly by $r$ and $s$ rectangles, respectively. Each rectangle is the product of a
finite set of rows and a finite set of columns; rectangles of one color may overlap. If
$r+1\le2^e$ and $s<2^d$, there is a binary two-party protocol computing the function on every
pair with worst-case cost at most $2ed$ bits. Empty inputs and empty covers are allowed.

Source: A. Rao and A. Yehudayoff,
[*Communication Complexity and Applications*](https://doi.org/10.1017/9781108671644),
Theorem 1.36 (not read; unverified). That theorem gives a protocol with $O(c_0c_1)$ bits from a
0-cover of size $2^{c_0}$ and a 1-cover of size $2^{c_1}$ (not read; unverified); this
declaration states it with the explicit bound $2ed$. The protocol is the halving argument of the
proof of Theorem 1.9 there (not read; unverified). -/
theorem two_cover_protocol {X Y : Type*} (f : X → Y → Bool) {r s e d : ℕ}
    (A : Fin r → Finset X) (B : Fin r → Finset Y) (C : Fin s → Finset X) (D : Fin s → Finset Y)
    (zeros : ∀ x y, f x y = false ↔ ∃ i, x ∈ A i ∧ y ∈ B i)
    (ones : ∀ x y, f x y = true ↔ ∃ j, x ∈ C j ∧ y ∈ D j)
    (word : r + 1 ≤ 2 ^ e) (budget : s < 2 ^ d) :
    ∃ P : Protocol X Y, P.Computes f ∧ P.depth≤2*e*d := by
  classical
  obtain ⟨enc⟩ : Nonempty (Option (Fin r) ↪ (Fin e → Bool)) :=
    Function.Embedding.nonempty_of_card_le (by simpa using word)
  let dec := Function.invFun enc
  have idc i : dec (enc i)=i := Function.leftInverse_invFun enc.injective i
  let valid (T : Finset (Fin s)) x y := f x y=true → ∃ j ∈ T, x∈C j ∧ y∈D j
  have build (h : ℕ) (T : Finset (Fin s)) (size : T.card<2^h) :
      ∃ P : Protocol X Y, P.depth≤2*e*h ∧ ∀ x y,valid T x y → P.eval x y=f x y := by
    induction h generalizing T with
    | zero =>
      have emp : T=∅ := card_eq_zero.mp (by simpa using size)
      exact ⟨.output false,by simp [depth],fun x y ok => by
        cases v : f x y <;> simp [eval]; simp [valid,v,emp] at ok⟩
    | succ h ih =>
      let L i := T.filter fun j => ¬Disjoint (A i) (C j)
      let R i := T.filter fun j => ¬Disjoint (B i) (D j)
      have shrink i : (L i).card<2^h ∨ (R i).card<2^h := by
        have dis : Disjoint (L i) (R i) := by
          apply disjoint_left.mpr; intro j l rj
          obtain ⟨x,xa,xc⟩ := not_disjoint_iff.mp (mem_filter.mp l).2
          obtain ⟨y,yb,yd⟩ := not_disjoint_iff.mp (mem_filter.mp rj).2
          have z := (zeros x y).2 ⟨i,xa,yb⟩; have o := (ones x y).2 ⟨j,xc,yd⟩; simp_all
        have le : ((L i) ∪ (R i)).card ≤ T.card := card_le_card
          (union_subset (filter_subset ..) (filter_subset ..))
        rw [card_union_of_disjoint dis] at le; rw [pow_succ] at size; omega
      let pick (H : Fin r → Prop) : Option (Fin r) := if t : ∃ i,H i then some t.choose else none
      have nothing (H) (eq : pick H=none) : ∀ i,¬H i := by simpa [pick] using eq
      have just (H) {i} (eq : pick H=some i) : H i := by
        dsimp only [pick] at eq; split at eq
        · rename_i ex; exact (Option.some.inj eq) ▸ ex.choose_spec
        · contradiction
      let a x := pick fun i => x∈A i ∧ (L i).card<2^h
      let b y := pick fun i => y∈B i ∧ (R i).card<2^h
      let sub (U : Finset (Fin s)) : Protocol X Y :=
        if z : U.card<2^h then (ih U z).choose else .output true
      have dep U : (sub U).depth≤2*e*h := by
        dsimp only [sub]; split
        · rename_i z; exact (ih U z).choose_spec.1
        · simp [depth]
      have subok U (hu : U.card < 2^h) x y (ok : valid U x y) : (sub U).eval x y=f x y := by
        simpa [sub,hu] using (ih U hu).choose_spec.2 x y ok
      let K (i j : Option (Fin r)) : Protocol X Y :=
        i.elim (j.elim (.output true) (fun t => sub (R t))) (fun t => sub (L t))
      have dK i j : (K i j).depth≤2*e*h := by cases i <;> cases j <;> simp [K,dep,depth]
      let reply i := askBob e (fun y => enc (b y)) fun m => K i (dec m)
      have bspec i := bobSpec e (2*e*h) (fun y => enc (b y)) (fun m => K i (dec m)) (fun m => dK ..)
      refine ⟨aliceSends e (fun x => enc (a x)) (fun m => reply (dec m)),?_,?_⟩
      · apply (depth_aliceSends_le _ _ _ (fun m => (bspec (dec m)).1)).trans
        rw [Nat.mul_succ]; omega
      · intro x y ok; rw [eval_aliceSends]; simp only [idc,reply,(bspec _).2]
        cases ha : a x with
        | some i =>
          obtain ⟨xa,sz⟩ := just _ ha
          apply subok (L i) sz; intro v; obtain ⟨j,jt,xc,yd⟩ := ok v
          exact ⟨j,mem_filter.mpr ⟨jt,not_disjoint_iff.mpr ⟨x,xa,xc⟩⟩,xc,yd⟩
        | none =>
          cases hb : b y with
          | some i =>
            obtain ⟨yb,sz⟩ := just _ hb
            apply subok (R i) sz; intro v; obtain ⟨j,jt,xc,yd⟩ := ok v
            exact ⟨j,mem_filter.mpr ⟨jt,not_disjoint_iff.mpr ⟨y,yb,yd⟩⟩,xc,yd⟩
          | none =>
            change true=f x y; by_contra! no
            obtain ⟨i,xa,yb⟩ := (zeros x y).mp (by cases v : f x y <;> simp_all)
            rcases shrink i with sz|sz
            · exact (nothing _ ha i) ⟨xa,sz⟩
            · exact (nothing _ hb i) ⟨yb,sz⟩
  obtain ⟨P,dep,corr⟩ := build d univ (by simpa using budget)
  exact ⟨P,fun x y => corr x y (fun eq => by simpa using (ones x y).mp eq),dep⟩

end MathlibExt.Computability.CommunicationComplexity
