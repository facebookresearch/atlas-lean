/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Fintype.Card
public import Mathlib.Logic.Relation
import Mathlib.Tactic

/-! # Phase scales hidden by conditioning on the completion of a path -/

@[expose] public section
namespace SurvivorPhase
open Finset Function

/-- **A completed path uses supported transitions and multiplies departure survival ratios.**
The directed support is fixed. A path of length zero stays put with ratio one. Each allowed
step multiplies the continuation ratio by the rational ratio assigned to its departure state.
The endpoint contributes no survival factor after arrival. Two models with the same positive
transition weights on the support have exactly this ratio for each path before normalization.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, probabilistic machines, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies randomized
transitions. The completed-path ratio register is local. Defined here. -/
inductive Trip {Q : Type*} (E : Q → Q → Prop) (h : Q → ℚ) : ℕ → Q → Q → ℚ → Prop
  | idle (x : Q) : Trip E h 0 x x 1
  | go {n : ℕ} {x y z : Q} {v : ℚ} (edge : E x y) (rest : Trip E h n y z v) :
      Trip E h (n + 1) x z (h x * v)

/-- **A reported deadline allows its own unknown normalization at every start.**
For paths of a fixed length out of a given start, every supported complete path must have
the same likelihood ratio. Neither its endpoint nor its intermediate states are hidden in
the path record. The common factor is not supplied and may change with the starting state
and deadline. For positive path weights this is equality of the two survivor-conditioned laws.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, probabilistic machines, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies randomized paths.
The start-specific conditioning test is local. Defined here. -/
def flat {Q : Type*} (E : Q → Q → Prop) (h : Q → ℚ) (n : ℕ) :=
  ∀ x y z u v, Trip E h n x y u → Trip E h n x z v → u = v

private def sig {Q : Type*} (f : Q → Q) (h : Q → ℚ) : ℕ → Q → List ℚ
  | 0,_ => []
  | n + 1,x => h x::sig f h n (f x)

private theorem trunc {Q : Type*} (f : Q → Q) (h : Q → ℚ) (k : ℕ) (x : Q) :
    (sig f h (k + 1) x).take k = sig f h k x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    change h x :: (sig f h (k + 1) (f x)).take k = h x :: sig f h k (f x)
    rw [ih]

private theorem long {Q : Type*} [Fintype Q] [Nonempty Q] (f : Q → Q) (h : Q → ℚ) :
    ∀ x y, sig f h (Fintype.card Q - 1) x = sig f h (Fintype.card Q - 1) y →
      ∀ k, sig f h k x = sig f h k y := by
  classical
  let N:=Fintype.card Q; let C:=fun k => univ.image (sig f h k)
  let stable:=fun k => ∀ x y, sig f h k x = sig f h k y → sig f h (k + 1) x = sig f h (k + 1) y
  have next k (s : stable k) : stable (k + 1) := by
    intro x y eq; obtain ⟨a,b⟩:=List.cons.inj eq; exact congrArg₂ List.cons a (s _ _ b)
  have carry a b (le : a ≤ b) (s : stable a) : stable b := by
    induction b,le using Nat.le_induction with | base => exact s | succ k _ ih => exact next k ih
  have grow k (no : ¬stable k) : (C k).card < (C (k + 1)).card := by
    have image : (C (k + 1)).image (List.take k) = C k := by
      simp only [C,image_image,Function.comp_def,trunc]
    have le:=(card_image_le (s:=C (k + 1)) (f:=List.take k)); rw [image] at le
    refine lt_of_le_of_ne le (fun same => no ?_); intro x y eq
    have equal : ((C (k + 1)).image (List.take k)).card = (C (k + 1)).card := by rwa [image]
    apply injOn_of_card_image_eq equal (mem_image_of_mem _ (mem_univ x))
      (mem_image_of_mem _ (mem_univ y))
    simpa only [trunc] using eq
  have halt : stable (N - 1) := by
    by_contra no
    have size k (le : k ≤ N) : k + 1 ≤ (C k).card := by
      induction k with
      | zero => exact card_pos.mpr ⟨_,mem_image_of_mem _ (mem_univ (Classical.arbitrary Q))⟩
      | succ k ih =>
        have g:=grow k (fun s => no (carry _ _ (by omega) s)); have z:=ih (by omega); omega
    have end':=size N le_rfl
    have cap : (C N).card ≤ N := le_trans card_image_le (by simp [N]); omega
  intro x y start k
  have more j : sig f h (N - 1 + j) x = sig f h (N - 1 + j) y := by
    induction j with
    | zero => exact start
    | succ j ih => exact carry (N - 1) (N - 1 + j) (by omega) halt _ _ ih
  have drop a d (eq : sig f h (a + d) x = sig f h (a + d) y) : sig f h a x = sig f h a y := by
    induction d with
    | zero => exact eq
    | succ d ih =>
      apply ih; change sig f h ((a + d) + 1) x = sig f h ((a + d) + 1) y at eq
      simpa only [trunc] using congrArg (List.take (a + d)) eq
  exact drop k (N - 1) (by rw [Nat.add_comm]; exact more k)

private def prod {Q : Type*} (f : Q → Q) (h : Q → ℚ) : ℕ → Q → ℚ
  | 0,_ => 1
  | n + 1,x => h x * prod f h n (f x)

private theorem normal {Q : Type*} (E : Q → Q → Prop) (f : Q → Q) (step : ∀ x, E x (f x))
    (h : Q → ℚ) (n : ℕ) (x : Q) : ∃ y, Trip E h n x y (prod f h n x) := by
  induction n generalizing x with
  | zero => exact ⟨x,.idle _⟩
  | succ n ih => obtain ⟨y,t⟩:=ih (f x); exact ⟨y,.go (step _) t⟩

private theorem unpack {Q : Type*} (f : Q → Q) (h : Q → ℚ) (pos : ∀ x, h x ≠ 0) (x y : Q) (n : ℕ)
    (eq : ∀ k ≤ n, prod f h k x = prod f h k y) : sig f h n x = sig f h n y := by
  induction n generalizing x y with
  | zero => rfl
  | succ n ih =>
    have head:=eq 1 (by omega); simp only [prod,mul_one] at head
    apply congrArg₂ List.cons head; apply ih; intro k le
    have t:=eq (k + 1) (by omega); simp only [prod,head] at t; exact mul_left_cancel₀ (pos y) t

/-- **One survivor deadline on a finite irreducible support identifies all invisible phase scales.**
A finite nonempty state roster has a strongly connected directed support with a live incoming
and outgoing transition at every state. The two models share the positive transition weights
on that support. Their positive rational departure-survival ratios may vary by state. Each
start is recorded separately, but only completed paths, with their full ordered states, are
seen. At any single deadline at least the roster size, equality of the normalized laws already
forces equality at every deadline. Precisely the invisible ratios factor through a finite
phase label: all edges advance its label deterministically, and each used label advances to
every other. Thus the used labels form one cycle; no survival totals or shorter records are needed.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, probabilistic machines, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies randomized
transitions. The single-deadline phase-scale test is local. Proved here. -/
theorem classify {Q : Type*} [Fintype Q] [Nonempty Q] (E : Q → Q → Prop) (h : Q → ℚ)
    (pos : ∀ x, 0 < h x) (out : ∀ x, ∃ y, E x y) (inc : ∀ x, ∃ y, E y x)
    (strong : ∀ x y, Relation.ReflTransGen E x y) (T : ℕ) (late : Fintype.card Q ≤ T) :
    let phases := ∃ c f : Q → Q, (∀ x y, c x = c y → h x = h y) ∧
      (∀ x y, E x y → c y = f (c x)) ∧ ∀ x y, ∃ k : ℕ, f^[k] (c x) = c y
    (flat E h T ↔ phases) ∧ (flat E h T ↔ ∀ k, flat E h k) := by
  classical
  intro phases
  have forward (ok : flat E h T) : phases := by
    choose f step using out; let N:=Fintype.card Q; have np : 0 < N := Fintype.card_pos
    have peel (k : ℕ) (v : flat E h (k + 1)) : flat E h k := by
      intro x y z a b p q; obtain ⟨s,e⟩:=inc x
      exact mul_left_cancel₀ (pos s).ne' (v s y z _ _ (.go e p) (.go e q))
    have peelMore k d : flat E h (k + d) → flat E h k := by
      induction d with | zero => exact id | succ d ih => exact fun a => ih (peel _ a)
    have past k (le : k ≤ T) : flat E h k := by
      obtain ⟨d,eq⟩:=Nat.exists_eq_add_of_le le; exact peelMore k d (eq ▸ ok)
    have following x y (xy : E x y) : ∀ k, sig f h k y = sig f h k (f x) := by
      apply long; apply unpack _ _ (fun a => (pos a).ne'); intro k le
      obtain ⟨u,pu⟩:=normal E f step h k y; obtain ⟨v,pv⟩:=normal E f step h k (f x)
      exact mul_left_cancel₀ (pos x).ne' (past (k + 1) (by change k ≤ N - 1 at le; omega) x u v _ _
        (.go xy pu) (.go (step x) pv))
    let c:=fun x => Classical.choose (show ∃ y, sig f h N y = sig f h N x from ⟨x,rfl⟩)
    have rep x : sig f h N (c x) = sig f h N x :=
      Classical.choose_spec (show ∃ y, sig f h N y = sig f h N x from ⟨x,rfl⟩)
    have same {x y} (v : sig f h N x = sig f h N y) : c x = c y := by simp only [c,v]
    have atAll {x y} (eq : sig f h N x = sig f h N y) : ∀ k, sig f h k x = sig f h k y := by
      apply long
      have q : sig f h ((N - 1) + 1) x = sig f h ((N - 1) + 1) y := by
        rwa [show N - 1 + 1 = N by omega]
      simpa only [trunc] using congrArg (List.take (N - 1)) q
    let g:=fun x => c (f x)
    have adv x y (xy : E x y) : c y = g (c x) := by
      apply same; have parent:=atAll (rep x) (N + 1)
      exact (following _ _ xy N).trans (List.cons.inj parent).2.symm
    refine ⟨c,g,?_,adv,?_⟩
    · intro x y eq; have v:=(rep x).symm.trans (eq ▸ rep y); exact (List.cons.inj (atAll v 1)).1
    · intro x y; induction strong x y with
      | refl => exact ⟨0,rfl⟩
      | tail path edge ih =>
        obtain ⟨k,t⟩:=ih; exact ⟨k + 1,by rw [iterate_succ_apply',t,←adv _ _ edge]⟩
  have all (phase : phases) (k : ℕ) : flat E h k := by
    obtain ⟨c,f,factor,advance,_⟩:=phase
    have equal {n x y u} (p : Trip E h n x y u) :
        ∀ {w z v}, Trip E h n w z v → c x = c w → u = v := by
      induction p with
      | idle => intro w z v q _; cases q; rfl
      | @go n x a z w edge rest ih =>
        intro y b v q same; cases q with
        | go eb pb => rw [factor _ _ same,ih pb (by rw [advance _ _ edge,advance _ _ eb,same])]
    exact fun _ _ _ _ _ p q => equal p q rfl
  exact ⟨⟨forward,fun p => all p T⟩,⟨fun p => all (forward p),fun p => p T⟩⟩

end SurvivorPhase
