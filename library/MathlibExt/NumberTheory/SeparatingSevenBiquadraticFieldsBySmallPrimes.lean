/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic

namespace MetaMathlibExt
namespace StanfordSeven
open Matrix
open scoped Kronecker
public abbrev J := Fin 7
public def rad : J → ℕ := ![5,13,17,29,65,85,145]
public def other (j : J) := 32045 / rad j
public abbrev Q (d : ℕ) := QuadraticAlgebra ℤ (((d : ℤ)-1)/4) 1
public def baseElt (d : ℕ) : Fin 2 → Q d := ![⟨1,0⟩,⟨0,1⟩]
public def gram (d : ℕ) : Matrix (Fin 2) (Fin 2) ℤ :=
  fun i j => QuadraticAlgebra.trace (baseElt d i * baseElt d j)
public def productGram (j : J) := gram (rad j) ⊗ₖ gram (other j)
public def roots (p d : ℕ) : ℕ := ((List.range p).filter fun x =>
  (x*x)%p == (x+(d-1)/4)%p).length
public def splits (p : ℕ) (j : J) : Bool := roots p (rad j) * roots p (other j) == 4
public def allowed (p : ℕ) : Bool := decide (p.Prime ∧ p%2=1 ∧ 32045%p≠0)
public def primeSet (n : ℕ) := (Finset.range (n+1)).filter (fun p => allowed p)
public def distinguishes (s : Finset ℕ) :=
  ∀ i j : J, (∀ p ∈ s, splits p i = splits p j) → i=j
public def small : Fin 9 → ℕ := ![3,7,11,19,23,31,37,41,43]
public def triple (p q r : ℕ) :=
  (p=19 ∧ q=23 ∧ r=43) ∨ (p=19 ∧ q=37 ∧ r=43) ∨ (p=23 ∧ q=37 ∧ r=43)
private def flags (p : ℕ) (j : J) : Bool :=
  ((#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,37,0,0,0,42,0,0,0,0,0,0,0,0,0,0,0,0,0,112,0,0,0,
    0,0,70,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,19,0,0,0,0,0,28,0,0,0,73,0,112,0,0,0,0,0,19,
    0,0,0,28,0,0,0,0,0,37,0,0,0,0,0,0,0,112,0,0,0,0,0,0,0,0,0,42,0,73,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,70,0,0,0,19,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,70,0,0,0,
    0,0,112,0,0,0,0,0,0,0,0,0,42,0,0,0,0,0,127,0,0,0,0,0,0,0,0,0,0,0,0,0,112,0,0,0,0,0,
      0] : Array ℕ).getD p 0).testBit j.val
private def countUp (j : J) := ((primeSet 199).filter fun p => flags p j).card
private lemma known : ∀ p ≤ 199, allowed p → ∀ j : J, splits p j = flags p j := by
  decide +kernel
private lemma pset (n p : ℕ) : p ∈ primeSet n ↔ p ≤ n ∧ allowed p := by
  simp only [primeSet,Finset.mem_filter,Finset.mem_range,Nat.lt_succ_iff]
private lemma counts (j : J) : ((primeSet 199).filter fun p => splits p j).card =
    (![8,10,8,8,11,11,11] : J → ℕ) j := by
  have e : (primeSet 199).filter (fun p => splits p j) =
      (primeSet 199).filter (fun p => flags p j) := by
    apply Finset.filter_congr; intro p hp; rw [known p ((pset _ _).mp hp).1 ((pset _ _).mp hp).2]
  rw [e]; exact (by decide +kernel : ∀ k : J, countUp k = (![8,10,8,8,11,11,11] : J → ℕ) k) j
private lemma disc (j : J) : (productGram j).det = 1026882025 := by
  rw [productGram, Matrix.det_kronecker, Matrix.det_fin_two, Matrix.det_fin_two]
  simp only [Fintype.card_fin]
  fin_cases j <;> decide +kernel
private def sig (p q r : ℕ) (j : J) := (flags p j,flags q j,flags r j)
private def sep (p q r : ℕ) := ∀ i j : J, sig p q r i = sig p q r j → i=j
private instance decSep (p q r : ℕ) : Decidable (sep p q r) := by unfold sep; infer_instance
private instance decTr (p q r : ℕ) : Decidable (triple p q r) := by unfold triple; infer_instance
private lemma three (i j k : Fin 9) (ij : i < j) (jk : j < k) :
    distinguishes {small i,small j,small k} ↔ triple (small i) (small j) (small k) := by
  have h : ∀ i : Fin 9, small i ≤ 199 ∧ allowed (small i) := by decide +kernel
  have e (i : Fin 9) (a : J) := known (small i) (h i).1 (h i).2 a
  have r : distinguishes {small i,small j,small k} ↔ sep (small i) (small j) (small k) := by
    simp only [distinguishes,Finset.mem_insert,Finset.mem_singleton,sep,sig,Prod.mk.injEq]
    constructor
    · intro z a b g; apply z a b; intro p hp
      rcases hp with h|h|h
      · subst p; rw [e,e]; exact g.1
      · subst p; rw [e,e]; exact g.2.1
      · subst p; rw [e,e]; exact g.2.2
    · intro z a b g; apply z a b
      refine ⟨?_,?_,?_⟩
      · rw [← e,← e]; exact g _ (Or.inl rfl)
      · rw [← e,← e]; exact g _ (Or.inr (Or.inl rfl))
      · rw [← e,← e]; exact g _ (Or.inr (Or.inr rfl))
  rw [r]; exact (by decide +kernel : ∀ i j k : Fin 9, i<j → j<k →
    (sep (small i) (small j) (small k) ↔ triple (small i) (small j) (small k))) i j k ij jk
private lemma small_all (p : ℕ) (h : p ≤ 43) : allowed p ↔ ∃ i : Fin 9, small i = p :=
  (by decide +kernel : ∀ n : Fin 44, allowed n.val ↔ ∃ i : Fin 9, small i = n.val) ⟨p,by omega⟩
private lemma upto (n : ℕ) : distinguishes (primeSet n) ↔ 43 ≤ n := by
  constructor
  · intro h; by_contra! z
    have bad := h 0 2 (fun p hp => by
      obtain ⟨b,a⟩ := (pset _ _).mp hp
      rw [known p (by omega) a, known p (by omega) a]
      exact (by decide +kernel : ∀ i : Fin 43, flags i.val 0 = flags i.val 2) ⟨p,by omega⟩)
    exact (by decide : (0 : J) ≠ 2) bad
  · intro h a b g
    have w : distinguishes {19,23,43} := (three 3 4 8 (by decide) (by decide)).mpr (by decide)
    apply w a b; intro p hp; apply g; apply (pset _ _).mpr
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> exact ⟨by omega,by decide⟩
private lemma two (p q : ℕ) : ¬distinguishes {p,q} := by
  intro h; let f (j : J) := (splits p j,splits q j)
  have inj : Function.Injective f := by
    intro a b z; apply h a b; intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl
    · exact congrArg Prod.fst z
    · exact congrArg Prod.snd z
  have t := Fintype.card_le_of_injective f inj; simp [J] at t
public def profile (j : J) := ((List.range 42).filter allowed).map (fun p => splits p j)
private def profile' (j : J) := ((List.range 42).filter allowed).map (fun p => flags p j)
private lemma profileEq (j : J) : profile j = profile' j := by
  unfold profile profile'; apply List.map_congr_left; intro p hp
  obtain ⟨lt,a⟩ := List.mem_filter.mp hp
  exact known p (by have := List.mem_range.mp lt; omega) a j
end StanfordSeven
open StanfordSeven

-- Number-field reading (not proved here): when $\mathbb Z[\omega]$ is the ring of integers of
-- $\mathbb Q(\sqrt d)$ and the ring of integers of $\mathbb Q(\sqrt d,\sqrt{d'})$ is the tensor
-- product, `productGram j` is a Gram matrix of the trace form of that biquadratic field, so its
-- determinant is the field discriminant; by Dedekind–Kummer, `splits p j` then says that the odd
-- unramified prime $p$ splits completely in that field.
/-- **Root-count profiles of seven Kronecker products of quadratic trace forms.**
Let $d$ run through $5,13,17,29,65,85,145$ (in this order, indexed by $j=0,\dots,6$) and put
$d'=32045/d$. For a positive integer $e$, let $\omega$ be the generator of
$\mathbb Z[\omega]$ with $\omega^2=\omega+(e-1)/4$ (integer division), let $G_e$ be the
$2\times2$ integer matrix of traces $\operatorname{tr}(b_kb_l)$ for the basis $b_0=1$,
$b_1=\omega$, and let $P_j=G_d\otimes G_{d'}$ be the Kronecker product. For a natural number $p$,
let $r_p(e)$ be the number of residues $x\in\{0,\dots,p-1\}$ with $x^2\equiv x+(e-1)/4\pmod p$,
and say that $p$ splits for $j$ when $r_p(d)\,r_p(d')=4$. Call $p$ allowed when it is an odd prime
not dividing $32045$. A set $S$ of natural numbers separates the seven indices when two indices
$j,j'$ for which every $p\in S$ splits for $j$ exactly when it splits for $j'$ are equal. Then:
- for each $j$, $d$ and $d'$ are coprime, $dd'=32045$, $\det P_j=1026882025$, and the number of
  allowed $p\le199$ that split for $j$ is $8,10,8,8,11,11,11$ for $j=0,\dots,6$;
- the profile of $j$, the list of answers to "does $p$ split for $j$" over the allowed $p\le41$
  in increasing order, takes exactly $4$ distinct values over the seven indices;
- for every natural number $n$, the allowed $p\le n$ separate the seven indices if and only if
  $n\ge43$;
- no set $\{p,q\}$ of natural numbers $p,q$ (prime or not, possibly equal) separates the seven
  indices;
- the allowed $p\le43$ are exactly $3,7,11,19,23,31,37,41,43$, and three distinct numbers among
  them separate the seven indices if and only if they form $\{19,23,43\}$, $\{19,37,43\}$ or
  $\{23,37,43\}$.

Source: Brian Conrad, Stanford Math 154, *Discriminant of composite fields*,
[p. 1](https://math.stanford.edu/~conrad/154Page/handouts/disccomposite.pdf#page=1).
The handout gives the product trace pairing for coprime discriminants. The common value and
the finite splitting classifications are derived here. -/
public theorem separating_seven_biquadratic_fields_of_equal_discriminant :
    (∀ j : J, (rad j).Coprime (other j) ∧ rad j * other j = 32045 ∧
      (productGram j).det = 1026882025 ∧ ((primeSet 199).filter fun p => splits p j).card =
        (![8,10,8,8,11,11,11] : J → ℕ) j) ∧
    ((List.finRange 7).map profile).eraseDups.length = 4 ∧
    (∀ n, distinguishes (primeSet n) ↔ 43 ≤ n) ∧ (∀ p q, ¬distinguishes {p,q}) ∧
    (∀ p ≤ 43, allowed p ↔ ∃ i : Fin 9, small i = p) ∧
    (∀ i j k : Fin 9, i<j → j<k →
      (distinguishes {small i,small j,small k} ↔ triple (small i) (small j) (small k))) := by
  refine ⟨fun j => ?_,?_,upto,two,small_all,three⟩
  · have z := (by decide +kernel : ∀ i : J, (rad i).Coprime (other i) ∧ rad i * other i = 32045) j
    exact ⟨z.1,z.2,disc j,counts j⟩
  · suffices profile = profile' by rw [this]; decide +kernel
    exact funext profileEq
end MetaMathlibExt
