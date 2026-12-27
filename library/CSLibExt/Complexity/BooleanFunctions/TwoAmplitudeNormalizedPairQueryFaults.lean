/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Fintype.Order
import Mathlib.Tactic

/-! # Losing priced pair sums of a normalized positive profile -/

@[expose] public section
namespace MassProbe
open Finset

/-- **A pair counter reports the sum of the two named masses.**
The two endpoints may coincide. Each probe is individually named, so repeated pairs may be
charged different prices. The discrepancy bill sums the natural prices of precisely those
probes on which the proposed rational profiles give different readings.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, input queries, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies input queries. The
priced finite pair-counter experiment is local. Defined here. -/
def bill {I J : Type*} [Fintype J] (u v : J → I) (price : J → ℕ) (p P : I → ℚ) :=
  ∑ j, if p (u j) + p (v j) = P (u j) + P (v j) then 0 else price j

private def layer {I : Type*} (f : I → ℚ) (a : ℚ) (i : I) := if |f i|=a then f i else 0

private theorem cancels {I : Type*} (f : I → ℚ) (a : ℚ) (x y : I) (zero : f x + f y = 0) :
    layer f a x + layer f a y = 0 := by
  have neg : f x= -f y := by linarith
  simp only [layer,neg,abs_neg]; split_ifs <;> ring

private theorem thin {I : Type*} [Fintype I] (f : I → ℚ) (nz : ∃ i, f i ≠ 0)
    (normal : ∑ i, f i = 0) :
    ∃ g : I → ℚ, (∃ i, g i ≠ 0) ∧ (∑ i, g i) = 0 ∧
      (∃ a b : ℚ, ∀ i, g i = 0 ∨ |g i|=a ∨ |g i|=b) ∧ ∀ i j, f i + f j = 0 → g i + g j = 0 := by
  classical
  obtain ⟨x,hx⟩:=nz; let a:=|f x|; let stocks:=univ.image (fun i => |f i|)
  let sumAt:=fun b => ∑ i, layer f b i
  have atX : layer f a x = f x := by simp [layer,a]
  by_cases balanced : sumAt a = 0
  · refine ⟨layer f a,⟨x,atX ▸ hx⟩,balanced,⟨a,a,?_⟩,cancels f a⟩
    intro i; unfold layer; split_ifs with eq
    · exact Or.inr (.inl eq)
    · exact Or.inl rfl
  · have whole : (∑ b ∈ stocks, sumAt b) = 0 := by
      dsimp only [sumAt]; rw [sum_comm]; simpa [stocks,layer] using normal
    have other : ∃ b ∈ stocks, b ≠ a ∧ sumAt b ≠ 0 := by
      by_contra! h; apply balanced
      rw [sum_eq_single_of_mem a (mem_image_of_mem _ (mem_univ x))
        (fun b hb ne => h b hb ne)] at whole
      exact whole
    obtain ⟨b,_,ne,hb⟩:=other
    let g:=fun i => sumAt b * layer f a i-sumAt a * layer f b i
    refine ⟨g,⟨x,?_⟩,?_,⟨|sumAt b| * a,|sumAt a| * b,?_⟩,?_⟩
    · have diff : |f x|≠b := Ne.symm ne
      simpa [g,atX,layer,diff,a] using mul_ne_zero hb hx
    · dsimp only [g]; rw [sum_sub_distrib,←mul_sum,←mul_sum]
      change sumAt b * sumAt a-sumAt a * sumAt b = 0
      ring
    · intro i; by_cases e : |f i|=a
      · have e' : |f i|≠b := fun eq => ne (eq.symm.trans e)
        exact Or.inr (.inl (by simp [g,layer,e,abs_mul,ne.symm]))
      by_cases z : |f i|=b
      · exact Or.inr (.inr (by simp [g,layer,z,ne,abs_mul]))
      · exact Or.inl (by simp [g,layer,e,z])
    · intro i j eq; dsimp only [g]
      linear_combination sumAt b * cancels f a i j eq-sumAt a * cancels f b i j eq

private theorem fit {I : Type*} [Finite I] (p g : I → ℚ) (hp : ∀ i, 0 < p i) (nz : ∃ i, g i ≠ 0) :
    ∃ e : ℚ, 0 < e ∧ ∀ i, 0 < p i + e * g i := by
  classical
  let _ := Fintype.ofFinite I
  obtain ⟨j,_⟩:=nz; let _ : Nonempty I:=⟨j⟩
  obtain ⟨b,maximal⟩:=Finite.exists_max (fun i => |g i|/p i)
  let M:=|g b|/p b; have mp : 0 ≤ M := div_nonneg (abs_nonneg _) (hp _).le
  refine ⟨1/(1 + M),one_div_pos.mpr (by linarith),?_⟩; intro i
  have lim:= (div_le_iff₀ (hp i)).mp (maximal i); have ab:=neg_abs_le (g i)
  have d : 0 < 1 + M := by linarith
  have const : 0 < p i * (1 + M) + g i := by nlinarith only [lim,ab,hp i]
  rw [one_div_mul_eq_div,add_div' _ _ _ d.ne']; exact div_pos const d

/-- **Every affordable normalized pair-sum ambiguity has a rival with at most two amplitudes.**
A finite state roster carries positive rational masses of unit total. Each of finitely many
probes names two sites and has a natural erasure price. Some distinct positive unit-total
profile differs only on probes of total price at most the inclusive budget exactly when there
is such a rival whose nonzero coordinate changes have at most two absolute values. Moreover,
for every proposed rival one of this form preserves every pair equation it already preserves.
The two amplitudes need not be equal, and the mass units are common to the two profiles.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, input queries, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies individual queries.
The constrained error certificate is local. Proved here. -/
theorem witness {I J : Type*} [Fintype I] [Fintype J] (u v : J → I) (price : J → ℕ) (B : ℕ)
    (p : I → ℚ) (hp : ∀ i, 0 < p i) (one : ∑ i, p i = 1) :
    let good := fun P : I → ℚ => P ≠ p ∧ (∀ i, 0 < P i) ∧ (∑ i,P i) = 1 ∧ bill u v price p P ≤ B
    let sparse := fun P : I → ℚ => ∃ a b : ℚ, ∀ i, P i = p i ∨ |P i-p i|=a ∨ |P i-p i|=b
    (∀ P, good P → ∃ Q, good Q ∧ sparse Q ∧ ∀ i j, p i + p j = P i + P j → p i + p j = Q i + Q j) ∧
      ((∃ P, good P) ↔ ∃ Q, good Q ∧ sparse Q) := by
  classical
  intro good sparse
  have make (P) (h : good P) : ∃ Q, good Q ∧ sparse Q ∧
      ∀ i j, p i + p j = P i + P j → p i + p j = Q i + Q j := by
    obtain ⟨diff,_,normal,budget⟩:=h
    let f:=fun i => P i-p i
    have nz : ∃ i, f i ≠ 0 := by by_contra! no; apply diff; funext i; exact sub_eq_zero.mp (no i)
    have ns : ∑ i, f i = 0 := by simp [f,sum_sub_distrib,normal,one]
    obtain ⟨g,nonzero,total,⟨a,b,size⟩,keep⟩:=thin f nz ns
    obtain ⟨e,pos,ok⟩:=fit p g hp nonzero
    let Q:=fun i => p i + e * g i
    have safe i j (eq : p i + p j = P i + P j) : p i + p j = Q i + Q j := by
      have z : f i + f j = 0 := by dsimp [f]; linarith
      dsimp only [Q]; linear_combination -e * keep i j z
    refine ⟨Q,⟨?_,ok,?_,le_trans ?_ budget⟩,⟨|e| * a,|e| * b,?_⟩,safe⟩
    · intro eq; obtain ⟨i,hi⟩:=nonzero; have h:=congrFun eq i; change p i + e * g i = p i at h
      exact (mul_ne_zero pos.ne' hi) (by linarith)
    · dsimp only [Q]; rw [sum_add_distrib,←mul_sum,total,one]; ring
    · apply sum_le_sum; intro j _; by_cases kept : p (u j) + p (v j) = P (u j) + P (v j)
      · simp [safe _ _ kept]
      · simp [kept]; split_ifs <;> omega
    · intro i; dsimp only [Q]; rcases size i with z|z|z
      · left; rw [z]; ring
      · right; left; simp [abs_mul,z]
      · right; right; simp [abs_mul,z]
  refine ⟨make,?_,?_⟩
  · rintro ⟨P,t⟩; obtain ⟨Q,g,s,_⟩:=make P t; exact ⟨Q,g,s⟩
  · rintro ⟨Q,g,_⟩; exact ⟨Q,g⟩

/-- **Three retained star sums and total mass can force a second nonzero amplitude.**
On five named sites keep the three sums between site zero and sites one,
two and three. A rational normalized perturbation has zero total. Every
such change preserving those sums is proportional to the vector
$(1,-1,-1,-1,2)$. Changing the first mass therefore requires unequal
nonzero absolute changes. No ordering of the five changes is assumed.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, input queries, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies input queries. The
five-site obstruction is local. Proved here. -/
theorem star (g : Fin 5 → ℚ) (zero : ∑ i, g i = 0)
    (h1 : g 0 + g 1 = 0) (h2 : g 0 + g 2 = 0) (h3 : g 0 + g 3 = 0) :
    g 1= -g 0 ∧ g 2= -g 0 ∧ g 3= -g 0 ∧ g 4 = 2 * g 0 ∧
      (g 0 ≠ 0 → |g 4|≠|g 0|) := by
  rw [Fin.sum_univ_five] at zero
  refine ⟨by linarith,by linarith,by linarith,by linarith,?_⟩
  intro ne eq; have val : g 4 = 2 * g 0 := by linarith
  rw [val,abs_mul,abs_of_nonneg (by norm_num : (0:ℚ) ≤ 2)] at eq
  exact (abs_ne_zero.mpr ne) (by linarith)

end MassProbe
