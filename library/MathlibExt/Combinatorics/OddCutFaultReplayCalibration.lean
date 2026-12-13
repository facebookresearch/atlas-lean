/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

/-!
# Odd pass counts under replayed vertex faults

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.4, random cuts, pp. 31–32. Vadhan evaluates a cut by random vertex choices. An unreported
sign-changing fault and its replay across passes are derived here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.OddCutFaultReplayCalibration
open Finset

/-- **Signed edge contrasts under one, three and five random vertex flips.** A
single fault flips the side of a vertex selected by the law $p$. Thus the sign
of the edge $ij$ has mean multiplier $c=1-2(p_i+p_j)$. With probability $r$
all passes repeat the very same flip; otherwise they choose independently. Only
odd pass counts are read, each against the same unknown signed edge weight.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.4, random cuts, pp. 31–32. Vadhan considers a random partition of graph vertices. These
repeated-fault contrast readings and their shared replay chance are defined here. -/
def reads (x y w r : ℝ) :=
  let c := 1-2*(x+y)
  (w*c,w*(r*c+(1-r)*c^3),w*(r*c+(1-r)*c^5))

private theorem squares (c C w W r R : ℝ) (wz : w ≠ 0) (cz : c ≠ 0) (live : c ^ 2 < 1)
    (fresh : r < 1) (a : w * c = W * C)
    (b : w * (r * c + (1 - r) * c ^ 3) = W * (R * C + (1 - R) * C ^ 3))
    (d : w * (r * c + (1 - r) * c ^ 5) = W * (R * C + (1 - R) * C ^ 5)) :
    c ^ 2 = C ^ 2 ∧ r = R := by
  let A := w*c; let B := w*(r*c+(1-r)*c^3); let D := w*(r*c+(1-r)*c^5)
  have k : A-B=A*(1-r)*(1-c^2) := by dsimp only [A,B]; ring
  have nz : A-B≠0 := k ▸ mul_ne_zero (mul_ne_zero (mul_ne_zero wz cz) (sub_pos.mpr fresh).ne')
    (sub_pos.mpr live).ne'
  have l : D-B=c^2*(B-A) := by dsimp only [A,B,D]; ring
  have h : D-B=C^2*(B-A) := by dsimp only [A,B,D]; rw [a,b,d]; ring
  have eq : c^2=C^2 := by apply mul_right_cancel₀ nz; linear_combination l-h
  refine ⟨eq,?_⟩; apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero wz cz) (sub_pos.mpr live).ne')
  linear_combination b-(R+(1-R)*C^2)*a-w*c*(1-R)*eq

private theorem rowSum {I : Type*} [Fintype I] [DecidableEq I] (p : I → ℝ)
    (unit : ∑ j, p j = 1) (i : I) :
    (∑ j∈univ.erase i,(1-2*(p i+p j))^2)=(Fintype.card I:ℝ)-5+
      4*((Fintype.card I:ℝ)-4)*((p i)^2-p i)+4*(∑ j,(p j)^2) := by
  have all j : (1-2*(p i+p j))^2=(1-2*p i)^2-4*(1-2*p i)*p j+4*(p j)^2 := by ring
  have h := sum_erase_add (s:=(univ : Finset I)) (fun j ↦ (1-2*(p i+p j))^2) (mem_univ i)
  conv at h => rhs; simp only [all,sum_add_distrib,sum_sub_distrib,←mul_sum,unit,sum_const,
    card_univ,nsmul_eq_mul]
  linear_combination h

/-- **Odd contrasts identify the vertex fault law even when edge signs are unknown.**
Compare strictly positive normalized laws and assume replay probability $r<1$. On a finite set
of at least five vertices assume all off-diagonal edge weights and single-pass attenuations are
nonzero, with the latter strictly between minus one and one. Three odd pass counts recover the
law, replay probability and each observed weight. At four vertices replacing each mass by its
half-complement preserves the sum, and is a probability law when all original masses are at most
$1/2$; reversing every edge weight hides the change at all three pass counts.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.4, random cuts, pp. 31–32. Vadhan studies cut scores of random sides. Removing the square
ambiguity by normalized vertex masses and the four-vertex alias are derived here. -/
theorem identify {I : Type*} [Fintype I] (o : I) (p P : I → ℝ)
    (w W : I → I → ℝ) (r R : ℝ) (many : 5 ≤ Fintype.card I) (pp : ∀ i, 0 < p i ∧ 0 < P i)
    (unit : (∑ i, p i) = 1 ∧ (∑ i, P i) = 1) (fresh : r < 1)
    (edge : ∀ i j, i ≠ j → w i j ≠ 0 ∧ 1 - 2 * (p i + p j) ≠ 0 ∧ (1 - 2 * (p i + p j)) ^ 2 < 1) :
    ((∀ i j,i≠j → reads (p i) (p j) (w i j) r=reads (P i) (P j) (W i j) R) ↔
      p=P ∧ r=R ∧ ∀ i j,i≠j → w i j=W i j) ∧
      (∀ (u : Fin 4 → ℝ),(∑ i,u i)=1 → (∑ i,(1/2-u i))=1 ∧ ∀ i j v t,
        reads (u i) (u j) v t=reads (1/2-u i) (1/2-u j) (-v) t) := by
  classical
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro obs; have raw i j (ne : i≠j) := Prod.mk.inj (obs i j ne)
    have sq i j (ne : i≠j) := squares _ _ _ _ _ _ (edge i j ne).1 (edge i j ne).2.1
      (edge i j ne).2.2 fresh
      (raw i j ne).1 (Prod.mk.inj (raw i j ne).2).1 (Prod.mk.inj (raw i j ne).2).2
    let N : ℝ := Fintype.card I; let C := (∑ i,(p i)^2)-(∑ i,(P i)^2)
    have big : (5:ℝ)≤N := by dsimp only [N]; exact_mod_cast many
    have eq i : (N-4)*(((p i)^2-p i)-((P i)^2-P i))+C=0 := by
      have e := sum_congr (s₁:=univ.erase i) rfl
        (fun j hj ↦ (sq i j (Ne.symm (ne_of_mem_erase hj))).1)
      rw [rowSum p unit.1,rowSum P unit.2] at e; dsimp only [N,C]; linear_combination e/4
    have total := sum_congr (s₁:=(univ : Finset I)) rfl (fun i _ ↦ eq i)
    simp only [sum_add_distrib,←mul_sum,sum_sub_distrib,unit.1,unit.2,sum_const,
      card_univ,nsmul_eq_mul] at total
    rw [mul_zero] at total
    change (N-4)*((_-1)-(_-1))+N*C=0 at total
    have zero : C=0 := by
      apply mul_left_cancel₀ (by linarith only [big] : N-4+N≠0)
      dsimp only [C] at total ⊢; linear_combination total
    have localEq i : p i=P i ∨ p i+P i=1 := by
      have e := eq i; rw [zero,add_zero] at e
      have g := (mul_eq_zero.mp e).resolve_left (by linarith only [big])
      have z : (p i-P i)*(p i+P i-1)=0 := by linear_combination g
      exact (mul_eq_zero.mp z).imp sub_eq_zero.mp sub_eq_zero.mp
    have weights i : p i=P i := by
      by_contra ni; have flip := (localEq i).resolve_left ni
      have others j (nj : j≠i) : p j=P j := by
        by_contra bad; have fj := (localEq j).resolve_left bad
        have room : ({i,j}:Finset I)⊂univ := by
          apply ssubset_iff_subset_ne.mpr
          refine ⟨subset_univ _,?_⟩
          intro e; have h := congrArg Finset.card e; simp [Ne.symm nj] at h; omega
        obtain ⟨k,_,nk⟩ := exists_of_ssubset room
        have small (v : I → ℝ) (pos : ∀ k,0<v k) (norm : (∑ k,v k)=1) : v i+v j<1 := by
          have g := sum_lt_sum_of_subset (f:=v) (s:=({i,j}:Finset I)) (t:=univ)
            (subset_univ _) (mem_univ k) nk (pos k) (fun l _ _ ↦ (pos l).le)
          simpa [Ne.symm nj,norm] using g
        linarith only [small p (fun k ↦ (pp k).1) unit.1,small P (fun k ↦ (pp k).2) unit.2,flip,fj]
      have sub := sum_eq_single i (s:=(univ : Finset I)) (f:=fun j ↦ p j-P j)
        (fun j _ ne ↦ sub_eq_zero.mpr (others j ne)) (by simp)
      rw [sum_sub_distrib,unit.1,unit.2,sub_self] at sub; exact ni (sub_eq_zero.mp sub.symm)
    have laws := funext weights; subst P
    have nonempty : Nontrivial I := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨z,nz⟩ := exists_ne o; refine ⟨rfl,(sq z o nz).2,?_⟩; intro i j ne
    exact mul_right_cancel₀ (edge i j ne).2.1 (raw i j ne).1
  · rintro ⟨rfl,rfl,h⟩ i j ne; rw [h i j ne]
  · intro u unit; constructor
    · rw [sum_sub_distrib,unit]; norm_num
    · intro i j v t; dsimp [reads]; congr 1 <;> ring_nf

end MathlibExt.Combinatorics.OddCutFaultReplayCalibration
