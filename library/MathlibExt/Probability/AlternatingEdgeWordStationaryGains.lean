/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic

/-!
# Stationary flows from alternating edge words

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, walk transition probabilities, p. 36. Vadhan describes a finite walk using its transition
matrix. The missing-loop word experiment with a masked endpoint is derived here.
-/

@[expose] public section
namespace MathlibExt.Probability.AlternatingEdgeWordStationaryGains
open Finset

/-- **A destination-masked alternating word probability at stationarity.** For a stationary
Markov chain with positive stationary law $p$ and directed stationary edge masses $f$, the
probability of $ij$ is $f_{ij}$. Each extra round trip multiplies it by the product of the
transition probabilities from $j$ to $i$ and back. The reading is the word probability times
the unknown gain at the final site $j$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, walk transition probabilities, p. 36. Vadhan describes finite-state walk transitions. The
masked nonloop word observation is defined here. -/
noncomputable def readout (p q f e g : ℝ) (n : ℕ) := g*f*(f*e/(p*q))^n

private theorem constant {I : Type*} [Fintype I] (f F : I → I → ℝ) (t : I → ℝ) (o : I)
    (pos : ∀ i j, i ≠ j → 0 < f i j) (bal : ∀ i, (∑ j, f i j) = ∑ j, f j i)
    (alt : ∀ i, (∑ j, F i j) = ∑ j, F j i) (off : ∀ i j, i ≠ j → F i j = f i j * t j) :
    ∀ i,t i=t o := by
  classical
  obtain ⟨s,_,big⟩ := exists_max_image univ t ⟨o,mem_univ _⟩
  have eq i j : F i j-F j i=f i j*t j-f j i*t i := by
    by_cases e : i=j
    · subst j; ring
    · rw [off i j e,off j i (Ne.symm e)]
  have mass := sum_congr (s₁:=(univ : Finset I)) rfl (fun j _ ↦ eq s j)
  simp only [sum_sub_distrib,←sum_mul,alt,sub_self] at mass
  have total : ∑ j,f s j*(t s-t j)=0 := by
    simp only [mul_sub,sum_sub_distrib,←sum_mul]; rw [bal s]; linear_combination mass
  have nn j (_ : j∈(univ : Finset I)) : 0≤f s j*(t s-t j) := by
    by_cases h : s=j
    · subst j; simp
    · exact mul_nonneg (pos _ _ h).le (sub_nonneg.mpr (big j (mem_univ _)))
  have each j : t s=t j := by
    by_cases h : s=j
    · rw [h]
    · have z := (sum_eq_zero_iff_of_nonneg nn).mp total j (mem_univ _)
      exact sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left (pos s j h).ne')
  intro i; exact (each i).symm.trans (each o)

/-- **Two alternating words on nonloop edges identify a destination-masked stationary walk.**
Both proposed flows have the given positive row and column masses and unit total. Every
reference nonloop flow is positive and the gains are positive. On at least three vertices,
finitely many in all, equality of $ij$ and $ijij$ readings for distinct $i,j$ identifies both
distributions, the full directed flow including holds, and all gains. With two vertices distinct
normalized laws can agree for every even-length alternating word $(ij)^{n+1}$, in either
direction.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, walk transition probabilities, p. 36. Vadhan represents finite walk steps by transition
probabilities. Stationarity and masked edge words, rather than observed holding probabilities,
give this inverse. -/
theorem recover {I : Type*} [Fintype I] (p P g G : I → ℝ) (f F : I → I → ℝ) (o : I)
    (three : ∀ i : I, ∃ j k : I, i ≠ j ∧ i ≠ k ∧ j ≠ k)
    (pos : ∀ i, 0 < p i ∧ 0 < P i ∧ 0 < g i ∧ 0 < G i) (edges : ∀ i j, i ≠ j → 0 < f i j)
    (mass : (∑ i,p i)=1 ∧ (∑ i,P i)=1)
    (flow : ∀ i,(∑ j,f i j)=p i ∧ (∑ j,f j i)=p i ∧ (∑ j,F i j)=P i ∧ (∑ j,F j i)=P i) :
    ((∀ i j,i≠j → ∀ n≤1,readout (p i) (p j) (f i j) (f j i) (g j) n=
      readout (P i) (P j) (F i j) (F j i) (G j) n) ↔ p=P ∧ f=F ∧ g=G) ∧
      (∀ n,readout (1/2) (1/2) (1/10) (1/10) 1 n=readout (1/5) (4/5) (2/25) (2/25) (5/4) n) := by
  constructor
  · constructor
    · intro obs; let t := fun i ↦ g i/G i
      have ok i : 0<t i := div_pos (pos i).2.2.1 (pos i).2.2.2
      have at0 i j (ne : i≠j) : g j*f i j=G j*F i j := by
        simpa [readout] using obs i j ne 0 (by decide)
      have off i j (ne : i≠j) : F i j=f i j*t j := by
        dsimp only [t]; field_simp [(pos j).2.2.2.ne']; linear_combination -(at0 i j ne)
      have fixed := constant f F t o edges (fun i ↦ (flow i).1.trans (flow i).2.1.symm)
        (fun i ↦ (flow i).2.2.1.trans (flow i).2.2.2.symm) off
      let u := fun i ↦ P i/p i; have pu i : 0<u i := div_pos (pos i).2.1 (pos i).1
      have pair i j (ne : i≠j) : u i*u j=(t o)^2 := by
        have e := obs i j ne 1 (by decide); simp only [readout,pow_one,←at0 i j ne] at e
        have h := mul_left_cancel₀ (mul_pos (pos j).2.2.1 (edges i j ne)).ne' e
        rw [off i j ne,off j i (Ne.symm ne),fixed i,fixed j] at h
        field_simp [(pos i).1.ne',(pos i).2.1.ne',(pos j).1.ne',(pos j).2.1.ne'] at h
        dsimp only [u]; field_simp [(pos i).1.ne',(pos j).1.ne']
        apply mul_left_cancel₀ (mul_pos (edges i j ne) (edges j i (Ne.symm ne))).ne'
        linear_combination h
      have scales i : u i=t o := by
        obtain ⟨j,k,ij,ik,jk⟩ := three i
        have same := mul_right_cancel₀ (pu k).ne' ((pair i k ik).trans (pair j k jk).symm)
        apply (pow_left_inj₀ (pu i).le (ok o).le (by decide : 2≠0)).mp
        simpa only [pow_two,←same] using pair i j ij
      have pi i : P i=t o*p i := (div_eq_iff (pos i).1.ne').mp (scales i)
      have unit := sum_congr (s₁:=(univ : Finset I)) rfl (fun i _ ↦ pi i)
      rw [←mul_sum,mass.1,mass.2,mul_one] at unit
      have law : p=P := funext fun i ↦ by simpa [←unit] using (pi i).symm
      have gain : g=G := funext fun i ↦
        (div_eq_one_iff_eq (pos i).2.2.2.ne').mp ((fixed i).trans unit.symm)
      have move i j (ne : i≠j) : F i j=f i j := by rw [off i j ne,fixed j,←unit,mul_one]
      refine ⟨law,?_,gain⟩; funext i j; by_cases ne : i=j
      · subst j; classical
        have a := sum_erase_add (univ : Finset I) (fun j ↦ F i j) (mem_univ i)
        have b := sum_erase_add (univ : Finset I) (fun j ↦ f i j) (mem_univ i)
        have e := sum_congr (s₁:=univ.erase i) rfl
          (fun j hj ↦ move i j (Ne.symm (ne_of_mem_erase hj)))
        rw [e,(flow i).2.2.1,←law] at a; rw [(flow i).1] at b; linarith only [a,b]
      · exact (move i j ne).symm
    · rintro ⟨rfl,rfl,rfl⟩ _ _ _ _ _; rfl
  · intro n; norm_num [readout]

end MathlibExt.Probability.AlternatingEdgeWordStationaryGains
