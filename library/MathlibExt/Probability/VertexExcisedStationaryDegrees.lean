/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-!
# Stationary degree observations after excising one vertex

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, undirected walk matrices and degrees, pp. 35–37. Vadhan weights transitions by outgoing
degree. The inverse using deleted networks with unknown normalizations is proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.VertexExcisedStationaryDegrees
open Finset
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- **Degree law after deleting a vertex from a normalized undirected loopless network,
assuming positive surviving volume.** The oriented conductances sum to one. Deleting $i$
removes its degree twice from the total; a surviving vertex $j$ loses its edge to $i$. The
removed vertex receives zero mass.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, undirected walk matrices and degrees, pp. 35–37. Vadhan normalizes edge multiplicities by
degree. The deletion experiment uses stationary degree weights of the surviving undirected
network. -/
noncomputable def deleted (W : I → I → ℝ) (i j : I) :=
  if i=j then 0 else ((∑ k,W j k)-W i j)/(1-2*(∑ k,W i k))

/-- **Stationary deletion rows identify normalized conductances from one informative anchor.**
For a finite loopless symmetric network with at least three vertices assume total oriented
weight one and positive remaining volume after every deletion. In the observed deletion rows
assume no row away from the anchor gives the anchor exactly half the surviving degree. Then
row contrasts identify every remaining volume and hence the full normalized conductance
table. In a triangle positive unequal edge weights can give exactly the same deletion rows.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, undirected walk matrices and degrees, pp. 35–37. Vadhan uses degrees to define the
undirected walk. The deletion normalization and its inverse are proved here. -/
theorem identify (W : I → I → ℝ) (o : I) (size : 3 ≤ Fintype.card I)
    (sym : ∀ i j, W i j = W j i) (diag : ∀ i, W i i = 0) (norm : (∑ i, ∑ j, W i j) = 1)
    (alive : ∀ i, 0 < 1 - 2 * (∑ j, W i j))
    (inform : ∀ i, i ≠ o → deleted W i o ≠ 1 / 2) :
    let D := deleted W; let d := fun i ↦ ∑ j,W i j; let v := fun i ↦ 1-2*d i
    let r := fun i ↦ if i=o then 1 else (1-2*D o i)/(1-2*D i o)
    let V := fun i ↦ ((Fintype.card I:ℝ)-2)*r i/(∑ j,r j)
    (∀ i,(∑ j,D i j)=1) ∧ V=v ∧
      (∀ i j,W i j=if i=j then 0 else (1-V j)/2-V i*D i j) ∧
      (∀ a b c : ℝ,0 < a → 0 < b → 0 < c → a+b+c=1/2 →
        let K : Fin 3 → Fin 3 → ℝ := ![![0,a,b],![a,0,c],![b,c,0]]
        ∀ i j,deleted K i j=if i=j then 0 else 1/2) := by
  classical
  intro D d v r V
  have vp i : 0 < v i := alive i
  have relation i j (ij : i≠j) : v i*D i j=d j-W i j := by
    change v i*((if i=j then 0 else (d j-W i j)/v i))=_
    rw [ite_eq_right ij]; field_simp [(vp i).ne']
  have ratio i : r i=v i/v o := by
    by_cases io : i=o
    · subst i; simp [r,div_self (vp o).ne']
    · have a := relation o i (Ne.symm io); have b := relation i o io; rw [sym i o] at b
      have nz : 1-2*D i o≠0 := by intro z; apply inform i io; linarith
      dsimp only [r]; rw [ite_eq_right io]; apply (div_eq_div_iff nz (vp o).ne').mpr
      dsimp only [v] at *; linear_combination -2*a+2*b
  have vs : (∑ i,v i)=(Fintype.card I:ℝ)-2 := by
    dsimp [v,d]; rw [sum_sub_distrib,← mul_sum,norm]; simp
  have total : (∑ i,r i)=((Fintype.card I:ℝ)-2)/v o := by simp_rw [ratio,← sum_div,vs]
  have card : (Fintype.card I:ℝ)-2≠0 := by
    have h : (3:ℝ) ≤ Fintype.card I := by exact_mod_cast size
    linarith
  have recov : V=v := by funext i; dsimp only [V]; rw [ratio,total]; field_simp [card,(vp o).ne']
  refine ⟨?_,recov,?_,?_⟩
  · intro i; have h j : v i*D i j=d j-W i j-(if j=i then d i else 0) := by
      by_cases eq : j=i
      · subst j; simp [D,deleted,diag]
      · rw [relation i j (Ne.symm eq),ite_eq_right eq,sub_zero]
    have s := sum_congr (s₁ := univ) rfl (fun j _ ↦ h j)
    simp only [← mul_sum,sum_sub_distrib,sum_ite_eq',mem_univ,ite_true] at s
    change v i*(∑ j,D i j)=(∑ j,d j)-d i-d i at s; rw [show (∑ j,d j)=1 from norm] at s
    apply mul_left_cancel₀ (vp i).ne'; rw [mul_one]; dsimp only [v] at s ⊢; linarith only [s]
  · intro i j; rw [recov]; by_cases eq : i=j
    · subst j; simp [diag]
    · rw [ite_eq_right eq,relation i j eq]; dsimp [v]; ring
  · intro a b c pa pb pc sum K i j; fin_cases i <;> fin_cases j <;>
      norm_num [deleted,K,Fin.sum_univ_three] <;> apply (div_eq_iff (by linarith)).mpr <;> linarith

end MathlibExt.Probability.VertexExcisedStationaryDegrees
