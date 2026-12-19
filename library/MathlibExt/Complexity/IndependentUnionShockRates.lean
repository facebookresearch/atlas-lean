/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic

@[expose] public section
namespace BooleanCube
open Finset Real
open scoped BigOperators

/-- **Log containment probabilities recover all independent union-shock rates.**
For a natural number $n$, write $[n]$ for the set of its $n$ coordinates. Let $h$ assign a
positive real number to every subset of $[n]$, with $h([n])=1$. There is a real table $r$ on
the subsets of $[n]$ such that $\sum_{T\subseteq S}r(T)=\log h(S)-\log h(\varnothing)$ for
every $S\subseteq[n]$.
It vanishes at the empty label. It is nonnegative exactly when the containment table can
be obtained by activating each nonempty label $T$ independently with probability
$1-\exp(-r(T))$ and taking the union. The rates in any such representation are unique.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 1.9(b), p. 36, asks for uniqueness of the multilinear
representation
of a bit table. The separate log-containment inversion that recognizes unions of independent
subset shocks and identifies each activation probability is proved here. -/
theorem independent_union_shock_rates {n : ℕ} (h : Finset (Fin n) → ℝ)
    (positive : ∀ S, 0 < h S) (unit : h univ = 1) :
    let containment := fun (r : (Finset (Fin n)) → ℝ) S =>
      ∑ A : Finset (Finset (Fin n)),if ∀ T∈A,T⊆S then
        (∏ T : (Finset (Fin n)),if T∈A then 1-exp (-r T) else exp (-r T)) else 0
    let fits := fun r : (Finset (Fin n)) → ℝ => r ∅=0 ∧ (∀ T,0≤r T) ∧ ∀ S,containment r S=h S
    ∃ r : (Finset (Fin n)) → ℝ,(∀ S,(∑ T∈S.powerset,r T)=log (h S)-log (h ∅)) ∧ r ∅=0 ∧
      (∀ S,r S=log (h S)-log (h ∅)-∑ T∈S.powerset.erase S,r T) ∧
      (∀ q,fits q ↔ q=r ∧ ∀ T,0≤r T) := by
  classical
  intro containment fits
  let Z : ((Finset (Fin n)) → ℝ) →ₗ[ℝ] ((Finset (Fin n)) → ℝ) := {
    toFun := fun r S => ∑ T∈S.powerset,r T
    map_add' := fun u v => by funext S; simp [sum_add_distrib]
    map_smul' := fun a u => by funext S; simp [mul_sum] }
  have inj : Function.Injective Z := by
    intro u v e; funext S; apply Finset.strongInductionOn (p := fun T => u T=v T) S
    intro T ih; have eq := congrFun e T; change (∑ U∈T.powerset,u U)=(∑ U∈T.powerset,v U) at eq
    have proper := sum_congr (s₁ := T.powerset.erase T) rfl (fun U mem => ih U
      (ssubset_of_subset_of_ne (mem_powerset.mp (mem_of_mem_erase mem)) (ne_of_mem_erase mem)))
    rw [←sum_erase_add _ _ (mem_powerset_self T),
      ←sum_erase_add _ _ (mem_powerset_self T),proper] at eq
    linarith only [eq]
  obtain ⟨r,inv⟩ := (LinearMap.injective_iff_surjective (f := Z)).mp inj
    (fun S => log (h S)-log (h ∅))
  have atS S : (∑ T∈S.powerset,r T)=log (h S)-log (h ∅) := congrFun inv S
  have e0 : r ∅=0 := by simpa using atS ∅
  have form (q : (Finset (Fin n)) → ℝ) S : containment q S=exp ((Z q) S-∑ T,q T) := by
    let d := fun T : (Finset (Fin n)) => exp (-q T)
    let a := fun T : (Finset (Fin n)) => if T⊆S then 1-d T else 0
    have term (A : Finset (Finset (Fin n))) : (if ∀ T∈A,T⊆S then
        (∏ T : (Finset (Fin n)),if T∈A then 1-d T else d T) else 0)=(∏ T∈A,a T)*(∏ T∈Aᶜ,d T) := by
      by_cases yes : ∀ T∈A,T⊆S
      · rw [ite_eq_left yes,←prod_mul_prod_compl A]; congr 1
        · apply prod_congr rfl; intro T ht; simp [ht,a,yes T ht]
        · apply prod_congr rfl; intro T ht; simp [mem_compl.mp ht]
      · rw [ite_eq_right yes]; obtain ⟨T,ht⟩ := not_forall.mp yes
        have mem : T∈A := by by_contra out; exact ht (fun hm => (out hm).elim)
        have no : ¬T⊆S := fun ok => ht (fun _ => ok)
        rw [prod_eq_zero mem (by simp [a,no]),zero_mul]
    dsimp only [containment]
    change (∑ A : Finset (Finset (Fin n)),if ∀ T∈A,T⊆S then
      (∏ T,if T∈A then 1-d T else d T) else 0)=_
    simp_rw [term]
    rw [←Fintype.prod_add]
    have bit T : a T+d T=exp ((if T⊆S then q T else 0)-q T) := by
      by_cases ok : T⊆S <;> simp [a,d,ok]
    simp_rw [bit,←exp_sum,sum_sub_distrib]; congr 2; rw [←sum_filter]; congr 1; ext; simp
  refine ⟨r,atS,e0,?_,?_⟩
  · intro S; have eq := atS S; rw [←sum_erase_add _ _ (mem_powerset_self S)] at eq; linarith
  · intro q; constructor
    · rintro ⟨empty,nn,obs⟩; have logeq S : log (h S)=(Z q) S-∑ T,q T := by rw [←obs,form,log_exp]
      have q0 : (Z q) ∅=0 := by simp [Z,empty]
      have same : q=r := inj (funext fun S => by rw [inv]; dsimp only; rw [logeq,logeq,q0]; ring)
      exact ⟨same,same ▸ nn⟩
    · rintro ⟨rfl,nn⟩; refine ⟨e0,nn,?_⟩; intro S; rw [form]
      have all : (∑ T,q T)= -log (h ∅) := by simpa [unit] using atS univ
      rw [all,inv]; dsimp only; rw [sub_neg_eq_add,sub_add_cancel,exp_log (positive _)]

end BooleanCube
