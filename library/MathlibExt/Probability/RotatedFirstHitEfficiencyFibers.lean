/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Rotated first-hit scans with private site efficiencies

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, independent trials, pp. 24–25; §2.3.3, first witnesses, pp. 29–30. Vadhan uses independent
trials and assigns an accepted input to its earliest witness. The cyclic first-hit recording
experiment and its exact ambiguities are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.RotatedFirstHitEfficiencyFibers
open Finset
variable {n : ℕ}

/-- **One-lap first-hit weight in a cyclic scan.** For each fixed start, site outcomes
within a lap are independent, with no-hit probabilities $q_i$. Stop at the first actual
hit and give it readout weight $e_i$, a gain not bounded by one. Multiply its recorded-hit
weight by the survival factors strictly before it in the scan starting at $k$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, independent trials, pp. 24–25; §2.3.3, first witnesses, pp. 29–30. Vadhan uses earliest
witnesses and independent sampling. The cyclic scan with private readout weights is defined here.
-/
noncomputable def hit (q e : Fin n → ℝ) (k i : Fin n) := e i*(1-q i)*
  ∏ j ∈ univ.filter (fun j ↦ if k ≤ i then k ≤ j ∧ j < i else k ≤ j ∨ j < i),q j

private noncomputable def pref (q : Fin n → ℝ) (i : Fin n) := ∏ j ∈ univ.filter (· < i),q j

private theorem factor (q e : Fin n → ℝ) (k i : Fin n) :
    hit q e k i*pref q k=(e i*(1-q i)*pref q i)*(if i<k then ∏ j,q j else 1) := by
  classical
  let S := fun t : Fin n ↦ univ.filter (· < t)
  let R := univ.filter (fun j ↦ if k ≤ i then k ≤ j ∧ j < i else k ≤ j ∨ j < i)
  change (e i*(1-q i)*(∏ j ∈ R,q j))*(∏ j ∈ S k,q j)=_
  by_cases h : i < k
  · rw [ite_eq_left h]; let T := univ\S k
    have dis : Disjoint T (S i) := Finset.disjoint_left.mpr fun j hj hi ↦ by
      simp [T,S] at hj hi; omega
    have union : R=T∪S i := by ext j; simp [R,T,S,not_le.mpr h]
    have full := prod_sdiff (s₂ := (univ : Finset (Fin n))) (f := q) (subset_univ (S k))
    rw [union,prod_union dis]; change _=_*(∏ j,q j); rw [← full]; dsimp only [pref,T,S]; ring
  · rw [ite_eq_right h,mul_one]; have sub : S k ⊆ S i := by
      intro j hj; simp [S] at hj ⊢; omega
    have setEq : R=S i\S k := by ext j; simp [R,S,le_of_not_gt h]; omega
    have part := prod_sdiff (f := q) sub
    rw [setEq,mul_assoc,part]; rfl

/-- **All rotated readings identify one survival product and one scaled weight vector.**
Use at least two sites and strictly interior survival probabilities with positive recording
weights. Compare a second such model, permitting any positive scaling of each observed row.
Agreement of all the rows up to scaling is equivalent to equality of the full-lap survival
products and proportionality of the unwrapped first-hit vectors at start zero. For every
choice of interior comparison hazards with that product, division by its positive prefix
survival and own hit probability gives an efficiency realizing any positive first-row scale.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, independent trials, pp. 24–25; §2.3.3, first witnesses, pp. 29–30. Vadhan studies
independent trials and earliest witnesses. The rotation invariant, converse and efficiency
reconstruction are proved here. -/
theorem fibers (n : ℕ) (q e u f : Fin (n + 2) → ℝ) (hq : ∀ i, 0 < q i ∧ q i < 1)
    (hu : ∀ i, 0 < u i ∧ u i < 1) (he : ∀ i, 0 < e i) :
    let same := fun v ↦ ∀ k,∃ s : ℝ,0 < s ∧ ∀ i,hit u v k i=s*hit q e k i
    let base := fun i ↦ hit q e 0 i
    (same f ↔ (∏ i,u i)=(∏ i,q i) ∧ ∃ s : ℝ,0 < s ∧ ∀ i,hit u f 0 i=s*base i) ∧
      ((∏ i,u i)=(∏ i,q i) → ∀ s : ℝ,0 < s → ∃ v : Fin (n + 2) → ℝ,
        (∀ i, 0 < v i) ∧ (∀ i,hit u v 0 i=s*base i) ∧ same v) := by
  intro same base
  have zero (r v : Fin (n + 2) → ℝ) i : hit r v 0 i=v i*(1-r i)*pref r i := by
    simp [hit,pref]
  have pos (r : Fin (n + 2) → ℝ) (pr : ∀ i, 0 < r i) k : 0 < pref r k := prod_pos fun i _ ↦ pr i
  have pb i : 0 < base i := by
    dsimp [base]; rw [zero]; exact mul_pos (mul_pos (he i) (sub_pos.mpr (hq i).2))
      (pos q (fun j ↦ (hq j).1) i)
  have form (r v : Fin (n + 2) → ℝ) k i : hit r v k i*pref r k=
      hit r v 0 i*(if i<k then ∏ j,r j else 1) := by rw [zero]; exact factor ..
  have iffFit v : same v ↔ (∏ i,u i)=(∏ i,q i) ∧ ∃ s : ℝ,0 < s ∧ ∀ i,hit u v 0 i=s*base i := by
    constructor
    · intro all; obtain ⟨s,ps,z⟩ := all 0; obtain ⟨t,_,o⟩ := all 1
      refine ⟨?_,s,ps,z⟩
      have eqn' i : t*hit q e 1 i*pref u 1=s*base i*(if i<1 then ∏ j,u j else 1) := by
        rw [← o,form,z]
      have h₁ := eqn' 1; have h₀ := eqn' 0; have g₁ := form q e 1 1; have g₀ := form q e 1 0
      have lt : (0 : Fin (n + 2)) < 1 := Fin.zero_lt_one
      simp only [lt,lt_irrefl,ite_false,ite_true,mul_one] at h₁ h₀ g₁ g₀
      change hit q e 1 1*pref q 1=base 1 at g₁
      change hit q e 1 0*pref q 1=base 0*(∏ j,q j) at g₀
      have sc : t*pref u 1=s*pref q 1 := by
        apply mul_left_cancel₀ (show hit q e 1 1≠0 by
          intro h; rw [h,zero_mul] at g₁; linarith [pb 1])
        linear_combination h₁-s*g₁
      apply mul_left_cancel₀ (mul_pos ps (pb 0)).ne'
      linear_combination -h₀+s*g₀+hit q e 1 0*sc
    · rintro ⟨prod,s,ps,z⟩ k; let a := s*pref q k/pref u k
      have den := pos u (fun i ↦ (hu i).1) k
      refine ⟨a,div_pos (mul_pos ps (pos q (fun i ↦ (hq i).1) k)) den,?_⟩
      intro i; apply mul_right_cancel₀ den.ne'; rw [form,z,prod]; dsimp only [a,base]
      rw [div_mul_eq_mul_div,div_mul_cancel₀ _ den.ne']; linear_combination -s*(form q e k i)
  refine ⟨iffFit f,?_⟩; intro prod s ps
  let v := fun i ↦ s*base i/((1-u i)*pref u i)
  have den i := mul_pos (sub_pos.mpr (hu i).2) (pos u (fun j ↦ (hu j).1) i)
  have z i : hit u v 0 i=s*base i := by rw [zero,mul_assoc]; exact div_mul_cancel₀ _ (den i).ne'
  exact ⟨v,fun i ↦ div_pos (mul_pos ps (pb i)) (den i),z,(iffFit v).mpr ⟨prod,s,ps,z⟩⟩

end MathlibExt.Probability.RotatedFirstHitEfficiencyFibers
