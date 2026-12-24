/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Unseen cell bounds from paired membership reports

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.3, counting a union by incidences, pp. 29–30. Vadhan counts a union by its witnessed members.
The two-list sensitivity model for unwitnessed members and its exact integer bounds are proved
here.
-/

@[expose] public section
namespace MathlibExt.Probability.DualListUnseenCountRange
open Finset
variable {I : Type*} [Fintype I]

/-- **Compatible unobserved cell.** Let $a$ count members on both lists, $b,c$
those on just the first or second list, and $z$ those on neither. Bounds $l/d,u/d$ on
the cross-product odds give the two integer inequalities below. This is a count model,
not an assumption that inclusion in the two lists is independent.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.3, counting a union by incidences, pp. 29–30. Vadhan discusses counting members of a union
through their incidences. The restrictions on unlisted members are specified here. -/
def compatible (a b c l u d z : ℕ) := l*(b*c)≤d*a*z ∧ d*a*z≤u*(b*c)

omit [Fintype I] in
private theorem spread (S : Finset I) (c : I → ℕ) (n : ℕ) (room : n ≤ ∑ i ∈ S, c i) :
    ∃ f : I → ℕ,(∀ i ∈ S,f i≤c i) ∧ (∑ i ∈ S,f i)=n := by
  classical
  induction S using Finset.induction_on generalizing n with
  | empty => simp_all
  | @insert i S absent ih =>
    rw [sum_insert absent] at room; let k := min n (c i)
    obtain ⟨f,bd,sum⟩ := ih (n-k) (by dsimp [k]; omega)
    let g := fun j ↦ if j=i then k else f j
    refine ⟨g,?_,?_⟩
    · intro j hj; rcases mem_insert.mp hj with rfl|h; · simp [g,k]
      simp [g,ne_of_mem_of_not_mem h absent,bd j h]
    · rw [sum_insert absent]; have rest : (∑ j ∈ S,g j)=n-k := by
        rw [← sum]; exact sum_congr rfl (fun j hj ↦ ite_eq_right (ne_of_mem_of_not_mem hj absent))
      rw [rest]; simp [g,k]

/-- **Exact integer range for the stratified unseen total.** In each stratum both-list
counts and odds denominators are positive. The lower admissible unseen count is the
ceiling of $lbc/(da)$ and the upper is the floor of $ubc/(da)$. The whole transcript is
compatible with unseen total $n$ exactly when each individual rounded interval is
nonempty and $n$ lies between the two sums of endpoints. Every such integer is realized,
not just the two extrema. When the exclusive counts are positive the cross-product
bounds are ordinary odds bounds; the displayed inequalities also allow zero counts.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.3, counting a union by incidences, pp. 29–30. Vadhan counts a union with multiple membership
witnesses. The unseen-cell sensitivity bounds and integrality criterion for two stratified lists
are proved here. -/
theorem rangeTotal (a b c l u d : I → ℕ) (pa : ∀ i, 0 < a i) (pd : ∀ i, 0 < d i) :
    let D := fun i ↦ d i*a i
    let L := fun i ↦ (l i*(b i*c i)+D i-1)/D i
    let U := fun i ↦ (u i*(b i*c i))/D i
    (∀ i z,compatible (a i) (b i) (c i) (l i) (u i) (d i) z ↔ L i≤z ∧ z≤U i) ∧
      ∀ n,(∃ z : I → ℕ,(∀ i,compatible (a i) (b i) (c i) (l i) (u i) (d i) (z i)) ∧ (∑ i,z i)=n) ↔
        (∀ i,L i≤U i) ∧ (∑ i,L i)≤n ∧ n≤∑ i,U i := by
  intro D L U
  have pos i : 0<D i := Nat.mul_pos (pd i) (pa i)
  have one i z : compatible (a i) (b i) (c i) (l i) (u i) (d i) z ↔ L i≤z ∧ z≤U i := by
    dsimp only [compatible,L,U]; rw [Nat.le_div_iff_mul_le (pos i)]
    have ceil (v : ℕ) : (v+D i-1)/D i≤z ↔ v≤D i*z := by
      rw [← Nat.lt_succ_iff,Nat.div_lt_iff_lt_mul (pos i),Nat.succ_mul,Nat.mul_comm z (D i)]
      have hd := pos i; omega
    rw [ceil,Nat.mul_comm z (D i)]
  refine ⟨one,?_⟩; intro n; constructor
  · rintro ⟨z,h,rfl⟩; have bound i := (one i _).mp (h i)
    exact ⟨fun i ↦ (bound i).1.trans (bound i).2,sum_le_sum (fun i _ ↦ (bound i).1),
      sum_le_sum (fun i _ ↦ (bound i).2)⟩
  · rintro ⟨sorted,low,high⟩
    have cap : (∑ i,(U i-L i))+(∑ i,L i)=∑ i,U i := by
      rw [← sum_add_distrib]; exact sum_congr rfl (fun i _ ↦ Nat.sub_add_cancel (sorted i))
    obtain ⟨z,bd,sum⟩ := spread univ (fun i ↦ U i-L i) (n-∑ i,L i) (by omega)
    refine ⟨fun i ↦ L i+z i,fun i ↦ (one i _).mpr ⟨Nat.le_add_right _ _,?_⟩,?_⟩
    · change L i+z i≤U i; have h := bd i (mem_univ _); have so := sorted i; omega
    · simp only [sum_add_distrib,sum]; omega

end MathlibExt.Probability.DualListUnseenCountRange
