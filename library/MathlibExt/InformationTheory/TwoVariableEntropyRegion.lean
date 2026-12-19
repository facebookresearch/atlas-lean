/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.Prod
import Mathlib.Topology.Order.IntermediateValue

namespace InformationTheory

open Real Finset Set

private noncomputable def ent {X : Type} [Fintype X] (p : X → ℝ) := ∑ x, negMulLog (p x)

private lemma anyEntropy (h : ℝ) (hp : 0 ≤ h) : ∃ (n : ℕ) (p : Fin n → ℝ),
    (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧ ent p = h := by
  obtain ⟨n,hn⟩ := exists_nat_gt (exp h)
  have nn : 0<(n:ℝ) := (exp_pos h).trans hn
  let : NeZero n := ⟨Nat.ne_of_gt (Nat.cast_pos.mp nn)⟩
  let p := fun (t : ℝ) (i : Fin n) => (if i=0 then 1-t else 0)+t/n
  have cont : Continuous (fun t => ent (p t)) := by
    apply continuous_finsetSum
    intro i _
    apply continuous_negMulLog.comp
    dsimp [p]
    split <;> fun_prop
  have e0 : ent (p 0)=0 := by dsimp [ent,p]; simp [apply_ite]
  have e1 : ent (p 1)=log n := by dsimp [ent,p]; simp [negMulLog_def]; field_simp
  have mem : h ∈ Set.Icc (ent (p 0)) (ent (p 1)) := by
    rw [e0,e1]
    exact ⟨hp,(le_log_iff_exp_le nn).mpr hn.le⟩
  obtain ⟨t,ht,e⟩ := intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 1) cont.continuousOn mem
  refine ⟨n,p t,fun i => add_nonneg (by split <;> first | exact sub_nonneg.mpr ht.2 | rfl)
    (div_nonneg ht.1 nn.le),?_,e⟩
  dsimp [p]; rw [sum_add_distrib]; simp; field_simp; ring

private lemma entProd {X Y : Type} [Fintype X] [Fintype Y] (p : X → ℝ) (q : Y → ℝ)
    (pn : ∑ x, p x = 1) (qn : ∑ y, q y = 1) :
    ent (fun i : X × Y => p i.1 * q i.2) = ent p + ent q := by
  dsimp only [ent]
  rw [Fintype.sum_prod_type]
  simp_rw [negMulLog_mul,sum_add_distrib,← sum_mul,← mul_sum,qn,one_mul]
  rw [← sum_mul,pn,one_mul]

/-- **Every admissible two-variable entropy triple has a finite realization.**
Given nonnegative real numbers $a,b$ and a joint entropy target $c$ satisfying
$\max(a,b)\le c\le a+b$, there is a joint probability table on two finite alphabets whose
row marginal, column marginal and joint entropies are exactly $a,b,c$ nats. Alphabet sizes
may depend on the requested real numbers; the realization is exact rather than a limit.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §1.4, (1.12), p. 17. The book states equality of the two-variable entropy
region and its Shannon cone. The explicit finite-law realization for every admissible triple of
real entropies, in nats, is proved here.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem two_variable_entropy_region (a b c : ℝ) (ha : a ≤ c) (hb : b ≤ c)
    (hc : c ≤ a + b) : ∃ (X Y : Type) (_fx : Fintype X) (_fy : Fintype Y) (p : X → Y → ℝ),
      (∀ x y, 0 ≤ p x y) ∧ (∑ x, ∑ y, p x y) = 1 ∧
      (∑ x, negMulLog (∑ y, p x y)) = a ∧ (∑ y, negMulLog (∑ x, p x y)) = b ∧
      (∑ x, ∑ y, negMulLog (p x y)) = c := by
  classical
  obtain ⟨n,r,r0,rn,re⟩ := anyEntropy (a+b-c) (by linarith)
  obtain ⟨m,s,s0,sn,se⟩ := anyEntropy (c-b) (by linarith)
  obtain ⟨k,t,t0,tn,te⟩ := anyEntropy (c-a) (by linarith)
  let P := fun (x : Fin n × Fin m) (y : Fin n × Fin k) => if x.1=y.1 then r x.1*s x.2*t y.2 else 0
  have row x : (∑ y, P x y)=r x.1*s x.2 := by
    rw [Fintype.sum_prod_type]
    simp [P,Finset.sum_ite_eq,← mul_sum,tn]
  have col y : (∑ x, P x y)=r y.1*t y.2 := by
    rw [Fintype.sum_prod_type]
    simp [P,Finset.sum_ite_eq',mul_right_comm (r _) (s _),← mul_sum,sn]
  have norm : ∑ x : Fin n × Fin m, r x.1*s x.2=1 := by
    rw [Fintype.sum_prod_type]
    simp_rw [← mul_sum,sn,mul_one,rn]
  refine ⟨_,_,inferInstance,inferInstance,P,?_,?_,?_,?_,?_⟩
  · intro x y; dsimp [P]; split <;> first | exact mul_nonneg (mul_nonneg (r0 _) (s0 _)) (t0 _) | rfl
  · simp_rw [row]; exact norm
  · simp_rw [row]; exact (entProd r s rn sn).trans (by rw [re,se]; ring)
  · simp_rw [col]; exact (entProd r t rn tn).trans (by rw [re,te]; ring)
  · have collapse x : (∑ y, negMulLog (P x y))=∑ j, negMulLog ((r x.1*s x.2)*t j) := by
      rw [Fintype.sum_prod_type]; simp [P,apply_ite]
    simp_rw [collapse]
    rw [← Fintype.sum_prod_type (f := fun z : (Fin n × Fin m) × Fin k =>
      negMulLog ((r z.1.1*s z.1.2)*t z.2))]
    change ent (fun z : (Fin n × Fin m) × Fin k => (r z.1.1*s z.1.2)*t z.2)=c
    rw [entProd _ t norm tn,entProd r s rn sn,re,se,te]; ring

end InformationTheory
