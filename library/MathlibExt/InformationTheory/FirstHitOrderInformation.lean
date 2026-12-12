/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.List.Perm.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

namespace InformationTheory

private noncomputable def firstInfo {I : Type*} (p u : I → ℝ) : List I → ℝ
  | [] => 0
  | i::l => (u i)^2/(p i*(1-p i))+(1-p i)*firstInfo p u l

private theorem front {I : Type*} (p u : I → ℝ) (hp : ∀ i, p i ∈ Set.Ioo 0 1)
    (key : I → ℝ) (score : ∀ i, (u i) ^ 2 / (p i * (1 - p i)) = p i * key i) (i : I)
    (xs ys : List I) (bound : ∀ j ∈ xs, key j ≤ key i) :
    firstInfo p u (xs++i::ys)≤firstInfo p u (i::(xs++ys)) := by
  induction xs with
  | nil => rfl
  | cons j l ih =>
    have tail := ih fun a ha => bound a (List.mem_cons_of_mem _ ha)
    have h := bound j List.mem_cons_self
    change _+(1-p j)*firstInfo p u (l++i::ys)≤_
    apply le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left tail (sub_nonneg.mpr (hp j).2.le)))
    simp only [List.cons_append,firstInfo,score]
    nlinarith only [mul_nonneg (mul_pos (hp i).1 (hp j).1).le (sub_nonneg.mpr h)]

/-- **Ordering first-hit probes to maximize directional information.**
Independent binary probes have success probabilities $0<p_i<1$ and local derivatives $u_i$.
Only the first success, or the absence of one, is recorded. The information recursion
adds the current Bernoulli information and discounts the remaining information by its
failure probability. Among all permutations, a descending order of
$u_i^2/(p_i^2(1-p_i))$ maximizes it. The exact improvement from swapping the
first two probes, or conditionally on reaching an adjacent pair, is the difference in these keys
times the two success probabilities, independent of the suffix. For a later pair, multiply it by
the probability that all earlier probes failed.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise I.46, pp. 184–185 (loss of Fisher information under observation).
Proved here: the first-hit ordering criterion and adjacent-swap price.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem first_hit_order_information {I : Type*} (p u : I → ℝ) (hp : ∀ i, p i ∈ Set.Ioo 0 1) :
    let K := fun i => (u i)^2/((p i)^2*(1-p i))
    let F := fun l : List I => l.foldr (fun i z => (u i)^2/(p i*(1-p i))+(1-p i)*z) 0
    (∀ i (n : ℕ) (a v : Fin n → ℝ), (∀ j,0<a j) → (∑ j,a j)=1 → (∑ j,v j)=0 →
      (u i)^2/p i+(∑ j,((1-p i)*v j-u i*a j)^2/((1-p i)*a j))=
        (u i)^2/(p i*(1-p i))+(1-p i)*(∑ j,(v j)^2/a j)) ∧
    (∀ i j t,F (i::j::t)-F (j::i::t)=p i*p j*(K i-K j)) ∧
      ∀ l : List I,l.Pairwise (fun i j => K j≤K i) →
        IsGreatest {z | ∃ m : List I,m.Perm l ∧ F m=z} (F l) := by
  intro K F
  classical
  constructor
  · intro i n a v ap mass zero
    have b := sub_pos.mpr (hp i).2
    have pt j : ((1-p i)*v j-u i*a j)^2/((1-p i)*a j)=
        (1-p i)*((v j)^2/a j)-2*u i*v j+((u i)^2/(1-p i))*a j := by
      field_simp [b.ne',(ap j).ne']; ring
    simp_rw [pt,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,mass,zero]
    field_simp [b.ne',(hp i).1.ne']; ring
  have score i : (u i)^2/(p i*(1-p i))=p i*K i := by
    dsimp only [K]; field_simp [(hp i).1.ne',(sub_pos.mpr (hp i).2).ne']
  have same l : F l=firstInfo p u l := by
    induction l with
    | nil => rfl
    | cons i l ih => change _+(1-p i)*F l=_; rw [ih]; rfl
  constructor
  · intro i j t; dsimp only [F,List.foldr]; rw [score,score]; ring
  · intro l sorted; refine ⟨⟨l,List.Perm.refl _,rfl⟩,?_⟩; rintro _ ⟨m,perm,rfl⟩
    simp_rw [same]; induction l generalizing m with
    | nil => have nil := List.Perm.eq_nil perm; simp [nil]
    | cons i l ih =>
      have mem := perm.mem_iff.mpr (List.mem_cons_self (a:=i) (l:=l))
      obtain ⟨xs,ys,eq⟩ := List.append_of_mem mem; subst m
      have rest : (xs++ys).Perm l := (List.perm_middle.symm.trans perm).cons_inv
      have ss := List.pairwise_cons.mp sorted
      have root := front p u hp K score i xs ys fun j hj =>
        ss.1 j (rest.mem_iff.mp (List.mem_append_left _ hj))
      apply root.trans; dsimp only [firstInfo]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (ih ss.2 _ rest)
        (sub_nonneg.mpr (hp i).2.le))

end InformationTheory
