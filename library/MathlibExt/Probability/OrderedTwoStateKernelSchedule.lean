/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic

/-!
# Optimal ordering of two-state walk steps

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, transition matrices for finite walks, pp. 35–37. Vadhan describes finite walk transitions.
The heterogeneous two-state scheduling rule and its exact exchange gain are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.OrderedTwoStateKernelSchedule
variable {I : Type*}

/-- **Final occupancy under a scheduled sequence.** An instruction with equilibrium $c_i$ and
retention $r_i$ sends occupancy $x$ to $r_ix+(1-r_i)c_i$. The interpretation as a non-oscillating
two-state chain assumes that the retention, the equilibrium and the input lie in the unit interval.
Other two-state chains can have negative retention: deterministic switching sends $x$ to $1-x$ and
has retention $-1$. The first listed instruction is applied first.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, transition matrices for finite walks, pp. 35–37. Vadhan studies finite walk transitions.
The heterogeneous two-state schedule is specified here. -/
def run (r c : I → ℝ) : List I → ℝ → ℝ
  | [],x => x
  | i::s,x => run r c s (r i*x+(1-r i)*c i)

/-- **Sorting equilibria maximizes final occupancy.** If all retentions are in the
unit interval, a nondecreasing order of the target occupancies maximizes the final value
among all permutations, for every initial value simultaneously. For two adjacent steps
the gain from putting the larger target second is its target gap times both refresh
fractions and the product of all later retentions. This includes ties, identity steps
and complete refreshes. The ordering result is algebraic for real targets and inputs.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, transition matrices for finite walks, pp. 35–37. Vadhan uses powers of a fixed walk
transition matrix. The optimal order of distinct non-oscillating two-state transitions is proved
here. -/
theorem schedule (r c : I → ℝ) (hr : ∀ i, r i ∈ Set.Icc (0 : ℝ) 1) :
    (∀ i j s x,run r c (i::j::s) x-run r c (j::i::s) x=
      (s.map r).prod*(1-r i)*(1-r j)*(c j-c i)) ∧
      ∀ a b : List I,a.Perm b → b.Pairwise (fun i j ↦ c i≤c j) → ∀ x,run r c a x≤run r c b x := by
  let step := fun i x ↦ r i*x+(1-r i)*c i
  have aff (s : List I) x y : run r c s x-run r c s y=(s.map r).prod*(x-y) := by
    induction s generalizing x y with
    | nil => simp [run]
    | cons i s ih => simp only [run,List.map_cons,List.prod_cons,ih]; ring
  have swap i j s x : run r c (i::j::s) x-run r c (j::i::s) x=
      (s.map r).prod*(1-r i)*(1-r j)*(c j-c i) := by simp only [run,aff]; ring
  have prodNon (s : List I) : 0≤(s.map r).prod := by
    induction s with | nil => simp | cons i s ih => simpa using mul_nonneg (hr i).1 ih
  have front (i : I) (a b : List I) (h : ∀ j ∈ a,c i≤c j) x :
      run r c (a++i::b) x≤run r c (i::(a++b)) x := by
    induction a generalizing x with
    | nil => rfl
    | cons j a ih =>
      have recu := ih (fun k hk ↦ h k (List.mem_cons_of_mem _ hk)) (step j x)
      have plus : 0≤( (a++b).map r).prod*(1-r i)*(1-r j)*(c j-c i) := by
        exact mul_nonneg (mul_nonneg (mul_nonneg (prodNon _) (sub_nonneg.mpr (hr i).2))
          (sub_nonneg.mpr (hr j).2)) (sub_nonneg.mpr (h j List.mem_cons_self))
      have ex := swap i j (a++b) x; apply recu.trans
      change run r c (j::i::(a++b)) x≤run r c (i::j::(a++b)) x; linarith
  refine ⟨swap,?_⟩; intro a b perm sorted
  induction b generalizing a with
  | nil => have z := perm.eq_nil; subst a; simp
  | cons i b ih =>
    have mem := perm.symm.subset List.mem_cons_self
    obtain ⟨l,t,rfl⟩ := List.append_of_mem mem
    have pp : (l++t).Perm b := (List.perm_cons _).mp (List.perm_middle.symm.trans perm)
    have hd := List.pairwise_cons.mp sorted
    intro x; exact (front i l t (fun j hj ↦ hd.1 j (pp.subset (List.mem_append_left _ hj))) x).trans
      (ih _ pp hd.2 (step i x))

end MathlibExt.Probability.OrderedTwoStateKernelSchedule
