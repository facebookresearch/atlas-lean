/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic

namespace InformationTheory
open Finset

/-- **Exact categorical simulation from one proposal and an independent fallback.**
Draw from $p$, accept symbol $i$ with probability $a_i$, and use an independent draw from
$r$ on rejection. To produce a specified law $q$, the total fallback probability $c$ must
lie between $\max(0,\max_i(q_i-p_i)/r_i)$ and $\min(1,\min_i q_i/r_i)$, inclusive.
Every point of this interval is attainable. At any feasible $c$ the acceptance rule is
unique, namely $a_i=(q_i-cr_i)/p_i$. Thus the lower endpoint is the exact minimum fallback
cost whenever simulation is possible. The proposal and fallback have full support.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §2.4, pp. 29–31 (randomized channels).
Proved here: the feasible fallback interval and the exact-simulation rule.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem proposal_fallback_feasibility {I : Type*} [Fintype I] [Nonempty I]
    (p r q : I → ℝ) (hp : ∀ i, 0 < p i) (hr : ∀ i, 0 < r i)
    (pm : ∑ i, p i = 1) (rm : ∑ i, r i = 1) (qm : ∑ i, q i = 1) :
    let lo := max 0 (univ.sup' univ_nonempty fun i => (q i-p i)/r i)
    let hi := min 1 (univ.inf' univ_nonempty fun i => q i/r i)
    let fall := fun a : I → ℝ => ∑ i,p i*(1-a i)
    let rule := fun (c : ℝ) (a : I → ℝ) => (∀ i,a i ∈ Set.Icc 0 1) ∧ fall a=c ∧
      ∀ i,p i*a i+fall a*r i=q i
    (∀ c, (∃ a, rule c a) ↔ c ∈ Set.Icc lo hi) ∧
      (∀ c a, rule c a → ∀ i,a i=(q i-c*r i)/p i) ∧
      (lo≤hi → IsLeast {c | ∃ a, rule c a} lo) := by
  intro lo hi fall rule
  have identify c a (h : rule c a) i : a i=(q i-c*r i)/p i := by
    apply (eq_div_iff (hp i).ne').mpr; have z := h.2.2 i; rw [h.2.1] at z; linarith only [z]
  have feasible c : (∃ a,rule c a) ↔ c ∈ Set.Icc lo hi := by
    constructor
    · rintro ⟨a,h⟩; have mass : fall a=1-∑ i,p i*a i := by
        dsimp only [fall]; simp_rw [mul_sub,mul_one,sum_sub_distrib,pm]
      have cpos : 0≤c :=
        h.2.1 ▸ sum_nonneg fun i _ => mul_nonneg (hp i).le (sub_nonneg.mpr (h.1 i).2)
      have cle : c≤1 := by have nn := sum_nonneg (s:=univ) fun i _ => mul_nonneg (hp i).le (h.1 i).1
                           linarith only [mass,h.2.1,nn]
      refine ⟨max_le cpos (sup'_le _ _ ?_),le_min cle (le_inf' _ _ ?_)⟩ <;> intro i _
      · apply (div_le_iff₀ (hr i)).mpr; have z := h.2.2 i; rw [h.2.1] at z
        linarith only [z,mul_le_mul_of_nonneg_left (h.1 i).2 (hp i).le]
      · apply (le_div_iff₀ (hr i)).mpr; have z := h.2.2 i; rw [h.2.1] at z
        linarith only [z,mul_nonneg (hp i).le (h.1 i).1]
    · intro h; let a := fun i => (q i-c*r i)/p i
      have low i : (q i-p i)/r i ≤ c := (le_sup' (fun j => (q j-p j)/r j) (mem_univ i)).trans
        ((le_max_right _ _).trans h.1)
      have high i : c ≤ q i/r i := h.2.trans ((min_le_right _ _).trans
        (inf'_le (fun j => q j/r j) (mem_univ i)))
      have val i : p i*a i=q i-c*r i := by dsimp [a]; field_simp [(hp i).ne']
      have total : fall a=c := by
        dsimp only [fall]; simp_rw [mul_sub,mul_one,val,sum_sub_distrib,←mul_sum,pm,qm,rm]; ring
      refine ⟨a,⟨fun i => ⟨div_nonneg (sub_nonneg.mpr ((le_div_iff₀ (hr i)).mp (high i))) (hp i).le,
        (div_le_one (hp i)).mpr (by linarith only [(div_le_iff₀ (hr i)).mp (low i)])⟩,total,?_⟩⟩
      intro i; rw [total,val]; ring
  exact ⟨feasible,identify,fun h => ⟨(feasible lo).mpr ⟨le_rfl,h⟩,
    fun _ mem => ((feasible _).mp mem).1⟩⟩

end InformationTheory
