/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.FourFiveColouring.HigherCharge
public import MathlibExt.Combinatorics.FourFiveColouring.OutsideRescue
public import MathlibExt.Combinatorics.FourFiveColouring.DoubleHit
public import MathlibExt.Combinatorics.FourFiveColouring.LinearFlags
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Deterministic interfaces between tuple weights and the actual two- and three-new
completion charges. In these lower-bound charges the owner does not activate. -/

@[expose] public section

namespace FourFiveColouring

namespace ChargeAssembly

open Finset FiniteNibble SurvivalProxy OutsideSandwich

/-- **Nonnegativity of column loads.** For nonnegative row weights $v_i$, every column load
$\sum_{i:g\in O_i}v_i$ is nonnegative.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§2, conflict systems and Theorem 2.1)][joosMubayi2024] for the application; the formulation here is
derived. -/
theorem load_nn {E ι : Type*} [DecidableEq E] (I : Finset ι) (O : ι → Finset E) (v : ι → ℝ)
    (hv : ∀ i ∈ I, 0 ≤ v i) (b : E) : 0 ≤ load I O v b :=
  sum_nonneg fun i hi => hv i (mem_filter.mp hi).1

/- Exchange the tuple and distinguished-slot sums. -/
private theorem slot_sum {E ι : Type*} [DecidableEq E] (I : Finset ι) (T : ι → Finset E)
    (H : Finset E)
    (hT : ∀ i ∈ I, T i ⊆ H) (v : ι → ℝ) (c : E → ℝ) :
    (∑ i ∈ I, v i * ∑ b ∈ T i, c b) = ∑ b ∈ H, load I T v b * c b := by
  classical
  unfold load
  simp_rw [sum_filter,sum_mul]
  rw [sum_comm (s := H) (t := I)]
  apply sum_congr rfl
  intro i hi
  have eq : H.filter (· ∈ T i) = T i := by
    ext x; simp only [mem_filter]; exact ⟨And.right,fun h => ⟨hT i hi h,h⟩⟩
  rw [mul_sum]
  simp_rw [ite_mul,zero_mul]
  rw [← sum_filter,eq]

/-- **Charging higher losses to completed companion sets.** For available slot rows with
nonnegative weights and $A\subseteq X$, total weighted higher losses are at most the sum, over
sizes three and four, of the completed companion counts inside $X$, with each owner weighted by
its slot load.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§2, conflict systems and Theorem 2.1)][joosMubayi2024] for the application; the formulation here is
derived. -/
theorem higher_le {E V ι : Type*} [DecidableEq E] (s : E → Finset V) (C : Finset (Finset E))
    (M H A X : Finset E) (hAX : A ⊆ X) (I : Finset ι) (T : ι → Finset E) (hT : ∀ i ∈ I, T i ⊆ H)
    (v : ι → ℝ) (hv : ∀ i ∈ I, 0 ≤ v i) :
    let F := fun k => ResidualProfile.family s C M H k
    (∑ i ∈ I, v i * (higher s C M H A (T i) : ℝ)) ≤ ∑ k ∈ ({3,4} : Finset ℕ),
      GroupedMoment.count H (HigherCharge.others (F k)) (load I T v) X := by
  classical
  intro F
  let c (k : ℕ) (b : E) : ℝ := (((HigherCharge.others (F k) b).filter (· ⊆ X)).card : ℝ)
  have slot (b : E) (hb : b ∈ H) (k : ℕ) (hk : k ∈ ({3,4} : Finset ℕ)) :
      (((wit s C M H b k).filter fun U => U.erase b ⊆ A).card : ℝ) ≤ c k b := by
    have n2 : k ≠ 2 := by simp only [mem_insert,mem_singleton] at hk; omega
    have mem {U : Finset E} (hu : U ∈ wit s C M H b k) : b ∈ U := by
      simp only [wit,ite_eq_right n2,mem_filter] at hu; exact hu.2
    apply Nat.cast_le.mpr (card_le_card_of_injOn (·.erase b) ?_ ?_)
    · intro U hU
      obtain ⟨hh,ha⟩ := mem_filter.mp hU
      exact mem_filter.mpr ⟨mem_image.mpr ⟨U,mem_filter.mpr
        ⟨mem_biUnion.mpr ⟨b,hb,hh⟩,mem hh⟩,rfl⟩,ha.trans hAX⟩
    · intro U hU S hS eq
      simpa only [insert_erase (mem (mem_filter.mp hU).1),insert_erase (mem (mem_filter.mp hS).1)]
        using congrArg (insert b) eq
  have row (i : ι) (hi : i ∈ I) : (higher s C M H A (T i) : ℝ) ≤
      ∑ k ∈ ({3,4} : Finset ℕ), ∑ b ∈ T i, c k b := by
    unfold higher
    push_cast
    rw [sum_comm (s := ({3,4} : Finset ℕ))]
    exact sum_le_sum fun b hb => sum_le_sum fun k hk => slot b (hT i hi hb) k hk
  calc
    _ ≤ ∑ i ∈ I, v i * (∑ k ∈ ({3,4} : Finset ℕ), ∑ b ∈ T i, c k b) :=
      sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (row i hi) (hv i hi)
    _ = _ := by
      simp_rw [mul_sum]; rw [sum_comm]
      refine sum_congr rfl fun k _ => ?_
      simpa only [GroupedMoment.count,c,mul_sum] using slot_sum I T H hT v (c k)

end ChargeAssembly

end FourFiveColouring
