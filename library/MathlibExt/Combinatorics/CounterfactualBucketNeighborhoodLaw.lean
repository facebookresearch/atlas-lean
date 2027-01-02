/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.Enumerative.InclusionExclusion
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Recovering tagged collision neighborhoods from schedule probes

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, dictionary writes and collisions, pp. 66–67. Vadhan discusses dictionary writes and their
collisions. The counterfactual last-write protocol, inverse and limits of tagged measurements are
proved here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.CounterfactualBucketNeighborhoodLaw
open Finset
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- **Survival against a supplied suffix menu.** For arbitrary real weights `p` on sets of
competitors, `live p D` sums `p R` over the sets `R` disjoint from `D`. Only when `p` is a
probability mass function is this the probability that a tagged dictionary write survives, that is,
that no later writer belongs to its random set of colliding keys; no independence among addresses is
assumed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, dictionary writes and collisions, pp. 66–67. Vadhan discusses distinct dictionary keys
sharing an address. The suffix schedule and tagged survival measurement are defined here. -/
noncomputable def live (p : Finset I → ℝ) (D : Finset I) :=
  ∑ R : Finset I,if Disjoint R D then p R else 0

/-- **Signed reconstruction from all schedule measurements.** For an arbitrary exact
neighborhood $S$, require survival against its complement and use inclusion-exclusion over
the members of $S$ to force each of them to collide. Consequently two weight functions have the same
sums for every suffix menu exactly when they are equal; for probability mass functions, two laws
agree on every suffix menu exactly when their tagged collision neighborhoods have identical laws.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, dictionary writes and collisions, pp. 66–67. Vadhan analyzes pairwise address collisions.
Inversion of the entire tagged neighborhood law from last-write survival is proved here. -/
theorem recover (p q : Finset I → ℝ) :
    (∀ S : Finset I,p S=∑ D ∈ S.powerset,(-1:ℤ)^D.card • live p (Sᶜ ∪ D)) ∧
      ((∀ D,live p D=live q D) ↔ p=q) := by
  classical
  have inverse (w : Finset I → ℝ) (S : Finset I) :
      w S=∑ D ∈ S.powerset,(-1:ℤ)^D.card • live w (Sᶜ ∪ D) := by
    let misses := fun i : I ↦ univ.filter (fun R : Finset I ↦ i ∉ R)
    let wt := fun R : Finset I ↦ if R ⊆ S then w R else 0
    have eq := inclusion_exclusion_sum_inf_compl S misses wt
    have single : (∑ R ∈ S.inf (fun i ↦ (misses i)ᶜ),wt R)=w S := by
      rw [sum_eq_single S]; · simp [wt]
      · intro R hr ne; have sub : S ⊆ R := by simpa [subset_iff,mem_inf,misses] using hr
        exact ite_eq_right (fun h ↦ ne (Subset.antisymm h sub))
      · intro no; exfalso; apply no; simp [mem_inf,misses]
    rw [single] at eq; rw [eq]; apply sum_congr rfl; intro D _; congr 1
    change (∑ R ∈ D.inf misses,if R ⊆ S then w R else 0)=
      ∑ R : Finset I,if Disjoint R (Sᶜ ∪ D) then w R else 0
    rw [← sum_filter,← sum_filter]; congr 1
    ext R; simp [mem_inf,misses,disjoint_left,subset_iff]; aesop
  refine ⟨inverse p,?_,?_⟩
  · intro h; funext S; rw [inverse p S,inverse q S]; simp_rw [h]
  · rintro rfl D; rfl

/-- **Tagged measurements need not identify joint partition behavior.** Draw a uniform Boolean seed.
Two disjoint key pairs may each share an address with probability one half over the seed. Making
their collision bits equal or opposite preserves the entire tagged neighborhood law for every key,
but changes the probability that both pairs collide. The tags are the four elements of a binary
square.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, dictionary writes and collisions, pp. 66–67. Vadhan studies random hash functions and
collisions. The four-key indistinguishability example concerns the tagged protocol defined here.
-/
theorem fourKeys :
    let h := fun (coupled seed : Bool) (i : Bool × Bool) ↦
      (i.1,if (if i.1 && !coupled then !seed else seed) then false else i.2)
    let hood := fun c s i ↦ (univ : Finset (Bool × Bool)).filter (fun j ↦ j≠i ∧ h c s j=h c s i)
    (∀ i T,(univ.filter (fun s ↦ hood true s i=T)).card=
      (univ.filter (fun s ↦ hood false s i=T)).card) ∧
      ((univ : Finset Bool).filter (fun s ↦ h true s (false,false)=h true s (false,true) ∧
        h true s (true,false)=h true s (true,true))).card=1 ∧
      ((univ : Finset Bool).filter (fun s ↦ h false s (false,false)=h false s (false,true) ∧
        h false s (true,false)=h false s (true,true))).card=0 := by decide

end MathlibExt.Combinatorics.CounterfactualBucketNeighborhoodLaw
