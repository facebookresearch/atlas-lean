/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Order.Monotone.Basic
import Mathlib.Algebra.BigOperators.Associated
import MathlibExt.NumberTheory.ResidueClassUnionDilation

/-!
# Erdős Problem 278: minimum covered density

In one full period, the union of the zero residue classes covers no more integers than
any other choice. We identify the covered count with the cardinality of a union and apply
`Finset.card_biUnion_filter_modEq_zero_le`. This comparison does not need the moduli to
be strictly increasing.

The statement comes from the UnsolvedMath dataset (ulamai/UnsolvedMath v1.8.0, record
`EP-278`), CC BY 4.0 (Erdős Problems), https://www.erdosproblems.com/278.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.ErdosProblem278Wanted

open scoped Classical in
/-- Covered count over one full period for a residue choice. -/
noncomputable def coveredCount (r : ℕ) (n : Fin r → ℕ)
    (a : (i : Fin r) → Fin (n i)) : ℕ :=
  let P := Finset.univ.prod n
  ((Finset.range P).filter
    (fun x => ∃ i : Fin r, Nat.ModEq (n i) x (a i).val)).card

/-- Erdős Problem 278: for strictly increasing moduli `n₁ < ⋯ < n_r`, each `nᵢ ≥ 1`, the minimum
covered density is achieved by an all-equal residue choice `aᵢ = c` with `c` below every modulus. -/
def conjecture : Prop :=
  ∀ r : ℕ, ∀ n : Fin r → ℕ, StrictMono n → (∀ i, 1 ≤ n i) →
    ∃ c : ℕ, ∃ h : ∀ i, c < n i,
      ∀ a : (i : Fin r) → Fin (n i),
        coveredCount r n (fun i => ⟨c, h i⟩) ≤ coveredCount r n a

private theorem coveredCount_eq_card_biUnion {r : ℕ} (n : Fin r → ℕ)
    (a : (i : Fin r) → Fin (n i)) :
    coveredCount r n a = (Finset.univ.biUnion fun i =>
      (Finset.range (Finset.univ.prod n)).filter fun x : ℕ =>
        (x : ℤ) ≡ ((a i).val : ℤ) [ZMOD (n i : ℤ)]).card := by
  classical
  unfold coveredCount
  apply congrArg Finset.card
  ext x
  simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Int.natCast_modEq_iff]
  exact ⟨fun ⟨hx, i, hi⟩ => ⟨i, hx, hi⟩, fun ⟨i, hx, hi⟩ => ⟨hx, i, hi⟩⟩

/--
Resolved true: The formalized second question (the minimum covered density is attained when all
residues a_i are equal) is settled: erdosproblems.com/278 (checked 2026-10-22) records that
Simpson (Discrete Math. 1986) showed every choice of residues covers density at least Σ 1/n_i −
Σ 1/[n_i,n_j] + ⋯, with equality when all a_i are equal. The first question (the maximum
density) is open-ended and not formalized. Source: R. J. Simpson, Exact coverings of the
integers by arithmetic progressions, Discrete Mathematics 59 (1986), 181-190. Moved from
`OpenConjectures/NumberTheory/ErdosProblem278`.
-/
public theorem conjecture_holds : conjecture := by
  intro r n _ hn
  refine ⟨0, hn, fun a => ?_⟩
  rw [coveredCount_eq_card_biUnion, coveredCount_eq_card_biUnion]
  simpa only [one_mul, Nat.cast_zero] using Finset.card_biUnion_filter_modEq_zero_le
    (fun i => Finset.dvd_prod_of_mem n (Finset.mem_univ i)) (fun i => ((a i).val : ℤ)) 1

end MathlibExt.NumberTheory.ErdosProblem278Wanted
