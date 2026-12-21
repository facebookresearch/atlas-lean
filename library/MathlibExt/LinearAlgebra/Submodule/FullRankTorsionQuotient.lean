/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# A full-rank submodule is characterized by its torsion quotient

Let $R$ be a principal ideal domain and $M$ a free $R$-module with a finite basis. A submodule
$N$ of $M$ is again free with a finite basis, and its rank equals the rank of $M$ exactly when the
quotient $M/N$ is torsion: for every $x \in M$ some nonzero $a \in R$ has $a x \in N$.

## Main results

* `Submodule.finrank_eq_finrank_iff_torsion_quotient_eq_top`: for $R$ a principal ideal domain,
  $M$ a free $R$-module with a finite basis and $N$ a submodule of $M$, the rank of $N$ equals
  the rank of $M$ if and only if the torsion submodule of $M/N$ is all of $M/N$, if and only if
  every $x \in M$ has $a x \in N$ for some nonzero $a \in R$.
-/

public section

open Module

namespace Submodule

variable {R M : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] [AddCommGroup M]
  [Module R M] [Module.Free R M] [Module.Finite R M]

/-- **A full-rank submodule is characterized by its torsion quotient.** Let $R$ be a principal
ideal domain, $M$ a free $R$-module with a finite basis, and $N$ a submodule of $M$, which is
again free with a finite basis. The rank of a free module with a finite basis is the number of
elements of any of its bases. Then the rank of $N$ equals the rank of $M$ if and only if the
quotient module $M/N$ is torsion, that is, its torsion submodule, the set of classes killed by
some nonzero element of $R$, is all of $M/N$; and this holds if and only if for every $x \in M$
some nonzero $a \in R$ satisfies $a x \in N$, where $a$ may depend on $x$.

Source: as stated on the repository page [A full-rank submodule is characterized by its torsion
quotient](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/LinearAlgebra/eigenvalues-and-canonical-forms/canonical-and-normal-forms-of-matrices/smith-normal-form/full-rank-iff-the-quotient-is-torsion.md),
which credits [K. Conrad, *Modules over a PID* (Corollary 2.16 and proof,
p. 9)][conrad2026modulesoverpid] (not read; unverified). -/
theorem finrank_eq_finrank_iff_torsion_quotient_eq_top (N : Submodule R M) :
    (finrank R N = finrank R M ↔ torsion R (M ⧸ N) = ⊤) ∧
      (finrank R N = finrank R M ↔ ∀ x : M, ∃ a : R, a ≠ 0 ∧ a • x ∈ N) := by
  have htorsion : torsion R (M ⧸ N) = ⊤ ↔ ∀ x : M, ∃ a : R, a ≠ 0 ∧ a • x ∈ N := by
    rw [eq_top_iff']
    constructor
    · intro h x
      obtain ⟨⟨a, ha⟩, hax⟩ := (mem_torsion_iff _).mp (h (Submodule.Quotient.mk x))
      refine ⟨a, nonZeroDivisors.ne_zero ha, ?_⟩
      rwa [Submonoid.mk_smul, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hax
    · intro h q
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective N q
      obtain ⟨a, ha, hax⟩ := h x
      refine (mem_torsion_iff _).mpr ⟨⟨a, mem_nonZeroDivisors_of_ne_zero ha⟩, ?_⟩
      rw [Submonoid.mk_smul, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
      exact hax
  have hrank : finrank R N = finrank R M ↔ ∀ x : M, ∃ a : R, a ≠ 0 ∧ a • x ∈ N := by
    let b := Module.Free.chooseBasis R M
    constructor
    · intro h x
      classical
      obtain ⟨bM, a, bN, hsnf⟩ := N.exists_smith_normal_form_of_rank_eq b h
      have ha : ∀ i, a i ≠ 0 := fun i hai => bN.ne_zero i (Subtype.ext (by simp [hsnf, hai]))
      refine ⟨∏ i, a i, Finset.prod_ne_zero_iff.mpr fun i _ => ha i, ?_⟩
      rw [← bM.sum_repr x, Finset.smul_sum]
      refine N.sum_mem fun i _ => ?_
      rw [smul_comm, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i), mul_smul, ← hsnf i]
      exact N.smul_mem _ (N.smul_mem _ (bN i).2)
    · intro h
      obtain ⟨n, snf⟩ := N.smithNormalForm b
      rw [finrank_eq_card_basis snf.bN, finrank_eq_card_basis snf.bM, Fintype.card_fin]
      refine le_antisymm (by simpa using Fintype.card_le_of_embedding snf.f) ?_
      by_contra hlt
      obtain ⟨j, hj⟩ : ∃ j, j ∉ Set.range snf.f := by
        by_contra! hsurj
        have hbij : Function.Bijective snf.f := ⟨snf.f.injective, fun j => hsurj j⟩
        exact hlt (by simpa using (Fintype.card_of_bijective hbij).ge)
      obtain ⟨a, ha, hax⟩ := h (snf.bM j)
      have hzero : snf.bM.coord j (a • snf.bM j) = 0 := snf.le_ker_coord_of_notMem_range hj hax
      exact ha (by simpa using hzero)
  exact ⟨hrank.trans htorsion.symm, hrank⟩

end Submodule
