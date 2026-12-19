/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.LinearCode

@[expose] public section

/-!
# Interleaved linear codes

Interleaving a linear code in an $R$-module uses finite coordinate and row sets, requires
that each row belong to the base code, and treats columns as symbols. Over a ring $R$, finite
linear combinations of rows remain in the base code. With at least one row, the minimum
Hamming distance is unchanged, with minimum distance $\infty$ when there is no distinct pair.
For fields, `LinearCode.minDist_interleave` expresses the base distance as `LinearCode.minDist`.

## References

* Eli Ben-Sasson, Dan Carmon, Yuval Ishai, Swastik Kopparty, and Shubhangi Saraf,
  *Proximity Gaps for Reed–Solomon Codes*, Journal of the ACM 70 (5), 2023, pp. 1–57,
  §3.1, the definition of an interleaved Reed–Solomon code before Theorem 3.1.
  https://doi.org/10.1145/3614423
-/

namespace Cslib.CodingTheory

variable {R M ι κ : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- **Interleaved linear code.** For a ring $R$, an $R$-module $M$, a finite coordinate set
$\iota$, a finite row set $\kappa$, and a submodule $C \le M^\iota$, the $\kappa$-fold
interleaving of $C$ is the submodule of words $W : \iota \to (\kappa \to M)$ such that
every row $i \mapsto W(i)(r)$ belongs to $C$. A symbol is a whole column $W(i)$, not a
single entry. With no rows the membership condition is vacuous.

Sources:
- [E. Ben-Sasson, D. Carmon, Y. Ishai, S. Kopparty and S. Saraf, *Proximity Gaps for
  Reed–Solomon Codes*, Journal of the ACM 70 (5), 2023 (§3.1, before Theorem 3.1)
  (not read; unverified)][bensasson2023proximity], for the interleaved Reed–Solomon code,
  which this definition generalizes.
- [V. Guruswami, A. Rudra and M. Sudan, *Essential Coding Theory* (26 August 2025, §1.2,
  Definition 1.2.1, p. 5, and §2.3, Definition 2.3.1, p. 37)][guruswami2025coding], for codes
  over an alphabet and for linear codes over a finite field. The setting of a module over a
  ring with an arbitrary finite row set is this definition's convention. -/
def interleave [Finite ι] [Finite κ] (C : Submodule R (ι → M)) : Submodule R (ι → κ → M) :=
  ⨅ r : κ, C.comap ((LinearMap.proj (R := R) (φ := fun _ : κ ↦ M) r).compLeft ι)

/-- **Membership in the interleaved code.** Over a ring $R$, for finite coordinate and row
sets $\iota$ and $\kappa$, a word with columns in $M^\kappa$ belongs to the interleaving of
$C \le M^\iota$ exactly when each of its rows belongs to $C$. -/
theorem mem_interleave [Finite ι] [Finite κ] {C : Submodule R (ι → M)} {W : ι → κ → M} :
    W ∈ interleave C ↔ ∀ r, (fun i ↦ W i r) ∈ C := by
  simp only [interleave, Submodule.mem_iInf, Submodule.mem_comap]
  rfl

/-- **Linear combinations of rows.** Over a ring $R$, for a word of the interleaving of
$C \le M^\iota$ with finite coordinate set $\iota$ and finite row set $\kappa$, summing
the rows with arbitrary coefficients in $R$ gives a word of $C$. The sum over no rows is
the zero word. -/
theorem sum_smul_rows_mem [Finite ι] [Fintype κ] {C : Submodule R (ι → M)} {W : ι → κ → M}
    (hW : W ∈ interleave C) (a : κ → R) : (∑ r, a r • (fun i ↦ W i r)) ∈ C :=
  C.sum_mem fun r _ ↦ C.smul_mem (a r) (mem_interleave.mp hW r)

/-- **Interleaving preserves minimum distance.** For an $R$-module $M$ over a ring $R$
with decidable equality on $M$, a finite coordinate set $\iota$, and a finite nonempty
row set $\kappa$, the interleaving of $C \le M^\iota$ has the same minimum Hamming distance
as $C$. The interleaved distance counts columns with at least one differing row. Both minima
are infima over distinct pairs in $\mathbb{N} \cup \{\infty\}$, with value $\infty$ when
there is no distinct pair. -/
theorem minDist_interleave [Fintype ι] [Fintype κ] [Nonempty κ] [DecidableEq M]
    (C : Submodule R (ι → M)) :
    (⨅ (W ∈ interleave (κ := κ) C) (V ∈ interleave (κ := κ) C) (_ : W ≠ V),
      (hammingDist W V : ℕ∞)) =
    ⨅ (x ∈ C) (y ∈ C) (_ : x ≠ y), (hammingDist x y : ℕ∞) := by
  refine le_antisymm ?_ ?_
  · obtain ⟨r⟩ := ‹Nonempty κ›
    -- Repeat a word in every row; the column alphabet map is injective.
    let lift (x : ι → M) : ι → κ → M := fun i _ ↦ x i
    have hlift : Function.Injective lift := fun _ _ h ↦
      funext fun i ↦ congrFun (congrFun h i) r
    have hmem {x : ι → M} (hx : x ∈ C) : lift x ∈ interleave C :=
      mem_interleave.mpr fun _ ↦ hx
    simp only [le_iInf_iff]
    intro x hx y hy hxy
    calc
      _ ≤ (hammingDist (lift x) (lift y) : ℕ∞) :=
        (iInf₂_le _ (hmem hx)).trans ((iInf₂_le _ (hmem hy)).trans (iInf_le _ (hlift.ne hxy)))
      _ = _ := by
        exact congrArg (fun d : ℕ ↦ (d : ℕ∞))
          (hammingDist_comp (fun _ m _ ↦ m) fun _ _ _ h ↦ congrFun h r)
  · simp only [le_iInf_iff]
    intro W hW V hV hWV
    -- A differing row has no more disagreements than the matrix does in whole columns.
    obtain ⟨r, hr⟩ : ∃ r, (fun i ↦ W i r) ≠ fun i ↦ V i r := by
      by_contra! h
      exact hWV (funext fun i ↦ funext fun r ↦ congrFun (h r) i)
    calc
      _ ≤ (hammingDist (fun i ↦ W i r) (fun i ↦ V i r) : ℕ∞) :=
        (iInf₂_le _ (mem_interleave.mp hW r)).trans
          ((iInf₂_le _ (mem_interleave.mp hV r)).trans (iInf_le _ hr))
      _ ≤ _ := by
        exact_mod_cast hammingDist_comp_le_hammingDist (fun _ col ↦ col r) (x := W) (y := V)

namespace LinearCode

/-- **Minimum distance of an interleaved field code.** Let $C$ be a linear code over a
field $F$ with decidable equality, with a finite coordinate set $\iota$ and a finite nonempty
row set $\kappa$. The infimum in $\mathbb{N} \cup \{\infty\}$ of column Hamming distances
between distinct words of the interleaving equals `C.minDist`. If there is no distinct pair,
the infimum is $\infty$. -/
theorem minDist_interleave {F : Type*} [Field F] [DecidableEq F] [Fintype ι] [Fintype κ]
    [Nonempty κ] (C : LinearCode F ι) :
    (⨅ (W ∈ interleave (κ := κ) C) (V ∈ interleave (κ := κ) C) (_ : W ≠ V),
      (hammingDist W V : ℕ∞)) = C.minDist := by
  simpa only [minDist] using Cslib.CodingTheory.minDist_interleave (κ := κ) C

end LinearCode

end Cslib.CodingTheory
