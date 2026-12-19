/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.MultiStatePerfectPhylogeny
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith

/-!
# The two-state, two-sample Perfect Phylogeny Mixture Deconvolution Problem as a language

El-Kebir, Satas, Oesper and Raphael (arXiv:1604.02605, Theorem 3) prove that deciding whether
some complete perfect phylogeny tree generates a frequency tensor (the Perfect Phylogeny Mixture
Deconvolution Problem, PPMDP) is NP-complete even with `k = 2` states and `m = 2` samples. This
file fixes that restricted problem as a decision problem on bitstrings
(`MetaMathlibExt.ComplexityTheory.DecisionProblem`), so that its complexity can be stated with
the canonical classes `Cslib.Complexity.NP` and `Cslib.Complexity.PolyManyOneRed`, which are
defined on those decision problems.

**Instances.** With two states, `f_{p,(c,0)} = 1 - f_{p,(c,1)}`, so a frequency tensor is
determined by the `2 × n` matrix of the frequencies of state `1`. An instance is a pair of lists
`(r₁, r₂)` of pairs of natural numbers, one list per sample and one pair `(a, b)` per character,
standing for the rational frequency `a / b` of state `1`. It is well formed when the two lists
have the same length `n` and every pair has `0 < b` and `a ≤ b`, that is a frequency in
`[0, 1]`; its tensor (`tensor`) is then a frequency tensor (`isFrequencyTensor_tensor`) on the
characters `Fin n`.

**The language.** `twoStateTwoSampleDec` accepts a bitstring exactly when it decodes, with the
canonical bitstring encoding `MetaMathlibExt.BitstringEncoding` of `List (ℕ × ℕ) × List (ℕ × ℕ)`,
to a well-formed instance whose tensor some `n,2`-complete perfect phylogeny tree generates.
Undecodable bitstrings and malformed instances are rejected.

## References

* M. El-Kebir, G. Satas, L. Oesper and B. J. Raphael, *Multi-state perfect phylogeny mixture
  deconvolution and applications to cancer sequencing*, arXiv:1604.02605 (2016), Problems 1
  and 2 and Theorem 3 (Supplementary Section A.4).
-/

@[expose] public section

namespace Domains.Biology.CancerGenomics.PerfectPhylogenyMixtureDeconvolution

open Finset MultiStatePerfectPhylogeny

/-- An instance of the two-state, two-sample problem: for each of the two samples, the list of
the frequencies `a / b` of state `1` of the characters, each given as the pair `(a, b)` of
natural numbers.

Source: arXiv:1604.02605, Section 3.2 (Problem 2) and Supplementary Section A.4 (the instances
of Theorem 3 have `k = 2` and `m = 2`). -/
abbrev Instance := List (ℕ × ℕ) × List (ℕ × ℕ)

/-- The number `n` of characters of an instance: the length of its first list (for a
well-formed instance also the length of the second).

Source: arXiv:1604.02605, Supplementary Section A.4 (`n` characters). -/
abbrev Instance.numChars (i : Instance) : ℕ := i.1.length

/-- An instance is **well formed** when both samples list the same number of characters and
every listed frequency `a / b` has `0 < b` and `a ≤ b` (so lies in `[0, 1]`).

Source: arXiv:1604.02605, Supplementary Definition 4 (entries in `[0, 1]`, two states summing
to `1`). -/
def WellFormed (i : Instance) : Prop :=
  i.2.length = i.1.length ∧ ∀ q ∈ i.1 ++ i.2, 0 < q.2 ∧ q.1 ≤ q.2

/-- The frequency of state `1` of character `c` in sample `p` (`p = 0` the first list, `p = 1`
the second): `a / b` for the listed pair `(a, b)` at position `c`, and `0` past the end of the
list (the default pair `(0, 1)`).

Source: arXiv:1604.02605, Section 2 and Supplementary Section A.4 (the slice `F_1`). -/
noncomputable def stateOneFreq (i : Instance) (p : Fin 2) (c : ℕ) : ℝ :=
  let q := (if p = 0 then i.1 else i.2).getD c (0, 1)
  (q.1 : ℝ) / q.2

/-- The `2 × 2 × n` frequency tensor of an instance, on the characters `Fin n`:
`f_{p,(c,1)} = a / b` for the listed pair `(a, b)` and `f_{p,(c,0)} = 1 - a / b`.

Source: arXiv:1604.02605, Supplementary Section A.4 (`F = [F_0 F_1]`). -/
noncomputable def tensor (i : Instance) : Fin 2 → Fin i.numChars → Fin 2 → ℝ :=
  fun p c s => if s = 0 then 1 - stateOneFreq i p c else stateOneFreq i p c

theorem stateOneFreq_mem_Icc {i : Instance} (hi : WellFormed i) (p : Fin 2) (c : ℕ) :
    0 ≤ stateOneFreq i p c ∧ stateOneFreq i p c ≤ 1 := by
  set l := if p = 0 then i.1 else i.2 with hl
  have hmem : ∀ q ∈ l, 0 < q.2 ∧ q.1 ≤ q.2 := by
    intro q hq
    refine hi.2 q (List.mem_append.2 ?_)
    by_cases hp : p = 0
    · simp only [hl, hp, ↓reduceIte] at hq
      exact Or.inl hq
    · simp only [hl, hp, ↓reduceIte] at hq
      exact Or.inr hq
  have hq : l.getD c (0, 1) ∈ l ∨ l.getD c (0, 1) = (0, 1) := by
    rw [List.getD_eq_getElem?_getD]
    cases h : l[c]? with
    | none => exact Or.inr rfl
    | some q => exact Or.inl (List.mem_of_getElem? h)
  have key : ∀ q : ℕ × ℕ, q ∈ l ∨ q = (0, 1) → 0 ≤ (q.1 : ℝ) / q.2 ∧ (q.1 : ℝ) / q.2 ≤ 1 := by
    rintro q (hq | rfl)
    · obtain ⟨hb, hab⟩ := hmem q hq
      have hb' : (0 : ℝ) < q.2 := by exact_mod_cast hb
      exact ⟨div_nonneg (Nat.cast_nonneg _) hb'.le,
        (div_le_one hb').2 (by exact_mod_cast hab)⟩
    · simp
  exact key _ hq

/-- **The tensor of a well-formed instance is a frequency tensor**: its entries are
nonnegative and `f_{p,(c,0)} + f_{p,(c,1)} = 1` for each sample and character.

Source: arXiv:1604.02605, Supplementary Definition 4 and Section A.4. -/
theorem isFrequencyTensor_tensor {i : Instance} (hi : WellFormed i) :
    IsFrequencyTensor (tensor i) := by
  refine ⟨fun p c s => ?_, fun p c => ?_⟩
  · have := stateOneFreq_mem_Icc hi p c
    unfold tensor
    split_ifs <;> linarith
  · simp [tensor, Fin.sum_univ_two]

open Classical in
/-- **The two-state, two-sample PPMDP as a decision problem on bitstrings.** A bitstring is
accepted exactly when it decodes, with the canonical bitstring encoding, to a well-formed
instance `i` with `n` characters whose frequency tensor is generated by some `n,2`-complete
perfect phylogeny tree `T`, that is `F = U B` for some usage matrix `U` (Problem 2 with `k = 2`,
`m = 2`). Undecodable bitstrings and malformed instances are rejected.

Source: arXiv:1604.02605, Section 3.2 (Problems 1 and 2) and Theorem 3. -/
noncomputable def twoStateTwoSampleDec : MetaMathlibExt.ComplexityTheory.DecisionProblem :=
  fun x =>
    match MetaMathlibExt.BitstringEncoding.bitDecode (α := Instance) x with
    | some i =>
      decide (WellFormed i ∧ ∃ T : CompleteTree (Fin i.numChars) 2, T.Generates (tensor i))
    | none => false

end Domains.Biology.CancerGenomics.PerfectPhylogenyMixtureDeconvolution
