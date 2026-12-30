/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.MachineLearning.PACLearning.VersionSpace
public import CSLibExt.MachineLearning.Halving
public import Mathlib.Computability.Partrec
import CSLibExt.MachineLearning.OnlineClassification

/-!
# Natural numbers coding realizable binary samples

A sample is a list of labeled observations. Indexing the list by its positions lets us
use `Realizable` even for the empty list and samples with repeated inputs.
-/

@[expose] public section

namespace Cslib.MachineLearning.PACLearning

variable (e : List (ℕ × Bool) ≃ ℕ)

/-- **Codes of realizable binary samples.** Fix a computable bijection $e$ from finite
lists of pairs in $\mathbb{N} \times \{0,1\}$ to $\mathbb{N}$. For any class $H$ of total
computable binary functions on $\mathbb{N}$, include the code of a list exactly when
one member of $H$ gives all its labels. The list can be empty or repeat inputs.

The proofs `_he` and `_hH` specify computability of the encoding and of each hypothesis.
The realizability predicate itself uses only the decoded list and the class, which need
not have a computable enumeration.

Source: [Tom F. Sterkenburg, *On characterizations of learnability with computable learners*
(§2.1, samples and 0-1 loss; §4.2, Lemma 14 and the encoding in the proof of
Proposition 15)][sterkenburg2022computable] (not read; unverified). -/
def realizableSampleCodes (_he : Computable e) (H : ConceptClass ℕ Bool)
    (_hH : ∀ h ∈ H, Computable h) : Set ℕ :=
  {k | Realizable H (e.symm k).get}

variable (he : Computable e) (H : ConceptClass ℕ Bool) (hH : ∀ h ∈ H, Computable h)

/-- With a computable sample bijection and a class of total computable binary hypotheses,
the realizable codes are the image of the lists on which one class member gives every label. -/
theorem realizableSampleCodes_eq_image :
    realizableSampleCodes e he H hH = e '' {S | ∃ h ∈ H, ∀ z ∈ S, h z.1 = z.2} := by
  ext k
  rw [Set.mem_image_equiv]
  exact OnlineClassification.realizable_iff H (e.symm k)

/-- For a computable sample bijection, the empty list has a realizable code exactly
when the class of total computable binary hypotheses is nonempty. -/
theorem nil_mem_realizableSampleCodes :
    e [] ∈ realizableSampleCodes e he H hH ↔ H.Nonempty := by
  simp [realizableSampleCodes_eq_image, Set.mem_image_equiv, Set.nonempty_def]

/-- With a computable sample bijection and a finite class of total computable binary
hypotheses, a list has a realizable code exactly when its halving version space is nonempty. -/
theorem mem_realizableSampleCodes_finset_iff (C : Finset (ℕ → Bool))
    (hC : ∀ h ∈ C, Computable h) (S : List (ℕ × Bool)) :
    e S ∈ realizableSampleCodes e he ↑C hC ↔ (Halving.versionSpace C S).Nonempty := by
  simp [realizableSampleCodes_eq_image, Set.mem_image_equiv, Halving.versionSpace,
    Finset.Nonempty, List.all_eq_true]

end Cslib.MachineLearning.PACLearning
