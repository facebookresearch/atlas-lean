/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Fintype.BigOperators

/-! # Pooling counts within a specimen -/

@[expose] public section

namespace WantedExt.Biology.SpecimenPoolingWanted

open scoped BigOperators

/-- Pool a natural-number count layer on finite cell, feature and specimen types.
The function `s` assigns each cell to exactly one specimen. All rows of `C` use the
same feature labels `J` and a common counting unit. The first table sums each feature's
raw counts over cells assigned to the specimen; the second gives its row total.
Pooling adds observations, without averaging normalized profiles or creating new
specimens or donors. Empty specimen fibers have zero counts.

Sources: S. Holmes and W. Huber, *Modern Statistics for Modern Biology*, Section 8.3,
"Count data" (the count table is transposed here),
https://web.stanford.edu/class/bios221/book/08-chap.html#sec-countdata-counttable;
J. W. Squair et al., "Confronting false discoveries in single-cell differential
expression" (2021), Methods, "Differential expression analysis methods",
https://doi.org/10.1038/s41467-021-25960-2. -/
public def_wanted specimenPooling (I J S : Type*) [Fintype I] [Fintype J] [Fintype S]
    [DecidableEq S] (C : I × J → ℕ) (s : I → S) :
    {BT : (S → J → ℕ) × (S → ℕ) //
      (∀ (u : S) (j : J),
        BT.1 u j = ∑ i ∈ Finset.univ.filter (fun i => s i = u), C (i, j)) ∧
      (∀ u : S, BT.2 u = ∑ j : J, BT.1 u j)}

end WantedExt.Biology.SpecimenPoolingWanted
