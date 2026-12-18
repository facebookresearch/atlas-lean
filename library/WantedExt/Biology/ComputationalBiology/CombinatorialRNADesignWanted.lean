/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.ComputationalBiology.CombinatorialRNADesign

/-!
# Designability of P-unsaturated floral trees

Jedwab, Petrie and Simon prove that the secondary structure of every P-unsaturated perfect floral
tree is designable, with the sequence of its natural labelling as a design (Theorem 3.3); that the
structure of every P-unsaturated floral tree is designable, with a design read off a labelled
subtree of the natural labelling of a perfect floral tree (Corollary 3.4); and that both hold when
the pairs `{G, U}` are allowed as well as `{G, C}` and `{A, U}` (Corollary 3.5 and its proof). The
trees, labellings and designs are those of
`Domains.Biology.ComputationalBiology.CombinatorialRNADesign`.

## Main statements

* `designable_of_isPUnsaturated`: the three results above.

## References

* J. Jedwab, T. Petrie and S. Simon, *An infinite class of unsaturated rooted trees corresponding
  to designable RNA secondary structures*, Theoretical Computer Science 833 (2020), 147–163,
  Theorem 3.3 and Corollaries 3.4 and 3.5.
-/

@[expose] public section

namespace WantedExt.Biology.ComputationalBiology.CombinatorialRNADesignWanted

open Cslib.Algorithms.Lean Domains.Biology.ComputationalBiology.CombinatorialRNADesign

/-- **Designability of P-unsaturated floral trees** (Jedwab, Petrie and Simon, *Theoret. Comput.
Sci.* 833 (2020) 147–163, Theorem 3.3 and Corollaries 3.4 and 3.5). Let the allowed base pairs be
`{G, C}` and `{A, U}` (`wobble = false`), or `{G, C}`, `{A, U}` and `{G, U}` (`wobble = true`),
and consider trees whose root has two dots, so that the first and last positions pair.

1. If `T` is P-unsaturated and perfect floral, the secondary structure `arcs T` of `T` on its
`numPositions T` positions is designable, and the sequence of the natural labelling of `T` is a
design for it: `arcs T` is its unique maximum-size arc set.

2. If `T` is P-unsaturated and floral, `arcs T` is designable, and some P-unsaturated perfect floral
tree `T'` has a labelled subtree `τ` of its natural labelling whose unlabelled tree is `T` and whose
sequence is a design for `arcs T`.

3. Both hold for either choice of the allowed pairs. -/
public theorem_wanted designable_of_isPUnsaturated (wobble : Bool) :
    (∀ T : EulerTourTree.Tree Bool, T.root = true → IsPUnsaturated T → IsPerfectFloral T →
      IsDesignable (allowedPair wobble) (numPositions T) (arcs T) ∧
        IsDesignFor (allowedPair wobble) (sequence (naturalLabelling T)) (arcs T)) ∧
    ∀ T : EulerTourTree.Tree Bool, T.root = true → IsPUnsaturated T → IsFloral T →
      IsDesignable (allowedPair wobble) (numPositions T) (arcs T) ∧
        ∃ T' : EulerTourTree.Tree Bool, IsPUnsaturated T' ∧ IsPerfectFloral T' ∧
          ∃ τ, IsPruning τ (naturalLabelling T') ∧ shape τ = T ∧
            IsDesignFor (allowedPair wobble) (sequence τ) (arcs T)

end WantedExt.Biology.ComputationalBiology.CombinatorialRNADesignWanted
