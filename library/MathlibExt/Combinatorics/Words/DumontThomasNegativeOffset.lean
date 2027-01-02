/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Words.DumontThomasNumeration

/-!
# Evaluating negative Dumont–Thomas representations

On a two-sided periodic point, a positive multiple of the period gives a left seed image.
A nonneutral admissible path that ends before the last letter of that image represents its
expanded prefix length minus the left seed image length.

## References

* Sébastien Labbé and Jana Lepšová, *Dumont-Thomas Complement Numeration Systems for ℤ*,
  INTEGERS 24 (2024), Article A112, pp. 1–27, Theorem 4.2 and Definition 4.3.
-/

set_option autoImplicit false

namespace MetaMathlibExt

/-- **Signed value of a left-seed admissible path.** Suppose `u` is a two-sided periodic point
of `η` with period `p`, and a left-seed admissible path of positive depth `k` has `p ∣ k`.
If the expansion of its first `p` steps, including the selected letter, is not the entire
`p`-step left seed image, and its full expanded prefix leaves at least two letters of the
`k`-step image, then sign `1` followed by its digits represents the expanded prefix length
minus the `k`-step image length. -/
public theorem IsDumontThomasRep.of_neg_offset {A : Type*} {η : A → List A} {u : ℤ → A}
    {p k : ℕ} {s : ℕ → List A × A} (hu : IsTwoSidedPeriodicPoint η u p) (hkpos : 0 < k)
    (hk : p ∣ k) (hs : IsLetterAdmissibleSequence η (u (-1)) s (k - 1))
    (htop : ((List.range p).map fun t => morphIterate η (p - 1 - t) (s (k - 1 - t)).1).flatten ++
      [(s (k - p)).2] ≠ morphIterate η p [u (-1)]) :
    let m := ((List.range k).reverse.map fun j => morphIterate η j (s j).1).flatten
    let L := (morphIterate η k [u (-1)]).length
    m.length + 2 ≤ L →
      IsDumontThomasRep η u p ((m.length : ℤ) - L)
        (1 :: (List.range k).reverse.map fun j => (s j).1.length) := by
  let m := ((List.range k).reverse.map fun j => morphIterate η j (s j).1).flatten
  let L := (morphIterate η k [u (-1)]).length
  change m.length + 2 ≤ L → IsDumontThomasRep η u p ((m.length : ℤ) - L) _
  intro hbound
  have hpre := hs.expansion_prefix η s (k - 1) (u (-1))
  rw [Nat.sub_add_cancel hkpos] at hpre
  have hm : m <+: morphIterate η k [u (-1)] := (List.prefix_append m _).trans hpre
  have hprefix := hu.left_prefix hk hm
  refine Or.inr (Or.inr (Or.inr
    ⟨L - m.length, k, s, by omega, by omega, hk, Nat.sub_le .., hs, htop, ?_, rfl⟩))
  rwa [show L - (L - m.length) = m.length by omega]

end MetaMathlibExt
