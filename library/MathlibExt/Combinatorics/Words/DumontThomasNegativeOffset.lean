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
* `iterate_left_seed` and `left_prefix` come from `DumontThomasRepresentationRange.lean`.
  The left seed proof mirrors `IsTwoSidedPeriodicPoint.iterate_right_seed` in
  `DumontThomasNumeration.lean`.
-/

set_option autoImplicit false

namespace MetaMathlibExt

/-- **The left seed image at a multiple of the period.** If `u` is a two-sided periodic
point of `η` with period `p` and `p ∣ k`, then the `k`-step image of the left seed is the
suffix of the left half of `u` of the same length. -/
public theorem IsTwoSidedPeriodicPoint.iterate_left_seed {A : Type*} {η : A → List A}
    {u : ℤ → A} {p : ℕ}
    (hu : IsTwoSidedPeriodicPoint η u p) (k : ℕ) (hk : p ∣ k) :
    morphIterate η k [u (-1)] =
      (List.range (morphIterate η k [u (-1)]).length).reverse.map
        (fun j : ℕ => u (-1 - (j : ℤ))) := by
  obtain ⟨m, rfl⟩ := hk
  induction m with
  | zero => simp [morphIterate_zero, List.range_one]
  | succ m ih =>
    rw [Nat.mul_succ, morphIterate_add, ih]
    apply List.ext_getElem
    · simp
    · intro i hi hj
      let l := morphIterate η p
        ((List.range (morphIterate η (p * m) [u (-1)]).length).reverse.map
          (fun j : ℕ => u (-1 - (j : ℤ))))
      have hidx : l.length - 1 - i < l.length := by dsimp only [l]; omega
      have hback : l.length - 1 - (l.length - 1 - i) = i := by dsimp only [l]; omega
      simpa only [l, hback, List.getElem_map, List.getElem_reverse, List.length_range,
        List.getElem_range] using hu.2.2 _ (l.length - 1 - i) hidx

private theorem left_prefix {A : Type*} {η : A → List A} {u : ℤ → A} {p k : ℕ} {m : List A}
    (hu : IsTwoSidedPeriodicPoint η u p) (hk : p ∣ k) (hm : m <+: morphIterate η k [u (-1)]) :
    (List.range m.length).map (fun i : ℕ => u ((i : ℤ) - (morphIterate η k [u (-1)]).length)) =
      m := by
  have himage := hu.iterate_left_seed k hk
  have hlen := hm.length_le
  apply List.ext_getElem
  · simp
  · intro i _ hi
    have he := hm.getElem hi
    rw [List.getElem_of_eq himage] at he
    simp only [List.getElem_map, List.getElem_reverse, List.length_range, List.getElem_range] at he
    simp only [List.getElem_map, List.getElem_range]
    rw [he]
    congr 1
    omega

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
  have hprefix := left_prefix hu hk hm
  refine Or.inr (Or.inr (Or.inr
    ⟨L - m.length, k, s, by omega, by omega, hk, Nat.sub_le .., hs, htop, ?_, rfl⟩))
  rwa [show L - (L - m.length) = m.length by omega]

end MetaMathlibExt
