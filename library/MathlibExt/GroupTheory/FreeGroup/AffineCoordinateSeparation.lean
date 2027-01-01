/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.FreeGroup.IndependentSequences
import MathlibExt.GroupTheory.FreeGroup.AffineComparison

/-!
# Separating local formulas at one coordinate

Suppose each sequence is eventually a basis letter and every distinct pair is eventually
unequal with respect to the given filter. Two distinguished sequences with different local
coefficient triples then eventually rule out every common formula $z\mapsto Az^{\pm1}B$.

## References

* [W. C. Holland, A. H. Mekler and S. Shelah, *Lawless Order*
  (Lemmas 2.3–2.4, pp. 392–393)][hollandMeklerShelah1985].
-/

namespace MathlibExt.GroupTheory.IndependentSequences

open Filter Set Subgroup

private theorem eventually_omits {I N : Type*} {K : N → Type*} {l : Filter N}
    (v : I → (n : N) → FreeGroup (K n)) (x y : (n : N) → FreeGroup (K n))
    (hg : ∀ i, ∀ᶠ n in l, v i n ∈ range FreeGroup.of)
    (hx : ∀ i, ∀ᶠ n in l, v i n ≠ x n) (hy : ∀ i, ∀ᶠ n in l, v i n ≠ y n) (w : FreeGroup I) :
    ∀ᶠ n in l, FreeGroup.lift (fun i ↦ v i n) w ∈
      closure (FreeGroup.of '' {k | FreeGroup.of k ≠ x n ∧ FreeGroup.of k ≠ y n}) := by
  induction w using FreeGroup.induction_on with
  | one => exact .of_forall fun _ ↦ by simp
  | of i =>
    filter_upwards [hg i, hx i, hy i] with n hgen hx' hy'
    obtain ⟨k, hk⟩ := hgen
    apply subset_closure
    exact ⟨k, ⟨hk ▸ hx', hk ▸ hy'⟩, by simpa only [FreeGroup.lift_apply_of] using hk⟩
  | inv_of i ih => exact ih.mono fun _ h ↦ by rw [map_inv]; exact inv_mem h
  | mul u w hu hw => filter_upwards [hu, hw] with _ a b using (by rw [map_mul]; exact mul_mem a b)

/-- **Separation of two local formulas at a coordinate.** Augment a family of sequences by two
distinguished sequences. With respect to the given filter, assume each sequence is eventually
a basis letter and each pair of differently indexed sequences is eventually unequal. Assign a
formula to each distinguished sequence, with an integer exponent and coefficients in the free
group on the original family. If the triples differ, then eventually no map
$z\mapsto Az^{\pm1}B$ at that coordinate agrees with both assigned formulas.

Source: [W. C. Holland, A. H. Mekler and S. Shelah, *Lawless Order*
(Lemma 2.4, pp. 392–393)][hollandMeklerShelah1985]. -/
public theorem eventually_no_common_affine {I N : Type*} {K : N → Type*} {l : Filter N}
    (v : I → (n : N) → FreeGroup (K n)) (x y : (n : N) → FreeGroup (K n))
    (hg : ∀ i, ∀ᶠ n in l, v i n ∈ range FreeGroup.of)
    (hs : ∀ i j, i ≠ j → ∀ᶠ n in l, v i n ≠ v j n)
    (hgx : ∀ᶠ n in l, x n ∈ range FreeGroup.of) (hgy : ∀ᶠ n in l, y n ∈ range FreeGroup.of)
    (hx : ∀ i, ∀ᶠ n in l, v i n ≠ x n) (hy : ∀ i, ∀ᶠ n in l, v i n ≠ y n)
    (hxy : ∀ᶠ n in l, x n ≠ y n) {a b c d : FreeGroup I} {i j : ℤ}
    (hne : (a, i, b) ≠ (c, j, d)) : ∀ᶠ n in l,
      let E := FreeGroup.lift fun k ↦ v k n
      ¬∃ (A B : FreeGroup (K n)) (m : ℤ), (m = 1 ∨ m = -1) ∧
        A * x n ^ m * B = E a * x n ^ i * E b ∧ A * y n ^ m * B = E c * y n ^ j * E d := by
  have detect (w z : FreeGroup I) : ∀ᶠ n in l, FreeGroup.lift (fun k ↦ v k n) w =
      FreeGroup.lift (fun k ↦ v k n) z → w = z := by
    by_cases h : w = z
    · exact .of_forall fun _ _ ↦ h
    · have hdiv : w / z ≠ 1 := fun he ↦ h (div_eq_one.mp he)
      filter_upwards [eventually_lift_ne_one v hg hs _ hdiv] with n hn he
      exact (hn (by rw [map_div]; exact div_eq_one.mpr he)).elim
  have omitLetters := eventually_omits v x y hg hx hy
  filter_upwards [hgx, hgy, hxy, omitLetters a, omitLetters b, omitLetters c, omitLetters d,
    detect a c, detect b d] with n hX hY hneXY ha hb hc hd hAC hBD
  obtain ⟨k, hk⟩ := hX
  obtain ⟨k', hk'⟩ := hY
  dsimp only
  rintro ⟨A, B, m, hm, h₀, h₁⟩
  rw [← hk] at h₀
  rw [← hk'] at h₁
  obtain ⟨hi, hj, hac, hbd⟩ := FreeGroupAffineComparison.eq_of_affine_at_two_letters
    (show k ≠ k' from fun h ↦ hneXY (hk.symm.trans ((congrArg FreeGroup.of h).trans hk')))
    (show k ∉ {k | FreeGroup.of k ≠ x n ∧ FreeGroup.of k ≠ y n} from fun h ↦ h.1 hk)
    (show k' ∉ {k | FreeGroup.of k ≠ x n ∧ FreeGroup.of k ≠ y n} from fun h ↦ h.2 hk')
    hm ha hb hc hd h₀ h₁
  exact hne (by rw [hAC hac, hBD hbd, hi.symm.trans hj])

end MathlibExt.GroupTheory.IndependentSequences
