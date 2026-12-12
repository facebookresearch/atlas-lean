/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.KingFlatPOPSymmetry
import MathlibExt.Combinatorics.Enumerative.KingPermutationPatterns

/-!
# Reverse-complement symmetry for king permutations avoiding $Q_4$

Reversing positions and complementing values sends $P_1$-avoiding king permutations to
$Q_4$-avoiding king permutations of the same length. It preserves ascents and descents, and
turns maxima into minima on the opposite side.

## References

* Dan Li and Sergey Kitaev, *King Permutations and Partially Ordered Patterns*,
  INTEGERS 26 (2026), Article A59, pp. 1–18, Corollary 3 (p. 10).
* The witness reflection follows `containsFlatPOPBelow_positionReverse` in
  `MathlibExt.Combinatorics.Enumerative.KingFlatPOPPositionReversal`; the coefficient proof
  uses `coeff_kingFlatPOPBelowGF` and `permAscentCount_rev` from
  `MathlibExt.Combinatorics.Enumerative.KingFlatPOPSymmetry`, and
  `permLeftToRightMaxCount_rev` from `MathlibExt.Combinatorics.Enumerative.PermutationStatistics`.
-/

namespace MetaMathlibExt

private def reverseComplement {n : ℕ} : Equiv.Perm (Equiv.Perm (Fin n)) :=
  Fin.revPerm.permCongr

private theorem reverseComplement_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    reverseComplement σ i = (σ i.rev).rev := rfl

private theorem reverseComplement_involutive {n : ℕ} :
    Function.Involutive (reverseComplement (n := n)) := by
  intro σ
  ext i
  simp only [reverseComplement_apply, Fin.rev_rev]

private theorem isKingPerm_reverseComplement {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    IsKingPerm (reverseComplement σ) ↔ IsKingPerm σ := by
  have forward (τ : Equiv.Perm (Fin n)) (h : IsKingPerm τ) : IsKingPerm (reverseComplement τ) := by
    rw [isKingPerm_iff] at h ⊢
    intro i j hij
    obtain ⟨h₁, h₂⟩ := h j.rev i.rev (rev_adjacent hij)
    constructor
    · intro he
      apply h₁
      simpa only [reverseComplement_apply, Fin.rev_rev] using (rev_adjacent he.symm).symm
    · intro he
      apply h₂
      simpa only [reverseComplement_apply, Fin.rev_rev] using (rev_adjacent he.symm).symm
  exact ⟨fun h => reverseComplement_involutive σ ▸ forward _ h, forward σ⟩

private theorem containsFlatPOPAbove_reverseComplement {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    ContainsFlatPOPAbove (reverseComplement σ) 3 ↔ ContainsFlatPOPBelow σ 0 := by
  rw [ContainsFlatPOPAbove, containsFlatPOPBelow_iff]
  let reflect (f : Fin 4 ↪o Fin n) : Fin 4 ↪o Fin n :=
    OrderEmbedding.ofStrictMono (fun i => (f i.rev).rev) (fun _ _ hij =>
      Fin.rev_lt_rev.mpr (f.strictMono (Fin.rev_lt_rev.mpr hij)))
  have reflect_apply (f : Fin 4 ↪o Fin n) (i : Fin 4) : reflect f i = (f i.rev).rev := rfl
  have h₀ : (0 : Fin 4).rev = 3 := by decide
  have h₃ : (3 : Fin 4).rev = 0 := by decide
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨reflect f, fun m hm => ?_⟩
    have hm' : m.rev ≠ 3 := fun e => hm (by simpa only [Fin.rev_rev, h₃] using congrArg Fin.rev e)
    simpa only [reverseComplement_apply, Fin.rev_lt_rev, reflect_apply, h₀] using hf m.rev hm'
  · rintro ⟨f, hf⟩
    refine ⟨reflect f, fun m hm => ?_⟩
    have hm' : m.rev ≠ 0 := fun e => hm (by simpa only [Fin.rev_rev, h₀] using congrArg Fin.rev e)
    simpa only [reverseComplement_apply, Fin.rev_lt_rev, reflect_apply, Fin.rev_rev, h₃]
      using hf m.rev hm'

/-- **The king generating function avoiding $Q_4$.** Let $A_{P_1}(x, p, q, u, v)$ be the
generating function of king permutations avoiding the flat pattern $P_1$ (label $1$ below labels
$2, 3, 4$), where $x, p, q, u, v$ mark length, ascents, descents, left-to-right maxima and
right-to-left maxima, and let $\bar A_{Q_4}(x, p, q, s, t)$ be the generating function of king
permutations avoiding the flat pattern $Q_4$ (label $4$ above labels $1, 2, 3$), where
$x, p, q, s, t$ mark length, ascents, descents, left-to-right minima and right-to-left minima.
Then $\bar A_{Q_4}(x, p, q, s, t) = A_{P_1}(x, p, q, t, s)$: the coefficient of each power of $x$
in $\bar A_{Q_4}$ is obtained from the corresponding coefficient of $A_{P_1}$ by exchanging the
last two variables.

Source: Dan Li and Sergey Kitaev, *King Permutations and Partially Ordered Patterns*,
INTEGERS 26 (2026), Article A59, Corollary 3. -/
public theorem kingFlatPOPAboveGF_three_eq_rename :
    kingFlatPOPAboveGF 3 =
      PowerSeries.map (MvPolynomial.rename ⇑(Equiv.swap (2 : Fin 4) 3)).toRingHom
        (kingFlatPOPBelowGF 0) := by
  classical
  apply PowerSeries.ext
  intro n
  simp only [kingFlatPOPAboveGF, PowerSeries.coeff_mk, PowerSeries.coeff_map,
    coeff_kingFlatPOPBelowGF, map_sum]
  symm
  refine Finset.sum_equiv reverseComplement ?_ ?_
  · intro σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    change _ ↔ IsKingPerm (reverseComplement σ) ∧ ¬ ContainsFlatPOPAbove (reverseComplement σ) 3
    rw [isKingPerm_reverseComplement, containsFlatPOPAbove_reverseComplement]
  · intro σ _
    have unreverse : Fin.revPerm.trans (reverseComplement σ) = σ.trans Fin.revPerm := by
      ext i
      simp only [Equiv.trans_apply, Fin.revPerm_apply, reverseComplement_apply, Fin.rev_rev]
    have undoPos : Fin.revPerm.trans (Fin.revPerm.trans σ) = σ := by
      ext i
      simp only [Equiv.trans_apply, Fin.revPerm_apply, Fin.rev_rev]
    have hasc : permAscentCount (reverseComplement σ) = permAscentCount σ := by
      change permAscentCount (Fin.revPerm.trans (σ.trans Fin.revPerm)) = _
      rw [permAscentCount_rev]
      simp only [permDescentCount, permAscentCount, Equiv.trans_apply, Fin.revPerm_apply,
        Fin.rev_lt_rev]
    have hdes : permDescentCount (reverseComplement σ) = permDescentCount σ := by
      rw [← permAscentCount_rev, unreverse]
      simp only [permAscentCount, permDescentCount, Equiv.trans_apply, Fin.revPerm_apply,
        Fin.rev_lt_rev]
    have hl : permLeftToRightMinCount (reverseComplement σ) = permRightToLeftMaxCount σ := by
      rw [← permLeftToRightMaxCount_rev]
      simp only [permLeftToRightMinCount, permLeftToRightMaxCount, reverseComplement_apply,
        Equiv.trans_apply, Fin.revPerm_apply, Fin.rev_lt_rev]
    have hr : permRightToLeftMinCount (reverseComplement σ) = permLeftToRightMaxCount σ := by
      have h := permLeftToRightMaxCount_rev (Fin.revPerm.trans σ)
      rw [undoPos] at h
      rw [h]
      simp only [permRightToLeftMinCount, permRightToLeftMaxCount, reverseComplement_apply,
        Equiv.trans_apply, Fin.revPerm_apply, Fin.rev_lt_rev]
    let e : Equiv.Perm (Fin 4) := Equiv.swap 2 3
    have h₀ : e 0 = 0 := by decide
    have h₁ : e 1 = 1 := by decide
    have h₂ : e 2 = 3 := Equiv.swap_apply_left _ _
    have h₃ : e 3 = 2 := Equiv.swap_apply_right _ _
    have rename_X (i : Fin 4) :
        (MvPolynomial.rename ⇑e).toRingHom (MvPolynomial.X i) =
          (MvPolynomial.X (e i) : MvPolynomial (Fin 4) ℤ) :=
      MvPolynomial.rename_X _ _
    change (MvPolynomial.rename ⇑e).toRingHom _ =
      MvPolynomial.X 0 ^ permAscentCount (reverseComplement σ) *
        MvPolynomial.X 1 ^ permDescentCount (reverseComplement σ) *
        MvPolynomial.X 2 ^ permLeftToRightMinCount (reverseComplement σ) *
        MvPolynomial.X 3 ^ permRightToLeftMinCount (reverseComplement σ)
    simp only [map_mul, map_pow, rename_X, h₀, h₁, h₂, h₃, hasc, hdes, hl, hr]
    ac_rfl

end MetaMathlibExt
