/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.StirlingLuckyDisplacementCardExtremelyLuckyStirling
import Mathlib.Data.List.GetD
import Mathlib.Data.List.OfFn

/-!
# Stirling permutations with `n` nonzero displacements

For a Stirling permutation, a car has zero displacement exactly when it is lucky, so the
Stirling permutations of order `n` with exactly `n` nonzero displacements are the extremely
lucky ones, which are counted by the Catalan number `catalan n`.

## References

L. Colmenarejo, A. Dawkins, J. Elder, P. E. Harris, K. J. Harry,
S. Kara, D. Smith, and B. E. Tenner, *On the Lucky and Displacement Statistics of
Stirling Permutations*, Journal of Integer Sequences 27 (2024), Article 24.6.7
(arXiv:2403.03280), Corollary 45, a restatement of Corollary 20.
-/

open MathlibExt.Combinatorics.Enumerative.LuckyCarsWanted

namespace MetaMathlibExt

@[expose] public section

namespace StirlingDisplacementNonzeroParts

/-- Each greedy outcome is at least the corresponding preference. -/
private theorem getD_le_getD_parkSpotsFrom {m : ℕ} (l : List (Fin m)) (occ : Finset (Fin m))
    (i : ℕ) (d : Fin m) : l.getD i d ≤ (parkSpotsFrom l occ).getD i d := by
  induction l generalizing occ i with
  | nil => simp [parkSpotsFrom]
  | cons a l ih =>
    cases i with
    | zero => simpa [parkSpotsFrom] using le_nextFreeSpot occ a
    | succ i => simpa [parkSpotsFrom] using ih _ i

/-- A car of a Stirling permutation parks at or after its preferred spot. -/
private theorem le_stirlingParkSpot {n : ℕ} {w : Fin (2 * n) → ℕ}
    (hw : IsStirlingPermutation n w) (i : Fin (2 * n)) : w i ≤ stirlingParkSpot w i := by
  have h := Fin.le_def.mp
    (getD_le_getD_parkSpotsFrom (List.ofFn (stirlingPref w)) ∅ i.val i)
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn] at h
  have hb := Finset.mem_Icc.mp (hw.1 i)
  have hp : (stirlingPref w i).val = w i - 1 := Nat.mod_eq_of_lt (by omega)
  change w i ≤ ((parkSpotsFrom (List.ofFn (stirlingPref w)) ∅).getD i.val i).val + 1
  simp only [Fin.eta] at h
  omega

/-- For a Stirling permutation, the cars with zero displacement are the lucky cars. -/
private theorem card_displacement_ne_zero_eq_iff {n : ℕ} {w : Fin (2 * n) → ℕ}
    (hw : IsStirlingPermutation n w) :
    (Finset.univ.filter fun i => stirlingDisplacement w i ≠ 0).card = n ↔
      (stirlingLuckySet w).card = n := by
  have hzero : (Finset.univ.filter fun i => stirlingDisplacement w i = 0) =
      Finset.univ.filter fun i => stirlingParkSpot w i = w i :=
    Finset.filter_congr fun i _ => by
      have := le_stirlingParkSpot hw i
      unfold stirlingDisplacement
      constructor <;> intro h <;> omega
  have hlucky : (stirlingLuckySet w).card =
      (Finset.univ.filter fun i => stirlingParkSpot w i = w i).card :=
    Finset.card_image_of_injective _ fun _ _ h => Fin.ext (Nat.add_right_cancel h)
  have hsplit := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (fun i => stirlingDisplacement w i = 0)
  rw [hzero, Finset.card_univ, Fintype.card_fin] at hsplit
  rw [hlucky]
  simp only [ne_eq]
  omega

end StirlingDisplacementNonzeroParts

open StirlingDisplacementNonzeroParts in
/-- **Stirling permutations with $n$ nonzero displacements.** For every natural number $n$, the
number of Stirling permutations $w$ of order $n$ in which exactly $n$ cars have nonzero
displacement (equivalently, whose displacement composition $\mathrm{dis}(w)$ has exactly $n$
nonzero parts) is the Catalan number $C_n$.

Source: L. Colmenarejo et al., *On the Lucky and Displacement Statistics of
Stirling Permutations*, Journal of Integer Sequences 27 (2024), Article 24.6.7,
Corollary 45, p. 18 (`jis-2024-24.6.7-cor-45`) (stated there for positive $n$). -/
public theorem card_stirling_displacement_nonzero_parts (n : ℕ) :
    Nat.card {w : Fin (2 * n) → ℕ // IsStirlingPermutation n w ∧
      (Finset.univ.filter fun i => stirlingDisplacement w i ≠ 0).card = n} = catalan n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [catalan_zero, Nat.card_eq_one_iff_unique]
    refine ⟨⟨fun a b => Subtype.ext (funext fun i => absurd i.isLt (by omega))⟩,
      ⟨⟨fun _ => 0, ?_, ?_⟩⟩⟩
    · exact ⟨fun i => absurd i.isLt (by omega), fun v hv => by simp at hv,
        fun v hv => by simp at hv⟩
    · simp
  · rw [← card_extremely_lucky_stirling n hn]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun w =>
      and_congr_right card_displacement_ne_zero_eq_iff)

end

end MetaMathlibExt
