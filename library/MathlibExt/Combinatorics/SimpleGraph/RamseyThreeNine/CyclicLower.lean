/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.Ramsey
import MathlibExt.Combinatorics.SimpleGraph.RamseyErdosLowerBound
import MathlibExt.Combinatorics.SimpleGraph.RamseyThreeSeven.Realization
import Mathlib.Algebra.Group.Fin.Basic

/-!
# A circulant on thirty-five vertices

The jumps are ±1, ±7, ±11 and ±16 modulo 35. Translation moves a chosen vertex to zero.
The remaining vertices of an independent nine-set would then form an independent eight-set
among the 26 non-neighbors of zero, which the independent-set enumeration excludes.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.SimpleGraph.SmallRamseyNumbersWanted.ThreeSeven.ThreeNine

private def edge (i j : Fin 35) : Bool :=
  [1, 7, 11, 16, 19, 24, 28, 34].contains (i - j).val

private def cyclic : SimpleGraph (Fin 35) where
  Adj i j := edge i j = true
  symm := ⟨by decide +kernel⟩
  loopless := ⟨by decide +kernel⟩

private theorem translate (i j a : Fin 35) : cyclic.Adj (i - a) (j - a) ↔ cyclic.Adj i j := by
  simp [cyclic, edge, sub_sub_sub_cancel_right]

private theorem triangleFree : cyclic.CliqueFree 3 := by
  have h : ∀ i j : Fin 35, edge 0 i → edge 0 j → ¬ edge i j := by decide +kernel
  intro s hs
  obtain ⟨a, b, c, hab, hac, hbc, -⟩ := _root_.SimpleGraph.is3Clique_iff.mp hs
  exact h (b - a) (c - a) (by simpa [cyclic] using (translate a b a).mpr hab)
    (by simpa [cyclic] using (translate a c a).mpr hac) ((translate b c a).mpr hbc)

-- Put the 26 vertices outside the closed neighborhood of zero first.
private def number (i : Fin 35) : ℕ :=
  #[26, 27, 0, 1, 2, 3, 4, 28, 5, 6, 7, 29, 8, 9, 10, 11, 30, 12, 13, 31, 14,
    15, 16, 17, 32, 18, 19, 20, 33, 21, 22, 23, 24, 25, 34][i.val]?.getD 0

private def outside : Finset (Fin 35) := Finset.univ.filter fun i => number i < 26

private def rows : Array ℕ :=
  #[4760130, 9503877, 16926730, 35684628, 4526600, 17827904, 33833121, 2658370,
    8520200, 18892049, 38046210, 8979492, 33562768, 2363393, 9470532, 16860297,
    35817490, 4260100, 17310800, 34867329, 540706, 4268680, 10617873, 20990210,
    42238500, 17372232]

private def numbering : RamseyThreeSeven.Certificate.Labels cyclic outside rows where
  f := ⟨number, show ∀ ⦃i j : Fin 35⦄, number i = number j → i = j by decide +kernel⟩
  codes := by decide +kernel
  adj := by
    change ∀ i ∈ outside, ∀ j ∈ outside, number j < number i →
      (edge i j = true ↔ (rows[number i]?.getD 0).testBit (number j) = true)
    decide +kernel

private theorem small : RamseyThreeSeven.Certificate.indeps rows rows.size 0 8 = [] := by
  decide +kernel

private theorem noNine : cyclicᶜ.CliqueFree 9 := by
  intro s hs
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (hs.card_eq.symm ▸ (by decide : 0 < 9) : 0 < s.card)
  let shift : Fin 35 ↪ Fin 35 := ⟨fun i => i - a, fun _ _ h => sub_left_inj.mp h⟩
  let t := (s.erase a).map shift
  have hsub : t ⊆ outside := by
    have ok : ∀ i : Fin 35, i ≠ 0 → ¬ edge 0 i → number i < 26 := by decide +kernel
    intro i hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
    obtain ⟨hne, hj⟩ := Finset.mem_erase.mp hj
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ok (j - a) (sub_ne_zero.mpr hne) ?_⟩
    intro h
    exact (hs.isClique ha hj hne.symm).2 ((translate a j a).mp (by simpa [cyclic] using h))
  have ht : cyclic.IsIndepSet t := by
    intro i hi j hj hij
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hi
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hj
    exact fun h => (hs.isClique (Finset.mem_of_mem_erase hx) (Finset.mem_of_mem_erase hy)
      (fun he => hij (congrArg shift he))).2 ((translate x y a).mp h)
  have hm := (RamseyThreeSeven.Certificate.sets_exact numbering 8
    (RamseyThreeSeven.Certificate.enc (t.map numbering.f))).mpr
    ⟨t, hsub, ht, by unfold t; rw [Finset.card_map, Finset.card_erase_of_mem ha, hs.card_eq],
      (Finset.equivBitIndices.apply_symm_apply _).symm⟩
  rw [small] at hm
  exact List.not_mem_nil hm

/-- The 35-vertex circulant with jumps ±1, ±7, ±11 and ±16 gives a lower bound of 36
for the classical Ramsey number for triangles and independent nine-sets. -/
theorem lower : 36 ≤ _root_.SimpleGraph.graphRamsey 3 9 := by
  rw [_root_.SimpleGraph.graphRamsey_eq_sInf]
  refine le_csInf (MathlibExt.Combinatorics.RamseyErdosLowerBound.exists_classicalRamsey 3 9)
    fun n hn => ?_
  by_contra! h
  rcases MathlibExt.Combinatorics.RamseyErdosLowerBound.classicalRamsey_mono
      (by omega : n ≤ 35) hn cyclic with ht | hi
  · exact ht.not_cliqueFree triangleFree
  · exact hi.not_cliqueFree noNine

end MathlibExt.Combinatorics.SimpleGraph.SmallRamseyNumbersWanted.ThreeSeven.ThreeNine
