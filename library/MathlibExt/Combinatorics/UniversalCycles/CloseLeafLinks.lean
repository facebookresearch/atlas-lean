/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.UniversalCycles.InducedMenu
public import MathlibExt.Combinatorics.UniversalCycles.AuxiliaryTerminalLoad
public import MathlibExt.Combinatorics.UniversalCycles.LinkLift
import MathlibExt.Combinatorics.UniversalCycles.LinkCapacity
import MathlibExt.Combinatorics.UniversalCycles.WordPartition
import Mathlib.Data.Fintype.Sigma

/-!
# Absorbing each actual leaf residue, with opposite-face counts on the returned words
-/

namespace MathlibExt.Combinatorics.UniversalCycles

/-- **Absorption of a recorded run's actual terminal links.** For $r\ge2$, set aside
a path-partitionable menu in each divisible sheet on $Y$ before running the cuts. Its
auxiliary support has at most $h$ letters and each letter occurs in at most $c$ such
supports. Each menu is universal for divisible residues on its assigned leaf of size
at most $M$, with at most $Q$ owners per leaf. The same words which absorb the actual
remaining links have opposite-face counts bounded by
$(Q+c)\lfloor\binom{M+h}{r}/(r+1)\rfloor$. This includes depth zero and empty sheets.

Source: [S. Glock, F. Joos, D. Kühn and D. Osthus, *Euler tours in hypergraphs*
(arXiv:1808.07720v2, §1.2, Theorem 2, p. 2, target tour problem; here: link paths; terminal
absorption and opposite-word accounting)][glockJoosKuhnOsthus2020]. -/
public theorem absorb_actual_terminal_links {I W : Type*} [Fintype I] [DecidableEq W] {r u L : ℕ}
    (hr : 2 ≤ r) (Y : Finset W) (num : W → ℕ) (key : I → ℕ) (x : I ↪ W)
    (K A : I → Finset (Finset W)) (T : I → Finset W)
    (c : CutLedger r (fun b ↦ cutBlock Y num b 0) (cutCohort Finset.univ key))
    (M Q h a : ℕ) (out : ∀ i, x i ∉ Y) (hosts : ∀ i, K i ⊆ Y.powersetCard r ∧ r + 1 ∣ (K i).card) :
    let leaf := fun i ↦ key i % (2^L)
    let D := fun i ↦ dyadicBlock Y num L (leaf i)
    let H := ownedCones x Finset.univ K \ ownedCones x Finset.univ A
    (∀ i, (D i).card ≤ M ∧ (T i).card ≤ h ∧ A i ⊆ K i ∧
      (∀ e ∈ A i, e ⊆ D i ∪ T i) ∧ HasPathPartition r (r+1) (A i) ∧
      ∀ U ⊆ (D i).powersetCard r, r + 1 ∣ U.card → HasPathPartition r (r+1) (A i ∪ U)) →
    (∀ v, (Finset.univ.filter fun i ↦ v ∈ T i).card ≤ a) →
    (∀ j, (Finset.univ.filter (leaf · = j)).card ≤ Q) →
    c.Valid u L (cutStage L) (fun b ↦ cutBlock Y num b 1)
      (fun b ↦ cutBlock Y num b 1 \ cutBlock Y num b 2) x H →
    ∃ C : I → Finset (Fin (r + (r + 1) - 1) ↪ W),
      (∀ i, (↑(C i) : Set (Fin (r + (r + 1) - 1) ↪ W)).PairwiseDisjoint (pathCopy r (r + 1)) ∧
        (C i).biUnion (pathCopy r (r+1)) = A i ∪ vertexLink (c.state L) (x i)) ∧
      ∀ f : Finset W, f.card = r → (Finset.univ.filter fun j : (i : I) × ↥(C i) ↦
        f ∈ pathCopy r (r+1) (oppositeWord r j.2.val)).card ≤ (Q+a)*((M+h).choose r/(r+1)) := by
  classical
  intro leaf D H menu reuse pop run
  have read (i : I) : vertexLink H (x i) = K i \ A i := by
    change vertexLink (ownedCones x Finset.univ K \ ownedCones x Finset.univ A) (x i) = _
    rw [link_subtract,owned_link_eq (Finset.mem_univ i) (out i)
      (fun j _ _ he ↦ (Finset.mem_powersetCard.mp ((hosts j).1 he)).1),
      owned_link_eq (Finset.mem_univ i) (out i) (fun j _ _ he ↦
        (Finset.mem_powersetCard.mp ((hosts j).1 ((menu j).2.2.1 he))).1)]
  have initial (i : I) : vertexLink H (x i) ⊆ Y.powersetCard r ∧
      r + 1 ∣ (vertexLink H (x i)).card := by
    rw [read,Finset.card_sdiff_of_subset (menu i).2.2.1]
    exact ⟨Finset.sdiff_subset.trans (hosts i).1,Nat.dvd_sub (hosts i).2
      (path_partition_dvd (by omega) (menu i).2.2.2.2.1)⟩
  have atLeaf (i : I) := actual_owner_residue (by omega : 0 < r) Finset.univ Y key num x c H
    (fun j _ ↦ out j) (fun j _ ↦ initial j) run L le_rfl i (Finset.mem_univ _)
  have partition (i : I) := (menu i).2.2.2.2.2 _ (atLeaf i).1 (atLeaf i).2
  choose C sep exactCover using partition
  let J := (i : I) × ↥(C i)
  let p (j : J) := j.2.val
  have area (j : J) : pathCopy r (r+1) (p j) ⊆ (D j.1 ∪ T j.1).powersetCard r := by
    intro e he
    have all := exactCover j.1 ▸ Finset.mem_biUnion.mpr ⟨j.2.val,j.2.property,he⟩
    refine Finset.mem_powersetCard.mpr ⟨?_,(path_window_support (p j) he).2⟩
    rcases Finset.mem_union.mp all with m | s
    · exact (menu j.1).2.2.2.1 e m
    · exact (Finset.mem_powersetCard.mp ((atLeaf j.1).1 s)).1.trans Finset.subset_union_left
  refine ⟨C,fun i ↦ ⟨sep i,exactCover i⟩,?_⟩
  apply auxiliary_terminal_row_load hr Y num L leaf T (fun i ↦ (menu i).1) pop
    (fun i ↦ (menu i).2.1) reuse Finset.univ Sigma.fst p (fun j ↦ oppositeWord r (p j))
    (fun j _ ↦ area j) _ (fun j ↦ oppositeWord_apply r (p j))
  rintro ⟨i,z⟩ ⟨k,w⟩ eq ne; change i = k at eq; subst k
  exact sep i z.property w.property (fun h ↦ ne (congrArg (Sigma.mk i) (Subtype.ext h)))

end MathlibExt.Combinatorics.UniversalCycles
