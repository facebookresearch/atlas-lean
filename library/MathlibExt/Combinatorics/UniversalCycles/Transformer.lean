/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.UniversalCycles.Packing

/-!
# An edge-disjoint transformer for an elementary corner switch

Vary a third position, opposite the first, along with the second switch. This removes the
otherwise repeated opposite edge on each side, without introducing another jointly switched
window. The two partitions below are partitions of sets, not identities of signed weights.
-/

namespace MathlibExt.Combinatorics.UniversalCycles

private theorem partition_two {V : Type*} [DecidableEq V] {k : ℕ} (f g : Fin (2 * k) ↪ V)
    (hd : Disjoint (cycleCopy f) (cycleCopy g)) :
    HasCyclePartition k (cycleCopy f ∪ cycleCopy g) := by
  classical
  refine ⟨{f, g}, ?_, by simp⟩
  intro a ha b hb hne
  simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with h | h <;> rcases hb with l | l
  · exact (hne (h.trans l.symm)).elim
  · simpa only [h, l] using hd
  · simpa only [h, l] using hd.symm
  · exact (hne (h.trans l.symm)).elim

/-- **Exclusive elementary corner transformer.** For $k\ge2$ one can choose distinct
positions $a,b$ and a set $S$ of $k-2$ other positions among $2k$ positions. Double each
position by a bit. Take the root edges $E_{ij}$ consisting of $S$ at bit zero together with
$(a,i)$ and $(b,j)$. There exists an auxiliary family $T$ for which both
$T\cup\{E_{00},E_{11}\}$ and $T\cup\{E_{01},E_{10}\}$ have edge-disjoint tight double-cycle
decompositions. Every edge of $T$ uses a position outside $S\cup\{a,b\}$.

Source: [S. Glock, D. Kühn, A. Lo and D. Osthus, *The existence of designs via iterative
absorption: hypergraph $F$-designs for arbitrary $F$* (abstract, design and absorption framework;
here: transformers; explicit elementary corner construction)][glockKuhnLoOsthus2023]. -/
public theorem exclusive_corner_template (k : ℕ) (hk : 2 ≤ k) :
    ∃ a b : Fin (2 * k), ∃ S : Finset (Fin (2 * k)), a ≠ b ∧ a ∉ S ∧ b ∉ S ∧ S.card = k - 2 ∧
    ∃ T : Finset (Finset (Fin (2 * k) × Bool)),
      let E := fun i j : Bool ↦ insert (a, i) (insert (b, j) (S.image fun v ↦ (v, false)))
      (∀ e ∈ T, ∃ v ∈ e, v.1 ∉ insert a (insert b S)) ∧
      HasCyclePartition k (T ∪ {E false false, E true true}) ∧
      HasCyclePartition k (T ∪ {E false true, E true false}) := by
  classical
  obtain ⟨a, b, c, e₀, he₀, hab, hac, hbc, ha₀, hb₀, unique, opposite⟩ :=
    tight_double_cycle_switch_sites k hk
  let F := tightDoubleCycle k
  let S := (e₀.erase a).erase b
  let tag (i j : Bool) (u : Fin (2 * k)) := if u = a then i else if u = b ∨ u = c then j else false
  let f (i j : Bool) : Fin (2 * k) ↪ (Fin (2 * k) × Bool) :=
    ⟨fun u ↦ (u, tag i j u), fun _ _ h ↦ congrArg Prod.fst h⟩
  let A (i j : Bool) (e : Finset (Fin (2 * k))) := e.image (f i j)
  have bits {i j u v : Bool} {e z : Finset (Fin (2 * k))} (h : A i j e = A u v z)
      (x : Fin (2 * k)) (hx : x ∈ e) : tag i j x = tag u v x := by
    have hmem : f i j x ∈ A i j e := Finset.mem_image_of_mem _ hx
    obtain ⟨y, _, hy⟩ := Finset.mem_image.mp (h ▸ hmem)
    have hyx : y = x := congrArg Prod.fst hy
    subst y
    exact (congrArg Prod.snd hy).symm
  have separate (i j u v : Bool) (hiu : i ≠ u) (hjv : j ≠ v) :
      Disjoint (cycleCopy (f i j)) (cycleCopy (f u v)) := by
    apply Finset.disjoint_left.mpr
    intro x h₁ h₂
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp h₁
    obtain ⟨z, _, h⟩ := Finset.mem_image.mp h₂
    by_cases ha : a ∈ e
    · exact hiu (by simpa [tag] using bits h.symm a ha)
    · have hc : c ∈ e := by by_contra hc; exact ha ((opposite e he).mpr hc)
      exact hjv (by simpa [tag, Ne.symm hac] using bits h.symm c hc)
  have invariant (e : Finset (Fin (2 * k))) (he : e ∈ F.erase e₀) :
      ({A false false e, A true true e} : Finset _) = {A false true e, A true false e} := by
    obtain ⟨hne, hF⟩ := Finset.mem_erase.mp he
    by_cases ha : a ∈ e
    · have hb : b ∉ e := fun h ↦ hne (unique _ hF ha h)
      have hc := (opposite _ hF).mp ha
      have same (i j u : Bool) : A i j e = A i u e := by
        apply Finset.image_congr
        intro x hx
        have hxb : x ≠ b := fun h ↦ hb (h ▸ hx)
        have hxc : x ≠ c := fun h ↦ hc (h ▸ hx)
        simp [f, tag, hxb, hxc]
      rw [same false false true, same true true false]
    · have same (i j u : Bool) : A i j e = A u j e := by
        apply Finset.image_congr
        intro x hx
        have hxa : x ≠ a := fun h ↦ ha (h ▸ hx)
        simp [f, tag, hxa]
      rw [same false false true, same true true false, Finset.pair_comm]
  let rest (i j u v : Bool) := (F.erase e₀).biUnion fun e ↦ {A i j e, A u v e}
  have restEq : rest false false true true = rest false true true false :=
    Finset.biUnion_congr rfl invariant
  have split (i j u v : Bool) : rest i j u v ∪ {A i j e₀, A u v e₀} =
      cycleCopy (f i j) ∪ cycleCopy (f u v) := by
    have all : (F.biUnion fun e ↦ {A i j e, A u v e}) = cycleCopy (f i j) ∪ cycleCopy (f u v) := by
      ext x
      simp only [cycleCopy, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_union, Finset.mem_image, A, F]
      grind
    rw [← all, ← Finset.insert_erase (show e₀ ∈ F from he₀), Finset.biUnion_insert]
    exact Finset.union_comm _ _
  have hb' : b ∈ e₀.erase a := Finset.mem_erase.mpr ⟨Ne.symm hab, hb₀⟩
  have re : insert a (insert b S) = e₀ := by simp [S, hb', ha₀]
  have root (i j : Bool) :
      A i j e₀ = insert (a, i) (insert (b, j) (S.image fun u ↦ (u, false))) := by
    have core : S.image (f i j) = S.image (fun u ↦ (u, false)) := by
      apply Finset.image_congr
      intro x hx
      obtain ⟨hxb, hinner⟩ := Finset.mem_erase.mp hx
      obtain ⟨hxa, hx₀⟩ := Finset.mem_erase.mp hinner
      have hxc : x ≠ c := fun h ↦ (opposite _ he₀).mp ha₀ (h ▸ hx₀)
      simp [f, tag, hxa, hxb, hxc]
    dsimp only [A]
    rw [← re, Finset.image_insert, Finset.image_insert, core]
    simp [f, tag, Ne.symm hab]
  refine ⟨a, b, S, hab, ?_, ?_, ?_, rest false false true true, ?_, ?_, ?_⟩
  · exact fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl
  · exact Finset.notMem_erase _ _
  · dsimp only [S]
    rw [Finset.card_erase_of_mem hb', Finset.card_erase_of_mem ha₀,
      (tight_double_cycle_parameters k hk).2.1 e₀ he₀]
    omega
  · intro x hx
    obtain ⟨e, he, heq⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨hne, hF⟩ := Finset.mem_erase.mp he
    have hsize := (tight_double_cycle_parameters k hk).2.1
    obtain ⟨z, hz, hnot⟩ := Finset.not_subset.mp (show ¬e ⊆ e₀ from fun h ↦
      hne (Finset.eq_of_subset_of_card_le h ((hsize _ he₀).trans (hsize _ hF).symm).le))
    rcases Finset.mem_insert.mp heq with rfl | h
    · exact ⟨f false false z, Finset.mem_image_of_mem _ hz, re ▸ hnot⟩
    · rw [Finset.mem_singleton.mp h]
      exact ⟨f true true z, Finset.mem_image_of_mem _ hz, re ▸ hnot⟩
  · have h := partition_two _ _ (separate false false true true (by decide) (by decide))
    rw [← split] at h
    simpa only [root] using h
  · have h := partition_two _ _ (separate false true true false (by decide) (by decide))
    rw [← split] at h
    rw [restEq]
    simpa only [root] using h

end MathlibExt.Combinatorics.UniversalCycles
