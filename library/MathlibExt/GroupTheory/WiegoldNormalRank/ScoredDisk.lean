/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.WiegoldNormalRank.OuterCircuit

/-!
# Comparing heights on the actual cut-face words

The outer circle is unchanged by opening pairs on relator rims. It has nontrivial word and
therefore never needs a sign-change estimate. Every other circuit visits a terminal: the only
unselected index on a rim is zero and its successor is a terminal. Along the uncut rim the
arriving letter transports the height; at a cut the discrepancy is precisely the comparison
with the matched terminal.
-/

namespace MathlibExt.GroupTheory.WiegoldNormalRank

open Ribbon Equiv.Perm Monoid.Coprod

variable {n : ℕ} (s r : Fin n → ℕ)

private theorem outer_disjoint (i : Fin n) : outerAt s r i ∉ Set.range (terminalAt s (r := r)) := by
  rintro ⟨⟨t, j⟩, eq⟩
  exact Sum.inr_ne_inl ((borderNames s r).symm.injective eq)

/-- A flat cut circuit has at least two changes of the actual matched height signs. This
assertion does not score the distinguished nonflat outer word or count a zero index as a turn. -/
public theorem cut_rim_disk {G X : Type*} [Group G] [LinearOrder X] (act : G →* X ≃o X)
    (hn : 0 < n) (hr : ∀ i, 1 < r i) (lab : Outside s r → G) (height : Outside s r → X)
    (outer : wordValue lab (outerFace s r) ≠ 1)
    (step : ∀ i j, let d := rimAt s r i j
      act (lab (borderOrder s r d)) (height (borderOrder s r d)) = height d)
    (m : Equiv.Perm (RimJunctures r))
    (ne : ∀ x, height (terminalAt s x) ≠ height (terminalAt s (m x))) :
    let f := terminalAt s (r := r)
    let q := borderOrder s r * extendMate f (terminalAt_inj s r) m
    let sg := rimSigns s r hr (fun x ↦ decide (height (f x) < height (f (m x))))
    ∀ g : List (Outside s r), g ≠ [] → g.Nodup → (∀ z ∈ g, g.formPerm z = q z) →
      wordValue lab g = 1 → 2 ≤ cyclicChanges (g.map sg) := by
  intro f q sg g nonempty nd next flat
  let e := extendMate f (terminalAt_inj s r) m
  let circ := outerFace s r
  have hO := exterior_list s r (fun _ ↦ 0) hn (fun i ↦ (hr i).trans' (by decide))
  have mem (i : Fin n) : outerAt s r i ∈ circ := by simp [circ, outerFace]
  have outerStep (z : Outside s r) (hz : z ∈ circ) : circ.formPerm z = q z := by
    have h := facePerm_on hO.nodup (f := circ) List.mem_cons_self hz
    rw [exterior_successor s r _ hn (fun i ↦ (hr i).trans' (by decide))] at h
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hz)
    change _ = borderOrder s r (extendMate f _ m (outerAt s r i))
    rw [mate_off f _ m (outer_disjoint s r i)]; exact h.symm
  have onRim (z : Outside s r) (hz : z ∈ g) : ∃ i j, z = rimAt s r i j := by
    obtain ⟨u, rfl⟩ := (borderNames s r).symm.surjective z
    rcases u with i | ⟨i, j⟩
    · have hnd := (List.nodup_flatten.mp hO.nodup).1 circ List.mem_cons_self
      exact (nonflat_of_common_dart q lab circ g hnd nd outerStep next _ (mem i) hz outer flat).elim
    · exact ⟨i, j, rfl⟩
  have advance (z : Outside s r) (hz : z ∈ g) : act (lab (q z)) (height (q z)) = height (e z) := by
    change act (lab (borderOrder s r (e z))) (height (borderOrder s r (e z))) = _
    by_cases hit : z ∈ Set.range f
    · obtain ⟨t, rfl⟩ := hit
      rw [show e (f t) = f (m t) from mate_at f _ m t]; exact step _ _
    · rw [show e z = z from mate_off f _ m hit]
      obtain ⟨i, j, rfl⟩ := onRim z hz; exact step i j
  have terminal : ∃ t, f t ∈ g := by
    obtain ⟨z, hz⟩ := List.exists_mem_of_ne_nil _ nonempty
    obtain ⟨i, j, rfl⟩ := onRim z hz
    by_cases pos : 0 < j.val
    · exact ⟨⟨i, ⟨j, pos⟩⟩, hz⟩
    let z₀ : Fin (r i) := ⟨0, Nat.zero_lt_one.trans (hr i)⟩
    have zj : j = z₀ := Fin.ext (by change j.val = 0; omega)
    subst j
    have miss : rimAt s r i z₀ ∉ Set.range f := by
      rintro ⟨⟨k, ⟨t, ht⟩⟩, he⟩
      have eq := Sum.inr_injective ((borderNames s r).symm.injective he)
      obtain rfl : k = i := congrArg Sigma.fst eq
      obtain rfl : t = z₀ := by simpa using eq
      exact (Nat.lt_irrefl 0 ht)
    have hq : q (rimAt s r i z₀) ∈ g := (next _ hz) ▸ List.formPerm_mem_iff_mem.mpr hz
    change borderOrder s r (extendMate f _ m (rimAt s r i z₀)) ∈ g at hq
    rw [mate_off f _ m miss] at hq
    change borderOrder s r ((borderNames s r).symm (.inr ⟨i, z₀⟩)) ∈ g at hq
    rw [borderOrder_step] at hq
    let last := (finRotate (r i)).symm z₀
    have hl : 0 < last.val := by
      change 0 < ((finRotate (r i)).symm ⟨0, _⟩).val
      rw [prev_zero]; change 0 < r i - 1; have h := hr i; omega
    exact ⟨⟨i, ⟨last, hl⟩⟩, hq⟩
  obtain ⟨t, ht⟩ := terminal
  have bit (u : RimJunctures r) : sg (f u) = decide (height (f u) < height (f (m u))) :=
    rimSigns_at s r hr _ u
  apply weak_disk_changes act lab height sg q g nd next flat
  · refine ⟨f t, ht, ?_⟩
    rw [advance _ ht, show e (f t) = f (m t) from mate_at f _ m t]; exact ne t
  · intro z hz isUp
    rw [advance z hz]
    by_cases hit : z ∈ Set.range f
    · obtain ⟨t, rfl⟩ := hit
      rw [bit] at isUp
      rw [show e (f t) = f (m t) from mate_at f _ m t]; exact (of_decide_eq_true isUp).le
    · rw [show e z = z from mate_off f _ m hit]
  · intro z hz isDown
    rw [advance z hz]
    by_cases hit : z ∈ Set.range f
    · obtain ⟨t, rfl⟩ := hit
      rw [bit] at isDown
      rw [show e (f t) = f (m t) from mate_at f _ m t]
      exact le_of_not_gt (of_decide_eq_false isDown)
    · rw [show e z = z from mate_off f _ m hit]

end MathlibExt.GroupTheory.WiegoldNormalRank
