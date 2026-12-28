/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.WiegoldNormalRank.VertexSplits

/-!
# Opening every matched pair at once

Choose one representative of each two-element orbit. The new face successor exchanges the
outgoing continuations precisely at those two terminals, leaves every other dart alone, and
raises the vertex count by half the number of terminals.
-/

namespace MathlibExt.GroupTheory.WiegoldNormalRank.Ribbon

open Equiv Equiv.Perm MetaMathlibExt

variable {D T : Type*} [DecidableEq D] [Fintype D] [Fintype T]

/-- The face permutation after cutting all the specified pairs. The exact count is doubled
to avoid division. This construction allows the resulting map to have several components. -/
public theorem cut_matching (p : Perm D) (es : List (Band D)) (f : T → D)
    (hf : Function.Injective f)
    (m : Perm T) (hm : Function.Involutive m) (hn : ∀ x, m x ≠ x)
    (hvertex : ∀ x y, (pairing es * p).SameCycle (f x) (f y) ↔ y = x ∨ y = m x) :
    ∃ q : Perm D, (∀ x, q (f x) = p (f (m x))) ∧ (∀ d, d ∉ Set.range f → q d = p d) ∧
      2 * cycleQuotientCount (pairing es * q) =
        2 * cycleQuotientCount (pairing es * p) + Fintype.card T := by
  classical
  let rank := Fintype.equivFin T
  let low (x : T) := rank x < rank (m x)
  have flip (x : T) : low (m x) ↔ ¬low x := by
    change rank (m x) < rank (m (m x)) ↔ ¬rank x < rank (m x)
    rw [hm, not_lt]
    exact lt_iff_le_and_ne.trans (and_iff_left (rank.injective.ne (hn x)))
  let S := Finset.univ.filter low
  let reps := S.toList
  have mem (x : T) : x ∈ reps ↔ low x := by simp [reps, S]
  let band (x : T) : Band D := ⟨(f x, f (m x)), hf.ne (hn x).symm⟩
  let cs := reps.map band
  let v := pairing es * p
  have nod := S.nodup_toList
  have unique (x y : T) (hx : x ∈ reps) (hy : y ∈ reps) (hxy : x ≠ y) :
      ¬v.SameCycle (f x) (f y) := by
    intro h
    rcases (hvertex x y).mp h with eq | rfl
    · exact hxy eq.symm
    · exact ((flip x).mp ((mem _).mp hy)) ((mem _).mp hx)
  have dis : cs.Pairwise (fun e g ↦ ¬v.SameCycle e.val.1 g.val.1) := by
    apply List.pairwise_map.mpr
    apply List.pairwise_iff_get.mpr
    exact fun i j hij ↦ unique _ _ (reps.get_mem i) (reps.get_mem j)
      ((List.nodup_iff_injective_get.mp nod).ne hij.ne)
  have pair (e : Band D) (he : e ∈ cs) : v.SameCycle e.val.1 e.val.2 := by
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp he
    exact (hvertex x (m x)).mpr (Or.inr rfl)
  have endsOn (e : Band D) (he : e ∈ cs) {d : D} (hd : d ∈ ends e) : v.SameCycle e.val.1 d := by
    simp only [ends, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · exact SameCycle.refl _ _
    · exact pair e he
  have sep : Separate cs := by
    apply List.pairwise_iff_get.mpr
    intro i j hij
    refine List.disjoint_left.mpr (fun {d} hi hj ↦ ?_)
    exact (dis.rel_get_of_lt hij)
      ((endsOn _ (cs.get_mem i) hi).trans (endsOn _ (cs.get_mem j) hj).symm)
  have edge (x : T) (hx : low x) :=
    pairing_pair sep (List.mem_map_of_mem ((mem x).mpr hx) : band x ∈ cs)
  have twice : 2 * cs.length = Fintype.card T := by
    have count : S.card = (Finset.univ.filter fun x ↦ ¬low x).card := by
      apply Finset.card_bij (fun d _ ↦ m d)
      · intro d hd
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          fun h ↦ (flip d).mp h (Finset.mem_filter.mp hd).2⟩
      · exact fun _ _ _ _ eq ↦ m.injective eq
      · intro d hd
        exact ⟨m d, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (flip d).mpr (Finset.mem_filter.mp hd).2⟩, hm d⟩
    have total := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset T)) (p := low)
    change S.card + _ = _ at total
    simp only [cs, reps, List.length_map, Finset.length_toList, Finset.card_univ] at *
    omega
  have sw : switches cs = (pairing cs).symm := (inv_inv (switches cs)).symm
  refine ⟨p * switches cs, fun x ↦ ?_, fun d hd ↦ ?_, ?_⟩
  · change p (switches cs (f x)) = _
    rw [sw]
    apply congrArg p
    apply (pairing cs).symm_apply_eq.mpr
    by_cases hx : low x
    · exact (edge x hx).2.symm
    · have h := (edge (m x) ((flip x).mpr hx)).1
      change pairing cs (f (m x)) = f (m (m x)) at h
      rwa [hm, eq_comm] at h
  · change p (switches cs d) = _
    rw [sw]; apply congrArg p; apply (pairing cs).symm_apply_eq.mpr
    apply Eq.symm (pairing_outside cs ?_)
    intro e he hd'
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp he
    rcases (show d = f x ∨ d = f (m x) by simpa [band, ends] using hd') with rfl | rfl <;>
      exact hd ⟨_, rfl⟩
  · rw [← mul_assoc, split_vertex_count _ _ pair dis]
    change 2 * (cycleQuotientCount v + cs.length) = 2 * cycleQuotientCount v + _
    omega

end MathlibExt.GroupTheory.WiegoldNormalRank.Ribbon
