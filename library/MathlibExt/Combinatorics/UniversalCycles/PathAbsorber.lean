/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.UniversalCycles.PathRuns
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Set.Finite.Basic

/-!
# Absorbing arbitrary prescribed edges into a tight-path partition
-/

namespace MathlibExt.Combinatorics.UniversalCycles

private theorem separated_word {V : Type*} [Infinite V] [DecidableEq V] {r q m : ℕ}
    (hr : 0 < r) (hrq : r ≤ q) (O : Finset V) (F : Fin m → Fin r ↪ V)
    (hF : Function.Injective fun i ↦ Finset.univ.image (F i)) (d : ℕ) (hd : d = 4 * q + 1) :
    ∃ w : ℕ → V, ∃ E : ℕ → Finset V, (∀ s, E s = Finset.univ.image fun j : Fin r ↦ w (s + j.val)) ∧
      (∀ t, Function.Injective fun j : Fin (r + q - 1) ↦ w (t + j.val)) ∧
      (∀ s < m * d, ∀ t < m * d, E s = E t → s = t) ∧
      (∀ i : Fin m, E (i.val * d) = Finset.univ.image (F i)) ∧
      ∀ s < m * d, s % d ≠ 0 → ∃ v ∈ E s, v ∉ O := by
  classical
  let used := O ∪ Finset.univ.biUnion (fun i : Fin m ↦ Finset.univ.image (F i))
  let inst : Infinite {v : V // v ∉ used} := used.finite_toSet.infinite_compl.to_subtype
  let z := (Infinite.natEmbedding {v : V // v ∉ used}).trans
    (Function.Embedding.subtype (fun v : V ↦ v ∉ used))
  have away (i : ℕ) : z i ∉ used := (Infinite.natEmbedding {v : V // v ∉ used} i).property
  have rootUsed (i : Fin m) (j : Fin r) : F i j ∈ used := Finset.mem_union_right _
    (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩)
  let old (s : ℕ) := s / d < m ∧ s % d < r
  let w (s : ℕ) := if h : old s then F ⟨s / d, h.1⟩ ⟨s % d, h.2⟩ else z s
  let E (s : ℕ) := Finset.univ.image fun j : Fin r ↦ w (s + j.val)
  have divmod (s : ℕ) : s / d * d + s % d = s := by rw [Nat.mul_comm, Nat.div_add_mod]
  have no (s : ℕ) (i : Fin m) (j : Fin r) : z s ≠ F i j :=
    fun h ↦ away s (h.symm ▸ rootUsed i j)
  have fresh_unique {s t : ℕ} (hs : ¬old s) (h : w s = w t) : s = t := by
    by_cases ht : old t
    · exact False.elim (no s _ _ (by simpa only [w, hs, ht, ↓reduceDIte] using h))
    · exact z.injective (by simpa only [w, hs, ht, ↓reduceDIte] using h)
  have localEq (s t : ℕ) (hst : s ≤ t) (hts : t < s + 2 * q) (heq : w s = w t) : s = t := by
    by_cases hs : old s
    · by_cases ht : old t
      · have hdiv : s / d = t / d := by
          apply Nat.le_antisymm (Nat.div_le_div_right hst)
          by_contra! h
          have hbig := Nat.mul_le_mul_right d (Nat.succ_le_of_lt h)
          rw [Nat.succ_mul] at hbig
          have hs₁ := divmod s
          have ht₁ := divmod t
          have hs' := hs.2
          omega
        have row : (⟨s / d, hs.1⟩ : Fin m) = ⟨t / d, ht.1⟩ := Fin.ext hdiv
        simp only [w, hs, ht, ↓reduceDIte, row] at heq
        have hrem : s % d = t % d := congrArg Fin.val ((F _).injective heq)
        rw [← divmod s, hdiv, hrem, divmod]
      · exact (fresh_unique ht heq.symm).symm
    · exact fresh_unique hs heq
  have inj (t : ℕ) : Function.Injective fun j : Fin (r + q - 1) ↦ w (t + j.val) := by
    intro a b h
    have ha := a.isLt
    have hb := b.isLt
    rcases le_total a.val b.val with hab | hba
    · exact Fin.ext (by have hh := localEq (t + a.val) (t + b.val) (by omega) (by omega) h; omega)
    · exact Fin.ext (by
        have hh := localEq (t + b.val) (t + a.val) (by omega) (by omega) h.symm; omega)
  have hpos : 0 < d := by omega
  have atRoot (i : Fin m) (j : Fin r) : w (i.val * d + j.val) = F i j := by
    have hj : j.val < d := j.isLt.trans_le (by omega)
    have dh : (i.val * d + j.val) / d = i.val := by
      rw [Nat.mul_comm i.val, Nat.mul_add_div hpos, Nat.div_eq_of_lt hj, Nat.add_zero]
    have mh : (i.val * d + j.val) % d = j.val := by
      rw [Nat.mul_comm i.val, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
    have old' : old (i.val * d + j.val) := by
      dsimp only [old]; rw [dh, mh]; exact ⟨i.isLt, j.isLt⟩
    simp only [w, old', ↓reduceDIte]
    congr 2
    exact Fin.ext (by assumption)
  have root (i : Fin m) : E (i.val * d) = Finset.univ.image (F i) := Finset.image_congr
    fun j _ ↦ atRoot i j
  have fresh (s : ℕ) (h : s % d ≠ 0) : ∃ j : Fin r, ¬old (s + j.val) := by
    by_cases hr' : r ≤ s % d
    · exact ⟨⟨0, hr⟩, fun hh ↦ (by have hf := hh.2; simp only [Nat.add_zero] at hf; omega)⟩
    · let j : Fin r := ⟨r - s % d, by omega⟩
      refine ⟨j, fun hh ↦ ?_⟩
      have hrem : (s + j.val) % d = r := by
        rw [show s + j.val = s / d * d + r by dsimp only [j]; have ht := divmod s; omega,
          Nat.mul_comm (s / d), Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      exact (Nat.not_lt_of_ge (Nat.le_of_eq hrem.symm)) hh.2
  have intersect (s t : ℕ) (hs : s % d ≠ 0) (he : E s = E t) :
      s < t + r ∧ t < s + r := by
    obtain ⟨j, hj⟩ := fresh s hs
    have hm : w (s + j.val) ∈ E s := Finset.mem_image_of_mem _ (Finset.mem_univ j)
    obtain ⟨l, _, h₁⟩ := Finset.mem_image.mp (he ▸ hm)
    have hh := fresh_unique hj h₁.symm
    have hl := l.isLt
    have h' := j.isLt
    omega
  have ordered (s t : ℕ) (hst : s < t) (hts : t < s + r) (he : E s = E t) : False := by
    have hm : w s ∈ E s := Finset.mem_image.mpr ⟨⟨0, hr⟩, Finset.mem_univ _, by simp⟩
    obtain ⟨j, _, hh⟩ := Finset.mem_image.mp (he ▸ hm)
    have hj := j.isLt
    have eq := localEq s (t + j.val) (by omega) (by omega) hh.symm
    omega
  refine ⟨w, E, fun _ ↦ rfl, inj, ?_, root, ?_⟩
  · intro s hs t ht he
    by_cases both : s % d = 0 ∧ t % d = 0
    · let i : Fin m := ⟨s / d,(Nat.div_lt_iff_lt_mul hpos).mpr hs⟩
      let j : Fin m := ⟨t / d,(Nat.div_lt_iff_lt_mul hpos).mpr ht⟩
      have es : s = i.val * d := by have hh := divmod s; dsimp [i]; omega
      have et : t = j.val * d := by have hh := divmod t; dsimp [j]; omega
      have hij := hF ((root i).symm.trans ((es ▸ he).trans (et ▸ root j)))
      exact es.trans ((congrArg (fun v : Fin m ↦ v.val * d) hij).trans et.symm)
    · have close : s < t + r ∧ t < s + r := by
        by_cases hz : s % d = 0
        · exact (intersect t s (fun h ↦ both ⟨hz, h⟩) he.symm).symm
        · exact intersect s t hz he
      by_contra! h
      rcases lt_or_gt_of_ne h with h' | h'
      · exact ordered s t h' close.2 he
      · exact ordered t s h' close.1 he.symm
  · intro s _ hs
    obtain ⟨j, hj⟩ := fresh s hs
    exact ⟨w (s + j.val), Finset.mem_image_of_mem _ (Finset.mem_univ j), fun h ↦ away (s + j.val)
      (by simpa only [w, hj, ↓reduceDIte] using Finset.mem_union_left (Finset.univ.biUnion
        (fun i : Fin m ↦ Finset.univ.image (F i))) h)⟩

/-- **Exclusive absorber for divisible tight-path edge families.** Let $1\le r\le q$, let $H$
be a family of distinct $r$-sets in an infinite vertex set with $q\mid |H|$. Fix a finite
forbidden vertex set $O$. There is a finite family $T$, each edge of which uses a vertex
outside $O$, disjoint from $H$, such that both $T$ and $T\cup H$ are exactly partitionable
into simple tight $r$-uniform paths of $q$ edges. The members of $H$ need not be vertex-disjoint.

Source: [S. Glock, D. Kühn, A. Lo and D. Osthus, *The existence of designs via iterative
absorption: hypergraph $F$-designs for arbitrary $F$* (abstract, design and absorption framework;
here: absorbers; tight-path batch construction)][glockKuhnLoOsthus2023]. -/
public theorem path_divisible_absorber {V : Type*} [Infinite V] [DecidableEq V] {r q : ℕ}
    (hr : 0 < r) (hs : r ≤ q) (H : Finset (Finset V)) (hc : q ∣ H.card)
    (hu : ∀ e ∈ H, e.card = r) (O : Finset V) : ∃ T : Finset (Finset V),
    (∀ e ∈ T, ∃ x ∈ e, x ∉ O) ∧ Disjoint T H ∧
      HasPathPartition r q T ∧ HasPathPartition r q (T ∪ H) := by
  classical
  let m := H.card
  let idx : Fin m ≃ ↥H := Fintype.equivOfCardEq (by simp [m])
  let bij (i : Fin m) : Fin r ≃ ↥(idx i).val :=
    Fintype.equivOfCardEq (by simp [hu _ (idx i).property])
  let F (i : Fin m) := (bij i).toEmbedding.trans (Function.Embedding.subtype (· ∈ (idx i).val))
  have fim (i : Fin m) : Finset.univ.image (F i) = (idx i).val := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨j, h⟩ ↦ h ▸ (bij i j).property, fun h ↦ ⟨(bij i).symm ⟨x, h⟩,
      congrArg Subtype.val ((bij i).apply_symm_apply _)⟩⟩
  have fi : Function.Injective fun i ↦ Finset.univ.image (F i) := fun _ _ h ↦ idx.injective
    (Subtype.ext (by simpa only [fim] using h))
  let d := 4 * q + 1
  let used := O ∪ H.biUnion id
  obtain ⟨w, E, hw, hi, he, hm, hfresh⟩ := separated_word hr hs used F fi d rfl
  let T := ((Finset.range (m * d)).filter (fun t ↦ t % d ≠ 0)).image E
  have hp := marked_window_partitions r q m (by omega) hc w E hw d rfl (fun t _ ↦ hi t) he
  have fresh (e : Finset V) (h : e ∈ T) : ∃ x ∈ e, x ∉ used := by
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp h
    exact hfresh t (Finset.mem_range.mp (Finset.mem_filter.mp ht).1) (Finset.mem_filter.mp ht).2
  have hU : T ∪ H = (Finset.range (m * d)).image E := by
    ext e
    constructor
    · intro h
      rcases Finset.mem_union.mp h with h | h
      · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp h
        exact Finset.mem_image.mpr ⟨t,(Finset.mem_filter.mp ht).1, rfl⟩
      · let i := idx.symm ⟨e, h⟩
        have hh : i.val * d < m * d := Nat.mul_lt_mul_of_pos_right i.isLt (by dsimp [d]; omega)
        exact Finset.mem_image.mpr ⟨_, Finset.mem_range.mpr hh,
          (hm i).trans ((fim i).trans (congrArg Subtype.val (idx.apply_symm_apply _)))⟩
    · intro h
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp h
      by_cases hz : t % d = 0
      · let i : Fin m := ⟨t / d, (Nat.div_lt_iff_lt_mul (by dsimp [d]; omega : 0 < d)).mpr
            (Finset.mem_range.mp ht)⟩
        have eq : t = i.val * d := by
          have hh := Nat.div_add_mod t d; dsimp [i]; rw [Nat.mul_comm]; omega
        apply Finset.mem_union_right
        rw [eq, hm, fim]; exact (idx i).property
      · exact Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨t, Finset.mem_filter.mpr ⟨ht, hz⟩, rfl⟩)
  refine ⟨T, fun e h ↦ ?_, ?_, hp.2, hU ▸ hp.1⟩
  · obtain ⟨x, hx, hn⟩ := fresh e h
    exact ⟨x, hx, fun h ↦ hn (Finset.mem_union_left _ h)⟩
  · apply Finset.disjoint_left.mpr
    intro e hT hH
    obtain ⟨x, hx, hn⟩ := fresh e hT
    exact hn (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e, hH, hx⟩))

end MathlibExt.Combinatorics.UniversalCycles
