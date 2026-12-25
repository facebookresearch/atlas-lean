/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.UnitMultipleIntervalRecognition.Core
public import CSLibExt.Computability.Complexity.Karp.MonotoneThreeSat
public import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FinCases

/-!
# Variable and clause cycles for monotone triples

Use two copies of each occurrence so that every variable cycle has at least two sites.
Only occurrences, not the possibly much larger declared variable set, are enumerated.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.UnitMultipleIntervalRecognition.Switch

open MonotoneThreeSat (MonotoneThreeSatInstance MonotoneThreeSatFeasible)

/-- An instance of monotone 3-SAT, including its declared variable bound. -/
abbrev Source := MonotoneThreeSatInstance

/-- The six sites per clause, indexed by row, column, and copy. -/
abbrev Site (a : Source) := Fin a.2.length × Fin 3 × Bool

variable (a : Source)

/-- The literal at a site, defaulting to `(0, false)` if a malformed row is too short. -/
def literal (s : Site a) : ℕ × Bool := a.2[s.1.val].getD s.2.1.val (0, false)

/-- Position of a site in row-major order, with the two copies consecutive. -/
def rank (s : Site a) : ℕ := 6 * s.1.val + 2 * s.2.1.val + s.2.2.toNat

/-- The cyclic order on the occurrences of one variable, with both copies included. -/
def Next (s t : Site a) : Prop :=
  (literal a s).1 = (literal a t).1 ∧ s ≠ t ∧
  ∀ u, (literal a u).1 = (literal a s).1 →
    ¬(if rank a s < rank a t then rank a s < rank a u ∧ rank a u < rank a t
      else rank a s < rank a u ∨ rank a u < rank a t)

private theorem rank_inj : Function.Injective (rank a) := by
  rintro ⟨s, i, b⟩ ⟨t, j, c⟩ h
  cases b <;> cases c <;> simp [rank, Fin.ext_iff] at h ⊢ <;> omega

private theorem next_exists (s : Site a) : ∃ t, Next a s t := by
  classical
  let X := Finset.univ.filter fun t => (literal a s).1 = (literal a t).1
  have mem (t : Site a) : t ∈ X ↔ (literal a s).1 = (literal a t).1 := by simp [X]
  let Y := X.filter fun t => rank a s < rank a t
  by_cases h : Y.Nonempty
  · obtain ⟨t, ht, hmin⟩ := Y.exists_min_image (rank a) h
    obtain ⟨ht, hlt⟩ := Finset.mem_filter.mp ht
    refine ⟨t, (mem t).mp ht, fun he => (ne_of_lt hlt) (congrArg (rank a) he), fun u hu => ?_⟩
    rw [ite_eq_left hlt]
    exact fun hh => hh.2.not_ge (hmin u (Finset.mem_filter.mpr ⟨(mem u).mpr hu.symm, hh.1⟩))
  have hle (t) (ht : t ∈ X) : rank a t ≤ rank a s :=
    le_of_not_gt fun hh => h ⟨t, Finset.mem_filter.mpr ⟨ht, hh⟩⟩
  obtain ⟨t, ht, hmin⟩ := X.exists_min_image (rank a) ⟨s, (mem s).mpr rfl⟩
  refine ⟨t, (mem t).mp ht, ?_, fun u hu => ?_⟩
  · rintro rfl
    let u : Site a := (s.1, s.2.1, !s.2.2)
    have hu : u ∈ X := (mem u).mpr rfl
    have eq := rank_inj a (le_antisymm (hmin u hu) (hle u hu))
    exact Bool.not_ne_self _ (congrArg (fun p : Site a => p.2.2) eq.symm)
  · rw [ite_eq_right (hle t ht).not_gt]
    have hm := (mem u).mpr hu.symm
    exact not_or.mpr ⟨(hle u hm).not_gt, (hmin u hm).not_gt⟩

private theorem next_unique {s t u : Site a} (h : Next a s t) (g : Next a s u) : t = u := by
  have h₁ := h.2.2 u g.1.symm
  have h₂ := g.2.2 t h.1.symm
  have ht := (rank_inj a).ne h.2.1
  have hu := (rank_inj a).ne g.2.1
  apply rank_inj a
  split_ifs at * <;> omega

private theorem prev_unique {s t u : Site a} (h : Next a s u) (g : Next a t u) : s = t := by
  have h₁ := h.2.2 t (g.1.trans h.1.symm)
  have h₂ := g.2.2 s (h.1.trans g.1.symm)
  have hs := (rank_inj a).ne h.2.1
  have ht := (rank_inj a).ne g.2.1
  apply rank_inj a
  split_ifs at * <;> omega

/-- Immediate cyclic succession on each variable's sites is a permutation. -/
theorem cycle : ∃ p : Equiv.Perm (Site a), ∀ s t, p s = t ↔ Next a s t := by
  choose f hf using next_exists a
  have hi : Function.Injective f := by
    intro s t h
    exact prev_unique a (hf s) (by rw [h]; exact hf t)
  refine ⟨Equiv.ofBijective f ⟨hi, Finite.surjective_of_injective hi⟩, fun s t => ?_⟩
  change f s = t ↔ Next a s t
  exact ⟨fun h => h ▸ hf s, fun h => next_unique a (hf s) h⟩

/-- Variable cycles in occurrence order and clause cycles on the three columns. -/
noncomputable def network : Wiring (Site a) where
  var := (cycle a).choose
  step := Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr (finRotate 3) (Equiv.refl _))
  bad := fun s => !(literal a s).2
  moves := fun s h => (((cycle a).choose_spec s s).mp h).2.1 rfl

/-- The variable successor is characterized by the cyclic order on sites. -/
theorem var_iff (s t : Site a) : (network a).var s = t ↔ Next a s t :=
  (cycle a).choose_spec s t

private theorem consistent (b : Site a → Bool) (hb : ∀ s, b s = b ((network a).var s))
    {s t : Site a} (he : (literal a s).1 = (literal a t).1) : b s = b t := by
  have forward (n : ℕ) (x y : Site a) (hn : rank a y - rank a x = n)
      (hle : rank a x ≤ rank a y) (hv : (literal a x).1 = (literal a y).1) : b x = b y := by
    induction n using Nat.strong_induction_on generalizing x with
    | ind n ih =>
      rcases hle.eq_or_lt with eq | lt
      · exact congrArg b (rank_inj a eq)
      let z := (network a).var x
      have hz : Next a x z := (var_iff a x z).mp rfl
      have hny := hz.2.2 y hv.symm
      have hxz : rank a x < rank a z := by split at hny <;> omega
      rw [ite_eq_left hxz] at hny
      have hzy : rank a z ≤ rank a y := by omega
      exact (hb x).trans (ih (rank a y - rank a z) (by omega) z rfl hzy (hz.1.symm.trans hv))
  rcases le_total (rank a s) (rank a t) with h | h
  · exact forward _ s t rfl h he
  · exact (forward _ t s rfl h he.symm).symm

private theorem columns (j k : Fin 3) :
    k = j ∨ k = finRotate 3 j ∨ k = finRotate 3 (finRotate 3 j) := by
  revert j k
  decide

private theorem lit_eq (h : MonotoneThreeSat.WellFormed a) (i : Fin a.2.length)
    (j : Fin 3) (b : Bool) : literal a (i, j, b) =
      a.2[i.val][j.val]'(by rw [(h _ (List.getElem_mem i.isLt)).1]; exact j.isLt) := by
  have hj : j.val < a.2[i.val].length := by rw [(h _ (List.getElem_mem i.isLt)).1]; exact j.isLt
  simp [literal, List.getD_eq_getElem?_getD, hj]

/-- A well-formed monotone triple formula is feasible precisely when its switches have
consistent choices breaking every clause cycle. -/
theorem source_iff (h : MonotoneThreeSat.WellFormed a) :
    Accepts (network a) ↔ MonotoneThreeSatFeasible a := by
  classical
  constructor
  · rintro ⟨b, hb, ok⟩
    let value (n : ℕ) := decide (∃ x, (literal a x).1 = n ∧ b x = true)
    have val (s : Site a) : value (literal a s).1 = b s := by
      rw [Bool.eq_iff_iff]
      simp only [value, decide_eq_true_eq]
      exact ⟨fun ⟨t, he, ht⟩ => (consistent a b hb he).symm.trans ht,
        fun hs => ⟨s, rfl, hs⟩⟩
    refine ⟨List.ofFn (fun n : Fin a.1 => value n.val), List.length_ofFn, ?_⟩
    intro c hc
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
    let K := {s : Site a | s.1 = ⟨i, hi⟩}
    obtain ⟨⟨u, j, bit⟩, hu, hj⟩ := ok K ⟨(⟨i, hi⟩, 0, false), rfl⟩ (fun _ h' => h')
    change u = ⟨i, hi⟩ at hu
    subst u
    let s : Site a := (⟨i, hi⟩, j, bit)
    have hm : literal a s ∈ a.2[i] := by
      unfold s
      rw [lit_eq a h]
      exact List.getElem_mem _
    have hn := (h _ (List.getElem_mem hi)).2.1 _ hm
    refine ⟨literal a s, hm, ?_⟩
    change b s ≠ !(literal a s).2 at hj
    change (List.ofFn _).getD (literal a s).1 false = (literal a s).2
    simpa [List.getD_eq_getElem?_getD, hn, val, Bool.eq_not_iff] using hj
  · rintro ⟨bs, _, hs⟩
    let b (s : Site a) := bs.getD (literal a s).1 false
    refine ⟨b, fun s => ?_, ?_⟩
    · exact congrArg (fun n => bs.getD n false) ((var_iff a _ _).mp rfl).1
    intro K hK closed
    obtain ⟨⟨i, j, bit⟩, hx⟩ := hK
    obtain ⟨l, hl, he⟩ := hs _ (List.getElem_mem i.isLt)
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hl
    have hk' : k < 3 := by rwa [← (h _ (List.getElem_mem i.isLt)).1]
    refine ⟨(i, ⟨k, hk'⟩, bit), ?_, ?_⟩
    · rcases columns j ⟨k, hk'⟩ with e | e | e
      · rw [e]; exact hx
      · rw [e]; exact closed _ hx
      · rw [e]; exact closed _ (closed _ hx)
    · change bs.getD (literal a (i, ⟨k, hk'⟩, bit)).1 false ≠ !(literal a (i, ⟨k, hk'⟩, bit)).2
      rw [lit_eq a h, Ne, Bool.eq_not_iff, not_not]
      exact he

end MetaMathlibExt.Complexity.NPComplete.UnitMultipleIntervalRecognition.Switch
