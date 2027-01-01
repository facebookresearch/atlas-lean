/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.GeneralLinearGroup.ElementarySubgroup

/-! # Elementary word lengths under split coefficient maps

Applying a coefficient homomorphism to each transvection leaves the number and
order of factors unchanged, including factors whose coefficient maps to zero.
A ring retraction transports a word back without increasing its length.
-/

public section

open Matrix

namespace Matrix.GeneralLinearGroup

variable {n R S : Type*} [Fintype n] [DecidableEq n] [Ring R] [Ring S]

local notation "Edge" => {ij : n × n // Prod.fst ij ≠ Prod.snd ij}
local notation "entry" => (fun x => elementary (Prod.fst (Subtype.val (Prod.fst x)))
  (Prod.snd (Subtype.val (Prod.fst x))) (Subtype.property (Prod.fst x)) (Prod.snd x))

private theorem map_entries (f : R →+* S) (w : List (Edge × R)) :
    ((w.map fun x => (x.1, f x.2)).map entry).prod =
      mapRingHom f (w.map entry).prod := by
  induction w with
  | nil => exact (map_one _).symm
  | cons a w ih =>
      simp only [List.map_cons, List.prod_cons, ih, map_mul, mapRingHom_elementary]

/-- A ring retraction preserves and reflects realizability by any fixed list of
ordered index pairs. Repeated pairs and positions with zero coefficients are
retained, so the statement concerns actual words, not reduced words. -/
theorem exists_elementary_profile_iff_of_split (f : R →+* S) (r : S →+* R)
    (hr : r.comp f = RingHom.id R) (g : GL n R) (pairs : List Edge) :
    (∃ w : List (Edge × R), w.map Prod.fst = pairs ∧ (w.map entry).prod = g) ↔
    (∃ w : List (Edge × S), w.map Prod.fst = pairs ∧
      (w.map entry).prod = mapRingHom f g) := by
  have hrf : (mapRingHom (n := n) r).comp (mapRingHom f) = MonoidHom.id (GL n R) := by
    rw [← mapRingHom_comp, hr, mapRingHom_id]
  constructor
  · rintro ⟨w, hp, hg⟩
    refine ⟨w.map (fun x => (x.1, f x.2)), ?_, ?_⟩
    · simpa only [List.map_map, Function.comp_def] using hp
    · rw [map_entries, hg]
  · rintro ⟨w, hp, hg⟩
    refine ⟨w.map (fun x => (x.1, r x.2)), ?_, ?_⟩
    · simpa only [List.map_map, Function.comp_def] using hp
    · rw [map_entries, hg]
      exact DFunLike.congr_fun hrf g

private theorem annotate (w : List (GL n R)) (hw : ∀ x ∈ w, x ∈ elementarySet n R) :
    ∃ t : List (Edge × R), t.map entry = w := by
  induction w with
  | nil => exact ⟨[], rfl⟩
  | cons g w ih =>
      obtain ⟨t, ht⟩ := ih (fun x hx => hw x (List.mem_cons.mpr (Or.inr hx)))
      obtain ⟨i, j, h, a, hg⟩ := hw g (by simp)
      exact ⟨(⟨(i, j), h⟩, a) :: t, by simp only [List.map_cons, ht, ← hg]⟩

private theorem mem_entries (t : List (Edge × R)) :
    ∀ x ∈ t.map entry, x ∈ elementarySet n R := by
  intro x hx
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
  exact ⟨a.1.1.1, a.1.1.2, a.1.2, a.2, rfl⟩

/-- A split coefficient map preserves and reflects every exact attainable length
of ordered elementary words, not just existence of an elementary factorization. -/
theorem exists_elementary_list_length_eq_iff_of_split (f : R →+* S) (r : S →+* R)
    (hr : r.comp f = RingHom.id R) (g : GL n R) (k : ℕ) :
    (∃ w : List (GL n R), w.length = k ∧ (∀ x ∈ w, x ∈ elementarySet n R) ∧ w.prod = g) ↔
    (∃ w : List (GL n S), w.length = k ∧ (∀ x ∈ w, x ∈ elementarySet n S) ∧
      w.prod = mapRingHom f g) := by
  constructor
  · rintro ⟨w, hn, hw, hg⟩
    obtain ⟨t, ht⟩ := annotate w hw
    obtain ⟨s, hs, he⟩ := (exists_elementary_profile_iff_of_split f r hr g _).mp
      ⟨t, rfl, by rw [ht, hg]⟩
    refine ⟨s.map entry, ?_, mem_entries s, he⟩
    have heq := congrArg List.length hs
    have htw := congrArg List.length ht
    simp only [List.length_map] at heq htw ⊢
    exact heq.trans (htw.trans hn)
  · rintro ⟨w, hn, hw, hg⟩
    obtain ⟨t, ht⟩ := annotate w hw
    obtain ⟨s, hs, he⟩ := (exists_elementary_profile_iff_of_split f r hr g _).mpr
      ⟨t, rfl, by rw [ht, hg]⟩
    refine ⟨s.map entry, ?_, mem_entries s, he⟩
    have heq := congrArg List.length hs
    have htw := congrArg List.length ht
    simp only [List.length_map] at heq htw ⊢
    exact heq.trans (htw.trans hn)

end Matrix.GeneralLinearGroup
