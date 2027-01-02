/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.AutomatedReasoning.WordEquationAlgorithms.IndependentWordEquationSystems
import CSLibExt.AutomatedReasoning.CommutingWords

/-!
# Constant-free equations in two unknowns

A constant-free word equation in two unknowns whose sides are different words has only periodic
solutions, over any alphabet: `Equation.isPeriodicSubstitution_of_satisfiedBy`. This is the case
of two words of the defect theorem, a classical result.

This formalisation makes no claim of independence or priority.

## References

* [Š. Holub and J. Žemlička, *Algebraic properties of word equations*
  (§1, p. 1 and §2, p. 2)][holubZemlicka2014equations]
* M. Lothaire, *Combinatorics on Words*, Theorem 1.2.5 and Corollary 1.2.6
-/

public section

namespace Cslib.AutomatedReasoning.ConstantFreeWordEquations

open StringConstraints

-- If a product of images that starts with `σ a` equals one that starts with `σ b`, where `a ≠ b`,
-- then `σ a` and `σ b` commute.
private theorem append_comm_of_append_flatMap_eq {α : Type*} {σ : Fin 2 → List α} {a b : Fin 2}
    {u v : List (Fin 2)} (hab : a ≠ b) (h : σ a ++ u.flatMap σ = σ b ++ v.flatMap σ) :
    σ a ++ σ b = σ b ++ σ a := by
  induction hn : (σ a).length + (σ b).length using Nat.strongRecOn generalizing σ a b u v with
  | _ n ih =>
    wlog hle : (σ a).length ≤ (σ b).length generalizing a b u v
    · exact (this hab.symm h.symm (by omega) (by omega)).symm
    by_cases ha : σ a = []
    · simp [ha]
    -- The shorter image is a prefix of the longer one, say `σ b = σ a ++ z`.
    obtain ⟨z, hb, hu⟩ := levi_of_le h hle
    -- A product of images under `σ` is one under `τ`: write `0` for `a` and `0 1` for `b`.
    let τ : Fin 2 → List α := fun c => if c = 0 then σ a else z
    let φ : Fin 2 → List (Fin 2) := fun c => 0 :: if c = b then [1] else []
    have hφ (w : List (Fin 2)) : (w.flatMap φ).flatMap τ = w.flatMap σ := by
      rw [List.flatMap_assoc]
      refine List.flatMap_congr fun c _ => ?_
      obtain rfl | rfl : c = a ∨ c = b := by omega
      · simp [φ, τ, hab]
      · simp [φ, τ, hb]
    cases u with
    | nil => simp [hb, (List.append_eq_nil_iff.mp hu.symm).1]
    | cons c u =>
      -- The two products under `τ` start with `τ 0` and `τ 1`, which are shorter in total.
      have hτ : τ 0 ++ ((φ c).tail ++ u.flatMap φ).flatMap τ = τ 1 ++ (v.flatMap φ).flatMap τ := by
        rw [hφ v]
        exact (hφ (c :: u)).trans hu
      have hlt : (σ a).length + z.length < n := by
        have := List.length_pos_iff.mpr ha
        rw [← hn, hb, List.length_append]
        omega
      have hz : σ a ++ z = z ++ σ a := ih _ hlt zero_ne_one hτ rfl
      rw [hb, List.append_assoc, ← hz]

-- Two words that satisfy a nontrivial relation commute.
private theorem append_comm_of_flatMap_eq {α : Type*} {σ : Fin 2 → List α} {u v : List (Fin 2)}
    (huv : u ≠ v) (h : u.flatMap σ = v.flatMap σ) : σ 0 ++ σ 1 = σ 1 ++ σ 0 := by
  have hnil {c : Fin 2} (hc : σ c = []) : σ 0 ++ σ 1 = σ 1 ++ σ 0 := by
    obtain rfl | rfl : c = 0 ∨ c = 1 := by omega
    all_goals simp [hc]
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => exact absurd rfl huv
    | cons b v => exact hnil (List.append_eq_nil_iff.mp h.symm).1
  | cons a u ih =>
    cases v with
    | nil => exact hnil (List.append_eq_nil_iff.mp h).1
    | cons b v =>
      obtain rfl | hab := eq_or_ne a b
      · exact ih (fun he => huv (by rw [he])) (List.append_cancel_left h)
      · have hc := append_comm_of_append_flatMap_eq hab h
        obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : a = 0 ∧ b = 1 ∨ a = 1 ∧ b = 0 := by omega
        exacts [hc, hc.symm]

/-- **Periodicity for two unknowns.** Let $u = v$ be a constant-free equation over two
unknowns with $u \ne v$. For any alphabet, if substituting words for the unknowns makes
both sides equal, both words are powers of a single word. The empty word is allowed
as an image and exponents may be zero.

Source: [Š. Holub and J. Žemlička, *Algebraic properties of word equations*
(§1, p. 1 and §2, p. 2)][holubZemlicka2014equations]. -/
theorem Equation.isPeriodicSubstitution_of_satisfiedBy {A : Type*}
    {e : Equation (Fin 2)} {σ : Fin 2 → List A} (hne : ¬ e.IsTrivial) (hs : e.SatisfiedBy σ) :
    IsPeriodicSubstitution σ := by
  -- Both sides consist of unknowns only.
  obtain ⟨u, v, rfl⟩ : ∃ u v, e = ofWords u v := by
    have hinr : Function.Surjective (Sum.inr : Fin 2 → Empty ⊕ Fin 2) := by
      rintro (c | c)
      exacts [c.elim, ⟨c, rfl⟩]
    obtain ⟨u, hu⟩ := List.map_surjective_iff.mpr hinr e.lhs
    obtain ⟨v, hv⟩ := List.map_surjective_iff.mpr hinr e.rhs
    exact ⟨u, v, by rw [ofWords, hu, hv]⟩
  have huv : u ≠ v := by
    rintro rfl
    exact hne rfl
  obtain ⟨w, p, q, hp, hq⟩ := append_comm_iff_exists_flatten_replicate.mp
    (append_comm_of_flatMap_eq huv ((satisfiedBy_ofWords σ u v).mp hs))
  exact ⟨w, Fin.forall_fin_two.mpr ⟨⟨p, hp⟩, q, hq⟩⟩

end Cslib.AutomatedReasoning.ConstantFreeWordEquations
