/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.KinshipCorrectedGeneDiversity
public import Domains.Biology.StatisticalGenetics.Kinship
public import MathlibExt.Probability.FiniteProbability

/-! # Expected offspring inbreeding under independent parental sampling -/

@[expose] public section

namespace MathlibExt.Biology.StatisticalGenetics.Kinship.Pedigree

open Domains.Biology.PopulationGenetics.KinshipCorrectedGeneDiversity
open MathlibExt.Probability.FiniteProbability

variable {m : ℕ} (P : Pedigree m)

/-- Append a child of `a` and `b` as the last individual. The two parents may coincide. -/
def withOffspring (a b : Fin m) : Pedigree (m + 1) where
  parents := Fin.lastCases (some (Fin.cases a.castSucc (fun _ => b.castSucc)))
    (fun i => (P.parents i).map fun g k => (g k).castSucc)
  parents_lt := by
    intro i
    induction i using Fin.lastCases with
    | last =>
      intro g h k
      simp only [Fin.lastCases_last, Option.some.injEq] at h
      subst g
      cases k using Fin.cases
      · exact a.castSucc_lt_last
      · exact b.castSucc_lt_last
    | cast i =>
      intro g h k
      simp only [Fin.lastCases_castSucc, Option.map_eq_some_iff] at h
      obtain ⟨f, hf, rfl⟩ := h
      exact Fin.castSucc_lt_castSucc_iff.mpr (P.parents_lt i f hf k)

private theorem kinship_withOffspring (a b i j : Fin m) :
    (P.withOffspring a b).kinship i.castSucc j.castSucc = P.kinship i j := by
  let Q := P.withOffspring a b
  have hp (x : Fin m) : Q.parents x.castSucc =
      (P.parents x).map (fun g k => (g k).castSucc) := by simp [Q, withOffspring]
  induction hs : i.val + j.val using Nat.strong_induction_on generalizing i j with
  | _ s ih =>
  have ordered (u v : Fin m) (h : u < v) (he : u.val + v.val = s) :
      Q.kinship u.castSucc v.castSucc = P.kinship u v := by
    have h' := Fin.castSucc_lt_castSucc_iff.mpr h
    cases hv : P.parents v with
    | none =>
      rw [Q.kinship_of_lt_of_parents_eq_none h' (by rw [hp, hv]; rfl),
        P.kinship_of_lt_of_parents_eq_none h hv]
    | some g =>
      have hg : Q.parents v.castSucc = some (fun k => (g k).castSucc) := by rw [hp, hv]; rfl
      have recEq (k : Fin 2) := ih (u.val + (g k).val)
        (he ▸ Nat.add_lt_add_left (P.parents_lt v g hv k) u.val) u (g k) rfl
      rw [Q.kinship_of_lt_of_parents_eq_some h' hg, P.kinship_of_lt_of_parents_eq_some h hv,
        recEq 0, recEq 1]
  rcases lt_trichotomy i j with h | rfl | h
  · exact ordered i j h hs
  · cases hi : P.parents i with
    | none =>
      rw [Q.kinship_self_of_parents_eq_none (i := i.castSucc) (by rw [hp, hi]; rfl),
        P.kinship_self_of_parents_eq_none hi]
    | some g =>
      have hg : Q.parents i.castSucc = some (fun k => (g k).castSucc) := by rw [hp, hi]; rfl
      have lt : (g 0).val + (g 1).val < s := by
        rw [← hs]
        exact Nat.add_lt_add (P.parents_lt i g hi 0) (P.parents_lt i g hi 1)
      rw [Q.kinship_self_of_parents_eq_some hg, P.kinship_self_of_parents_eq_some hi,
        ih _ lt _ _ rfl]
  · rw [Q.kinship_comm, P.kinship_comm]
    exact ordered j i h ((Nat.add_comm _ _).trans hs)

/-- The new child's gene-dropping inbreeding is the parents' kinship in the original pedigree,
including self-kinship when `a = b`. -/
theorem inbreeding_withOffspring (a b : Fin m) :
    (P.withOffspring a b).inbreeding (Fin.last m) = P.geneDropKinship a b := by
  have h : (P.withOffspring a b).parents (Fin.last m) =
      some (Fin.cases a.castSucc (fun _ => b.castSucc)) := by simp [withOffspring]
  rw [inbreeding_of_parents_eq_some _ h, geneDropKinship_eq_kinship, geneDropKinship_eq_kinship]
  exact P.kinship_withOffspring a b a b

/-- For a nonempty list of candidates in a fixed pedigree, draw two parents independently
with replacement from the same nonnegative contributions summing to one. The ordered-pair
weights are nonnegative and sum to one. The expected gene-dropping inbreeding of their
child is the double sum of these weights times the original kinships, including the diagonal,
and equals the weighted mean kinship `cᵀ F c`. The explicit size bound records the sampling
convention and already follows from normalization. The identity is derived here.

Source: T. H. E. Meuwissen, "Maximizing the response of selection with a predefined rate of
inbreeding", Journal of Animal Science 75 (1997), 934–940, <https://doi.org/10.2527/1997.754934x>,
abstract (optimal contributions with constrained coancestry) (not read; unverified) -/
theorem expected_offspring_inbreeding {n : ℕ} (_hn : 1 ≤ n) (candidate : Fin n → Fin m)
    (c : Fin n → ℝ) (hc : ∀ i, 0 ≤ c i) (hsum : ∑ i, c i = 1) :
    let F : Matrix (Fin n) (Fin n) ℝ := fun i j => P.geneDropKinship (candidate i) (candidate j)
    let w : Fin n × Fin n → ℝ := fun ij => c ij.1 * c ij.2
    let offspring := fun ij : Fin n × Fin n =>
      (P.withOffspring (candidate ij.1) (candidate ij.2)).inbreeding (Fin.last m)
    (∀ ij, 0 ≤ w ij) ∧ (∑ ij, w ij) = 1 ∧
      expectation w offspring = ∑ i, ∑ j, c i * c j * F i j ∧
      expectation w offspring = weightedMeanKinship c F := by
  intro F w offspring
  have h : expectation w offspring = ∑ i, ∑ j, c i * c j * F i j := by
    simp only [expectation, Fintype.sum_prod_type, w, offspring, inbreeding_withOffspring, F]
  refine ⟨fun ij => mul_nonneg (hc ij.1) (hc ij.2), ?_, h,
    h.trans (weightedMeanKinship_eq_sum c F).symm⟩
  simp only [w, Fintype.sum_prod_type, ← Fintype.sum_mul_sum, hsum, mul_one]

end MathlibExt.Biology.StatisticalGenetics.Kinship.Pedigree
