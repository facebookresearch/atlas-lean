/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.ComputationalBiology.ProfileVectorsDeBruijnCardClosedProfilesIsThetaPrime

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Asymptotics.Basic

/-!
# Growth of unrestricted profiles from closed profiles

Append the first `k` letters of a word to close it. The `k` extra grams form the profile
of the last `2 * k` letters of the extended word. Thus to recover the original profile
from the closed profile we need only one of a fixed finite set of corrections.
-/

namespace WantedExt.Biology.ComputationalBiology.ProfileVectorsDeBruijnWanted

open Domains.Biology.ComputationalBiology.ProfileVectorsDeBruijn
open Domains.Biology.ComputationalBiology.ProfileVectorsDeBruijnCardClosedProfilesIsThetaPrime
open Finset

private theorem profiles_univ_subset {α : Type*} [DecidableEq α] [Fintype α] (k N : ℕ) :
    let S := (univ : Finset (Fin (k + 1) → α))
    profiles S N ⊆ Set.image2 (· - ·) (closedProfiles S (N + k)) (profiles S k) := by
  intro S
  rintro _ ⟨x, -, rfl⟩
  let y := Fin.append x (firstNode k N x)
  let z : Fin (k + k) → α := fun i => y ⟨N + i, by omega⟩
  have hy : IsClosedWord k (N + k) y := by
    funext j
    exact (Fin.append_left x (firstNode k N x) ⟨j, by omega⟩).trans
      (Fin.append_right x (firstNode k N x) j).symm
  have hx : ∀ i : Fin N, gram k (N + k) y (Fin.castAdd k i) = gram k N x i := by
    intro i
    funext j
    exact Fin.append_left x (firstNode k N x) ⟨i + j, by omega⟩
  have hz : ∀ i : Fin k, gram k (N + k) y (Fin.natAdd N i) = gram k k z i := by
    intro i
    funext j
    simp only [gram, Fin.val_natAdd, z, Nat.add_assoc]
  refine ⟨_, ⟨y, fun _ => mem_univ _, hy, rfl⟩, _, ⟨z, fun _ => mem_univ _, rfl⟩, ?_⟩
  funext s
  simp only [Pi.sub_apply, restrictedProfile, profile, Finset.card_filter, Fin.sum_univ_add,
    hx, hz, Nat.cast_add, add_sub_cancel_right]

/-- **Order of growth for unrestricted ℓ-grams** (Kiah, Puleo and Milenkovic, Theorem 3.3 and
Corollary 3.4 for `S = ⟦q⟧ ^ ℓ`). Let `q ≥ 1` and `k` be natural numbers and let `S` be the set of
all `(k + 1)`-grams over `Fin q`. Then the numbers `|p𝓠(n;q,ℓ)|` and `|p𝓠̄(n;q,ℓ)|` of profile
vectors of all words and of closed words of length `n` are both
`Θ'(n ^ (q ^ ℓ - q ^ (ℓ - 1)))` for `ℓ = k + 1`.

Source: H. M. Kiah, G. J. Puleo and O. Milenkovic, "Codes for DNA Sequence Profiles",
arXiv:1502.00517 (2015), Theorem 3.3 and Corollary 3.4. -/
public theorem card_profiles_univ_isThetaPrime (q k : ℕ) (hq : 0 < q) :
    IsThetaPrime (k + 1)
        (fun n => ((profiles (Finset.univ : Finset (Fin (k + 1) → Fin q)) (n - k)).ncard : ℝ))
        (fun n => (n : ℝ) ^ (q ^ (k + 1) - q ^ k)) ∧
      IsThetaPrime (k + 1)
        (fun n =>
          ((closedProfiles (Finset.univ : Finset (Fin (k + 1) → Fin q)) (n - k)).ncard : ℝ))
        (fun n => (n : ℝ) ^ (q ^ (k + 1) - q ^ k)) := by
  have : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  let S := (univ : Finset (Fin (k + 1) → Fin q))
  let d := q ^ (k + 1) - q ^ k
  have hd : S.card - (nodes S).card = d := by
    simpa only [Fintype.card_fin] using card_univ_sub_card_nodes_univ (α := Fin q) (k := k)
  have hclosed := card_closedProfiles_isThetaPrime S univ_nonempty isStronglyConnected_univ
  rw [hd] at hclosed
  have hfin (N : ℕ) : (profiles S N).Finite :=
    (Set.finite_range (restrictedProfile S N)).subset fun _ ⟨x, _, hx⟩ => ⟨x, hx⟩
  have hsub (N : ℕ) : closedProfiles S N ⊆ profiles S N :=
    fun _ ⟨x, hx, _, hp⟩ => ⟨x, hx, hp⟩
  refine ⟨⟨?_, ?_⟩, hclosed⟩
  · have hshift : Asymptotics.IsBigO Filter.atTop (fun n : ℕ => ((n + k : ℕ) : ℝ) ^ d)
        (fun n => (n : ℝ) ^ d) := by
      refine Asymptotics.isBigO_iff.mpr ⟨2 ^ d, ?_⟩
      filter_upwards [Filter.eventually_ge_atTop k] with n hn
      simp only [Real.norm_eq_abs, abs_pow, Nat.abs_cast, ← mul_pow]
      apply pow_le_pow_left₀ (Nat.cast_nonneg _)
      rw [two_mul, Nat.cast_add]
      exact add_le_add_right (Nat.cast_le.mpr hn) _
    apply Asymptotics.IsBigO.trans _ ((hclosed.1.comp_tendsto
      (Filter.tendsto_add_atTop_nat k)).trans hshift)
    refine Asymptotics.isBigO_iff.mpr ⟨(profiles S k).ncard, ?_⟩
    filter_upwards [Filter.eventually_ge_atTop k] with n hn
    have hf := (hfin n).subset (hsub n)
    have hs := profiles_univ_subset (α := Fin q) k (n - k)
    rw [Nat.sub_add_cancel hn] at hs
    have hle := (Set.ncard_le_ncard hs (hf.image2 _ (hfin k))).trans
      (Set.ncard_image2_le hf (hfin k))
    simp only [Function.comp_apply, Nat.add_sub_cancel, Real.norm_natCast, mul_comm]
    exact_mod_cast hle
  · obtain ⟨L, hL, c, hc, h⟩ := hclosed.2
    refine ⟨L, hL, c, hc, ?_⟩
    filter_upwards [h] with n hn
    exact fun hdiv => (hn hdiv).trans (Nat.cast_le.mpr
      (Set.ncard_le_ncard (hsub _) (hfin _)))

end WantedExt.Biology.ComputationalBiology.ProfileVectorsDeBruijnWanted
