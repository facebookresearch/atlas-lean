/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.SocialChoice.PhantomMedian
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! # Unanimity and small converses for phantom medians -/

open MathlibExt.GameTheory.FacilityLocation (median)

@[expose] public section

namespace MathlibExt.GameTheory.SocialChoice.PhantomMedian

/-- One available ordinal report for any peak, by negative absolute distance.
This witnesses richness of the full domain; strategy-proofness of the phantom
rule does not restrict the electorate to these symmetric reports.

Source: Schummer and Vohra, *Mechanism Design without Money*, §10.2,
proof of Lemma 10.1 and Fig. 10.1. -/
noncomputable def symmetricReport {a b : ℝ} (p : Set.Icc a b) : OrdinalSinglePeaked a b where
  order := Preorder.lift (fun x : Set.Icc a b => -|(x : ℝ) - (p : ℝ)|)
  total := ⟨fun _ _ => le_total _ _⟩
  peak := p
  lt_of_lt_of_le_peak := by
    intro x y hxy hy
    change (x : ℝ) < (y : ℝ) at hxy
    change (y : ℝ) ≤ (p : ℝ) at hy
    change -|(x : ℝ) - (p : ℝ)| < -|(y : ℝ) - (p : ℝ)|
    rw [abs_of_nonpos (sub_nonpos.mpr (hxy.le.trans hy)), abs_of_nonpos (sub_nonpos.mpr hy)]
    linarith
  lt_of_peak_le_of_lt := by
    intro x y hx hxy
    change (p : ℝ) ≤ (x : ℝ) at hx
    change (x : ℝ) < (y : ℝ) at hxy
    change -|(y : ℝ) - (p : ℝ)| < -|(x : ℝ) - (p : ℝ)|
    rw [abs_of_nonneg (sub_nonneg.mpr (hx.trans hxy.le)), abs_of_nonneg (sub_nonneg.mpr hx)]
    linarith

/-- A unanimous rule is onto the full interval: choose a common report with the
prescribed peak. This implication does not need strategy-proofness.

Source: Schummer and Vohra, *Mechanism Design without Money*, §10.2, Lemma 10.1. -/
theorem surjective_of_unanimous {n : ℕ} {a b : ℝ}
    {f : OrdinalSinglePeaked.Rule (Fin (n + 1)) a b}
    (h : OrdinalSinglePeaked.Rule.IsUnanimous f) : Function.Surjective f :=
  fun p => ⟨fun _ => symmetricReport p, h _ p (fun _ => rfl)⟩

/-- Each phantom median is onto, even when all phantoms are the same endpoint.

Source: Schummer and Vohra, *Mechanism Design without Money*, §10.2.1, Theorem 10.2. -/
theorem rule_surjective {n : ℕ} {a b : ℝ} (y : Fin n → Set.Icc a b) :
    Function.Surjective (rule y) := surjective_of_unanimous (rule_isUnanimous y)

private theorem replacement_at_outcome {n : ℕ} {a b : ℝ}
    {f : OrdinalSinglePeaked.Rule (Fin (n + 1)) a b}
    (h : OrdinalSinglePeaked.Rule.IsStrategyProof f)
    (P Q : Fin (n + 1) → OrdinalSinglePeaked a b) (i : Fin (n + 1))
    (he : ∀ j, j ≠ i → P j = Q j) (hpeak : (Q i).peak = f P) : f Q = f P := by
  by_contra hn
  have hp : f Q ≠ (Q i).peak := by rwa [hpeak]
  exact h Q i P (fun j hj => (he j (Set.mem_compl_singleton_iff.mp hj)).symm)
    (hpeak ▸ (Q i).lt_peak hp)

/-- Strategy-proofness and ontoness imply unanimity on the full ordinal domain.

Source: Schummer and Vohra, *Mechanism Design without Money*, §10.2, Lemma 10.1.

Start from a profile attaining `p` and replace the reports one at a time. Each
new true report peaks at `p`, so it cannot admit a profitable return to the old one. -/
theorem unanimous_of_surjective_strategyProof {n : ℕ} {a b : ℝ}
    {f : OrdinalSinglePeaked.Rule (Fin (n + 1)) a b}
    (h : OrdinalSinglePeaked.Rule.IsStrategyProof f) (ho : Function.Surjective f) :
    OrdinalSinglePeaked.Rule.IsUnanimous f := by
  intro P p hp
  obtain ⟨Q, hQ⟩ := ho p
  let mixed (s : Finset (Fin (n + 1))) : Fin (n + 1) → OrdinalSinglePeaked a b :=
    fun j => if j ∈ s then P j else Q j
  have hr (s : Finset (Fin (n + 1))) : f (mixed s) = p := by
    induction s using Finset.induction_on with
    | empty => simpa [mixed] using hQ
    | @insert i s _ hs =>
      have he : f (mixed (insert i s)) = f (mixed s) := by
        apply replacement_at_outcome h _ _ i
        · intro j hj
          simp [mixed, hj]
        · simpa [mixed, hs] using hp i
      exact he.trans hs
  simpa [mixed] using hr Finset.univ

/-- One voter needs no phantom: every strategy-proof onto rule over the full
ordinal domain chooses the reported peak. Anonymity is automatic for one voter.

Source: Schummer and Vohra, *Mechanism Design without Money*, §10.2.1, Theorem 10.2.

Unanimity applies to every singleton profile. -/
theorem one_voter_converse {a b : ℝ} (f : OrdinalSinglePeaked.Rule (Fin 1) a b)
    (h : OrdinalSinglePeaked.Rule.IsStrategyProof f) (ho : Function.Surjective f) :
    ∃ y : Fin 0 → Set.Icc a b, f = rule y := by
  let y : Fin 0 → Set.Icc a b := Fin.elim0
  refine ⟨y, funext ?_⟩
  intro P
  have hP (i : Fin 1) : (P i).peak = (P 0).peak := by rw [Subsingleton.elim i 0]
  exact (unanimous_of_surjective_strategyProof (n := 0) h ho P _ hP).trans
    ((rule_isUnanimous y P _ hP).symm)

/-- The amended median for two voters clamps the phantom between the two peaks.
This includes equal peaks, a phantom at an endpoint, and either ordering of voters.

Source: Schummer and Vohra, *Mechanism Design without Money*, §10.2.1, Theorem 10.2.

A threshold must be met by at least two of the three ballots. -/
theorem amended_median_two (x : Fin 2 → ℝ) (y : ℝ) :
    median (Fin.append x (fun _ : Fin 1 => y)) =
      max (min (x 0) (x 1)) (min (max (x 0) (x 1)) y) := by
  apply eq_of_forall_le_iff
  intro z
  rw [le_amended_median_iff]
  have hx : upperCount x z = (if z ≤ x 0 then 1 else 0) + (if z ≤ x 1 then 1 else 0) :=
    Fin.sum_univ_two (fun i => if z ≤ x i then (1 : ℕ) else 0)
  have hy : upperCount (fun _ : Fin 1 => y) z = if z ≤ y then 1 else 0 :=
    Fin.sum_univ_one (fun _ => if z ≤ y then (1 : ℕ) else 0)
  rw [hx, hy]
  simp only [le_max_iff, le_min_iff]
  by_cases h₀ : z ≤ x 0 <;> by_cases h₁ : z ≤ x 1 <;> by_cases h₂ : z ≤ y <;>
    simp [h₀, h₁, h₂]

/-- On the two-voter finite subdomain consisting of the two endpoint reports, the
phantom is exactly the mixed-endpoint outcome. The rule is onto on the *full*
domain; on this restriction to at most four profiles the mixed outcome need not be an endpoint.

Source: Schummer and Vohra, *Mechanism Design without Money*, §10.2.1,
Theorem 10.2, construction of `y_m`.

Unanimity determines the constant profiles, and anonymity identifies the mixed
profiles. The three-ballot median formula then reconstructs the endpoint cases. -/
theorem two_voter_endpoint_converse {a b : ℝ} (hab : a ≤ b)
    (f : OrdinalSinglePeaked.Rule (Fin 2) a b) (hs : OrdinalSinglePeaked.Rule.IsStrategyProof f)
    (ho : Function.Surjective f) (ha : IsAnonymous (n := 1) f) :
    ∃ y : Fin 1 → Set.Icc a b, ∀ P,
      (∀ i, P i = symmetricReport ⟨a, le_rfl, hab⟩ ∨ P i = symmetricReport ⟨b, hab, le_rfl⟩) →
      f P = rule y P := by
  let L : OrdinalSinglePeaked a b := symmetricReport ⟨a, le_rfl, hab⟩
  let R : OrdinalSinglePeaked a b := symmetricReport ⟨b, hab, le_rfl⟩
  let z := f ![L, R]
  refine ⟨fun _ => z, ?_⟩
  intro P hP
  have hu := unanimous_of_surjective_strategyProof (n := 1) hs ho
  have swap_eq : (![L, R] : Fin 2 → OrdinalSinglePeaked a b) ∘ Equiv.swap 0 1 = ![R, L] := by
    funext i
    fin_cases i <;> rfl
  have hflip : f ![R, L] = z := swap_eq ▸ ha (Equiv.swap 0 1) ![L, R]
  have rLR : rule (fun _ : Fin 1 => z) ![L, R] = z := by
    apply Subtype.ext
    change median (Fin.append _ (fun _ : Fin 1 => (z : ℝ))) = _
    rw [amended_median_two]
    change max (min a b) (min (max a b) (z : ℝ)) = z
    rw [min_eq_left hab, max_eq_right hab, min_eq_right z.2.2, max_eq_right z.2.1]
  have rRL : rule (fun _ : Fin 1 => z) ![R, L] = z :=
    (swap_eq ▸ rule_isAnonymous (fun _ : Fin 1 => z) (Equiv.swap 0 1) ![L, R]).trans rLR
  rcases hP 0 with h₀ | h₀ <;> rcases hP 1 with h₁ | h₁
  · have hp (i : Fin 2) : (P i).peak = L.peak := by
      fin_cases i
      · exact congrArg OrdinalSinglePeaked.peak h₀
      · exact congrArg OrdinalSinglePeaked.peak h₁
    exact (hu _ _ hp).trans ((rule_isUnanimous _ _ _ hp).symm)
  · have he : P = ![L, R] := by
      funext i
      fin_cases i
      · exact h₀
      · exact h₁
    rw [he, rLR]
  · have he : P = ![R, L] := by
      funext i
      fin_cases i
      · exact h₀
      · exact h₁
    rw [he, rRL, hflip]
  · have hp (i : Fin 2) : (P i).peak = R.peak := by
      fin_cases i
      · exact congrArg OrdinalSinglePeaked.peak h₀
      · exact congrArg OrdinalSinglePeaked.peak h₁
    exact (hu _ _ hp).trans ((rule_isUnanimous _ _ _ hp).symm)

end MathlibExt.GameTheory.SocialChoice.PhantomMedian
