/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.FourFiveColouring.InitialStars
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-! One actual initial catalogue simultaneously regular for the live-coordinate stars and
the rooted conflict strata. The common center of the latter is not assumed as an input. -/

@[expose] public section

namespace FourFiveColouring

namespace InitialState

open Finset Filter MarkedTriangleIncidence MarkedTriangleDegrees RootInitialization TrackedRows
open MathlibExt.Probability.Combinatorics.RandomSubset unitInterval MeasureTheory MergedPalette

private theorem mean_bounds {V C : Type*} [Fintype V] [Fintype C] [Fintype (Label V C)]
    [DecidableEq V]
    [DecidableEq C] (r : I) (e : Label V C) (hk : Fintype.card C ≤ Fintype.card V)
    (hn : 0 < Fintype.card V) :
    0 ≤ mean r e ∧ mean r e ≤ SquareCodegrees.constant * (Fintype.card V : ℝ)^9 := by
  classical
  constructor
  · apply integral_nonneg; exact fun _ => Nat.cast_nonneg _
  · let μ := randomSubsetLaw (fun _ : V × C => r)
    calc
      _ ≤ ∫ _ω, ((rows e).card : ℝ) ∂μ := integral_mono
        (Integrable.of_finite ..) (integrable_const _)
        (fun ω => Nat.cast_le.mpr (card_filter_le ..))
      _ = (rows e).card := by simp
      _ ≤ _ := by exact_mod_cast rows_bound e hk hn

/-- **A jointly regular initial catalogue.** Fix $5/6\leq r<1$ and $\delta>0$. Eventually there is
a retention pattern with the balanced palette and a common centre
$0\leq\ell_0\leq16\cdot9^{10}n^9$. Every graph edge and retained copy has degree within
$R/\sqrt[4]{n}$ of nominal $R$; each retained root's zero-old stratum is within $\delta n^9$ of
$\ell_0$, and every positive-old stratum is empty.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, Theorem 4.1 and proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation
here is derived. -/
theorem exists_regular (r : I) (hr : (5 / 6 : ℝ) ≤ r) (hr' : (r : ℝ) < 1) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop,
      let k := palette r n
      let instLabels := NibbleSquareEnvelope.enumeration (Fin n) (Fin k)
      ∃ (ρ : Fin n × Fin k → Bool) (ℓ : ℝ), 0 ≤ ℓ ∧ ℓ ≤ SquareCodegrees.constant * (n : ℝ)^9 ∧
      let B := @base _ _ instLabels _ _ ρ
      (∀ U : Finset (Fin n), U.card = 2 →
        |((CoordinateStar.star B (.inl U)).card : ℝ) - nominal r n| ≤
        nominal r n / √(√(n : ℝ))) ∧
      (∀ x i, ρ (x,i) = true → |((CoordinateStar.star B (.inr (x,i))).card : ℝ) - nominal r n| ≤
        nominal r n / √(√(n : ℝ))) ∧
      (∀ e ∈ B, |((stratum B ∅ B e 0).card : ℝ) - ℓ| ≤ δ * (n : ℝ)^9) ∧
      (∀ e : Label (Fin n) (Fin k), ∀ j > 0, stratum B ∅ B e j = ∅) := by
  classical
  let k := palette r
  let enum := fun n => NibbleSquareEnvelope.enumeration (Fin n) (Fin (k n))
  let μ := fun n => randomSubsetLaw (fun _ : Fin n × Fin (k n) => r)
  let bad (n : ℕ) := let instLabels := enum n;
    {ρ : Fin n × Fin (k n) → Bool | ¬ @Regular _ _ _ _ instLabels _ _ r δ ρ}
  let fail := fun n => {ρ | ¬ NominalRegular r n ρ}
  have lim := (nominal_failure_tendsto r hr hr').add (failure_tendsto r hr hδ)
  rw [zero_add] at lim
  filter_upwards [lim.eventually_lt_const zero_lt_one, eventually_ge_atTop 12] with n hb hn
  let instLabels := enum n
  change (μ n).real (fail n) + (μ n).real (bad n) < 1 at hb
  obtain ⟨ρ, hv, hs⟩ : ∃ ρ, NominalRegular r n ρ ∧ Regular r δ ρ := by
    by_contra! h
    have eq : fail n ∪ bad n = Set.univ := Set.eq_univ_of_forall fun ρ => by
      by_cases good : NominalRegular r n ρ
      · exact Or.inr (h ρ good)
      · exact Or.inl good
    have h' := measureReal_union_le (μ := μ n) (fail n) (bad n)
    rw [eq, probReal_univ] at h'; linarith
  let B := base ρ
  have center : ∃ ℓ : ℝ, (0 ≤ ℓ ∧ ℓ ≤ SquareCodegrees.constant * (n : ℝ)^9) ∧
      ∀ e ∈ B, mean r e = ℓ := by
    by_cases ne : B.Nonempty
    · obtain ⟨e,_⟩ := ne
      refine ⟨mean r e, ?_, fun f _ => mean_eq r f e⟩
      have hkn := (palette_bounds r hr n (by omega)).1
      simpa [k] using mean_bounds r e (by simpa [k] using hkn) (by simp; omega)
    · exact ⟨0, ⟨le_rfl, by positivity⟩, fun e he => (ne ⟨e,he⟩).elim⟩
  obtain ⟨ℓ, bnd, eq⟩ := center
  refine ⟨ρ, ℓ, bnd.1, bnd.2, ?_, ?_, ?_, ?_⟩
  · intro U hu; rw [← InitialStars.edge ρ U hu]; exact hv.1 U hu
  · intro x i hi; rw [← InitialStars.copy]; exact hv.2 x i hi
  · intro e he; rw [← eq e he]; simpa using (hs e he).le
  · intro e j hj; apply eq_empty_iff_forall_notMem.mpr; intro U h
    have grade := (mem_filter.mp h).2.2.1
    simp only [inter_empty, card_empty] at grade; omega

end InitialState

end FourFiveColouring
