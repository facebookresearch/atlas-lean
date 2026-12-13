/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.RootComponentProfile
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! # The rooted component-size law on four labeled vertices -/

noncomputable section
open MeasureTheory Filter Topology Finset unitInterval
open MathlibExt.Combinatorics.RamseyErdosLowerBound MathlibExt.Combinatorics.RootComponentProfile
open MathlibExt.Probability.Combinatorics.RandomSubset
namespace MathlibExtTest.RootComponentProfile

private def half : I := ⟨1 / 2, by norm_num, by norm_num⟩
private abbrev μ := randomSubsetLaw fun _ : Pair 4 ↦ half
private abbrev S := Finset (Pair 4)
private def bits (s : S) (e : Pair 4) := decide (e ∈ s)
private def g (s : S) := pairGraph (bits s)
private instance (s : S) : DecidableRel (g s).Adj := fun i j ↦
  if h : i = j then isFalse (fun ⟨ne, _⟩ ↦ ne h) else
    if e : (⟨{i, j}, card_pair h⟩ : Pair 4) ∈ s then isTrue ⟨h, decide_eq_true e⟩
    else isFalse (fun ⟨_, on⟩ ↦ e (of_decide_eq_true on))
private def actual (s : S) (r : Fin 4) := (univ.filter fun i ↦ (g s).Reachable r i).card
private lemma size_bits (s : S) (r : Fin 4) : size (bits s) r = actual s r := by
  let P := fun x ↦ (g s).Reachable r x
  exact congrArg (fun d : DecidablePred P ↦ (@Finset.filter (Fin 4) P d univ).card)
    (Subsingleton.elim _ _)
private def layer (k : ℕ) := (univ : Finset (Pair 4)).powerset.filter fun s ↦ actual s 0 = k
private lemma counts : (layer 1).card = 8 ∧ (layer 2).card = 6 ∧ (layer 3).card = 12 ∧
    (layer 4).card = 38 := by decide +kernel
private lemma fair (A : Set (Pair 4 → Bool)) (T : Finset S) (ok : ∀ s, s ∈ T ↔ bits s ∈ A) :
    μ.real A = (T.card : ℝ) / 64 := by
  classical
  have eq : A = (↑(T.image bits) : Set _) := by
    ext w; constructor
    · intro h; let s := univ.filter fun e ↦ w e = true
      have e : bits s = w := by funext i; cases h : w i <;> simp [bits, s, h]
      exact mem_image.mpr ⟨s, (ok _).mpr (e ▸ h), e⟩
    · intro h; obtain ⟨s, hs, rfl⟩ := mem_image.mp h; exact (ok _).mp hs
  have inj : Function.Injective bits := by
    intro s t h; ext i; have e := congrFun h i; simpa [bits] using e
  have atom (w : Pair 4 → Bool) : μ.real {w} = 1 / 64 := by
    rw [randomSubsetLaw_real_singleton]
    have e (i) : (if w i then (half : ℝ) else 1 - half) = 1 / 2 := by cases w i <;> norm_num [half]
    simp only [e, prod_const, card_univ, Fintype.card_finset_len, Fintype.card_fin]
    norm_num [Nat.choose]
  rw [eq, ← sum_measureReal_singleton]; simp [atom, card_image_of_injective _ inj, div_eq_mul_inv]
private lemma four (k : ℕ) : μ.real {w | size w 0 = k} = ((layer k).card : ℝ) / 64 := by
  apply fair; intro s; simp [layer, size_bits]
example : μ.real {w | size w 0 = 1} = 1 / 8 ∧ μ.real {w | size w 0 = 2} = 3 / 32 ∧
    μ.real {w | size w 0 = 3} = 3 / 16 ∧ μ.real {w | size w 0 = 4} = 19 / 32 := by
  simp_rw [four]; rw [counts.1, counts.2.1, counts.2.2.1, counts.2.2.2]; norm_num

-- With both roots of size two, they may share an isolated edge or lie in separate
-- components in a perfect matching. Both alternatives have probability 2/64.
private def pairLayer (b : Bool) := (univ : Finset (Pair 4)).powerset.filter fun s ↦
  actual s 0 = 2 ∧ actual s 1 = 2 ∧ decide ((g s).Reachable 0 1) = b
private lemma split_card : (pairLayer true).card = 2 ∧ (pairLayer false).card = 2 := by
  decide +kernel
example : μ.real {w | size w 0 = 2 ∧ size w 1 = 2 ∧ (pairGraph w).Reachable 0 1} = 1 / 32 ∧
    μ.real {w | size w 0 = 2 ∧ size w 1 = 2 ∧ ¬ (pairGraph w).Reachable 0 1} = 1 / 32 := by
  constructor
  · rw [fair _ (pairLayer true) (fun s ↦ by simp [pairLayer, size_bits]; intro _ _; rfl),
      split_card.1]
    norm_num
  · rw [fair _ (pairLayer false) (fun s ↦ by simp [pairLayer, size_bits]; intro _ _; rfl),
      split_card.2]
    norm_num
example : μ.real {w | size w 0 = 2 ∧ size w 1 = 2} = 1 / 16 ∧
    (∫ w, fraction w 2 ∂μ) = 3 / 32 ∧ (∫ w, (fraction w 2) ^ 2 ∂μ) = 9 / 128 := by
  have r := one_root (0 : Fin 4) 2 half
  rw [four, counts.2.1] at r
  have c := connected_bounds 2 (by decide) half
  norm_num [half, Nat.choose] at c
  have rest : rootMass 2 2 half = 1 / 2 := by
    unfold rootMass; norm_num [half, Nat.choose]; linarith only [c.1, c.2]
  constructor
  · rw [two_root 0 1 (by decide) _ _ (by decide) (by decide), ← r, rest]; norm_num
  · have m := fraction_moments 4 2 (by decide) (by decide) half
    norm_num [← r, rest] at m; exact m

-- A concrete critical sequence: p on N vertices is 1/(N+1), so the size-two
-- root mass and the empirical fraction approach e⁻² (the mean-square error vanishes).
example : ∃ p : ℕ → I,
    Tendsto (fun n ↦ (randomSubsetLaw (fun _ : Pair (n + 1) ↦ p (n + 1))).real
      {w | size w 0 = 2}) atTop (𝓝 (Real.exp (-2))) ∧
    Tendsto (fun n ↦ ∫ w, (fraction w 2 - Real.exp (-2)) ^ 2
      ∂randomSubsetLaw (fun _ : Pair n ↦ p n)) atTop (𝓝 0) := by
  let p (n : ℕ) : I := ⟨1 / (n + 1 : ℝ), by positivity, by
    apply (div_le_one (by positivity)).mpr; simp⟩
  have sc : Tendsto (fun n : ℕ ↦ n * (p n : ℝ)) atTop (𝓝 1) := by
    simpa [p, div_eq_mul_inv] using tendsto_natCast_div_add_atTop (1 : ℝ)
  have b : borelMass 1 2 = Real.exp (-2) := by norm_num [borelMass, Nat.factorial]
  refine ⟨p, ?_, ?_⟩
  · simpa only [b] using named_root_limit p 1 sc (fun _ ↦ 0) 2 (by decide)
  · simpa only [b] using fraction_mean_square p 1 sc 2 (by decide)

-- A repeated root is not a second distinct root. In this four-vertex law the
-- diagonal size-two event has probability 6/64, not the two-root value 4/64.
example : μ.real {w | size w 0 = 2 ∧ size w 0 = 2} = 3 / 32 := by
  simp only [and_self]; rw [four, counts.2.1]; norm_num

-- The Borel expression is defined for all reals, but negative rates are not
-- Poisson intensities. The limiting case c = 0 puts all its mass at size one.
example : borelMass (-1) 2 < 0 ∧ borelMass 0 1 = 1 ∧ borelMass 0 2 = 0 := by
  norm_num [borelMass, Nat.factorial]
  linarith [Real.exp_pos (2 : ℝ)]

-- No vertices and no edges are different cases. The one-vertex graph has no edges,
-- but its size-one fraction is one, not zero.
example (w : Pair 1 → Bool) : fraction w 1 = 1 := by
  classical
  have sz (v : Fin 1) : size w v = 1 := by
    have reach (x : Fin 1) : (pairGraph w).Reachable v x := by
      rw [Subsingleton.elim x v]
    simp [size, reach]
  simp [fraction, sz]

end MathlibExtTest.RootComponentProfile
