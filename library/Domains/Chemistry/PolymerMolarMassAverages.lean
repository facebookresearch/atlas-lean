/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.Chemistry.Amounts.MolarMassComposition
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polymer molar-mass averages and dispersity

The number-average molar mass $M_n$, the weight-average molar mass $M_w$ and the dispersity
$D = M_w / M_n$ of finitely many polymer chain classes
(`WantedExt.Chemistry.molarMassAverages`), and the inequality $D \ge 1$, with equality exactly
when all occupied classes share one molar mass
(`Domains.Chemistry.PolymerMolarMassAverages.molarMassAverages_one_le_dispersity_and_eq_one_iff`).

## Main results

* `WantedExt.Chemistry.molarMassAverages`: the triple $(M_n, M_w, D)$ with its defining
  equations and the positivity of its entries.
* `Domains.Chemistry.PolymerMolarMassAverages.molarMassAverages_one_le_dispersity_and_eq_one_iff`:
  $M_n \le M_w$, $D \ge 1$, and $D = 1$ exactly when the occupied classes share one molar mass.

## Implementation notes

* `molarMassAverages` keeps the name and the statement of the placeholder it realizes, so that
  its page keeps its link; the new theorem is in this module's own namespace.
  The definition lives here, beside the theorem, because a proved library cannot import
  `WantedExt`.
* The theorem uses only the defining equations of the triple. With
  $S_0 = \sum_i N_i$, $S_1 = \sum_i N_i M_i$ and $S_2 = \sum_i N_i M_i^2$, the double sum
  $\sum_{i,j} N_i N_j (M_i - M_j)^2$ equals $2 (S_0 S_2 - S_1^2)$; it is nonnegative, and it
  vanishes exactly when every term does.

## References

* University of Cambridge DoITPoMS, *Polymer Basics*, “Molecular Weight”, subsections “Number
  average molecular weight”, “Weight average molecular weight” and “Polydispersity Index”,
  https://www.doitpoms.ac.uk/tlplib/polymerbasics/mw.php.
-/

@[expose] public section

namespace WantedExt.Chemistry

open scoped BigOperators

/-- The number-average molar mass, weight-average molar mass and dispersity of finitely many
polymer chain classes `i : I`, returned in that order. The class counts `N i` are natural numbers
with positive total; zero-count classes are allowed. Every class molar mass `M i` is positive and
expressed in one common molar-mass unit. The values are
`Mn = (∑ i, N i * M i) / (∑ i, N i)`,
`Mw = (∑ i, N i * M i ^ 2) / (∑ i, N i * M i)`, and `D = Mw / Mn`.
All three values and their denominators are positive.

Quantities are numerical values in consistently chosen units; dimensions are not tracked by the
types. Both averages have the common molar-mass unit,
and dispersity is dimensionless. The sources' “molecular weight” denotes molar mass here,
obtained by the same Avogadro scaling for each class, rather than mechanical force.

Source: introduced here, for the number average molecular weight, the weight average molecular
weight and the polydispersity index of University of Cambridge DoITPoMS, *Polymer Basics*,
“Molecular Weight”, subsections “Number average molecular weight”, “Weight average molecular
weight” and “Polydispersity Index”, https://www.doitpoms.ac.uk/tlplib/polymerbasics/mw.php, which
are stated there for the numbers `N i` of molecules of molecular weight `M i`, `i = 1, 2, …`: the
two averages as quotients of sums over `i`, and the index as the weight average divided by the
number average. The same text appears in Engineering LibreTexts, *Materials Science, TLP Library
II*, 16: Polymer Basics, 16.a10: Molecular Weight,
https://eng.libretexts.org/Bookshelves/Materials_Science/TLP_Library_II/16%3A_Polymer_Basics/16.a10%3A_Molecular_Weight. -/
noncomputable def molarMassAverages {I : Type*} [Fintype I] (N : I → ℕ) (M : I → ℝ)
    (hN : 0 < ∑ i, N i) (hM : ∀ i, 0 < M i) :
    let C : ℝ := ∑ i, (N i : ℝ)
    let hC : 0 < C := by
      simpa only [C, Nat.cast_sum] using
        (Nat.cast_pos.mpr hN : (0 : ℝ) < (∑ i, N i : ℕ))
    let S : { s : ℝ // 0 < s } :=
      ⟨∑ i, (N i : ℝ) * M i, Chemistry.Amounts.sum_amount_mul_molarMass_pos
        (fun i => Nat.cast_nonneg (N i)) hC hM⟩
    { averages : ℝ × ℝ × ℝ //
      averages.1 = Chemistry.Amounts.molarMass (S : ℝ) C hC.ne' ∧
      averages.2.1 = (∑ i, (N i : ℝ) * M i ^ 2) / (S : ℝ) ∧
      averages.2.2 = averages.2.1 / averages.1 ∧
      0 < averages.1 ∧ 0 < averages.2.1 ∧ 0 < averages.2.2 } := by
  intro C hC S
  have hN0 : ∀ i, (0 : ℝ) ≤ N i := fun i => Nat.cast_nonneg (N i)
  have hS2 : 0 < ∑ i, (N i : ℝ) * M i ^ 2 :=
    Chemistry.Amounts.sum_amount_mul_molarMass_pos hN0 hC fun i => pow_pos (hM i) 2
  have hMn : 0 < Chemistry.Amounts.molarMass (S : ℝ) C hC.ne' := div_pos S.2 hC
  have hMw : 0 < (∑ i, (N i : ℝ) * M i ^ 2) / (S : ℝ) := div_pos hS2 S.2
  exact ⟨(Chemistry.Amounts.molarMass (S : ℝ) C hC.ne', (∑ i, (N i : ℝ) * M i ^ 2) / (S : ℝ),
      (∑ i, (N i : ℝ) * M i ^ 2) / (S : ℝ) / Chemistry.Amounts.molarMass (S : ℝ) C hC.ne'),
    rfl, rfl, rfl, hMn, hMw, div_pos hMw hMn⟩

end WantedExt.Chemistry

namespace Domains.Chemistry.PolymerMolarMassAverages

open WantedExt.Chemistry

-- The double sum `∑ i, ∑ j, N i * N j * (M i - M j) ^ 2` is `2 (S₀ S₂ - S₁²)`.
private theorem sum_sum_mul_sub_sq {I : Type*} [Fintype I] (N M : I → ℝ) :
    ∑ i, ∑ j, N i * N j * (M i - M j) ^ 2 =
      2 * ((∑ i, N i) * (∑ i, N i * M i ^ 2) - (∑ i, N i * M i) ^ 2) := by
  have e : ∀ i j, N i * N j * (M i - M j) ^ 2 =
      N i * M i ^ 2 * N j + N i * (N j * M j ^ 2) - 2 * (N i * M i * (N j * M j)) := by
    intro i j
    ring
  simp only [e, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul]
  ring

/-- **Dispersity is at least one, with equality exactly for a single occupied mass.** Let $I$ be a
finite set of chain classes, with natural counts $N_i$, not all zero, and molar masses $M_i > 0$
in one common unit. Let $M_n = \sum_i N_i M_i / \sum_i N_i$,
$M_w = \sum_i N_i M_i^2 / \sum_i N_i M_i$ and $D = M_w / M_n$ be their number-average molar mass,
weight-average molar mass and dispersity. Then $M_n \le M_w$ and $D \ge 1$. Moreover $D = 1$ if
and only if $M_i = M_j$ for all classes $i$ and $j$ with $N_i > 0$ and $N_j > 0$; classes with
zero count impose no condition. In terms of the sums,
$\left(\sum_i N_i M_i\right)^2 \le \left(\sum_i N_i\right) \left(\sum_i N_i M_i^2\right)$, with
equality if and only if $M_i = M_j$ for all classes $i$ and $j$ with $N_i > 0$ and $N_j > 0$.

Source: derived here, for the polydispersity index of University of Cambridge DoITPoMS,
*Polymer Basics*, “Molecular Weight”, subsection “Polydispersity Index”,
https://www.doitpoms.ac.uk/tlplib/polymerbasics/mw.php, which is stated there for the averages
over the numbers $N_i$ of molecules of molecular weight $M_i$, $i = 1, 2, \dots$: the index is
never below one, and it reaches one only when every molecule has the same weight. The same text
appears in Engineering LibreTexts, *Materials Science, TLP Library II*, 16: Polymer Basics,
16.a10: Molecular Weight,
https://eng.libretexts.org/Bookshelves/Materials_Science/TLP_Library_II/16%3A_Polymer_Basics/16.a10%3A_Molecular_Weight.
The converse, that one common molar mass of the occupied classes gives dispersity one, and the
form in terms of the sums are derived here. -/
theorem molarMassAverages_one_le_dispersity_and_eq_one_iff {I : Type*} [Fintype I] (N : I → ℕ)
    (M : I → ℝ) (hN : 0 < ∑ i, N i) (hM : ∀ i, 0 < M i) :
    let A := (molarMassAverages N M hN hM).1
    A.1 ≤ A.2.1 ∧ 1 ≤ A.2.2 ∧ (A.2.2 = 1 ↔ ∀ i j, 0 < N i → 0 < N j → M i = M j) ∧
      (∑ i, (N i : ℝ) * M i) ^ 2 ≤ (∑ i, (N i : ℝ)) * ∑ i, (N i : ℝ) * M i ^ 2 ∧
      ((∑ i, (N i : ℝ) * M i) ^ 2 = (∑ i, (N i : ℝ)) * ∑ i, (N i : ℝ) * M i ^ 2 ↔
        ∀ i j, 0 < N i → 0 < N j → M i = M j) := by
  intro A
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := (molarMassAverages N M hN hM).2
  change A.1 = _ at h1
  change A.2.1 = _ at h2
  change A.2.2 = A.2.1 / A.1 at h3
  simp only [Chemistry.Amounts.molarMass] at h1
  set S0 : ℝ := ∑ i, (N i : ℝ) with hS0
  set S1 : ℝ := ∑ i, (N i : ℝ) * M i with hS1
  set S2 : ℝ := ∑ i, (N i : ℝ) * M i ^ 2 with hS2
  have hS0pos : 0 < S0 := by
    simpa only [hS0, Nat.cast_sum] using (Nat.cast_pos.mpr hN : (0 : ℝ) < (∑ i, N i : ℕ))
  have hS1pos : 0 < S1 :=
    Chemistry.Amounts.sum_amount_mul_molarMass_pos (fun i => Nat.cast_nonneg (N i)) hS0pos hM
  replace h2 : A.2.1 = S2 / S1 := h2
  have hkey := sum_sum_mul_sub_sq (fun i => (N i : ℝ)) M
  have hterm : ∀ i j, 0 ≤ (N i : ℝ) * N j * (M i - M j) ^ 2 := fun i j => by positivity
  have hsum_nonneg : 0 ≤ ∑ i, ∑ j, (N i : ℝ) * N j * (M i - M j) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hterm i j
  -- The dispersity is `S₀ S₂ / S₁²`.
  have hD : A.2.2 = S0 * S2 / S1 ^ 2 := by
    rw [h3, h2, h1]
    field_simp
  have hCS : S1 ^ 2 ≤ S0 * S2 := by
    simp only [hS0, hS1, hS2] at hkey ⊢
    linarith
  -- The equality case of `S₁² ≤ S₀ S₂`.
  have hiff : S0 * S2 = S1 ^ 2 ↔ ∀ i j, 0 < N i → 0 < N j → M i = M j := by
    constructor
    · intro heq i j hi hj
      have hzero : ∑ i, ∑ j, (N i : ℝ) * N j * (M i - M j) ^ 2 = 0 := by
        rw [hkey]
        simp only [hS0, hS1, hS2] at heq
        linarith
      have hij := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hterm i j).mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
          Finset.sum_nonneg fun j _ => hterm i j).mp hzero i (Finset.mem_univ i)) j
        (Finset.mem_univ j)
      have hNi : (0 : ℝ) < N i := Nat.cast_pos.mpr hi
      have hNj : (0 : ℝ) < N j := Nat.cast_pos.mpr hj
      have hsq : (M i - M j) ^ 2 = 0 := by
        rcases mul_eq_zero.mp hij with h | h
        · exact absurd h (mul_pos hNi hNj).ne'
        · exact h
      exact sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp hsq)
    · intro hall
      have hzero : ∑ i, ∑ j, (N i : ℝ) * N j * (M i - M j) ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
        rcases Nat.eq_zero_or_pos (N i) with hi | hi
        · simp [hi]
        rcases Nat.eq_zero_or_pos (N j) with hj | hj
        · simp [hj]
        simp [hall i j hi hj]
      simp only [hS0, hS1, hS2] at hkey ⊢
      linarith
  refine ⟨?_, ?_, ?_, hCS, ?_⟩
  · rw [h1, h2, div_le_div_iff₀ hS0pos hS1pos]
    nlinarith [hCS]
  · rw [hD, le_div_iff₀ (by positivity)]
    linarith
  · rw [hD, div_eq_one_iff_eq (by positivity)]
    exact hiff
  · rw [eq_comm]
    exact hiff

end Domains.Chemistry.PolymerMolarMassAverages
