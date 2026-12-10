/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
public import MathlibExt.NumberTheory.ZeckendorfOdometer
public import MathlibExt.NumberTheory.ZeckendorfBlockMixing
public import MathlibExt.NumberTheory.ZeckendorfNewInformationZone
public import MathlibExt.NumberTheory.ZeckendorfRenewal
public import MathlibExt.NumberTheory.ZeckendorfVariationOne
public import MathlibExt.NumberTheory.ZeckendorfVariationShift
public import MathlibExt.Probability.MixingCoefficients
public import Mathlib.Data.Nat.Fib.Zeckendorf
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import MathlibExt.Data.Set.Density
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Independence.Basic
public import MathlibExt.NumberTheory.ZeckendorfDigitSumVariationZeckOdometerInvariantMeasureCondZeros
public import MathlibExt.NumberTheory.ZeckendorfDigitSumVariationZeckAdicVariationCountLe
public import MathlibExt.NumberTheory.ZeckendorfDigitSumVariationZeckOdometerInvariantMeasureCylinder
public import MathlibExt.NumberTheory.ZeckendorfDigitSumVariationZeckendorfVariationDensityTail
public import MathlibExt.NumberTheory.ZeckendorfDigitSumVariationZeckMarkovPathLaw
public import MathlibExt.NumberTheory.ZeckendorfDigitSumVariationZeckOdometerUniquelyErgodic
public import MathlibExt.NumberTheory.ZeckendorfDigitSumVariationZeckOdometerIterateBlockDigits
public import MathlibExt.NumberTheory.ZeckendorfDigitSumVariationZeckOdometerStoppingBlockOne

/-!
# Variation of the Zeckendorf sum of digits

Density statements from Yohan Hosten, *On the Variation of the Sum of Digits in the Zeckendorf
Representation: An Algorithm to Compute the Distribution and Mixing Properties*, Journal of
Integer Sequences 27 (2024), Article 24.3.2 (definitions read from arXiv:2309.14285v2).

The Zeckendorf sum of digits `s(n)` is the number of Fibonacci terms in the Zeckendorf
representation of `n`, i.e. `(Nat.zeckendorf n).length`. For `r, n ∈ ℕ` the variation is
`Δ^{(r)}(n) = s(n + r) - s(n)`, and `μ^{(r)}(d)` is the asymptotic density
`lim_{N → ∞} |{n < N : Δ^{(r)}(n) = d}| / N`. It is stated with `Set.HasDensity` from
`MathlibExt.Data.Set.Density` (natural density over `ℕ`). The paper's Fibonacci numbers
`F_1 = F_2 = 1` are `Nat.fib`, and `φ` is `Real.goldenRatio`.

The second part states the paper's results on the Zeckendorf-adic integers `𝕏` (`zeckAdic`,
digit sequences `ℕ → Bool` indexed from `2`), the odometer `T(x) = x + 1` (`zeckOdometer`, with
`x + r = T^[r] x`), its invariant measure `ℙ` (any `T`-invariant probability measure on
`ℕ → Bool` carried by `𝕏`; it is unique by Proposition 15), and the variation
`Δ^{(r)} = lim_k Δ_k^{(r)}` on `𝕏`, the Rokhlin towers and new-information zones `NIZ_k` of the
paper's algorithm, and the block decomposition `Δ^{(r)} = ∑ X_i^{(r)}`. The result
`zeckOdometer_invariant_measure_cond_zeros` on the invariant measure is not stated here: it is
proved in
`MathlibExt.NumberTheory.ZeckendorfDigitSumVariationZeckOdometerInvariantMeasureCondZeros`.
The result `zeckOdometer_invariant_measure_cylinder` on the invariant measure is not stated here
either: it is proved in
`MathlibExt.NumberTheory.ZeckendorfDigitSumVariationZeckOdometerInvariantMeasureCylinder`.
The result `zeckAdicVariation_count_le` is not stated here either: it is proved in
`MathlibExt.NumberTheory.ZeckendorfDigitSumVariationZeckAdicVariationCountLe`.
The result `zeckMarkovPath_law` is not stated here either: it is proved in
`MathlibExt.NumberTheory.ZeckendorfDigitSumVariationZeckMarkovPathLaw`, where `zeckMarkovPath`
is defined.

The result `zeckendorf_variation_density_tail` is not stated here either: it is proved in
`MathlibExt.NumberTheory.ZeckendorfDigitSumVariationZeckendorfVariationDensityTail`.
The result `zeckOdometer_uniquely_ergodic` is not stated here either: it is proved in
`MathlibExt.NumberTheory.ZeckendorfDigitSumVariationZeckOdometerUniquelyErgodic`.
The result `zeckOdometer_iterate_block_digits` is not stated here either: it is proved in
`MathlibExt.NumberTheory.ZeckendorfDigitSumVariationZeckOdometerIterateBlockDigits`.
The result `zeckOdometer_stopping_block_one` is not stated here either: it is proved in
`MathlibExt.NumberTheory.ZeckendorfDigitSumVariationZeckOdometerStoppingBlockOne`.
The cylinder lift `zeckNIZ_variation_shift` is proved in
`MathlibExt.NumberTheory.ZeckendorfVariationShift`.
-/

namespace MetaMathlibExt

@[expose] public section

/-! ### The Zeckendorf-adic odometer -/

/-- **Zeckendorf digit sequence of zero.** The Zeckendorf digit sequence of $0$ is the zero
sequence: all of its digits are $0$, because the Zeckendorf representation of $0$ is empty.

Source: Yohan Hosten, *On the Variation of the Sum of Digits in the Zeckendorf Representation:
An Algorithm to Compute the Distribution and Mixing Properties*, Journal of Integer Sequences 27
(2024), Article 24.3.2, Section 2.2 (characteristic lemma for the map `i`). -/
public theorem zeckAdicOfNat_zero : zeckAdicOfNat 0 = fun _ => false := by
  funext k
  simp [zeckAdicOfNat]

/-- **The odometer on a point ending in $00$.** If a Zeckendorf-adic integer
$x = (x_k)_{k \ge 2}$ has $x_2 = x_3 = 0$, then the odometer $T(x) = x + 1$ sets the unit digit
$x_2$ to $1$ and leaves every other digit of $x$ unchanged.

Source: Yohan Hosten, *On the Variation of the Sum of Digits in the Zeckendorf Representation:
An Algorithm to Compute the Distribution and Mixing Properties*, Journal of Integer Sequences 27
(2024), Article 24.3.2, Section 2.2 (case `ℓ = 0` of the definition of `T`). -/
public theorem zeckOdometer_eq_update {x : ℕ → Bool} (hx : x ∈ zeckAdic) (h2 : x 2 = false)
    (h3 : x 3 = false) : zeckOdometer x = Function.update x 2 true := by
  have hP : ∃ k, 2 ≤ k ∧ x k = false ∧ x (k + 1) = false := ⟨2, le_rfl, h2, h3⟩
  have hfind : Nat.find hP = 2 :=
    (Nat.find_eq_iff hP).2
      ⟨⟨le_rfl, h2, h3⟩, fun _ hn h => absurd (lt_of_lt_of_le hn h.1) (lt_irrefl _)⟩
  obtain ⟨h0, h1, -⟩ := hx
  unfold zeckOdometer
  rw [dite_eq_left hP, hfind]
  funext j
  rcases j with _ | _ | _ | j
  · rw [ite_eq_left Nat.zero_lt_two, Function.update_of_ne (by decide : (0 : ℕ) ≠ 2)]
    exact h0.symm
  · rw [ite_eq_left Nat.one_lt_two, Function.update_of_ne (by decide : (1 : ℕ) ≠ 2)]
    exact h1.symm
  · change (if (2 : ℕ) < 2 then false else if (2 : ℕ) = 2 then true else x 2) =
      Function.update x 2 true 2
    rw [ite_eq_right (lt_irrefl _), ite_eq_left rfl, Function.update_self]
  · have hlt : 2 < j + 1 + 2 := Nat.lt_add_of_pos_left (Nat.succ_pos j)
    change (if j + 1 + 2 < 2 then false else if j + 1 + 2 = 2 then true else x (j + 1 + 2)) =
      Function.update x 2 true (j + 1 + 2)
    rw [ite_eq_right (Nat.not_lt.mpr hlt.le), ite_eq_right (Nat.ne_of_gt hlt),
      Function.update_of_ne (Nat.ne_of_gt hlt)]

/-- **The odometer on sequences without two consecutive zeros.** Let $T$ be the Zeckendorf
odometer and let $x = (x_k)_{k \in \mathbb{N}}$ be a digit sequence with $x_k \in \{0, 1\}$ such
that for every $k \ge 2$ we have $x_k = 1$ or $x_{k+1} = 1$. Then $T(x)$ is the zero sequence.

Among the Zeckendorf-adic integers, the sequences satisfying this hypothesis are the two whose
digits from index $2$ on alternate, $(10)^\infty$ and $(01)^\infty$.

Source: Yohan Hosten, *On the Variation of the Sum of Digits in the Zeckendorf Representation:
An Algorithm to Compute the Distribution and Mixing Properties*, Journal of Integer Sequences 27
(2024), Article 24.3.2, Section 2.2 (last two cases of the definition of `T`). -/
public theorem zeckOdometer_of_forall {x : ℕ → Bool}
    (h : ∀ k, 2 ≤ k → x k = true ∨ x (k + 1) = true) : zeckOdometer x = fun _ => false := by
  unfold zeckOdometer
  split
  · rename_i hP
    obtain ⟨k, hk, h1, h2⟩ := hP
    rcases h k hk with h' | h' <;> simp_all
  · rfl

/-! ### Rokhlin towers and new-information zones -/

/-- **Prefix value of order one.** For every binary sequence $x = (x_i)_{i \in \mathbb{N}}$, the
prefix value of order $1$ is $v_1(x) = x_2 F_2$, where $F_2 = 1$ is the second Fibonacci number.
It equals $x_2$: it is $1$ if $x_2 = 1$ and $0$ otherwise.

Source: Yohan Hosten, *On the Variation of the Sum of Digits in the Zeckendorf Representation:
An Algorithm to Compute the Distribution and Mixing Properties*, Journal of Integer Sequences 27
(2024), Article 24.3.2, Section 3.1 (characteristic lemma: towers of order `1`). -/
public theorem zeckAdicPrefixValue_one (x : ℕ → Bool) :
    zeckAdicPrefixValue 1 x = if x 2 = true then 1 else 0 := by
  simp [zeckAdicPrefixValue]

/-- **$\mathrm{CST}_1$ is empty for every positive shift.** For every $r \ge 1$, the set
$\mathrm{CST}_1$ for the shift $r$ is empty.

Source: Yohan Hosten, *On the Variation of the Sum of Digits in the Zeckendorf Representation:
An Algorithm to Compute the Distribution and Mixing Properties*, Journal of Integer Sequences 27
(2024), Article 24.3.2, Section 5.1 ("We observe `CST_1 = ∅`"). -/
public theorem zeckCST_one {r : ℕ} (hr : 1 ≤ r) : zeckCST r 1 = ∅ := by
  have h2 : Nat.fib (1 + 1) = 1 := rfl
  have h3 : Nat.fib (1 + 2) = 2 := rfl
  ext x
  constructor
  · rintro (h | ⟨hle, hlt⟩)
    · rw [h2] at h
      exact absurd h (Nat.not_lt.mpr (Nat.le_trans hr (Nat.le_add_left r _)))
    · rw [h2] at hle
      rw [h3] at hlt
      exact absurd hlt (Nat.not_lt.mpr (Nat.add_le_add hle hr))
  · exact False.elim

/-- **New-information zones lie in $\mathrm{CST}_k$.** For all $r, k \in \mathbb{N}$, the
new-information zone $\mathrm{NIZ}_k$ of order $k$ for the shift $r$ is contained in the set
$\mathrm{CST}_k$ for the shift $r$.

Source: Yohan Hosten, *On the Variation of the Sum of Digits in the Zeckendorf Representation:
An Algorithm to Compute the Distribution and Mixing Properties*, Journal of Integer Sequences 27
(2024), Article 24.3.2, Section 5.1 (characteristic lemma for `NIZ_k`). -/
public theorem zeckNIZ_subset_zeckCST (r k : ℕ) : zeckNIZ r k ⊆ zeckCST r k :=
  fun _ hx => hx.1

end

end MetaMathlibExt
