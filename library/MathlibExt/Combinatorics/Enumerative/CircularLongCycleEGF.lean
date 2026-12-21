/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.PowerSeries.Exp
public import MathlibExt.Combinatorics.Enumerative.AssociatedStirlingEulerianCircularRMinusPermEGFEq
-- Reuse the unrestricted cycle exponential already proved in the fixed-cycle enumeration.
import MathlibExt.Combinatorics.Enumerative.AssociatedStirlingEulerianPermEGFCycleCountEq
import MathlibExt.RingTheory.MvPowerSeries.Exponential

/-! # Removing specified lengths from the series of circular permutations -/

namespace MetaMathlibExt

open PowerSeries

private noncomputable abbrev circularSeries {R : Type*} [CommRing R] [Algebra ℚ R]
    (x : R) (p : ℕ → Prop) [DecidablePred p] : PowerSeries R :=
  permExcedanceCycleEGF (fun n σ ↦ (0 < n ∧ ∀ i j, σ.SameCycle i j) ∧ p n) x 1

private lemma circular_zero {R : Type*} [CommRing R] [Algebra ℚ R]
    (x : R) (p : ℕ → Prop) [DecidablePred p] : constantCoeff (circularSeries x p) = 0 := by
  rw [← coeff_zero_eq_constantCoeff, circularSeries, coeff_permExcedanceCycleEGF]; simp

-- The series of all nonempty circular permutations.
private noncomputable abbrev allCircular {R : Type*} [CommRing R] [Algebra ℚ R] (x : R) :
    PowerSeries R :=
  permExcedanceCycleEGF (fun n σ ↦ 0 < n ∧ ∀ i j, σ.SameCycle i j) x 1

private lemma allCircular_zero {R : Type*} [CommRing R] [Algebra ℚ R] (x : R) :
    constantCoeff (allCircular x) = 0 := by
  rw [← coeff_zero_eq_constantCoeff, allCircular, coeff_permExcedanceCycleEGF]; simp

-- Size is fixed within each coefficient, so no permutation meets both predicates.
private lemma circular_split {R : Type*} [CommRing R] [Algebra ℚ R]
    (x : R) (p : ℕ → Prop) [DecidablePred p] :
    circularSeries x (fun n ↦ ¬p n) = allCircular x - circularSeries x p := by
  ext n; rw [map_sub]; simp only [circularSeries, allCircular, coeff_permExcedanceCycleEGF]
  by_cases h : p n <;> simp [h]

private lemma exp_sub {R : Type*} [CommRing R] [Algebra ℚ R] (f g : PowerSeries R)
    (hf : constantCoeff f = 0) (hg : constantCoeff g = 0) :
    subst (f - g) (exp R) = subst f (exp R) * subst (-g) (exp R) := by
  rw [constantCoeff_eq] at hf hg
  have hneg : MvPowerSeries.constantCoeff (-g) = 0 := by rw [map_neg, hg, neg_zero]
  rw [sub_eq_add_neg, ← MvPowerSeries.expOfConstantCoeffZero_eq_subst f hf,
    ← MvPowerSeries.expOfConstantCoeffZero_eq_subst (-g) hneg,
    ← MvPowerSeries.expOfConstantCoeffZero_add hf hneg,
    MvPowerSeries.expOfConstantCoeffZero_eq_subst]

/-- **Excluding prescribed cycle lengths from the circular series.** Let $A$ be the exponential
generating function of all permutations with weight $x$ per excedance, over a commutative
rational algebra. For a set $S$ of lengths, let $C_S$ count nonempty single cycles with length
in $S$ using the same weights. Then $\exp(C_{S^{\mathrm c}})=A\exp(-C_S)$ as formal series.

Source: I.-N. M. Rakotoson and F. Rakotondrajao, *Associated Stirling Eulerian Numbers and
Their q-Analogues*, [Theorems 6 and 9, (9) and (12), pp. 4–5](https://cs.uwaterloo.ca/journals/JIS/VOL28/Rakotoson/rakoto12.pdf#page=5),
relate the unrestricted circular series to $A$ and remove the lengths at most $r$ for $r\ge2$.
The formula for an arbitrary set of excluded lengths is derived here. -/
public theorem exp_circularPermEGF_excluding_lengths {R : Type*} [CommRing R] [Algebra ℚ R]
    (x : R) (p : ℕ → Prop) [DecidablePred p] :
    subst (permExcedanceCycleEGF (fun n σ ↦ (0 < n ∧ ∀ i j, σ.SameCycle i j) ∧ ¬p n) x 1)
      (exp R) = permExcedanceCycleEGF (fun _ _ ↦ True) x 1 *
        subst (-(permExcedanceCycleEGF (fun n σ ↦ (0 < n ∧ ∀ i j, σ.SameCycle i j) ∧ p n) x 1))
          (exp R) := by
  change subst (circularSeries x (fun n ↦ ¬p n)) (exp R) = _ * subst (-(circularSeries x p)) _
  rw [circular_split, exp_sub _ _ (allCircular_zero x) (circular_zero x p),
    exp_circularPermEGF_eq_permEGF]

/-- **Excedance generating function of circular permutations of more than $r$ objects.** Let $R$
be a commutative $\mathbb{Q}$-algebra, $x \in R$ and $r \ge 2$, and work with formal power series
in $u$ over $R$. For a permutation $\sigma$ let $e(\sigma)$ be its number of excedances (indices
$i$ with $\sigma(i) > i$). For $j \ge 0$ let $A_j(x) = \sum_{\sigma} x^{e(\sigma)}$, summed over
all permutations $\sigma$ of $j$ objects, and let $A(x,u) = \sum_{n \ge 0} A_n(x)\, u^n/n!$. Let
$C^{r+}(x,u) = \sum_{n \ge r+1} \sum_{\sigma} x^{e(\sigma)} u^n/n!$, where the inner sum runs over
the circular permutations $\sigma$ of $n$ objects (those with a single cycle through all $n$
points). Then
$$\exp C^{r+}(x,u) =
A(x,u) \exp\Bigl(-u - x \sum_{i=1}^{r-1} A_i(x)\, \frac{u^{i+1}}{(i+1)!}\Bigr).$$

This is the identity
$C^{r+}(x,u) = \ln\bigl(A(x,u) \exp(-u - x \sum_{i=1}^{r-1} A_i(x)\, u^{i+1}/(i+1)!)\bigr)$
written in exponential form.

Source: Imboa-Navalona Manjaka Rakotoson and Fanja Rakotondrajao, *Associated
Stirling Eulerian Numbers and Their q-Analogues*, Journal of Integer Sequences 28
(2025), Article 25.5.7, [Theorem 9, (12), p. 5](https://cs.uwaterloo.ca/journals/JIS/VOL28/Rakotoson/rakoto12.pdf#page=5).
The logarithmic identity is expressed by formal exponential substitution over a commutative
rational algebra. -/
public theorem exp_circularRPlusPermEGF_eq {R : Type*} [CommRing R] [Algebra ℚ R]
    (x : R) (r : ℕ) (hr : 2 ≤ r) :
    PowerSeries.subst
        (permExcedanceCycleEGF (fun n σ => (0 < n ∧ ∀ i j, σ.SameCycle i j) ∧ r + 1 ≤ n) x 1)
        (PowerSeries.exp R) =
      permExcedanceCycleEGF (fun _ _ => True) x 1 *
        PowerSeries.subst
          (-(PowerSeries.X + ∑ i ∈ Finset.Icc 1 (r - 1),
            PowerSeries.C ((((i + 1).factorial : ℚ)⁻¹) •
              (x * ∑ σ : Equiv.Perm (Fin i), x ^ excedanceCount i σ)) *
              PowerSeries.X ^ (i + 1)))
          (PowerSeries.exp R) := by
  rw [← circularRMinusPermEGF_eq x r (by omega)]
  rw [← exp_circularPermEGF_excluding_lengths x (fun n ↦ n ≤ r)]
  congr 1
  apply PowerSeries.ext; intro n
  simp only [coeff_permExcedanceCycleEGF, Nat.not_le, Nat.succ_le_iff]

end MetaMathlibExt
