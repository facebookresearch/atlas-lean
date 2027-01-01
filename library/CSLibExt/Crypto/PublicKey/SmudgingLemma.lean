/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Framework.Asymptotic
public import MathlibExt.Probability.TotalVariationDistance
public import MathlibExt.InformationTheory.TotalVariationProduct
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Uniform

/-!
# The integer smudging lemma

Let `U` be the uniform distribution on the integer interval `{-B', …, B'}` with `B' ≥ 1`
(`Measure.uniformOfFinset (Finset.Icc (-B') B')`). Shifting `U` by a fixed integer `e` with
`|e| ≤ B` moves it by total variation distance at most `B / B'`. For `m` independent copies
(`Measure.pi`), shifting by a vector whose coordinates are bounded by `B` in absolute value moves
the product law by at most `m * B / B'`. If `B / B'` is negligible in the index of a family, so is
the distance.

The proof counts. The distribution and its shift are uniform on two sets of the same size, so on
any set their masses differ by at most the size of the shifted set's difference with the original
set, divided by the common size. In dimension one this difference has at most `|e|` points. In
dimension `m` the shift acts coordinatewise (`Measure.pi_map_pi`), and the bound follows from the
one-dimensional one by `totalVariationDist_pi_le`.

## Main results

* `instIsProbabilityMeasureUniformOfFinsetIcc`: the uniform distribution on `{-b, …, b}` is a
  probability measure.
* `smudging_lemma`: the one-dimensional bound, the `m`-dimensional bound and the negligible
  family form.

## References

* [G. Asharov, A. Jain, A. López-Alt, E. Tromer, V. Vaikuntanathan and D. Wichs, *Multiparty
  Computation with Low Communication, Computation and Interaction via Threshold FHE*
  (§2, Lemma 1, p. 488)][asharov2012multiparty].
* [L. Ducas and D. Stehlé, *Sanitization of FHE Ciphertexts* (§1, p. 295; §2.2, p. 299)]
  [ducas2016sanitization].
-/

@[expose] public section

namespace Cslib.Crypto.Smudging

open MeasureTheory MathlibExt.Probability.TotalVariationDistance Finset

/-- **The uniform distribution on `{-b, …, b}` is a probability measure.** For every natural
number $b$, the uniform measure `Measure.uniformOfFinset` on the integer interval
$\{-b, \dots, b\}$ has total mass $1$. -/
instance instIsProbabilityMeasureUniformOfFinsetIcc (b : ℕ) :
    IsProbabilityMeasure (Measure.uniformOfFinset (Icc (-(b : ℤ)) b)) := by
  constructor
  have h : (#(Icc (-(b : ℤ)) b) : ENNReal) ≠ 0 := by
    have : (0 : ℤ) ∈ Icc (-(b : ℤ)) b := by simp
    exact_mod_cast (Finset.card_pos.mpr ⟨0, this⟩).ne'
  simpa [Measure.uniformOfFinset_apply] using ENNReal.div_self h (by simp)

/-- Two finite sets of the same size: the numbers of their points in any set differ by at most
the size of their difference. -/
private theorem abs_card_filter_sub_le {α : Type*} [DecidableEq α] {P Q : Finset α}
    (hPQ : #P = #Q) (S : Set α) [DecidablePred (· ∈ S)] :
    |(#(P.filter (· ∈ S)) : ℝ) - #(Q.filter (· ∈ S))| ≤ #(P \ Q) := by
  have bound (A B : Finset α) :
      (#(A.filter (· ∈ S)) : ℝ) - #(B.filter (· ∈ S)) ≤ #(A \ B) := by
    rw [sub_le_iff_le_add]
    norm_cast
    have hsub : A.filter (· ∈ S) \ B.filter (· ∈ S) ⊆ A \ B := by grind
    exact card_le_card_sdiff_add_card.trans (Nat.add_le_add_right (card_le_card hsub) _)
  refine abs_sub_le_iff.mpr ⟨bound P Q, ?_⟩
  rw [card_sdiff_comm hPQ]
  exact bound Q P

/-- On every set, the shift of a uniform distribution on a finite set and the distribution itself
differ by at most the size of the shifted set's difference with the set, divided by the size of
the set. -/
private theorem abs_uniformOfFinset_map_add_sub_le {G : Type*} [AddGroup G] [DecidableEq G]
    [MeasurableSpace G] [Countable G] [MeasurableSingletonClass G]
    (Q : Finset G) (e : G) (S : Set G) :
    |((Measure.uniformOfFinset Q).map (e + ·) S).toReal - (Measure.uniformOfFinset Q S).toReal| ≤
      #(Q.map (addLeftEmbedding e) \ Q) / #Q := by
  classical
  rw [Measure.map_apply (measurable_of_countable _) S.to_countable.measurableSet]
  simp only [Measure.uniformOfFinset_apply, ENNReal.toReal_div, ENNReal.toReal_natCast]
  rw [← sub_div, abs_div, Nat.abs_cast]
  have h := abs_card_filter_sub_le (Q := Q) (card_map (addLeftEmbedding e)) S
  rw [filter_map, card_map] at h
  exact div_le_div_of_nonneg_right h (by positivity)

/-- Shifting the interval `{-b, …, b}` by `e` leaves at most `|e|` points outside it. -/
private theorem card_map_add_Icc_sdiff_le (b : ℕ) (e : ℤ) :
    (#((Icc (-(b : ℤ)) b).map (addLeftEmbedding e) \ Icc (-(b : ℤ)) b) : ℤ) ≤ |e| := by
  have inter (a b c d : ℤ) : Icc a b ∩ Icc c d = Icc (max a c) (min b d) := by
    simp only [← coe_inj, coe_inter, coe_Icc, Set.Icc_inter_Icc]
  simp only [map_add_left_Icc, card_sdiff, inter, Int.card_Icc, abs_eq_max_neg]
  omega

/-- **Integer smudging lemma.** Let $U_{B'}$ be the uniform distribution on the integer interval
$I = \{-B', \dots, B'\}$, which has $2B' + 1$ points, and let $\Delta$ be the total variation
distance `totalVariationDist`, the supremum over measurable sets $S$ of $|\mu(S) - \nu(S)|$.

1. For natural numbers $B$ and $B' \ge 1$ and every integer $e$ with $|e| \le B$, the shift
   $e + U_{B'}$ (the image of $U_{B'}$ under $x \mapsto e + x$) satisfies
   $\Delta(e + U_{B'}, U_{B'}) \le B / B'$.
2. For natural numbers $B$ and $B' \ge 1$, every dimension $m$ (the case $m = 0$ included) and
   every $e \in \mathbb{Z}^m$ with $|e_i| \le B$ for all $i$, let $U_{B'}^m$ be the law of $m$
   independent coordinates each distributed as $U_{B'}$ (`Measure.pi`). Then
   $\Delta(e + U_{B'}^m, U_{B'}^m) \le m B / B'$.
3. For families indexed by $n \in \mathbb{N}$, with natural numbers $B_n$ and $B'_n \ge 1$ and
   integers $e_n$ with $|e_n| \le B_n$: if $n \mapsto B_n / B'_n$ is a negligible advantage
   (`NegligibleAdv`), then so is $n \mapsto \Delta(e_n + U_{B'_n}, U_{B'_n})$.

Part 2 is derived here.

Source: [G. Asharov, A. Jain, A. López-Alt, E. Tromer, V. Vaikuntanathan and D. Wichs,
*Multiparty Computation with Low Communication, Computation and Interaction via Threshold FHE*
(§2, Lemma 1, p. 488)][asharov2012multiparty] states part 3 for positive integers $B$ and $B'$
depending on the security parameter, a fixed integer $e$ with $|e| \le B$, and $B / B'$
negligible; the second source credits it for the bound of part 1. [L. Ducas and D. Stehlé,
*Sanitization of FHE Ciphertexts* (§1, p. 295; §2.2, p. 299)][ducas2016sanitization] states
the bound of part 1 for the uniform distribution on $[-B', B']$ and its shift by $c$ with
$|c| \le B$ (§1, p. 295), and defines the statistical distance of two distributions on a
countable set as half their $\ell_1$ distance (§2.2, p. 299); this declaration uses the supremum
form `totalVariationDist` instead. -/
theorem smudging_lemma :
    (∀ {B Bsm : ℕ}, 1 ≤ Bsm → ∀ e : ℤ, |e| ≤ B →
      totalVariationDist ((Measure.uniformOfFinset (Icc (-(Bsm : ℤ)) Bsm)).map (e + ·))
        (Measure.uniformOfFinset (Icc (-(Bsm : ℤ)) Bsm)) ≤ (B : ℝ) / Bsm) ∧
    (∀ {B Bsm : ℕ}, 1 ≤ Bsm → ∀ (m : ℕ) (e : Fin m → ℤ), (∀ i, |e i| ≤ B) →
      totalVariationDist
        ((Measure.pi fun _ : Fin m => Measure.uniformOfFinset (Icc (-(Bsm : ℤ)) Bsm)).map (e + ·))
        (Measure.pi fun _ : Fin m => Measure.uniformOfFinset (Icc (-(Bsm : ℤ)) Bsm)) ≤
        (m * B : ℝ) / Bsm) ∧
    (∀ (B Bsm : ℕ → ℕ) (e : ℕ → ℤ), (∀ n, 1 ≤ Bsm n) → (∀ n, |e n| ≤ B n) →
      Cslib.Crypto.Framework.NegligibleAdv (fun n => (B n : ℝ) / Bsm n) →
      Cslib.Crypto.Framework.NegligibleAdv fun n =>
        totalVariationDist ((Measure.uniformOfFinset (Icc (-(Bsm n : ℤ)) (Bsm n))).map (e n + ·))
          (Measure.uniformOfFinset (Icc (-(Bsm n : ℤ)) (Bsm n)))) := by
  -- the one-dimensional bound
  have one : ∀ {B Bsm : ℕ}, 1 ≤ Bsm → ∀ e : ℤ, |e| ≤ B →
      totalVariationDist ((Measure.uniformOfFinset (Icc (-(Bsm : ℤ)) Bsm)).map (e + ·))
        (Measure.uniformOfFinset (Icc (-(Bsm : ℤ)) Bsm)) ≤ (B : ℝ) / Bsm := by
    intro B Bsm hBsm e he
    refine ciSup_le fun S => (abs_uniformOfFinset_map_add_sub_le _ e S.1).trans ?_
    refine div_le_div₀ (by positivity) ?_ (Nat.cast_pos.mpr hBsm) (Nat.cast_le.mpr ?_)
    · exact_mod_cast (card_map_add_Icc_sdiff_le Bsm e).trans he
    · rw [Int.card_Icc]
      omega
  refine ⟨one, ?_, ?_⟩
  · intro B Bsm hBsm m e he
    set U := Measure.uniformOfFinset (Icc (-(Bsm : ℤ)) Bsm)
    have hmap : (Measure.pi fun _ : Fin m => U).map (e + ·) =
        Measure.pi fun i => U.map (e i + ·) :=
      Measure.pi_map_pi (f := fun i x => e i + x) fun _ => (measurable_of_countable _).aemeasurable
    calc _ = totalVariationDist (Measure.pi fun i => U.map (e i + ·)) (Measure.pi fun _ => U) := by
          congr 1
      _ ≤ ∑ i : Fin m, totalVariationDist (U.map (e i + ·)) U :=
          MathlibExt.InformationTheory.TotalVariationProduct.totalVariationDist_pi_le _ _
      _ ≤ ∑ _i : Fin m, (B : ℝ) / Bsm := Finset.sum_le_sum fun i _ => one hBsm (e i) (he i)
      _ = (m * B : ℝ) / Bsm := by simp [Finset.sum_const]; ring
  · intro B Bsm e hBsm he ⟨r, hr, hle⟩
    exact ⟨r, hr, fun n => (one (hBsm n) (e n) (he n)).trans (hle n)⟩

end Cslib.Crypto.Smudging
