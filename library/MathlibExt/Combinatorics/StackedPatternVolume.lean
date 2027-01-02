/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.ContinuousTuran
import all MathlibExt.Combinatorics.ContinuousTuran
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Volume bounds for stacked patterns

At any family of sufficiently separated heights, the common horizontal section of a
stack-avoiding open set avoids the base pattern. Counting separated height tuples in each
vertical fiber then bounds the whole volume, with a constant independent of the pattern.
-/

namespace MetaMathlibExt
open Set MeasureTheory
namespace StackedPatternVolume

private lemma volume_snoc {d : ℕ} :
    MeasurePreserving (fun p : (Fin d → ℝ) × ℝ =>
      Fin.snoc (α := fun _ : Fin (d + 1) => ℝ) p.1 p.2) volume volume := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) (Fin.last d)
  have h := (volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) (Fin.last d)).symm e
  have swap : MeasurePreserving (Prod.swap : (Fin d → ℝ) × ℝ → _) volume volume := by
    rw [Measure.volume_eq_prod, Measure.volume_eq_prod (α := ℝ)]
    exact Measure.measurePreserving_swap
  convert h.comp swap using 1
  funext p; apply e.injective
  rw [Function.comp_apply, MeasurableEquiv.apply_symm_apply]
  apply Prod.ext
  · change Fin.snoc (α := fun _ : Fin (d + 1) => ℝ) p.1 p.2 (Fin.last d) = p.2
    rw [Fin.snoc_last]
  · funext i
    change Fin.snoc (α := fun _ : Fin (d + 1) => ℝ) p.1 p.2 ((Fin.last d).succAbove i) = p.1 i
    rw [Fin.succAbove_last]; exact Fin.snoc_castSucc ..

private def stack {d : ℕ} (P : Set (Fin d → ℝ)) (t : ℕ) (c : ℝ) : Set (Fin (d + 1) → ℝ) :=
  {v | Fin.init v ∈ P ∧ ∃ i : ℕ, 1 ≤ i ∧ i ≤ t ∧ v (Fin.last d) = i * c}

-- Extend the expanding maps on the base by sending each marked height to its chosen slice.
private lemma contains_stack {d t : ℕ} {c : ℝ} (hc : 0 < c) {z : Fin t → ℝ}
    (hz : ∀ i j : Fin t, i < j → z i + (((j : ℕ) : ℝ) - (i : ℕ)) * c ≤ z j)
    {P : Set (Fin d → ℝ)} {S : Set (Fin (d + 1) → ℝ)}
    (h : ContainsPatternD {p | ∀ i, Fin.snoc p (z i) ∈ S} P) :
    ContainsPatternD S (stack P t c) := by
  obtain ⟨g, hg, hmap⟩ := h
  let f (s : ℝ) := if h : ⌊s / c⌋₊ - 1 < t then z ⟨⌊s / c⌋₊ - 1, h⟩ else 0
  have hf (i : ℕ) (hi : 1 ≤ i) (hit : i ≤ t) : f (i * c) = z ⟨i - 1, by omega⟩ := by
    simp only [f, mul_div_cancel_right₀ _ hc.ne', Nat.floor_natCast,
      dite_eq_left (by omega : i - 1 < t)]
  refine ⟨Fin.snoc g f, ?_, ?_⟩
  · intro k; refine Fin.lastCases ?_ (fun j => ?_) k
    · rintro p ⟨_, i, hi, hit, hp⟩ q ⟨_, j, hj, hjt, hq⟩ hlt
      simp only [Fin.snoc_last, hp, hq] at hlt ⊢
      have hji : j < i := by exact_mod_cast (lt_of_mul_lt_mul_right hlt hc.le)
      rw [hf i hi hit, hf j hj hjt]
      have gap := hz ⟨j - 1, by omega⟩ ⟨i - 1, by omega⟩ (by simp; omega)
      simp only [Nat.cast_sub hi, Nat.cast_sub hj, Nat.cast_one] at gap
      linarith
    · intro p hp q hq hlt
      simpa only [Fin.snoc_castSucc, Fin.init] using hg j (Fin.init p) hp.1 (Fin.init q) hq.1 hlt
  · rintro p ⟨hp, i, hi, hit, hpi⟩
    convert hmap (Fin.init p) hp ⟨i - 1, by omega⟩ using 1
    funext k; refine Fin.lastCases ?_ (fun j => ?_) k
    · simp only [Fin.snoc_last, hpi, hf i hi hit]
    · simp only [Fin.snoc_castSucc, Fin.init]

private lemma avoiding_volume {d t : ℕ} (ht : 2 ≤ t) {c n : ℝ} (hc : 0 < c) (hn : 0 < n)
    (P : Set (Fin d → ℝ)) {S : Set (Fin (d + 1) → ℝ)} (hS : IsOpen S)
    (hSn : S ⊆ Icc 0 (fun _ => n)) (hfree : ¬ ContainsPatternD S (stack P t c)) :
    volume.real S ≤ t * (opxD d n P ^ (1 / t : ℝ) * n ^ ((d : ℝ) + 1 - d / t)) +
      t * (c * n ^ d) := by
  let Φ (p : (Fin d → ℝ) × ℝ) := Fin.snoc (α := fun _ : Fin (d + 1) => ℝ) p.1 p.2
  have hΦ : MeasurePreserving Φ volume volume := volume_snoc
  have hV : volume (Icc (0 : Fin d → ℝ) (fun _ => n)) = ENNReal.ofReal (n ^ d) := by
    simp [Real.volume_Icc_pi, ENNReal.ofReal_pow hn.le]
  have hmem {p : Fin d → ℝ} {z : ℝ} (h : Fin.snoc p z ∈ S) :
      p ∈ Icc 0 (fun _ => n) ∧ z ∈ Icc 0 n := by
    obtain ⟨hl, hu⟩ := hSn h
    exact ⟨⟨fun j => by simpa using hl j.castSucc, fun j => by simpa using hu j.castSucc⟩,
      by simpa using hl (Fin.last d), by simpa using hu (Fin.last d)⟩
  have hs := opxD_plus_stack_isTheta.volume_le_of_sections ht hc hn (pow_nonneg hn.le d)
    (opxD_nonneg d n P) hV (hΦ.measurable hS.measurableSet) (fun q hq => hmem hq) (by
      intro z hz
      let T := {p : Fin d → ℝ | ∀ i, Fin.snoc p (z i) ∈ S}
      change volume T ≤ ENNReal.ofReal (opxD d n P)
      have hT : IsOpen T := by
        change IsOpen {p : Fin d → ℝ | ∀ i, Fin.snoc p (z i) ∈ S}
        rw [ofPred_forall]; apply isOpen_iInter_of_finite; intro i
        apply hS.preimage; apply continuous_pi; intro k
        refine Fin.lastCases ?_ (fun j => ?_) k
        · simpa only [Fin.snoc_last] using (continuous_const (y := z i))
        · simpa only [Fin.snoc_castSucc] using
            (continuous_apply j : Continuous (fun p : Fin d → ℝ => p j))
      have hsub : T ⊆ Icc 0 (fun _ => n) := fun p hp => (hmem (hp ⟨0, by omega⟩)).1
      have hfin : volume T ≠ ⊤ := measure_ne_top_of_subset hsub (hV ▸ ENNReal.ofReal_ne_top)
      rw [← ENNReal.ofReal_toReal hfin]
      exact ENNReal.ofReal_le_ofReal
        (volumeReal_le_opxD hT hsub (fun h => hfree (contains_stack hc hz h))))
  have hpow : (opxD d n P * n ^ t) ^ (1 / (t : ℝ)) *
      (n ^ d) ^ (1 / ((t : ℝ) / (t - 1))) = opxD d n P ^ (1 / (t : ℝ)) *
        n ^ ((d : ℝ) + 1 - d / t) := by
    rw [Real.mul_rpow (opxD_nonneg ..) (pow_nonneg hn.le _), mul_assoc]
    congr 1
    rw [← Real.rpow_natCast n t, ← Real.rpow_natCast n d, ← Real.rpow_mul hn.le,
      ← Real.rpow_mul hn.le, ← Real.rpow_add hn]
    congr 1; have ht0 : (t : ℝ) ≠ 0 := by positivity
    have ht1 : (1 : ℝ) < t := by exact_mod_cast ht
    field_simp; ring
  simpa only [measureReal_def, hΦ.measure_preimage hS.measurableSet.nullMeasurableSet, hpow]
    using hs

end StackedPatternVolume

/-- **Upper bound for continuous Turán numbers of stacked patterns.** Let $d \ge 2$ and $t \ge 2$
be natural numbers and let $c > 0$. For $P \subseteq \mathbb{R}^d$ let
$Q_{P,t,c} = \{(x, ic) : x \in P,\ i \in \{1, \dots, t\}\} \subseteq \mathbb{R}^{d+1}$. Then there
is a real constant $K$, depending only on $d$, $t$ and $c$, such that for every
$P \subseteq \mathbb{R}^d$ and every real $n > 0$,
$\mathrm{opx}(n, Q_{P,t,c}, d + 1) \le
K \left(\mathrm{opx}(n, P, d)^{1/t} \, n^{d + 1 - d/t} + n^d\right)$.

Source: Jesse Geneson, *Continuous Turán Numbers*, INTEGERS 24 (2024), Article A1, Theorem 5.16
(`integers-2024-A1-thm-5-16`); `Q_{P,t,c}` as defined before it. -/
public theorem opxD_stack_le (d t : ℕ) (hd : 2 ≤ d) (ht : 2 ≤ t) {c : ℝ} (hc : 0 < c) :
    ∃ K : ℝ, ∀ (P : Set (Fin d → ℝ)) (n : ℝ), 0 < n →
      opxD (d + 1) n {v | Fin.init v ∈ P ∧ ∃ i : ℕ, 1 ≤ i ∧ i ≤ t ∧ v (Fin.last d) = i * c} ≤
        K * (opxD d n P ^ (1 / t : ℝ) * n ^ ((d : ℝ) + 1 - d / t) + n ^ d) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hd
  refine ⟨t * max 1 c, fun P n hn => ?_⟩
  have hM := opxD_nonneg (2 + k) n P
  apply Real.sSup_le _ (by positivity)
  rintro _ ⟨S, ⟨hS, hSn, hfree⟩, rfl⟩
  refine (StackedPatternVolume.avoiding_volume ht hc hn P hS hSn hfree).trans ?_
  rw [mul_add, mul_assoc, mul_assoc]
  apply add_le_add <;> apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg t)
  · exact le_mul_of_one_le_left (by positivity) (le_max_left ..)
  · exact mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)

end MetaMathlibExt
