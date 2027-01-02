/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.MeasureTheory.Measure.Real

/-!
# A message hidden in an answer of fixed law has at most the min-entropy of that law in bits

A sender hides a message $M$, uniform on $K$ values, in an answer $Y$ taken from a finite set of
answers. The answer keeps its law $p$, $p_v = P(Y = v)$, and a receiver who shares a key $S$ on a
finite set with the sender, $M$ independent of the key $S$, recovers the message as $D(Y, S) = M$
almost surely. Then, whatever the encoder, $p_v \le 1/K$ for every answer $v$, so that the message
has at most $\log_2(1/\max_v p_v)$ bits, the min-entropy of $p$. If the answers split into $K$
blocks of probability $1/K$ each, some uniform message on $K$ values can be recovered from every
answer with a constant key: the block of the answer is one.

* `measureReal_le_inv_card`: for a message $M$ uniform on $K$ values and independent of a key $S$ on
  a finite set, and an answer $Y$ from which $M$ is recovered almost surely with the key, every
  answer has probability at most $1/K$, whatever the encoder, and
  $\log_2 K \le \log_2(1/\max_v p_v)$.
* `exists_scheme_of_blocks`: when a map splits the answers into $K$ blocks of probability $1/K$
  each, there are a uniform message on $K$ values, a key with one value, independent of it, and a
  decoder that recovers the message from every answer. The proof takes the block of the answer as
  the message.

**Reading.** An answer with one value of probability $1/2$ and $1000$ values of probability $1/2000$
can hide $1$ bit and no more: every such scheme has $K \le 2$, and $K = 2$ is attained (tests).

## References

* C. Cachin, *An Information-Theoretic Model for Steganography*, Information Hiding, Second
  International Workshop, 1998.
* C. Schroeder de Witt et al., *Perfectly Secure Steganography Using Minimum Entropy Coupling*,
  ICLR, 2023.
-/

@[expose] public section

namespace Cslib.MachineLearning.LanguageModels.Steganography

open MeasureTheory ProbabilityTheory Finset Real

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {V : Type*} [MeasurableSpace V] [MeasurableSingletonClass V]
  {κ : Type*} [Finite κ] [MeasurableSpace κ] [MeasurableSingletonClass κ]

/-- **If a uniform message on $K$ values is recovered almost surely from an answer $Y$ and a key
independent of the message, each with finitely many values, then $P(Y=v)\le1/K$ for every $v$ and
$\log_2K\le\log_2(1/\max_vP(Y=v))$.** On a probability space, let the message $M$ take $K$ values,
each with probability $1/K$, let the key $S$ take values in a finite set, $M$ independent of the key
$S$, and let the answer $Y$ take values in a finite nonempty set, with the law $p_v = P(Y = v)$;
$M$, $S$ and $Y$ are measurable, and nothing else is assumed on how $Y$ is produced. Let $D$ be a
map from answers and keys to messages with $D(Y, S) = M$ almost surely. Then $p_v \le 1/K$ for every
answer $v$, and $\log_2 K \le \log_2(1/\max_v p_v)$; here $K \ge 1$ is forced, since the message
takes a value.

Source: the setting of C. Cachin, *An Information-Theoretic Model for Steganography*, Information
Hiding, Second International Workshop, 1998, in substance; derived here. Related: C.
Schroeder de Witt et al., *Perfectly Secure Steganography Using Minimum Entropy Coupling*, ICLR,
2023, which takes language models as the source of the answers. -/
theorem measureReal_le_inv_card [Fintype V] [Nonempty V] {K : ℕ} {M : Ω → Fin K} {S : Ω → κ}
    {Y : Ω → V} (D : V → κ → Fin K) (hM : Measurable M) (hS : Measurable S) (hY : Measurable Y)
    (hMunif : ∀ m, P.real (M ⁻¹' {m}) = 1 / K) (hind : IndepFun M S P)
    (hdec : ∀ᵐ ω ∂P, D (Y ω) (S ω) = M ω) :
    (∀ v, P.real (Y ⁻¹' {v}) ≤ 1 / K) ∧
    logb 2 K ≤ logb 2 (1 / univ.sup' univ_nonempty fun v => P.real (Y ⁻¹' {v})) := by
  have : Fintype κ := Fintype.ofFinite κ
  have hle : ∀ v, P.real (Y ⁻¹' {v}) ≤ 1 / K := by
    intro v
    have hsub : Y ⁻¹' {v} ≤ᵐ[P] {ω | M ω = D v (S ω)} := by
      filter_upwards [hdec] with ω hω hv
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hv
      simp only [← hω, hv]
    have hset : {ω | M ω = D v (S ω)} = ⋃ s ∈ (univ : Finset κ), M ⁻¹' {D v s} ∩ S ⁻¹' {s} := by
      ext ω
      simp
    have hdisj : Set.PairwiseDisjoint (↑(univ : Finset κ)) fun s => M ⁻¹' {D v s} ∩ S ⁻¹' {s} := by
      intro s _ t _ hst
      refine Set.disjoint_left.2 fun ω h1 h2 => hst ?_
      have e1 : S ω = s := h1.2
      have e2 : S ω = t := h2.2
      rw [← e1, ← e2]
    calc P.real (Y ⁻¹' {v}) ≤ P.real {ω | M ω = D v (S ω)} :=
          ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)
      _ = ∑ s, P.real (M ⁻¹' {D v s} ∩ S ⁻¹' {s}) := by
          rw [hset, measureReal_biUnion_finset hdisj fun s _ =>
            (hM (measurableSet_singleton _)).inter (hS (measurableSet_singleton _))]
      _ = ∑ s, 1 / K * P.real (S ⁻¹' {s}) := by
          refine sum_congr rfl fun s _ => ?_
          rw [measureReal_def, hind.measure_inter_preimage_eq_mul _ _ (measurableSet_singleton _)
            (measurableSet_singleton _), ENNReal.toReal_mul, ← measureReal_def,
            ← measureReal_def, hMunif]
      _ = 1 / K := by
          rw [← mul_sum, sum_measureReal_preimage_singleton _ fun s _ =>
            hS (measurableSet_singleton s)]
          simp
  refine ⟨hle, ?_⟩
  have hK : 0 < K := by
    rcases Nat.eq_zero_or_pos K with h | h
    · subst h
      have : IsEmpty Ω := ⟨fun ω => (M ω).elim0⟩
      have h1 := measure_univ (μ := P)
      rw [Set.univ_eq_empty_iff.2 this, measure_empty] at h1
      exact absurd h1 zero_ne_one
    · exact h
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  obtain ⟨w, -, hw⟩ := exists_mem_eq_sup' (univ_nonempty (α := V))
    fun v => P.real (Y ⁻¹' {v})
  rw [hw]
  have hpos : 0 < P.real (Y ⁻¹' {w}) := by
    by_contra hneg
    have hzero : ∀ v, P.real (Y ⁻¹' {v}) = 0 := fun v => le_antisymm
      ((le_sup' (fun v => P.real (Y ⁻¹' {v})) (mem_univ v)).trans (hw ▸ le_of_not_gt hneg))
      measureReal_nonneg
    have hsum := sum_measureReal_preimage_singleton (μ := P) univ
      fun v _ => hY (measurableSet_singleton v)
    simp only [hzero, sum_const_zero, coe_univ, Set.preimage_univ, probReal_univ] at hsum
    exact zero_ne_one hsum
  refine logb_le_logb_of_le one_lt_two hKr ?_
  rw [le_div_iff₀ hpos]
  have := hle w
  rw [le_div_iff₀ hKr] at this
  linarith

/-- **When a map splits the answers into $K$ blocks of probability $1/K$ each, some message uniform
on $K$ values, with a key that has one value, is independent of the key and recovered from every
answer.** On a probability space, let the answer $Y$ be measurable with values in a finite set, and
let $f$ map the answers to $K$ values with $P(f(Y) = m) = 1/K$ for every $m$. Then there are a
measurable message $M$ uniform on $K$ values, a key $S$ with one value, independent of $M$, and a
decoder $D$ with $D(Y, S) = M$ everywhere. The statement does not say which; the proof takes
$M = f(Y)$ and $D(v, s) = f(v)$.

Source: derived here. -/
theorem exists_scheme_of_blocks [Finite V] {K : ℕ} {Y : Ω → V} (hY : Measurable Y) (f : V → Fin K)
    (hf : ∀ m, P.real (Y ⁻¹' (f ⁻¹' {m})) = 1 / K) :
    ∃ (M : Ω → Fin K) (S : Ω → Unit) (D : V → Unit → Fin K), Measurable M ∧
      (∀ m, P.real (M ⁻¹' {m}) = 1 / K) ∧ IndepFun M S P ∧ ∀ ω, D (Y ω) (S ω) = M ω :=
  ⟨f ∘ Y, fun _ => (), fun v _ => f v, (measurable_of_finite f).comp hY, hf,
    indepFun_const_right _ _, fun _ => rfl⟩

end Cslib.MachineLearning.LanguageModels.Steganography
