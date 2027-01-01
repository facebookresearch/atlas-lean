/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.Probability.PMF
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Data.ZMod.Defs
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Independence.Basic
import MathlibExt.Probability.HoeffdingBinomialLowerTail

/-!
# Linear cryptanalysis: majority vote recovers a key parity bit

If a linear relation between plaintext, ciphertext and key bits of a keyed function holds for at
least a `1 / 2 + ε` fraction of the messages under every key, then the majority of the relation's
values on `t` independent uniform known plaintexts equals the key parity with probability at least
`1 - exp (-2 t ε²)`. The proof applies `ProbabilityTheory.hoeffding_binomial_lower_tail` to the
indicators of the plaintexts on which the relation holds.
-/

public section

namespace Cslib.Crypto.LinearCryptanalysis

open MeasureTheory

/- For a predicate on a finite set that holds on at least a `1 / 2 + ε` fraction of its points,
more than half of `t` independent uniform samples satisfy it with probability at least
`1 - exp (-2 t ε²)`. -/
private theorem majority_of_fraction {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (good : α → Prop) [DecidablePred good] (ε : ℝ) (hε : 0 ≤ ε)
    (hfrac : 1 / 2 + ε ≤ ((Finset.univ.filter good).card : ℝ) / Fintype.card α) (t : ℕ) :
    1 - Real.exp (-2 * t * ε ^ 2) ≤
      (Measure.pi fun _ : Fin t => (Cslib.Probability.PMF.uniformOfFintype α).toMeasure).real
        {ms | t < 2 * (Finset.univ.filter fun i => good (ms i)).card} := by
  classical
  set ν : Measure α := (Cslib.Probability.PMF.uniformOfFintype α).toMeasure with hν
  have : IsProbabilityMeasure ν := by rw [hν]; infer_instance
  set μ := Measure.pi fun _ : Fin t => ν with hμ
  have : IsProbabilityMeasure μ := by rw [hμ]; infer_instance
  rcases hε.eq_or_lt with rfl | hεpos
  · simp [measureReal_nonneg]
  set p : ℝ := ((Finset.univ.filter good).card : ℝ) / Fintype.card α with hp
  let f : α → ℝ := fun a => if good a then 1 else 0
  let X : Fin t → (Fin t → α) → ℝ := fun i ms => f (ms i)
  have hind : ProbabilityTheory.iIndepFun X μ :=
    ProbabilityTheory.iIndepFun_pi (X := fun _ => f) fun _ =>
      (measurable_of_countable f).aemeasurable
  have hmeas : ∀ i, AEMeasurable (X i) μ := fun _ => (measurable_of_countable _).aemeasurable
  have hbern : ∀ i, ∀ᵐ ω ∂μ, X i ω = 0 ∨ X i ω = 1 := fun i =>
    Filter.Eventually.of_forall fun ω => by by_cases h : good (ω i) <;> simp [X, f, h]
  have hexp : ∀ i, ∫ x, X i x ∂μ = p := by
    intro i
    rw [hμ, integral_comp_eval (μ := fun _ : Fin t => ν) (i := i) (f := f)
      (measurable_of_countable f).aestronglyMeasurable, integral_fintype Integrable.of_finite]
    simp only [measureReal_def, hν, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      Cslib.Probability.PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      smul_eq_mul, f]
    rw [← Finset.mul_sum, Finset.sum_boole, hp, inv_mul_eq_div]
  have hH := ProbabilityTheory.hoeffding_binomial_lower_tail X p ε hind hmeas hbern hexp hεpos
  have hsub : {ms : Fin t → α | t < 2 * (Finset.univ.filter fun i => good (ms i)).card}ᶜ ⊆
      {ω | (∑ i, X i ω) ≤ (t : ℝ) * (p - ε)} := by
    intro ω hω
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt] at hω
    simp only [Set.mem_ofPred_eq, X, f, Finset.sum_boole]
    have hω' : (2 : ℝ) * ((Finset.univ.filter fun i => good (ω i)).card : ℝ) ≤ t := by
      exact_mod_cast hω
    have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    nlinarith
  have hmeasS : MeasurableSet
      {ms : Fin t → α | t < 2 * (Finset.univ.filter fun i => good (ms i)).card} :=
    (Set.toFinite _).measurableSet
  have hcompl := measureReal_compl (μ := μ) hmeasS
  rw [probReal_univ] at hcompl
  have hle := (measureReal_mono hsub).trans hH
  have hexp_eq : Real.exp (-2 * ε ^ 2 * (t : ℝ)) = Real.exp (-2 * t * ε ^ 2) := by ring_nf
  linarith

/-- **Linear cryptanalysis: majority vote recovers a key parity bit.** Let
$E : \{0,1\}^h \times \{0,1\}^n \to \{0,1\}^n$, masks $S_0, S_1 \subseteq [n]$,
$S_2 \subseteq [h]$ and $\varepsilon \ge 0$ satisfy the linear relation: for every key $k$,
$m[S_0] \oplus E(k, m)[S_1] = k[S_2]$ for at least a $\tfrac12 + \varepsilon$ fraction of the
messages $m$, where $z[S] = \bigoplus_{i \in S} z_i$. Then for every key $k$ and every $t$, for
independent uniform known plaintexts $m_1, \dots, m_t$, the majority of the bits
$m_i[S_0] \oplus E(k, m_i)[S_1]$ equals $k[S_2]$, that is, more than half of them do, with
probability at least

$$1 - e^{-2 t \varepsilon^2}.$$

Writing bit strings as maps `Fin n → Bool`, the parity $z[S]$ as the sum $\sum_{i \in S} z_i$ in
`ZMod 2`, and the $t$ plaintexts as a draw from the product of uniform distributions is introduced
here.

Source: as stated on the repository page `linear-cryptanalysis-majority-vote.md` in
`graph/roadmap/ComputerScience/cryptography/symmetric-key/block-ciphers-and-strong-prps/`, which
credits M. Matsui, *Linear Cryptanalysis Method for DES Cipher*, Advances in Cryptology
(EUROCRYPT 1993), LNCS 765, 1994 (not read; unverified) and
[D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*][boneh2023graduate]
(not read; unverified). -/
theorem majority_vote_recovers_key_parity {h n : ℕ}
    (E : (Fin h → Bool) → (Fin n → Bool) → (Fin n → Bool))
    (S₀ S₁ : Finset (Fin n)) (S₂ : Finset (Fin h)) (ε : ℝ) (hε : 0 ≤ ε)
    (hE : ∀ k : Fin h → Bool,
      1 / 2 + ε ≤ ((Finset.univ.filter fun m : Fin n → Bool =>
        (∑ i ∈ S₀, ((m i).toNat : ZMod 2)) + ∑ i ∈ S₁, ((E k m i).toNat : ZMod 2) =
          ∑ i ∈ S₂, ((k i).toNat : ZMod 2)).card : ℝ) / 2 ^ n)
    (k : Fin h → Bool) (t : ℕ) :
    1 - Real.exp (-2 * t * ε ^ 2) ≤
      (Measure.pi fun _ : Fin t =>
        (Cslib.Probability.PMF.uniformOfFintype (Fin n → Bool)).toMeasure).real
        {ms | t < 2 * (Finset.univ.filter fun i : Fin t =>
          (∑ j ∈ S₀, ((ms i j).toNat : ZMod 2)) + ∑ j ∈ S₁, ((E k (ms i) j).toNat : ZMod 2) =
            ∑ j ∈ S₂, ((k j).toNat : ZMod 2)).card} := by
  refine majority_of_fraction (fun m : Fin n → Bool =>
    (∑ i ∈ S₀, ((m i).toNat : ZMod 2)) + ∑ i ∈ S₁, ((E k m i).toNat : ZMod 2) =
      ∑ i ∈ S₂, ((k i).toNat : ZMod 2)) ε hε ?_ t
  have hcard : (Fintype.card (Fin n → Bool) : ℝ) = 2 ^ n := by simp
  rw [hcard]
  exact hE k

end Cslib.Crypto.LinearCryptanalysis
