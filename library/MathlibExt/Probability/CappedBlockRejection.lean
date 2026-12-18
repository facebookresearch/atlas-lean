/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.FirstSuccessTotalVariation
public import Mathlib.Probability.UniformOn
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Capped block rejection sampling from fair bits

One attempt draws a uniform block of `k` fair bits, rejects it outside a set `A` of blocks and
maps an accepted block through `f : A → S`. If every fiber of `f` has `|A|` times the target
mass of its point, the accepted part of one attempt is `|A| / 2^k` times the target law, so the
bound for repeated attempts with a fixed fallback gives total variation distance at most
`(1 - |A| / 2^k)^T` after `T` attempts. Reading `⌈log₂ m⌉` bits as a little-endian binary
integer and accepting values below `m` is the case where each accepted value has exactly one
block and at least half of the blocks are accepted.

The proofs are derived here.

## References

* D. E. Knuth, *The Art of Computer Programming, Volume 2: Seminumerical Algorithms*, third
  edition, Addison-Wesley, 1997 (not read; unverified): background on random sampling.
* D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6, 2023
  (not read; unverified): background on statistical distance.
-/

@[expose] public section

open MeasureTheory
open MathlibExt.Probability
open MathlibExt.Probability.TotalVariationDistance

namespace MathlibExt.Probability

/-- One uniform block of `k` independent fair bits, rejected outside `A` and mapped by `f`
on acceptance. `Sum.inl ()` records rejection. -/
noncomputable abbrev blockRejectionAttempt {S : Type*} [MeasurableSpace S]
    (k : ℕ) (A : Finset (Fin k → Bool)) (f : A → S) : Measure (Unit ⊕ S) :=
  (ProbabilityTheory.uniformOn (Set.univ : Set (Fin k → Bool))).map fun b =>
    if h : b ∈ A then Sum.inr (f ⟨b, h⟩) else Sum.inl ()

/-- One uniform block of `Nat.clog 2 m` fair bits, read as a little-endian binary integer.
Accept values below `m`; all other values record rejection. -/
noncomputable abbrev uniformBlockAttempt (m : ℕ) : Measure (Unit ⊕ Fin m) :=
  (ProbabilityTheory.uniformOn (Set.univ : Set (Fin (Nat.clog 2 m) → Bool))).map fun b =>
    let v : ℕ := Nat.ofDigits 2 (List.ofFn fun i => (b i).toNat)
    if h : v < m then Sum.inr ⟨v, h⟩ else Sum.inl ()

/-- The accepted part of one block attempt is `|A| / 2^k` times `μ` when every fiber of `f`
has `|A|` times the `μ`-mass of its point. -/
private lemma comap_blockRejectionAttempt {S : Type*} [Countable S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (μ : Measure S) [IsFiniteMeasure μ] (k : ℕ)
    (A : Finset (Fin k → Bool)) (f : A → S)
    (hfib : ∀ s : S, (Nat.card {b : A // f b = s} : ℝ) = (A.card : ℝ) * (μ {s}).toReal) :
    (blockRejectionAttempt k A f).comap Sum.inr =
      ENNReal.ofReal ((A.card : ℝ) / (2 : ℝ) ^ k) • μ := by
  classical
  rw [Measure.ext_iff_singleton]
  intro s
  have hpre : (fun b => if h : b ∈ A then (Sum.inr (f ⟨b, h⟩) : Unit ⊕ S) else Sum.inl ()) ⁻¹'
      (Sum.inr '' {s}) = ((A.attach.filter fun b => f b = s).map (Function.Embedding.subtype _) :
        Set (Fin k → Bool)) := by
    ext b
    by_cases hb : b ∈ A <;> simp [hb]
  rw [Measure.comap_apply _ Sum.inr_injective (fun _ ht => ht.inr_image) _
      (measurableSet_singleton s), Measure.map_apply (measurable_of_countable _)
      (measurableSet_singleton s).inr_image, hpre, ProbabilityTheory.uniformOn_univ,
    Measure.count_apply_finset, Finset.card_map, smul_apply, smul_eq_mul]
  have hcard : ((A.attach.filter fun b => f b = s).card : ℝ) = Nat.card {b : A // f b = s} := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rfl
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ {s}), ← ENNReal.ofReal_mul (by positivity),
    div_mul_eq_mul_div, ← hfib, ← hcard]
  simp only [Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  rw [ENNReal.ofReal_div_of_pos (by positivity)]
  simp

/-- The little-endian binary value of a block of `k` bits. -/
private lemma ofDigits_injective (k : ℕ) :
    Function.Injective fun b : Fin k → Bool =>
      Nat.ofDigits 2 (List.ofFn fun i => (b i).toNat) := by
  intro b c h
  have hl := Nat.ofDigits_inj_of_len_eq (b := 2) one_lt_two (by simp)
    (by simp [List.mem_ofFn, Bool.toNat_le]) (by simp [List.mem_ofFn, Bool.toNat_le]) h
  funext i
  have := congrFun (List.ofFn_injective hl) i
  cases hb : b i <;> cases hc : c i <;> simp_all

private lemma ofDigits_lt (k : ℕ) (b : Fin k → Bool) :
    Nat.ofDigits 2 (List.ofFn fun i => (b i).toNat) < 2 ^ k := by
  simpa using Nat.ofDigits_lt_base_pow_length (b := 2) (l := List.ofFn fun i => (b i).toNat)
    one_lt_two (by simp [List.mem_ofFn, Bool.toNat_le])

/-- Every value below `2^k` is the little-endian binary value of some block of `k` bits. -/
private lemma ofDigits_surjective (k : ℕ) (v : ℕ) (hv : v < 2 ^ k) :
    ∃ b : Fin k → Bool, Nat.ofDigits 2 (List.ofFn fun i => (b i).toNat) = v := by
  classical
  have himage : Finset.univ.image (fun b : Fin k → Bool =>
      Nat.ofDigits 2 (List.ofFn fun i => (b i).toNat)) = Finset.range (2 ^ k) := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_range.mpr (ofDigits_lt k b)
    · rw [Finset.card_image_of_injective _ (ofDigits_injective k)]
      simp
  have hmem : v ∈ Finset.univ.image (fun b : Fin k → Bool =>
      Nat.ofDigits 2 (List.ofFn fun i => (b i).toNat)) := by
    rw [himage]
    exact Finset.mem_range.mpr hv
  obtain ⟨b, -, hb⟩ := Finset.mem_image.mp hmem
  exact ⟨b, hb⟩

/-- The first clause of `totalVariationDist_cappedBlockRejection_le`, without surjectivity. -/
private lemma totalVariationDist_blockRejection_le {S : Type*} [Countable S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (μ : Measure S) [IsProbabilityMeasure μ] (k : ℕ)
    (A : Finset (Fin k → Bool)) (f : A → S)
    (hfib : ∀ s : S, (Nat.card {b : A // f b = s} : ℝ) = (A.card : ℝ) * (μ {s}).toReal)
    (d : S) (T : ℕ) :
    totalVariationDist (firstSuccessLaw (blockRejectionAttempt k A f) d T) μ ≤
      (1 - (A.card : ℝ) / (2 : ℝ) ^ k) ^ T := by
  have hA : (A.card : ℝ) ≤ (2 : ℝ) ^ k := by
    have := A.card_le_univ
    simp only [Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin] at this
    exact_mod_cast this
  have hp : (A.card : ℝ) / (2 : ℝ) ^ k ∈ unitInterval :=
    ⟨by positivity, div_le_one_of_le₀ hA (by positivity)⟩
  exact (totalVariationDist_firstSuccessLaw_le _ μ _ hp d
    (comap_blockRejectionAttempt μ k A f hfib)).1 T

-- The statement names the hypotheses `hf`, `hfib` and `hm`, and the unused-variables linter
-- reports every named binder that the statement itself does not mention. The proof uses `hfib`
-- and `hm`; it does not use the surjectivity hypothesis `hf`, which the statement keeps, since
-- `totalVariationDist_blockRejection_le` holds without it. The linter is off for this reason.
set_option linter.unusedVariables false in
/-- **Capped block rejection sampling from fair bits.** On a finite discrete output space `S`,
let `μ` be a probability measure and let `f : A → S` be onto, where `A` is a subset of the
`k`-bit blocks. Assume each fiber has cardinality `|A| * μ {s}`. Drawing at most `T` fresh
independent uniform blocks and returning the first accepted image, or a fixed `d : S` on
exhaustion, gives total variation distance at most `(1 - |A| / 2^k)^T` from `μ`.

In particular, for every `m > 0`, reading `Nat.clog 2 m = ⌈log₂ m⌉` fair bits as a binary
integer, accepting values below `m`, and retrying at most `T` times with a fixed fallback
`d : Fin m` gives distance at most `(1 / 2)^T` from the uniform law on `Fin m`.
Both clauses include `T = 0`; the refinement includes `m = 1` and zero-bit blocks. A fallback
makes the output space nonempty. Statistical distance uses the measurable-set supremum
convention of `totalVariationDist`, and fresh independent retries use `firstSuccessLaw`.

Source: ATLAS, *Capped block rejection sampling from fair bits*, for the capped statement.

Source: D. E. Knuth, *The Art of Computer Programming, Volume 2: Seminumerical Algorithms*,
third edition, Addison-Wesley, 1997, for background on random sampling.

Source: D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6,
2023, for background on statistical distance. -/
theorem totalVariationDist_cappedBlockRejection_le :
    (∀ (S : Type*) [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]
      (μ : Measure S) [IsProbabilityMeasure μ] (k : ℕ) (A : Finset (Fin k → Bool))
      (f : A → S) (hf : Function.Surjective f)
      (hfib : ∀ s : S, (Nat.card {b : A // f b = s} : ℝ) =
        (A.card : ℝ) * (μ {s}).toReal) (d : S) (T : ℕ),
      totalVariationDist (firstSuccessLaw (blockRejectionAttempt k A f) d T) μ ≤
        (1 - (A.card : ℝ) / (2 : ℝ) ^ k) ^ T) ∧
    (∀ (m : ℕ) (hm : 0 < m) (d : Fin m) (T : ℕ),
      totalVariationDist (firstSuccessLaw (uniformBlockAttempt m) d T)
        (ProbabilityTheory.uniformOn (Set.univ : Set (Fin m))) ≤ (1 / 2 : ℝ) ^ T) := by
  classical
  refine ⟨fun S _ _ _ μ _ k A f _ hfib d T =>
    totalVariationDist_blockRejection_le μ k A f hfib d T, fun m hm d T => ?_⟩
  set k := Nat.clog 2 m
  let val : (Fin k → Bool) → ℕ := fun b => Nat.ofDigits 2 (List.ofFn fun i => (b i).toNat)
  let A : Finset (Fin k → Bool) := Finset.univ.filter fun b => val b < m
  let f : A → Fin m := fun b => ⟨val b, (Finset.mem_filter.mp b.2).2⟩
  have hmk : m ≤ 2 ^ k := Nat.le_pow_clog one_lt_two m
  have hattempt : uniformBlockAttempt m = blockRejectionAttempt k A f := by
    unfold uniformBlockAttempt blockRejectionAttempt
    congr 1
    funext b
    by_cases hb : val b < m
    · have hbA : b ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb⟩
      simp only [dite_eq_left hbA]
      exact dite_eq_left hb
    · have hbA : b ∉ A := fun h => hb (Finset.mem_filter.mp h).2
      simp only [dite_eq_right hbA]
      exact dite_eq_right hb
  have hfiber (j : Fin m) : Nat.card {b : A // f b = j} = 1 := by
    obtain ⟨b, hb⟩ := ofDigits_surjective k j (j.2.trans_le hmk)
    have hbA : b ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ b, by simp [val, hb]⟩
    rw [Nat.card_eq_one_iff_unique]
    refine ⟨⟨fun x y => ?_⟩, ⟨⟨⟨b, hbA⟩, Fin.ext hb⟩⟩⟩
    apply Subtype.ext
    apply Subtype.ext
    apply ofDigits_injective k
    have hx := congrArg Fin.val x.2
    have hy := congrArg Fin.val y.2
    exact hx.trans hy.symm
  have hcardA : A.card = m := by
    have hsum := Finset.card_eq_sum_card_fiberwise (s := A.attach) (t := Finset.univ)
      (f := f) (fun _ _ => Finset.mem_univ _)
    rw [Finset.card_attach] at hsum
    rw [hsum]
    have (j : Fin m) : (A.attach.filter fun b => f b = j).card = 1 := by
      rw [← hfiber j, Nat.card_eq_fintype_card, Fintype.card_subtype]
      rfl
    simp [this]
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have : NeZero m := ⟨hm.ne'⟩
  have hfib (j : Fin m) : (Nat.card {b : A // f b = j} : ℝ) =
      (A.card : ℝ) * ((ProbabilityTheory.uniformOn (Set.univ : Set (Fin m))) {j}).toReal := by
    rw [hfiber j, hcardA, ProbabilityTheory.uniformOn_univ, Measure.count_singleton,
      Fintype.card_fin, ENNReal.toReal_div]
    simp [hm0]
  have hlaw := totalVariationDist_blockRejection_le _ k A f hfib d T
  simp only [← hattempt] at hlaw
  refine hlaw.trans ?_
  have h2k : (2 : ℝ) ^ k ≤ 2 * m := by
    rcases Nat.lt_or_ge 1 m with h1 | h1
    · have hk : k ≠ 0 := (Nat.clog_pos one_lt_two h1).ne'
      obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hk
      have hlt : 2 ^ k.pred < m := Nat.pow_pred_clog_lt_self 2 h1
      rw [hj, Nat.pred_succ] at hlt
      have h2 : 2 ^ k ≤ 2 * m := by
        rw [hj, pow_succ]
        omega
      exact_mod_cast h2
    · have hm1 : m = 1 := by omega
      simp [k, hm1]
  have hpos : (0 : ℝ) < 2 ^ k := by positivity
  rw [hcardA]
  apply pow_le_pow_left₀
  · rw [sub_nonneg, div_le_one hpos]
    exact_mod_cast hmk
  · rw [sub_le_comm, le_div_iff₀ hpos]
    linarith

end MathlibExt.Probability
