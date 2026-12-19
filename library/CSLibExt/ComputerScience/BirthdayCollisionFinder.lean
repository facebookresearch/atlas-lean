/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Hash.BruteForceCollision
import CSLibExt.Probability.UniformRepeatProbability
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Cast

/-!
# The birthday collision finder

Sampling `s` independent uniform messages from a finite message type `M` and running the
brute-force collision search `Cslib.Crypto.BruteForceCollision.search` against `f : M → D`
(`birthdayCollisionGame`) makes `s` evaluations of `f`, never outputs a non-collision, and
finds a collision with probability at least
`1 - e ^ (-s * (s - 1) / (2 * |D|)) - C(s, 2) / |M|` (`birthdayCollisionFinder`). When
`|M| ≥ 100 * |D|` and `s = ⌈2 * √|D|⌉₊ + 1`, the success probability is at least `1 / 2`.

The probability bound is the birthday lower bound for the pushforward law of the digests
(the uniform law minimizes the repeat probability, so uniform digest samples collide least
often) minus the birthday upper bound for the chance that the sampled messages themselves
collide.

## References

* D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6, 2023,
  Lemma 8.2 (whose proof uses the birthday bound, Corollary B.2).
-/

@[expose] public section

namespace Cslib.Crypto.BirthdayCollisionFinder

open Cslib.Crypto.BruteForceCollision
open Cslib.Crypto.Framework

/-- **The birthday collision-finder experiment.** Sample `s` messages uniformly and
independently from `M` and run the brute-force collision search `search` against `f` on the
sampled messages; the experiment outputs whether the search finds two distinct messages with
equal digests. -/
noncomputable def birthdayCollisionGame {M D : Type*} [Fintype M] [Nonempty M]
    [DecidableEq M] [DecidableEq D] (f : M → D) (s : ℕ) : PMF Bool :=
  (Cslib.Probability.PMF.uniformOfFintype (Fin s → M)).map fun msgs =>
    ((search (List.ofFn msgs)).run f).isSome

/-- The search succeeds on distinct messages whose digests collide. -/
private theorem isSome_run_search_of_mem_collision {M D : Type*} [DecidableEq M]
    [DecidableEq D] (f : M → D) (s : ℕ) (msgs : Fin s → M)
    (hmsgs : Function.Injective msgs) (hdig : ¬Function.Injective (f ∘ msgs)) :
    ((search (List.ofFn msgs)).run f).isSome = true := by
  rw [run_search, Option.isSome_iff_ne_none]
  intro hnone
  have hex : ∃ i j, f (msgs i) = f (msgs j) ∧ i ≠ j := by
    by_contra hcon
    push Not at hcon
    exact hdig fun a b hab => hcon a b hab
  obtain ⟨i, j, hij, hne⟩ := hex
  have hmem : ∀ k, (msgs k, f (msgs k)) ∈ (List.ofFn msgs).map fun m => (m, f m) := by
    intro k
    exact List.mem_map.mpr ⟨msgs k, (List.mem_ofFn' msgs (msgs k)).mpr ⟨k, rfl⟩, rfl⟩
  have hpair := firstCollision_eq_none_iff.1 hnone _ (hmem i) _ (hmem j) hij
  exact hne (hmsgs hpair)

/-- A `map` to `Bool` evaluated at `true` is the outer measure of the preimage of `true`. -/
private theorem map_true_eq_toOuterMeasure {Ω : Type*} (μ : PMF Ω) (g : Ω → Bool) :
    (μ.map g) true = μ.toOuterMeasure {a | g a = true} := by
  rw [show (μ.map g) true = (μ.map g).toOuterMeasure {true} from
    (PMF.toOuterMeasure_apply_singleton _ _).symm, PMF.toOuterMeasure_map_apply]
  congr 1

/-- For a probability mass function on a finite type, the mass of an event is the sum of the
point masses in that event. -/
private theorem toOuterMeasure_eq_sum_ite {Ω : Type*} (μ : PMF Ω) [Fintype Ω]
    (p : Ω → Prop) [DecidablePred p] :
    μ.toOuterMeasure {a | p a} = ∑ a, (if p a then μ a else 0) := by
  rw [PMF.toOuterMeasure_apply_fintype]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : p a
  · rw [Set.indicator_of_mem ha]
    simp [ha]
  · rw [Set.indicator_of_notMem ha]
    simp [ha]

/-- Cslib's uniform distribution is MathlibExt's uniform distribution. -/
private theorem uniformOfFintype_eq_uniformFintype (α : Type*) [Fintype α] [Nonempty α] :
    Cslib.Probability.PMF.uniformOfFintype α = PMF.uniformFintype α := by
  ext a
  simp [Cslib.Probability.PMF.uniformOfFintype_apply, PMF.uniformFintype_apply]

/-- Pushing uniform messages forward along `f` gives i.i.d. digests from the pushforward law:
mapping uniform tuples coordinatewise by `f` is `iidTuple` of the mapped uniform law. -/
private theorem map_comp_eq_iidTuple {M D : Type*} [Fintype M] [Nonempty M] [Fintype D]
    (f : M → D) (s : ℕ) :
    (Cslib.Probability.PMF.uniformOfFintype (Fin s → M)).map (fun msgs => f ∘ msgs) =
      ((Cslib.Probability.PMF.uniformOfFintype M).map f).iidTuple s := by
  classical
  simp only [uniformOfFintype_eq_uniformFintype, ← PMF.iidTuple_uniformFintype]
  ext d
  have hLHS : (((PMF.uniformFintype M).iidTuple s).map (fun msgs => f ∘ msgs)) d
      = ∑ msgs ∈ Finset.univ.filter (fun msgs : Fin s → M => d = f ∘ msgs),
        ∏ i, (PMF.uniformFintype M) (msgs i) := by
    rw [PMF.map_apply]
    simp only [PMF.iidTuple_apply, tsum_fintype]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
  have hfilter : Finset.univ.filter (fun msgs : Fin s → M => d = f ∘ msgs)
      = Fintype.piFinset (fun i => Finset.univ.filter (fun m => d i = f m)) := by
    ext msgs
    simp [Finset.mem_filter, Fintype.mem_piFinset, funext_iff, Function.comp_apply]
  have hcoord : ∀ i, ((PMF.uniformFintype M).map f) (d i)
      = ∑ m ∈ Finset.univ.filter (fun m => d i = f m), (PMF.uniformFintype M) m := by
    intro i
    rw [PMF.map_apply, tsum_fintype, Finset.sum_filter]
  have huniv : (∑ msgs ∈ Fintype.piFinset
      (fun i => Finset.univ.filter (fun m => d i = f m)),
        ∏ i, (PMF.uniformFintype M) (msgs i))
      = ∏ i, ∑ m ∈ Finset.univ.filter (fun m => d i = f m),
        (PMF.uniformFintype M) m :=
    (Finset.prod_univ_sum _ _).symm
  rw [PMF.iidTuple_apply, hLHS, hfilter, huniv]
  exact Finset.prod_congr rfl fun i _ => (hcoord i).symm

/-- With `s = ⌈2√N⌉₊ + 1`, `s * (s - 1)` is at least `4 * N`. -/
private theorem num_lower {N : ℕ} (s : ℕ) (hN : 1 ≤ (N : ℝ))
    (hs : s = Nat.ceil (2 * Real.sqrt (N : ℝ)) + 1) :
    4 * (N : ℝ) ≤ (s : ℝ) * ((s : ℝ) - 1) := by
  have hsqrt2 : (Real.sqrt (N : ℝ)) ^ 2 = (N : ℝ) := Real.sq_sqrt (by positivity)
  have hsqrt0 : 0 ≤ Real.sqrt (N : ℝ) := Real.sqrt_nonneg _
  have ht_lo : 2 * Real.sqrt (N : ℝ) ≤ (Nat.ceil (2 * Real.sqrt (N : ℝ)) : ℝ) :=
    Nat.le_ceil _
  have hst : (s : ℝ) = (Nat.ceil (2 * Real.sqrt (N : ℝ)) : ℝ) + 1 := by
    rw [hs]; push_cast; ring
  have h1 : (2 * Real.sqrt (N : ℝ) + 1) * (2 * Real.sqrt (N : ℝ))
      ≤ ((Nat.ceil (2 * Real.sqrt (N : ℝ)) : ℝ) + 1)
        * (Nat.ceil (2 * Real.sqrt (N : ℝ)) : ℝ) :=
    mul_le_mul (by linarith) ht_lo (mul_nonneg (by norm_num) hsqrt0) (by positivity)
  have h2 : 4 * (N : ℝ) ≤ (2 * Real.sqrt (N : ℝ) + 1) * (2 * Real.sqrt (N : ℝ)) := by
    nlinarith [hsqrt2, hsqrt0, hN]
  rw [hst]
  have h3 : (((Nat.ceil (2 * Real.sqrt (N : ℝ)) : ℝ) + 1))
      * ((((Nat.ceil (2 * Real.sqrt (N : ℝ)) : ℝ) + 1)) - 1)
      = (((Nat.ceil (2 * Real.sqrt (N : ℝ)) : ℝ) + 1))
        * (Nat.ceil (2 * Real.sqrt (N : ℝ)) : ℝ) := by ring
  rw [h3]
  exact h2.trans h1

/-- With `s = ⌈2√N⌉₊ + 1`, `s * (s - 1)` is at most `12 * N`. -/
private theorem num_upper {N : ℕ} (s : ℕ) (hN : 1 ≤ (N : ℝ))
    (hs : s = Nat.ceil (2 * Real.sqrt (N : ℝ)) + 1) :
    (s : ℝ) * ((s : ℝ) - 1) ≤ 12 * (N : ℝ) := by
  have hsqrt2 : (Real.sqrt (N : ℝ)) ^ 2 = (N : ℝ) := Real.sq_sqrt (by positivity)
  have hsqrt0 : 0 ≤ Real.sqrt (N : ℝ) := Real.sqrt_nonneg _
  have hsqrt1 : 1 ≤ Real.sqrt (N : ℝ) := by
    have h := Real.sqrt_le_sqrt hN
    rwa [Real.sqrt_one] at h
  have ht_hi : (Nat.ceil (2 * Real.sqrt (N : ℝ)) : ℝ)
      < 2 * Real.sqrt (N : ℝ) + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hst : (s : ℝ) = (Nat.ceil (2 * Real.sqrt (N : ℝ)) : ℝ) + 1 := by
    rw [hs]; push_cast; ring
  have h1 : (((Nat.ceil (2 * Real.sqrt (N : ℝ)) : ℝ) + 1))
      * (Nat.ceil (2 * Real.sqrt (N : ℝ)) : ℝ)
      ≤ (2 * Real.sqrt (N : ℝ) + 2) * (2 * Real.sqrt (N : ℝ) + 1) :=
    mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
  have h2 : (2 * Real.sqrt (N : ℝ) + 2) * (2 * Real.sqrt (N : ℝ) + 1)
      ≤ 12 * (N : ℝ) := by
    nlinarith [hsqrt2, hsqrt0, hsqrt1, hN]
  rw [hst]
  have h3 : (((Nat.ceil (2 * Real.sqrt (N : ℝ)) : ℝ) + 1))
      * ((((Nat.ceil (2 * Real.sqrt (N : ℝ)) : ℝ) + 1)) - 1)
      = (((Nat.ceil (2 * Real.sqrt (N : ℝ)) : ℝ) + 1))
        * (Nat.ceil (2 * Real.sqrt (N : ℝ)) : ℝ) := by ring
  rw [h3]
  exact h1.trans h2

/-- **The birthday collision finder.** Let `f : M → D` with `M, D` finite. Sampling `s`
independent uniform messages and searching their digests for a collision with distinct messages
makes `s` evaluations of `f`, never outputs a non-collision, and succeeds with probability at
least `1 - e ^ (-s * (s - 1) / (2 * |D|)) - C(s, 2) / |M|`. When `|M| ≥ 100 * |D|` and
`s = Nat.ceil (2 * Real.sqrt |D|) + 1`, the success probability is at least `1 / 2`. The bound
holds for every `f`, not only for regular functions.

`M` and `D` are required to be nonempty finite types with decidable equality: the source's
finite message and digest sets, where nonemptiness carries the uniform distributions and
decidable equality is needed by the search.

Source: D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6,
2023, Lemma 8.2 (whose proof uses the birthday bound, Corollary B.2). -/
public theorem birthdayCollisionFinder {M D : Type*} [Fintype M] [Nonempty M]
    [DecidableEq M] [Fintype D] [Nonempty D] [DecidableEq D] (f : M → D) (s : ℕ) :
    (∀ msgs : Fin s → M, ((search (List.ofFn msgs)).queries f).length = s) ∧
    (∀ (msgs : Fin s → M) (p : M × M),
      (search (List.ofFn msgs)).run f = some p → IsCollision f p) ∧
    1 - Real.exp (-((s : ℝ) * ((s : ℝ) - 1) / (2 * (Fintype.card D : ℝ)))) -
        (s.choose 2 : ℝ) / (Fintype.card M : ℝ) ≤
      (birthdayCollisionGame f s true).toReal ∧
    ((100 * Fintype.card D ≤ Fintype.card M) →
      s = Nat.ceil (2 * Real.sqrt (Fintype.card D : ℝ)) + 1 →
      1 / 2 ≤ (birthdayCollisionGame f s true).toReal)
    := by
  have hq : ∀ msgs : Fin s → M, ((search (List.ofFn msgs)).queries f).length = s := by
    intro msgs
    rw [queries_search, List.length_ofFn]
  have hsnd : ∀ (msgs : Fin s → M) (p : M × M),
      (search (List.ofFn msgs)).run f = some p → IsCollision f p := by
    intro msgs p h
    exact isCollision_of_run_search h
  have hmain : 1 - Real.exp (-((s : ℝ) * ((s : ℝ) - 1) / (2 * (Fintype.card D : ℝ)))) -
        (s.choose 2 : ℝ) / (Fintype.card M : ℝ) ≤
      (birthdayCollisionGame f s true).toReal := by
    have hsub : {msgs : Fin s → M | ¬Function.Injective (f ∘ msgs)}
        ⊆ {msgs : Fin s → M | ((search (List.ofFn msgs)).run f).isSome = true}
          ∪ {msgs : Fin s → M | ¬Function.Injective msgs} := by
      intro msgs hmsgs
      simp only [Set.mem_ofPred_eq, Set.mem_union] at hmsgs ⊢
      by_cases hB : Function.Injective msgs
      · left
        exact isSome_run_search_of_mem_collision f s msgs hB hmsgs
      · right
        exact hB
    have hmeas : (Cslib.Probability.PMF.uniformOfFintype (Fin s → M)).toOuterMeasure
          {msgs : Fin s → M | ¬Function.Injective (f ∘ msgs)}
        ≤ (Cslib.Probability.PMF.uniformOfFintype (Fin s → M)).toOuterMeasure
            {msgs : Fin s → M | ((search (List.ofFn msgs)).run f).isSome = true}
          + (Cslib.Probability.PMF.uniformOfFintype (Fin s → M)).toOuterMeasure
            {msgs : Fin s → M | ¬Function.Injective msgs} := by
      have h1 : (Cslib.Probability.PMF.uniformOfFintype (Fin s → M)).toOuterMeasure
            {msgs : Fin s → M | ¬Function.Injective (f ∘ msgs)}
          ≤ (Cslib.Probability.PMF.uniformOfFintype (Fin s → M)).toOuterMeasure
            ({msgs : Fin s → M | ((search (List.ofFn msgs)).run f).isSome = true}
              ∪ {msgs : Fin s → M | ¬Function.Injective msgs}) :=
        MeasureTheory.measure_mono hsub
      have h2 : (Cslib.Probability.PMF.uniformOfFintype (Fin s → M)).toOuterMeasure
            ({msgs : Fin s → M | ((search (List.ofFn msgs)).run f).isSome = true}
              ∪ {msgs : Fin s → M | ¬Function.Injective msgs})
          ≤ (Cslib.Probability.PMF.uniformOfFintype (Fin s → M)).toOuterMeasure
              {msgs : Fin s → M | ((search (List.ofFn msgs)).run f).isSome = true}
            + (Cslib.Probability.PMF.uniformOfFintype (Fin s → M)).toOuterMeasure
              {msgs : Fin s → M | ¬Function.Injective msgs} :=
        MeasureTheory.measure_union_le _ _
      exact h1.trans h2
    have hfin : ∀ X : Set (Fin s → M),
        (Cslib.Probability.PMF.uniformOfFintype (Fin s → M)).toOuterMeasure X ≠ ⊤ := by
      intro X
      have h1 : (Cslib.Probability.PMF.uniformOfFintype (Fin s → M)).toOuterMeasure X
          ≤ (Cslib.Probability.PMF.uniformOfFintype (Fin s → M)).toOuterMeasure Set.univ :=
        MeasureTheory.measure_mono (Set.subset_univ _)
      have h2 : (Cslib.Probability.PMF.uniformOfFintype (Fin s → M)).toOuterMeasure
          Set.univ = 1 :=
        (PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr (Set.subset_univ _)
      rw [h2] at h1
      exact ne_top_of_le_ne_top ENNReal.one_ne_top h1
    have hreal : ((Cslib.Probability.PMF.uniformOfFintype (Fin s → M)).toOuterMeasure
          {msgs : Fin s → M | ¬Function.Injective (f ∘ msgs)}).toReal
        ≤ ((Cslib.Probability.PMF.uniformOfFintype (Fin s → M)).toOuterMeasure
            {msgs : Fin s → M | ((search (List.ofFn msgs)).run f).isSome = true}).toReal
          + ((Cslib.Probability.PMF.uniformOfFintype (Fin s → M)).toOuterMeasure
            {msgs : Fin s → M | ¬Function.Injective msgs}).toReal := by
      have hne : (Cslib.Probability.PMF.uniformOfFintype (Fin s → M)).toOuterMeasure
            {msgs : Fin s → M | ((search (List.ofFn msgs)).run f).isSome = true}
          + (Cslib.Probability.PMF.uniformOfFintype (Fin s → M)).toOuterMeasure
            {msgs : Fin s → M | ¬Function.Injective msgs} ≠ ⊤ :=
        ENNReal.add_ne_top.mpr ⟨hfin _, hfin _⟩
      have h := (ENNReal.toReal_le_toReal (hfin _) hne).mpr hmeas
      rwa [ENNReal.toReal_add (hfin _) (hfin _)] at h
    have hS_eq : (Cslib.Probability.PMF.uniformOfFintype (Fin s → M)).toOuterMeasure
          {msgs : Fin s → M | ((search (List.ofFn msgs)).run f).isSome = true}
        = (birthdayCollisionGame f s true) := by
      have h := map_true_eq_toOuterMeasure
        (Cslib.Probability.PMF.uniformOfFintype (Fin s → M))
        (fun msgs => ((search (List.ofFn msgs)).run f).isSome)
      exact h.symm
    have hB_eq : (Cslib.Probability.PMF.uniformOfFintype (Fin s → M)).toOuterMeasure
          {msgs : Fin s → M | ¬Function.Injective msgs}
        = (Cslib.Crypto.Birthday.collisionGame M s) true := by
      have h1 : (Cslib.Crypto.Birthday.collisionGame M s) true
          = (Cslib.Crypto.Birthday.collisionGame M s).toOuterMeasure {true} :=
        (PMF.toOuterMeasure_apply_singleton _ _).symm
      have h2 : (Cslib.Crypto.Birthday.collisionGame M s).toOuterMeasure {true}
          = (Cslib.Probability.PMF.uniformOfFintype (Fin s → M)).toOuterMeasure
            {msgs : Fin s → M | ¬Function.Injective msgs} := by
        unfold Cslib.Crypto.Birthday.collisionGame
        rw [PMF.toOuterMeasure_map_apply]
        congr 1
        ext msgs
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq]
        by_cases h' : Function.Injective msgs <;> simp [h']
      rw [h1]
      exact h2.symm
    have hexp : 1 - Real.exp (-((s : ℝ) * ((s : ℝ) - 1) / (2 * (Fintype.card D : ℝ))))
        ≤ Cslib.Crypto.Birthday.collisionProb D s :=
      Cslib.Crypto.Birthday.one_sub_exp_le_collisionProb D s
    have hmin : Cslib.Crypto.Birthday.collisionProb D s
        ≤ ((((Cslib.Probability.PMF.uniformOfFintype M).map f)).iidRepeatProbability
          s).toReal :=
      (PMF.iidRepeatProbability_uniform_minimizes_holds D
        ((Cslib.Probability.PMF.uniformOfFintype M).map f) s).2.2
    have hle : Cslib.Crypto.Birthday.collisionProb M s
        ≤ (s : ℝ) * ((s : ℝ) - 1) / (2 * (Fintype.card M : ℝ)) :=
      Cslib.Crypto.Birthday.collisionProb_le M s
    have hD' : (Cslib.Probability.PMF.uniformOfFintype (Fin s → M)).toOuterMeasure
          {msgs : Fin s → M | Function.Injective (f ∘ msgs)}
        = (((Cslib.Probability.PMF.uniformOfFintype M).map f).iidDistinctProbability s) := by
      have hmap : (Cslib.Probability.PMF.uniformOfFintype (Fin s → M)).toOuterMeasure
            {msgs : Fin s → M | Function.Injective (f ∘ msgs)}
          = ((((Cslib.Probability.PMF.uniformOfFintype M).map f).iidTuple
            s)).toOuterMeasure {d | Function.Injective d} := by
        have h := congrArg (fun ν => ν.toOuterMeasure {d | Function.Injective d})
          (map_comp_eq_iidTuple f s)
        rw [PMF.toOuterMeasure_map_apply] at h
        have hset : ((fun msgs => f ∘ msgs) ⁻¹' {d | Function.Injective d})
            = {msgs : Fin s → M | Function.Injective (f ∘ msgs)} := by
          ext msgs
          simp only [Set.mem_preimage, Set.mem_ofPred_eq]
        rw [← hset]
        exact h
      have hsum' := PMF.iidDistinctProbability_eq_sum
        (((Cslib.Probability.PMF.uniformOfFintype M).map f)) s
      rw [Finset.sum_filter] at hsum'
      rw [hmap, hsum', toOuterMeasure_eq_sum_ite]
      refine Finset.sum_congr rfl fun d _ => ?_
      by_cases hd : Function.Injective d
      · rw [ite_eq_left hd, ite_eq_left hd, PMF.iidTuple_apply]
      · rw [ite_eq_right hd, ite_eq_right hd]
    have hpart : (Cslib.Probability.PMF.uniformOfFintype (Fin s → M)).toOuterMeasure
          {msgs : Fin s → M | ¬Function.Injective (f ∘ msgs)}
        + (Cslib.Probability.PMF.uniformOfFintype (Fin s → M)).toOuterMeasure
          {msgs : Fin s → M | Function.Injective (f ∘ msgs)} = 1 := by
      rw [toOuterMeasure_eq_sum_ite, toOuterMeasure_eq_sum_ite, ← Finset.sum_add_distrib]
      have h1 : (∑ a, ((if ¬Function.Injective (f ∘ a) then
            (Cslib.Probability.PMF.uniformOfFintype (Fin s → M)) a else 0)
          + (if Function.Injective (f ∘ a) then
            (Cslib.Probability.PMF.uniformOfFintype (Fin s → M)) a else 0)))
          = ∑ a, (Cslib.Probability.PMF.uniformOfFintype (Fin s → M)) a := by
        refine Finset.sum_congr rfl fun a _ => ?_
        by_cases ha : Function.Injective (f ∘ a)
        · simp [ha]
        · simp [ha]
      rw [h1]
      have htsum := PMF.tsum_coe (Cslib.Probability.PMF.uniformOfFintype (Fin s → M))
      rwa [tsum_fintype] at htsum
    have hpartR : ((Cslib.Probability.PMF.uniformOfFintype (Fin s → M)).toOuterMeasure
          {msgs : Fin s → M | ¬Function.Injective (f ∘ msgs)}).toReal
        + ((Cslib.Probability.PMF.uniformOfFintype (Fin s → M)).toOuterMeasure
          {msgs : Fin s → M | Function.Injective (f ∘ msgs)}).toReal = 1 := by
      have h := congrArg ENNReal.toReal hpart
      rw [ENNReal.toReal_add (hfin _) (hfin _), ENNReal.toReal_one] at h
      exact h
    have hdist_le1 : ((((Cslib.Probability.PMF.uniformOfFintype M).map
        f)).iidDistinctProbability s) ≤ 1 := by
      have h := ((((Cslib.Probability.PMF.uniformOfFintype M).map
        f)).iidDistinctProbability_add_iidRepeatProbability s)
      calc ((((Cslib.Probability.PMF.uniformOfFintype M).map f)).iidDistinctProbability s)
          ≤ ((((Cslib.Probability.PMF.uniformOfFintype M).map f)).iidDistinctProbability s)
            + ((((Cslib.Probability.PMF.uniformOfFintype M).map f)).iidRepeatProbability s) :=
            le_self_add
        _ = 1 := h
    have hrepR : ((((Cslib.Probability.PMF.uniformOfFintype M).map f).iidRepeatProbability
          s)).toReal
        = 1 - ((((Cslib.Probability.PMF.uniformOfFintype M).map f).iidDistinctProbability
          s)).toReal := by
      rw [PMF.iidRepeatProbability_eq_one_sub,
        ENNReal.toReal_sub_of_le hdist_le1 ENNReal.one_ne_top, ENNReal.toReal_one]
    have hsumR : ((((Cslib.Probability.PMF.uniformOfFintype M).map f).iidDistinctProbability
          s)).toReal
        = ((Cslib.Probability.PMF.uniformOfFintype (Fin s → M)).toOuterMeasure
          {msgs : Fin s → M | Function.Injective (f ∘ msgs)}).toReal := by
      rw [← hD']
    have hiid : ((((Cslib.Probability.PMF.uniformOfFintype M).map f).iidRepeatProbability
          s)).toReal
        = ((Cslib.Probability.PMF.uniformOfFintype (Fin s → M)).toOuterMeasure
          {msgs : Fin s → M | ¬Function.Injective (f ∘ msgs)}).toReal := by
      linarith [hrepR, hpartR, hsumR]
    have hcollB : (Cslib.Crypto.Birthday.collisionProb M s)
        = ((Cslib.Probability.PMF.uniformOfFintype (Fin s → M)).toOuterMeasure
          {msgs : Fin s → M | ¬Function.Injective msgs}).toReal := by
      have hdef : Cslib.Crypto.Birthday.collisionProb M s
          = ((Cslib.Crypto.Birthday.collisionGame M s) true).toReal := rfl
      rw [hdef, hB_eq]
    have hS : (((Cslib.Probability.PMF.uniformOfFintype (Fin s → M)).toOuterMeasure
          {msgs : Fin s → M | ((search (List.ofFn msgs)).run f).isSome = true})).toReal
        = (birthdayCollisionGame f s true).toReal := by rw [hS_eq]
    have hchain : 1 - Real.exp (-((s : ℝ) * ((s : ℝ) - 1) / (2 * (Fintype.card D : ℝ))))
        ≤ (birthdayCollisionGame f s true).toReal
          + Cslib.Crypto.Birthday.collisionProb M s := by
      calc 1 - Real.exp (-((s : ℝ) * ((s : ℝ) - 1) / (2 * (Fintype.card D : ℝ))))
          ≤ Cslib.Crypto.Birthday.collisionProb D s := hexp
        _ ≤ ((((Cslib.Probability.PMF.uniformOfFintype M).map f).iidRepeatProbability
            s)).toReal := hmin
        _ = ((Cslib.Probability.PMF.uniformOfFintype (Fin s → M)).toOuterMeasure
            {msgs : Fin s → M | ¬Function.Injective (f ∘ msgs)}).toReal := hiid
        _ ≤ ((Cslib.Probability.PMF.uniformOfFintype (Fin s → M)).toOuterMeasure
              {msgs : Fin s → M | ((search (List.ofFn msgs)).run f).isSome = true}).toReal
            + ((Cslib.Probability.PMF.uniformOfFintype (Fin s → M)).toOuterMeasure
              {msgs : Fin s → M | ¬Function.Injective msgs}).toReal := hreal
        _ = (birthdayCollisionGame f s true).toReal
            + Cslib.Crypto.Birthday.collisionProb M s := by
            rw [hS, hcollB]
    rw [Nat.cast_choose_two, div_div]
    linarith [hchain, hle]
  refine ⟨hq, hsnd, hmain, ?_⟩
  intro hM hs
  have hN : (1 : ℝ) ≤ Fintype.card D := by exact_mod_cast Fintype.card_pos
  have hC : (100 : ℝ) * Fintype.card D ≤ Fintype.card M := by exact_mod_cast hM
  have hMpos : (0 : ℝ) < Fintype.card M := by linarith [hC, hN]
  have hNpos : (0 : ℝ) < Fintype.card D := by linarith [hN]
  have hlo : 4 * (Fintype.card D : ℝ) ≤ (s : ℝ) * ((s : ℝ) - 1) := num_lower s hN hs
  have hhi : (s : ℝ) * ((s : ℝ) - 1) ≤ 12 * (Fintype.card D : ℝ) := num_upper s hN hs
  have hexp2 : Real.exp (-2 : ℝ) ≤ 1 / 4 := by
    rw [Real.exp_neg, ← one_div (Real.exp 2)]
    have he1 : (2 : ℝ) < Real.exp 1 := Real.exp_one_gt_two
    have hsq : (4 : ℝ) ≤ Real.exp 1 * Real.exp 1 := by nlinarith [he1, Real.exp_pos 1]
    have hexp2eq : Real.exp (2 : ℝ) = Real.exp 1 * Real.exp 1 := by
      have h2 : (2 : ℝ) = 1 + 1 := by norm_num
      rw [h2, Real.exp_add]
    have h4le : (4 : ℝ) ≤ Real.exp 2 := by rwa [hexp2eq]
    exact one_div_le_one_div_of_le (by norm_num) h4le
  have hx_lo : (2 : ℝ) ≤ (s : ℝ) * ((s : ℝ) - 1) / (2 * (Fintype.card D : ℝ)) := by
    rw [le_div_iff₀ (mul_pos (by norm_num) hNpos)]
    linarith [hlo]
  have hexp_le : Real.exp (-((s : ℝ) * ((s : ℝ) - 1) / (2 * (Fintype.card D : ℝ))))
      ≤ Real.exp (-2) :=
    Real.exp_le_exp.mpr (neg_le_neg hx_lo)
  have hK_le : (s.choose 2 : ℝ) / (Fintype.card M : ℝ) ≤ 6 / 100 := by
    rw [Nat.cast_choose_two, div_div,
      div_le_div_iff₀ (mul_pos (by norm_num) hMpos) (by norm_num)]
    linarith [hhi, hC]
  linarith [hmain, hexp_le, hexp2, hK_le]

end Cslib.Crypto.BirthdayCollisionFinder
