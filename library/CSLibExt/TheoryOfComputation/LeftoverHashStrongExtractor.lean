/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.ComputerScience.LeftoverHashLemma
public import CSLibExt.Crypto.RandomnessExtraction.LeftoverHash
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith

/-!
# The leftover hash lemma as a strong extractor

`Cslib.Crypto.LeftoverHash.leftoverHash_isStrongExtractor` specializes the leftover hash lemma
to one source of min-entropy at least `k`. For a 2-universal family with `m` output bits,
`ε > 0`, and `m ≤ k - 2 log₂(1 / ε)`, the joint law of the uniform seed and the hash value
has statistical distance at most `ε` from uniform.
-/

@[expose] public section

namespace Cslib.Crypto.LeftoverHash

open Cslib.Algorithms.Lean.UniversalHashing
open Cslib.Security.QuantitativeInformationFlow
open scoped Cslib.Probability.PMF

/-- A strong `(k, ε)`-extractor retains its independent uniform seed: for every source
of min-entropy at least `k`, the joint seed and output law has statistical distance at most
`ε` from uniform. Fixed-length `r`-bit strings are encoded by `Fin (2 ^ r)`, and uniform
on the seed-output product encodes uniform on `d + m` bits. The min-entropy condition
is expressed equivalently as vulnerability at most `2 ^ (-k)`.

Source: S. Vadhan, *Pseudorandomness* (2012), Chapter 6, Definitions 6.13 and 6.16. -/
def IsStrongExtractor {n d m : ℕ}
    (Ext : Fin (2 ^ n) → Fin (2 ^ d) → Fin (2 ^ m)) (k ε : ℝ) : Prop :=
  ∀ X : PMF (Fin (2 ^ n)), vulnerability X ≤ (2 : ℝ) ^ (-k) →
    dist ((Cslib.Probability.PMF.uniformOfFintype (Fin (2 ^ d))).bind fun s =>
        X.map fun x => (s, Ext x s))
      (Cslib.Probability.PMF.uniformOfFintype (Fin (2 ^ d) × Fin (2 ^ m))) ≤ ε

open Cslib.Probability.PMF (uniformOfFintype uniformOfFintype_map_equiv dist_map_le)

private theorem leftoverHash_single {K S T : Type*} [Fintype K] [Nonempty K]
    [Fintype S] [Nonempty S] [Fintype T] [Nonempty T] (h : K → S → T)
    (hh : BoundedUniversalHashing.IsBoundedUniversal h (1 / Fintype.card T : ℝ))
    (X : PMF S) {γ : ℝ} (hX : vulnerability X ≤ γ) :
    dist ((uniformOfFintype K).bind fun s => X.map fun x => (s, h s x))
      (uniformOfFintype (K × T)) ≤ 1 / 2 * Real.sqrt (Fintype.card T * γ) := by
  classical
  let e := Equiv.funUnique (Fin 1) S
  have hprod (v : Fin 1 → S) : X.map e.symm v = ∏ i, X (v i) := by
    simp only [PMF.map_apply, e.eq_symm_apply, tsum_ite_eq', Fin.prod_univ_one]
    simp [e, Equiv.funUnique_apply]
  have hb := leftoverHash h 0 γ (by simpa using hh)
    (fun _ : Fin 1 => X) (fun _ => hX) (X.map e.symm) hprod
  let project := (Equiv.refl K).prodCongr (Equiv.funUnique (Fin 1) T)
  have hd := (dist_map_le _ _ project).trans hb
  rw [uniformOfFintype_map_equiv] at hd
  simpa [PMF.map_bind, PMF.map_comp, Function.comp_def, project, e,
    Equiv.funUnique_apply, Equiv.funUnique_symm_apply, uniqueElim_const] using hd

/-- **Leftover hash lemma as a strong extractor.** A 2-universal family indexed by all
`d`-bit seeds, hashing `n` bits to `m` bits, gives the strong `(k, ε)`-extractor
`Ext x s = h s x` whenever `ε > 0` and `m ≤ k - 2 log₂(1 / ε)`. Pairwise-independent
families are included, since 2-universality is the weaker sufficient hypothesis.
The natural-number output length supplies `0 ≤ m`; all encoded bitstring spaces are
finite and nonempty, including length zero.

Source: S. Vadhan, *Pseudorandomness*, Foundations and Trends in Theoretical Computer
Science 7(1–3) (2012), Chapter 6, Definitions 6.13 and 6.16 and Theorem 6.18,
https://people.seas.harvard.edu/~salil/pseudorandomness/extractors.pdf. -/
public theorem leftoverHash_isStrongExtractor (n d m : ℕ)
    (h : Fin (2 ^ d) → Fin (2 ^ n) → Fin (2 ^ m)) (k ε : ℝ)
    (hu : IsUniversalOn Finset.univ h) (hε : 0 < ε)
    (hm : (m : ℝ) ≤ k - 2 * Real.logb 2 (1 / ε)) :
    IsStrongExtractor (fun x s => h s x) k ε := by
  intro X hX
  have hdist := leftoverHash_single h (by simpa using isBoundedUniversal_of_isUniversalOn hu) X hX
  simp only [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] at hdist
  apply hdist.trans
  rw [one_div, Real.logb_inv] at hm
  have hpow : (2 : ℝ) ^ m * 2 ^ (-k) ≤ ε ^ 2 := calc
    _ = (2 : ℝ) ^ ((m : ℝ) + -k) := by rw [Real.rpow_add (by norm_num), Real.rpow_natCast]
    _ ≤ (2 : ℝ) ^ (Real.logb 2 ε + Real.logb 2 ε) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    _ = ε ^ 2 := by
      rw [Real.rpow_add (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hε, sq]
  linarith [(Real.sqrt_le_left hε.le).2 hpow]

end Cslib.Crypto.LeftoverHash
