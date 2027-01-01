/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.ComputerScience.OutcomeIndistinguishabilityRunningTime
public import CSLibExt.Computability.Complexity.PolynomialEncoding.Arithmetic
public import Mathlib.NumberTheory.Real.Irrational

/-!
# Tests for the running times in outcome indistinguishability

The examples use the sets of individuals `ones d = {1ᵈ}`, where `1ᵈ` is the string of `d` ones,
unless they hold for every family of sets.

* A fair coin is sampleable in exponential time. A coin of bias `1/3` is not: sampling is exact.
* The distinguisher that queries the predictor at its individual, and accepts when the prediction
  is `1`, runs in polynomial time.
* A constant predictor `a / b`, with `a` and `b` natural numbers, runs in polynomial time,
  `0 / 0 = 0` included. A predictor with an irrational value does not.
-/

@[expose] public section

namespace Cslib.Crypto.OutcomeIndistinguishability.Tests

open Cslib.Complexity.Classes Cslib.Complexity.PolynomialEncoding Cslib.Crypto.Framework
open Cslib.Probability.PMF (uniformOfFintype uniformOfFintype_apply uniformOfFintype_map_equiv)

/-- The set whose only element is the string of `d` ones. -/
abbrev ones (d : ℕ) : Finset (List Bool) := {List.replicate d true}

/-- The string of `d` ones, as an element of `ones d`. -/
abbrev one (d : ℕ) : ones d := ⟨List.replicate d true, Finset.mem_singleton_self _⟩

example : IsExpTimeSampleable (X := ones) fun d =>
    (uniformOfFintype Bool).map fun y => (one d, y) := by
  refine ⟨0, fun q => (q.1, q.2.headD false), isPolyTime_fun_pair isPolyTime_prod_fst
    (isPolyTime_prod_snd.comp isPolyTime_headD), fun d => ?_⟩
  have key : ∀ n : ℕ, n = 1 → (uniformOfFintype (Fin n → Bool)).map
      (fun r => (List.ofFn r).headD false) = uniformOfFintype Bool := by
    rintro n rfl
    rw [← uniformOfFintype_map_equiv (Equiv.funUnique (Fin 1) Bool)]
    congr 1
  rw [PMF.map_comp, ← key (2 ^ (0 : Polynomial ℕ).eval d) (by simp), PMF.map_comp]
  rfl

example : ¬ IsExpTimeSampleable (X := ones) fun d =>
    (uniformOfFintype (Fin 3)).map fun i => (one d, decide (i = 0)) := by
  rintro ⟨s, S, -, h⟩
  have h0 := DFunLike.congr_fun (h 0) ([], true)
  rw [PMF.map_comp, PMF.map_apply, PMF.map_apply, tsum_fintype, tsum_fintype] at h0
  simp only [uniformOfFintype_apply, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul] at h0
  have h1 : (Finset.univ.filter fun i : Fin 3 => (([], true) : List Bool × Bool) =
      ((fun z : ones 0 × Bool => ((z.1 : List Bool), z.2)) ∘
        fun i : Fin 3 => (one 0, decide (i = 0))) i).card = 1 := by decide
  rw [h1] at h0
  generalize Finset.card _ = k at h0
  -- `k` of the `2 ^ 2 ^ s(0)` random strings give the outcome `1`, a third of them.
  have h2 : (k : ℝ) * 3 = 2 ^ 2 ^ s.eval 0 := by
    have := congrArg ENNReal.toReal h0
    simp at this
    field_simp at this
    simpa using this
  have h3 : k * 3 = 2 ^ 2 ^ s.eval 0 := by exact_mod_cast h2
  exact absurd (Nat.prime_three.dvd_of_dvd_pow (h3 ▸ Nat.dvd_mul_left 3 k)) (by norm_num)

example : IsPolyTimeDistinguisherFamily (X := ones) (m := fun _ => 1) fun _ _ z =>
    PMF.pure (.liftBind (z 0).1 fun v => .pure (decide (v = 1))) := by
  refine ⟨0, 1, 0, fun q => (decodeD (α := List Bool × Bool × ℕ × List Bool) q.1).1,
    fun q => decide (min (listHead q.2).2 1 = 1),
    (isPolyTime_prod_fst.comp PolyDecode.isPolyTime_decodeD).comp isPolyTime_prod_fst,
    isPolyTime_ueq (upoly_min_nat ((isPolyTime_prod_snd.comp isPolyTime_listHead).comp
      isPolyTime_prod_snd) (upoly_const 1)) (upoly_const 1), fun d i z O => ?_⟩
  have hx : ((z 0).1 : List Bool) = List.replicate d true := Finset.mem_singleton.1 (z 0).1.2
  have hO : 1 ≤ (O (List.replicate d true) : ℝ) ↔ O (List.replicate d true) = 1 :=
    ⟨fun h => Subtype.ext (le_antisymm (O _).2.2 h), fun h => by simp [h]⟩
  simp only [runDistinguisher, PMF.pure_map, OracleComp.run]
  simp only [Polynomial.eval_one, evalOracle, hx, decodeD_bitEncode, List.length_replicate]
  simp [hO]
  exact (PMF.map_const _ _).symm

/-- A constant predictor equal to `a / b`, with `a` and `b` natural numbers and `a / 0 = 0`, runs in
polynomial time. -/
theorem isPolyTimePredictor_const {X : ℕ → Finset (List Bool)} (a b : ℕ) (q : unitInterval)
    (h : (a : ℝ) / b = q) : IsPolyTimePredictor (X := X) fun _ _ => q := by
  refine ⟨0, fun _ => (a, b), isPolyTime_fun_const _, fun d x => ?_⟩
  simp [h, Set.ncard_univ]

example : IsPolyTimePredictor (X := ones) fun _ _ => ⟨1 / 2, by norm_num, by norm_num⟩ :=
  isPolyTimePredictor_const 1 2 _ (by simp)

example : IsPolyTimePredictor (X := ones) fun _ _ => 0 :=
  isPolyTimePredictor_const 0 0 _ (by simp)

example {X : ℕ → Finset (List Bool)} (p : (d : ℕ) → X d → unitInterval) (d : ℕ) (x : X d)
    (hx : Irrational (p d x)) : ¬ IsPolyTimePredictor p := by
  rintro ⟨c, F, -, h⟩
  obtain ⟨r, hr⟩ : {r : Fin (c.eval d) → Bool |
      ((F (x, List.ofFn r)).1 : ℝ) / (F (x, List.ofFn r)).2 = p d x}.Nonempty := by
    refine Set.nonempty_of_ncard_ne_zero fun h0 => ?_
    have := h d x
    simp [h0] at this
  exact hx ⟨(F (x, List.ofFn r)).1 / (F (x, List.ofFn r)).2, by push_cast; exact hr⟩

end Cslib.Crypto.OutcomeIndistinguishability.Tests
