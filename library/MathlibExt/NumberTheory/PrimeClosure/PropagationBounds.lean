/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.PrimeClosure.PrimeWindow
public import MathlibExt.NumberTheory.PrimeClosure.MissingInputs
public import MathlibExt.NumberTheory.PrimeClosure.DifferenceEnergy
public import MathlibExt.NumberTheory.GreenTao.PrimeMajorant
import Mathlib.Tactic

/-!
# Simultaneous estimates for the propagation argument

For `0 < c ≤ 1` with `c ≤ majorantScale 1` and `d,ε > 0` there exist `W ≥ 3` and `K ≥ 1000`
with `Bounds W K c d ε`. Choose the tolerances in the counting theorems before fixing the
primorial. One threshold works for all its reduced classes.
-/

open Filter Finset MathlibExt.NumberTheory.GreenTao MathlibExt.Combinatorics.Additive
open scoped Topology

namespace MathlibExt.NumberTheory.PrimeClosure

/-- The two inputs in the same class have indices in `[⌊6N/10⌋,⌊9N/10⌋)`. -/
@[expose] public def inputs (N : ℕ) := Ico (6 * N / 10) (9 * N / 10)

/-- Prime mass, energy and pair estimates at fixed scale `c`, deletion
density `d` and count tolerance `ε` in each reduced class modulo `W`
for `N ≥ K`. The energy bound applies at `N > 0` to nonnegative
subweights of the scaled primes supported on `N/2 < n < N`. The
pair bound applies at positive odd `N` after deleting a nonnegative
subweight of mass at most `d N` on the input window. -/
public structure Bounds (W K : ℕ) (c d ε : ℝ) : Prop where
  mass : ∀ b, Reduced W b → ∀ N ≥ K,
    99 / 100 * c * N ≤ ∑ n ∈ range N, c * primeWeight W b n ∧
    (∑ n ∈ range N, c * primeWeight W b n) ≤ 101 / 100 * c * N
  energy : ∀ b, Reduced W b → ∀ (N : ℕ) [NeZero N], K ≤ N →
    ∀ g : ZMod N → ℝ, (∀ x, 0 ≤ g x ∧ g x ≤ c * primeWeight W b x.val) →
    (∀ x, g x ≠ 0 → N / 2 < x.val) → ∑ z, corr g z ^ 2 ≤ 2 * (N : ℝ) ^ 3
  count : ∀ b, Reduced W b → ∀ (N : ℕ) [NeZero N], K ≤ N → N.Coprime 2 →
    let f : ZMod N → ℝ := window (inputs N) (fun n => c * primeWeight W b n)
    let u : ZMod N → ℝ := window (inputs N) (fun _ => c)
    ∀ v : ZMod N → ℝ, (∀ x, 0 ≤ v x ∧ v x ≤ f x) → (∑ x, v x) ≤ d * N →
    ∀ B, pairs u u B ≤ pairs (f - v) (f - v) B +
      4 * c * d * N * B.card + 3 * ε * (N : ℝ) ^ 2

private theorem mass_eventually {W b : ℕ} (hb : Reduced W b) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ N : ℕ in atTop, 99 / 100 * c * N ≤ ∑ n ∈ range N, c * primeWeight W b n ∧
      (∑ n ∈ range N, c * primeWeight W b n) ≤ 101 / 100 * c * N := by
  have ht := hb.mass.const_mul c
  rw [mul_one] at ht
  filter_upwards [ht.eventually (le_mem_nhds (by linarith : 99 / 100 * c < c)),
    ht.eventually (ge_mem_nhds (by linarith : c < 101 / 100 * c)), eventually_gt_atTop 0]
    with N h₁ h₂ hn
  have hn₀ : (0 : ℝ) < N := by exact_mod_cast hn
  rw [← mul_sum]
  exact ⟨(le_div_iff₀ hn₀).mp (by rwa [mul_div_assoc]),
    (div_le_iff₀ hn₀).mp (by rwa [mul_div_assoc])⟩

/-- For any positive `c ≤ 1` below or equal to the prime majorant
scale at parameter one, and any `d,ε > 0`, there is a modulus `W ≥ 3`
and a threshold `K ≥ 1000` with `Bounds W K c d ε`. -/
public theorem propagation_bounds {c d ε : ℝ} (hc : 0 < c) (hc₁ : c ≤ 1)
    (hc₂ : c ≤ majorantScale 1) (hd : 0 < d) (he : 0 < ε) :
    ∃ W K : ℕ, 3 ≤ W ∧ 1000 ≤ K ∧ Bounds W K c d ε := by
  obtain ⟨η, hη, δ, hδ, hcount⟩ := missing_inputs he hd
  obtain ⟨w₀, hw₀⟩ := exists_prime_majorant 1 _ (lt_min hη zero_lt_one)
  obtain ⟨w, hw⟩ := exists_nat_gt (4 / δ)
  let t := max 3 (max w₀ w)
  let W := primorial t
  have ht : 3 ≤ t := le_max_left ..
  have hW : 3 ≤ W := ht.trans le_primorial_self
  have hw' : w ≤ t := (le_max_right ..).trans (le_max_right ..)
  have hd' : 4 / (t : ℝ) ≤ δ := by
    rw [div_le_iff₀ (by exact_mod_cast (show 0 < t by omega) : (0 : ℝ) < t), mul_comm]
    exact (div_le_iff₀ hδ).mp (hw.le.trans (Nat.cast_le.mpr hw'))
  obtain ⟨N₀, hN₀⟩ := hw₀ t (by unfold t; omega)
  have hcuts : ∀ᶠ K : ℕ in atTop, ∀ b ∈ range W, Reduced W b → ∀ N ≥ K,
      (99 / 100 * c * N ≤ ∑ n ∈ range N, c * primeWeight W b n ∧
        (∑ n ∈ range N, c * primeWeight W b n) ≤ 101 / 100 * c * N) ∧
      ∀ [NeZero N], DenseModel.arithCutNorm 1
        ((window (inputs N) (fun n => c * primeWeight W b n) : ZMod N → ℝ) -
          window (inputs N) (fun _ => c)) ≤ δ := by
    refine (eventually_all_finset _).mpr fun b _ => ?_
    by_cases hb : Reduced W b
    · obtain ⟨M, hm⟩ := eventually_atTop.mp (mass_eventually hb hc)
      obtain ⟨J, hj⟩ := window_cut (by omega : 1 ≤ t) hb hc.le hc₁
      filter_upwards [eventually_ge_atTop (max M (10 * J))] with K hk _ N hn
      exact ⟨hm N (by omega), (hj N _ _ (by omega : J ≤ 6 * N / 10)
        (by omega : 6 * N / 10 ≤ 9 * N / 10) (by omega)).trans hd'⟩
    exact Eventually.of_forall fun _ h => (hb h).elim
  obtain ⟨K, hk, hk₀⟩ := (hcuts.and (eventually_ge_atTop (max 1000 N₀))).exists
  have hmajor (b) (hb : Reduced W b) (N : ℕ) [NeZero N] (hn : K ≤ N) :
      ∃ ν : ZMod N → ℝ, RelativeSzemeredi.IsArithLinearFormsPseudorandom (m := 1)
        ν (min η 1) ∧ (∀ x, 0 ≤ ν x) ∧
        ∀ x : ZMod N, N / 2 < x.val → c * primeWeight W b x.val ≤ ν x := by
    obtain ⟨h₁, h₂⟩ := hN₀ N (by omega) b hb.2.1.le hb.2.2
    have hr := Real.one_lt_rpow (by exact_mod_cast (show 1 < N by omega) :
      (1 : ℝ) < N) (majorantExponent_pos 1)
    refine ⟨_, h₁, primeMajorant_nonneg _ _ hr, fun x hx => ?_⟩
    unfold primeWeight
    split_ifs with hp
    · rw [← mul_assoc]
      exact le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc₂ (by positivity))
        (Real.log_nonneg (by exact_mod_cast hp.pos))) (h₂ x hx hp)
    rw [mul_zero]
    exact primeMajorant_nonneg _ _ hr _
  refine ⟨W, K, hW, by omega, ⟨fun b hb N hn => (hk b (mem_range.mpr hb.2.1) hb N hn).1,
    ?_, ?_⟩⟩
  · intro b hb N _ hn g hg ht
    obtain ⟨ν, hv, hv₀, hm⟩ := hmajor b hb N hn
    refine energy_bound (min_le_right ..) hv fun x => ⟨(hg x).1, ?_⟩
    by_cases he : g x = 0
    · rw [he]; exact hv₀ _
    exact (hg x).2.trans (hm x (ht x he))
  intro b hb N _ hn hodd f u v hv hm B
  obtain ⟨ν, hν, hn₀, hν'⟩ := hmajor b hb N hn
  refine hcount hodd ν f v u (relax_forms hν (min_le_left ..)) hn₀
    (fun x => ⟨(hv x).1, (hv x).2, ?_⟩) c hc.le hc₁ ?_ hm
    ((hk b (mem_range.mpr hb.2.1) hb N hn).2) B
  · unfold f window
    split_ifs with hx
    · have := (mem_Ico.mp hx).1
      exact hν' x (by omega)
    exact hn₀ _
  intro x
  unfold u window
  split <;> constructor <;> linarith

end MathlibExt.NumberTheory.PrimeClosure
