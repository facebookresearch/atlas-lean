/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Biophysics.FutileCycleSteadyStates
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Ring.GeomSum
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue

/-!
# Many positive steady states of the futile cycle for small enzyme totals

For the `n`-site sequential distributive phosphorylation–dephosphorylation cycle (`n ≥ 1`) with
mass-action kinetics, fix a positive substrate total and a positive ratio of the two enzyme totals.
Some positive rate constants then give at least `n + 1` positive steady states (`n` even), or at
least `n` (`n` odd), for all sufficiently small positive enzyme totals in that ratio.

## Main result

* `exists_rates_le_encard_positiveSteadyStates`: this lower bound, which is Theorem 1 of Wang and
  Sontag. The formalization makes no claim of independence or priority.

## References

* [L. Wang and E. D. Sontag, *On the number of steady states in a multiple futile cycle*
  (Theorem 1; numbering of arXiv:0704.0036v2)][wang2008futile] (not read; unverified).
-/

namespace Domains.Biology.Biophysics.FutileCycleManySteadyStates

open Finset WantedExt.Biology.Biophysics.FutileCycleSteadyStatesWanted

/-! ### A family of steady states -/

-- Rate constants for which the kinase and phosphatase have inverse Michaelis constants `a j` and
-- `b j` at site `j`, and for which `s (j + 1) / s j` equals `e / f` at a steady state.
private noncomputable def rates (n : ℕ) (a b : ℕ → ℝ) : Rates n where
  kon _ := 2
  koff j := (a j)⁻¹
  kcat j := (a j)⁻¹
  lon _ := 2
  loff j := (b j)⁻¹
  lcat j := (b j)⁻¹

-- The steady state with free phosphatase `f`, free kinase `f * u` and unphosphorylated substrate
-- `σ`.
private noncomputable def state (n : ℕ) (a b : ℕ → ℝ) (u f σ : ℝ) : State n where
  s i := σ * u ^ (i : ℕ)
  c j := f * σ * (a j * u ^ ((j : ℕ) + 1))
  d j := f * σ * (b j * u ^ ((j : ℕ) + 1))
  e := f * u
  f := f

private noncomputable def weighted (n : ℕ) (w : ℕ → ℝ) (u : ℝ) : ℝ :=
  ∑ j ∈ range n, w j * u ^ (j + 1)

private noncomputable def powers (n : ℕ) (u : ℝ) : ℝ := ∑ i ∈ range (n + 1), u ^ i

private theorem state_mem {n : ℕ} {a b : ℕ → ℝ} (ha : ∀ j, 0 < a j) (hb : ∀ j, 0 < b j)
    {u f σ : ℝ} (hu : 0 < u) (hf : 0 < f) (hσ : 0 < σ) :
    state n a b u f σ ∈ positiveSteadyStates (rates n a b) (f * (u + σ * weighted n a u))
      (f * (1 + σ * weighted n b u))
      (σ * powers n u + f * σ * (weighted n a u + weighted n b u)) := by
  have hc (j : ℕ) : (a j)⁻¹ * (f * σ * (a j * u ^ (j + 1))) = f * σ * u ^ (j + 1) := by
    field_simp [(ha j).ne']
  have hd (j : ℕ) : (b j)⁻¹ * (f * σ * (b j * u ^ (j + 1))) = f * σ * u ^ (j + 1) := by
    field_simp [(hb j).ne']
  refine ⟨⟨fun i => ?_, fun j => ?_, fun j => ?_, ?_, hf⟩, ⟨fun i => ?_, fun j => ?_, fun j => ?_,
    ?_, ?_⟩, ?_, ?_, ?_⟩
  · exact mul_pos hσ (pow_pos hu _)
  · exact mul_pos (mul_pos hf hσ) (mul_pos (ha j) (pow_pos hu _))
  · exact mul_pos (mul_pos hf hσ) (mul_pos (hb j) (pow_pos hu _))
  · exact mul_pos hf hu
  · unfold State.ds
    rw [Finset.sum_eq_zero, Finset.sum_eq_zero, add_zero]
    · intro j _
      split_ifs with h
      · subst h
        simp only [rates, state, Fin.val_succ, hc, hd]
        ring
      · rfl
    · intro j _
      split_ifs with h
      · subst h
        simp only [rates, state, Fin.val_castSucc, hc, hd]
        ring
      · rfl
  · simp only [State.dc, rates, state, Fin.val_castSucc, add_mul, hc]
    ring
  · simp only [State.dd, rates, state, Fin.val_succ, add_mul, hd]
    ring
  · unfold State.de
    refine Finset.sum_eq_zero fun j _ => ?_
    simp only [rates, state, Fin.val_castSucc, add_mul, hc]
    ring
  · unfold State.df
    refine Finset.sum_eq_zero fun j _ => ?_
    simp only [rates, state, Fin.val_succ, add_mul, hd]
    ring
  · simp only [state, weighted, ← Finset.mul_sum,
      Fin.sum_univ_eq_sum_range (fun j => a j * u ^ (j + 1)) n]
    ring
  · simp only [state, weighted, ← Finset.mul_sum,
      Fin.sum_univ_eq_sum_range (fun j => b j * u ^ (j + 1)) n]
    ring
  · simp only [state, weighted, powers, ← Finset.mul_sum,
      Fin.sum_univ_eq_sum_range (fun j => a j * u ^ (j + 1)) n,
      Fin.sum_univ_eq_sum_range (fun j => b j * u ^ (j + 1)) n,
      Fin.sum_univ_eq_sum_range (fun i => u ^ i) (n + 1)]
    ring

/-! ### Eliminating the substrate -/

private theorem quadratic_root {A B S : ℝ} (hA : 0 < A) (hS : 0 < S) :
    0 < B + √(B ^ 2 + 4 * A * S) ∧
      A * (2 * S / (B + √(B ^ 2 + 4 * A * S))) ^ 2 +
        B * (2 * S / (B + √(B ^ 2 + 4 * A * S))) = S := by
  have hAS : 0 < 4 * A * S := by positivity
  have hD : √(B ^ 2 + 4 * A * S) ^ 2 = B ^ 2 + 4 * A * S := Real.sq_sqrt (by positivity)
  have hpos : 0 < B + √(B ^ 2 + 4 * A * S) := by
    have : |B| < √(B ^ 2 + 4 * A * S) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg B) (by linarith)
    linarith [neg_abs_le B]
  refine ⟨hpos, ?_⟩
  generalize √(B ^ 2 + 4 * A * S) = D at hD hpos ⊢
  have h0 := hpos.ne'
  field_simp
  linear_combination (-1 : ℝ) * hD

-- The unphosphorylated substrate in the steady state with free-enzyme ratio `u`, phosphatase total
-- `F` and substrate total `S`.
private noncomputable def substrate (n : ℕ) (a b : ℕ → ℝ) (S F u : ℝ) : ℝ :=
  2 * S / (powers n u + F * (weighted n a u + weighted n b u) - S * weighted n b u +
    √((powers n u + F * (weighted n a u + weighted n b u) - S * weighted n b u) ^ 2 +
      4 * (powers n u * weighted n b u) * S))

-- A positive multiple of the kinase total minus `γ` times the phosphatase total, in that state.
private noncomputable def excess (n : ℕ) (a b : ℕ → ℝ) (γ S F u : ℝ) : ℝ :=
  u + substrate n a b S F u * weighted n a u - γ * (1 + substrate n a b S F u * weighted n b u)

private theorem powers_pos (n : ℕ) {u : ℝ} (hu : 0 < u) : 0 < powers n u :=
  geom_sum_pos hu.le (Nat.succ_ne_zero n)

private theorem weighted_pos {n : ℕ} (hn : 1 ≤ n) {w : ℕ → ℝ} (hw : ∀ j, 0 < w j) {u : ℝ}
    (hu : 0 < u) : 0 < weighted n w u :=
  Finset.sum_pos (fun j _ => mul_pos (hw j) (pow_pos hu _)) (by simp; omega)

private theorem excess_zero {n : ℕ} (hn : 1 ≤ n) (a : ℕ → ℝ) {b : ℕ → ℝ} (hb : ∀ j, 0 < b j)
    (γ : ℝ) {S u : ℝ} (hS : 0 < S) (hu : 0 < u) :
    excess n a b γ S 0 u =
      ((u - γ) * powers n u + S * (weighted n a u - γ * weighted n b u)) / powers n u := by
  have hp := powers_pos n hu
  have hq := weighted_pos hn hb hu
  have hs : substrate n a b S 0 u = S / powers n u := by
    unfold substrate
    rw [show (powers n u + 0 * (weighted n a u + weighted n b u) - S * weighted n b u) ^ 2 +
        4 * (powers n u * weighted n b u) * S = (powers n u + S * weighted n b u) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]
    rw [show powers n u + 0 * (weighted n a u + weighted n b u) - S * weighted n b u +
      (powers n u + S * weighted n b u) = 2 * powers n u by ring, mul_div_mul_left _ _ two_ne_zero]
  rw [excess, hs]
  field_simp
  ring

private theorem continuousAt_excess {n : ℕ} (hn : 1 ≤ n) (a : ℕ → ℝ) {b : ℕ → ℝ}
    (hb : ∀ j, 0 < b j) (γ : ℝ) {S : ℝ} (hS : 0 < S) (F : ℝ) {u : ℝ} (hu : 0 < u) :
    ContinuousAt (fun p : ℝ × ℝ => excess n a b γ S p.1 p.2) (F, u) := by
  have hs : ContinuousAt (fun p : ℝ × ℝ => substrate n a b S p.1 p.2) (F, u) := by
    unfold substrate
    refine ContinuousAt.div (by fun_prop) (Continuous.continuousAt ?_) ?_
    · unfold powers weighted
      fun_prop
    · exact (quadratic_root (mul_pos (powers_pos n hu) (weighted_pos hn hb hu)) hS).1.ne'
  unfold excess
  have hw (w : ℕ → ℝ) : Continuous fun p : ℝ × ℝ => weighted n w p.2 := by
    unfold weighted
    fun_prop
  exact (continuousAt_snd.add (hs.mul (hw a).continuousAt)).sub
    (continuousAt_const.mul (continuousAt_const.add (hs.mul (hw b).continuousAt)))

private theorem exists_state {n : ℕ} (hn : 1 ≤ n) {a b : ℕ → ℝ} (ha : ∀ j, 0 < a j)
    (hb : ∀ j, 0 < b j) {γ S F u : ℝ} (hS : 0 < S) (hF : 0 < F) (hu : 0 < u)
    (h : excess n a b γ S F u = 0) :
    ∃ x ∈ positiveSteadyStates (rates n a b) (γ * F) F S, x.e / x.f = u := by
  have hp := powers_pos n hu
  have hq := weighted_pos hn hb hu
  obtain ⟨hden, hroot⟩ := quadratic_root
    (B := powers n u + F * (weighted n a u + weighted n b u) - S * weighted n b u)
    (mul_pos hp hq) hS
  have hσ : 0 < substrate n a b S F u := div_pos (by positivity) hden
  change _ * substrate n a b S F u ^ 2 + _ * substrate n a b S F u = S at hroot
  unfold excess at h
  generalize substrate n a b S F u = σ at h hσ hroot
  have h1 : 0 < 1 + σ * weighted n b u := by positivity
  have hf : 0 < F / (1 + σ * weighted n b u) := div_pos hF h1
  have hE : F / (1 + σ * weighted n b u) * (u + σ * weighted n a u) = γ * F := by
    rw [show u + σ * weighted n a u = γ * (1 + σ * weighted n b u) by linarith]
    field_simp
  have hS' : σ * powers n u + F / (1 + σ * weighted n b u) * σ *
      (weighted n a u + weighted n b u) = S := by
    field_simp
    linear_combination hroot
  have hx := state_mem (n := n) ha hb hu hf hσ
  rw [hE, div_mul_cancel₀ F h1.ne', hS'] at hx
  exact ⟨_, hx, mul_div_cancel_left₀ u hf.ne'⟩

/-! ### Counting sign changes -/

open Polynomial in
private theorem exists_many_states {n : ℕ} (hn : 1 ≤ n) {γ S : ℝ} (hγ : 0 < γ) (hS : 0 < S)
    {M : ℝ[X]} (hM : M.Monic) (hdeg : M.natDegree = n + 1) (h0 : M.coeff 0 = -γ) {N : ℕ}
    {p : ℕ → ℝ} (hp : StrictMono p) (hpos : ∀ k, 0 < p k)
    (hsign : ∀ k < N, M.eval (p k) * M.eval (p (k + 1)) < 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ a b : ℕ → ℝ, (∀ j, 0 < a j) ∧ (∀ j, 0 < b j) ∧
      ∀ F, 0 < F → F < δ →
        (N : ℕ∞) ≤ (positiveSteadyStates (rates n a b) (γ * F) F S).encard := by
  let t (j : ℕ) : ℝ := M.coeff (j + 1) - 1 + γ
  let a (j : ℕ) : ℝ := (|t j| + t j + 1) / S
  let b (j : ℕ) : ℝ := (|t j| + 1) / (S * γ)
  have ha (j : ℕ) : 0 < a j := div_pos (by linarith [neg_abs_le (t j)]) hS
  have hb (j : ℕ) : 0 < b j := by positivity
  have hab (j : ℕ) : S * (a j - γ * b j) = M.coeff (j + 1) - 1 + γ := by
    simp only [a, b, t]
    field_simp
    ring
  have hlim (u : ℝ) (hu : 0 < u) : excess n a b γ S 0 u = M.eval u / powers n u := by
    rw [excess_zero hn a hb γ hS hu]
    congr 1
    have hcoeff : M.coeff (n + 1) = 1 := by rw [← hdeg]; exact hM
    rw [eval_eq_sum_range, hdeg, Finset.sum_range_succ, Finset.sum_range_succ', h0, hcoeff]
    have h1 : S * (weighted n a u - γ * weighted n b u) =
        ∑ j ∈ range n, (M.coeff (j + 1) - 1 + γ) * u ^ (j + 1) := by
      simp only [weighted, Finset.mul_sum, ← Finset.sum_sub_distrib, ← hab]
      exact Finset.sum_congr rfl fun j _ => by ring
    have h2 : u * powers n u = ∑ j ∈ range n, u ^ (j + 1) + u ^ (n + 1) := by
      rw [powers, Finset.mul_sum, Finset.sum_range_succ]
      simp only [pow_succ']
    have h3 : γ * powers n u = ∑ j ∈ range n, γ * u ^ (j + 1) + γ := by
      rw [powers, Finset.mul_sum, Finset.sum_range_succ']
      simp
    rw [h1, sub_mul, h2, h3]
    simp only [add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, one_mul, pow_zero,
      mul_one]
    ring
  have hev : ∀ᶠ F in nhds (0 : ℝ), ∀ k ∈ range N,
      excess n a b γ S F (p k) * excess n a b γ S F (p (k + 1)) < 0 := by
    refine (Filter.eventually_all_finset _).2 fun k hk => ?_
    have hc (k : ℕ) : ContinuousAt (fun F => excess n a b γ S F (p k)) 0 :=
      (continuousAt_excess hn a hb γ hS 0 (hpos k)).comp
        (f := fun F : ℝ => (F, p k)) (by fun_prop)
    refine ((hc k).mul (hc (k + 1))).eventually (gt_mem_nhds ?_)
    change excess n a b γ S 0 (p k) * excess n a b γ S 0 (p (k + 1)) < 0
    rw [hlim _ (hpos k), hlim _ (hpos (k + 1)), div_mul_div_comm]
    exact div_neg_of_neg_of_pos (hsign k (Finset.mem_range.1 hk))
      (mul_pos (powers_pos n (hpos k)) (powers_pos n (hpos (k + 1))))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨δ, hδ, a, b, ha, hb, fun F hF hFδ => ?_⟩
  have hroot (k : Fin N) : ∃ u ∈ Set.Ioo (p k) (p (k + 1)), excess n a b γ S F u = 0 := by
    have hk := hball (y := F) (by rwa [Real.dist_eq, sub_zero, abs_of_pos hF]) k
      (Finset.mem_range.2 k.2)
    have hle : p k ≤ p (k + 1) := (hp (Nat.lt_succ_self _)).le
    have hcont : ContinuousOn (excess n a b γ S F) (Set.Icc (p k) (p (k + 1))) := fun u hu =>
      ((continuousAt_excess hn a hb γ hS F ((hpos k).trans_le hu.1)).comp
        (f := fun u : ℝ => (F, u)) (by fun_prop)).continuousWithinAt
    rcases mul_neg_iff.1 hk with h | h
    · exact intermediate_value_Ioo' hle hcont ⟨h.2, h.1⟩
    · exact intermediate_value_Ioo hle hcont ⟨h.1, h.2⟩
  choose u hu hu0 using hroot
  choose x hx hxu using fun k : Fin N =>
    exists_state hn ha hb hS hF ((hpos k).trans (hu k).1) (hu0 k)
  have hmono : StrictMono u := fun k l hkl =>
    (hu k).2.trans_le ((hp.monotone (Nat.succ_le_of_lt hkl)).trans (hu l).1.le)
  have hinj : Function.Injective x := fun k l hkl => hmono.injective (by rw [← hxu k, ← hxu l, hkl])
  calc (N : ℕ∞) = (Set.range x).encard := by rw [hinj.encard_range]; simp
    _ ≤ _ := Set.encard_le_encard (Set.range_subset_iff.2 hx)

/-! ### Polynomials with many positive roots -/

open Polynomial in
private theorem eval_mul_eval_neg (N : ℕ) {c : ℝ} (hc : 0 < c) {k : ℕ} (hk : k < N) :
    (∏ i ∈ range N, (X - C (c * ((i : ℝ) + 1)))).eval (c * ((k : ℝ) + 1 / 2)) *
      (∏ i ∈ range N, (X - C (c * ((i : ℝ) + 1)))).eval (c * (((k + 1 : ℕ) : ℝ) + 1 / 2)) < 0 := by
  simp only [eval_prod, eval_sub, eval_X, eval_C, ← Finset.prod_mul_distrib]
  have hterm (i : ℕ) : (c * ((k : ℝ) + 1 / 2) - c * ((i : ℝ) + 1)) *
      (c * (((k + 1 : ℕ) : ℝ) + 1 / 2) - c * ((i : ℝ) + 1)) =
        c ^ 2 * (((k : ℝ) - i) ^ 2 - 1 / 4) := by
    push_cast
    ring
  simp only [hterm]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_range.2 hk)]
  refine mul_neg_of_neg_of_pos ?_ (Finset.prod_pos fun i hi => ?_)
  · rw [sub_self]
    exact mul_neg_of_pos_of_neg (by positivity) (by norm_num)
  · have hz : (k : ℤ) - i ≠ 0 := sub_ne_zero.2 (by exact_mod_cast (Finset.ne_of_mem_erase hi).symm)
    have h : (1 : ℤ) ≤ ((k : ℤ) - i) ^ 2 := by
      have := Int.one_le_abs hz
      rw [← sq_abs]
      nlinarith
    have h' : (1 : ℝ) ≤ ((k : ℝ) - i) ^ 2 := by exact_mod_cast h
    exact mul_pos (by positivity) (by linarith)

open Polynomial in
private theorem eval_zero_prod (N : ℕ) (c : ℝ) :
    (∏ i ∈ range N, (X - C (c * ((i : ℝ) + 1)))).eval 0 = (-1) ^ N * (c ^ N * N.factorial) := by
  simp only [eval_prod, eval_sub, eval_X, eval_C, zero_sub]
  rw [← Finset.prod_range_add_one_eq_factorial, Nat.cast_prod, Finset.prod_neg, Finset.card_range,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  simp

open Polynomial in
private theorem exists_polynomial (n : ℕ) {γ : ℝ} (hγ : 0 < γ) :
    ∃ M : ℝ[X], M.Monic ∧ M.natDegree = n + 1 ∧ M.coeff 0 = -γ ∧ ∃ N : ℕ,
      (Even n → n + 1 = N) ∧ (Odd n → n = N) ∧ ∃ p : ℕ → ℝ, StrictMono p ∧ (∀ k, 0 < p k) ∧
        ∀ k < N, M.eval (p k) * M.eval (p (k + 1)) < 0 := by
  have hmono {c : ℝ} (hc : 0 < c) : StrictMono fun k : ℕ => c * ((k : ℝ) + 1 / 2) := by
    intro k l h
    have : (k : ℝ) < l := by exact_mod_cast h
    exact mul_lt_mul_of_pos_left (by linarith) hc
  rcases Nat.even_or_odd n with h | h
  · have hγ' : 0 < γ / (n + 1).factorial := by positivity
    let c : ℝ := (γ / (n + 1).factorial) ^ (((n + 1 : ℕ) : ℝ)⁻¹)
    have hc : 0 < c := Real.rpow_pos_of_pos hγ' _
    have hcn : c ^ (n + 1) = γ / (n + 1).factorial :=
      Real.rpow_inv_natCast_pow hγ'.le (Nat.succ_ne_zero n)
    refine ⟨∏ i ∈ range (n + 1), (X - C (c * ((i : ℝ) + 1))), monic_prod_X_sub_C _ _,
      by rw [natDegree_finsetProd_X_sub_C_eq_card, Finset.card_range], ?_, n + 1, fun _ => rfl,
      fun h' => absurd h (Nat.not_even_iff_odd.2 h'), _, hmono hc, fun k => by positivity,
      fun k hk => eval_mul_eval_neg (n + 1) hc hk⟩
    rw [coeff_zero_eq_eval_zero, eval_zero_prod, hcn, h.add_one.neg_one_pow]
    field_simp
  · have hq : 0 < γ / n.factorial := by positivity
    refine ⟨(X + C (γ / n.factorial)) * ∏ i ∈ range n, (X - C (1 * ((i : ℝ) + 1))),
      (monic_X_add_C _).mul (monic_prod_X_sub_C _ _), ?_, ?_, n,
      fun h' => absurd h (Nat.not_odd_iff_even.2 h'), fun _ => rfl, _, hmono one_pos,
      fun k => by positivity, fun k hk => ?_⟩
    · rw [(monic_X_add_C _).natDegree_mul (monic_prod_X_sub_C _ _), natDegree_X_add_C,
        natDegree_finsetProd_X_sub_C_eq_card, Finset.card_range, add_comm]
    · rw [coeff_zero_eq_eval_zero, eval_mul, eval_zero_prod, h.neg_one_pow]
      simp only [eval_add, eval_X, eval_C]
      field_simp
      simp
    · rw [eval_mul, eval_mul, mul_mul_mul_comm]
      refine mul_neg_of_pos_of_neg ?_ (eval_mul_eval_neg n one_pos hk)
      simp only [eval_add, eval_X, eval_C]
      positivity

/-! ### The lower bound -/

/-- **Lower bound on the number of positive steady states of the `n`-site futile cycle** (Wang and
Sontag 2008, Theorem 1). Let `n ≥ 1`, and consider the `n`-site sequential distributive
phosphorylation–dephosphorylation cycle with mass-action kinetics. For all `Stot > 0` and `γ > 0`
there are `ε₀ > 0` and rate constants `κ`, all `6n` of them positive, such that for all `Etot > 0`
and `Ftot > 0` with `Ftot = Etot / γ < ε₀ * Stot / γ`, the cycle with rate constants `κ` has at
least `n + 1` positive steady states with totals `(Etot, Ftot, Stot)` when `n` is even, and at least
`n` when `n` is odd. Here `Etot`, `Ftot` and `Stot` are the totals of kinase, phosphatase and
substrate.

Source: [L. Wang and E. D. Sontag, *On the number of steady states in a multiple futile cycle*
(Theorem 1; numbering of arXiv:0704.0036v2)][wang2008futile] (not read; unverified). -/
public theorem exists_rates_le_encard_positiveSteadyStates {n : ℕ} (hn : 1 ≤ n) {Stot γ : ℝ}
    (hS : 0 < Stot) (hγ : 0 < γ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ κ : Rates n,
      ((∀ j, 0 < κ.kon j) ∧ (∀ j, 0 < κ.koff j) ∧ (∀ j, 0 < κ.kcat j) ∧
        (∀ j, 0 < κ.lon j) ∧ (∀ j, 0 < κ.loff j) ∧ (∀ j, 0 < κ.lcat j)) ∧
      ∀ Etot Ftot : ℝ, 0 < Etot → 0 < Ftot → Ftot = Etot / γ → Etot / γ < ε₀ * Stot / γ →
        (Even n → ((n + 1 : ℕ) : ℕ∞) ≤ (positiveSteadyStates κ Etot Ftot Stot).encard) ∧
          (Odd n → (n : ℕ∞) ≤ (positiveSteadyStates κ Etot Ftot Stot).encard) := by
  obtain ⟨M, hM, hdeg, h0, N, heven, hodd, p, hp, hpos, hsign⟩ := exists_polynomial n hγ
  obtain ⟨δ, hδ, a, b, ha, hb, h⟩ := exists_many_states hn hγ hS hM hdeg h0 hp hpos hsign
  refine ⟨δ * γ / Stot, by positivity, rates n a b,
    ⟨fun _ => two_pos, fun j => inv_pos.2 (ha j), fun j => inv_pos.2 (ha j), fun _ => two_pos,
      fun j => inv_pos.2 (hb j), fun j => inv_pos.2 (hb j)⟩, fun Etot Ftot _ hF hEF hlt => ?_⟩
  have hE : Etot = γ * Ftot := by rw [hEF, mul_div_cancel₀ _ hγ.ne']
  rw [← hEF, show δ * γ / Stot * Stot / γ = δ by field_simp] at hlt
  have := h Ftot hF hlt
  rw [← hE] at this
  exact ⟨fun hn => (Nat.cast_le.2 (heven hn).le).trans this,
    fun hn => (Nat.cast_le.2 (hodd hn).le).trans this⟩

end Domains.Biology.Biophysics.FutileCycleManySteadyStates
