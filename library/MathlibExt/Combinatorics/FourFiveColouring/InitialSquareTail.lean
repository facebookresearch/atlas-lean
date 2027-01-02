/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.FourFiveColouring.RootInfluence
import MathlibExt.Combinatorics.FourFiveColouring.GadgetRegularity
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Simultaneous initial regularity of the alternating-square links and the coordinate
star probes under one retention experiment. -/

@[expose] public section

namespace FourFiveColouring

namespace RootInitialization

open Finset MarkedTriangleIncidence MarkedTriangleDegrees RelabelSquares MergedPalette
open OneRoundMarginal MeasureTheory unitInterval Filter
open MathlibExt.Probability.Combinatorics.RandomSubset

private noncomputable def coeff : ℝ := 4610 * (SquareCodegrees.constant : ℝ)^2

private theorem coeff_pos : 0 < coeff := by dsimp [coeff, SquareCodegrees.constant]; positivity

/- A single rooted unconditional retention probe is exponentially concentrated at scale
$\delta n^9$. Its mean equals the same deterministic number at every possible root. -/
private theorem one_tail {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    [Fintype (Label V C)] (e : Label V C) (r : I) {δ : ℝ} (hδ : 0 < δ) (hn : 12 ≤ Fintype.card V)
    (hk₀ : Fintype.card V ≤ 2 * Fintype.card C) (hk₁ : Fintype.card C ≤ Fintype.card V) :
    let n := (Fintype.card V : ℝ)
    (randomSubsetLaw (fun _ : V × C => r)).real {ω | δ*n^9 ≤ |((probed e ω).card : ℝ) - mean r e|} ≤
      2 * Real.exp (-(2*δ^2/coeff*n)) := by
  classical
  intro n
  let L := (SquareCodegrees.constant : ℝ)
  let c (z : V × C) : NNReal := (influence e z : NNReal) + 1
  have cc (z : V × C) : (c z : ℝ) = influence e z + (1 : ℝ) := by simp [c]
  have posn : 0 < n := by dsimp [n]; exact_mod_cast (show 0 < Fintype.card V by omega)
  let z : V × C := (e.mark, e.primary)
  have sum_pos' : 0 < ∑ x, (c x : ℝ)^2 := sum_pos (fun x _ => by rw [cc]; positivity) ⟨z,mem_univ _⟩
  have one : (1 : ℝ) ≤ L^2 := by dsimp [L, SquareCodegrees.constant]; norm_num
  have nc : (Fintype.card C : ℝ) ≤ n := by dsimp [n]; exact_mod_cast hk₁
  have n2 : n^2 ≤ n^17 := pow_le_pow_right₀
    (by dsimp [n]; exact_mod_cast (show 1 ≤ Fintype.card V by omega))
    (by decide)
  have cap : (∑ x, (c x : ℝ)^2) ≤ coeff*n^17 := by
    calc
      _ ≤ ∑ x : V × C, (2 * (influence e x : ℝ)^2 + 2) := by
        apply sum_le_sum; intro x _; rw [cc]; nlinarith only [sq_nonneg ((influence e x : ℝ)-1)]
      _ = 2 * (∑ x, (influence e x : ℝ)^2) + 2*n*Fintype.card C := by
        rw [sum_add_distrib, ← mul_sum]; simp [n, mul_comm, mul_left_comm, mul_assoc]
      _ ≤ _ := by
        have sq := sq_budget e hn hk₀ hk₁
        change _ ≤ 2304 * L^2 * n^17 at sq
        dsimp only [coeff]; change _ ≤ 4610 * L^2 * n^17
        nlinarith only [sq, n2, mul_le_mul_of_nonneg_left nc posn.le,
          mul_le_mul_of_nonneg_right one (pow_nonneg posn.le 17)]
  have bnd := abs_tail r (fun ω => ((probed e ω).card : ℝ)) c (fun ω z b =>
    (flip e ω z b).trans (by rw [cc]; linarith)) (z := δ*n^9) (by positivity)
  refine bnd.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
  apply (div_le_iff₀ sum_pos').mpr
  have cp := coeff_pos
  have z := mul_le_mul_of_nonpos_left cap (neg_nonpos.mpr
    (by positivity : 0 ≤ 2*δ^2/coeff*n))
  refine le_trans (b := -(2*δ^2/coeff*n)*(coeff*n^17)) ?_ z
  field_simp; ring_nf; exact le_rfl

/-- **Uniform initial square regularity.** For every root in the retained catalogue, require the
zero-old count to differ from the expected clamped probe at that root by strictly less than
$\delta n^9$, where $n$ is the vertex count.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, Theorem 4.1 and proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation
here is derived. -/
def Regular {V C : Type*} [Fintype V] [Fintype C] [Fintype (Label V C)] [DecidableEq V]
    [DecidableEq C] (r : I) (δ : ℝ) (ω : V × C → Bool) := ∀ e ∈ base ω,
  |((TrackedRows.stratum (base ω) ∅ (base ω) e 0).card : ℝ) - mean r e| < δ * (Fintype.card V : ℝ)^9

private theorem all_tail {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    [Fintype (Label V C)] (r : I) {δ : ℝ} (hδ : 0 < δ) (hn : 12 ≤ Fintype.card V)
    (hk₀ : Fintype.card V ≤ 2 * Fintype.card C) (hk₁ : Fintype.card C ≤ Fintype.card V) :
    let n := (Fintype.card V : ℝ)
    (randomSubsetLaw (fun _ : V × C => r)).real {ω | ¬ Regular r δ ω} ≤
      n^5 * (2 * Real.exp (-(2*δ^2/coeff*n))) := by
  classical
  intro n
  let μ := randomSubsetLaw (fun _ : V × C => r)
  let A (e : Label V C) := {ω | δ*n^9 ≤ |((probed e ω).card : ℝ) - mean r e|}
  have sub : {ω | ¬ Regular r δ ω} ⊆ ⋃ e, A e := by
    intro ω h; change ¬ ∀ e ∈ base ω, _ at h; push Not at h
    obtain ⟨e, he, bad⟩ := h
    apply Set.mem_iUnion.mpr ⟨e, ?_⟩
    change δ*n^9 ≤ _
    rw [← initial ((mem_filter.mp he).2)] at bad; exact bad
  refine (measureReal_mono sub).trans ((measureReal_iUnion_fintype_le ..).trans ?_)
  have h := sum_le_sum (s := (univ : Finset (Label V C))) (fun e _ => one_tail e r hδ hn hk₀ hk₁)
  rw [sum_const, nsmul_eq_mul] at h
  have cnt := NibbleSquareEnvelope.catalogue_bound (univ : Finset (Label V C)) hk₁
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  dsimp [n]; exact_mod_cast cnt

/-- **Asymptotic regularity at all retained roots.** For fixed $5/6\leq r\leq1$ and $\delta>0$,
independent retention at $r$ with the balanced palette gives a probability of failing initial
square regularity tending to zero.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, Theorem 4.1 and proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation
here is derived. -/
theorem failure_tendsto (r : I) (hr : (5 / 6 : ℝ) ≤ r) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ =>
      let instLabels := NibbleSquareEnvelope.enumeration (Fin n) (Fin (palette r n))
      (randomSubsetLaw (fun _ : Fin n × Fin (palette r n) => r)).real
        {ω | ¬ @Regular _ _ _ _ instLabels _ _ r δ ω})
      atTop (nhds 0) := by
  let A := 2*δ^2/coeff
  have cp := coeff_pos
  have pos : 0 < A := by dsimp [A]; positivity
  have grow := (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop pos
  have hh := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 5).comp grow).const_mul (2/A^5)
  rw [mul_zero] at hh
  have lim : Tendsto (fun n : ℕ => (n : ℝ)^5 * (2 * Real.exp (-(A*n)))) atTop (nhds 0) := by
    apply hh.congr; intro n
    change 2/A^5 * ((A*n)^5 * Real.exp (-(A*n))) = _
    field_simp
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ lim
  filter_upwards [eventually_ge_atTop 12] with n hn
  let instLabels := NibbleSquareEnvelope.enumeration (Fin n) (Fin (palette r n))
  obtain ⟨hk,_,hlo,_⟩ := palette_bounds r hr n (by omega)
  have lo : n ≤ 2*(palette r n) := by exact_mod_cast (show (n : ℝ) ≤ 2*palette r n by linarith)
  simpa [A] using all_tail (V := Fin n) (C := Fin (palette r n)) r hδ (by simpa using hn)
    (by simpa using lo) (by simpa using hk)

end RootInitialization

end FourFiveColouring
