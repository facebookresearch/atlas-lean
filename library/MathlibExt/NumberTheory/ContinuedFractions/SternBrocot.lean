/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.ContinuedFractions.Computation.Approximations
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.NumberTheory.Real.Irrational
public import MathlibExt.NumberTheory.SternBrocotRepresentation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Stern–Brocot paths and continued fractions

The two endpoint errors, scaled by their denominators, follow the subtractive Euclidean
algorithm. Their boundedness gives convergence, and grouping successive subtractions
into divisions recovers the partial denominators.
-/

namespace MetaMathlibExt

namespace SternBrocot

variable {α : ℝ}

private theorem denominators (α : ℝ) (j : ℕ) :
    0 < (sternBrocotInterval α j).1.2 ∧ 0 < (sternBrocotInterval α j).2.2 ∧
      j + 2 ≤ (sternBrocotFrac α j).2 := by
  unfold sternBrocotFrac gapMediant
  induction j with
  | zero => simp [sternBrocotInterval]
  | succ j ih =>
    rw [sternBrocotInterval]
    cases sternBrocotChoose α (sternBrocotInterval α j) <;>
      simp only [sternBrocotChild, gapMediant] <;> omega

-- Include the initial gap (0/1, 1/0). Its first subtraction takes us to (0/1, 1/1),
-- so the letter at index j is read from the pair at time j + 1.
private noncomputable def errors (α : ℝ) : ℕ → ℝ × ℝ
  | 0 => (α, 1)
  | j + 1 =>
    let I := sternBrocotInterval α j
    (α * I.1.2 - I.1.1, I.2.1 - α * I.2.2)

private theorem error_diff (α : ℝ) (j : ℕ) :
    (errors α (j + 1)).2 - (errors α (j + 1)).1 =
      (sternBrocotFrac α j).1 - α * (sternBrocotFrac α j).2 := by
  simp only [errors, sternBrocotFrac, gapMediant, Nat.cast_add]
  ring

private theorem choice (α : ℝ) (j : ℕ) :
    sternBrocotRep α j = if (errors α (j + 1)).1 < (errors α (j + 1)).2 then .L else .R := by
  have hd : 0 < ((sternBrocotFrac α j).2 : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (by omega : 0 < j + 2) (denominators α j).2.2
  change (if α < natPairToReal (sternBrocotFrac α j) then _ else _) = _
  have h : α < natPairToReal (sternBrocotFrac α j) ↔
      (errors α (j + 1)).1 < (errors α (j + 1)).2 := by
    rw [natPairToReal, lt_div_iff₀ hd, ← sub_pos, ← error_diff, sub_pos]
  simp only [h]

private theorem errors_succ (hα : α < 1) (n : ℕ) :
    errors α (n + 1) =
      let e := errors α n
      if e.1 < e.2 then (e.1, e.2 - e.1) else (e.1 - e.2, e.2) := by
  cases n with
  | zero => simp [errors, sternBrocotInterval, hα]
  | succ j =>
    have hc := choice α j
    unfold sternBrocotRep at hc
    rw [errors, sternBrocotInterval, hc]
    dsimp only
    split <;> simp [errors, sternBrocotChild, gapMediant] <;> ring

private theorem errors_bounded (hα : α ∈ Set.Ioo 0 1) (n : ℕ) :
    (errors α n).1 ∈ Set.Icc 0 1 ∧ (errors α n).2 ∈ Set.Icc 0 1 := by
  induction n with
  | zero => exact ⟨⟨hα.1.le, hα.2.le⟩, zero_le_one, le_rfl⟩
  | succ n ih =>
    rw [errors_succ hα.2]
    simp only [Set.mem_Icc] at ih ⊢
    split <;> dsimp only <;> constructor <;> constructor <;> linarith

private theorem tendsto_frac (hα : α ∈ Set.Ioo 0 1) :
    Filter.Tendsto (fun j => natPairToReal (sternBrocotFrac α j)) Filter.atTop (nhds α) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun _ => dist_nonneg) ?_ tendsto_one_div_add_atTop_nhds_zero_nat
  intro j
  have hd : (j : ℝ) + 1 ≤ (sternBrocotFrac α j).2 := by
    exact_mod_cast (Nat.le_succ _).trans (denominators α j).2.2
  have hp : 0 < ((sternBrocotFrac α j).2 : ℝ) := lt_of_lt_of_le (by positivity) hd
  rw [Real.dist_eq, natPairToReal, div_sub' hp.ne', mul_comm _ α, abs_div, abs_of_pos hp,
    ← error_diff]
  refine div_le_div₀ zero_le_one ?_ (by positivity) hd
  have hb := errors_bounded hα (j + 1)
  simp only [Set.mem_Icc] at hb
  exact abs_le.mpr ⟨by linarith, by linarith⟩

-- In block k the fixed error is on the left for even k, on the right for odd k.
private def orient (k : ℕ) (x y : ℝ) : ℝ × ℝ := if Even k then (x, y) else (y, x)

open GenContFract

-- One division: subtract x from y exactly a times, leaving the next fractional
-- part times x. The strict remainder bound also determines every intervening letter.
private theorem block (hα : α < 1) {n k a : ℕ} {p : IntFractPair ℝ} {y : ℝ}
    (hp : IntFractPair.stream α k = some p) (hi : Irrational p.fr) (hy : 0 < y)
    (he : errors α n = orient k (p.fr * y) y)
    (ha : (GenContFract.of α).partDens.get? k = some (a : ℝ)) :
    (∃ (q : IntFractPair ℝ) (x : ℝ), IntFractPair.stream α (k + 1) = some q ∧
      Irrational q.fr ∧ 0 < x ∧ errors α (n + a) = orient (k + 1) (q.fr * x) x) ∧
    ∀ j, n ≤ j + 1 → j + 1 < n + a → sternBrocotRep α j = if Even k then .L else .R := by
  let q := IntFractPair.of p.fr⁻¹
  have hq : IntFractPair.stream α (k + 1) = some q :=
    IntFractPair.stream_succ_of_some hp hi.ne_zero
  have hqi : Irrational q.fr := hi.inv.sub_intCast ⌊p.fr⁻¹⌋
  have hpos := (IntFractPair.nth_stream_fr_nonneg hq).lt_of_ne' hqi.ne_zero
  have hb : (q.b : ℝ) = a := Option.some.inj <|
    (partDen_eq_s_b (get?_of_eq_some_of_succ_get?_intFractPair_stream hq)).symm.trans ha
  let x := p.fr * y
  have hx : 0 < x := mul_pos ((IntFractPair.nth_stream_fr_nonneg hp).lt_of_ne' hi.ne_zero) hy
  have hdiv : y = ((a : ℝ) + q.fr) * x := by
    rw [← hb, show (q.b : ℝ) + q.fr = p.fr⁻¹ from Int.floor_add_fract _,
      show x = p.fr * y from rfl, inv_mul_cancel_left₀ hi.ne_zero]
  have hlt (t : ℕ) (ht : t < a) : x < y - t * x := by
    have hta : (t : ℝ) + 1 ≤ a := by exact_mod_cast ht
    have h := mul_lt_mul_of_pos_right (hta.trans_lt (lt_add_of_pos_right _ hpos)) hx
    linarith only [h, hdiv]
  have hrun (t : ℕ) (ht : t ≤ a) : errors α (n + t) = orient k x (y - t * x) := by
    induction t with
    | zero => simpa [x] using he
    | succ t ih =>
      rw [← Nat.add_assoc, errors_succ hα, ih (by omega)]
      have h := hlt t ht
      by_cases hk : Even k <;> simp [orient, hk, h, h.not_gt] <;> ring
  constructor
  · refine ⟨q, x, hq, hqi, hx, ?_⟩
    rw [hrun a le_rfl, show y - a * x = q.fr * x by linarith only [hdiv]]
    by_cases hk : Even k <;> simp [orient, Nat.even_add_one, hk]
  · intro j hlo hhi
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hlo
    have h := hlt t (by omega)
    rw [choice, ht, hrun t (by omega)]
    by_cases hk : Even k <;> simp [orient, hk, h, h.not_gt]

end SternBrocot

open SternBrocot GenContFract in
/-- **Stern–Brocot representation and continued fractions.** Let $\alpha \in (0, 1)$ be
irrational with continued fraction expansion $\alpha = [0; a_1, a_2, \ldots]$, let
$f_1(\alpha), f_2(\alpha), \ldots$ be the fractions labelling the vertices visited by its
Stern–Brocot path, and let $SB(\alpha) = SB_1(\alpha) SB_2(\alpha) \cdots$ be its Stern–Brocot
representation. Then (i) $f_j(\alpha) \to \alpha$ as $j \to \infty$; and (ii)
$SB(\alpha) = L^{a_1 - 1} R^{a_2} L^{a_3} R^{a_4} \cdots$, that is, for all $j \ge 1$ and
$k \ge 0$ with $a_1 + \cdots + a_k \le j < a_1 + \cdots + a_{k+1}$, the letter $SB_j(\alpha)$ is
$L$ if $k$ is even and $R$ if $k$ is odd.

Source: Takanori Hida, *The Mallows Representation of the Irrational Numbers*, INTEGERS 25
(2025), Article A78, Proposition 2 (`integers-2025-A78-prop-2`). -/
public theorem sternBrocotRep_tendsto_and_contFract (α : ℝ) (hα : α ∈ Set.Ioo 0 1)
    (hirr : Irrational α) (a : ℕ → ℕ)
    (ha : ∀ k, (GenContFract.of α).partDens.get? k = some (a k : ℝ)) :
    Filter.Tendsto (fun j => natPairToReal (sternBrocotFrac α j)) Filter.atTop (nhds α) ∧
      ∀ j k, ∑ i ∈ Finset.range k, a i ≤ j + 1 → j + 1 < ∑ i ∈ Finset.range (k + 1), a i →
        sternBrocotRep α j = if Even k then .L else .R := by
  refine ⟨tendsto_frac hα, ?_⟩
  have start (k : ℕ) : ∃ (p : IntFractPair ℝ) (y : ℝ),
      IntFractPair.stream α k = some p ∧ Irrational p.fr ∧ 0 < y ∧
        errors α (∑ i ∈ Finset.range k, a i) = orient k (p.fr * y) y := by
    induction k with
    | zero =>
      refine ⟨IntFractPair.of α, 1, rfl, hirr.sub_intCast ⌊α⌋, one_pos, ?_⟩
      simp [errors, orient, IntFractPair.of, Int.fract_eq_self.mpr ⟨hα.1.le, hα.2⟩]
    | succ k ih =>
      obtain ⟨p, y, hp, hi, hy, he⟩ := ih
      rw [Finset.sum_range_succ]
      exact (block hα.2 hp hi hy he (ha k)).1
  intro j k hlo hhi
  obtain ⟨p, y, hp, hi, hy, he⟩ := start k
  rw [Finset.sum_range_succ] at hhi
  exact (block hα.2 hp hi hy he (ha k)).2 j hlo hhi

end MetaMathlibExt
