/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Probability.WordValues
public import Mathlib.RingTheory.Algebraic.Defs
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Finite negative-part expectation for sum values

`Cslib.Automata.WordProbability.sum_negativePart_lt_top` proves that the negative part of the
sum value has finite expectation under a terminating finite-state source. The measurable structure
on words is arbitrary: one-word sets need not be measurable.
-/

@[expose] public section

namespace Cslib.Automata.WordProbability

open MeasureTheory
open scoped ENNReal

variable {α Q S : Type*} [Fintype α] [Fintype Q] [Fintype S]

private noncomputable def advance (M : StoppingSource α S) (g : S → ℝ≥0∞) (s : S) : ℝ≥0∞ :=
  ∑ e : α × S, M.row s (some e) * g e.2

private theorem advance_mono (M : StoppingSource α S) {f g : S → ℝ≥0∞} (h : ∀ s, f s ≤ g s)
    (s : S) : advance M f s ≤ advance M g s :=
  Finset.sum_le_sum fun e _ => mul_le_mul_right (h e.2) _

private theorem advance_one_add_stop (M : StoppingSource α S) (s : S) :
    advance M (fun _ => 1) s + M.row s none = 1 := by
  have h := (M.row s).tsum_coe
  rw [tsum_fintype, Fintype.sum_option, add_comm] at h
  simpa only [advance, mul_one] using h

/-- Sum over all live paths of length `n`, with payoff `g` at the last state. -/
private noncomputable def emissionMass (M : StoppingSource α S) (g : S → ℝ≥0∞) :
    ℕ → S → ℝ≥0∞
  | 0 => g
  | n + 1 => advance M (emissionMass M g n)

private noncomputable abbrev survival (M : StoppingSource α S) := emissionMass M (fun _ => 1)

private theorem survival_antitone (M : StoppingSource α S) (s : S) : Antitone (fun n =>
    survival M n s) := by
  apply antitone_nat_of_succ_le
  suffices ∀ n t, survival M (n + 1) t ≤ survival M n t from fun n => this n s
  intro n
  induction n with
  | zero =>
    intro t
    exact le_self_add.trans_eq (advance_one_add_stop M t)
  | succ n ih => exact advance_mono M ih

private theorem survival_eventually_lt_one (M : StoppingSource α S) (s : S) :
    ∃ n, survival M n s < 1 := by
  obtain ⟨t, hst, ht⟩ := M.reachesStop s
  induction hst using Relation.ReflTransGen.head_induction_on with
  | refl =>
    refine ⟨1, lt_of_le_of_ne ?_ ?_⟩
    · exact le_self_add.trans_eq (advance_one_add_stop M t)
    · intro h
      have h' := advance_one_add_stop M t
      change advance M (fun _ => 1) t = 1 at h
      rw [h] at h'
      exact ht.ne' (ENNReal.add_right_inj ENNReal.one_ne_top |>.mp (h'.trans (add_zero _).symm))
  | @head i j hij _ ih =>
    obtain ⟨a, ha⟩ := hij
    obtain ⟨n, hn⟩ := ih
    have hsurv (t : S) : survival M n t ≤ 1 := survival_antitone M t (Nat.zero_le n)
    have hone : advance M (fun _ => 1) i ≤ 1 :=
      le_self_add.trans_eq (advance_one_add_stop M i)
    have hfin : (∑' e : α × S, M.row i (some e) * survival M n e.2) ≠ ⊤ := by
      rw [tsum_fintype]
      exact (((advance_mono M hsurv i).trans hone).trans_lt ENNReal.one_lt_top).ne
    refine ⟨n + 1, lt_of_lt_of_le ?_ hone⟩
    change advance M (survival M n) i < advance M (fun _ => 1) i
    simpa only [tsum_fintype, advance] using
      (ENNReal.tsum_lt_tsum (i := (a, j)) (g := fun e => M.row i (some e) * 1)
        hfin (fun e => mul_le_mul_right (hsurv e.2) _)
        (ENNReal.mul_lt_mul_right ha.ne' ((M.row i).apply_ne_top _) hn))

private theorem tsum_survival_lt_top (M : StoppingSource α S) (s : S) :
    (∑' n, survival M n s) < ⊤ := by
  classical
  choose cut hcut using survival_eventually_lt_one M
  let k := Finset.univ.sup cut + 1
  have : NeZero k := ⟨Nat.succ_ne_zero _⟩
  let r := Finset.univ.sup (survival M k)
  have hr : r < 1 := (Finset.sup_lt_iff zero_lt_one).mpr fun t _ =>
    (survival_antitone M t ((Finset.le_sup (Finset.mem_univ t) : cut t ≤ Finset.univ.sup cut).trans
      (Nat.le_succ _))).trans_lt (hcut t)
  have hblock (n : ℕ) (t : S) : survival M (n + k) t ≤ r * survival M n t := by
    induction n generalizing t with
    | zero => simpa [emissionMass] using
        (Finset.le_sup (Finset.mem_univ t) : survival M k t ≤ r)
    | succ n ih =>
      rw [Nat.succ_add]
      change advance M (survival M (n + k)) t ≤ r * advance M (survival M n) t
      refine (advance_mono M ih t).trans_eq ?_
      simp only [advance, Finset.mul_sum, mul_left_comm]
  have hpow (m : ℕ) : survival M (m * k) s ≤ r ^ m := by
    induction m with
    | zero => simp [emissionMass]
    | succ m ih =>
      rw [Nat.succ_mul, pow_succ']
      exact (hblock (m * k) s).trans (mul_le_mul_right ih r)
  rw [← (Nat.divModEquiv k).symm.tsum_eq, tsum_prod']
  calc
    _ ≤ ∑' m : ℕ, (k : ℝ≥0∞) * r ^ m := by
      apply tsum_le_tsum
      intro m
      dsimp only
      rw [tsum_fintype]
      calc
        _ ≤ ∑ _j : Fin k, r ^ m := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [Nat.divModEquiv_symm_apply]
          exact (survival_antitone M s (Nat.le_add_right _ _)).trans (hpow m)
        _ = _ := by simp
    _ < ⊤ := by
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
      exact ENNReal.mul_lt_top (by simp) (ENNReal.inv_lt_top.mpr (tsub_pos_of_lt hr))

private theorem emissionMass_eq_sum (M : StoppingSource α S) (g : S → ℝ≥0∞) (n : ℕ) (s : S) :
    emissionMass M g n s = ∑ w : Fin n → α,
      pathMass (fun i a j => M.row i (some (a, j))) g (List.ofFn w) s := by
  induction n generalizing s with
  | zero => simp [emissionMass, pathMass, List.ofFn_zero]
  | succ n ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => α)).sum_comp, Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, pathMass,
      emissionMass, advance, Fintype.sum_prod_type, ih, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

private theorem emissionMass_stop_add_survival (M : StoppingSource α S) (n : ℕ) (s : S) :
    emissionMass M (fun t => M.row t none) n s + survival M (n + 1) s = survival M n s := by
  induction n generalizing s with
  | zero => simpa only [emissionMass, add_comm] using advance_one_add_stop M s
  | succ n ih =>
    change advance M (emissionMass M (fun t => M.row t none) n) s +
      advance M (survival M (n + 1)) s = advance M (survival M n) s
    simp only [advance, ← Finset.sum_add_distrib, ← mul_add, ih]

/-- The mean length of a word drawn with its first-hit mass is finite. -/
private theorem tsum_length_mul_wordMass_lt_top (M : StoppingSource α S) :
    (∑' w : List α, (w.length : ℝ≥0∞) * M.wordMass w) < ⊤ := by
  classical
  cases h : M.initial with
  | none => simp [StoppingSource.wordMass, h, mul_ite]
  | some s =>
    rw [← List.equivSigmaTuple.symm.tsum_eq, tsum_sigma']
    simp only [tsum_fintype, List.equivSigmaTuple_symm_apply, List.length_ofFn,
      StoppingSource.wordMass, h, ← Finset.mul_sum, ← emissionMass_eq_sum]
    -- A word that survives past the truncation contributes the truncated length.
    have hmoment (N : ℕ) :
        (∑ n ∈ Finset.range N, (n : ℝ≥0∞) * emissionMass M (fun t => M.row t none) n s) +
          (N : ℝ≥0∞) * survival M N s = ∑ n ∈ Finset.range N, survival M (n + 1) s := by
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ, ← ih, Nat.cast_succ, add_mul, one_mul,
          ← emissionMass_stop_add_survival M N s, mul_add]
        ac_rfl
    refine lt_of_le_of_lt ?_ (tsum_survival_lt_top M s)
    rw [ENNReal.tsum_eq_iSup_nat]
    refine iSup_le fun N => le_self_add.trans_eq (hmoment N) |>.trans ?_
    refine (Finset.sum_le_sum fun n _ => survival_antitone M s (Nat.le_succ n)).trans ?_
    exact sum_le_tsum _

section FiniteWords

variable [MeasurableSpace (List α)]

/-- The word law is a sum of scaled point masses, so the lower integral of any function, measurable
or not, is at most its sum weighted by the word masses: pass to a measurable minorant. -/
private theorem lintegral_wordLaw_le (M : StoppingSource α S) (f : List α → ℝ≥0∞) :
    ∫⁻ w, f w ∂M.wordLaw ≤ ∑' w, M.wordMass w * f w := by
  obtain ⟨g, hg, hgf, h⟩ := exists_measurable_le_lintegral_eq (μ := M.wordLaw) f
  rw [h, StoppingSource.wordLaw, lintegral_sum_measure]
  refine tsum_le_tsum fun w => ?_
  rw [lintegral_smul_measure, lintegral_dirac' w hg, smul_eq_mul]
  exact mul_le_mul_right (hgf w) _

/-- Under a terminating source the negative part of the finite-word value has finite expectation:
$\int \max(-\mathrm{sumValue}(w), 0)\,d\mu(w) < \infty$ for the word law $\mu$. No measurability
of one-word sets is assumed; the integral is the lower Lebesgue integral. -/
public theorem sum_negativePart_lt_top (A : WeightedNFA α Q) (M : StoppingSource α S) :
    (∫⁻ w, (-(A.sumValue w)).toENNReal ∂M.wordLaw) < ⊤ := by
  obtain ⟨lo, _, hlo⟩ := A.exists_weight_bounds
  have hpath {s t : Q} {w : List α} (p : A.toNFA.Path s t w) :
      (w.length : ℚ) * lo ≤ A.pathSum p := by
    induction p with
    | nil => simp
    | cons t s u a w h p ih =>
      rw [WeightedNFA.pathSum_cons, List.length_cons, Nat.cast_succ, add_mul, one_mul, add_comm]
      exact add_le_add (hlo s a t h).1 ih
  have hvalue (w : List α) : (↑((w.length : ℝ) * (lo : ℝ)) : EReal) ≤ A.sumValue w := by
    refine le_iInf fun r => EReal.coe_le_coe_iff.mpr ?_
    exact_mod_cast hpath r.path
  refine lt_of_le_of_lt ((lintegral_mono (g := fun w => ENNReal.ofReal (-(lo : ℝ)) * w.length)
    fun w => ?_).trans (lintegral_wordLaw_le M _)) ?_
  · have h := EReal.toENNReal_le_toENNReal (EReal.neg_le_neg_iff.mpr (hvalue w))
    rw [← EReal.coe_neg, EReal.real_coe_toENNReal, ← mul_neg,
      ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, mul_comm] at h
    exact h
  · simp only [mul_left_comm (M.wordMass _), mul_comm (M.wordMass _), ENNReal.tsum_mul_left]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (tsum_length_mul_wordMass_lt_top M)

end FiniteWords

end Cslib.Automata.WordProbability
