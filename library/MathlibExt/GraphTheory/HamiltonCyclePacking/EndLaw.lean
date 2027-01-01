/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.HamiltonCyclePacking.LayerNumbers
public import MathlibExt.GraphTheory.HamiltonCyclePacking.EndPacking

import MathlibExt.GraphTheory.HamiltonCyclePacking.SparseUpper
import MathlibExt.GraphTheory.HamiltonCyclePacking.MidChain
import MathlibExt.GraphTheory.HamiltonCyclePacking.LogMoments
import MathlibExt.GraphTheory.HamiltonCyclePacking.LogEvents
import MathlibExt.GraphTheory.HamiltonCyclePacking.Thinning
import MathlibExt.GraphTheory.HamiltonCyclePacking.BalancedSubset
import Mathlib.Tactic

/-!
# Probability algebra for the dense end
-/

@[expose] public section

namespace MathlibExt.GraphTheory.HamiltonCyclePacking

open Finset MathlibExt.Combinatorics.HamiltonicityGameCriticalBiasOWR1782Problem013Wanted

variable {n m : ℕ} {l r s : ℝ}

/-- A bound for the event that the host is unsuitable or the thinning has no degree gap. -/
noncomputable def gapError (n : ℕ) (l : ℝ) :=
  (l ^ 402 + 1) / (n * Real.exp (-(15 / 16 * l))) +
  (n * ((l ^ 402 + 1) ^ 4 * Real.exp (-(7 / 8 * l)) ^ 2) +
  (n * Real.exp (-(7 / 8 * l)) / Real.exp (l / 4) + n * Real.exp (1 - 10 * l)))

/-- Hypotheses on the sampling probabilities: the first round chooses a host of density `r`, then
the missing edges are sampled in the host at rate `s`. -/
structure EndSize (n m : ℕ) (l r s : ℝ) : Prop where
  hn : 100 ≤ n
  hl : l = Real.log n
  L : 10 ^ 12 ≤ l
  r0 : 0 < r
  r1 : r ≤ 1
  s0 : 0 < s
  s1 : s ≤ 1
  hD : r * n = l ^ 400
  host : 16 * l ≤ l ^ 400
  dev : 8 * √(l ^ 400 * l) + 2 ≤ l ^ 202
  low : (m : ℝ) ≤ l ^ 400 - l ^ 202
  ext : s * (l ^ 400 + l ^ 202 - m) * Real.exp 40000 ≤ 1
  mlo : 2 / 5 * l ≤ m * s
  mhi : 200 * (m * s) ≤ (m : ℝ)
  mx : r * s * n * Real.exp 1 - 1 * l ^ 71 ≤ -(4 * l)
  margin : EndMargin l (r * (1 - s)) n

/- Maximum missing degree in the whole graph. -/
private theorem EndSize.large (h : EndSize n m l r s) :
    pr (completeBoard n) (r * s) (fun H => ¬ ∀ v, (#{x | s(v, x) ∈ H} : ℝ) ≤ l ^ 71) ≤
      n * Real.exp (-(4 * l)) := by
  classical
  let E := completeBoard n
  have h0 := mul_pos h.r0 h.s0
  have h1 : r * s ≤ 1 := (mul_le_of_le_one_right h.r0.le h.s1).trans h.r1
  let P (v : Fin n) (H : Finset (Sym2 (Fin n))) := l ^ 71 ≤ (#(H ∩ pairsAt E v) : ℝ)
  rw [show (n : ℝ) = (#(univ : Finset (Fin n)) : ℝ) by simp]
  refine le_trans (pr_mono h0.le h1 ?_) (pr_exists_card_le h0.le h1 univ P ?_)
  · intro H hh hn
    push Not at hn
    obtain ⟨v, hv⟩ := hn
    refine ⟨v, mem_univ _, ?_⟩
    unfold P
    rw [inter_pairsAt (show H ⊆ E from hh), card_pairsAt]
    exact hv.le
  · intro v _
    have h2 : (#(pairsAt E v) : ℝ) ≤ n := by
      rw [card_pairsAt]
      exact_mod_cast (card_filter_le _ _).trans (by simp : #(univ : Finset (Fin n)) ≤ n)
    refine (pr_card_ge_le (t := 1) (F := pairsAt E v) h0.le h1 zero_le_one).trans ?_
    refine Real.exp_le_exp.mpr (le_trans ?_ h.mx)
    gcongr

/- For a good host, the only additional error is the gap estimate. -/
private theorem EndSize.inner (h : EndSize n m l r s) (R : Finset (Sym2 (Fin n)))
    (hr : R ⊆ completeBoard n) (ho : Optimal (completeBoard n \ R))
    (hdeg : ∀ v, |(#{x | s(v, x) ∈ R} : ℝ) - l ^ 400| ≤ l ^ 202) :
    pr R s (fun H => ¬ Optimal (completeBoard n \ H)) ≤
      pr R s (fun H => ¬ ∀ v, (#{x | s(v, x) ∈ H} : ℝ) ≤ l ^ 71) +
      (pr R s (fun H => ¬ Adaptable (R \ H) l (r * (1 - s))) + gapError n l) := by
  have hn : 3 ≤ n := by have := h.hn; omega
  obtain ⟨G, a, hg⟩ := prepare hn h.margin.l0 hr ho hdeg
  have hd : ∀ v, (#{w | s(v, w) ∈ G} : ℝ) ≤ l ^ 402 := fun v => by
    linarith [(abs_le.mp (hg.near v)).2, h.margin.high]
  have hm : ∀ v, m ≤ #{w | s(v, w) ∈ R} := fun v => Nat.cast_le (α := ℝ) |>.mp
    (by linarith [(abs_le.mp (hdeg v)).1, h.low])
  have he : ∀ v, (1 - (1 - s)) * ((#{w | s(v, w) ∈ R} : ℝ) - m) * Real.exp 40000 ≤ 1 := by
    intro v
    rw [sub_sub_cancel]
    refine le_trans ?_ h.ext
    have hs := h.s0
    gcongr
    linarith [(abs_le.mp (hdeg v)).2]
  have hgap := pr_no_gapOff (by omega) (by linarith [h.L] : 10000 ≤ l)
    (sub_nonneg.mpr h.s1) (by linarith [h.s0]) hg.board hg.sub hd hm he
    (by rw [sub_sub_cancel]; exact h.mlo) (by rw [sub_sub_cancel]; exact h.mhi)
  have hgap' : pr R s (fun H => ¬ GapOff G H l) ≤ gapError n l := by
    rw [pr_compl] at hgap
    refine le_trans (le_of_eq (pr_congr fun H hH => ?_)) hgap
    rw [Finset.sdiff_sdiff_eq_self hH]
  refine le_trans (pr_mono h.s0.le h.s1 ?_) ((pr_or_le h.s0.le h.s1).trans
    (add_le_add le_rfl ((pr_or_le h.s0.le h.s1).trans (add_le_add le_rfl hgap'))))
  intro H hH hno
  by_contra hbad
  simp only [not_or, not_not] at hbad
  exact hno (hg.optimal hn hH h.margin hbad.2.2 hbad.2.1 hbad.1)

/-- Under `EndSize` and the dense packing and layer estimates, failure of optimal packing outside a
random subset of density `r s` has probability at most `ε` plus the degree, layer and gap errors.
-/
theorem EndSize.failure (h : EndSize n m l r s) {ε : ℝ}
    (hdense : pr (completeBoard n) (1 - r) (fun S => ¬ Optimal S) ≤ ε)
    (hlayers : pr (completeBoard n) (r * (1 - s))
      (fun S => ¬ Adaptable S l (r * (1 - s))) ≤ layerError n) :
    pr (completeBoard n) (r * s) (fun H => ¬ Optimal (completeBoard n \ H)) ≤
      ε + 1 / (n : ℝ) ^ 3 + (n * Real.exp (-(4 * l)) + (layerError n + gapError n l)) := by
  classical
  let E := completeBoard n
  let Fail := fun H => ¬ Optimal (E \ H)
  let Deg := fun H : Finset (Sym2 (Fin n)) => ¬ ∀ v, (#{x | s(v, x) ∈ H} : ℝ) ≤ l ^ 71
  let Bad := fun S : Finset (Sym2 (Fin n)) => ¬ Adaptable S l (r * (1 - s))
  let Pre := fun R => ¬ Optimal (E \ R) ∨ ∃ v, 8 * √(l ^ 400 * l) + 2 ≤
    |(#{x | s(v, x) ∈ R} : ℝ) - l ^ 400|
  have h1 := pr_degree_general h.hn h.r0.le h.r1 (.inl rfl) (by rw [h.hD, ← h.hl]; exact h.host)
  rw [h.hD, ← h.hl] at h1
  rw [pr_compl] at hdense
  have hpre : pr E r Pre ≤ ε + 1 / (n : ℝ) ^ 3 := pr_or_le_add h.r0.le h.r1 hdense h1
  have hpoint : ∀ R ⊆ E, pr R s Fail ≤ (if Pre R then 1 else 0) +
      (pr R s Deg + (pr R s (fun H => Bad (R \ H)) + gapError n l)) := by
    intro R hR
    by_cases hb : Pre R
    · rw [ite_eq_left hb]
      have hL := h.L
      have hl : 0 < l := by linarith
      have hg : 0 ≤ gapError n l := by unfold gapError; positivity
      exact (pr_le_one h.s0.le h.s1).trans (le_add_of_nonneg_right
        (add_nonneg (pr_nonneg h.s0.le h.s1) (add_nonneg (pr_nonneg h.s0.le h.s1) hg)))
    · rw [ite_eq_right hb, zero_add]
      unfold Pre at hb
      push Not at hb
      exact h.inner R hR hb.1 (fun v => (hb.2 v).le.trans h.dev)
  have hthin (P : Finset (Sym2 (Fin n)) → Prop) : ex E r (fun R => pr R s P) = pr E (r * s) P := by
    simp_rw [pr_eq_ex]
    rw [ex_thin]
  have hrest : ex E r (fun R => pr R s (fun H => Bad (R \ H))) = pr E (r * (1 - s)) Bad := by
    rw [pr_eq_ex (A := Bad), ← ex_thin_sdiff]
    refine ex_congr fun R _ => ?_
    rw [pr_eq_ex]
  change pr E (r * s) Fail ≤ _
  rw [← hthin]
  refine le_trans (ex_mono h.r0.le h.r1 hpoint) ?_
  rw [ex_add, ex_add, ex_add, ex_const, ex_ite_eq_pr, hthin, hrest]
  exact add_le_add hpre (add_le_add h.large (add_le_add hlayers le_rfl))

end MathlibExt.GraphTheory.HamiltonCyclePacking
