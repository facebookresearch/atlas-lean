/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinimumSumOfAlphaPowersDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Computability.Complexity.Karp.PartitionSizes
import CSLibExt.Computability.Complexity.Karp.SubsetSumVerify
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.DecodedTests
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds

/-!
# MINIMUM SUM OF `α`-TH POWERS belongs to NP for every fixed integer `α ≥ 2`

For a fixed integer `α ≥ 2`, an instance `(a, K, J)` specifies positive integer sizes `a`, a number
`K` of sets with `0 < K ≤ |a|`, and a positive bound `J`. A certificate `(g, bins, powers, total)`
gives:

* `g : List ℕ`, assigning each item a bin index below `K`;
* `bins : List BinCert`, one record `(idx, mask, binSum, steps)` for each bin `idx = 0, …, K - 1`,
  where `mask` marks the items assigned to bin `idx`, `binSum` is the sum of their sizes, and
  `steps` is a chain of `α` multiplication steps starting from `1` and multiplying by `binSum` at
  each step, each step carrying a binary Russian-peasant multiplication trace `(y, p, acc)` whose
  transitions satisfy `p' = p + p` and either `y = 2 y'`, `acc' = acc` or `y = 2 y' + 1`,
  `acc' = acc + p` until `y = 0`;
* `powers : List ℕ`, listing `binSum ^ α` for each bin;
* `total : ℕ`, the sum of `powers`, checked against `total ≤ J`.

The verifier canonicalizes decoded numbers before checking the certificate. It pairs each
trace with its tail to test consecutive steps, and filters the sizes by the bin mask to check
the bin sum. For a yes-instance encoded by `x`, the
canonical certificate built from a feasible partition has at most
`900 * (α + 1) ^ 2 * (|x| + 1) ^ 3` bits.

* `check_sound`, `check_complete`: soundness and completeness of the decoded check.
* `length_certificateOf_le`: cubic bit-length bound on the certificate for fixed `α`.
* `checkPoly`: polynomial time for the check on canonical encodings.
* `minimumSumOfAlphaPowers_mem_NP`: MINIMUM SUM OF `α`-TH POWERS belongs to NP for every fixed
  integer `α ≥ 2`.

Source: derived here (the certificate format and verifier are derived directly from the bitstring
definition in `MinimumSumOfAlphaPowersDefs`).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MinimumSumOfAlphaPowers

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.Karp.SSVerify (pick)
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit (length_bitEncode_list_le length_bitEncode_prod)
open DecodedInputTests

/-! ### Certificate types and the check on decoded instances -/

/-- One state `(y, p, acc)` of a binary multiplication trace. -/
private abbrev MulStep := ℕ × ℕ × ℕ

/-- One multiplication step `((u, w), tr)` in a power chain, certifying `u * s = w`. -/
private abbrev PowStep := (ℕ × ℕ) × List MulStep

/-- A bin record `(idx, mask, binSum, steps)` for bin `idx`. -/
private abbrev BinCert := ℕ × List Bool × ℕ × List PowStep

/-- The certificate `(g, bins, powers, total)`. -/
private abbrev Certificate := List ℕ × List BinCert × List ℕ × ℕ

/-- Consecutive-pair and last-element check on a nonempty list. -/
private def chainCheck {X : Type} (step : X → X → Bool) (last : X → Bool) : List X → Bool
  | [] => false
  | [x] => last x
  | x :: y :: xs => step x y && chainCheck step last (y :: xs)

/-- First-element, consecutive-pair, and last-element check on a nonempty list. -/
private def chainFrom {X : Type} (first : X → Bool) (step : X → X → Bool)
    (last : X → Bool) : List X → Bool
  | [] => false
  | x :: xs => first x && chainCheck step last (x :: xs)

/-- One transition of a binary multiplication trace. -/
private def mulTransition (t t' : MulStep) : Bool :=
  decide (t.2.1 + t.2.1 = t'.2.1) &&
    ((decide (t'.1 + t'.1 = t.1) && decide (t'.2.2 = t.2.2)) ||
      (decide (t'.1 + t'.1 + 1 = t.1) && decide (t.2.2 + t.2.1 = t'.2.2)))

/-- A multiplication trace `tr` certifies `u * s = w`. -/
private def mulOk (s : ℕ) (st : PowStep) : Bool :=
  chainFrom
    (fun t => decide (t.1 = s) && decide (t.2.1 = st.1.1) && decide (t.2.2 = 0))
    mulTransition
    (fun t => decide (t.1 = 0) && decide (t.2.2 = st.1.2))
    st.2

/-- A bin record `b` paired with `pw` matches `a`, `g`, and `binSum ^ α = pw`. -/
private def binOk (α : ℕ) (a g : List ℕ) (b : BinCert) (pw : ℕ) : Bool :=
  (decide (g.length = b.2.1.length) &&
    (g.zip b.2.1).all fun q => q.2 == decide (q.1 = b.1)) &&
    decide ((pick a b.2.1).sum = b.2.2.1) &&
    decide (b.2.2.2.length = α) &&
    chainFrom
      (fun st => decide (st.1.1 = 1))
      (fun st st' => decide (st.1.2 = st'.1.1))
      (fun st => decide (st.1.2 = pw))
      b.2.2.2 &&
    b.2.2.2.all (mulOk b.2.2.1)

/-- The check of a decoded certificate against a decoded instance for exponent `α`. -/
private def check (α : ℕ) (i : MinimumSumOfAlphaPowersInstance) (c : Certificate) : Bool :=
  i.1.all (fun s => decide (0 < s)) &&
    decide (0 < i.2.1) &&
    (decide (i.2.1 < i.1.length) || decide (i.1.length = i.2.1)) &&
    decide (0 < i.2.2) &&
    decide (i.1.length = c.1.length) &&
    c.1.all (fun l => decide (l < i.2.1)) &&
    decide (c.2.1.length = i.2.1) &&
    chainFrom (fun b => decide (b.1 = 0)) (fun b b' => decide (b.1 + 1 = b'.1))
      (fun _ => true) c.2.1 &&
    (decide (c.2.1.length = c.2.2.1.length) &&
      (c.2.1.zip c.2.2.1).all fun p => binOk α i.1 c.1 p.1 p.2) &&
    decide (c.2.2.1.sum = c.2.2.2) &&
    !decide (i.2.2 < c.2.2.2)

/-! ### Soundness -/

/-- The sum selected by a mask of the same length as `a`, written over `Fin a.length`. -/
private theorem sum_pick_fin (a : List ℕ) :
    ∀ (m : List Bool) (h : m.length = a.length),
      (pick a m).sum =
        (Finset.univ.filter fun idx : Fin a.length => m[idx.1]'(h.symm ▸ idx.isLt) = true).sum
          fun idx => a.get idx
  | m, h => by
    induction a generalizing m with
    | nil =>
      cases m with
      | nil => simp [pick]
      | cons _ _ => simp at h
    | cons x xs ih =>
      cases m with
      | nil => simp at h
      | cons b ms =>
        have hlen : ms.length = xs.length := by simpa using h
        rw [Cslib.Complexity.Karp.SSVerify.sum_pick_cons, List.headD_cons, List.tail_cons,
          ih ms hlen, Finset.sum_filter, Finset.sum_filter]
        change _ = ∑ idx : Fin (xs.length + 1),
          if (b :: ms)[idx.1]'(h.symm ▸ idx.isLt) = true then (x :: xs).get idx else 0
        rw [Fin.sum_univ_succ]
        cases b <;> simp

/-- A mask whose entries agree position by position with `g[k] = j` selects the fiber over `j`. -/
private theorem sum_pick_of_zip (a g : List ℕ) (m : List Bool) (j : ℕ)
    (hag : a.length = g.length) (hgm : g.length = m.length)
    (hzip : ∀ q ∈ g.zip m, q.2 = decide (q.1 = j)) :
    (pick a m).sum =
      (Finset.univ.filter fun idx : Fin a.length => g[idx.1]'(hag ▸ idx.isLt) = j).sum
        fun idx => a.get idx := by
  rw [sum_pick_fin a m (hgm.symm.trans hag.symm)]
  congr 1
  ext idx
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hz : idx.1 < (g.zip m).length := by
    rw [List.length_zip]
    omega
  have hmem : (g[idx.1]'(hag ▸ idx.isLt), m[idx.1]'(by omega)) ∈ g.zip m := by
    have := List.getElem_mem hz
    rwa [List.getElem_zip] at this
  have hq := hzip _ hmem
  rw [show m[idx.1] = decide (g[idx.1] = j) from hq]
  exact decide_eq_true_iff

/-- A passing multiplication trace preserves the invariant `acc + y * p = w`. -/
private theorem chainCheck_mul_sound (w : ℕ) :
    ∀ (tr : List MulStep),
      chainCheck mulTransition (fun t => decide (t.1 = 0) && decide (t.2.2 = w)) tr = true →
      ∀ t, tr.head? = some t → t.2.2 + t.1 * t.2.1 = w
  | [], h, _, _ => by simp [chainCheck] at h
  | [t], h, t₀, hhead => by
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    simp only [chainCheck, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [h.1, h.2, zero_mul, add_zero]
  | t :: t' :: ts, h, t₀, hhead => by
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    simp only [chainCheck, Bool.and_eq_true] at h
    have ih := chainCheck_mul_sound w (t' :: ts) h.2 t' rfl
    have htr := h.1
    simp only [mulTransition, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at htr
    obtain ⟨hp, heven | hodd⟩ := htr
    · obtain ⟨hy, hacc⟩ := heven
      rw [← ih, ← hp, ← hy, ← hacc]
      ring
    · obtain ⟨hy, hacc⟩ := hodd
      rw [← ih, ← hp, ← hy, ← hacc]
      ring

private theorem mulOk_sound {s : ℕ} {st : PowStep} (h : mulOk s st = true) :
    st.1.1 * s = st.1.2 := by
  cases htr : st.2 with
  | nil => simp [mulOk, htr, chainFrom] at h
  | cons t ts =>
    simp only [mulOk, htr, chainFrom, Bool.and_eq_true, decide_eq_true_eq] at h
    have hinv := chainCheck_mul_sound st.1.2 (t :: ts) h.2 t rfl
    rw [h.1.1.1, h.1.1.2, h.1.2, zero_add, mul_comm] at hinv
    exact hinv

/-- A passing power chain computes `cur * s ^ steps.length = pw`. -/
private theorem chainCheck_pow_sound (s pw : ℕ) :
    ∀ (steps : List PowStep) (cur : ℕ),
      chainCheck (fun st st' => decide (st.1.2 = st'.1.1))
        (fun st => decide (st.1.2 = pw)) steps = true →
      (∀ st ∈ steps, st.1.1 * s = st.1.2) →
      (∀ st, steps.head? = some st → st.1.1 = cur) →
      cur * s ^ steps.length = pw
  | [], _, h, _, _ => by simp [chainCheck] at h
  | [st], cur, h, hmul, hhead => by
    simp only [chainCheck, decide_eq_true_eq] at h
    have hu := hhead st rfl
    have hm := hmul st (by simp)
    simp only [List.length_singleton, pow_one, ← hu, hm, h]
  | st :: st' :: rest, cur, h, hmul, hhead => by
    simp only [chainCheck, Bool.and_eq_true, decide_eq_true_eq] at h
    have hu := hhead st rfl
    have hm := hmul st (by simp)
    have ih := chainCheck_pow_sound s pw (st' :: rest) (cur * s) h.2
      (fun x hx => hmul x (by simp [hx]))
      (fun x hx => by
        simp only [List.head?_cons, Option.some.injEq] at hx
        subst hx
        rw [← h.1, ← hm, hu])
    rw [List.length_cons, pow_succ', ← mul_assoc]
    exact ih

/-- A passing index chain numbers its entries `k, k + 1, …`. -/
private theorem chainCheck_idx_sound :
    ∀ (bins : List BinCert) (k : ℕ),
      chainCheck (fun b b' => decide (b.1 + 1 = b'.1)) (fun _ => true) bins = true →
      (∀ b, bins.head? = some b → b.1 = k) →
      ∀ j (hj : j < bins.length), bins[j].1 = k + j
  | [], _, h, _, _, _ => by simp [chainCheck] at h
  | [b], k, _, hhead, j, hj => by
    have hj0 : j = 0 := by simp at hj; omega
    subst hj0
    simpa using hhead b rfl
  | b :: b' :: bs, k, h, hhead, j, hj => by
    simp only [chainCheck, Bool.and_eq_true, decide_eq_true_eq] at h
    have hb0 := hhead b rfl
    cases j with
    | zero => simpa using hb0
    | succ j =>
      have ih := chainCheck_idx_sound (b' :: bs) (k + 1) h.2
        (fun x hx => by
          simp only [List.head?_cons, Option.some.injEq] at hx
          subst hx
          rw [← h.1, hb0])
        j (by simpa using hj)
      simp only [List.getElem_cons_succ]
      rw [ih]
      omega

/-- **Soundness.** A passing certificate witnesses well-formedness and feasibility. -/
private theorem check_sound {α : ℕ} {i : MinimumSumOfAlphaPowersInstance} {c : Certificate}
    (h : check α i c = true) : WellFormed i ∧ MinimumSumOfAlphaPowersFeasible α i := by
  obtain ⟨a, K, J⟩ := i
  obtain ⟨g, bins, powers, total⟩ := c
  simp only [check, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, decide_eq_false_iff_not, not_lt, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hpos, hKpos⟩, hKa⟩, hJpos⟩, hag⟩, hglt⟩, hbinsK⟩, hidx⟩, hbpLen, hbpAll⟩,
    hsum⟩, htotJ⟩ := h
  have hwf : WellFormed (a, K, J) := by
    refine ⟨hpos, hKpos, ?_, hJpos⟩
    dsimp only
    rcases hKa with hKa | hKa <;> omega
  have hbins_ne : bins ≠ [] := List.ne_nil_of_length_pos (by omega)
  obtain ⟨b₀, bs, hbs⟩ := List.exists_cons_of_ne_nil hbins_ne
  rw [hbs, chainFrom, Bool.and_eq_true, decide_eq_true_eq] at hidx
  have hidx_at : ∀ j (hj : j < bins.length), bins[j].1 = j := by
    intro j hj
    have h0 := chainCheck_idx_sound bins 0 (hbs ▸ hidx.2)
      (fun b hb => by
        rw [hbs, List.head?_cons, Option.some.injEq] at hb
        exact hb ▸ hidx.1)
      j hj
    simpa using h0
  let f : Fin a.length → Fin K := fun idx =>
    ⟨g[idx.1]'(hag ▸ idx.isLt), hglt _ (List.getElem_mem (hag ▸ idx.isLt))⟩
  have hpowK : powers.length = K := by omega
  have hpow_eq : ∀ j : Fin K,
      powers[j.1]'(hpowK ▸ j.isLt) =
        ((Finset.univ.filter fun idx => f idx = j).sum fun idx => a.get idx) ^ α := by
    intro j
    have hjb : j.1 < bins.length := hbinsK ▸ j.isLt
    have hjp : j.1 < powers.length := hpowK ▸ j.isLt
    have hz : j.1 < (bins.zip powers).length := by rw [List.length_zip]; omega
    have hmem : (bins[j.1]'hjb, powers[j.1]'hjp) ∈ bins.zip powers := by
      have := List.getElem_mem hz
      rwa [List.getElem_zip] at this
    have hbin := hbpAll _ hmem
    simp only [binOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at hbin
    obtain ⟨⟨⟨⟨⟨hgm, hzip⟩, hpick⟩, hstepsLen⟩, hpowChain⟩, hmulAll⟩ := hbin
    have hjidx : bins[j.1].1 = j.1 := hidx_at j.1 hjb
    have hsum_bin : bins[j.1].2.2.1 =
        (Finset.univ.filter fun idx => f idx = j).sum fun idx => a.get idx := by
      rw [← hpick, sum_pick_of_zip a g bins[j.1].2.1 bins[j.1].1 hag hgm hzip]
      congr 1
      ext idx
      simp [f, Fin.ext_iff, hjidx]
    cases hst : bins[j.1].2.2.2 with
    | nil => simp [hst, chainFrom] at hpowChain
    | cons st0 rest =>
      rw [hst, chainFrom, Bool.and_eq_true, decide_eq_true_eq] at hpowChain
      have hpow := chainCheck_pow_sound bins[j.1].2.2.1 (powers[j.1]'hjp) (st0 :: rest) 1
        hpowChain.2
        (fun st hstmem => mulOk_sound (hmulAll st (hst ▸ hstmem)))
        (fun st hhd => by
          simp only [List.head?_cons, Option.some.injEq] at hhd
          exact hhd ▸ hpowChain.1)
      rw [one_mul, ← hst, hstepsLen, hsum_bin] at hpow
      exact hpow.symm
  refine ⟨hwf, f, ?_⟩
  have hsum_fin : powers.sum = ∑ j : Fin K, powers[j.1]'(hpowK ▸ j.isLt) := by
    conv_lhs => rw [← List.ofFn_getElem (xs := powers)]
    rw [List.sum_ofFn]
    simpa using Fin.sum_congr' (fun j : Fin K => powers[j.1]'(hpowK ▸ j.isLt)) hpowK
  have hsum_eq :
      ∑ j : Fin K, ((Finset.univ.filter fun idx => f idx = j).sum fun idx => a.get idx) ^ α =
        powers.sum := by
    rw [hsum_fin]
    exact Finset.sum_congr rfl fun j _ => (hpow_eq j).symm
  rw [hsum_eq, hsum]
  exact htotJ

/-! ### Constructing a canonical certificate and completeness -/

/-- The binary multiplication trace starting from `(y, p, acc)`. -/
private def mulTraceFrom (y p acc : ℕ) : List MulStep :=
  if _ : y = 0 then [(0, p, acc)]
  else (y, p, acc) :: mulTraceFrom (y / 2) (p + p) (if y % 2 = 0 then acc else acc + p)
termination_by y
decreasing_by omega

private theorem mulTraceFrom_head (y p acc : ℕ) :
    ∃ ts, mulTraceFrom y p acc = (y, p, acc) :: ts := by
  by_cases hy : y = 0
  · subst hy; rw [mulTraceFrom, dite_eq_left rfl]; exact ⟨[], rfl⟩
  · rw [mulTraceFrom, dite_eq_right hy]; exact ⟨_, rfl⟩

private theorem chainCheck_mulTraceFrom (w y p acc : ℕ) (hinv : acc + y * p = w) :
    chainCheck mulTransition (fun t => decide (t.1 = 0) && decide (t.2.2 = w))
      (mulTraceFrom y p acc) = true := by
  by_cases hy : y = 0
  · subst hy
    rw [mulTraceFrom, dite_eq_left rfl]
    simp only [zero_mul, add_zero] at hinv
    simp [chainCheck, hinv]
  · rw [mulTraceFrom, dite_eq_right hy]
    have _ : y / 2 < y := Nat.div_lt_self (Nat.pos_of_ne_zero hy) one_lt_two
    set acc' := if y % 2 = 0 then acc else acc + p
    have hinv' : acc' + (y / 2) * (p + p) = w := by
      dsimp only [acc']
      rcases Nat.mod_two_eq_zero_or_one y with hm | hm
      · simp only [hm, ↓reduceIte]
        have : 2 * (y / 2) = y := by omega
        nlinarith
      · simp only [hm, one_ne_zero, ↓reduceIte]
        have : 2 * (y / 2) + 1 = y := by omega
        nlinarith
    have ih := chainCheck_mulTraceFrom w (y / 2) (p + p) acc' hinv'
    obtain ⟨ts, hts⟩ := mulTraceFrom_head (y / 2) (p + p) acc'
    rw [hts] at ih ⊢
    simp only [chainCheck, Bool.and_eq_true]
    refine ⟨?_, ih⟩
    simp only [mulTransition, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, true_and]
    rcases Nat.mod_two_eq_zero_or_one y with hm | hm
    · left; exact ⟨by omega, by simp [acc', hm]⟩
    · right; exact ⟨by omega, by simp [acc', hm]⟩
termination_by y

private theorem mulOk_mulTraceFrom (s u : ℕ) :
    mulOk s ((u, u * s), mulTraceFrom s u 0) = true := by
  obtain ⟨ts, hts⟩ := mulTraceFrom_head s u 0
  have hc := chainCheck_mulTraceFrom (u * s) s u 0 (by rw [zero_add, mul_comm])
  rw [mulOk, hts, chainFrom]
  rw [hts] at hc
  simpa using hc

/-- The chain of `α` power steps for base `s`. -/
private def powStepsOf (α s : ℕ) : List PowStep :=
  (List.range α).map fun t => ((s ^ t, s ^ (t + 1)), mulTraceFrom s (s ^ t) 0)

private theorem chainCheck_powSteps_aux (s : ℕ) :
    ∀ (k t₀ : ℕ),
      chainCheck (fun st st' => decide (st.1.2 = st'.1.1))
        (fun st => decide (st.1.2 = s ^ (t₀ + k + 1)))
        (((List.range (k + 1)).map fun t =>
          ((s ^ (t₀ + t), s ^ (t₀ + t + 1)), mulTraceFrom s (s ^ (t₀ + t)) 0))) = true
  | 0, t₀ => by simp [chainCheck]
  | k + 1, t₀ => by
    have hrange : List.range (k + 2) = 0 :: (List.range (k + 1)).map (· + 1) := by
      rw [List.range_succ_eq_map]
    rw [hrange, List.map_cons, List.map_map]
    have hmap : ((fun t =>
          ((s ^ (t₀ + t), s ^ (t₀ + t + 1)), mulTraceFrom s (s ^ (t₀ + t)) 0)) ∘ (· + 1)) =
        fun t => ((s ^ (t₀ + 1 + t), s ^ (t₀ + 1 + t + 1)),
          mulTraceFrom s (s ^ (t₀ + 1 + t)) 0) := by
      funext t
      simp only [Function.comp_apply, Nat.add_assoc, Nat.add_comm 1 t]
    rw [hmap]
    have hrange' : List.range (k + 1) = 0 :: (List.range k).map (· + 1) := by
      rw [List.range_succ_eq_map]
    have hih := chainCheck_powSteps_aux s k (t₀ + 1)
    rw [show t₀ + 1 + k + 1 = t₀ + (k + 1) + 1 by omega] at hih
    conv_lhs => rw [hrange', List.map_cons]
    simp only [chainCheck, Bool.and_eq_true, decide_eq_true_eq, Nat.add_zero, true_and]
    simpa [hrange'] using hih

private theorem chainFrom_powStepsOf {α : ℕ} (hα : 0 < α) (s : ℕ) :
    chainFrom
      (fun st => decide (st.1.1 = 1))
      (fun st st' => decide (st.1.2 = st'.1.1))
      (fun st => decide (st.1.2 = s ^ α))
      (powStepsOf α s) = true := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hα)
  have h1 := chainCheck_powSteps_aux s k 0
  have hrange : List.range (k + 1) = 0 :: (List.range k).map (· + 1) :=
    List.range_succ_eq_map (n := k)
  have hpow : powStepsOf (k + 1) s =
      (List.range (k + 1)).map fun t =>
        ((s ^ (0 + t), s ^ (0 + t + 1)), mulTraceFrom s (s ^ (0 + t)) 0) := by
    simp [powStepsOf]
  rw [hpow]
  rw [show 0 + k + 1 = k + 1 by omega] at h1
  conv_lhs => rw [hrange, List.map_cons]
  rw [chainFrom, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨by simp, ?_⟩
  simpa [hrange] using h1

/-- The certificate built from a partition `f : Fin a.length → Fin K`. -/
private def certificateOf (α : ℕ) (a : List ℕ) (K : ℕ) (f : Fin a.length → Fin K) : Certificate :=
  let g : List ℕ := List.ofFn fun idx : Fin a.length => (f idx : ℕ)
  let s : Fin K → ℕ := fun j =>
    (Finset.univ.filter fun idx => f idx = j).sum fun idx => a.get idx
  let bins : List BinCert := List.ofFn fun j : Fin K =>
    ((j : ℕ), g.map (fun l => decide (l = (j : ℕ))), s j, powStepsOf α (s j))
  let powers : List ℕ := List.ofFn fun j : Fin K => (s j) ^ α
  (g, bins, powers, powers.sum)

private theorem chainCheck_idx_of_getElem :
    ∀ (L : List BinCert) (k : ℕ), L ≠ [] →
      (∀ j (hj : j < L.length), L[j].1 = k + j) →
      chainCheck (fun b b' => decide (b.1 + 1 = b'.1)) (fun _ => true) L = true
  | [], _, hne, _ => absurd rfl hne
  | [_], _, _, _ => rfl
  | b :: b' :: bs, k, _, h => by
    have h0 : b.1 = k := by have := h 0 (by simp); simpa using this
    have h1 : b'.1 = k + 1 := by have := h 1 (by simp); simpa using this
    simp only [chainCheck, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨by omega, chainCheck_idx_of_getElem (b' :: bs) (k + 1) (by simp) fun j hj => ?_⟩
    have := h (j + 1) (by simpa using hj)
    simp only [List.getElem_cons_succ] at this
    omega

/-- **Completeness.** A well-formed feasible instance passes the certificate of its partition. -/
private theorem check_complete {α : ℕ} (hα : 2 ≤ α) {i : MinimumSumOfAlphaPowersInstance}
    (hw : WellFormed i) {f : Fin i.1.length → Fin i.2.1}
    (hfeas : ∑ j : Fin i.2.1,
      ((Finset.univ.filter fun idx => f idx = j).sum fun idx => i.1.get idx) ^ α ≤ i.2.2) :
    check α i (certificateOf α i.1 i.2.1 f) = true := by
  obtain ⟨a, K, J⟩ := i
  obtain ⟨hpos, hKpos, hKa, hJpos⟩ := hw
  dsimp only at f hfeas hpos hKpos hKa hJpos ⊢
  set g : List ℕ := List.ofFn fun idx : Fin a.length => (f idx : ℕ)
  set s : Fin K → ℕ := fun j =>
    (Finset.univ.filter fun idx => f idx = j).sum fun idx => a.get idx
  set bins : List BinCert := List.ofFn fun j : Fin K =>
    ((j : ℕ), g.map (fun l => decide (l = (j : ℕ))), s j, powStepsOf α (s j))
  set powers : List ℕ := List.ofFn fun j : Fin K => (s j) ^ α
  change check α (a, K, J) (g, bins, powers, powers.sum) = true
  have hαpos : 0 < α := by omega
  have hbins_chain :
      chainFrom (fun b : BinCert => decide (b.1 = 0)) (fun b b' => decide (b.1 + 1 = b'.1))
        (fun _ => true) bins = true := by
    have hne : bins ≠ [] := List.ne_nil_of_length_pos (by simp [bins]; omega)
    have hchk : chainCheck (fun b b' => decide (b.1 + 1 = b'.1)) (fun _ => true) bins = true :=
      chainCheck_idx_of_getElem bins 0 hne fun j hj => by simp [bins]
    obtain ⟨b₀, bs, hbs⟩ := List.exists_cons_of_ne_nil hne
    have hb0 : b₀.1 = 0 := by
      have h0 : bins[0]'(by rw [hbs]; simp) = b₀ := by simp [hbs]
      rw [← h0]
      simp [bins]
    rw [hbs, chainFrom, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hb0, hbs ▸ hchk⟩
  simp only [check, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, decide_eq_false_iff_not, not_lt, List.all_eq_true]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hpos, hKpos⟩, by omega⟩, hJpos⟩, by simp [g]⟩, ?_⟩,
    by simp [bins]⟩, hbins_chain⟩, by simp [bins, powers], ?_⟩, trivial⟩, ?_⟩
  · intro l hl
    simp only [g, List.mem_ofFn] at hl
    obtain ⟨idx, rfl⟩ := hl
    exact (f idx).isLt
  · intro p hp
    obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hp
    rw [List.length_zip] at hm
    have hmK : m < K := by simp [bins, powers] at hm; omega
    simp only [List.getElem_zip, bins, powers, List.getElem_ofFn, binOk, Bool.and_eq_true,
      decide_eq_true_eq, List.all_eq_true, beq_iff_eq]
    refine ⟨⟨⟨⟨⟨by simp, ?_⟩, ?_⟩, by simp [powStepsOf]⟩,
      chainFrom_powStepsOf hαpos (s ⟨m, hmK⟩)⟩, ?_⟩
    · intro q hq
      rw [List.zip_map_right, List.zip_eq_zipWith, List.zipWith_self, List.map_map] at hq
      obtain ⟨l, -, rfl⟩ := List.mem_map.mp hq
      simp
    · have hpick := sum_pick_of_zip a g (g.map fun l => decide (l = m)) m
        (by simp [g]) (by simp) (fun q hq => by
          rw [List.zip_map_right, List.zip_eq_zipWith, List.zipWith_self, List.map_map] at hq
          obtain ⟨l, -, rfl⟩ := List.mem_map.mp hq
          simp)
      rw [hpick]
      dsimp only [s]
      congr 1
      ext idx
      simp [g, Fin.ext_iff]
    · intro st hst
      simp only [powStepsOf, List.mem_map, List.mem_range] at hst
      obtain ⟨t, -, rfl⟩ := hst
      simpa [pow_succ] using mulOk_mulTraceFrom (s ⟨m, hmK⟩) ((s ⟨m, hmK⟩) ^ t)
  · rw [List.sum_ofFn]
    exact hfeas

/-! ### Polynomial-time check -/

-- Pair a nonempty trace with its tail. The zip omits just the last state, whose test is separate.
private theorem polyChainFrom {A X : Type} [encA : BitstringEncoding A] [encX : BitstringEncoding X]
    (d : X) {l : A → List X} {first last : A → X → Bool} {step : X → X → Bool}
    (hl : PolyRaw l) (hf : PolyRaw (fun z : A × X => first z.1 z.2))
    (hs : PolyRaw (fun z : X × X => step z.1 z.2))
    (he : PolyRaw (fun z : A × X => last z.1 z.2)) :
    PolyRaw (fun a => chainFrom (first a) step (last a) (l a)) := by
  have links (a : A) (x : X) (xs : List X) :
      chainCheck step (last a) (x :: xs) =
        (((x :: xs).zip xs).all (fun p => step p.1 p.2) &&
          last a ((x :: xs).getD xs.length d)) := by
    induction xs generalizing x with
    | nil => simp [chainCheck]
    | cons y ys ih => simp [chainCheck, ih, Bool.and_assoc]
  have pairs := (hl.pair (hl.drop_comp (PolyRaw.const 1))).comp PolyRaw.zip
  have hfirst := (PolyRaw.id.pair (hl.headD_comp d)).comp hf
  have hsteps := pairs.all_comp (p := fun _ p => step p.1 p.2) (PolyRaw.snd.comp hs)
  have hlast := (PolyRaw.id.pair (hl.getD_comp (hl.length_comp.natSub (PolyRaw.const 1)) d)).comp he
  refine (hl.isEmpty_comp.not_comp.and_comp
    (hfirst.and_comp (hsteps.and_comp hlast))).congr fun a => ?_
  cases l a with
  | nil => rfl
  | cons x xs => simp [chainFrom, links]

private theorem polyMulOk : PolyRaw (fun z : ℕ × PowStep => mulOk z.1 z.2) := by
  unfold mulOk
  apply polyChainFrom default
  · fun_prop
  · fun_prop
  · unfold mulTransition
    fun_prop
  · fun_prop

-- Read the sum and normalize its binary output to use it in further raw maps.
private theorem polySum : PolyRaw (fun l : List ℕ => l.sum) := by
  obtain ⟨_, hS, hs⟩ := (Decoded.source (α := List ℕ)).total
  obtain ⟨_, hN, hn⟩ := polyCanonical_nat
  exact ⟨_, hS.comp hN, fun l => hn _ _ (hs _ _ (bitDecode_bitEncode l))⟩

private theorem polyPick : PolyRaw (fun z : List ℕ × List Bool => pick z.1 z.2) := by
  refine (PolyRaw.zip.listFlatMap (f := fun _ p => if p.2 then [p.1] else [])
    (by fun_prop)).congr ?_
  rintro ⟨a, m⟩
  induction a generalizing m with
  | nil => simp [pick]
  | cons x xs ih =>
    cases m with
    | nil => simpa [pick] using ih []
    | cons b bs => cases b <;> simp [pick, ih]

private theorem polyBinOk (α : ℕ) : PolyRaw (fun z : (List ℕ × List ℕ) × BinCert × ℕ =>
    binOk α z.1.1 z.1.2 z.2.1 z.2.2) := by
  have hz : PolyRaw (fun z : (List ℕ × List ℕ) × BinCert × ℕ => z.1.2.zip z.2.1.2.1) :=
    (PolyRaw.pair (by fun_prop) (by fun_prop)).comp PolyRaw.zip
  have hsum : PolyRaw (fun z : (List ℕ × List ℕ) × BinCert × ℕ => (pick z.1.1 z.2.1.2.1).sum) :=
    (PolyRaw.pair (by fun_prop) (by fun_prop)).comp (polyPick.comp polySum)
  unfold binOk
  apply PolyRaw.and_comp
  · apply PolyRaw.and_comp
    · simp only [Bool.beq_eq_decide_eq]
      fun_prop
    · apply polyChainFrom default <;> fun_prop
  · exact PolyRaw.all_comp (by fun_prop) ((PolyRaw.pair (by fun_prop) PolyRaw.snd).comp polyMulOk)

private theorem checkPoly (α : ℕ) :
    PolyRaw (fun z : MinimumSumOfAlphaPowersInstance × Certificate => check α z.1 z.2) := by
  unfold check
  refine PolyRaw.and_comp ?_ (by fun_prop)
  refine PolyRaw.and_comp ?_ (PolyRaw.decide_eq (PolyRaw.comp (by fun_prop) polySum) (by fun_prop))
  apply PolyRaw.and_comp
  · refine PolyRaw.and_comp (by fun_prop) ?_
    apply polyChainFrom default <;> fun_prop
  · refine PolyRaw.and_comp (by fun_prop) ?_
    apply PolyRaw.all_comp
    · exact (PolyRaw.pair (by fun_prop) (by fun_prop)).comp PolyRaw.zip
    · exact ((PolyRaw.pair (by fun_prop) (by fun_prop)).pair PolyRaw.snd).comp (polyBinOk α)

/-! ### The certificate is short -/

/-- Length and entry bounds for `mulTraceFrom y p acc` when `y < 2 ^ k`. -/
private theorem mulTraceFrom_bound :
    ∀ (k y p acc : ℕ), y < 2 ^ k →
      (mulTraceFrom y p acc).length ≤ k + 1 ∧
        ∀ t ∈ mulTraceFrom y p acc,
          t.1 ≤ y ∧ t.2.1 ≤ p * 2 ^ k ∧ t.2.2 ≤ acc + y * p
  | 0, y, p, acc, hy => by
    have hy0 : y = 0 := by simp at hy; omega
    subst hy0
    unfold mulTraceFrom
    simp
  | k + 1, y, p, acc, hy => by
    by_cases hy0 : y = 0
    · subst hy0
      rw [mulTraceFrom, dite_eq_left rfl]
      simp only [List.length_singleton, List.mem_singleton, forall_eq, zero_mul, add_zero,
        le_refl, true_and, and_true]
      exact ⟨by omega, Nat.le_mul_of_pos_right p (Nat.two_pow_pos (k + 1))⟩
    · rw [mulTraceFrom, dite_eq_right hy0]
      have hy2 : y / 2 < 2 ^ k := by rw [pow_succ] at hy; omega
      set acc' := if y % 2 = 0 then acc else acc + p
      obtain ⟨hlen, hmem⟩ := mulTraceFrom_bound k (y / 2) (p + p) acc' hy2
      have hacc_eq : acc' + (y / 2) * (p + p) = acc + y * p := by
        dsimp only [acc']
        rcases Nat.mod_two_eq_zero_or_one y with hm | hm
        · simp only [hm, ↓reduceIte]
          have : 2 * (y / 2) = y := by omega
          nlinarith
        · simp only [hm, one_ne_zero, ↓reduceIte]
          have : 2 * (y / 2) + 1 = y := by omega
          nlinarith
      refine ⟨by simp only [List.length_cons]; omega, fun t ht => ?_⟩
      simp only [List.mem_cons] at ht
      rcases ht with rfl | ht
      · exact ⟨le_rfl, Nat.le_mul_of_pos_right p (Nat.two_pow_pos (k + 1)), Nat.le_add_right _ _⟩
      · obtain ⟨ht1, ht2, ht3⟩ := hmem t ht
        refine ⟨le_trans ht1 (Nat.div_le_self y 2), ?_, hacc_eq ▸ ht3⟩
        calc t.2.1 ≤ (p + p) * 2 ^ k := ht2
          _ = p * 2 ^ (k + 1) := by rw [pow_succ']; ring

/-- **The certificate is short.** On an encoding `x` of a well-formed instance, the certificate
built from any partition has at most `900 * (α + 1) ^ 2 * (|x| + 1) ^ 3` bits. -/
private theorem length_certificateOf_le {α : ℕ} {x : List Bool}
    {i : MinimumSumOfAlphaPowersInstance} (hx : bitDecode x = some i) (hw : WellFormed i)
    (f : Fin i.1.length → Fin i.2.1) :
    (bitEncode (certificateOf α i.1 i.2.1 f)).length ≤
      900 * (α + 1) ^ 2 * (x.length + 1) ^ 3 := by
  obtain ⟨a, K, J⟩ := i
  obtain ⟨-, -, hKa, -⟩ := hw
  dsimp only at f hKa ⊢
  obtain ⟨ab, r, rfl, ha, -⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hx
  set L := (delimit ab ++ r).length
  have habL : ab.length ≤ L := by
    simp only [L, List.length_append, length_delimit]
    omega
  have hNL : a.length ≤ L :=
    (Cslib.Complexity.PolynomialEncoding.decoded_list_length_le ha).trans habL
  have hKL : K ≤ L := hKa.trans hNL
  set X := L + 1 with hX
  set A := α + 1 with hA
  set B := 2 * L + 1 with hBdef
  set M := α * B + 1 with hMdef
  have hX1 : 1 ≤ X := by omega
  have hA1 : 1 ≤ A := by omega
  have hB : B ≤ 2 * X := by omega
  have hM : M ≤ 2 * (A * X) := by
    have : α * B ≤ α * (2 * X) := Nat.mul_le_mul_left α hB
    nlinarith
  -- Every bin sum is strictly below `2 ^ B`.
  set s : Fin K → ℕ := fun j =>
    (Finset.univ.filter fun idx => f idx = j).sum fun idx => a.get idx
  have hs_lt : ∀ j : Fin K, s j < 2 ^ B := by
    intro j
    have hle : s j ≤ (Finset.univ : Finset (Fin a.length)).sum fun idx => a.get idx :=
      Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    rw [← List.sum_ofFn, List.ofFn_get] at hle
    refine hle.trans_lt (Nat.size_le.mp ?_)
    rw [← BinaryNatEncoding.length_encodeNat]
    refine (Partition.sum_encoding_length_le a).trans
      ((decoded_list_nat_encode_length_le ha).trans ?_)
    simp only [B, L, List.length_append, length_delimit]
    omega
  have hpow_lt : ∀ (j : Fin K) (t : ℕ), t ≤ α → (s j) ^ t < 2 ^ M := by
    intro j t ht
    calc (s j) ^ t ≤ (2 ^ B) ^ t := Nat.pow_le_pow_left (hs_lt j).le t
      _ = 2 ^ (B * t) := (pow_mul 2 B t).symm
      _ ≤ 2 ^ (α * B) := Nat.pow_le_pow_right (by omega)
          (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right B ht)
      _ < 2 ^ M := Nat.pow_lt_pow_right (by omega) (by omega)
  -- Bound on each `PowStep` in `powStepsOf α (s j)`.
  have hsteps_le : ∀ j : Fin K,
      (bitEncode (powStepsOf α (s j))).length ≤ 181 * (A ^ 2 * X ^ 2) := by
    intro j
    have hstep_each : ∀ st ∈ powStepsOf α (s j),
        (bitEncode st).length ≤ 90 * (A * X ^ 2) := by
      intro st hst
      simp only [powStepsOf, List.mem_map, List.mem_range] at hst
      obtain ⟨t, ht, rfl⟩ := hst
      obtain ⟨htr_len, htr_mem⟩ := mulTraceFrom_bound B (s j) ((s j) ^ t) 0 (hs_lt j)
      have hu_sz : ((s j) ^ t).size ≤ M := Nat.size_le.mpr (hpow_lt j t (by omega))
      have hw_sz : ((s j) ^ (t + 1)).size ≤ M := Nat.size_le.mpr (hpow_lt j (t + 1) (by omega))
      have htr_each : ∀ step ∈ mulTraceFrom (s j) ((s j) ^ t) 0,
          (bitEncode step).length ≤ 5 * M + 2 := by
        intro step hstep
        obtain ⟨h1, h2, h3⟩ := htr_mem step hstep
        have hs1 : step.1.size ≤ M := Nat.size_le.mpr <|
          (h1.trans_lt (hs_lt j)).trans_le (Nat.pow_le_pow_right (by omega) (by
            have : B ≤ α * B := Nat.le_mul_of_pos_left B (by omega)
            omega))
        have hs2 : step.2.1.size ≤ M := Nat.size_le.mpr <| by
          calc step.2.1 ≤ (s j) ^ t * 2 ^ B := h2
            _ ≤ (2 ^ B) ^ t * 2 ^ B := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (hs_lt j).le t)
            _ = 2 ^ (B * (t + 1)) := by rw [← pow_mul, ← pow_add, ← Nat.mul_succ]
            _ ≤ 2 ^ (α * B) := Nat.pow_le_pow_right (by omega)
                (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right B (by omega))
            _ < 2 ^ M := Nat.pow_lt_pow_right (by omega) (by omega)
        have hs3 : step.2.2.size ≤ M := Nat.size_le.mpr <| by
          have : step.2.2 ≤ (s j) ^ (t + 1) := by simpa [pow_succ'] using h3
          exact this.trans_lt (hpow_lt j (t + 1) (by omega))
        simp only [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
        omega
      have htr_enc : (bitEncode (mulTraceFrom (s j) ((s j) ^ t) 0)).length ≤
          (B + 1) * (10 * M + 5) := by
        have h := length_bitEncode_list_le htr_each
        rw [show 2 * (5 * M + 2) + 1 = 10 * M + 5 by omega] at h
        exact h.trans (Nat.mul_le_mul_right _ htr_len)
      have hpair : (bitEncode (((s j) ^ t, (s j) ^ (t + 1)) : ℕ × ℕ)).length ≤ 3 * M + 1 := by
        simp only [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
        omega
      rw [length_bitEncode_prod]
      dsimp only
      have hAX1 : 1 ≤ A * X := Nat.mul_pos hA1 hX1
      have hAX2 : A * X ≤ A * X ^ 2 := by
        calc A * X = A * (X * 1) := by ring
          _ ≤ A * (X * X) := Nat.mul_le_mul_left A (Nat.mul_le_mul_left X hX1)
          _ = A * X ^ 2 := by ring
      have h10M : 10 * M + 5 ≤ 25 * (A * X) := by omega
      have h1 : (B + 1) * (10 * M + 5) ≤ (3 * X) * (25 * (A * X)) :=
        Nat.mul_le_mul (by omega) h10M
      have h1' : (B + 1) * (10 * M + 5) ≤ 75 * (A * X ^ 2) := by
        calc (B + 1) * (10 * M + 5) ≤ (3 * X) * (25 * (A * X)) := h1
          _ = 75 * (A * X ^ 2) := by ring
      have h6M : 6 * M + 3 ≤ 15 * (A * X ^ 2) := by omega
      omega
    have hlen : (powStepsOf α (s j)).length = α := by simp [powStepsOf]
    have h1 := length_bitEncode_list_le hstep_each
    rw [hlen] at h1
    have hAX2_1 : 1 ≤ A * X ^ 2 := Nat.mul_pos hA1 (Nat.one_le_pow 2 X hX1)
    have h2 : α * (2 * (90 * (A * X ^ 2)) + 1) ≤ A * (181 * (A * X ^ 2)) :=
      Nat.mul_le_mul (by omega) (by omega)
    calc (bitEncode (powStepsOf α (s j))).length
        ≤ α * (2 * (90 * (A * X ^ 2)) + 1) := h1
      _ ≤ A * (181 * (A * X ^ 2)) := h2
      _ = 181 * (A ^ 2 * X ^ 2) := by ring
  -- Bound on each component of `certificateOf α a K f`.
  set g : List ℕ := List.ofFn fun idx : Fin a.length => (f idx : ℕ)
  set bins : List BinCert := List.ofFn fun j : Fin K =>
    ((j : ℕ), g.map (fun l => decide (l = (j : ℕ))), s j, powStepsOf α (s j))
  set powers : List ℕ := List.ofFn fun j : Fin K => (s j) ^ α
  have hA2_1 : 1 ≤ A ^ 2 := Nat.one_le_pow 2 A hA1
  have hX2_1 : 1 ≤ X ^ 2 := Nat.one_le_pow 2 X hX1
  have hA2X2_1 : 1 ≤ A ^ 2 * X ^ 2 := Nat.mul_pos hA2_1 hX2_1
  have hX_le_A2X2 : X ≤ A ^ 2 * X ^ 2 := by
    calc X = 1 * (X * 1) := by ring
      _ ≤ A ^ 2 * (X * X) := Nat.mul_le_mul hA2_1 (Nat.mul_le_mul_left X hX1)
      _ = A ^ 2 * X ^ 2 := by ring
  have hg_le : (bitEncode g).length ≤ 3 * X ^ 2 := by
    have h1 : (bitEncode g).length ≤ L * (2 * L + 1) :=
      Cslib.Complexity.PolynomialEncoding.bounded_nat_list_encode_length_le g L
        (by simp [g, hNL]) fun l hl => by
          simp only [g, List.mem_ofFn] at hl
          obtain ⟨idx, rfl⟩ := hl
          exact (f idx).isLt.trans_le hKL
    have h2 : L * (2 * L + 1) ≤ X * (3 * X) := Nat.mul_le_mul (by omega) (by omega)
    calc (bitEncode g).length ≤ L * (2 * L + 1) := h1
      _ ≤ X * (3 * X) := h2
      _ = 3 * X ^ 2 := by ring
  have hbins_le : (bitEncode bins).length ≤ 401 * (A ^ 2 * X ^ 3) := by
    have hbin_each : ∀ b ∈ bins, (bitEncode b).length ≤ 200 * (A ^ 2 * X ^ 2) := by
      intro b hb
      simp only [bins, List.mem_ofFn] at hb
      obtain ⟨j, rfl⟩ := hb
      have hj_sz : (j : ℕ).size ≤ L :=
        Nat.size_le.mpr (Nat.lt_trans (Nat.lt_of_lt_of_le j.isLt hKL) Nat.lt_two_pow_self)
      have hs_sz : (s j).size ≤ B := Nat.size_le.mpr (hs_lt j)
      have hmask_len : (bitEncode (g.map fun l => decide (l = (j : ℕ)))).length = 3 * a.length := by
        rw [length_bitEncode_bits, List.length_map]
        simp [g]
      have hst_len := hsteps_le j
      simp only [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode, hmask_len]
      omega
    have h1 := length_bitEncode_list_le hbin_each
    simp only [bins, List.length_ofFn] at h1
    have h2 : K * (2 * (200 * (A ^ 2 * X ^ 2)) + 1) ≤ X * (401 * (A ^ 2 * X ^ 2)) :=
      Nat.mul_le_mul (by omega) (by omega)
    calc (bitEncode bins).length
        ≤ K * (2 * (200 * (A ^ 2 * X ^ 2)) + 1) := h1
      _ ≤ X * (401 * (A ^ 2 * X ^ 2)) := h2
      _ = 401 * (A ^ 2 * X ^ 3) := by ring
  have hpowers_le : (bitEncode powers).length ≤ 5 * (A * X ^ 2) := by
    have h1 : (bitEncode powers).length ≤ powers.length * (2 * M + 1) :=
      Cslib.Complexity.PolynomialEncoding.list_nat_encode_length_le powers M fun p hp => by
        simp only [powers, List.mem_ofFn] at hp
        obtain ⟨j, rfl⟩ := hp
        exact Nat.size_le.mpr (hpow_lt j α le_rfl)
    simp only [powers, List.length_ofFn] at h1
    have hAX1 : 1 ≤ A * X := Nat.mul_pos hA1 hX1
    have h2 : K * (2 * M + 1) ≤ X * (5 * (A * X)) := Nat.mul_le_mul (by omega) (by omega)
    calc (bitEncode powers).length
        ≤ K * (2 * M + 1) := h1
      _ ≤ X * (5 * (A * X)) := h2
      _ = 5 * (A * X ^ 2) := by ring
  have htotal_le : (bitEncode powers.sum).length ≤ (bitEncode powers).length :=
    Partition.sum_encoding_length_le powers
  change (bitEncode (g, bins, powers, powers.sum)).length ≤ 900 * A ^ 2 * X ^ 3
  rw [mul_assoc 900]
  simp only [length_bitEncode_prod]
  have hX23 : X ^ 2 ≤ A ^ 2 * X ^ 3 := by
    calc X ^ 2 = 1 * (X ^ 2 * 1) := by ring
      _ ≤ A ^ 2 * (X ^ 2 * X) := Nat.mul_le_mul hA2_1 (Nat.mul_le_mul_left _ hX1)
      _ = A ^ 2 * X ^ 3 := by ring
  have hAX23 : A * X ^ 2 ≤ A ^ 2 * X ^ 3 := by
    calc A * X ^ 2 = A * 1 * (X ^ 2 * 1) := by ring
      _ ≤ A * A * (X ^ 2 * X) := Nat.mul_le_mul (Nat.mul_le_mul_left A hA1)
          (Nat.mul_le_mul_left _ hX1)
      _ = A ^ 2 * X ^ 3 := by ring
  have h13 : 1 ≤ A ^ 2 * X ^ 3 := hX2_1.trans hX23
  omega

/-! ### Membership in NP -/

/-- **MINIMUM SUM OF `α`-TH POWERS belongs to NP for every fixed integer `α ≥ 2`.** A yes-instance
has a polynomially bounded certificate checkable in polynomial time. -/
public theorem minimumSumOfAlphaPowers_mem_NP (α : ℕ) (hα : 2 ≤ α) :
    minimumSumOfAlphaPowersDec α ∈ Cslib.Complexity.NP := by
  classical
  have hi : PolyDecodable MinimumSumOfAlphaPowersInstance :=
    polyDecodable_prod (polyDecodable_list polyDecodable_nat)
      (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have hc : PolyDecodable Certificate := by
    repeat' first | exact polyDecodable_nat | exact polyDecodable_bool
                  | apply polyDecodable_prod | apply polyDecodable_list
  have canon : PolyCanonical (MinimumSumOfAlphaPowersInstance × Certificate) := by
    repeat' first | exact polyCanonical_nat | exact polyCanonical_bool
                  | apply polyCanonical_prod | apply polyCanonical_list
  refine mem_NP_of_checks (good := fun i => WellFormed i ∧ MinimumSumOfAlphaPowersFeasible α i)
    (check := fun i c => check α i c = true) hi hc
    (Polynomial.C (900 * (α + 1) ^ 2) * (Polynomial.X + 1) ^ 3) (fun x => ?_)
    ⟨_, (checkPoly α).decodeElim canon (polyDecodable_prod hi hc) false, fun h => ?_⟩
    (fun _ _ => check_sound) ?_
  · cases hx : bitDecode (α := MinimumSumOfAlphaPowersInstance) x <;>
      simp [minimumSumOfAlphaPowersDec, hx]
  · simp [h]
  · rintro x i hx ⟨hw, f, hfeas⟩
    exact ⟨_, check_complete hα hw hfeas, by simpa using length_certificateOf_le hx hw f⟩

end MetaMathlibExt.Complexity.NPComplete.MinimumSumOfAlphaPowers
