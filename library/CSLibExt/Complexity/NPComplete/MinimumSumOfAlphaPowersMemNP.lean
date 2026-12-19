/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinimumSumOfAlphaPowersDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.SSVerifierSum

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

The additions and subset sums of the trace are verified by
`Cslib.Complexity.Karp.SSVerify.ssCheck` on normalized binary payloads; the remaining equalities
and comparisons, such as `l < K` and `J < total`, are decided directly on decoded numbers. The
checks are combined with the polynomial-time frame loops of
`Cslib.Complexity.PolynomialEncoding.FrameLoop` and stream scans of
`Cslib.Complexity.PolynomialEncoding.StreamScan`. For a yes-instance encoded by `x`, the
canonical certificate built from a feasible partition has at most
`900 * (α + 1) ^ 2 * (|x| + 1) ^ 3` bits.

* `check_sound`, `check_complete`: soundness and completeness of the decoded check.
* `length_certificateOf_le`: cubic bit-length bound on the certificate for fixed `α`.
* `verify`, `polyVerify`, `checkRaw_eq`: the polynomial-time verifier on raw bit strings.
* `minimumSumOfAlphaPowers_mem_NP`: MINIMUM SUM OF `α`-TH POWERS belongs to NP for every fixed
  integer `α ≥ 2`.

The problem's NP-completeness for fixed integer exponents `α ≥ 2` is noted in M. R. Garey and
D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*,
W. H. Freeman (1979), problem [SP19] MINIMUM SUM OF SQUARES, p. 225 (not read; unverified); the
certificate format and verifier here are derived directly from the bitstring definition.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MinimumSumOfAlphaPowers

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.Karp (encodeSS)
open Cslib.Complexity.Karp.SSVerify (pick ssCheck)
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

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

/-! ### The check on raw bit strings -/

/-- Normalize every binary natural payload in a raw sequence of frames. -/
private def normFrames : List Bool → List Bool :=
  blocks [] (fun b => [true, b]) (fun o => if o = some false then [true, true, false] else [false])

/-- Check `decodeNat a + decodeNat b = decodeNat c` via the SUBSET-SUM verifier. -/
private def natAddRaw (a b c : List Bool) : Bool :=
  ssCheck
    (delimit (Cslib.Complexity.FramedCNF.normalizeNat c) ++
      (delimit (Cslib.Complexity.FramedCNF.normalizeNat a) ++
        delimit (Cslib.Complexity.FramedCNF.normalizeNat b)))
    [true, true]

/-- Check `decodeNat a + decodeNat b + 1 = decodeNat c` via the SUBSET-SUM verifier. -/
private def natAddOneRaw (a b c : List Bool) : Bool :=
  ssCheck
    (delimit (Cslib.Complexity.FramedCNF.normalizeNat c) ++
      (delimit (Cslib.Complexity.FramedCNF.normalizeNat a) ++
        (delimit (Cslib.Complexity.FramedCNF.normalizeNat b) ++ delimit (encodeNat 1))))
    [true, true, true]

/-- Check `(pick as mv).sum = decodeNat target` on raw framed numbers `nums` and raw mask `mask`. -/
private def maskedSumRaw (nums target mask : List Bool) : Bool :=
  ssCheck (delimit (Cslib.Complexity.FramedCNF.normalizeNat target) ++ normFrames nums)
    (unframeBits mask)

/-- Check `as.sum = decodeNat target` on raw framed numbers `nums`. -/
private def listSumRaw (nums target : List Bool) : Bool :=
  ssCheck (delimit (Cslib.Complexity.FramedCNF.normalizeNat target) ++ normFrames nums)
    (marks [true] nums)

/-- Consecutive and terminal check for a multiplication trace on `delimit w ++ delimit t ++ t'`. -/
private def mulLinkRaw (w t t' : List Bool) : Bool :=
  let t0 := firstFrame t
  let t1 := firstFrame (afterFrame t)
  let t2 := afterFrame (afterFrame t)
  let u0 := firstFrame t'
  let u1 := firstFrame (afterFrame t')
  let u2 := afterFrame (afterFrame t')
  if t'.isEmpty then
    t0.isEmpty && decide (decodeNat t2 = decodeNat w)
  else
    natAddRaw t1 t1 u1 &&
      ((natAddRaw u0 u0 t0 && decide (decodeNat u2 = decodeNat t2)) ||
        (natAddOneRaw u0 u0 t0 && natAddRaw t2 t1 u2))

/-- Check a power step `st = ((u, w), tr)` against base `s`, read on `delimit s ++ st`. -/
private def mulOkRaw (s st : List Bool) : Bool :=
  let u := firstFrame (firstFrame st)
  let w := afterFrame (firstFrame st)
  let tr := afterFrame st
  let t0 := firstFrame tr
  decide (decodeNat (firstFrame t0) = decodeNat s) &&
    decide (decodeNat (firstFrame (afterFrame t0)) = decodeNat u) &&
    (afterFrame (afterFrame t0)).isEmpty &&
    all2 mulLinkRaw w tr (afterFrame tr ++ delimit [])

/-- Consecutive and terminal check for a power chain, read on `delimit pw ++ delimit st ++ st'`. -/
private def powLinkRaw (pw st st' : List Bool) : Bool :=
  let stw := afterFrame (firstFrame st)
  let st'u := firstFrame (firstFrame st')
  if st'.isEmpty then decide (decodeNat stw = decodeNat pw)
  else decide (decodeNat stw = decodeNat st'u)

/-- A mask bit `b` at an item labelled `l` matches bin index `j`. -/
private def bitOkRaw (j l b : List Bool) : Bool :=
  b.headD false == decide (decodeNat l = decodeNat j)

/-- Check one bin record `b` paired with `pw`, with context `ctx = delimit a ++ g`. -/
private def binOkRaw (α : ℕ) (ctx b pw : List Bool) : Bool :=
  let a := firstFrame ctx
  let g := afterFrame ctx
  let idx := firstFrame b
  let mask := firstFrame (afterFrame b)
  let binSum := firstFrame (afterFrame (afterFrame b))
  let steps := afterFrame (afterFrame (afterFrame b))
  all2 bitOkRaw idx g mask &&
    maskedSumRaw a binSum mask &&
    frameCountEq (encodeNat α) steps &&
    decide (decodeNat (firstFrame (firstFrame (firstFrame steps))) = decodeNat (encodeNat 1)) &&
    all2 powLinkRaw pw steps (afterFrame steps ++ delimit []) &&
    allF mulOkRaw binSum steps

/-- Consecutive bin-index check, read on `delimit _ ++ delimit b ++ b'`. -/
private def binIdxLinkRaw (_ b b' : List Bool) : Bool :=
  if b'.isEmpty then true
  else natAddRaw (firstFrame b) (encodeNat 1) (firstFrame b')

/-- The check on raw bit strings `x` (instance) and `w` (certificate). -/
private def checkRaw (α : ℕ) (x w : List Bool) : Bool :=
  let a := firstFrame x
  let K := firstFrame (afterFrame x)
  let J := afterFrame (afterFrame x)
  let g := firstFrame w
  let bins := firstFrame (afterFrame w)
  let powers := firstFrame (afterFrame (afterFrame w))
  let total := afterFrame (afterFrame (afterFrame w))
  allF (fun _ e => !e.isEmpty) [] a &&
    !K.isEmpty &&
    (frameLt K a || frameCountEq K a) &&
    !J.isEmpty &&
    all2 (fun _ _ _ => true) [] a g &&
    allF (fun K l => decide (decodeNat l < decodeNat K)) K g &&
    frameCountEq K bins &&
    (firstFrame (firstFrame bins)).isEmpty &&
    all2 binIdxLinkRaw [] bins (afterFrame bins ++ delimit []) &&
    all2 (binOkRaw α) (delimit a ++ g) bins powers &&
    listSumRaw powers total &&
    !decide (decodeNat J < decodeNat total)

/-- **The verifier.** The instance and the certificate decode, and the check passes. -/
private def verify (α : ℕ) (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := MinimumSumOfAlphaPowersInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && checkRaw α q.1 q.2

/-! ### The raw check reads the decoded instance and certificate -/

private theorem natAddRaw_eq (a b c : List Bool) :
    natAddRaw a b c = decide (decodeNat a + decodeNat b = decodeNat c) := by
  have he : delimit (Cslib.Complexity.FramedCNF.normalizeNat c) ++
      (delimit (Cslib.Complexity.FramedCNF.normalizeNat a) ++
        delimit (Cslib.Complexity.FramedCNF.normalizeNat b)) =
      encodeSS [decodeNat a, decodeNat b] (decodeNat c) := by
    simp [encodeSS, Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
  rw [natAddRaw, he, Bool.eq_iff_iff, decide_eq_true_iff,
    Cslib.Complexity.Karp.SSVerify.ssCheck_encode]
  simp [pick]

private theorem natAddOneRaw_eq (a b c : List Bool) :
    natAddOneRaw a b c = decide (decodeNat a + decodeNat b + 1 = decodeNat c) := by
  have he : delimit (Cslib.Complexity.FramedCNF.normalizeNat c) ++
      (delimit (Cslib.Complexity.FramedCNF.normalizeNat a) ++
        (delimit (Cslib.Complexity.FramedCNF.normalizeNat b) ++ delimit (encodeNat 1))) =
      encodeSS [decodeNat a, decodeNat b, 1] (decodeNat c) := by
    simp [encodeSS, Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
  rw [natAddOneRaw, he, Bool.eq_iff_iff, decide_eq_true_iff,
    Cslib.Complexity.Karp.SSVerify.ssCheck_encode]
  simp [pick, Nat.add_assoc]

private theorem normFrames_frames (bs : List (List Bool)) :
    normFrames (bs.map delimit).flatten =
      (bs.map fun p => delimit (Cslib.Complexity.FramedCNF.normalizeNat p)).flatten := by
  induction bs with
  | nil => simp [normFrames]
  | cons p bs ih =>
    simp only [List.map_cons, List.flatten_cons]
    rw [normFrames, blocks_frame, ← normFrames, ih, List.nil_append,
      Cslib.Complexity.FramedCNF.normalizeNat]
    congr 1
    split
    · simp [Cslib.Complexity.DenseSAT.Converter.delimit_eq, List.flatMap_append]
    · simp [Cslib.Complexity.DenseSAT.Converter.delimit_eq]

private theorem normFrames_of_decode {xs : List Bool} {as : List ℕ}
    (h : bitDecode (α := List ℕ) xs = some as) :
    normFrames xs = bitEncode as := by
  rw [Cslib.Complexity.PolynomialEncoding.decode_list_nat] at h
  obtain ⟨bs, hbs, rfl⟩ := Option.map_eq_some_iff.mp h
  rw [Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hbs, normFrames_frames,
    Cslib.Complexity.PolynomialEncoding.encode_decoded_nat_blocks]

private theorem unframeBits_of_decode {m v : List Bool}
    (h : bitDecode (α := List Bool) m = some v) : unframeBits m = v := by
  change (undelimitBlocks m).bind (List.mapM bitDecode) = some v at h
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  have hf := List.mapM_eq_some_iff_forall₂.mp hm
  rw [Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hb]
  clear h hb hm
  induction hf with
  | nil => simp [unframeBits]
  | cons hba _ ih =>
    rw [bool_eq_of_decode hba]
    simp only [List.map_cons, List.flatten_cons]
    simp only [unframeBits] at ih ⊢
    rw [blocks_frame, ih]
    rfl

private theorem maskedSumRaw_eq {nums target mask : List Bool} {as : List ℕ} {t : ℕ}
    {mv : List Bool} (ha : bitDecode (α := List ℕ) nums = some as)
    (ht : bitDecode (α := ℕ) target = some t)
    (hm : bitDecode (α := List Bool) mask = some mv) :
    maskedSumRaw nums target mask = decide ((pick as mv).sum = t) := by
  have et : decodeNat target = t := Option.some.inj ht
  have he : delimit (encodeNat t) ++ bitEncode as = encodeSS as t := by
    rw [encodeSS, Cslib.Complexity.DenseSAT.Converter.bitEncode_eq_flatMap]
    rfl
  rw [maskedSumRaw, Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode, et,
    normFrames_of_decode ha, he, unframeBits_of_decode hm, Bool.eq_iff_iff,
    Cslib.Complexity.Karp.SSVerify.ssCheck_encode, decide_eq_true_iff]

private theorem listSumRaw_eq {nums target : List Bool} {as : List ℕ} {t : ℕ}
    (ha : bitDecode (α := List ℕ) nums = some as)
    (ht : bitDecode (α := ℕ) target = some t) :
    listSumRaw nums target = decide (as.sum = t) := by
  have et : decodeNat target = t := Option.some.inj ht
  have he : delimit (encodeNat t) ++ bitEncode as = encodeSS as t := by
    rw [encodeSS, Cslib.Complexity.DenseSAT.Converter.bitEncode_eq_flatMap]
    rfl
  have hmarks : marks [true] nums = List.replicate as.length true := by
    rw [Cslib.Complexity.PolynomialEncoding.decode_list_nat] at ha
    obtain ⟨bs, hbs, rfl⟩ := Option.map_eq_some_iff.mp ha
    rw [Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hbs, marks_frames,
      List.length_map, List.flatten_replicate_singleton]
  rw [listSumRaw, Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode, et,
    normFrames_of_decode ha, he, hmarks, Bool.eq_iff_iff,
    Cslib.Complexity.Karp.SSVerify.ssCheck_encode,
    Cslib.Complexity.SSVerifierSum.pick_all as as.length le_rfl, decide_eq_true_iff]

/-- Every bit string that decodes as a pair is nonempty. -/
private theorem prod_decode_ne_nil {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {b : List Bool} {x : α × β} (h : bitDecode b = some x) : b ≠ [] := by
  rintro rfl
  simp [bitDecode, BitstringEncoding.toEncoding, undelimit] at h

/-- Lockstep comparison of a decoded list with itself shifted by one frame (with an empty sentinel
at the end) evaluates `chainCheck`. -/
private theorem all2_shift_decode {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {P : List Bool → List Bool → List Bool → Bool} {c xs : List Bool} {L : List (α × β)}
    {step : α × β → α × β → Bool} {last : α × β → Bool}
    (hxs : bitDecode (α := List (α × β)) xs = some L)
    (hlast : ∀ b a, bitDecode b = some a → P c b [] = last a)
    (hstep : ∀ b b' a a', bitDecode b = some a → bitDecode b' = some a' → P c b b' = step a a') :
    all2 P c xs (afterFrame xs ++ delimit []) = chainCheck step last L := by
  change (undelimitBlocks xs).bind (List.mapM bitDecode) = some L at hxs
  obtain ⟨bs, hbs, hm⟩ := Option.bind_eq_some_iff.mp hxs
  have hf := List.mapM_eq_some_iff_forall₂.mp hm
  rw [Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hbs]
  clear hbs hm
  cases hf with
  | nil =>
    have h0 : (([[]] : List (List Bool)).map delimit).flatten = delimit [] := by simp
    have h1 := all2_frames P c [] [[]]
    simpa [h0, chainCheck] using h1
  | @cons b a bs L' hba hf' =>
    have hafter :
        afterFrame ((b :: bs).map delimit).flatten ++ delimit [] =
          ((bs ++ [[]]).map delimit).flatten := by
      simp
    rw [hafter, all2_frames]
    have hlen : decide ((b :: bs).length = (bs ++ [[]]).length) = true := by simp
    rw [hlen, Bool.true_and]
    clear hafter hlen hxs
    induction hf' generalizing b a with
    | nil =>
      simp [chainCheck, hlast b a hba]
    | @cons b' a' bs' L'' hba' hf'' ih =>
      simp only [List.cons_append, List.zip_cons_cons, List.all_cons, chainCheck]
      rw [hstep b b' a a' hba hba', ih hba']

/-- First-frame test combined with `all2_shift_decode` evaluates `chainFrom`. -/
private theorem chainFrom_raw_eq {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {F : List Bool → Bool} {P : List Bool → List Bool → List Bool → Bool}
    {c xs : List Bool} {L : List (α × β)}
    {first : α × β → Bool} {step : α × β → α × β → Bool} {last : α × β → Bool}
    (hxs : bitDecode (α := List (α × β)) xs = some L)
    (hfirst : ∀ b a, bitDecode b = some a → F b = first a)
    (hlast : ∀ b a, bitDecode b = some a → P c b [] = last a)
    (hstep : ∀ b b' a a', bitDecode b = some a → bitDecode b' = some a' → P c b b' = step a a') :
    (F (firstFrame xs) && all2 P c xs (afterFrame xs ++ delimit [])) =
      chainFrom first step last L := by
  rw [all2_shift_decode hxs hlast hstep]
  cases L with
  | nil => simp [chainCheck, chainFrom]
  | cons a L' =>
    change (undelimitBlocks xs).bind (List.mapM bitDecode) = some (a :: L') at hxs
    obtain ⟨bs, hbs, hm⟩ := Option.bind_eq_some_iff.mp hxs
    have hf := List.mapM_eq_some_iff_forall₂.mp hm
    cases hf with
    | @cons b _ bs' _ hba _ =>
      rw [Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hbs]
      simp only [List.map_cons, List.flatten_cons, firstFrame_delimit, chainFrom, hfirst b a hba]

private theorem isEmpty_eq_decide_zero (p : List Bool) :
    p.isEmpty = decide (decodeNat p = 0) := by
  rw [Bool.eq_iff_iff, List.isEmpty_iff, decide_eq_true_iff]
  exact (decodeNat_eq_zero_iff p).symm

private theorem not_isEmpty_eq_decide_pos (p : List Bool) :
    (!p.isEmpty) = decide (0 < decodeNat p) := by
  rw [isEmpty_eq_decide_zero, ← decide_not]
  simp [Nat.pos_iff_ne_zero]

private theorem mulOkRaw_eq {sw stb : List Bool} {s : ℕ} {st : PowStep}
    (hs : bitDecode (α := ℕ) sw = some s) (hst : bitDecode (α := PowStep) stb = some st) :
    mulOkRaw sw stb = mulOk s st := by
  obtain ⟨⟨u, w⟩, tr⟩ := st
  obtain ⟨huw, htr⟩ := decode_pair_fields hst
  obtain ⟨hu, hw⟩ := decode_pair_fields huw
  have es : decodeNat sw = s := Option.some.inj hs
  have eu : decodeNat (firstFrame (firstFrame stb)) = u := Option.some.inj hu
  have ew : decodeNat (afterFrame (firstFrame stb)) = w := Option.some.inj hw
  rw [mulOkRaw, mulOk]
  have hchain := chainFrom_raw_eq
    (F := fun t0 => decide (decodeNat (firstFrame t0) = decodeNat sw) &&
      decide (decodeNat (firstFrame (afterFrame t0)) = decodeNat (firstFrame (firstFrame stb))) &&
      (afterFrame (afterFrame t0)).isEmpty)
    (P := mulLinkRaw) (c := afterFrame (firstFrame stb)) (xs := afterFrame stb)
    (first := fun t : MulStep => decide (t.1 = s) && decide (t.2.1 = u) && decide (t.2.2 = 0))
    (step := mulTransition)
    (last := fun t : MulStep => decide (t.1 = 0) && decide (t.2.2 = w))
    htr
    (fun tb t ht => by
      obtain ⟨y, p, acc⟩ := t
      obtain ⟨hy, ht₁⟩ := decode_pair_fields ht
      obtain ⟨hp, hacc⟩ := decode_pair_fields ht₁
      simp [Option.some.inj hy, Option.some.inj hp, Option.some.inj hacc, es, eu,
        isEmpty_eq_decide_zero])
    (fun tb t ht => by
      obtain ⟨y, p, acc⟩ := t
      obtain ⟨hy, ht₁⟩ := decode_pair_fields ht
      obtain ⟨-, hacc⟩ := decode_pair_fields ht₁
      simp [mulLinkRaw, Option.some.inj hy, Option.some.inj hacc, ew, isEmpty_eq_decide_zero])
    (fun tb tb' t t' ht ht' => by
      obtain ⟨y, p, acc⟩ := t
      obtain ⟨y', p', acc'⟩ := t'
      obtain ⟨hy, ht₁⟩ := decode_pair_fields ht
      obtain ⟨hp, hacc⟩ := decode_pair_fields ht₁
      obtain ⟨hy', ht'₁⟩ := decode_pair_fields ht'
      obtain ⟨hp', hacc'⟩ := decode_pair_fields ht'₁
      have hne : tb'.isEmpty = false := List.isEmpty_eq_false_iff.mpr (prod_decode_ne_nil ht')
      simp [mulLinkRaw, mulTransition, hne, natAddRaw_eq, natAddOneRaw_eq,
        Option.some.inj hy, Option.some.inj hp, Option.some.inj hacc,
        Option.some.inj hy', Option.some.inj hp', Option.some.inj hacc'])
  simpa [Bool.and_assoc] using hchain

private theorem binOkRaw_eq {α : ℕ} {ab gb bb pwb : List Bool} {a g : List ℕ} {b : BinCert}
    {pw : ℕ} (ha : bitDecode (α := List ℕ) ab = some a) (hg : bitDecode (α := List ℕ) gb = some g)
    (hb : bitDecode (α := BinCert) bb = some b) (hpw : bitDecode (α := ℕ) pwb = some pw) :
    binOkRaw α (delimit ab ++ gb) bb pwb = binOk α a g b pw := by
  obtain ⟨idx, mask, binSum, steps⟩ := b
  obtain ⟨hidx, hb₁⟩ := decode_pair_fields hb
  obtain ⟨hmask, hb₂⟩ := decode_pair_fields hb₁
  obtain ⟨hbinSum, hsteps⟩ := decode_pair_fields hb₂
  have eidx : decodeNat (firstFrame bb) = idx := Option.some.inj hidx
  have epw : decodeNat pwb = pw := Option.some.inj hpw
  have hbits : all2 bitOkRaw (firstFrame bb) gb (firstFrame (afterFrame bb)) =
      (decide (g.length = mask.length) && (g.zip mask).all fun q => q.2 == decide (q.1 = idx)) :=
    all2_decode (Q := fun l bv => bv == decide (l = idx)) hg hmask fun lb mb l bv hl hm => by
      rw [bitOkRaw, bool_eq_of_decode hm, Option.some.inj hl, eidx]
      rfl
  have hpow := chainFrom_raw_eq
    (F := fun st0 => decide (decodeNat (firstFrame (firstFrame st0)) = decodeNat (encodeNat 1)))
    (P := powLinkRaw) (c := pwb) (xs := afterFrame (afterFrame (afterFrame bb)))
    (first := fun st : PowStep => decide (st.1.1 = 1))
    (step := fun st st' : PowStep => decide (st.1.2 = st'.1.1))
    (last := fun st : PowStep => decide (st.1.2 = pw))
    hsteps
    (fun stb st hst => by
      obtain ⟨⟨u, w⟩, tr⟩ := st
      obtain ⟨huw, -⟩ := decode_pair_fields hst
      obtain ⟨hu, -⟩ := decode_pair_fields huw
      simp [Option.some.inj hu, decode_encodeNat])
    (fun stb st hst => by
      obtain ⟨⟨u, w⟩, tr⟩ := st
      obtain ⟨huw, -⟩ := decode_pair_fields hst
      obtain ⟨-, hw⟩ := decode_pair_fields huw
      simp [powLinkRaw, Option.some.inj hw, epw])
    (fun stb stb' st st' hst hst' => by
      obtain ⟨⟨u, w⟩, tr⟩ := st
      obtain ⟨⟨u', w'⟩, tr'⟩ := st'
      obtain ⟨huw, -⟩ := decode_pair_fields hst
      obtain ⟨-, hw⟩ := decode_pair_fields huw
      obtain ⟨huw', -⟩ := decode_pair_fields hst'
      obtain ⟨hu', -⟩ := decode_pair_fields huw'
      have hne : stb'.isEmpty = false := List.isEmpty_eq_false_iff.mpr (prod_decode_ne_nil hst')
      simp [powLinkRaw, hne, Option.some.inj hw, Option.some.inj hu'])
  simp only [binOkRaw, binOk, firstFrame_delimit, afterFrame_delimit]
  rw [hbits, maskedSumRaw_eq ha hbinSum hmask, frameCountEq_decode hsteps, decode_encodeNat,
    allF_decode hsteps (fun stb st hst => mulOkRaw_eq hbinSum hst)]
  simpa [Bool.and_assoc] using congrArg
    (fun z =>
      (decide (g.length = mask.length) &&
          (g.zip mask).all fun q => q.2 == decide (q.1 = idx)) &&
        decide ((pick a mask).sum = binSum) &&
        decide (steps.length = α) && z && steps.all (mulOk binSum))
    hpow

/-- On a decoded instance and certificate, the raw check equals the decoded check. -/
private theorem checkRaw_eq {α : ℕ} {x w : List Bool} {i : MinimumSumOfAlphaPowersInstance}
    {c : Certificate} (hx : bitDecode x = some i) (hw : bitDecode w = some c) :
    checkRaw α x w = check α i c := by
  obtain ⟨a, K, J⟩ := i
  obtain ⟨g, bins, powers, total⟩ := c
  obtain ⟨ha, hx₁⟩ := decode_pair_fields hx
  obtain ⟨hK, hJ⟩ := decode_pair_fields hx₁
  obtain ⟨hg, hw₁⟩ := decode_pair_fields hw
  obtain ⟨hbins, hw₂⟩ := decode_pair_fields hw₁
  obtain ⟨hpowers, htotal⟩ := decode_pair_fields hw₂
  have eK : decodeNat (firstFrame (afterFrame x)) = K := Option.some.inj hK
  have eJ : decodeNat (afterFrame (afterFrame x)) = J := Option.some.inj hJ
  have etot : decodeNat (afterFrame (afterFrame (afterFrame w))) = total := Option.some.inj htotal
  have hposA : allF (fun _ e => !e.isEmpty) [] (firstFrame x) = a.all (fun s => decide (0 < s)) :=
    allF_decode ha fun e s he => by
      rw [not_isEmpty_eq_decide_pos, Option.some.inj he]
  have hlenAG : all2 (fun _ _ _ => true) [] (firstFrame x) (firstFrame w) =
      decide (a.length = g.length) := by
    rw [all2_decode (Q := fun _ _ => true) ha hg fun _ _ _ _ _ _ => rfl]
    simp
  have hglt : allF (fun K l => decide (decodeNat l < decodeNat K))
      (firstFrame (afterFrame x)) (firstFrame w) = g.all (fun l => decide (l < K)) :=
    allF_decode hg fun lb l hl => by rw [Option.some.inj hl, eK]
  have hidx := chainFrom_raw_eq
    (F := fun b => (firstFrame b).isEmpty)
    (P := binIdxLinkRaw) (c := []) (xs := firstFrame (afterFrame w))
    (first := fun b : BinCert => decide (b.1 = 0))
    (step := fun b b' : BinCert => decide (b.1 + 1 = b'.1))
    (last := fun _ : BinCert => true)
    hbins
    (fun bb b hb => by
      obtain ⟨hidxb, -⟩ := decode_pair_fields hb
      rw [isEmpty_eq_decide_zero, Option.some.inj hidxb])
    (fun _ _ _ => rfl)
    (fun bb bb' b b' hb hb' => by
      obtain ⟨hidxb, -⟩ := decode_pair_fields hb
      obtain ⟨hidxb', -⟩ := decode_pair_fields hb'
      have hne : bb'.isEmpty = false := List.isEmpty_eq_false_iff.mpr (prod_decode_ne_nil hb')
      simp [binIdxLinkRaw, hne, natAddRaw_eq, Option.some.inj hidxb, Option.some.inj hidxb',
        decode_encodeNat])
  have hbp : all2 (binOkRaw α) (delimit (firstFrame x) ++ firstFrame w)
      (firstFrame (afterFrame w)) (firstFrame (afterFrame (afterFrame w))) =
      (decide (bins.length = powers.length) &&
        (bins.zip powers).all fun p => binOk α a g p.1 p.2) :=
    all2_decode hbins hpowers fun bb pwb b pw hb hpw => binOkRaw_eq ha hg hb hpw
  simp only [checkRaw, check]
  rw [hposA, not_isEmpty_eq_decide_pos, not_isEmpty_eq_decide_pos,
    frameLt_decode ha, frameCountEq_decode ha, hlenAG, hglt, frameCountEq_decode hbins,
    hbp, listSumRaw_eq hpowers htotal, eK, eJ, etot]
  simpa [Bool.and_assoc] using congrArg
    (fun z =>
      a.all (fun s => decide (0 < s)) &&
        decide (0 < K) &&
        (decide (K < a.length) || decide (a.length = K)) &&
        decide (0 < J) &&
        decide (a.length = g.length) &&
        g.all (fun l => decide (l < K)) &&
        decide (bins.length = K) &&
        z &&
        (decide (bins.length = powers.length) &&
          (bins.zip powers).all fun p => binOk α a g p.1 p.2) &&
        decide (powers.sum = total) &&
        !decide (J < total))
    hidx

private theorem verify_of_decode {α : ℕ} {x w : List Bool} {i : MinimumSumOfAlphaPowersInstance}
    {c : Certificate} (hx : bitDecode x = some i) (hw : bitDecode w = some c) :
    verify α (x, w) = check α i c := by
  simp [verify, hx, hw, checkRaw_eq hx hw]

private theorem verify_of_decode_none_left (α : ℕ) {x : List Bool}
    (hx : bitDecode (α := MinimumSumOfAlphaPowersInstance) x = none) (w : List Bool) :
    verify α (x, w) = false := by
  simp [verify, hx]

private theorem verify_of_decode_none_right (α : ℕ) {w : List Bool}
    (hw : bitDecode (α := Certificate) w = none) (x : List Bool) :
    verify α (x, w) = false := by
  simp [verify, hw]

/-! ### The verifier is polynomial-time -/

private theorem polyNatAdd {a b c : List Bool → List Bool} (ha : IsPolyTime a) (hb : IsPolyTime b)
    (hc : IsPolyTime c) : IsPolyTime fun s => natAddRaw (a s) (b s) (c s) := by
  have hn := Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat
  have hin : IsPolyTime fun s =>
      delimit (Cslib.Complexity.FramedCNF.normalizeNat (c s)) ++
        (delimit (Cslib.Complexity.FramedCNF.normalizeNat (a s)) ++
          delimit (Cslib.Complexity.FramedCNF.normalizeNat (b s))) :=
    polyPack (hc.comp hn) (polyPack (ha.comp hn) ((hb.comp hn).comp polyDelimit))
  exact (polyPair hin (polyConst [true, true])).comp Cslib.Complexity.Karp.isPolyTime_ssCheck

private theorem polyNatAddOne {a b c : List Bool → List Bool} (ha : IsPolyTime a)
    (hb : IsPolyTime b) (hc : IsPolyTime c) :
    IsPolyTime fun s => natAddOneRaw (a s) (b s) (c s) := by
  have hn := Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat
  have hin : IsPolyTime fun s =>
      delimit (Cslib.Complexity.FramedCNF.normalizeNat (c s)) ++
        (delimit (Cslib.Complexity.FramedCNF.normalizeNat (a s)) ++
          (delimit (Cslib.Complexity.FramedCNF.normalizeNat (b s)) ++ delimit (encodeNat 1))) :=
    polyPack (hc.comp hn) (polyPack (ha.comp hn)
      (polyPack (hb.comp hn) (polyConst (delimit (encodeNat 1)))))
  exact (polyPair hin (polyConst [true, true, true])).comp Cslib.Complexity.Karp.isPolyTime_ssCheck

private theorem polyMaskedSum {nums target mask : List Bool → List Bool}
    (hnums : IsPolyTime nums) (htarget : IsPolyTime target) (hmask : IsPolyTime mask) :
    IsPolyTime fun s => maskedSumRaw (nums s) (target s) (mask s) := by
  have hn := Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat
  have hnf : IsPolyTime normFrames := polyBlocks _ _ _
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  exact (polyPair (polyPack (htarget.comp hn) (hnums.comp hnf)) (hmask.comp hu)).comp
    Cslib.Complexity.Karp.isPolyTime_ssCheck

private theorem polyListSum {nums target : List Bool → List Bool}
    (hnums : IsPolyTime nums) (htarget : IsPolyTime target) :
    IsPolyTime fun s => listSumRaw (nums s) (target s) := by
  have hn := Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat
  have hnf : IsPolyTime normFrames := polyBlocks _ _ _
  have hm : IsPolyTime (marks [true]) := polyBlocks _ _ _
  exact (polyPair (polyPack (htarget.comp hn) (hnums.comp hnf)) (hnums.comp hm)).comp
    Cslib.Complexity.Karp.isPolyTime_ssCheck

private theorem polyCheckRaw (α : ℕ) {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw α (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  -- `mulLinkRaw` on `delimit w ++ delimit t ++ t'`.
  have hMulLink : IsPolyTime fun s =>
      mulLinkRaw (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) := by
    have hw := hF
    have ht := hA.comp hF
    have ht' := hA.comp hA
    have ht0 := ht.comp hF
    have ht1 := (ht.comp hA).comp hF
    have ht2 := (ht.comp hA).comp hA
    have hu0 := ht'.comp hF
    have hu1 := (ht'.comp hA).comp hF
    have hu2 := (ht'.comp hA).comp hA
    exact polyIteB (ht'.comp polyIsEmpty)
      (combine Bool.and (ht0.comp polyIsEmpty) (polyNatEq ht2 hw))
      (combine Bool.and (polyNatAdd ht1 ht1 hu1)
        (combine Bool.or
          (combine Bool.and (polyNatAdd hu0 hu0 ht0) (polyNatEq hu2 ht2))
          (combine Bool.and (polyNatAddOne hu0 hu0 ht0) (polyNatAdd ht2 ht1 hu2))))
  -- `mulOkRaw` on `delimit s ++ st`.
  have hMulOk : IsPolyTime fun s => mulOkRaw (firstFrame s) (afterFrame s) := by
    have hs := hF
    have hst := hA
    have hu := (hst.comp hF).comp hF
    have hw := (hst.comp hF).comp hA
    have htr := hst.comp hA
    have ht0 := htr.comp hF
    exact combine Bool.and
      (combine Bool.and
        (combine Bool.and (polyNatEq (ht0.comp hF) hs) (polyNatEq ((ht0.comp hA).comp hF) hu))
        (((ht0.comp hA).comp hA).comp polyIsEmpty))
      (polyAll2 hMulLink hw htr (polyAppend (htr.comp hA) (polyConst (delimit []))))
  -- `powLinkRaw` on `delimit pw ++ delimit st ++ st'`.
  have hPowLink : IsPolyTime fun s =>
      powLinkRaw (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) := by
    have hpw := hF
    have hst := hA.comp hF
    have hst' := hA.comp hA
    have hstw := (hst.comp hF).comp hA
    have hst'u := (hst'.comp hF).comp hF
    exact polyIteB (hst'.comp polyIsEmpty) (polyNatEq hstw hpw) (polyNatEq hstw hst'u)
  -- `bitOkRaw` on `delimit j ++ delimit l ++ b`.
  have hBit : IsPolyTime fun s =>
      bitOkRaw (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) :=
    combine (fun x y => x == y) (polyHead (hA.comp hA)) (polyNatEq (hA.comp hF) hF)
  -- `binOkRaw α` on `delimit ctx ++ delimit b ++ pw`.
  have hBinOk : IsPolyTime fun s =>
      binOkRaw α (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) := by
    have hctx := hF
    have ha := hctx.comp hF
    have hg := hctx.comp hA
    have hb := hA.comp hF
    have hpw := hA.comp hA
    have hidx := hb.comp hF
    have hmask := (hb.comp hA).comp hF
    have hbinSum := ((hb.comp hA).comp hA).comp hF
    have hsteps := ((hb.comp hA).comp hA).comp hA
    exact combine Bool.and
      (combine Bool.and
        (combine Bool.and
          (combine Bool.and
            (combine Bool.and (polyAll2 hBit hidx hg hmask) (polyMaskedSum ha hbinSum hmask))
            (polyFrameCountEq (polyConst (encodeNat α)) hsteps))
          (polyNatEq (((hsteps.comp hF).comp hF).comp hF) (polyConst (encodeNat 1))))
        (polyAll2 hPowLink hpw hsteps (polyAppend (hsteps.comp hA) (polyConst (delimit [])))))
      (polyAllF hMulOk hbinSum hsteps)
  -- `binIdxLinkRaw` on `delimit _ ++ delimit b ++ b'`.
  have hBinIdx : IsPolyTime fun s =>
      binIdxLinkRaw (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) :=
    polyIteB ((hA.comp hA).comp polyIsEmpty)
      (polyHead (polyConst [true]))
      (polyNatAdd ((hA.comp hF).comp hF) (polyConst (encodeNat 1)) ((hA.comp hA).comp hF))
  have hTrue : IsPolyTime fun s =>
      (fun _ _ _ : List Bool => true) (firstFrame s) (firstFrame (afterFrame s))
        (afterFrame (afterFrame s)) :=
    polyHead (polyConst [true])
  have ha := hX.comp hF
  have hK := (hX.comp hA).comp hF
  have hJ := (hX.comp hA).comp hA
  have hg := hW.comp hF
  have hbins := (hW.comp hA).comp hF
  have hpowers := ((hW.comp hA).comp hA).comp hF
  have htotal := ((hW.comp hA).comp hA).comp hA
  exact combine Bool.and
    (combine Bool.and
      (combine Bool.and
        (combine Bool.and
          (combine Bool.and
            (combine Bool.and
              (combine Bool.and
                (combine Bool.and
                  (combine Bool.and
                    (combine Bool.and
                      (combine Bool.and
                        (polyAllF (polyNotB (hA.comp polyIsEmpty)) (polyConst []) ha)
                        (polyNotB (hK.comp polyIsEmpty)))
                      (combine Bool.or (polyFrameLt hK ha) (polyFrameCountEq hK ha)))
                    (polyNotB (hJ.comp polyIsEmpty)))
                  (polyAll2 hTrue (polyConst []) ha hg))
                (polyAllF (polyNatLt hA hF) hK hg))
              (polyFrameCountEq hK hbins))
            ((hbins.comp hF).comp hF |>.comp polyIsEmpty))
          (polyAll2 hBinIdx (polyConst []) hbins
            (polyAppend (hbins.comp hA) (polyConst (delimit [])))))
        (polyAll2 hBinOk (polyPack ha hg) hbins hpowers))
      (polyListSum hpowers htotal))
    (polyNotB (polyNatLt hJ htotal))

private theorem polyVerify (α : ℕ) : IsPolyTime (verify α) := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hinst : PolyDecodable MinimumSumOfAlphaPowersInstance :=
    polyDecodable_prod (polyDecodable_list polyDecodable_nat)
      (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have hmul : PolyDecodable MulStep :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have hpow : PolyDecodable PowStep :=
    polyDecodable_prod (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
      (polyDecodable_list hmul)
  have hbin : PolyDecodable BinCert :=
    polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod (polyDecodable_list polyDecodable_bool)
        (polyDecodable_prod polyDecodable_nat (polyDecodable_list hpow)))
  have hcert : PolyDecodable Certificate :=
    polyDecodable_prod (polyDecodable_list polyDecodable_nat)
      (polyDecodable_prod (polyDecodable_list hbin)
        (polyDecodable_prod (polyDecodable_list polyDecodable_nat) polyDecodable_nat))
  have h := combine Bool.and (combine Bool.and (hinst _ hX) (hcert _ hW)) (polyCheckRaw α hX hW)
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode, verify]

/-! ### The certificate is short -/

/-- A list whose entries each encode to at most `U` bits encodes to at most `|xs| * (2 U + 1)`
bits. -/
private theorem length_bitEncode_list_le {β : Type} [BitstringEncoding β] (xs : List β) (U : ℕ)
    (h : ∀ x ∈ xs, (bitEncode x).length ≤ U) :
    (bitEncode xs).length ≤ xs.length * (2 * U + 1) := by
  induction xs with
  | nil =>
    simp only [List.length_nil, Nat.zero_mul]
    rfl
  | cons x xs ih =>
    have hx := h x (by simp)
    have hxs := ih fun y hy => h y (by simp [hy])
    change (delimit (bitEncode x) ++ bitEncode xs).length ≤ _
    simp only [List.length_append, length_delimit, List.length_cons, Nat.add_mul]
    omega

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

/-- Every entry of a decoded list of naturals has binary size at most `|x| + 1`. -/
private theorem nat_size_le_of_mem_decode {xs : List Bool} {as : List ℕ}
    (h : bitDecode (α := List ℕ) xs = some as) {e : ℕ} (he : e ∈ as) :
    e.size ≤ xs.length + 1 := by
  have hsum := sum_le_of_decode (fun a : ℕ => a.size - 1) (fun p a hp => by
    have hs : (decodeNat p).size ≤ p.length + 1 := by
      rw [← BinaryNatEncoding.length_encodeNat,
        ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
      exact Cslib.Complexity.FramedCNF.length_normalizeNat_le p
    rw [show decodeNat p = a from Option.some.inj hp] at hs
    omega) h
  have hle : e.size - 1 ≤ (as.map fun a => a.size - 1).sum :=
    List.le_sum_of_mem (List.mem_map_of_mem he)
  omega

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
    have hterm : ∀ idx : Fin a.length, a.get idx ≤ 2 ^ (L + 1) := fun idx => by
      have hsize : (a.get idx).size ≤ L + 1 :=
        (nat_size_le_of_mem_decode ha (List.get_mem a idx)).trans (by omega)
      exact (Nat.size_le.mp hsize).le
    have hsum_le :
        (Finset.univ : Finset (Fin a.length)).sum (fun idx => a.get idx) ≤
          a.length * 2 ^ (L + 1) := by
      calc (Finset.univ : Finset (Fin a.length)).sum (fun idx => a.get idx)
          ≤ (Finset.univ : Finset (Fin a.length)).sum (fun _ => 2 ^ (L + 1)) :=
            Finset.sum_le_sum fun idx _ => hterm idx
        _ = a.length * 2 ^ (L + 1) := by simp
    have ha_lt : a.length < 2 ^ L := hNL.trans_lt Nat.lt_two_pow_self
    calc s j ≤ a.length * 2 ^ (L + 1) := hle.trans hsum_le
      _ < 2 ^ L * 2 ^ (L + 1) := Nat.mul_lt_mul_of_pos_right ha_lt (Nat.two_pow_pos _)
      _ = 2 ^ B := by rw [← pow_add]; congr 1; omega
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
        change (delimit (encodeNat step.1) ++
          (delimit (encodeNat step.2.1) ++ encodeNat step.2.2)).length ≤ _
        simp only [List.length_append, length_delimit, BinaryNatEncoding.length_encodeNat]
        omega
      have htr_enc : (bitEncode (mulTraceFrom (s j) ((s j) ^ t) 0)).length ≤
          (B + 1) * (10 * M + 5) := by
        have h := length_bitEncode_list_le _ (5 * M + 2) htr_each
        rw [show 2 * (5 * M + 2) + 1 = 10 * M + 5 by omega] at h
        exact h.trans (Nat.mul_le_mul_right _ htr_len)
      have hpair : (bitEncode (((s j) ^ t, (s j) ^ (t + 1)) : ℕ × ℕ)).length ≤ 3 * M + 1 := by
        change (delimit (encodeNat ((s j) ^ t)) ++ encodeNat ((s j) ^ (t + 1))).length ≤ _
        simp only [List.length_append, length_delimit, BinaryNatEncoding.length_encodeNat]
        omega
      have hst_enc :
          (bitEncode (((s j) ^ t, (s j) ^ (t + 1)), mulTraceFrom (s j) ((s j) ^ t) 0)).length =
            2 * (bitEncode (((s j) ^ t, (s j) ^ (t + 1)) : ℕ × ℕ)).length + 1 +
              (bitEncode (mulTraceFrom (s j) ((s j) ^ t) 0)).length := by
        change (delimit _ ++ _).length = _
        simp [List.length_append, length_delimit]
      rw [hst_enc]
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
    have h1 := length_bitEncode_list_le (powStepsOf α (s j)) (90 * (A * X ^ 2)) hstep_each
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
      change (delimit (encodeNat (j : ℕ)) ++
        (delimit (bitEncode (g.map fun l => decide (l = (j : ℕ)))) ++
          (delimit (encodeNat (s j)) ++ bitEncode (powStepsOf α (s j))))).length ≤ _
      simp only [List.length_append, length_delimit, BinaryNatEncoding.length_encodeNat, hmask_len]
      omega
    have h1 := length_bitEncode_list_le bins (200 * (A ^ 2 * X ^ 2)) hbin_each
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
  have htotal_le : (encodeNat powers.sum).length ≤ 3 * (A * X) := by
    rw [BinaryNatEncoding.length_encodeNat]
    have hsum_lt : powers.sum < 2 ^ (L + M) := by
      have h1 : powers.sum ≤ K * 2 ^ M := by
        rw [List.sum_ofFn]
        calc ∑ j : Fin K, (s j) ^ α ≤ ∑ _j : Fin K, 2 ^ M :=
              Finset.sum_le_sum fun j _ => (hpow_lt j α le_rfl).le
          _ = K * 2 ^ M := by simp
      have hK_lt : K < 2 ^ L := hKL.trans_lt Nat.lt_two_pow_self
      calc powers.sum ≤ K * 2 ^ M := h1
        _ < 2 ^ L * 2 ^ M := Nat.mul_lt_mul_of_pos_right hK_lt (Nat.two_pow_pos M)
        _ = 2 ^ (L + M) := (pow_add 2 L M).symm
    have hsz : powers.sum.size ≤ L + M := Nat.size_le.mpr hsum_lt
    have hX_le_AX : X ≤ A * X := Nat.le_mul_of_pos_left X hA1
    omega
  change (delimit (bitEncode g) ++
    (delimit (bitEncode bins) ++
      (delimit (bitEncode powers) ++ encodeNat powers.sum))).length ≤ 900 * A ^ 2 * X ^ 3
  rw [mul_assoc 900]
  simp only [List.length_append, length_delimit]
  have hX23 : X ^ 2 ≤ A ^ 2 * X ^ 3 := by
    calc X ^ 2 = 1 * (X ^ 2 * 1) := by ring
      _ ≤ A ^ 2 * (X ^ 2 * X) := Nat.mul_le_mul hA2_1 (Nat.mul_le_mul_left _ hX1)
      _ = A ^ 2 * X ^ 3 := by ring
  have hAX23 : A * X ^ 2 ≤ A ^ 2 * X ^ 3 := by
    calc A * X ^ 2 = A * 1 * (X ^ 2 * 1) := by ring
      _ ≤ A * A * (X ^ 2 * X) := Nat.mul_le_mul (Nat.mul_le_mul_left A hA1)
          (Nat.mul_le_mul_left _ hX1)
      _ = A ^ 2 * X ^ 3 := by ring
  have hAX13 : A * X ≤ A ^ 2 * X ^ 3 := by
    calc A * X = A * (X * 1) := by ring
      _ ≤ A * (X * X) := Nat.mul_le_mul_left A (Nat.mul_le_mul_left X hX1)
      _ = A * X ^ 2 := by ring
      _ ≤ A ^ 2 * X ^ 3 := hAX23
  have h13 : 1 ≤ A ^ 2 * X ^ 3 := hX2_1.trans hX23
  omega

/-! ### Membership in NP -/

/-- **MINIMUM SUM OF `α`-TH POWERS belongs to NP for every fixed integer `α ≥ 2`.** A yes-instance
has a polynomially bounded certificate checkable in polynomial time. -/
public theorem minimumSumOfAlphaPowers_mem_NP (α : ℕ) (hα : 2 ≤ α) :
    minimumSumOfAlphaPowersDec α ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C (900 * (α + 1) ^ 2) * (Polynomial.X + 1) ^ 3, verify α, polyVerify α,
    fun x => ?_⟩
  cases hx : bitDecode (α := MinimumSumOfAlphaPowersInstance) x with
  | none =>
    simp [minimumSumOfAlphaPowersDec, hx, verify_of_decode_none_left α hx]
  | some i =>
    simp only [minimumSumOfAlphaPowersDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, f, hfeas⟩
      refine ⟨bitEncode (certificateOf α i.1 i.2.1 f), ?_, ?_⟩
      · simpa using length_certificateOf_le hx hw f
      · rw [verify_of_decode hx (bitDecode_bitEncode _)]
        exact check_complete hα hw hfeas
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify_of_decode_none_right α hw] at hv
      | some c =>
        rw [verify_of_decode hx hw] at hv
        exact check_sound hv

end MetaMathlibExt.Complexity.NPComplete.MinimumSumOfAlphaPowers
