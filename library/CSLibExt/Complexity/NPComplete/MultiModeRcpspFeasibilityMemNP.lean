/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MultiModeRcpspFeasibilityDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import MathlibExt.Computability.TuringMachine.Iteration
import MathlibExt.Computability.TuringMachine.Recursive.OfTM2

/-!
# MULTI-MODE RCPSP FEASIBILITY (NONRENEWABLE RESOURCES) belongs to NP

A certificate has one row per activity `j`: a mode `μ_j` of the activity and, for each resource
`k`, the pair `(p_{jk}, s_{jk})` of the totals that the activities before `j`, and those up to
`j`, consume of resource `k` in their chosen modes. The check `check i T` asks that the instance
is well formed, that there is one row per activity, that `μ_j` is a mode of activity `j` whose
consumptions `r_{jk}` satisfy `p_{jk} + r_{jk} = s_{jk}`, and that neighbouring rows fit
together: `p_{0k} = 0`, `s_{jk} = p_{(j+1)k}`, and `s_{(J-1)k} ≤ R_k` for the availability `R_k`
of resource `k`. In the certificate of a mode assignment that keeps every resource within its
availability, every number is a mode index or a total at most an availability, so the certificate
has at most `25 (|x| + 1)³` bits on an encoding `x` of the instance.

The check is read on the raw instance and certificate with the polynomial-time loops over frames
of `Cslib.Complexity.PolynomialEncoding.FrameLoop`. Neighbouring rows are compared by the
lockstep loop over the certificate with an empty frame put before it and the certificate with an
empty frame put after it. The sums `p + r = s` are checked by a bounded iteration that reads the
three binary numbers one bit at a time, keeping the carry.

## Main statements

* `multiModeRcpspFeasibility_mem_NP`: MULTI-MODE RCPSP FEASIBILITY (NONRENEWABLE RESOURCES)
  belongs to NP.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MultiModeRcpspFeasibility

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.TM2Recursive (bitsVal bitsVal_encodeNat)

/-! ### Checking a binary sum -/

-- Glue: a polynomial-time check that `a + b = c` for three numbers given in binary, adapted from
-- the private comparison of two binary numbers in the module
-- `CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop`: `stepAdd`, `add_bit`,
-- `stepAdd_iterate`, `length_stepAdd`, `polyStepAdd`, `addRun`, `polyAddRun` and `addRun_eq`
-- follow its `stepC`, `cmp_bit`, `stepC_iterate`, `length_stepC`, `polyStepC`, `compare`,
-- `polyCompare` and `compare_eq`, with a third number and a carry, and `polyNatAddEq` packs the
-- check as its `polyNatEq` does. `bitsVal_eq`, `polyBit` and `bitsVal_normalizeNat` are copies of
-- its private lemmas of those names. Sibling membership proofs that check sums of numbers given in
-- binary need the same glue; it is kept private here so that maintainers can fold the copies into
-- one shared lemma later.

private theorem bitsVal_eq (a : List Bool) :
    bitsVal a = (a.headD false).toNat + 2 * bitsVal a.tail := by
  cases a with
  | nil => rfl
  | cons b l => cases b <;> simp [bitsVal]; omega

-- One step on the addition state `delimit a ++ delimit b ++ delimit c ++ [cr, ok]`: the bits of
-- `a`, `b` and `c` still to read, least significant first, the carry, and whether the bits of
-- `c` read so far are those of `a + b`. The carry out of two bits and a carry is
-- `Bool.atLeastTwo`.
private def stepAdd (s : List Bool) : List Bool :=
  let a := firstFrame s
  let b := firstFrame (afterFrame s)
  let c := firstFrame (afterFrame (afterFrame s))
  let v := afterFrame (afterFrame (afterFrame s))
  delimit a.tail ++ (delimit b.tail ++ (delimit c.tail ++
    [Bool.atLeastTwo (a.headD false) (b.headD false) (v.headD false),
      v.tail.headD false &&
        (c.headD false == (a.headD false ^^ b.headD false ^^ v.headD false))]))

private theorem add_bit (x y z c : Bool) (A B C : ℕ) :
    ((z == (x ^^ y ^^ c)) && decide (A + B + (Bool.atLeastTwo x y c).toNat = C)) =
      decide (x.toNat + 2 * A + (y.toNat + 2 * B) + c.toNat = z.toNat + 2 * C) := by
  cases x <;> cases y <;> cases z <;> cases c <;> simp <;> omega

private theorem stepAdd_iterate : ∀ (k : ℕ) (a b c : List Bool) (cr ok : Bool),
    a.length ≤ k → b.length ≤ k → c.length ≤ k →
      ∃ cr' ok', stepAdd^[k] (delimit a ++ (delimit b ++ (delimit c ++ [cr, ok]))) =
          delimit [] ++ (delimit [] ++ (delimit [] ++ [cr', ok'])) ∧
        (ok' && !cr') = (ok && decide (bitsVal a + bitsVal b + cr.toNat = bitsVal c)) := by
  intro k
  induction k with
  | zero =>
    intro a b c cr ok ha hb hc
    rw [List.eq_nil_of_length_eq_zero (by omega : a.length = 0),
      List.eq_nil_of_length_eq_zero (by omega : b.length = 0),
      List.eq_nil_of_length_eq_zero (by omega : c.length = 0)]
    refine ⟨cr, ok, rfl, ?_⟩
    cases cr <;> simp [bitsVal]
  | succ k ih =>
    intro a b c cr ok ha hb hc
    rw [Function.iterate_succ_apply]
    have hs : stepAdd (delimit a ++ (delimit b ++ (delimit c ++ [cr, ok]))) =
        delimit a.tail ++ (delimit b.tail ++ (delimit c.tail ++
          [Bool.atLeastTwo (a.headD false) (b.headD false) cr,
            ok && (c.headD false == (a.headD false ^^ b.headD false ^^ cr))])) := by
      simp [stepAdd]
    rw [hs]
    obtain ⟨cr', ok', he, hv⟩ := ih a.tail b.tail c.tail _ _ (by simp; omega) (by simp; omega)
      (by simp; omega)
    refine ⟨cr', ok', he, ?_⟩
    rw [hv, Bool.and_assoc, add_bit, bitsVal_eq a, bitsVal_eq b, bitsVal_eq c]

private theorem length_stepAdd (s : List Bool) : (stepAdd s).length ≤ s.length + 5 := by
  have h₁ := length_frames s
  have h₂ := length_frames (afterFrame s)
  have h₃ := length_frames (afterFrame (afterFrame s))
  simp only [stepAdd, List.length_append, length_delimit, List.length_tail, List.length_cons,
    List.length_nil]
  omega

private theorem polyBit {g : List Bool → Bool} (hg : IsPolyTime g) :
    IsPolyTime (fun x => [g x]) :=
  hg.comp isPolyTime_singleton

private theorem polyStepAdd : IsPolyTime stepAdd := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have ha := polyHead hF
  have hb := polyHead (hA.comp hF)
  have hc := polyHead ((hA.comp hA).comp hF)
  have hv := polyHead ((hA.comp hA).comp hA)
  have hw := polyHead (((hA.comp hA).comp hA).comp polyTail)
  have hcarry : IsPolyTime fun s => Bool.atLeastTwo ((firstFrame s).headD false)
      ((firstFrame (afterFrame s)).headD false)
      ((afterFrame (afterFrame (afterFrame s))).headD false) :=
    combine Bool.or (combine Bool.or (combine Bool.and ha hb) (combine Bool.and ha hv))
      (combine Bool.and hb hv)
  have hsum := combine (fun x y => x == y) hc (combine xor (combine xor ha hb) hv)
  exact polyPack (hF.comp polyTail) (polyPack ((hA.comp hF).comp polyTail)
    (polyPack (((hA.comp hA).comp hF).comp polyTail)
      (polyAppend (polyBit hcarry) (polyBit (combine Bool.and hw hsum)))))

-- The addition check of `normalizeNat a`, `normalizeNat b` and `normalizeNat c` on
-- `delimit a ++ delimit b ++ c`, leaving the final carry and flag.
private def addRun (s : List Bool) : List Bool :=
  let t := delimit (Cslib.Complexity.FramedCNF.normalizeNat (firstFrame s)) ++
    (delimit (Cslib.Complexity.FramedCNF.normalizeNat (firstFrame (afterFrame s))) ++
      (delimit (Cslib.Complexity.FramedCNF.normalizeNat (afterFrame (afterFrame s))) ++
        [false, true]))
  afterFrame (afterFrame (afterFrame (stepAdd^[(bitEncode t).length + 1] t)))

private theorem polyAddRun : IsPolyTime addRun := by
  have hN := Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat
  have hinit := polyPack (polyFirstFrame.comp hN)
    (polyPack ((polyAfterFrame.comp polyFirstFrame).comp hN)
      (polyPack ((polyAfterFrame.comp polyAfterFrame).comp hN) (polyConst [false, true])))
  have hiter := IsPolyTime.iterate polyStepAdd 15 (fun t => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := length_stepAdd t
    omega)
  exact (hinit.comp hiter).comp ((polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame)

private theorem bitsVal_normalizeNat (p : List Bool) :
    bitsVal (Cslib.Complexity.FramedCNF.normalizeNat p) = decodeNat p := by
  rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode, bitsVal_encodeNat]

private theorem addRun_eq (s : List Bool) :
    ((addRun s).tail.headD false && !(addRun s).headD false) =
      decide (decodeNat (firstFrame s) + decodeNat (firstFrame (afterFrame s)) =
        decodeNat (afterFrame (afterFrame s))) := by
  simp only [addRun]
  set a := Cslib.Complexity.FramedCNF.normalizeNat (firstFrame s)
  set b := Cslib.Complexity.FramedCNF.normalizeNat (firstFrame (afterFrame s))
  set c := Cslib.Complexity.FramedCNF.normalizeNat (afterFrame (afterFrame s))
  have hl : (bitEncode (delimit a ++ (delimit b ++ (delimit c ++ [false, true])))).length =
      3 * (2 * a.length + 1 + (2 * b.length + 1 + (2 * c.length + 1 + 2))) := by
    rw [length_bitEncode_bits]
    simp only [List.length_append, length_delimit, List.length_cons, List.length_nil]
  obtain ⟨cr', ok', he, hv⟩ := stepAdd_iterate
    ((bitEncode (delimit a ++ (delimit b ++ (delimit c ++ [false, true])))).length + 1)
    a b c false true (by omega) (by omega) (by omega)
  rw [he]
  simp only [afterFrame_delimit, List.tail_cons, List.headD_cons]
  rw [hv]
  simp [a, b, c, bitsVal_normalizeNat]

-- The test `val a + val b = val c` on payloads given by polynomial-time maps is
-- polynomial-time, where `val` is the value that `Computability.decodeNat` gives a payload.
private theorem polyNatAddEq {a b c : List Bool → List Bool} (ha : IsPolyTime a)
    (hb : IsPolyTime b) (hc : IsPolyTime c) :
    IsPolyTime fun s => decide (decodeNat (a s) + decodeNat (b s) = decodeNat (c s)) := by
  have h := combine Bool.and (polyHead (polyAddRun.comp polyTail))
    (polyNotB (polyHead polyAddRun))
  have h' : IsPolyTime fun s => decide (decodeNat (firstFrame s) +
      decodeNat (firstFrame (afterFrame s)) = decodeNat (afterFrame (afterFrame s))) := by
    convert h using 2 with s
    simp only [Function.comp_apply]
    rw [addRun_eq]
  have := (polyPack ha (polyPack hb hc)).comp h'
  simpa [Function.comp_def] using this

/-! ### Lists of pairs of neighbours -/

private theorem all_zip_of_getElem {α β : Type} {l₁ : List α} {l₂ : List β}
    {f : α × β → Bool}
    (h : ∀ k (h₁ : k < l₁.length) (h₂ : k < l₂.length), f (l₁[k], l₂[k]) = true) :
    (l₁.zip l₂).all f = true := by
  rw [List.all_eq_true]
  intro t ht
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ht
  rw [List.getElem_zip]
  exact h k _ _

private theorem getElem_of_all_zip {α β : Type} {l₁ : List α} {l₂ : List β}
    {f : α × β → Bool} (h : (l₁.zip l₂).all f = true) (k : ℕ) (h₁ : k < l₁.length)
    (h₂ : k < l₂.length) : f (l₁[k], l₂[k]) = true := by
  rw [List.all_eq_true] at h
  have hk : k < (l₁.zip l₂).length := by simp; omega
  have := h _ (List.getElem_mem hk)
  rwa [List.getElem_zip] at this

-- The pairs `(o, l₀), (l₀, l₁), …, (l_{n-1}, d)` of a list `l = [l₀, …, l_{n-1}]` between the
-- boundaries `o` and `d`.
private theorem all_zip_shift {β : Type} (g : β → β → Bool) (d : β) :
    ∀ (o : β) (l : List β), ((o :: l).zip (l ++ [d])).all (fun q => g q.1 q.2) = true ↔
      g o (l.getD 0 d) = true ∧ ∀ n (hn : n < l.length), g l[n] (l.getD (n + 1) d) = true
  | o, [] => by simp
  | o, a :: l => by
    rw [List.cons_append, List.zip_cons_cons, List.all_cons, Bool.and_eq_true,
      all_zip_shift g d a l]
    constructor
    · rintro ⟨h0, h1, h2⟩
      refine ⟨by simpa using h0, fun n hn => ?_⟩
      cases n with
      | zero => simpa using h1
      | succ n => simpa using h2 n (by simp at hn; omega)
    · rintro ⟨h0, h⟩
      refine ⟨by simpa using h0, ?_, fun n hn => ?_⟩
      · have := h 0 (by simp)
        simp only [List.getElem_cons_zero] at this
        simpa using this
      · have := h (n + 1) (by simp; omega)
        simp only [List.getElem_cons_succ] at this
        simpa using this

private theorem getD_map_some {α : Type} :
    ∀ (l : List α) (n : ℕ), (l.map some).getD n none = l[n]?
  | [], n => by simp
  | a :: l, 0 => by simp
  | a :: l, n + 1 => by simpa using getD_map_some l n

/-! ### The check on decoded instances -/

/-- A certificate row: a mode `μ` and, for each resource, the pair `(p, s)` of the totals before
and after the activity. -/
private abbrev Row := ℕ × List (ℕ × ℕ)

/-- The certificate: one row per activity. -/
private abbrev Certificate := List Row

-- An activity has a mode, and each of its modes lists `K` consumptions.
private def actOk (K : ℕ) (act : List (List ℕ)) : Bool :=
  decide (0 < act.length) && act.all fun m => decide (m.length = K)

-- Well-formedness of an instance.
private def instOk (i : MultiModeRcpspFeasibilityInstance) : Bool :=
  decide (1 < i.1) && decide (i.2.2.length = i.1) && i.2.1.all (actOk i.1)

private theorem instOk_iff (i : MultiModeRcpspFeasibilityInstance) :
    instOk i = true ↔ WellFormed i := by
  obtain ⟨K, acts, caps⟩ := i
  simp only [instOk, actOk, WellFormed, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.length_pos_iff, ne_eq]
  exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩

-- The row of an activity `act`: its mode `μ` is a mode of `act`, and the totals grow by the
-- consumptions `r_k` of that mode, `p_k + r_k = s_k`.
private def rowOk (act : List (List ℕ)) (row : Row) : Bool :=
  decide (row.1 < act.length) &&
    (decide ((act.getD row.1 []).length = row.2.length) &&
      ((act.getD row.1 []).zip row.2).all fun q => decide (q.2.1 + q.1 = q.2.2))

-- Neighbouring rows, `none` standing for the boundary: the first row starts from zero totals,
-- each row starts from the totals the previous row ends with, and the totals of the last row
-- are within the availabilities `caps`.
private def link (caps : List ℕ) : Option Row → Option Row → Bool
  | none, none => true
  | none, some r => r.2.all fun q => decide (q.1 = 0)
  | some r, none =>
    decide (r.2.length = caps.length) && (r.2.zip caps).all fun q => decide (q.1.2 ≤ q.2)
  | some r, some r' =>
    decide (r.2.length = r'.2.length) && (r.2.zip r'.2).all fun q => decide (q.1.2 = q.2.1)

/-- The check of a certificate against a decoded instance. -/
private def check (i : MultiModeRcpspFeasibilityInstance) (rows : Certificate) : Bool :=
  instOk i &&
    (decide (i.2.1.length = rows.length) && (i.2.1.zip rows).all fun q => rowOk q.1 q.2) &&
    ((none :: rows.map some).zip (rows.map some ++ [none])).all fun q => link i.2.2 q.1 q.2

/-- **Soundness.** A passing certificate gives a well-formed, feasible instance. -/
private theorem check_sound {i : MultiModeRcpspFeasibilityInstance} {rows : Certificate}
    (h : check i rows = true) : WellFormed i ∧ MultiModeRcpspFeasibilityFeasible i := by
  obtain ⟨K, acts, caps⟩ := i
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hinst, hlen, hrows⟩, hlinks⟩ := h
  have hwf := (instOk_iff _).1 hinst
  refine ⟨hwf, ?_⟩
  obtain ⟨-, hcaps, hacts⟩ := hwf
  dsimp only at hlen hrows hlinks hacts hcaps ⊢
  rw [all_zip_shift (link caps) none none (rows.map some)] at hlinks
  obtain ⟨hfirst, hnext⟩ := hlinks
  -- The mode, the chosen consumptions and the totals of row `n`, at resource `k`.
  let μ : ℕ → ℕ := fun n => (rows.getD n (0, [])).1
  let r : ℕ → ℕ → ℕ := fun n k => ((acts.getD n []).getD (μ n) []).getD k 0
  let p : ℕ → ℕ → ℕ := fun n k => ((rows.getD n (0, [])).2.getD k (0, 0)).1
  let s : ℕ → ℕ → ℕ := fun n k => ((rows.getD n (0, [])).2.getD k (0, 0)).2
  -- The facts of each row.
  have hrow : ∀ n (hn : n < rows.length), μ n < (acts.getD n []).length ∧
      (rows.getD n (0, [])).2.length = K ∧ ∀ k < K, p n k + r n k = s n k := by
    intro n hn
    have h := getElem_of_all_zip hrows n (by omega) hn
    simp only [rowOk, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hμ, hl, hz⟩ := h
    have hga : acts.getD n [] = acts[n] := List.getD_eq_getElem _ _ (by omega)
    have hgr : rows.getD n (0, []) = rows[n] := List.getD_eq_getElem _ _ hn
    have hm : (acts[n].getD rows[n].1 []).length = K := by
      rw [List.getD_eq_getElem _ _ hμ]
      exact (hacts _ (List.getElem_mem _)).2 _ (List.getElem_mem _)
    refine ⟨by simp only [μ]; rw [hga, hgr]; exact hμ, by rw [hgr, ← hl, hm], fun k hk => ?_⟩
    have hq := getElem_of_all_zip hz k (by omega) (by omega)
    simp only [decide_eq_true_eq] at hq
    simp only [p, r, s, μ, hga, hgr]
    rw [List.getD_eq_getElem _ _ (by omega : k < rows[n].2.length),
      List.getD_eq_getElem _ _ (by omega : k < (acts[n].getD rows[n].1 []).length)]
    exact hq
  -- The first row starts from zero totals.
  have hp0 : 0 < rows.length → ∀ k < K, p 0 k = 0 := by
    intro hJ k hk
    obtain ⟨-, hl0, -⟩ := hrow 0 hJ
    rw [getD_map_some, List.getElem?_eq_getElem hJ] at hfirst
    simp only [link, List.all_eq_true, decide_eq_true_eq] at hfirst
    have hgr : rows.getD 0 (0, []) = rows[0] := List.getD_eq_getElem _ _ hJ
    rw [hgr] at hl0
    simp only [p, hgr]
    rw [List.getD_eq_getElem _ _ (by omega : k < rows[0].2.length)]
    exact hfirst _ (List.getElem_mem _)
  -- Each row starts from the totals the previous row ends with.
  have hchain : ∀ n, n + 1 < rows.length → ∀ k < K, s n k = p (n + 1) k := by
    intro n hn k hk
    have h := hnext n (by simp; omega)
    rw [List.getElem_map, getD_map_some, List.getElem?_eq_getElem hn] at h
    simp only [link, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hl, hz⟩ := h
    obtain ⟨-, hl1, -⟩ := hrow n (by omega)
    have hgr : rows.getD n (0, []) = rows[n] := List.getD_eq_getElem _ _ (by omega)
    have hgr' : rows.getD (n + 1) (0, []) = rows[n + 1] := List.getD_eq_getElem _ _ hn
    rw [hgr] at hl1
    have hq := getElem_of_all_zip hz k (by omega) (by omega)
    simp only [decide_eq_true_eq] at hq
    simp only [s, p, hgr, hgr']
    rw [List.getD_eq_getElem _ _ (by omega : k < rows[n].2.length),
      List.getD_eq_getElem _ _ (by omega : k < rows[n + 1].2.length)]
    exact hq
  -- The totals of the last row are within the availabilities.
  have hlast : 0 < rows.length → ∀ k < K, s (rows.length - 1) k ≤ caps.getD k 0 := by
    intro hJ k hk
    have h := hnext (rows.length - 1) (by simp; omega)
    rw [List.getElem_map, getD_map_some, List.getElem?_eq_none (by omega)] at h
    simp only [link, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hl, hz⟩ := h
    have hgr : rows.getD (rows.length - 1) (0, []) = rows[rows.length - 1] :=
      List.getD_eq_getElem _ _ (by omega)
    have hq := getElem_of_all_zip hz k (by omega) (by omega)
    simp only [decide_eq_true_eq] at hq
    simp only [s, hgr]
    rw [List.getD_eq_getElem _ _ (by omega : k < rows[rows.length - 1].2.length),
      List.getD_eq_getElem _ _ (by omega : k < caps.length)]
    exact hq
  refine ⟨fun j => μ j, fun j => ?_, fun k hk => ?_⟩
  · have hj : (j : ℕ) < rows.length := by have := j.isLt; dsimp only at this; omega
    have := (hrow j hj).1
    rwa [List.getD_eq_getElem _ _ j.isLt, ← List.get_eq_getElem] at this
  · have hsum : (∑ j : Fin acts.length, ((acts.get j).getD (μ j) []).getD k 0) =
        ∑ n ∈ Finset.range acts.length, r n k := by
      rw [← Fin.sum_univ_eq_sum_range (fun n => r n k)]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [r]
      rw [List.getD_eq_getElem _ _ j.isLt, List.get_eq_getElem]
    -- The totals before row `n` are the sum of the chosen consumptions of the rows before it.
    have htel : ∀ n < rows.length, ∑ t ∈ Finset.range n, r t k = p n k := by
      intro n hn
      induction n with
      | zero => simp [hp0 hn k hk]
      | succ n ih =>
        rw [Finset.sum_range_succ, ih (by omega), (hrow n (by omega)).2.2 k hk,
          hchain n hn k hk]
    rw [hsum, hlen]
    rcases Nat.eq_zero_or_pos rows.length with h0 | hJ
    · simp [h0]
    · obtain ⟨J', hJ'⟩ : ∃ J', rows.length = J' + 1 := ⟨rows.length - 1, by omega⟩
      have := hlast hJ k hk
      rw [hJ', Nat.add_sub_cancel] at this
      rw [hJ', Finset.sum_range_succ, htel J' (by omega), (hrow J' (by omega)).2.2 k hk]
      exact this

/-- The totals consumed by the activities before `n`, at resource `k`, under the modes `μ`. -/
private def total (i : MultiModeRcpspFeasibilityInstance) (μ : ℕ → ℕ) (n k : ℕ) : ℕ :=
  ∑ t ∈ Finset.range n, ((i.2.1.getD t []).getD (μ t) []).getD k 0

/-- The certificate of a mode assignment `μ`: row `j` is `μ j` with the totals before and after
activity `j`. -/
private def certificateOf (i : MultiModeRcpspFeasibilityInstance) (μ : ℕ → ℕ) : Certificate :=
  (List.range i.2.1.length).map fun j =>
    (μ j, (List.range i.1).map fun k => (total i μ j k, total i μ (j + 1) k))

/-- **Completeness.** A well-formed instance with a mode assignment `μ` whose totals are within
the availabilities passes the certificate of `μ`. -/
private theorem check_complete {i : MultiModeRcpspFeasibilityInstance} (hw : WellFormed i)
    {μ : ℕ → ℕ} (hμ : ∀ j < i.2.1.length, μ j < (i.2.1.getD j []).length)
    (hcap : ∀ k < i.1, total i μ i.2.1.length k ≤ i.2.2.getD k 0) :
    check i (certificateOf i μ) = true := by
  obtain ⟨K, acts, caps⟩ := i
  have hinst := (instOk_iff _).2 hw
  obtain ⟨-, hcaps, hacts⟩ := hw
  dsimp only at hμ hcap hcaps hacts
  have hlen : (certificateOf (K, acts, caps) μ).length = acts.length := by simp [certificateOf]
  have hrow : ∀ j (hj : j < (certificateOf (K, acts, caps) μ).length),
      (certificateOf (K, acts, caps) μ)[j] = (μ j, (List.range K).map fun k =>
        (total (K, acts, caps) μ j k, total (K, acts, caps) μ (j + 1) k)) := by
    intro j hj
    simp [certificateOf]
  simp only [check, hinst, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨hlen.symm, all_zip_of_getElem fun j h₁ h₂ => ?_⟩, ?_⟩
  · have hj := hμ j h₁
    rw [List.getD_eq_getElem _ _ h₁] at hj
    have hmode : (acts[j].getD (μ j) []).length = K := by
      rw [List.getD_eq_getElem _ _ hj]
      exact (hacts _ (List.getElem_mem _)).2 _ (List.getElem_mem _)
    rw [hrow j h₂]
    simp only [rowOk, Bool.and_eq_true, decide_eq_true_eq, List.length_map, List.length_range]
    refine ⟨hj, hmode, all_zip_of_getElem fun k h₁' h₂' => ?_⟩
    simp only [List.getElem_map, List.getElem_range, decide_eq_true_eq]
    simp only [total, Finset.sum_range_succ]
    rw [List.getD_eq_getElem _ _ h₁, List.getD_eq_getElem _ _ h₁']
  · rw [all_zip_shift (link caps) none none ((certificateOf (K, acts, caps) μ).map some)]
    refine ⟨?_, fun n hn => ?_⟩
    · rw [getD_map_some]
      rcases Nat.eq_zero_or_pos acts.length with h0 | hJ
      · rw [List.getElem?_eq_none (by omega)]
        rfl
      · rw [List.getElem?_eq_getElem (by omega), hrow 0 (by omega)]
        simp only [link, List.all_eq_true, decide_eq_true_eq, List.mem_map, List.mem_range]
        rintro q ⟨k, -, rfl⟩
        simp [total]
    · simp only [List.length_map] at hn
      rw [List.getElem_map, getD_map_some, hrow n hn]
      rcases Nat.lt_or_ge (n + 1) (certificateOf (K, acts, caps) μ).length with hn1 | hn1
      · rw [List.getElem?_eq_getElem hn1, hrow (n + 1) hn1]
        simp only [link, Bool.and_eq_true, decide_eq_true_eq, List.length_map,
          List.length_range, true_and]
        exact all_zip_of_getElem fun k h₁ h₂ => by simp
      · rw [List.getElem?_eq_none hn1]
        simp only [link, Bool.and_eq_true, decide_eq_true_eq, List.length_map,
          List.length_range]
        refine ⟨hcaps.symm, all_zip_of_getElem fun k h₁ h₂ => ?_⟩
        simp only [List.length_map, List.length_range] at h₁
        have hn' : n + 1 = acts.length := by omega
        simp only [List.getElem_map, List.getElem_range, decide_eq_true_eq, hn']
        have := hcap k h₁
        rwa [List.getD_eq_getElem _ _ h₂] at this

/-! ### The check on raw bit strings -/

-- `p + r = s` for a consumption `r` and a pair of totals `q = delimit p ++ s`.
private def sumOkRaw (_ r q : List Bool) : Bool :=
  decide (decodeNat (firstFrame q) + decodeNat r = decodeNat (afterFrame q))

-- A row `delimit μ ++ L` read against its activity `act`.
private def rowOkRaw (_ act row : List Bool) : Bool :=
  frameLt (firstFrame row) act &&
    all2 sumOkRaw [] (frameAt (firstFrame row) act) (afterFrame row)

-- A zero total before the first row.
private def zeroRaw (_ q : List Bool) : Bool := (firstFrame q).isEmpty

-- The total after the last row within the availability `c`.
private def capRaw (_ q c : List Bool) : Bool :=
  !decide (decodeNat c < decodeNat (afterFrame q))

-- The total after a row equal to the total before the next row.
private def chainRaw (_ q q' : List Bool) : Bool :=
  decide (decodeNat (afterFrame q) = decodeNat (firstFrame q'))

-- Neighbouring raw rows, the empty frame standing for the boundary.
private def linkRaw (caps prev cur : List Bool) : Bool :=
  if prev.isEmpty then cur.isEmpty || allF zeroRaw [] (afterFrame cur)
  else if cur.isEmpty then all2 capRaw [] (afterFrame prev) caps
  else all2 chainRaw [] (afterFrame prev) (afterFrame cur)

-- An activity `act`, read with the number `K` of resources.
private def actOkRaw (K act : List Bool) : Bool :=
  frameLt [] act && allF (fun K m => frameCountEq K m) K act

/-- The check on a raw instance `x` and a raw certificate `w`. -/
private def checkRaw (x w : List Bool) : Bool :=
  (decide (decodeNat [true] < decodeNat (firstFrame x)) &&
      frameCountEq (firstFrame x) (afterFrame (afterFrame x)) &&
      allF actOkRaw (firstFrame x) (firstFrame (afterFrame x))) &&
    all2 rowOkRaw [] (firstFrame (afterFrame x)) w &&
    all2 linkRaw (afterFrame (afterFrame x)) (delimit [] ++ w) (w ++ delimit [])

-- Follows the private `verify` of the module
-- `CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`.
/-- **The verifier.** The instance and the certificate decode, and the check passes. -/
private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := MultiModeRcpspFeasibilityInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && checkRaw q.1 q.2

/-! ### The raw check reads the decoded instance -/

-- A copy of the private `decodeNat_eq_of_decode` of the module
-- `CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`.
private theorem decodeNat_eq_of_decode {p : List Bool} {n : ℕ}
    (h : bitDecode (α := ℕ) p = some n) : decodeNat p = n :=
  Option.some.inj h

private theorem isEmpty_eq_decide (p : List Bool) : p.isEmpty = decide (decodeNat p = 0) := by
  cases p with
  | nil => rfl
  | cons b p => simp [decodeNat_eq_zero_iff]

-- A copy of the private `blocks_of_decode` of the module
-- `CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop`.
private theorem blocks_of_decode {α : Type} [BitstringEncoding α] {x : List Bool}
    {as : List α} (h : bitDecode (α := List α) x = some as) :
    ∃ bs, undelimitBlocks x = some bs ∧
      List.Forall₂ (fun b a => bitDecode (α := α) b = some a) bs as := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some as at h
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨bs, hb, List.mapM_eq_some_iff_forall₂.mp hm⟩

-- The frames of a list with an empty frame put before it, and after it.
private theorem undelimitBlocks_shift {w : List Bool} {bs : List (List Bool)}
    (h : undelimitBlocks w = some bs) :
    undelimitBlocks (delimit [] ++ w) = some ([] :: bs) ∧
      undelimitBlocks (w ++ delimit []) = some (bs ++ [[]]) := by
  refine ⟨by rw [Cslib.Complexity.PolynomialEncoding.blocks_delimit, h]; rfl, ?_⟩
  have hw := Cslib.Complexity.PolynomialEncoding.blocks_decode_sound h
  subst hw
  have := undelimitBlocks_flatten_delimit (bs ++ [[]])
  rwa [List.map_append, List.flatten_append, List.map_singleton, List.flatten_singleton] at this

private theorem sumOkRaw_eq (r q : List Bool) {v : ℕ} {t : ℕ × ℕ}
    (hr : bitDecode (α := ℕ) r = some v) (hq : bitDecode q = some t) :
    sumOkRaw [] r q = decide (t.1 + v = t.2) := by
  obtain ⟨t₁, t₂⟩ := t
  obtain ⟨hq₁, hq₂⟩ := decode_pair_fields hq
  simp only [sumOkRaw, decodeNat_eq_of_decode hq₁, decodeNat_eq_of_decode hq₂,
    decodeNat_eq_of_decode hr]

private theorem rowOkRaw_eq (act row : List Bool) {a : List (List ℕ)} {r : Row}
    (ha : bitDecode act = some a) (hr : bitDecode row = some r) :
    rowOkRaw [] act row = rowOk a r := by
  obtain ⟨μ, L⟩ := r
  obtain ⟨hμ, hL⟩ := decode_pair_fields hr
  have eμ := decodeNat_eq_of_decode hμ
  simp only [rowOkRaw, rowOk, frameLt_decode ha, eμ]
  by_cases hlt : μ < a.length
  · have hm : bitDecode (frameAt (firstFrame row) act) = some a[μ] := by
      have := frameAt_decode ha (j := firstFrame row) (by omega)
      simpa [eμ] using this
    rw [all2_decode hm hL (fun x y v t hx hy => sumOkRaw_eq x y hx hy),
      List.getD_eq_getElem _ _ hlt]
  · simp [hlt]

private theorem actOkRaw_eq (K act : List Bool) {a : List (List ℕ)}
    (ha : bitDecode act = some a) : actOkRaw K act = actOk (decodeNat K) a := by
  simp only [actOkRaw, actOk, frameLt_decode ha]
  rw [allF_decode ha (fun m v hm => frameCountEq_decode hm K)]
  rfl

private theorem ne_nil_of_decode_row {b : List Bool} {r : Row} (h : bitDecode b = some r) :
    b ≠ [] := by
  rintro rfl
  have : bitDecode (α := Row) ([] : List Bool) = none := rfl
  rw [this] at h
  cases h

-- A raw row and a decoded optional row: the boundary `[]` and `none`, or a row and its
-- decoding.
private def RowRel (b : List Bool) (o : Option Row) : Prop :=
  (b = [] ∧ o = none) ∨ ∃ r, bitDecode b = some r ∧ o = some r

private theorem linkRaw_eq {C : List Bool} {caps : List ℕ} (hC : bitDecode C = some caps)
    {b b' : List Bool} {o o' : Option Row} (h : RowRel b o) (h' : RowRel b' o') :
    linkRaw C b b' = link caps o o' := by
  rcases h with ⟨rfl, rfl⟩ | ⟨r, hr, rfl⟩ <;> rcases h' with ⟨rfl, rfl⟩ | ⟨r', hr', rfl⟩
  · rfl
  · obtain ⟨μ', L'⟩ := r'
    obtain ⟨-, hL'⟩ := decode_pair_fields hr'
    simp only [linkRaw, List.isEmpty_nil, ↓reduceIte, link,
      List.isEmpty_eq_false_iff.2 (ne_nil_of_decode_row hr'), Bool.false_or]
    refine allF_decode hL' fun q t hq => ?_
    obtain ⟨t₁, t₂⟩ := t
    obtain ⟨hq₁, -⟩ := decode_pair_fields hq
    simp only [zeroRaw, isEmpty_eq_decide, decodeNat_eq_of_decode hq₁]
  · obtain ⟨μ, L⟩ := r
    obtain ⟨-, hL⟩ := decode_pair_fields hr
    simp only [linkRaw, List.isEmpty_eq_false_iff.2 (ne_nil_of_decode_row hr), Bool.false_eq_true,
      List.isEmpty_nil, ↓reduceIte, link]
    refine all2_decode (P := capRaw) (Q := fun t v => decide (t.2 ≤ v)) hL hC
      fun q c t v hq hc => ?_
    obtain ⟨t₁, t₂⟩ := t
    obtain ⟨-, hq₂⟩ := decode_pair_fields hq
    simp only [capRaw, decodeNat_eq_of_decode hq₂, decodeNat_eq_of_decode hc]
    by_cases h : t₂ ≤ v
    · simp [h, Nat.not_lt.mpr h]
    · simp [h, Nat.lt_of_not_le h]
  · obtain ⟨μ, L⟩ := r
    obtain ⟨μ', L'⟩ := r'
    obtain ⟨-, hL⟩ := decode_pair_fields hr
    obtain ⟨-, hL'⟩ := decode_pair_fields hr'
    simp only [linkRaw, List.isEmpty_eq_false_iff.2 (ne_nil_of_decode_row hr),
      List.isEmpty_eq_false_iff.2 (ne_nil_of_decode_row hr'), Bool.false_eq_true, ↓reduceIte,
      link]
    refine all2_decode (P := chainRaw) (Q := fun t t' => decide (t.2 = t'.1)) hL hL'
      fun q q' t t' hq hq' => ?_
    obtain ⟨t₁, t₂⟩ := t
    obtain ⟨t₁', t₂'⟩ := t'
    obtain ⟨-, hq₂⟩ := decode_pair_fields hq
    obtain ⟨hq₁', -⟩ := decode_pair_fields hq'
    simp only [chainRaw, decodeNat_eq_of_decode hq₂, decodeNat_eq_of_decode hq₁']

private theorem all_zip_congr {α α' β β' : Type} {R : α → α' → Prop} {S : β → β' → Prop}
    {f : α × β → Bool} {f' : α' × β' → Bool}
    (hf : ∀ a a' b b', R a a' → S b b' → f (a, b) = f' (a', b')) {as : List α} {as' : List α'}
    (has : List.Forall₂ R as as') :
    ∀ {bs : List β} {bs' : List β'}, List.Forall₂ S bs bs' →
      (as.zip bs).all f = (as'.zip bs').all f' := by
  induction has with
  | nil => intro bs bs' _; simp
  | cons ha _ ih =>
    intro bs bs' hbs
    cases hbs with
    | nil => simp
    | cons hb hbs' => simp [hf _ _ _ _ ha hb, ih hbs']

/-- On a decoded instance and certificate, the raw check is the check. -/
private theorem checkRaw_eq {x w : List Bool} {i : MultiModeRcpspFeasibilityInstance}
    {rows : Certificate} (hx : bitDecode x = some i) (hw : bitDecode w = some rows) :
    checkRaw x w = check i rows := by
  obtain ⟨K, acts, caps⟩ := i
  obtain ⟨hK, hx₁⟩ := decode_pair_fields hx
  obtain ⟨hA, hC⟩ := decode_pair_fields hx₁
  have eK := decodeNat_eq_of_decode hK
  obtain ⟨bs, hbs, hf⟩ := blocks_of_decode hw
  obtain ⟨h₁, h₂⟩ := undelimitBlocks_shift hbs
  have hinst : (decide (decodeNat [true] < decodeNat (firstFrame x)) &&
      frameCountEq (firstFrame x) (afterFrame (afterFrame x)) &&
      allF actOkRaw (firstFrame x) (firstFrame (afterFrame x))) = instOk (K, acts, caps) := by
    rw [frameCountEq_decode hC, allF_decode hA (fun act a ha => actOkRaw_eq _ act ha), eK]
    rfl
  have hrows : all2 rowOkRaw [] (firstFrame (afterFrame x)) w =
      (decide (acts.length = rows.length) && (acts.zip rows).all fun q => rowOk q.1 q.2) :=
    all2_decode hA hw fun act row a r ha hr => rowOkRaw_eq act row ha hr
  have hrel : List.Forall₂ RowRel bs (rows.map some) := by
    rw [List.forall₂_map_right_iff]
    exact hf.imp fun b r hb => Or.inr ⟨r, hb, rfl⟩
  have hlinks : all2 linkRaw (afterFrame (afterFrame x)) (delimit [] ++ w) (w ++ delimit []) =
      ((none :: rows.map some).zip (rows.map some ++ [none])).all fun q => link caps q.1 q.2 := by
    simp only [all2, h₁, h₂, List.length_cons, List.length_append, List.length_nil, Nat.zero_add,
      decide_true, Bool.true_and]
    exact all_zip_congr (f := fun p => linkRaw (afterFrame (afterFrame x)) p.1 p.2)
      (f' := fun q => link caps q.1 q.2)
      (fun b o b' o' hb hb' => linkRaw_eq hC hb hb')
      (List.Forall₂.cons (R := RowRel) (Or.inl ⟨rfl, rfl⟩) hrel)
      (List.rel_append hrel (List.Forall₂.cons (R := RowRel) (Or.inl ⟨rfl, rfl⟩) .nil))
  unfold checkRaw check
  rw [hinst, hrows, hlinks]

-- `verify_of_decode`, `verify_of_decode_none_left` and `verify_of_decode_none_right` follow the
-- private lemmas of those names in the module
-- `CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`; the last is a copy.
private theorem verify_of_decode {x w : List Bool} {i : MultiModeRcpspFeasibilityInstance}
    {T : Certificate} (hx : bitDecode x = some i) (hw : bitDecode w = some T) :
    verify (x, w) = check i T := by
  simp [verify, hx, hw, checkRaw_eq hx hw]

private theorem verify_of_decode_none_left {x : List Bool}
    (hx : bitDecode (α := MultiModeRcpspFeasibilityInstance) x = none) (w : List Bool) :
    verify (x, w) = false := by
  simp [verify, hx]

private theorem verify_of_decode_none_right {w : List Bool}
    (hw : bitDecode (α := Certificate) w = none) (x : List Bool) : verify (x, w) = false := by
  simp [verify, hw]

/-! ### The verifier is polynomial-time -/

private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hE := polyIsEmpty
  have hSum : IsPolyTime fun s => sumOkRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    polyNatAddEq ((hA.comp hA).comp hF) (hA.comp hF) ((hA.comp hA).comp hA)
  have hRow : IsPolyTime fun s => rowOkRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    combine Bool.and (polyFrameLt ((hA.comp hA).comp hF) (hA.comp hF))
      (polyAll2 hSum (polyConst []) (polyFrameAt ((hA.comp hA).comp hF) (hA.comp hF))
        ((hA.comp hA).comp hA))
  have hZero : IsPolyTime fun s => zeroRaw (firstFrame s) (afterFrame s) := (hA.comp hF).comp hE
  have hCap : IsPolyTime fun s => capRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    polyNotB (polyNatLt (hA.comp hA) ((hA.comp hF).comp hA))
  have hChain : IsPolyTime fun s => chainRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    polyNatEq ((hA.comp hF).comp hA) ((hA.comp hA).comp hF)
  have hLink : IsPolyTime fun s => linkRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    polyIteB ((hA.comp hF).comp hE)
      (combine Bool.or ((hA.comp hA).comp hE)
        (polyAllF hZero (polyConst []) ((hA.comp hA).comp hA)))
      (polyIteB ((hA.comp hA).comp hE) (polyAll2 hCap (polyConst []) ((hA.comp hF).comp hA) hF)
        (polyAll2 hChain (polyConst []) ((hA.comp hF).comp hA) ((hA.comp hA).comp hA)))
  have hAct : IsPolyTime fun s => actOkRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyFrameLt (polyConst []) hA)
      (polyAllF (P := fun K m => frameCountEq K m) (polyFrameCountEq hF hA) hF hA)
  have hK := hX.comp hF
  have hAs := (hX.comp hA).comp hF
  have hCs := (hX.comp hA).comp hA
  have hinst := combine Bool.and
    (combine Bool.and (polyNatLt (polyConst [true]) hK) (polyFrameCountEq hK hCs))
    (polyAllF hAct hK hAs)
  have hrows := polyAll2 hRow (polyConst []) hAs hW
  have hlinks := polyAll2 hLink hCs (polyPack (polyConst []) hW)
    (polyAppend hW (polyConst (delimit [])))
  exact combine Bool.and (combine Bool.and hinst hrows) hlinks

-- Follows the private `polyVerify` of the module
-- `CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`.
private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits :=
    Cslib.Complexity.PolynomialEncoding.StreamScan.polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hinst : PolyDecodable MultiModeRcpspFeasibilityInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod
      (polyDecodable_list (polyDecodable_list (polyDecodable_list polyDecodable_nat)))
      (polyDecodable_list polyDecodable_nat))
  have hcert : PolyDecodable Certificate :=
    polyDecodable_list (polyDecodable_prod polyDecodable_nat
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)))
  have h := combine Bool.and (combine Bool.and (hinst _ hX) (hcert _ hW)) (polyCheckRaw hX hW)
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits_encode, verify]

/-! ### The certificate is short -/

private theorem length_bitEncode_list_le {α : Type} [BitstringEncoding α] (l : List α) (B : ℕ)
    (h : ∀ a ∈ l, (bitEncode a).length ≤ B) : (bitEncode l).length ≤ l.length * (2 * B + 1) := by
  induction l with
  | nil => change (0 : ℕ) ≤ _; exact Nat.zero_le _
  | cons a l ih =>
    have ha := h a (by simp)
    have hl := ih fun b hb => h b (by simp [hb])
    change (delimit (bitEncode a) ++ bitEncode l).length ≤ _
    simp only [List.length_append, length_delimit, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

-- A copy of the private `size_decodeNat_le` of the module
-- `CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`.
private theorem size_decodeNat_le (p : List Bool) : (decodeNat p).size ≤ p.length + 1 := by
  rw [← BinaryNatEncoding.length_encodeNat,
    ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
  exact Cslib.Complexity.FramedCNF.length_normalizeNat_le p

private theorem size_le_self (n : ℕ) : n.size ≤ n := Nat.size_le.2 Nat.lt_two_pow_self

/-- **The certificate is short.** The certificate of a mode assignment whose totals are within the
availabilities of a well-formed instance is at most `25 (|x| + 1)³` bits long on an encoding
`x`. -/
private theorem length_certificateOf_le_of_decode {x : List Bool}
    {i : MultiModeRcpspFeasibilityInstance} (hx : bitDecode x = some i) (hw : WellFormed i)
    {μ : ℕ → ℕ} (hμ : ∀ j < i.2.1.length, μ j < (i.2.1.getD j []).length)
    (hcap : ∀ k < i.1, total i μ i.2.1.length k ≤ i.2.2.getD k 0) :
    (bitEncode (certificateOf i μ)).length ≤ 25 * (x.length + 1) ^ 3 := by
  obtain ⟨K, acts, caps⟩ := i
  obtain ⟨Kp, r₁, rfl, -, hr₁⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hx
  obtain ⟨Ap, Cp, rfl, hAp, hCp⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hr₁
  obtain ⟨-, hcaps, -⟩ := hw
  dsimp only at hμ hcap hcaps
  have hlx : (delimit Kp ++ (delimit Ap ++ Cp)).length =
      2 * Kp.length + 1 + (2 * Ap.length + 1 + Cp.length) := by
    simp only [List.length_append, length_delimit]
  set n := (delimit Kp ++ (delimit Ap ++ Cp)).length + 1 with hn
  have hJ : acts.length ≤ Ap.length :=
    Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hAp
  have hK : K ≤ Cp.length := hcaps ▸ Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hCp
  -- Each activity has at most `|Ap|` modes.
  have hmodes : ∀ j < acts.length, (acts.getD j []).length ≤ Ap.length := by
    intro j hj
    have hs := sum_le_of_decode (fun a : List (List ℕ) => a.length)
      (fun b a hb => Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hb) hAp
    rw [List.getD_eq_getElem _ _ hj]
    exact (List.le_sum_of_mem (List.mem_map_of_mem (List.getElem_mem hj))).trans hs
  -- Each availability has at most `|Cp| + 1` bits.
  have hcapsize : ∀ k < caps.length, (caps.getD k 0).size ≤ Cp.length + 1 := by
    intro k hk
    have hs := sum_le_of_decode (fun c : ℕ => c.size - 1) (fun b c hb => by
      have := size_decodeNat_le b
      rw [decodeNat_eq_of_decode hb] at this
      omega) hCp
    rw [List.getD_eq_getElem _ _ hk]
    have := (List.le_sum_of_mem (List.mem_map_of_mem (f := fun c : ℕ => c.size - 1)
      (List.getElem_mem hk))).trans hs
    omega
  -- Every total is at most the availability of its resource.
  have htotal : ∀ m ≤ acts.length, ∀ k < K,
      (total (K, acts, caps) μ m k).size ≤ Cp.length + 1 := by
    intro m hm k hk
    have h₁ : total (K, acts, caps) μ m k ≤ total (K, acts, caps) μ acts.length k :=
      Finset.sum_le_sum_of_subset (Finset.range_mono hm)
    exact (Nat.size_le_size (h₁.trans (hcap k hk))).trans (hcapsize k (by omega))
  have hrow : ∀ row ∈ certificateOf (K, acts, caps) μ,
      (bitEncode row).length ≤ 2 * n + 1 + K * (2 * (3 * n + 1) + 1) := by
    intro row hrow
    simp only [certificateOf, List.mem_map, List.mem_range] at hrow
    obtain ⟨j, hj, rfl⟩ := hrow
    have hq : ∀ q ∈ (List.range K).map (fun k =>
        (total (K, acts, caps) μ j k, total (K, acts, caps) μ (j + 1) k)),
        (bitEncode q).length ≤ 3 * n + 1 := by
      intro q hq
      simp only [List.mem_map, List.mem_range] at hq
      obtain ⟨k, hk, rfl⟩ := hq
      rw [BinaryNatEncoding.bitEncode_pair_nat_length]
      have h₁ := htotal j (by omega) k hk
      have h₂ := htotal (j + 1) (by omega) k hk
      dsimp only
      omega
    have hL := length_bitEncode_list_le _ _ hq
    have hμs : (μ j).size ≤ n :=
      (size_le_self _).trans (by have := hμ j hj; have := hmodes j hj; omega)
    change (delimit (bitEncode (μ j)) ++ bitEncode ((List.range K).map fun k =>
      (total (K, acts, caps) μ j k, total (K, acts, caps) μ (j + 1) k))).length ≤ _
    simp only [List.length_map, List.length_range] at hL
    simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
    omega
  have hrows := length_bitEncode_list_le _ _ hrow
  have hlen : (certificateOf (K, acts, caps) μ).length = acts.length := by simp [certificateOf]
  rw [hlen] at hrows
  have hJn : acts.length ≤ n := by omega
  have hKn : K ≤ n := by omega
  have h1 : 1 ≤ n := by omega
  have hB : 2 * (2 * n + 1 + K * (2 * (3 * n + 1) + 1)) + 1 ≤
      2 * (2 * n + 1 + n * (2 * (3 * n + 1) + 1)) + 1 := by
    have := Nat.mul_le_mul_right (2 * (3 * n + 1) + 1) hKn
    omega
  calc (bitEncode (certificateOf (K, acts, caps) μ)).length
      ≤ acts.length * (2 * (2 * n + 1 + K * (2 * (3 * n + 1) + 1)) + 1) := hrows
    _ ≤ n * (2 * (2 * n + 1 + n * (2 * (3 * n + 1) + 1)) + 1) := Nat.mul_le_mul hJn hB
    _ ≤ 25 * n ^ 3 := by
      have e : n * (2 * (2 * n + 1 + n * (2 * (3 * n + 1) + 1)) + 1) =
          12 * n ^ 3 + 10 * n ^ 2 + 3 * n := by ring
      have h₂ : n ≤ n ^ 2 := Nat.le_self_pow (by norm_num) n
      have h₃ : n ^ 2 ≤ n ^ 3 := Nat.pow_le_pow_right h1 (by norm_num)
      rw [e]
      omega

/-! ### Membership in NP -/

-- The proof follows that of `conjunctiveBooleanQuery_mem_NP` in the module
-- `CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`.

/-- **MULTI-MODE RCPSP FEASIBILITY (NONRENEWABLE RESOURCES) belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem multiModeRcpspFeasibility_mem_NP :
    multiModeRcpspFeasibilityDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 25 * (Polynomial.X + 1) ^ 3, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := MultiModeRcpspFeasibilityInstance) x with
  | none =>
    simp [multiModeRcpspFeasibilityDec, hx, verify_of_decode_none_left hx]
  | some i =>
    simp only [multiModeRcpspFeasibilityDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, μ, hμ, hsum⟩
      -- The mode assignment, extended by `0` beyond the activities.
      let ν : ℕ → ℕ := fun j => if h : j < i.2.1.length then μ ⟨j, h⟩ else 0
      have hνμ : ∀ j : Fin i.2.1.length, ν j = μ j := fun j => by simp [ν, j.isLt]
      have hν : ∀ j < i.2.1.length, ν j < (i.2.1.getD j []).length := by
        intro j hj
        have := hμ ⟨j, hj⟩
        rw [hνμ ⟨j, hj⟩, List.getD_eq_getElem _ _ hj]
        simpa using this
      have hcap : ∀ k < i.1, total i ν i.2.1.length k ≤ i.2.2.getD k 0 := by
        intro k hk
        have := hsum k hk
        convert this using 1
        simp only [total]
        rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hνμ j, List.getD_eq_getElem _ _ j.isLt, List.get_eq_getElem]
      refine ⟨bitEncode (certificateOf i ν), ?_, ?_⟩
      · simpa using length_certificateOf_le_of_decode hx hw hν hcap
      · rw [verify_of_decode hx (bitDecode_bitEncode _)]
        exact check_complete hw hν hcap
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify_of_decode_none_right hw] at hv
      | some T =>
        rw [verify_of_decode hx hw] at hv
        exact check_sound hv

end MetaMathlibExt.Complexity.NPComplete.MultiModeRcpspFeasibility
