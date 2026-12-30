/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinimumDistanceBinaryLinearCodeDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.CliqueVerify
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Algebra.BigOperators.Fin

/-!
# MINIMUM DISTANCE OF A BINARY LINEAR CODE belongs to NP

A certificate for an instance with rows $a_0, \dots, a_{n-1} \in \{0, 1\}^m$ and bound `K`
consists of the mask $x \in \{0, 1\}^n$ of the selected rows, the slack $s = K - |x|$ where
$|x|$ is the number of selected rows, and, for each row $r$ and each column $j$, the pair
$(w_{r, j}, w'_{r, j})$ of the sums modulo 2 of the entries $a_{\rho, j}$ over the selected rows
$\rho < r$ and $\rho \le r$. The check `check i T` asks that

* the instance is well formed: every row has `m = |y|` entries, `y` is zero and `K ≠ 0`;
* the mask selects some row, and the number of selected rows plus `s` is `K`;
* the mask bits are those of the running sums, row by row;
* the running sums step over each row: $w'_{r, j} = w_{r, j} + x_r a_{r, j}$;
* they start at zero, $w_{0, j} = 0$, each row continues the previous one,
  $w_{r + 1, j} = w'_{r, j}$, and the last row returns to the start, $w'_{n - 1, j} = w_{0, j}$,
  so that $\sum_r x_r a_{r, j} = 0$ for every column $j$.

The verifier reads these conditions on the raw input with the polynomial-time loops over frames
of `Cslib.Complexity.PolynomialEncoding.FrameLoop`, and compares the number of selected rows plus
the slack with `K` with the SUBSET-SUM verifier on the instance with one `1` for each row and the
slack, under the mask followed by `true`. The layout of the proof (a check on decoded instances,
the same check on raw bit strings, and the decodability tests of `FrameLoop`) follows
`CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`, and the comparison through the
SUBSET-SUM verifier follows `CSLibExt.Complexity.NPComplete.KAnonymityMemNP`.

* `check_sound`, `check_complete`: a passing certificate gives a well-formed feasible instance,
  and a nonzero codeword of weight at most `K` of a well-formed instance gives a passing
  certificate, with at most `11 L + 4` bits on an encoding with `L` bits
  (`length_certificateOf_le`).
* `minimumDistanceBinaryLinearCode_mem_NP`: MINIMUM DISTANCE OF A BINARY LINEAR CODE belongs to
  NP.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MinimumDistanceBinaryLinearCode

open Matrix
open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open MetaMathlibExt.Complexity.NPComplete.DecodingOfLinearCodes
  (DecodingOfLinearCodesInstance coeffMatrix)
open Cslib.Complexity Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.StreamScan Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

/-! ### The check on decoded instances -/

/-- An entry of the certificate for one row: the mask bit of the row, and for each column the
pair of the column's running sums before and after the row. -/
private abbrev Entry := Bool × List (Bool × Bool)

/-- The certificate: the mask, the slack, and one entry for each row. -/
private abbrev Certificate := List Bool × ℕ × List Entry

-- The parity check below (running sums modulo 2 of the selected rows) is kept private. DECODING
-- OF LINEAR CODES and EXACT WEIGHT CODEWORD have the same instance type and the same parity
-- condition, so a public version would serve their membership proofs too.
/-- The running sums of an entry `e` step over the row `row`: `w' = w + x a` for each entry `a`
of the row, where `x` is the mask bit of `e`. -/
private def rowOk (row : List Bool) (e : Entry) : Bool :=
  List.all₂ (fun a p => p.2 == (p.1 ^^ (e.1 && a))) row e.2

/-- The sums after the row of `e` are the sums before the row of `e'`. -/
private def linkOk (e e' : Entry) : Bool :=
  List.all₂ (fun p q => p.2 == q.1) e.2 e'.2

/-- The check of a certificate against a decoded instance. -/
private def check (i : MinimumDistanceBinaryLinearCodeInstance) (T : Certificate) : Bool :=
  i.1.all (fun row => List.all₂ (fun _ _ => true) row i.2.1) && i.2.1.all (fun b => !b) &&
    !decide (i.2.2 = 0) && T.1.any id && decide (T.1.count true + T.2.1 = i.2.2) &&
    List.all₂ (fun b e => b == e.1) T.1 T.2.2 && List.all₂ rowOk i.1 T.2.2 &&
    (T.2.2.headD (false, [])).2.all (fun p => !p.1) && List.all₂ linkOk T.2.2 (T.2.2.rotate 1)

private theorem all₂_iff {α β : Type} {Q : α → β → Bool} {as : List α} {bs : List β} :
    List.all₂ Q as bs = true ↔ as.length = bs.length ∧
      ∀ k (h₁ : k < as.length) (h₂ : k < bs.length), Q as[k] bs[k] = true := by
  rw [List.all₂_eq_true, List.forall₂_iff_get]
  simp

-- The lockstep check that `Cslib.Complexity.PolynomialEncoding.FrameLoop.all2_decode` reads off a
-- raw check is `List.all₂`.
private theorem all₂_eq_zip {α β : Type} (Q : α → β → Bool) (as : List α) (bs : List β) :
    List.all₂ Q as bs =
      (decide (as.length = bs.length) && (as.zip bs).all fun p => Q p.1 p.2) := by
  rw [Bool.eq_iff_iff, List.all₂_eq_true, List.forall₂_iff_zip, Bool.and_eq_true,
    decide_eq_true_eq, List.all_eq_true]
  constructor
  · rintro ⟨hl, h⟩
    exact ⟨hl, fun p hp => h hp⟩
  · rintro ⟨hl, h⟩
    exact ⟨hl, fun hp => h _ hp⟩

private theorem all₂_getD {α β : Type} {Q : α → β → Bool} {as : List α} {bs : List β}
    (h : List.all₂ Q as bs = true) (da : α) (db : β) :
    as.length = bs.length ∧ ∀ k < as.length, Q (as.getD k da) (bs.getD k db) = true := by
  obtain ⟨hl, h⟩ := all₂_iff.mp h
  refine ⟨hl, fun k hk => ?_⟩
  rw [List.getD_eq_getElem _ _ hk, List.getD_eq_getElem _ _ (hl ▸ hk)]
  exact h k hk _

private theorem all₂_of_getD {α β : Type} {Q : α → β → Bool} {as : List α} {bs : List β}
    (da : α) (db : β) (hl : as.length = bs.length)
    (h : ∀ k < as.length, Q (as.getD k da) (bs.getD k db) = true) : List.all₂ Q as bs = true := by
  refine all₂_iff.mpr ⟨hl, fun k h₁ h₂ => ?_⟩
  have := h k h₁
  rwa [List.getD_eq_getElem _ _ h₁, List.getD_eq_getElem _ _ h₂] at this

private theorem getD_rotate_one {E : List Entry} {k : ℕ} (hk : k < E.length) :
    (E.rotate 1).getD k (false, []) =
      E.getD (if k + 1 < E.length then k + 1 else 0) (false, []) := by
  rw [List.getD_eq_getElem _ _ (by rwa [List.length_rotate]), List.getElem_rotate]
  split
  · rw [List.getD_eq_getElem _ _ (by omega)]
    congr 1
    exact Nat.mod_eq_of_lt (by omega)
  · rw [List.getD_eq_getElem _ _ (by omega)]
    congr 1
    rw [show k + 1 = E.length by omega, Nat.mod_self]

/-- The value in `ZMod 2` of a bit. -/
private def bitVal (b : Bool) : ZMod 2 := if b then 1 else 0

private theorem bitVal_xor (a b : Bool) : bitVal (a ^^ b) = bitVal a + bitVal b := by
  cases a <;> cases b <;> decide

private theorem bitVal_and (a b : Bool) : bitVal (a && b) = bitVal a * bitVal b := by
  cases a <;> cases b <;> decide

/-- The bit of an element of `ZMod 2`: `true` exactly for `1`. -/
private def toBit (z : ZMod 2) : Bool := decide (z ≠ 0)

private theorem toBit_add (u v : ZMod 2) : toBit (u + v) = (toBit u ^^ toBit v) := by
  revert u v
  decide

private theorem toBit_mul (u v : ZMod 2) : toBit (u * v) = (toBit u && toBit v) := by
  revert u v
  decide

private theorem toBit_bitVal (b : Bool) : toBit (bitVal b) = b := by
  cases b <;> rfl

/-- Running sums modulo 2: if `w 0 = 0`, `w' r = w r + x r a r`, `w (r + 1) = w' r` and
`w' (n - 1) = w 0`, then `∑ r < n, x r a r = 0`. -/
private theorem sum_eq_zero_of_running (n : ℕ) (x a w w' : ℕ → Bool) (h0 : w 0 = false)
    (hstep : ∀ r < n, w' r = (w r ^^ (x r && a r)))
    (hlink : ∀ r, r + 1 < n → w (r + 1) = w' r) (hlast : ∀ r, r + 1 = n → w' r = w 0) :
    ∑ r ∈ Finset.range n, bitVal (x r) * bitVal (a r) = 0 := by
  have key : ∀ k < n, bitVal (w k) = ∑ r ∈ Finset.range k, bitVal (x r) * bitVal (a r) := by
    intro k
    induction k with
    | zero => intro _; simp [h0, bitVal]
    | succ k ih =>
      intro hk
      rw [Finset.sum_range_succ, ← ih (by omega), hlink k hk, hstep k (by omega), bitVal_xor,
        bitVal_and]
  cases n with
  | zero => simp
  | succ n =>
    rw [Finset.sum_range_succ, ← key n (by omega), ← bitVal_and, ← bitVal_xor,
      ← hstep n (by omega), hlast n rfl, h0]
    rfl

/-- **Soundness.** A passing certificate gives a well-formed feasible instance. -/
private theorem check_sound {i : MinimumDistanceBinaryLinearCodeInstance} {T : Certificate}
    (h : check i T = true) : WellFormed i ∧ MinimumDistanceBinaryLinearCodeFeasible i := by
  obtain ⟨rows, y, K⟩ := i
  obtain ⟨mask, s, E⟩ := T
  simp only [check, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_eq, List.all_eq_true, List.any_eq_true, id] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hrows, hy⟩, hK⟩, ⟨b, hb, hbt⟩⟩, hcount⟩, hME⟩, hRE⟩, h0⟩, hlink⟩ := h
  have hrow : ∀ row ∈ rows, row.length = y.length := fun row hr =>
    (all₂_iff.mp (hrows row hr)).1
  refine ⟨⟨⟨hrow, Nat.pos_of_ne_zero hK⟩, fun b hb => by simpa using hy b hb⟩, ?_⟩
  obtain ⟨hlME, hME⟩ := all₂_getD hME false (false, [])
  obtain ⟨hlRE, hRE⟩ := all₂_getD hRE [] (false, [])
  have hmask : mask.length = rows.length := hlME.trans hlRE.symm
  obtain ⟨k₀, hk₀, rfl⟩ := List.getElem_of_mem hb
  obtain ⟨e₀, E', rfl⟩ : ∃ e₀ E', E = e₀ :: E' := by
    cases E with
    | nil => simp only [List.length_nil] at hlME; omega
    | cons e₀ E' => exact ⟨e₀, E', rfl⟩
  simp only [List.rotate_cons_succ, List.rotate_zero] at hlink
  obtain ⟨-, hlink⟩ := all₂_getD hlink (false, []) (false, [])
  have hE : E'.length + 1 = rows.length := by simpa using hlRE.symm
  -- The selected rows.
  let x : Fin rows.length → ZMod 2 := fun r => bitVal (mask.getD r false)
  -- Each row has `m` entries, and so has each entry of the certificate.
  have hrowr (r : ℕ) (hr : r < rows.length) : (rows.getD r []).length = y.length := by
    rw [List.getD_eq_getElem _ _ hr]
    exact hrow _ (List.getElem_mem hr)
  have hent (r : ℕ) (hr : r < rows.length) :
      ((e₀ :: E').getD r (false, [])).2.length = y.length := by
    rw [← hrowr r hr]
    exact (all₂_getD (hRE r hr) false (false, false)).1.symm
  refine ⟨x, ?_, ?_, ?_⟩
  · -- some row is selected
    intro hx
    have h₁ := congrFun hx ⟨k₀, by omega⟩
    simp only [x, bitVal, Pi.zero_apply, List.getD_eq_getElem _ _ hk₀, hbt, ↓reduceIte] at h₁
    exact absurd h₁ (by decide)
  · -- the weight is the number of selected rows
    have hx : hammingNorm x = mask.count true := by
      have hf := Karp.KGVerify.take_eq_ofFn (w := mask) hmask.ge
      rw [List.take_of_length_le hmask.le] at hf
      conv_rhs => rw [hf]
      rw [Karp.KGVerify.count_ofFn]
      unfold hammingNorm
      congr 1
      ext r
      simp [x, bitVal]
    change hammingNorm x ≤ K
    omega
  · -- every column sums to zero
    funext c
    have hc : c.val < y.length := c.2
    have hsum := sum_eq_zero_of_running rows.length (fun r => mask.getD r false)
      (fun r => (rows.getD r []).getD c false)
      (fun r => (((e₀ :: E').getD r (false, [])).2.getD c (false, false)).1)
      (fun r => (((e₀ :: E').getD r (false, [])).2.getD c (false, false)).2) ?_ ?_ ?_ ?_
    · rw [← Fin.sum_univ_eq_sum_range] at hsum
      exact hsum
    · -- the running sums start at zero
      have hl : c.val < e₀.2.length := by
        have := hent 0 (by omega)
        rw [List.getD_cons_zero] at this
        omega
      dsimp only
      rw [List.getD_cons_zero, List.getD_eq_getElem _ _ hl]
      exact h0 _ (List.getElem_mem hl)
    · -- each step adds the selected row
      intro r hr
      have hstep := (all₂_getD (hRE r hr) false (false, false)).2 c
        (by rw [hrowr r hr]; exact hc)
      have hm := hME r (by omega)
      simp only [beq_iff_eq] at hstep hm
      dsimp only
      rw [hm]
      exact hstep
    · -- each row continues the previous one
      intro r hr
      have hl := (all₂_getD (hlink r (by simp only [List.length_cons]; omega))
        (false, false) (false, false)).2 c (by rw [hent r (by omega)]; exact hc)
      simp only [beq_iff_eq] at hl
      rw [List.getD_append _ _ _ _ (by omega)] at hl
      dsimp only
      rw [List.getD_cons_succ]
      exact hl.symm
    · -- the last row returns to the start
      intro r hr
      have hl := (all₂_getD (hlink r (by simp only [List.length_cons]; omega))
        (false, false) (false, false)).2 c (by rw [hent r (by omega)]; exact hc)
      simp only [beq_iff_eq] at hl
      rw [List.getD_append_right _ _ _ _ (by omega), show r - E'.length = 0 by omega,
        List.getD_cons_zero] at hl
      dsimp only
      rw [List.getD_cons_zero]
      exact hl

/-- The running sum `∑ ρ < r, x ρ a ρ c` of column `c` before row `r`. -/
private def runSum (i : MinimumDistanceBinaryLinearCodeInstance) (x : Fin i.1.length → ZMod 2)
    (r c : ℕ) : ZMod 2 :=
  ∑ ρ ∈ Finset.range r,
    (if h : ρ < i.1.length then x ⟨ρ, h⟩ else 0) * bitVal ((i.1.getD ρ []).getD c false)

/-- The certificate of a vector `x`: its mask, the slack `K - |x|`, and the running sums. -/
private def certificateOf (i : MinimumDistanceBinaryLinearCodeInstance)
    (x : Fin i.1.length → ZMod 2) : Certificate :=
  let mask := List.ofFn fun r => toBit (x r)
  (mask, i.2.2 - mask.count true, List.ofFn fun r : Fin i.1.length =>
    (toBit (x r), List.ofFn fun c : Fin i.2.1.length =>
      (toBit (runSum i x r c), toBit (runSum i x (r + 1) c))))

/-- **Completeness.** A nonzero codeword of weight at most `K` of a well-formed instance gives a
passing certificate. -/
private theorem check_complete {i : MinimumDistanceBinaryLinearCodeInstance} (hw : WellFormed i)
    {x : Fin i.1.length → ZMod 2} (hx0 : x ≠ 0) (hxK : hammingNorm x ≤ i.2.2)
    (hxA : x ᵥ* coeffMatrix i = 0) : check i (certificateOf i x) = true := by
  obtain ⟨rows, y, K⟩ := i
  obtain ⟨⟨hrow, hK⟩, hy⟩ := hw
  dsimp only at hrow hK hy x hx0 hxK hxA ⊢
  obtain ⟨r₀, hr₀⟩ := Function.ne_iff.mp hx0
  have hn : 0 < rows.length := Fin.pos r₀
  have hcount : (List.ofFn fun r => toBit (x r)).count true = hammingNorm x := by
    rw [Karp.KGVerify.count_ofFn]
    unfold hammingNorm
    congr 1
  -- the entries of the certificate
  set E : List Entry := List.ofFn fun r : Fin rows.length =>
    (toBit (x r), List.ofFn fun c : Fin y.length =>
      (toBit (runSum (rows, y, K) x r c), toBit (runSum (rows, y, K) x (r + 1) c))) with hEdef
  have hElen : E.length = rows.length := by simp [E]
  have hEk (k : ℕ) (hk : k < rows.length) : E.getD k (false, []) =
      (toBit (x ⟨k, hk⟩), List.ofFn fun c : Fin y.length =>
        (toBit (runSum (rows, y, K) x k c), toBit (runSum (rows, y, K) x (k + 1) c))) := by
    rw [List.getD_eq_getElem _ _ (by omega)]
    simp [E]
  have hpair (k : ℕ) (hk : k < rows.length) (c : ℕ) (hc : c < y.length) :
      (E.getD k (false, [])).2.getD c (false, false) =
        (toBit (runSum (rows, y, K) x k c), toBit (runSum (rows, y, K) x (k + 1) c)) := by
    rw [hEk k hk, List.getD_eq_getElem _ _ (by simpa using hc)]
    simp
  have hlen (k : ℕ) (hk : k < rows.length) : (E.getD k (false, [])).2.length = y.length := by
    rw [hEk k hk]
    simp
  have hrun0 (c : ℕ) : runSum (rows, y, K) x 0 c = 0 := by simp [runSum]
  have hrunS (k : ℕ) (hk : k < rows.length) (c : ℕ) :
      runSum (rows, y, K) x (k + 1) c = runSum (rows, y, K) x k c +
        x ⟨k, hk⟩ * bitVal ((rows.getD k []).getD c false) := by
    simp only [runSum, Finset.sum_range_succ, hk, ↓reduceDIte]
  unfold check certificateOf
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq,
    List.all_eq_true, List.any_eq_true, id]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨fun row hr => ?_, fun b hb => ?_⟩, by omega⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · exact all₂_iff.mpr ⟨hrow row hr, fun _ _ _ => rfl⟩
  · simp [hy b hb]
  · exact ⟨toBit (x r₀), List.mem_ofFn.mpr ⟨r₀, rfl⟩, by simpa [toBit] using hr₀⟩
  · rw [hcount]
    omega
  · refine all₂_of_getD false (false, []) (by simp) fun k hk => ?_
    have hk' : k < rows.length := by simpa using hk
    rw [← hEdef, hEk k hk', List.getD_eq_getElem _ _ hk]
    simp
  · refine all₂_of_getD [] (false, []) hElen.symm fun k hk => ?_
    rw [← hEdef]
    refine all₂_of_getD false (false, false) ?_ fun c hc => ?_
    · rw [hlen k hk, List.getD_eq_getElem _ _ hk]
      exact hrow _ (List.getElem_mem hk)
    · have hc' : c < y.length := by
        rw [List.getD_eq_getElem _ _ hk, hrow _ (List.getElem_mem hk)] at hc
        exact hc
      rw [hpair k hk c hc', hEk k hk, hrunS k hk c, toBit_add, toBit_mul, toBit_bitVal]
      simp
  · intro p hp
    rw [← hEdef] at hp
    rw [List.headD_eq_head?_getD, List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega),
      Option.getD_some, ← List.getD_eq_getElem _ (false, []) (by omega), hEk 0 hn] at hp
    obtain ⟨c, rfl⟩ := List.mem_ofFn.mp hp
    simp [hrun0, toBit]
  · rw [← hEdef]
    refine all₂_of_getD (false, []) (false, []) (List.length_rotate _ _).symm fun k hk => ?_
    rw [getD_rotate_one hk]
    have hk' : k < rows.length := by omega
    refine all₂_of_getD (false, false) (false, false) ?_ fun c hc => ?_
    · rw [hlen k hk', hlen _ (by split <;> omega)]
    · have hc' : c < y.length := by rwa [hlen k hk'] at hc
      rw [hpair k hk' c hc', hpair _ (by split <;> omega) c hc']
      simp only [beq_iff_eq]
      split
      · rfl
      · have hk₁ : k + 1 = rows.length := by omega
        have hcol : (x ᵥ* coeffMatrix (rows, y, K)) ⟨c, hc'⟩ = 0 := by rw [hxA]; rfl
        rw [hk₁, hrun0]
        have : runSum (rows, y, K) x rows.length c = 0 := by
          rw [← hcol]
          simp only [runSum, Matrix.vecMul, dotProduct, coeffMatrix]
          rw [← Fin.sum_univ_eq_sum_range]
          refine Finset.sum_congr rfl fun r _ => ?_
          simp [bitVal]
        rw [this]

/-! ### Counting the selected rows with the SUBSET-SUM verifier -/

-- Copy of the private `guardSS` of `KAnonymityMemNP.lean`.
/-- The SUBSET-SUM instance with the target read from `p`, one number `1` for each bit of `u`,
and last the number read from `q`. -/
private def guardSS (p q u : List Bool) : List Bool :=
  delimit (FramedCNF.normalizeNat p) ++ (u.map fun _ => delimit [true]).flatten ++
    delimit (FramedCNF.normalizeNat q)

-- Adapted from the private `guard` of `KAnonymityMemNP.lean`, which selects every number.
/-- The number of `true` bits of `u` plus the number read from `q` is the number read from `p`,
decided by the SUBSET-SUM verifier with the mask `u` followed by `true`. -/
private def guardSel (p q u : List Bool) : Bool :=
  Karp.SSVerify.ssCheck (guardSS p q u) (u ++ [true])

private theorem sum_pick_ones (u : List Bool) (t : ℕ) :
    (Karp.SSVerify.pick (List.replicate u.length 1 ++ [t]) (u ++ [true])).sum =
      u.count true + t := by
  induction u with
  | nil => simp [Karp.SSVerify.pick]
  | cons b u ih =>
    rw [List.length_cons, List.replicate_succ, List.cons_append, List.cons_append,
      Karp.SSVerify.sum_pick_cons, List.headD_cons, List.tail_cons, ih, List.count_cons]
    cases b <;> simp
    omega

-- Adapted from the private `guard_iff` of `KAnonymityMemNP.lean`.
private theorem guardSel_eq (p q u : List Bool) :
    guardSel p q u = decide (u.count true + decodeNat q = decodeNat p) := by
  have he : guardSS p q u =
      Karp.encodeSS (List.replicate u.length 1 ++ [decodeNat q]) (decodeNat p) := by
    simp only [guardSS, Karp.encodeSS, FramedCNF.normalizeNat_eq_encode_decode,
      List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.append_assoc]
    congr 2
    induction u with
    | nil => rfl
    | cons b u ih =>
      simp only [List.map_cons, List.flatten_cons, List.length_cons, List.replicate_succ,
        List.flatMap_cons, ih]
      rfl
  rw [Bool.eq_iff_iff, decide_eq_true_iff, guardSel, he, Karp.SSVerify.ssCheck_encode,
    sum_pick_ones]

/-! ### The check on raw bit strings -/

/-- The step of the running sums over one entry of a row, read on the frame `x` of the mask bit,
the frame `a` of the row's entry and the pair `p` of sums. -/
private def stepRaw (x a p : List Bool) : Bool :=
  (afterFrame p).headD false == ((firstFrame p).headD false ^^ (x.headD false && a.headD false))

/-- A row `row` against an entry `e` of the certificate. -/
private def rowOkRaw (_ row e : List Bool) : Bool :=
  all2 stepRaw (firstFrame e) row (afterFrame e)

/-- The sums after the row of the entry `e` are the sums before the row of the entry `e'`. -/
private def linkOkRaw (_ e e' : List Bool) : Bool :=
  all2 (fun _ p q => (afterFrame p).headD false == (firstFrame q).headD false) []
    (afterFrame e) (afterFrame e')

/-- The check on a raw instance `x` and a raw certificate `w`. -/
private def checkRaw (x w : List Bool) : Bool :=
  allF (fun Y row => all2 (fun _ _ _ => true) [] row Y) (firstFrame (afterFrame x))
      (firstFrame x) &&
    allF (fun _ b => !b.headD false) [] (firstFrame (afterFrame x)) &&
    !(afterFrame (afterFrame x)).isEmpty && anyF (fun _ b => b.headD false) [] (firstFrame w) &&
    guardSel (afterFrame (afterFrame x)) (firstFrame (afterFrame w))
      (unframeBits (firstFrame w)) &&
    all2 (fun _ b e => b.headD false == (firstFrame e).headD false) [] (firstFrame w)
      (afterFrame (afterFrame w)) &&
    all2 rowOkRaw [] (firstFrame x) (afterFrame (afterFrame w)) &&
    allF (fun _ p => !(firstFrame p).headD false) []
      (afterFrame (firstFrame (afterFrame (afterFrame w)))) &&
    all2 linkOkRaw [] (afterFrame (afterFrame w))
      (afterFrame (afterFrame (afterFrame w)) ++ delimit (firstFrame (afterFrame (afterFrame w))))

-- Adapted from the private `verify` of `ConjunctiveBooleanQueryMemNP.lean`.
/-- **The verifier.** The instance and the certificate decode, and the check passes. -/
private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := MinimumDistanceBinaryLinearCodeInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && checkRaw q.1 q.2

/-! ### The raw check reads the decoded instance -/

-- Copy of the private lemma `bitDecode_list_iff` of `KAnonymityMemNP.lean`.
private theorem bitDecode_list_iff {α : Type} [BitstringEncoding α] (x : List Bool)
    (l : List α) : bitDecode x = some l ↔ ∃ bs : List (List Bool),
      x = (bs.map delimit).flatten ∧ List.Forall₂ (fun b a => bitDecode b = some a) bs l := by
  constructor
  · intro h
    change (undelimitBlocks x).bind (List.mapM bitDecode) = some l at h
    obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
    exact ⟨bs, blocks_decode_sound hb, List.mapM_eq_some_iff_forall₂.mp hm⟩
  · rintro ⟨bs, rfl, hf⟩
    change (undelimitBlocks _).bind (List.mapM bitDecode) = some l
    rw [undelimitBlocks_flatten_delimit, Option.bind_some]
    exact List.mapM_eq_some_iff_forall₂.mpr hf

/-- A bit string that decodes as a list of bits is its encoding. -/
private theorem bits_eq_of_decode {x l : List Bool} (h : bitDecode x = some l) :
    x = bitEncode l := by
  obtain ⟨bs, rfl, hf⟩ := (bitDecode_list_iff x l).mp h
  clear h
  change _ = ((l.map bitEncode).map delimit).flatten
  congr 1
  induction hf with
  | nil => rfl
  | cons hba _ ih =>
    simp only [List.map_cons, ih, bool_eq_of_decode hba]
    rfl

private theorem decode_rotate {Ew : List Bool} {E : List Entry} (hE : bitDecode Ew = some E)
    (hne : E ≠ []) :
    bitDecode (α := List Entry) (afterFrame Ew ++ delimit (firstFrame Ew)) =
      some (E.rotate 1) := by
  obtain ⟨bs, rfl, hf⟩ := (bitDecode_list_iff _ _).mp hE
  obtain ⟨e₀, E', rfl⟩ := List.exists_cons_of_ne_nil hne
  cases hf with
  | cons hb hf' =>
    rename_i b bs'
    simp only [List.map_cons, List.flatten_cons, firstFrame_delimit, afterFrame_delimit,
      List.rotate_cons_succ, List.rotate_zero]
    refine (bitDecode_list_iff _ _).mpr ⟨bs' ++ [b], by simp, ?_⟩
    exact List.rel_append hf' (List.Forall₂.cons hb List.Forall₂.nil)

private theorem headD_of_decode {b : List Bool} {v : Bool} (h : bitDecode b = some v) :
    b.headD false = v := by
  rw [bool_eq_of_decode h]
  rfl

private theorem pair_of_decode {p : List Bool} {v w : Bool} (h : bitDecode p = some (v, w)) :
    (firstFrame p).headD false = v ∧ (afterFrame p).headD false = w := by
  obtain ⟨h₁, h₂⟩ := decode_pair_fields h
  exact ⟨headD_of_decode h₁, headD_of_decode h₂⟩

private theorem rowOkRaw_eq (c : List Bool) {row e : List Bool} {r : List Bool} {ev : Entry}
    (hr : bitDecode row = some r) (he : bitDecode e = some ev) : rowOkRaw c row e = rowOk r ev := by
  obtain ⟨xb, ps⟩ := ev
  obtain ⟨hx, hps⟩ := decode_pair_fields he
  unfold rowOkRaw rowOk
  rw [all₂_eq_zip]
  refine all2_decode (Q := fun a p => p.2 == (p.1 ^^ (xb && a))) hr hps
    fun a p av pv ha hp => ?_
  obtain ⟨w₁, w₂⟩ := pv
  obtain ⟨hp₁, hp₂⟩ := pair_of_decode hp
  simp only [stepRaw, hp₁, hp₂, headD_of_decode hx, headD_of_decode ha]

private theorem linkOkRaw_eq (c : List Bool) {e e' : List Bool} {ev ev' : Entry}
    (he : bitDecode e = some ev) (he' : bitDecode e' = some ev') :
    linkOkRaw c e e' = linkOk ev ev' := by
  obtain ⟨xb, ps⟩ := ev
  obtain ⟨xb', ps'⟩ := ev'
  unfold linkOkRaw linkOk
  rw [all₂_eq_zip]
  refine all2_decode (Q := fun p q => p.2 == q.1) (decode_pair_fields he).2
    (decode_pair_fields he').2 fun p q pv qv hp hq => ?_
  obtain ⟨w₁, w₂⟩ := pv
  obtain ⟨v₁, v₂⟩ := qv
  simp only [(pair_of_decode hp).2, (pair_of_decode hq).1]

-- Follows the private `checkRaw_eq` of `ConjunctiveBooleanQueryMemNP.lean`.
/-- On a decoded instance and certificate, the raw check is the check. -/
private theorem checkRaw_eq {x w : List Bool} {i : MinimumDistanceBinaryLinearCodeInstance}
    {T : Certificate} (hx : bitDecode x = some i) (hw : bitDecode w = some T) :
    checkRaw x w = check i T := by
  obtain ⟨rows, y, K⟩ := i
  obtain ⟨mask, s, E⟩ := T
  obtain ⟨hR, hx₁⟩ := decode_pair_fields hx
  obtain ⟨hY, hK⟩ := decode_pair_fields hx₁
  obtain ⟨hM, hw₁⟩ := decode_pair_fields hw
  obtain ⟨hS, hE⟩ := decode_pair_fields hw₁
  have eK : decodeNat (afterFrame (afterFrame x)) = K := Option.some.inj hK
  have eS : decodeNat (firstFrame (afterFrame w)) = s := Option.some.inj hS
  have eM : unframeBits (firstFrame w) = mask := by
    rw [bits_eq_of_decode hM, unframeBits_encode]
  have eKz : (afterFrame (afterFrame x)).isEmpty = decide (K = 0) := by
    rw [← eK]
    cases h : afterFrame (afterFrame x) with
    | nil => rfl
    | cons b l => simp [decodeNat_eq_zero_iff]
  have c₁ : allF (fun Y row => all2 (fun _ _ _ => true) [] row Y) (firstFrame (afterFrame x))
      (firstFrame x) = rows.all fun row => List.all₂ (fun _ _ => true) row y :=
    allF_decode (Q := fun row => List.all₂ (fun _ _ => true) row y) hR fun row r hr =>
      (all2_decode (Q := fun _ _ => true) hr hY fun _ _ _ _ _ _ => rfl).trans
        (all₂_eq_zip (fun _ _ => true) r y).symm
  have c₂ : allF (fun _ b => !b.headD false) [] (firstFrame (afterFrame x)) = y.all fun b => !b :=
    allF_decode (Q := fun b => !b) hY fun b v hb => by rw [headD_of_decode hb]
  have c₄ : anyF (fun _ b => b.headD false) [] (firstFrame w) = mask.any id :=
    anyF_decode (Q := id) hM fun b v hb => headD_of_decode hb
  have c₆ : all2 (fun _ b e => b.headD false == (firstFrame e).headD false) [] (firstFrame w)
      (afterFrame (afterFrame w)) = List.all₂ (fun b e => b == e.1) mask E :=
    (all2_decode (Q := fun b e => b == e.1) hM hE fun b e v ev hb he => by
      obtain ⟨xb, ps⟩ := ev
      rw [headD_of_decode hb, headD_of_decode (decode_pair_fields he).1]).trans
        (all₂_eq_zip (fun b e => b == e.1) mask E).symm
  have c₇ : all2 rowOkRaw [] (firstFrame x) (afterFrame (afterFrame w)) =
      List.all₂ rowOk rows E :=
    (all2_decode (Q := rowOk) hR hE fun row e r ev hr he => rowOkRaw_eq [] hr he).trans
      (all₂_eq_zip rowOk rows E).symm
  simp only [checkRaw, check, c₁, c₂, eKz, c₄, eM, guardSel_eq, eK, eS, c₆, c₇]
  cases E with
  | nil =>
    -- no entries
    have hE0 : afterFrame (afterFrame w) = [] := by
      obtain ⟨bs, he, hf⟩ := (bitDecode_list_iff _ _).mp hE
      cases hf
      simpa using he
    have hr : all2 linkOkRaw [] [] (afterFrame [] ++ delimit (firstFrame [])) = false := rfl
    rw [hE0, hr]
    -- the mask selects a row and has no entries: both checks fail
    cases mask with
    | nil => simp
    | cons b m =>
      have hm : List.all₂ (fun b e => b == e.1) (b :: m) ([] : List Entry) = false := by
        rw [Bool.eq_false_iff]
        intro h
        simpa using (all₂_iff.mp h).1
      simp [hm]
  | cons e₀ E' =>
    obtain ⟨bs, he, hf⟩ := (bitDecode_list_iff _ _).mp hE
    cases hf with
    | cons hb hf' =>
      rename_i b bs'
      have hfirst : firstFrame (afterFrame (afterFrame w)) = b := by
        rw [he, List.map_cons, List.flatten_cons, firstFrame_delimit]
      have c₈ : allF (fun _ p => !(firstFrame p).headD false) []
          (afterFrame (firstFrame (afterFrame (afterFrame w)))) =
          ((e₀ :: E').headD (false, [])).2.all fun p => !p.1 := by
        rw [hfirst, List.headD_cons]
        refine allF_decode (Q := fun p => !p.1) (decode_pair_fields hb).2 fun p pv hp => ?_
        obtain ⟨w₁, w₂⟩ := pv
        rw [(pair_of_decode hp).1]
      have c₉ : all2 linkOkRaw [] (afterFrame (afterFrame w))
          (afterFrame (afterFrame (afterFrame w)) ++
            delimit (firstFrame (afterFrame (afterFrame w)))) =
          List.all₂ linkOk (e₀ :: E') ((e₀ :: E').rotate 1) :=
        (all2_decode (Q := linkOk) hE (decode_rotate hE (List.cons_ne_nil _ _))
          fun e e' ev ev' he he' => linkOkRaw_eq [] he he').trans
            (all₂_eq_zip linkOk (e₀ :: E') ((e₀ :: E').rotate 1)).symm
      rw [c₈, c₉]

-- `verify_of_decode` and the two lemmas after it are adapted from the private lemmas of the same
-- names in `ConjunctiveBooleanQueryMemNP.lean`.
private theorem verify_of_decode {x w : List Bool} {i : MinimumDistanceBinaryLinearCodeInstance}
    {T : Certificate} (hx : bitDecode x = some i) (hw : bitDecode w = some T) :
    verify (x, w) = check i T := by
  simp [verify, hx, hw, checkRaw_eq hx hw]

private theorem verify_of_decode_none_left {x : List Bool}
    (hx : bitDecode (α := MinimumDistanceBinaryLinearCodeInstance) x = none) (w : List Bool) :
    verify (x, w) = false := by
  simp [verify, hx]

private theorem verify_of_decode_none_right {w : List Bool}
    (hw : bitDecode (α := Certificate) w = none) (x : List Bool) : verify (x, w) = false := by
  simp [verify, hw]

/-! ### The verifier is polynomial-time -/

-- Adapted from the private `polyGuard` of `KAnonymityMemNP.lean`.
private theorem polyGuardSel {f g h : List Bool → List Bool} (hf : IsPolyTime f)
    (hg : IsPolyTime g) (hh : IsPolyTime h) :
    IsPolyTime (fun z => guardSel (f z) (g z) (h z)) := by
  have ones (u : List Bool) :
      scan (fun (_ : Unit) (_ : Bool) => ((), delimit [true])) (fun _ => []) () u =
        (u.map fun _ => delimit [true]).flatten := by
    induction u <;> simp_all [scan]
  have mask (u : List Bool) :
      scan (fun (_ : Unit) (b : Bool) => ((), [b])) (fun _ => [true]) () u = u ++ [true] := by
    induction u <;> simp_all [scan]
  have hn := FramedCNF.NormalizeMachine.isPolyTime_normalizeNat
  have hs : IsPolyTime (fun z => guardSS (f z) (g z) (h z)) := by
    have h₁ := (hf.comp hn).comp polyDelimit
    have h₂ := hh.comp (polyScan (fun (_ : Unit) (_ : Bool) => ((), delimit [true]))
      (fun _ => []) ())
    have h₃ := (hg.comp hn).comp polyDelimit
    simpa only [guardSS, Function.comp_def, ones] using polyAppend (polyAppend h₁ h₂) h₃
  have hm : IsPolyTime (fun z => h z ++ [true]) := by
    simpa only [Function.comp_def, mask] using
      hh.comp (polyScan (fun (_ : Unit) (b : Bool) => ((), [b])) (fun _ => [true]) ())
  exact (polyPair hs hm).comp Karp.isPolyTime_ssCheck

-- Follows the private `polyCheckRaw` of `ConjunctiveBooleanQueryMemNP.lean`.
private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hNil := MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst []
  have hTrue : IsPolyTime fun _ : List Bool => true :=
    polyHead (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst [true])
  have hR := hX.comp hF
  have hY := (hX.comp hA).comp hF
  have hKb := (hX.comp hA).comp hA
  have hM := hW.comp hF
  have hS := (hW.comp hA).comp hF
  have hE := (hW.comp hA).comp hA
  have c₁ := polyAllF (P := fun Y row => all2 (fun _ _ _ => true) [] row Y)
    (polyAll2 (P := fun _ _ _ => true) hTrue hNil hA hF) hY hR
  have c₂ := polyAllF (P := fun _ b => !b.headD false) (polyNotB (polyHead hA)) hNil hY
  have c₃ := polyNotB (hKb.comp polyIsEmpty)
  have c₄ := polyAnyF (P := fun _ b => b.headD false) (polyHead hA) hNil hM
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have c₅ := polyGuardSel hKb hS (hM.comp hu)
  have c₆ := polyAll2 (P := fun _ b e => b.headD false == (firstFrame e).headD false)
    (combine (· == ·) (polyHead (hA.comp hF)) (polyHead ((hA.comp hA).comp hF))) hNil hM hE
  have hStep : IsPolyTime fun s =>
      stepRaw (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) :=
    combine (· == ·) (polyHead ((hA.comp hA).comp hA))
      (combine (· ^^ ·) (polyHead ((hA.comp hA).comp hF))
        (combine (· && ·) (polyHead hF) (polyHead (hA.comp hF))))
  have c₇ := polyAll2 (P := rowOkRaw)
    (polyAll2 hStep ((hA.comp hA).comp hF) (hA.comp hF) ((hA.comp hA).comp hA)) hNil hR hE
  have c₈ := polyAllF (P := fun _ p => !(firstFrame p).headD false)
    (polyNotB (polyHead (hA.comp hF))) hNil ((hE.comp hF).comp hA)
  have hLink : IsPolyTime fun s =>
      (afterFrame (firstFrame (afterFrame s))).headD false ==
        (firstFrame (afterFrame (afterFrame s))).headD false :=
    combine (· == ·) (polyHead ((hA.comp hF).comp hA)) (polyHead ((hA.comp hA).comp hF))
  have c₉ := polyAll2 (P := linkOkRaw)
    (polyAll2 (P := fun _ p q => (afterFrame p).headD false == (firstFrame q).headD false)
      hLink hNil ((hA.comp hF).comp hA) ((hA.comp hA).comp hA))
    hNil hE (polyAppend (hE.comp hA) ((hE.comp hF).comp polyDelimit))
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and c₁ c₂) c₃) c₄) c₅)
    c₆) c₇) c₈) c₉

-- Adapted from the private `polyVerify` of `ConjunctiveBooleanQueryMemNP.lean`.
private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hinst : PolyDecodable MinimumDistanceBinaryLinearCodeInstance :=
    polyDecodable_prod (polyDecodable_list (polyDecodable_list polyDecodable_bool))
      (polyDecodable_prod (polyDecodable_list polyDecodable_bool) polyDecodable_nat)
  have hcert : PolyDecodable Certificate :=
    polyDecodable_prod (polyDecodable_list polyDecodable_bool)
      (polyDecodable_prod polyDecodable_nat (polyDecodable_list (polyDecodable_prod
        polyDecodable_bool (polyDecodable_list
          (polyDecodable_prod polyDecodable_bool polyDecodable_bool)))))
  have h := combine Bool.and (combine Bool.and (hinst _ hX) (hcert _ hW)) (polyCheckRaw hX hW)
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode, verify]

/-! ### The certificate is short -/

/-- A bit string that decodes as a list of lists of bits is its encoding. -/
private theorem rows_eq_of_decode {x : List Bool} {rows : List (List Bool)}
    (h : bitDecode x = some rows) : x = bitEncode rows := by
  obtain ⟨bs, rfl, hf⟩ := (bitDecode_list_iff x rows).mp h
  clear h
  change _ = ((rows.map bitEncode).map delimit).flatten
  congr 1
  induction hf with
  | nil => rfl
  | cons hba _ ih => simp only [List.map_cons, ih, ← bits_eq_of_decode hba]

private theorem length_bitEncode_rows (rows : List (List Bool)) (m : ℕ)
    (h : ∀ row ∈ rows, row.length = m) :
    (bitEncode rows).length = rows.length * (6 * m + 1) := by
  change (((rows.map bitEncode).map delimit).flatten).length = _
  induction rows with
  | nil => simp
  | cons row rows ih =>
    simp only [List.map_cons, List.flatten_cons, List.length_append, length_delimit,
      length_bitEncode_bits, List.length_cons]
    rw [ih fun r hr => h r (List.mem_cons_of_mem _ hr), h row List.mem_cons_self]
    ring

private theorem length_bitEncode_pairs (ps : List (Bool × Bool)) :
    (bitEncode ps).length = 9 * ps.length := by
  change (((ps.map bitEncode).map delimit).flatten).length = _
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have hp : (bitEncode p).length = 4 := rfl
    simp only [List.map_cons, List.flatten_cons, List.length_append, length_delimit,
      List.length_cons, hp, ih]
    ring

private theorem length_bitEncode_entries (E : List Entry) (m : ℕ)
    (h : ∀ e ∈ E, e.2.length = m) : (bitEncode E).length = E.length * (18 * m + 7) := by
  change (((E.map bitEncode).map delimit).flatten).length = _
  induction E with
  | nil => simp
  | cons e E ih =>
    have he : (bitEncode e).length = 9 * m + 3 := by
      have h₁ : (bitEncode e.1).length = 1 := rfl
      change (delimit (bitEncode e.1) ++ bitEncode e.2).length = _
      rw [List.length_append, length_delimit, length_bitEncode_pairs, h e List.mem_cons_self, h₁]
      ring
    simp only [List.map_cons, List.flatten_cons, List.length_append, length_delimit,
      List.length_cons, he]
    rw [ih fun e' he' => h e' (List.mem_cons_of_mem _ he')]
    ring

/-- **The certificate is short.** On an encoding `x` of a well-formed instance, the certificate
of a vector has at most `11 |x| + 4` bits. -/
private theorem length_certificateOf_le {x : List Bool}
    {i : MinimumDistanceBinaryLinearCodeInstance} (hx : bitDecode x = some i) (hw : WellFormed i)
    (v : Fin i.1.length → ZMod 2) :
    (bitEncode (certificateOf i v)).length ≤ 11 * x.length + 4 := by
  obtain ⟨rows, y, K⟩ := i
  obtain ⟨Rp, r₁, rfl, hRp, hr₁⟩ := decoded_pair_parts hx
  obtain ⟨Yp, Kp, rfl, hYp, hKp⟩ := decoded_pair_parts hr₁
  have eK : decodeNat Kp = K := Option.some.inj hKp
  obtain ⟨⟨hrow, -⟩, -⟩ := hw
  dsimp only at hrow v ⊢
  rw [rows_eq_of_decode hRp, bits_eq_of_decode hYp]
  have hmask := length_bitEncode_bits (List.ofFn fun r => toBit (v r))
  have hE := length_bitEncode_entries (List.ofFn fun r : Fin rows.length =>
    (toBit (v r), List.ofFn fun c : Fin y.length =>
      (toBit (runSum (rows, y, K) v r c), toBit (runSum (rows, y, K) v (r + 1) c))))
    y.length (by simp)
  have hslack : (bitEncode (K - (List.ofFn fun r => toBit (v r)).count true)).length ≤
      Kp.length + 1 := by
    change (encodeNat _).length ≤ _
    rw [BinaryNatEncoding.length_encodeNat]
    calc (K - _).size ≤ K.size := Nat.size_le_size (Nat.sub_le _ _)
      _ = (FramedCNF.normalizeNat Kp).length := by
        rw [FramedCNF.normalizeNat_eq_encode_decode, BinaryNatEncoding.length_encodeNat, eK]
      _ ≤ Kp.length + 1 := FramedCNF.length_normalizeNat_le Kp
  have hrows := length_bitEncode_rows rows y.length hrow
  have hy := length_bitEncode_bits y
  simp only [List.length_ofFn] at hmask hE
  change (delimit (bitEncode (List.ofFn fun r => toBit (v r))) ++
    (delimit (bitEncode (K - (List.ofFn fun r => toBit (v r)).count true)) ++
      bitEncode (List.ofFn fun r : Fin rows.length =>
        (toBit (v r), List.ofFn fun c : Fin y.length =>
          (toBit (runSum (rows, y, K) v r c),
            toBit (runSum (rows, y, K) v (r + 1) c)))))).length ≤ _
  simp only [List.length_append, length_delimit, hmask, hE, hrows, hy]
  nlinarith

/-- **MINIMUM DISTANCE OF A BINARY LINEAR CODE belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem minimumDistanceBinaryLinearCode_mem_NP :
    minimumDistanceBinaryLinearCodeDec ∈ Cslib.Complexity.NP := by
  classical
  -- The case split follows `conjunctiveBooleanQuery_mem_NP` of `ConjunctiveBooleanQueryMemNP.lean`.
  refine ⟨Polynomial.C 11 * Polynomial.X + Polynomial.C 4, verify, polyVerify, fun x => ?_⟩
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  cases hx : bitDecode (α := MinimumDistanceBinaryLinearCodeInstance) x with
  | none =>
    simp [minimumDistanceBinaryLinearCodeDec, hx, verify_of_decode_none_left hx]
  | some i =>
    simp only [minimumDistanceBinaryLinearCodeDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, v, hv0, hvK, hvA⟩
      refine ⟨bitEncode (certificateOf i v), length_certificateOf_le hx hw v, ?_⟩
      rw [verify_of_decode hx (bitDecode_bitEncode _)]
      exact check_complete hw hv0 hvK hvA
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify_of_decode_none_right hw] at hv
      | some T =>
        rw [verify_of_decode hx hw] at hv
        exact check_sound hv

end MetaMathlibExt.Complexity.NPComplete.MinimumDistanceBinaryLinearCode
