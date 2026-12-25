/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# The compressed word problem for free groups in polynomial time
-/
module

public import CSLibExt.Computability.Complexity.FreeGroupSLP.Basic
public import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.FreeGroupSLP.Decide
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolyTime.Arithmetic
import CSLibExt.Computability.Complexity.StraightLine.Equality
import CSLibExt.Computability.Complexity.StraightLine.PrefixSuffixPolyTime

/-!
# The compressed word problem for free groups in polynomial time

Deciding whether a straight-line program over the free group on `ℕ` evaluates to the identity is
computable in polynomial time, on the canonical bitstring encodings.
-/

@[expose] public section

namespace Cslib.Complexity.FreeGroupSLP

open Cslib.Complexity.StraightLine MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.PolyRaw

/-! ### The longest common prefix -/

/-- The input of `lcpSearch`: a grammar and two rules. -/
private abbrev LcpIn := Grammar × ℕ × ℕ

private theorem polyRaw_prefixEq :
    PolyRaw (fun q : LcpIn × ℕ => prefixEq q.1.1 q.1.2.1 q.1.2.2 q.2) := by
  have hp := comp (f := fun q : LcpIn × ℕ => (q.1.1, q.1.2.1, q.2))
    (pair (comp fst fst) (pair (comp (comp fst snd) fst) snd)) (polyRaw_addCut true)
  have hq := comp (pair (comp hp fst) (pair (comp (comp fst snd) snd) snd)) (polyRaw_addCut true)
  exact comp (pair (comp hq fst) (pair (comp hp snd) (comp hq snd))) polyRaw_eval_eq

private theorem polyRaw_searchStep :
    PolyRaw (fun p : LcpIn × (ℕ × ℕ) => searchStep p.1.1 p.1.2.1 p.1.2.2 p.2) := by
  have hlo : PolyRaw (fun p : LcpIn × (ℕ × ℕ) => p.2.1) := comp snd fst
  have hhi : PolyRaw (fun p : LcpIn × (ℕ × ℕ) => p.2.2) := comp snd snd
  have hmid := natDiv (natAdd (natAdd hlo hhi) (const 1)) (const 2)
  have htest := comp (pair fst hmid) polyRaw_prefixEq
  exact (ite (lt hlo hhi) (ite htest (pair hmid hhi) (pair hlo (natSub hmid (const 1)))) snd).congr
    fun p => by simp only [searchStep, decide_eq_true_eq]

private theorem iterate_searchStep_le (G : Grammar) (a b m : ℕ) : ∀ t : ℕ,
    ((searchStep G a b)^[t] (0, m)).1 ≤ m ∧ ((searchStep G a b)^[t] (0, m)).2 ≤ m
  | 0 => ⟨Nat.zero_le _, le_rfl⟩
  | t + 1 => by
    obtain ⟨h₁, h₂⟩ := iterate_searchStep_le G a b m t
    rw [Function.iterate_succ_apply']
    generalize (searchStep G a b)^[t] (0, m) = s at h₁ h₂
    unfold searchStep
    split_ifs <;> constructor <;> simp only [h₁, h₂] <;> omega

private theorem polyRaw_lcpSearch : PolyRaw (fun q : LcpIn => lcpSearch q.1 q.2.1 q.2.2) := by
  have hlens : PolyRaw (fun q : LcpIn => lens q.1) := comp fst polyRaw_lens
  have ha := comp (pair hlens (comp snd fst)) (getD 0)
  have hb := comp (pair hlens (comp snd snd)) (getD 0)
  have hm : PolyRaw (fun q : LcpIn => min ((lens q.1).getD q.2.1 0) ((lens q.1).getD q.2.2 0)) :=
    (ite (le ha hb) ha hb).congr fun q => by simp [min_def]
  have hl := cons (const true)
    (comp hm (of_nat MetaMathlibExt.ComplexityTheory.PolyTime.sizeUnary))
  have h := iterate_ctx (g := fun q : LcpIn => searchStep q.1 q.2.1 q.2.2) (pair (const 0) hm) hl
    polyRaw_searchStep
  obtain ⟨r, hr⟩ := length_bound hm
  exact (comp (h (Polynomial.C 3 * r + 1) fun q t _ => by
    obtain ⟨h₁, h₂⟩ := iterate_searchStep_le q.1 q.2.1 q.2.2
      (min ((lens q.1).getD q.2.1 0) ((lens q.1).getD q.2.2 0)) t
    have h₃ := (length_encode_nat_mono h₁).trans (hr q)
    have h₄ := (length_encode_nat_mono h₂).trans (hr q)
    rw [length_encode_prod]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_one]
    omega) fst).congr fun q => by simp [lcpSearch]

/-! ### Reduced products and factors -/

private theorem polyRaw_mulStep :
    PolyRaw (fun q : Grammar × (ℕ × ℕ) × ℕ × ℕ => mulStep q.1 q.2.1 q.2.2) := by
  have hA : PolyRaw (fun q : Grammar × (ℕ × ℕ) × ℕ × ℕ => q.2.1) := comp snd fst
  have hB : PolyRaw (fun q : Grammar × (ℕ × ℕ) × ℕ × ℕ => q.2.2) := comp snd snd
  have hc := comp (pair fst (pair (comp hA snd) (comp hB fst))) polyRaw_lcpSearch
  have hlens : PolyRaw (fun q : Grammar × (ℕ × ℕ) × ℕ × ℕ => lens q.1) := comp fst polyRaw_lens
  have hi := natSub (comp (pair hlens (comp hA fst)) (getD 0)) hc
  have hj := natSub (comp (pair hlens (comp hB fst)) (getD 0)) hc
  have hp := comp (pair fst (pair (pair (comp hA fst) hi) (pair (comp hB fst) hj))) polyRaw_addJoin
  have hq := comp (pair (comp hp fst) (pair (pair (comp hB snd) hj) (pair (comp hA snd) hi)))
    polyRaw_addJoin
  exact pair (comp hq fst) (pair (comp hp snd) (comp hq snd))

private theorem polyRaw_back {β : Type} [MetaMathlibExt.BitstringEncoding β] (d : β) :
    PolyRaw (fun q : List β × ℕ => back q.1 q.2 d) :=
  (ite (le snd (comp fst length)) (comp (pair fst (natSub (comp fst length) snd)) (getD d))
    (const d)).congr fun q => by simp only [back, decide_eq_true_eq]

private theorem polyRaw_code : PolyRaw code :=
  (natAdd (natMul (const 2) fst) (ite snd (const 0) (const 1))).congr fun x => by
    cases h : x.2 <;> simp [code, h]

private theorem polyRaw_factorPair :
    PolyRaw (fun q : List (ℕ × ℕ) × Grammar × Factor => factorPair q.1 q.2.1 q.2.2) := by
  have hG : PolyRaw (fun q : List (ℕ × ℕ) × Grammar × Factor => q.2.1) := comp snd fst
  have hx : PolyRaw (fun q : List (ℕ × ℕ) × Grammar × Factor => q.2.2.1) := comp (comp snd snd) fst
  have hr : PolyRaw (fun q : List (ℕ × ℕ) × Grammar × Factor => q.2.2.2.1) :=
    comp (comp (comp snd snd) snd) fst
  have hs : PolyRaw (fun q : List (ℕ × ℕ) × Grammar × Factor => q.2.2.2.2) :=
    comp (comp (comp snd snd) snd) snd
  have hX := comp (pair fst hx) (polyRaw_back ((0, 0) : ℕ × ℕ))
  have hrule {f : List (ℕ × ℕ) × Grammar × Factor → Bool} (hf : PolyRaw f) :
      PolyRaw (fun q => [(code (q.2.2.1, f q), 1)]) :=
    singleton (pair (comp (pair hx hf) polyRaw_code) (const 1))
  have hs' : PolyRaw (fun q : List (ℕ × ℕ) × Grammar × Factor => !q.2.2.2.2) :=
    (boolOp (fun a _ => !a) hs (const true)).congr fun _ => rfl
  have hn := comp hG length
  exact (ite hr (pair hG (ite hs hX (pair (comp hX snd) (comp hX fst))))
    (pair (append (append hG (singleton (hrule hs))) (singleton (hrule hs')))
      (pair hn (natAdd hn (const 1))))).congr fun q => rfl

/-! ### The loop -/

private theorem polyRaw_evStep :
    PolyRaw (fun x : State × (Bool × Factor) => evStep x.1 x.2) := by
  have hG : PolyRaw (fun x : State × (Bool × Factor) => x.1.1) := comp fst fst
  have hR : PolyRaw (fun x : State × (Bool × Factor) => x.1.2.1) := comp (comp fst snd) fst
  have hX : PolyRaw (fun x : State × (Bool × Factor) => x.1.2.2) := comp (comp fst snd) snd
  have hf := comp (pair hR (pair hG (comp snd snd))) polyRaw_factorPair
  have hm := comp (pair (comp hf fst) (pair hX (comp hf snd))) polyRaw_mulStep
  exact ite (comp snd fst) (pair (comp hm fst) (pair hR (comp hm snd)))
    (pair hG (pair (append hR (singleton hX)) (const (0, 0))))

private theorem polyRaw_events : PolyRaw events :=
  listFlatMap (h := fun p : Program => p) PolyRaw.id
    (append (listMap (f := fun (_ : Program × List Factor) f => (true, f)) snd
      (pair (const true) snd)) (const [(false, (0, false, false))]))

/-- **The compressed word problem for free groups is polynomial-time.** Deciding whether a
straight-line program over the free group on `ℕ` evaluates to the identity is computable in
polynomial time, on the canonical bitstring encodings.

Source: M. Lohrey, *Word problems and membership problems on compressed words*, SIAM Journal on
Computing 35(5) (2006), 1210–1240 (not read; unverified), for the result; the proof is derived
here. -/
theorem polyRaw_value_eq_one : PolyRaw (fun p : Program => decide (value p = 1)) := by
  obtain ⟨q, hq⟩ := exists_state_bound
  have hst := foldl_of_le (c := fun _ : Program => initState) (l := events)
    (f := fun x : State × (Bool × Factor) => evStep x.1 x.2) (const _) polyRaw_events polyRaw_evStep
    q hq
  have hX := comp (comp (pair (comp (comp hst snd) fst) (const 1)) (polyRaw_back ((0, 0) : ℕ × ℕ)))
    fst
  exact (eqNat (comp (pair (comp (comp hst fst) polyRaw_lens) hX) (getD 0)) (const 0)).congr
    isOne_eq

end Cslib.Complexity.FreeGroupSLP
