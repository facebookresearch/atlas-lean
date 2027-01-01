/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Basic
import Mathlib.Tactic

/-!
# Prefix certificates for a binary transposition layer

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Definition 5.2 and error models, pp. 132–134. Vadhan measures the fraction of coordinates
where words disagree. The neighboring-transposition channel and its exact report-specific charge
are proved here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.IsolatedPrefixSwapCharges

/-- **Script of effective disjoint transpositions on binary columns.** Each pair records
the original and reported bit at one position. Equal columns may be passed over for free.
Two adjacent opposite mismatches may be exchanged at cost one, after which neither site is reused.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Definition 5.2 and error models, pp. 132–134. Vadhan measures the fraction of coordinates
where words disagree. This one-layer adjacent-swap script and its effective charge are defined
here. -/
inductive Script : ℕ → List (Bool × Bool) → Prop where
  | nil : Script 0 []
  | keep {k L} (b : Bool) : Script k L → Script k ((b,b)::L)
  | swap {k L} (b : Bool) : Script k L → Script (k+1) ((b,!b)::(!b,b)::L)

/-- **Prefix record of an aligned binary pair.** At each cut record the number of ones
in the original prefix minus the number in the reported prefix. The initial balance is zero
unless a different starting balance is supplied.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Definition 5.2 and error models, pp. 132–134. Vadhan compares aligned coordinates. The
running signed imbalance for the transposition test is defined here. -/
def cuts (L : List (Bool × Bool)) (start : ℤ := 0) : List ℤ :=
  match L with
  | [] => []
  | p::tail =>
    let z := start+(if p.1 then 1 else 0)-(if p.2 then 1 else 0)
    z::cuts tail z

/-- **Isolated cut charges ending in balance.** Read zero entries for free; a nonzero
entry must be followed immediately by a zero and consumes one unit. The partial charge
is undefined for two consecutive nonzero cuts or a nonzero final cut.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Definition 5.2 and error models, pp. 132–134. Vadhan considers bounded corruption of words.
This partial charge on prefix records is defined here. -/
def charge : List ℤ → Option ℕ
  | [] => some 0
  | z::zs => if z=0 then charge zs else match zs with
    | 0::rest => (charge rest).map (·+1)
    | _ => none

/-- **Prefix charges exactly recognize the cost of a disjoint swap report.** For every
aligned pair of binary words and natural budget used, a script of exactly that many
effective swaps exists precisely when the prefix record has that defined charge. Thus
every effective script uses the same number of swaps, computable from the aligned original
and reported words.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Definition 5.2 and error models, pp. 132–134. Vadhan studies Hamming substitutions instead.
The exact transposition recognizer for a specified output is proved here. -/
theorem recognize (L : List (Bool × Bool)) (k : ℕ) : Script k L ↔ charge (cuts L)=some k := by
  have zero (L : List ℤ) : charge (0::L)=charge L := by
    cases L with
    | nil => rfl
    | cons a L =>
      cases a with
      | ofNat m => cases m <;> rfl
      | negSucc => rfl
  constructor
  · intro h; induction h with
    | nil => rfl
    | keep b h ih => cases b <;> simpa [cuts,zero] using ih
    | swap b h ih => cases b <;> simp [cuts,charge,ih]
  · induction L using List.twoStepInduction generalizing k with
    | nil => intro h; change some 0=some k at h; obtain rfl := Option.some.inj h; exact .nil
    | singleton a =>
      rcases a with ⟨b,c⟩; cases b <;> cases c <;>
        simp only [cuts,Bool.false_eq_true,↓reduceIte,add_zero,sub_self,charge,Option.some.injEq,
          zero_sub,Int.reduceNeg,neg_eq_zero,one_ne_zero,reduceCtorEq,IsEmpty.forall_iff,
          zero_add,sub_zero] <;>
        rintro rfl <;> exact .keep _ .nil
    | cons_cons a b L ih ih' =>
      rcases a with ⟨u,v⟩; rcases b with ⟨s,t⟩; intro h
      by_cases eq : u=v
      · subst v; apply Script.keep; apply ih'; cases u <;> simpa [cuts,zero] using h
      · cases u <;> cases v <;> cases s <;> cases t <;>
          simp only [cuts,Bool.false_eq_true,↓reduceIte,add_zero,sub_self,charge,not_true_eq_false,
            zero_sub,Int.reduceNeg,zero_add,sub_zero,neg_eq_zero,one_ne_zero,reduceCtorEq,
            Int.reduceSub,neg_add_cancel,Option.map_eq_some_iff,not_false_eq_true,
            Bool.true_eq_false,Int.reduceAdd] at h eq
        all_goals rcases h with ⟨m,hm,rfl⟩; exact Script.swap _ (ih _ hm)

end MathlibExt.InformationTheory.IsolatedPrefixSwapCharges
