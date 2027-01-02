/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.KeyTheorems.PHCollapse
public import CSLibExt.Computability.Complexity.PolynomialEncoding.FlatMapRange
import CSLibExt.Computability.Complexity.Karp.CardinalitySubsetSum
import CSLibExt.Computability.Complexity.BoolClosure

/-!
# Unary indices for the Norinori construction

We generate rows, columns and their labels with loops whose counters are unary. Division
is only needed for positive divisors. Enumerating both candidate quotient and remainder
keeps all the intermediate counters bounded by the dividend.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.Norinori.Code

open MetaMathlibExt BitstringEncoding ComplexityTheory Computability
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polySize)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse renaming Bits → Word
open MetaMathlibExt.Complexity.NPComplete.CardinalitySubsetSum (polyFramedLength)

abbrev zeros (n : ℕ) := List.replicate n false

def Unary (f : Word → ℕ) := IsPolyTime fun x => zeros (f x)

namespace Unary

variable {a b : Word → ℕ}

theorem enc (ha : Unary a) : IsPolyTime fun x => encodeNat (a x) := by
  have h := (IsPolyTime.comp ha polyFramedLength).comp polyFirstFrame
  have cut (w : Word) : firstFrame (delimit w) = w := by simpa using firstFrame_delimit w []
  simpa only [Function.comp_def, zeros, List.length_replicate, cut] using h

private theorem repeatZeros (m n : ℕ) :
    (List.range m).flatMap (fun _ => zeros n) = zeros (m * n) := by
  induction m with
  | zero => simp [zeros]
  | succ m ih =>
    rw [List.range_succ, List.flatMap_append, ih, Nat.succ_mul]
    simp [zeros]

theorem mul (ha : Unary a) (hb : Unary b) : Unary fun x => a x * b x := by
  simpa only [repeatZeros, Unary] using
    (polyFlatMapRange (n := a) (f := fun x _ => zeros (b x)) ha (polyAfterFrame.comp hb))

private theorem pick {l : List ℕ} (nd : l.Nodup) (k : ℕ) (g : ℕ → Word) :
    (l.flatMap fun t => if t = k then g t else []) = if k ∈ l then g k else [] := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.nodup_cons] at nd
    rw [List.flatMap_cons, ih nd.2]
    by_cases h : a = k
    · subst a; simp [nd.1]
    · simp [h, Ne.symm h]

private def collect (g : ℕ → ℕ → ℕ) (m n : ℕ) :=
  (List.range (m + 1)).flatMap fun q => (List.range (m + 1)).flatMap fun r =>
    if decide (q * n + r = m) && decide (r < n) then zeros (g q r) else []

private theorem collect_eq (g : ℕ → ℕ → ℕ) (m n : ℕ) (hn : 0 < n) :
    collect g m n = zeros (g (m / n) (m % n)) := by
  have cond (q r : ℕ) : q * n + r = m ∧ r < n ↔ q = m / n ∧ r = m % n := by
    constructor
    · rintro ⟨rfl, hr⟩
      rw [Nat.mul_comm q, Nat.mul_add_div hn, Nat.mul_add_mod, Nat.div_eq_of_lt hr,
        Nat.mod_eq_of_lt hr, Nat.add_zero]
      exact ⟨rfl, rfl⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨by rw [Nat.mul_comm, Nat.div_add_mod], Nat.mod_lt _ hn⟩
  have inner (q : ℕ) : ((List.range (m + 1)).flatMap fun r =>
      if decide (q * n + r = m) && decide (r < n) then zeros (g q r) else []) =
      if q = m / n then zeros (g q (m % n)) else [] := by
    simp only [Bool.and_eq_true, decide_eq_true_eq, cond]
    by_cases e : q = m / n
    · simp only [e, true_and, ite_true]
      rw [pick List.nodup_range (m % n) (fun r => zeros (g (m / n) r)),
        ite_eq_left (List.mem_range.mpr (Nat.lt_succ_of_le (Nat.mod_le _ _)))]
    · simp [e]
  unfold collect
  simp only [inner]
  rw [pick List.nodup_range (m / n) (fun q => zeros (g q (m % n))),
    ite_eq_left (List.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_self _ _)))]

private theorem polyCollect (ha : Unary a) (hb : Unary b) (hpos : ∀ x, 0 < b x)
    (g : ℕ → ℕ → ℕ) (hg : ∀ {q r : Word → ℕ}, Unary q → Unary r → Unary (fun x => g (q x) (r x))) :
    Unary fun x => g (a x / b x) (a x % b x) := by
  have h : IsPolyTime fun x => collect g (a x) (b x) := by
    unfold collect
    have limit : Unary fun x => a x + 1 := by
      simpa only [Unary, zeros, List.replicate_add] using polyAppend ha (polyConst (zeros 1))
    apply polyFlatMapRange (n := fun x => a x + 1) limit
    apply polyFlatMapRange (n := fun x => a (afterFrame x) + 1) (polyAfterFrame.comp limit)
    let ctx := afterFrame ∘ afterFrame
    have hc : IsPolyTime ctx := polyAfterFrame.comp polyAfterFrame
    have hr : Unary fun x => (firstFrame x).length := by
      simpa [Unary, zeros, Function.comp_def] using polyFirstFrame.comp (polySize Polynomial.X)
    have hq : Unary fun x => (firstFrame (afterFrame x)).length := polyAfterFrame.comp hr
    have hn : Unary fun x => b (ctx x) := hc.comp hb
    have hm : Unary fun x => a (ctx x) := hc.comp ha
    have dividend : Unary fun x => (firstFrame (afterFrame x)).length * b (ctx x) +
        (firstFrame x).length := by
      simpa only [Unary, zeros, List.replicate_add, Function.comp_def] using
        polyAppend (hq.mul hn) hr
    have test := IsPolyTime.combine Bool.and (polyNatEq dividend.enc hm.enc)
      (polyNatLt hr.enc hn.enc)
    simp only [decode_encodeNat] at test
    exact polyIte test (hg hq hr) (polyConst [])
  simpa only [Unary, fun x => collect_eq g (a x) (b x) (hpos x)] using h

theorem div (ha : Unary a) (hb : Unary b) (hpos : ∀ x, 0 < b x) : Unary fun x => a x / b x :=
  polyCollect ha hb hpos (fun q _ => q) (fun hq _ => hq)

theorem mod (ha : Unary a) (hb : Unary b) (hpos : ∀ x, 0 < b x) : Unary fun x => a x % b x :=
  polyCollect ha hb hpos (fun _ r => r) (fun _ hr => hr)

-- A bounded argument allows any fixed finite table, in particular the tile label maps.
theorem table (ha : Unary a) (f : ℕ → ℕ) (n : ℕ) (bound : ∀ x, a x < n) :
    Unary fun x => f (a x) := by
  have aux (k : ℕ) : Unary fun x => if a x < k then f (a x) else 0 := by
    induction k with
    | zero => simpa only [Nat.not_lt_zero, ite_false, Unary] using polyConst (zeros 0)
    | succ k ih =>
      have update := polyIte (polyNatEq ha.enc (polyConst (encodeNat k)))
        (polyConst (zeros (f k))) ih
      simp only [decode_encodeNat] at update
      unfold Unary
      convert update using 2 with x
      simp only [decide_eq_true_eq]
      split_ifs <;> first | rfl | omega | congr 2
  simpa only [bound, ite_true] using aux n

end Unary
end MetaMathlibExt.Complexity.NPComplete.Norinori.Code
