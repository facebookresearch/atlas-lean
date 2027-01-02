/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic

namespace MetaMathlibExt.MockSeriesWalk
open PowerSeries
noncomputable section

local notation "S" => PowerSeries ℤ
local notation "Op" => ℕ × ℤ × Bool

@[expose] public def shifted (f : ℕ → ℤ) (d n : ℕ) := if d≤n then f (n-d) else 0
@[expose] public def spec (q : Op) (v w : ℕ → ℤ) (n : ℕ) := if q.2.2 then
  w n+q.2.1*shifted w q.1 n=v n else v n+q.2.1*shifted v q.1 n=w n

-- Use the defining equations of the factors and walks in OnoPlane and OnoWatson.
variable (lin : Op → S) (hlin : ∀ q, lin q = 1 + X ^ q.1 * C q.2.1)
include hlin

private lemma coeffLin (v : S) (q : Op) (n : ℕ) : coeff n (v*lin q)=
    coeff n v+q.2.1*shifted (fun i => coeff i v) q.1 n := by
  rw [hlin,mul_add,mul_one,map_add,←mul_assoc,coeff_mul_C,coeff_mul_X_pow']
  exact congrArg (_+·) (mul_comm ..)

variable (walk : (ℕ → Op) → ℕ → S) (hzero : ∀ ops, walk ops 0 = 1)
    (hstep : ∀ ops k, walk ops (k + 1) = walk ops k *
      (if (ops k).2.2 then (lin (ops k)).invOfUnit 1 else lin (ops k)))
include hzero hstep

private lemma walkEq (H K : ℕ) (ops : ℕ → Op) (t : ℕ → ℕ → ℤ)
    (init : ∀ n ≤ H, t 0 n = if n = 0 then 1 else 0)
    (good : ∀ k < K, 0 < (ops k).1 ∧ ∀ n ≤ H, spec (ops k) (t k) (t (k + 1)) n) :
    ∀ k≤K,∀ n≤H,coeff n (walk ops k)=t k n := by
  intro k; induction k with
  | zero => intro _ n hh; rw [hzero,coeff_one,init n hh]
  | succ k ih =>
    intro hk n hn; have old:=ih (by omega); obtain ⟨hd,law⟩:=good k (by omega)
    cases flag:(ops k).2.2 with
    | false =>
      rw [hstep,flag]; simp only [Bool.false_eq_true,ite_false]; rw [coeffLin lin hlin]
      have e:=law n hn; simp only [spec,flag,Bool.false_eq_true,ite_false] at e
      rw [old _ hn]; unfold shifted at *; split <;> rename_i hv
      · dsimp only; rw [old (n-(ops k).1) (by omega)]; simpa only [hv,ite_true] using e
      · simpa only [hv,ite_false] using e
    | true =>
      have oneC : constantCoeff (lin (ops k))=1 := by
        simp [hlin,map_add,map_mul,map_pow,zero_pow (Nat.ne_of_gt hd)]
      have back : walk ops (k+1)*lin (ops k)=walk ops k := by
        rw [hstep,flag]; simp only [ite_true]; rw [mul_assoc,invOfUnit_mul _ _ oneC,mul_one]
      induction n using Nat.strong_induction_on with
      | ind n inat =>
        have z:=congrArg (coeff n) back; rw [coeffLin lin hlin,old _ hn] at z
        have e:=law n hn; simp only [spec,flag,ite_true] at e; unfold shifted at e z
        split at z <;> rename_i hz
        · rw [ite_eq_left hz] at e; dsimp only at z
          rw [inat (n-(ops k).1) (by omega) (by omega)] at z; linarith
        · rw [ite_eq_right hz] at e; linarith

-- The three tables check their rows in two blocks of twelve and a final shorter block.
@[expose] public def checkedRow (H : ℕ) (ops : ℕ → Op) (t : ℕ → ℕ → ℤ) (k : ℕ) : Prop :=
  ∀ b : Fin (H + 1), 0 < (ops k).1 ∧ spec (ops k) (t k) (t (k + 1)) b.val

public lemma walkEqOfChecks (H K : ℕ) (ops : ℕ → Op) (t : ℕ → ℕ → ℤ)
    (init : ∀ n : Fin (H + 1), t 0 n.val = if n.val = 0 then 1 else 0)
    (first : ∀ a : Fin 12, checkedRow H ops t (0 + a.val))
    (second : ∀ a : Fin 12, checkedRow H ops t (12 + a.val))
    (last : ∀ a : Fin (K - 24), checkedRow H ops t (24 + a.val)) :
    ∀ k ≤ K, ∀ n ≤ H, coeff n (walk ops k) = t k n := by
  apply walkEq lin hlin walk hzero hstep H K ops t (fun n hn => init ⟨n, by omega⟩)
  intro j hj
  have row : checkedRow H ops t j := by
    by_cases h : j < 12
    · simpa using first ⟨j, h⟩
    by_cases h' : j < 24
    · simpa only [Nat.add_sub_of_le (show 12 ≤ j by omega)] using second ⟨j - 12, by omega⟩
    simpa only [Nat.add_sub_of_le (show 24 ≤ j by omega)] using last ⟨j - 24, by omega⟩
  exact ⟨(row 0).1, fun n hn => (row ⟨n, by omega⟩).2⟩

end
end MetaMathlibExt.MockSeriesWalk
