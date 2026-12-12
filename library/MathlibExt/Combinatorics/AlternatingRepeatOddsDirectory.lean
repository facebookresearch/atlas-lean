/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Alternating-arity directory repeat odds

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, static bucket hashing, p. 67. Vadhan discusses static address collisions. The alternating
repeat design with label-dependent retention and its single load constraint are derived here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.AlternatingRepeatOddsDirectory
open Finset

/-- **Two logged repeat-label odds on successive edges in a directory ring.**
At even and odd sites $i$ the log loads are $a_i,b_i$ and the log retention factors
are $e_i,f_i$. Draw each sample independently with probabilities proportional to
the endpoint loads. Weight reports by a positive factor depending only on the
repeated label. On the first edge condition on a two-to-one repeated-label pattern,
on the next on three-to-one. No absolute reporting frequencies survive.
The last even entry, at $n$, duplicates entry zero.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, static bucket hashing, p. 67. Vadhan uses buckets for static hashing. The two repeat
arities and their logged conditional readings are defined here. -/
def readout (a b e f : ℕ → ℝ) (i : ℕ) :=
  (e i-f i+(a i-b i),f i-e (i+1)+2*(b i-a (i+1)))

/-- **One alternating load contrast is exactly all that the repeat odds fix.**
Consider at least one pair of positions. Real log loads correspond to arbitrary
positive loads, without a normalization constraint. For proposed log loads there is
a cyclic log-efficiency fit precisely when the odd-minus-even log-load sum agrees,
equivalently the products of the odd/even ratios agree. Once feasible, every fit is
fixed by the first even log efficiency. Report its full prefix reconstruction with
that arbitrary initial value, including both the even and odd positions.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, static bucket hashing, p. 67. Vadhan considers hash buckets. The single observable load
contrast and full prefix reconstruction for the alternating comparison ring are proved here. -/
theorem fits (n : ℕ) (a b e f A B : ℕ → ℝ) (nonempty : 0 < n)
    (wrap : a n = a 0 ∧ e n = e 0 ∧ A n = A 0) :
    let da := fun i ↦ A i-a i; let db := fun i ↦ B i-b i
    let step := fun i ↦ da i+db i-2*da (i+1)
    let pref := fun i ↦ ∑ k∈range i,step k
    let ok := fun E F ↦ E n=E 0 ∧ ∀ i<n,readout a b e f i=readout A B E F i
    ((∃ E F,ok E F) ↔ (∑ i∈range n,(B i-A i))=∑ i∈range n,(b i-a i)) ∧
      ∀ E F,ok E F ↔ pref n=0 ∧ ∃ c : ℝ, (∀ i≤n,E i=e i+c+pref i) ∧
        ∀ i<n,F i=f i+c+pref i+da i-db i := by
  intro da db step pref ok
  have complete E F : ok E F ↔ pref n=0 ∧ ∃ c : ℝ, (∀ i≤n,E i=e i+c+pref i) ∧
      ∀ i<n,F i=f i+c+pref i+da i-db i := by
    constructor
    · rintro ⟨cycle,obs⟩
      have recE i (hi : i<n) : E (i+1)-e (i+1)=E i-e i+step i := by
        have z := obs i hi; simp only [readout,Prod.mk.injEq] at z; dsimp [step,da,db]; linarith
      have path i (hi : i≤n) : E i=e i+(E 0-e 0)+pref i := by
        induction i with
        | zero => simp [pref]
        | succ i ih => have h := ih (by omega); have s := recE i (by omega)
                       dsimp only [pref]; rw [sum_range_succ]; dsimp only [pref] at h; linarith
      have endp := path n le_rfl; rw [cycle,wrap.2.1] at endp
      refine ⟨by linarith,E 0-e 0,path,?_⟩; intro i hi; have s := path i hi.le
      have z := (Prod.mk.inj (obs i hi)).1; dsimp only [da,db,readout] at *; linarith
    · rintro ⟨closed,c,even,odd⟩
      refine ⟨?_,?_⟩
      · rw [even n le_rfl,even 0 nonempty.le,wrap.2.1,closed]; simp [pref]
      · intro i hi; have next : pref (i+1)=pref i+step i := sum_range_succ _ i
        simp only [readout,Prod.mk.injEq,even i hi.le,even (i+1) hi,odd i hi,next,step,da,db]
        constructor <;> ring
  refine ⟨?_,complete⟩
  have total : pref n=(∑ i∈range n,(B i-A i))-(∑ i∈range n,(b i-a i)) := by
    have wrapD : da n=da 0 := by dsimp [da]; rw [wrap.1,wrap.2.2]
    have zero := sum_range_sub da n; rw [wrapD,sub_self] at zero
    dsimp only [pref,step]; rw [←Finset.sum_sub_distrib]
    calc
      _ = (∑ i∈range n,((B i-A i)-(b i-a i)))-2*(∑ i∈range n,(da (i+1)-da i)) := by
        rw [Finset.mul_sum,←Finset.sum_sub_distrib]; apply sum_congr rfl; intro i _
        dsimp [da,db]; ring
      _ = _ := by rw [zero]; ring
  constructor
  · rintro ⟨E,F,h⟩; have z := ((complete E F).mp h).1; linarith only [z,total]
  · intro eq; refine ⟨fun i ↦ e i+0+pref i,fun i ↦ f i+0+pref i+da i-db i,?_⟩
    exact (complete _ _).mpr ⟨by linarith only [total,eq],0,fun _ _ ↦ rfl,fun _ _ ↦ rfl⟩

end MathlibExt.Combinatorics.AlternatingRepeatOddsDirectory
