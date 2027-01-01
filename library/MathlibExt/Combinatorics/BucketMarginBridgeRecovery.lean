/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Recoverable keys in two bucket-sum tables

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, static dictionary example, pp. 66–67; §3.6, Problem 3.6, pp. 75–76. Vadhan treats
collision avoidance and asks about signed stream counters. Recovering an individual additive edge
weight from observed bucket sums is a different deterministic question derived here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.BucketMarginBridgeRecovery
open Finset
variable {K V : Type*} [Fintype K] [DecidableEq V]

/-- **Signed bucket margin.** Each key has a tail bucket and a head bucket. Add its real
weight into its tail's margin and subtract it from its head's. For two disjoint tables this
just negates the second table. Multiple keys may use the same endpoints.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, static dictionary example, pp. 66–67; §3.6, Problem 3.6, pp. 75–76. The textbook's
dictionary uses hashed addresses. These linear bucket sums describe a different observation of
key weights. -/
noncomputable def margin (a b : K → V) (w : K → ℝ) (v : V) :=
  (∑ e, if a e=v then w e else 0)-(∑ e, if b e=v then w e else 0)

/-- **Cut readout of a bridge key.** In a finite pair of bucket tables, suppose one
chosen key points out of a vertex set and every other key has both ends on the same side.
Then the sum of the observed margins inside equals exactly that key's weight. This applies
also to signed weights and does not require that the other weights are known.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, static dictionary example, pp. 66–67; §3.6, Problem 3.6, pp. 75–76. Vadhan asks for
signed counters in a frequency sketch. This deterministic isolation by a bucket cut is derived
here. -/
theorem bridge (a b : K → V) (w : K → ℝ) (T : Finset V) (k : K)
    (out : a k ∈ T ∧ b k ∉ T) (only : ∀ j, j ≠ k → (a j ∈ T ↔ b j ∈ T)) :
    (∑ v ∈ T,margin a b w v)=w k := by
  classical
  unfold margin; rw [sum_sub_distrib,sum_comm,sum_comm (s := T) (t := univ),← sum_sub_distrib]
  rw [sum_eq_single k]
  · simp [out.1,out.2]
  · intro j _ ne; by_cases h : a j ∈ T
    · simp [h,(only j ne).mp h]
    · simp [h,mt (only j ne).mpr h]
  · simp

/-- **Signed edge steps.** `Route a b o i z` says that some walk from the bucket $o$ to the bucket
$i$ has coefficient vector $z$, built inductively: the empty walk stays at $o$ with the zero
vector; a forward step along a key $e$ with $a(e)=i$ moves to $b(e)$ and adds one to the
coefficient of $e$; a reverse step along $e$ with $b(e)=i$ moves to $a(e)$ and subtracts one from
the coefficient of $e$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, static dictionary example, pp. 66–67; §3.6, Problem 3.6, pp. 75–76. The source computes
sketches from signed contributions. For a closed route, this walk certificate gives a null
perturbation of the weights; it is derived here. -/
inductive Route [DecidableEq K] (a b : K → V) (o : V) : V → (K → ℝ) → Prop
  | start : Route a b o o (fun _ ↦ 0)
  | forward {i z} (e : K) : Route a b o i z → a e=i →
      Route a b o (b e) (fun j ↦ z j+if j=e then 1 else 0)
  | reverse {i z} (e : K) : Route a b o i z → b e=i →
      Route a b o (a e) (fun j ↦ z j-if j=e then 1 else 0)

/-- **Cycle obstruction to individual recovery.** Let finitely many keys have tail buckets $a$ and
head buckets $b$, let $z$ be the coefficient vector of a closed signed route from a bucket $o$
back to $o$, and let $k$ be a key with $z_k\ne0$. Then for every real weight table $w$ (signs
allowed) there is a real weight table $w'$ with the same signed margin as $w$ at every bucket and
$w'_k\ne w_k$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, static dictionary example, pp. 66–67; §3.6, Problem 3.6, pp. 75–76. The source's
streaming exercise uses a different random statistic. This exact ambiguity for additive bucket
margins is derived here. -/
theorem obstruct [DecidableEq K] (a b : K → V) (o : V) (z : K → ℝ) (k : K)
    (walk : Route a b o o z) (used : z k ≠ 0) (w : K → ℝ) :
    ∃ w' : K → ℝ, margin a b w'=margin a b w ∧ w' k ≠ w k := by
  classical
  have add (p q : K → ℝ) (v : V) :
      margin a b (fun e ↦ p e+q e) v=margin a b p v+margin a b q v := by
    unfold margin; simp_rw [ite_add_zero,sum_add_distrib]; ring
  let δ := fun (i v : V) ↦ if i=v then (1:ℝ) else 0
  have single (g : K → V) (e : K) (v : V) (w : ℝ) :
      (∑ j, if g j=v then (if j=e then w else 0) else 0) = if g e=v then w else 0 := by
    rw [sum_eq_single e]; · simp
    · intro j _ ne; simp [ne]
    · simp
  have unit (e : K) (v : V) : margin a b (fun j ↦ if j=e then 1 else 0) v=δ (a e) v-δ (b e) v := by
    unfold margin; rw [single,single]
  have negunit (e : K) (v : V) : margin a b (fun j ↦ -(if j=e then 1 else 0)) v=
      -(δ (a e) v-δ (b e) v) := by
    unfold margin; simp_rw [show ∀ j : K, -(if j=e then (1:ℝ) else 0) =
      if j=e then -1 else 0 by intro j; split_ifs <;> ring]; rw [single,single]
    dsimp [δ]; split_ifs <;> ring
  have flow {i p} (r : Route a b o i p) (v : V) : margin a b p v=δ o v-δ i v := by
    induction r with
    | start => simp [margin]
    | forward e _ src ih => rw [add,unit,src,ih]; ring
    | reverse e _ src ih => simp_rw [sub_eq_add_neg]; rw [add,negunit,src,ih]; ring
  -- The witness is `w + z`: a closed route has zero margin at every bucket.
  refine ⟨fun e ↦ w e+z e,funext (fun v ↦ by rw [add,flow walk,sub_self,add_zero]),?_⟩
  simpa using used

end MathlibExt.Combinatorics.BucketMarginBridgeRecovery
