/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.StanleyStembridge.Hessenberg

/-!
# Inverse boundaries of a Hessenberg cut

The cut is extended by the sentinel `n` past the last vertex. Its first passage above a
threshold is the cardinality of its initial segment of values below or equal to that threshold.
-/

namespace StanleyStembridge.Hessenberg

/-- Extend a cut to natural indices, with constant sentinel `n` from index `n` onwards. -/
@[expose] public def value {n : ℕ} (e : Hessenberg n) (i : ℕ) : ℕ :=
  if h : i < n then e.cut ⟨i, h⟩ else n

/-- On a vertex, the extended value equals the cut. -/
@[simp] public theorem value_val {n : ℕ} (e : Hessenberg n) (i : Fin n) : e.value i = e.cut i := by
  simp [value, i.isLt]

/-- Extended cuts are bounded by the input index. -/
public theorem value_le_index {n : ℕ} (e : Hessenberg n) (i : ℕ) : e.value i ≤ i := by
  unfold value
  split
  · exact e.bound _
  · omega

/-- Extended cuts are nondecreasing even across the sentinel. -/
public theorem monotone_value {n : ℕ} (e : Hessenberg n) : Monotone e.value := by
  intro a b hab
  simp only [value]
  split_ifs with ha hb hb
  · exact e.mono (show (⟨a, ha⟩ : Fin n) ≤ ⟨b, hb⟩ from hab)
  · exact (e.bound _).trans ha.le
  · omega
  · exact le_rfl

/-- Number of vertices at which the cut is at most `t`. -/
@[expose] public def above {n : ℕ} (e : Hessenberg n) (t : ℕ) : ℕ :=
  (Finset.univ.filter fun k : Fin n => e.cut k ≤ t).card

/-- The first-passage boundary is at most `n`. -/
public theorem above_le {n : ℕ} (e : Hessenberg n) (t : ℕ) : e.above t ≤ n := by
  simpa [above] using Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun k => e.cut k ≤ t)

/-- For `t < n`, precisely the indices strictly less than `above t` have cut value at most `t`. -/
public theorem value_le_iff {n : ℕ} {e : Hessenberg n} {t i : ℕ} (ht : t < n) :
    e.value i ≤ t ↔ i < e.above t := by
  by_cases hi : i < n
  · let S := Finset.univ.filter fun k : Fin n => e.cut k ≤ t
    have hS (j : Fin n) : j ∈ S ↔ e.cut j ≤ t := by simp [S]
    have hl (a b : Fin n) (h : a ≤ b) (hb : b ∈ S) : a ∈ S :=
      (hS a).mpr ((e.mono h).trans ((hS b).mp hb))
    simpa only [value, hi, ↓reduceDIte, above, S] using
      (hS ⟨i, hi⟩).symm.trans (mem_initial_iff (i := ⟨i, hi⟩) hl)
  · have hle : e.above t ≤ i := (e.above_le t).trans (by omega)
    simp [value, hi, ht.not_ge, hle]

/-- First vertex index whose cut value is at least `v`, or `n` if there is no such vertex.
In particular, `start 0 = 0`. -/
@[expose] public def start {n : ℕ} (e : Hessenberg n) (v : ℕ) : ℕ :=
  if v = 0 then 0 else e.above (v - 1)

/-- Below a target at most `n`, the indices whose value is less than that target form the
initial segment ending at `start`. -/
public theorem value_lt_iff {n : ℕ} {e : Hessenberg n} {v i : ℕ} (hv : v ≤ n) :
    e.value i < v ↔ i < e.start v := by
  by_cases hz : v = 0
  · simp [start, hz]
  · have he := value_le_iff (e := e) (i := i) (t := v - 1) (by omega)
    simp [start, hz]
    omega

/-- Every attained cut value is fixed as an index. This is the block-clique or parabolic
boundary condition in zero-based conjugate Hessenberg coordinates. -/
@[expose] public def Parabolic {n : ℕ} (e : Hessenberg n) : Prop := ∀ k, e.value (e.cut k) = e.cut k

end StanleyStembridge.Hessenberg
