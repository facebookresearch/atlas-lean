/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.AscendingNaplesPaddedPaths
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Order.Interval.Finset.Nat
import all MathlibExt.Combinatorics.Enumerative.AscendingNaplesPaddedPaths
import all MathlibExt.Combinatorics.Enumerative.AscendingNaplesPath
import all MathlibExt.Combinatorics.Enumerative.DescendingNaplesPaddedDyckWord

/-! # A recurrence for ascending k-Naples parking functions

Carvalho, Harris, Rojas Kirby, Tripeny and Vindas-Meléndez (2024, Theorem 3) count the weakly
increasing $k$-Naples parking functions of length $n$, and those starting with $1$, by a
recurrence in $k$. The proof follows theirs, through lattice paths. By
`isNaplesParkingFunction_iff_of_monotone` and the bijection behind
`ascendingNaplesCount_eq_card_dyckPath`, these parking functions correspond to the lattice paths
of $2n$ steps that end at height $0$ with a Down step, never go below $-k$, and, whenever they are
below $0$, rise above $0$ within $2k$ steps; those starting with $1$ correspond to the paths that
start with an Up step.

A path of this kind for $k$ that is not one for $k - 1$ has a first stretch of exactly $2k$ steps
that starts at height $0$ and never rises above $0$. Cutting the path at that stretch gives a path
of the kind for $k - 1$, the reflection of a Dyck path of semilength $k$, and a path of the kind
for $k$ that starts with an Up step, and gluing such triples back together inverts the cut. The
recurrence holds for every $n$ (`ascendingNaplesCount_recurrence_of_one_le`), and the source's
form with the hypothesis $k + 1 \le n$ follows from it.

## Main results

* `ascendingNaplesOneCount`: the number $U_{n,k}$ of weakly increasing $k$-Naples parking
  functions of length $n$ whose first entry is $1$.
* `ascendingNaplesCount_recurrence_of_one_le`: the recurrences for $I_{n,k}$ and $U_{n,k}$, for
  every length $n$.
* `ascendingNaplesCount_recurrence`: the same recurrences in the source's range $1 \le k \le n - 1$.
-/

namespace MetaMathlibExt

@[expose] public section

/-- **Number of ascending $k$-Naples parking functions starting with $1$.** For natural numbers
$n$ and $k$, $U_{n,k}$ is the number of weakly increasing $k$-Naples parking functions
$(a_1, \dots, a_n)$ of length $n$ with $a_1 = 1$; in particular $U_{0,k} = 0$.

Source: J. P. Carvalho, P. E. Harris, G. Rojas Kirby, N. Tripeny and A. R. Vindas Meléndez,
*Enumerating k-Naples Parking Functions through Catalan Objects*, INTEGERS 24 (2024),
Article A44, Theorem 3. -/
public def ascendingNaplesOneCount (n k : ℕ) : ℕ :=
  ((Fintype.piFinset fun _ : Fin n => Finset.Icc 1 n).filter fun α =>
    (∀ i j : Fin n, i ≤ j → α i ≤ α j) ∧ IsNaplesParkingFunction k α ∧
      ∃ i : Fin n, i.val = 0 ∧ α i = 1).card

end

namespace ascendingNaplesCount_recurrence

open DyckStep

local notation "H" => dyckStepHeight

private theorem count_U_add_count_D (l : List DyckStep) : l.count U + l.count D = l.length := by
  induction l with
  | nil => simp
  | cons s l ih => cases s <;> simp <;> omega

private theorem ht_of_le {l : List DyckStep} {j : ℕ} (h : l.length ≤ j) :
    H l j = H l l.length := by
  simp [dyckStepHeight, List.take_of_length_le h]

private theorem ht_succ_of_get {l : List DyckStep} {j : ℕ} {s : DyckStep} (h : l[j]? = some s) :
    H l (j + 1) = H l j + (if s = U then 1 else -1) := by
  rw [dyckStepHeight, dyckStepHeight, List.take_add_one, h]
  cases s <;> simp [List.count_append] <;> omega

private theorem ht_succ_cases (l : List DyckStep) (j : ℕ) :
    H l (j + 1) = H l j + 1 ∨ H l (j + 1) = H l j - 1 ∨ H l (j + 1) = H l j := by
  cases hj : l[j]? with
  | none =>
    right; right
    have hl : l.length ≤ j := by simpa using hj
    rw [ht_of_le hl, ht_of_le (by omega)]
  | some s =>
    rw [ht_succ_of_get hj]
    cases s
    · simp
    · simp; omega

private theorem ht_succ_le (l : List DyckStep) (j : ℕ) : H l (j + 1) ≤ H l j + 1 := by
  rcases ht_succ_cases l j with h | h | h <;> omega

private theorem le_ht_succ (l : List DyckStep) (j : ℕ) : H l j - 1 ≤ H l (j + 1) := by
  rcases ht_succ_cases l j with h | h | h <;> omega

private theorem ht_le_add (l : List DyckStep) (a d : ℕ) : H l (a + d) ≤ H l a + d := by
  induction d with
  | zero => simp
  | succ d ih => have := ht_succ_le l (a + d); rw [← Nat.add_assoc]; push_cast; omega

private theorem ht_ge_sub (l : List DyckStep) (a d : ℕ) : H l a - d ≤ H l (a + d) := by
  induction d with
  | zero => simp
  | succ d ih => have := le_ht_succ l (a + d); rw [← Nat.add_assoc]; push_cast; omega

private theorem even_ht_add {l : List DyckStep} {j : ℕ} (h : j ≤ l.length) : Even (H l j + j) := by
  have hc := count_U_add_count_D (l.take j)
  rw [List.length_take, Nat.min_eq_left h] at hc
  refine ⟨((l.take j).count U : ℤ), ?_⟩
  rw [dyckStepHeight]; omega

private theorem ht_take (l : List DyckStep) (a t : ℕ) : H (l.take a) t = H l (min t a) := by
  simp [dyckStepHeight, List.take_take]

private theorem ht_drop {l : List DyckStep} {a : ℕ} (ha : a ≤ l.length) (t : ℕ) :
    H (l.drop a) t = H l (a + t) - H l a := by
  have h := dyckStepHeight_append (l.take a) (l.drop a) (a + t)
  rw [List.take_append_drop, List.length_take, Nat.min_eq_left ha, ht_take,
    Nat.min_eq_right (by omega), Nat.add_sub_cancel_left] at h
  omega

private def swap : DyckStep → DyckStep
  | U => D
  | D => U

private theorem map_swap_swap (l : List DyckStep) : (l.map swap).map swap = l := by
  induction l with
  | nil => rfl
  | cons s l ih => cases s <;> simp_all [swap]

private theorem count_map_swap (l : List DyckStep) (s : DyckStep) :
    (l.map swap).count (swap s) = l.count s := by
  induction l with
  | nil => simp
  | cons x l ih => cases x <;> cases s <;> simp_all [swap]

private theorem ht_swap (l : List DyckStep) (t : ℕ) : H (l.map swap) t = - H l t := by
  rw [dyckStepHeight, dyckStepHeight, ← List.map_take]
  have h1 := count_map_swap (l.take t) U
  have h2 := count_map_swap (l.take t) D
  simp only [swap] at h1 h2
  rw [h1, h2]; ring

/-- Every time the height is negative, it becomes positive within `2 * k` further steps. -/
private def Rec (k : ℕ) (l : List DyckStep) : Prop :=
  ∀ j, 0 < j → j ≤ l.length → H l j < 0 →
    ∃ t, j < t ∧ t ≤ j + 2 * k ∧ t ≤ l.length ∧ 0 < H l t

/-- The step words of the lattice paths of ascending `k`-Naples parking functions of length `n`. -/
private structure Good (k n : ℕ) (l : List DyckStep) : Prop where
  length : l.length = 2 * n
  final : H l l.length = 0
  floor : ∀ j, -(k : ℤ) ≤ H l j
  last : ∀ s, l.getLast? = some s → s = D
  recover : Rec k l

/-- A stretch of `2 * k` steps from height `0` at step `a` that never rises above `0`. -/
private def Start (k : ℕ) (l : List DyckStep) (a : ℕ) : Prop :=
  H l a = 0 ∧ a + 2 * k ≤ l.length ∧ ∀ t, a < t → t ≤ a + 2 * k → H l t ≤ 0

private theorem Good.mono {k n : ℕ} {l : List DyckStep} (h : Good (k - 1) n l) : Good k n l where
  length := h.length
  final := h.final
  floor j := by
    have := h.floor j
    have : ((k - 1 : ℕ) : ℤ) ≤ k := by exact_mod_cast Nat.sub_le k 1
    omega
  last := h.last
  recover j hj hjl hneg := by
    obtain ⟨t, h1, h2, h3, h4⟩ := h.recover j hj hjl hneg
    exact ⟨t, h1, by omega, h3, h4⟩

private theorem exists_zero_before {l : List DyckStep} {j : ℕ} (hj : H l j < 0) :
    ∃ s, s < j ∧ H l s = 0 ∧ H l (s + 1) = -1 ∧ ∀ t, s < t → t ≤ j → H l t < 0 := by
  classical
  have hP : 0 ≤ H l (Nat.findGreatest (fun s => 0 ≤ H l s) j) :=
    Nat.findGreatest_spec (P := fun s => 0 ≤ H l s) (Nat.zero_le j) (by simp)
  have hle : Nat.findGreatest (fun s => 0 ≤ H l s) j ≤ j := Nat.findGreatest_le j
  have hneg : ∀ t, Nat.findGreatest (fun s => 0 ≤ H l s) j < t → t ≤ j → H l t < 0 :=
    fun t h1 h2 => by simpa using Nat.findGreatest_is_greatest h1 h2
  set s := Nat.findGreatest (fun s => 0 ≤ H l s) j
  have hsj : s < j := by
    rcases Nat.lt_or_eq_of_le hle with h | h
    · exact h
    · rw [h] at hP; omega
  have h1 := hneg (s + 1) (by omega) (by omega)
  have h2 := le_ht_succ l s
  exact ⟨s, hsj, by omega, by omega, hneg⟩

private theorem start_of_long {k : ℕ} {l : List DyckStep} {s : ℕ} (hk : 1 ≤ k) (hrec : Rec k l)
    (hs : H l s = 0) (hs1 : H l (s + 1) < 0) (hlen : s + 1 ≤ l.length)
    (hlong : ∀ t, s < t → t < s + 2 * k → H l t ≤ 0) : Start k l s := by
  obtain ⟨t₀, h1, h2, h3, h4⟩ := hrec (s + 1) (by omega) hlen hs1
  have ht₀ : s + 2 * k ≤ t₀ := by
    by_contra hc
    have := hlong t₀ (by omega) (by omega)
    omega
  have hlast : H l (s + 2 * k) ≤ 0 := by
    by_contra hc
    obtain ⟨a, ha⟩ := even_ht_add (l := l) (j := s + 2 * k) (by omega)
    obtain ⟨b, hb⟩ := even_ht_add (l := l) (j := s) (by omega)
    have hprev := hlong (s + 2 * k - 1) (by omega) (by omega)
    have hstep := ht_succ_le l (s + 2 * k - 1)
    rw [show s + 2 * k - 1 + 1 = s + 2 * k by omega] at hstep
    push_cast at ha hb
    omega
  refine ⟨hs, by omega, fun t ht1 ht2 => ?_⟩
  rcases Nat.lt_or_eq_of_le ht2 with h | h
  · exact hlong t ht1 h
  · rw [h]; exact hlast

private theorem start_before {k : ℕ} {l : List DyckStep} {j : ℕ} (hk : 1 ≤ k) (hrec : Rec k l)
    (hjl : j ≤ l.length) (hj : H l j < 0)
    (hwin : ∀ t, j < t → t + 1 < j + 2 * k → H l t ≤ 0) : ∃ s < j, Start k l s := by
  obtain ⟨s, hsj, hs0, hs1, hneg⟩ := exists_zero_before hj
  refine ⟨s, hsj, start_of_long hk hrec hs0 (by omega) (by omega) fun t h1 h2 => ?_⟩
  by_cases htj : t ≤ j
  · exact (hneg t h1 htj).le
  · exact hwin t (by omega) (by omega)

private theorem start_before_deep {k : ℕ} {l : List DyckStep} {j : ℕ} (hk : 1 ≤ k)
    (hrec : Rec k l) (hjl : j ≤ l.length) (hj : H l j ≤ -(k : ℤ)) : ∃ s < j, Start k l s := by
  obtain ⟨s, hsj, hs0, hs1, hneg⟩ := exists_zero_before (l := l) (j := j) (by omega)
  refine ⟨s, hsj, start_of_long hk hrec hs0 (by omega) (by omega) fun t h1 h2 => ?_⟩
  by_cases htj : t ≤ j
  · exact (hneg t h1 htj).le
  · have hd := ht_ge_sub l s (j - s)
    rw [Nat.add_sub_cancel' hsj.le] at hd
    have hu := ht_le_add l j (t - j)
    rw [Nat.add_sub_cancel' (by omega : j ≤ t)] at hu
    omega

private theorem ht_succ_of_lt {l : List DyckStep} {j : ℕ} (h : j < l.length) :
    H l (j + 1) = H l j + 1 ∨ H l (j + 1) = H l j - 1 := by
  rw [ht_succ_of_get (List.getElem?_eq_getElem h)]
  cases l[j]
  · simp
  · simp; omega

/-- A reflected Dyck word of semilength `k`: `2 * k` steps from height `0` back to `0`, never
above `0`. -/
private def IsDip (k : ℕ) (E : List DyckStep) : Prop :=
  E.length = 2 * k ∧ H E E.length = 0 ∧ ∀ t, H E t ≤ 0

private theorem IsDip.floor {k : ℕ} {E : List DyckStep} (hE : IsDip k E) (t : ℕ) :
    -(k : ℤ) ≤ H E t := by
  obtain ⟨hlen, hfin, -⟩ := hE
  by_cases ht : t ≤ E.length
  · have h1 := ht_ge_sub E 0 t
    have h2 := ht_le_add E t (E.length - t)
    rw [Nat.add_sub_cancel' ht, hfin] at h2
    simp only [dyckStepHeight_zero, zero_add] at h1
    omega
  · rw [ht_of_le (by omega), hfin]; omega

private theorem IsDip.one {k : ℕ} (hk : 1 ≤ k) {E : List DyckStep} (hE : IsDip k E) :
    H E 1 = -1 := by
  obtain ⟨hlen, -, hle⟩ := hE
  have := ht_succ_of_lt (l := E) (j := 0) (by omega)
  have := hle 1
  simp only [dyckStepHeight_zero, zero_add, zero_sub] at *
  omega

private theorem ht_glue {A E B : List DyckStep} (hA : H A A.length = 0) (hE : H E E.length = 0)
    (t : ℕ) : H (A ++ E ++ B) t =
      if t ≤ A.length then H A t
      else if t ≤ A.length + E.length then H E (t - A.length)
      else H B (t - A.length - E.length) := by
  rw [List.append_assoc, dyckStepHeight_append, dyckStepHeight_append]
  split_ifs with h1 h2
  · rw [Nat.sub_eq_zero_of_le h1, Nat.zero_sub]; simp
  · rw [ht_of_le (by omega), hA, Nat.sub_eq_zero_of_le (by omega : t - A.length ≤ E.length)]
    simp
  · rw [ht_of_le (by omega : A.length ≤ t), hA, ht_of_le (by omega : E.length ≤ t - A.length), hE]
    simp

private theorem head_one {B : List DyckStep} (hB : B.head? = some U) : H B 1 = 1 := by
  have h : B[0]? = some U := by rwa [← List.head?_eq_getElem?]
  rw [ht_succ_of_get h]; simp

private theorem good_last {k n : ℕ} {A : List DyckStep} (hA : Good k n A) (hne : A ≠ []) :
    H A (A.length - 1) = 1 := by
  have hpos : 0 < A.length := List.length_pos_iff.mpr hne
  have hget : A[A.length - 1]? = some D := by
    obtain ⟨s, hs⟩ : ∃ s, A.getLast? = some s := Option.isSome_iff_exists.mp
      (by rw [List.getLast?_isSome]; exact hne)
    have := hA.last s hs
    rw [← List.getLast?_eq_getElem?, hs, this]
  have := ht_succ_of_get hget
  rw [Nat.sub_add_cancel hpos, hA.final] at this
  simp at this; omega

section Glue

variable {k i m : ℕ} {A E B : List DyckStep}

private theorem glue_good (hk : 1 ≤ k) (hA : Good (k - 1) i A) (hE : IsDip k E)
    (hB : Good k m B) (hB1 : B.head? = some U) : Good k (i + k + m) (A ++ E ++ B) := by
  have hBne : B ≠ [] := by rintro rfl; simp at hB1
  have hBlen : 1 ≤ B.length := List.length_pos_iff.mpr hBne
  have hA0 := hA.final
  have hE0 := hE.2.1
  have hEl := hE.1
  have hAl := hA.length
  have hBl := hB.length
  refine ⟨by simp; omega, ?_, fun t => ?_, fun s hs => ?_, ?_⟩
  · rw [dyckStepHeight_full_append, dyckStepHeight_full_append, hA0, hE0, hB.final]; simp
  · rw [ht_glue hA0 hE0]
    split_ifs
    · have := hA.floor t
      have : ((k - 1 : ℕ) : ℤ) ≤ k := by exact_mod_cast Nat.sub_le k 1
      omega
    · exact hE.floor _
    · exact hB.floor _
  · rw [List.getLast?_append] at hs
    obtain ⟨x, hx⟩ : ∃ x, B.getLast? = some x := Option.isSome_iff_exists.mp
      (by rw [List.getLast?_isSome]; exact hBne)
    rw [hx] at hs
    simp only [Option.some_or, Option.some.injEq] at hs
    exact hs ▸ hB.last x hx
  · intro j hj hjl hneg
    rw [ht_glue hA0 hE0] at hneg
    simp only [List.length_append] at hjl
    split_ifs at hneg with h1 h2
    · obtain ⟨t, ht1, ht2, ht3, ht4⟩ := hA.recover j hj h1 hneg
      refine ⟨t, ht1, by omega, by simp; omega, ?_⟩
      rw [ht_glue hA0 hE0, ite_eq_left ht3]; exact ht4
    · refine ⟨A.length + E.length + 1, by omega, by omega, by simp; omega, ?_⟩
      rw [ht_glue hA0 hE0, ite_eq_right (by omega), ite_eq_right (by omega),
        show A.length + E.length + 1 - A.length - E.length = 1 by omega, head_one hB1]
      omega
    · obtain ⟨t, ht1, ht2, ht3, ht4⟩ :=
        hB.recover (j - A.length - E.length) (by omega) (by omega) hneg
      refine ⟨t + A.length + E.length, by omega, by omega, by simp; omega, ?_⟩
      rw [ht_glue hA0 hE0, ite_eq_right (by omega), ite_eq_right (by omega),
        show t + A.length + E.length - A.length - E.length = t by omega]
      exact ht4

private theorem glue_not_rec (hk : 1 ≤ k) (hA : Good (k - 1) i A) (hE : IsDip k E)
    (hB1 : B.head? = some U) : ¬ Rec (k - 1) (A ++ E ++ B) := by
  intro h
  have hBne : B ≠ [] := by rintro rfl; simp at hB1
  have hBlen : 1 ≤ B.length := List.length_pos_iff.mpr hBne
  have hA0 := hA.final
  have hE0 := hE.2.1
  have hEl := hE.1
  have hneg : H (A ++ E ++ B) (A.length + 1) < 0 := by
    rw [ht_glue hA0 hE0, ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left,
      hE.one hk]
    omega
  obtain ⟨t, ht1, ht2, ht3, ht4⟩ := h (A.length + 1) (by omega) (by simp; omega) hneg
  rw [ht_glue hA0 hE0, ite_eq_right (by omega), ite_eq_left (by omega)] at ht4
  have := hE.2.2 (t - A.length)
  omega

private theorem glue_start (hA : Good (k - 1) i A) (hE : IsDip k E) :
    Start k (A ++ E ++ B) A.length := by
  have hA0 := hA.final
  have hE0 := hE.2.1
  have hEl := hE.1
  refine ⟨?_, by simp; omega, fun t ht1 ht2 => ?_⟩
  · rw [ht_glue hA0 hE0, ite_eq_left le_rfl, hA0]
  · rw [ht_glue hA0 hE0, ite_eq_right (by omega), ite_eq_left (by omega)]
    exact hE.2.2 _

private theorem glue_start_min (hk : 1 ≤ k) (hA : Good (k - 1) i A) (hE : IsDip k E) {b : ℕ}
    (hb : Start k (A ++ E ++ B) b) : A.length ≤ b := by
  by_contra hlt
  push Not at hlt
  have hA0 := hA.final
  have hE0 := hE.2.1
  have hne : A ≠ [] := by rintro rfl; simp at hlt
  have hlast := good_last hA hne
  obtain ⟨hb0, -, hwin⟩ := hb
  rw [ht_glue hA0 hE0, ite_eq_left hlt.le] at hb0
  have hb1 : b + 1 < A.length := by
    by_contra hc
    rw [show b = A.length - 1 by omega] at hb0
    omega
  by_cases hfar : A.length - 1 ≤ b + 2 * k
  · have := hwin (A.length - 1) (by omega) hfar
    rw [ht_glue hA0 hE0, ite_eq_left (by omega)] at this
    omega
  · have hw1 := hwin (b + 1) (by omega) (by omega)
    rw [ht_glue hA0 hE0, ite_eq_left (by omega)] at hw1
    have hstep := ht_succ_of_lt (l := A) (j := b) (by omega)
    obtain ⟨t, ht1, ht2, ht3, ht4⟩ := hA.recover (b + 1) (by omega) (by omega) (by omega)
    have := hwin t (by omega) (by omega)
    rw [ht_glue hA0 hE0, ite_eq_left ht3] at this
    omega

end Glue

private theorem exists_start {k n : ℕ} (hk : 1 ≤ k) {l : List DyckStep} (hl : Good k n l)
    (hnot : ¬ Good (k - 1) n l) : ∃ a, Start k l a := by
  by_contra hno
  push Not at hno
  apply hnot
  refine ⟨hl.length, hl.final, fun j => ?_, hl.last, fun j hj hjl hneg => ?_⟩
  · by_contra hc
    push Not at hc
    have hjl : j ≤ l.length := by
      by_contra h
      rw [ht_of_le (by omega), hl.final] at hc
      omega
    obtain ⟨s, -, hs⟩ := start_before_deep hk hl.recover hjl (by omega)
    exact hno s hs
  · by_contra hc
    push Not at hc
    obtain ⟨s, -, hs⟩ := start_before hk hl.recover hjl hneg fun t h1 h2 => by
      by_cases htl : t ≤ l.length
      · exact hc t h1 (by omega) htl
      · rw [ht_of_le (by omega), hl.final]
    exact hno s hs

private theorem decompose {k n : ℕ} (hk : 1 ≤ k) {l : List DyckStep} (hl : Good k n l) {a : ℕ}
    (ha : Start k l a) (hmin : ∀ b < a, ¬ Start k l b) :
    ∃ i, a = 2 * i ∧ i + k < n ∧ Good (k - 1) i (l.take a) ∧
      IsDip k ((l.drop a).take (2 * k)) ∧ Good k (n - k - i) (l.drop (a + 2 * k)) ∧
      (l.drop (a + 2 * k)).head? = some U := by
  obtain ⟨ha0, halen, hwin⟩ := ha
  have hlen := hl.length
  have hfin := hl.final
  -- the step after `a` goes down, and the stretch ends with an up step after `a + 2 * k`
  have ha1 : H l (a + 1) = -1 := by
    have := hwin (a + 1) (by omega) (by omega)
    have := ht_succ_of_lt (l := l) (j := a) (by omega)
    omega
  obtain ⟨t₀, h1, h2, h3, h4⟩ := hl.recover (a + 1) (by omega) (by omega) (by omega)
  have ht₀ : t₀ = a + 2 * k + 1 := by
    by_contra hc
    have := hwin t₀ (by omega) (by omega)
    omega
  subst ht₀
  have hend : H l (a + 2 * k) = 0 := by
    have := hwin (a + 2 * k) (by omega) le_rfl
    have := ht_succ_le l (a + 2 * k)
    omega
  obtain ⟨r, hr⟩ := even_ht_add (l := l) (j := a) (by omega)
  rw [ha0] at hr
  have heven : a = 2 * (a / 2) := by omega
  refine ⟨a / 2, heven, by omega, ?_, ?_, ?_, ?_⟩
  · -- the part before the stretch
    have htake (t : ℕ) : H (l.take a) t = H l (min t a) := ht_take l a t
    have hlenA : (l.take a).length = a := by simp; omega
    refine ⟨by omega, by rw [hlenA, htake, Nat.min_self, ha0], fun t => ?_, fun s hs => ?_,
      fun j hj hjA hneg => ?_⟩
    · by_contra hc
      push Not at hc
      rw [htake] at hc
      have hk1 : ((k - 1 : ℕ) : ℤ) = k - 1 := by omega
      obtain ⟨b, hb, hsb⟩ := start_before_deep hk hl.recover (j := min t a) (by omega) (by omega)
      exact hmin b (by omega) hsb
    · have hne : l.take a ≠ [] := by rintro h; rw [h] at hs; simp at hs
      have hapos : 0 < a := by
        rw [← hlenA]; exact List.length_pos_iff.mpr hne
      have hget : l[a - 1]? = some s := by
        rw [List.getLast?_eq_getElem?, hlenA, List.getElem?_take_of_lt (by omega)] at hs
        exact hs
      cases s with
      | D => rfl
      | U =>
        exfalso
        have hstep := ht_succ_of_get hget
        rw [Nat.sub_add_cancel hapos, ha0] at hstep
        simp at hstep
        obtain ⟨b, hb, hsb⟩ := start_before hk hl.recover (j := a - 1) (by omega) (by omega)
          fun t h1 h2 => by
            rcases Nat.lt_or_eq_of_le (show a ≤ t by omega) with h | h
            · exact hwin t h (by omega)
            · rw [← h, ha0]
        exact hmin b (by omega) hsb
    · rw [htake, Nat.min_eq_left (by omega)] at hneg
      by_contra hc
      push Not at hc
      obtain ⟨b, hb, hsb⟩ := start_before hk hl.recover (j := j) (by omega) hneg fun t h1 h2 => by
        by_cases hta : t ≤ a
        · have := hc t h1 (by omega) (by omega)
          rwa [htake, Nat.min_eq_left hta] at this
        · exact hwin t (by omega) (by omega)
      exact hmin b (by omega) hsb
  · -- the stretch
    have hd (t : ℕ) : H ((l.drop a).take (2 * k)) t = H l (a + min t (2 * k)) := by
      rw [ht_take, ht_drop (by omega), ha0, sub_zero]
    refine ⟨by simp; omega, ?_, fun t => ?_⟩
    · rw [hd, show ((l.drop a).take (2 * k)).length = 2 * k by simp; omega, Nat.min_self, hend]
    · rw [hd]
      rcases Nat.eq_zero_or_pos (min t (2 * k)) with h | h
      · rw [h, Nat.add_zero, ha0]
      · exact hwin _ (by omega) (by omega)
  · -- the part after the stretch
    have hd (t : ℕ) : H (l.drop (a + 2 * k)) t = H l (a + 2 * k + t) := by
      rw [ht_drop (by omega), hend, sub_zero]
    have hlenB : (l.drop (a + 2 * k)).length = l.length - (a + 2 * k) := List.length_drop
    refine ⟨by omega, ?_, fun t => by rw [hd]; exact hl.floor _, fun s hs => ?_,
      fun j hj hjB hneg => ?_⟩
    · rw [hd, hlenB, Nat.add_sub_cancel' (by omega), hfin]
    · rw [List.getLast?_drop, ite_eq_right (by omega)] at hs
      exact hl.last s hs
    · rw [hd] at hneg
      obtain ⟨t, ht1, ht2, ht3, ht4⟩ := hl.recover (a + 2 * k + j) (by omega) (by omega) hneg
      refine ⟨t - (a + 2 * k), by omega, by omega, by omega, ?_⟩
      rw [hd, Nat.add_sub_cancel' (by omega)]
      exact ht4
  · rw [List.head?_drop]
    cases hs : l[a + 2 * k]? with
    | none => simp at hs; omega
    | some s =>
      cases s with
      | U => rfl
      | D =>
        have := ht_succ_of_get hs
        simp at this
        omega

private theorem take_append_drop_three (l : List DyckStep) (a c : ℕ) :
    l = l.take a ++ (l.drop a).take c ++ l.drop (a + c) := by
  rw [List.append_assoc, ← List.drop_drop, List.take_append_drop, List.take_append_drop]

/-- The step words of length `2 * n` satisfying `Good k n`. -/
private noncomputable def goodSet (k n : ℕ) : Finset (List DyckStep) := by
  classical
  exact ((Finset.univ : Finset (Fin (2 * n) → Bool)).image steps).filter (Good k n)

private theorem mem_image_steps {m : ℕ} {l : List DyckStep} (h : l.length = m) :
    l ∈ (Finset.univ : Finset (Fin m → Bool)).image steps := by
  subst h
  refine Finset.mem_image.mpr ⟨fun t => l[t.val] == U, Finset.mem_univ _, ?_⟩
  apply List.ext_getElem (by simp)
  intro t h1 h2
  simp only [steps, List.getElem_ofFn]
  cases l[t] <;> rfl

private theorem mem_goodSet {k n : ℕ} {l : List DyckStep} : l ∈ goodSet k n ↔ Good k n l := by
  classical
  unfold goodSet
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨mem_image_steps h.length, h⟩⟩

/-- The reflected Dyck words of semilength `k`. -/
private noncomputable def dipSet (k : ℕ) : Finset (List DyckStep) :=
  (Finset.univ : Finset {w : DyckWord // w.semilength = k}).image fun w => w.1.toList.map swap

private theorem mem_dipSet {k : ℕ} {E : List DyckStep} : E ∈ dipSet k ↔ IsDip k E := by
  unfold dipSet
  rw [Finset.mem_image]
  constructor
  · rintro ⟨⟨w, hw⟩, -, rfl⟩
    dsimp only
    have hl := w.two_mul_semilength_eq_length
    refine ⟨by simp; omega, ?_, fun t => ?_⟩
    · rw [List.length_map, ht_swap, dyckStepHeight_full_eq, w.count_U_eq_count_D]; simp
    · rw [ht_swap, dyckStepHeight]
      have := w.count_D_le_count_U t
      omega
  · rintro ⟨hlen, hfin, hle⟩
    have hc := count_U_add_count_D (E.map swap)
    have hfin' := ht_swap E E.length
    rw [hfin, neg_zero, ← List.length_map (f := swap), dyckStepHeight_full_eq] at hfin'
    let w : DyckWord := ⟨E.map swap, by omega, fun i => by
      have h1 := ht_swap E i
      have h2 := hle i
      simp only [dyckStepHeight] at h1 h2
      omega⟩
    refine ⟨⟨w, ?_⟩, Finset.mem_univ _, map_swap_swap E⟩
    change (E.map swap).count U = k
    rw [List.length_map] at hc
    omega

private theorem card_dipSet (k : ℕ) : (dipSet k).card = catalan k := by
  unfold dipSet
  rw [Finset.card_image_of_injective, Finset.card_univ,
    DyckWord.card_dyckWord_semilength_eq_catalan]
  intro w₁ w₂ h
  have h' := congrArg (List.map swap) h
  simp only [map_swap_swap] at h'
  exact Subtype.ext (DyckWord.ext h')

private def glue3 (x : List DyckStep × List DyckStep × List DyckStep) : List DyckStep :=
  x.1 ++ x.2.1 ++ x.2.2

private theorem card_filter_goodSet {k n : ℕ} (hk : 1 ≤ k) (P : List DyckStep → Prop)
    [DecidablePred P] (hP : ∀ A E B : List DyckStep, IsDip k E → (P (A ++ E ++ B) ↔ P A)) :
    ((goodSet k n).filter P).card = ((goodSet (k - 1) n).filter P).card +
      catalan k * ∑ i ∈ Finset.range (n - k + 1),
        ((goodSet (k - 1) i).filter P).card *
          ((goodSet k (n - k - i)).filter fun l => l.head? = some U).card := by
  classical
  set T : ℕ → Finset (List DyckStep × List DyckStep × List DyckStep) := fun i =>
    (goodSet (k - 1) i).filter P ×ˢ dipSet k ×ˢ
      (goodSet k (n - k - i)).filter fun l => l.head? = some U with hT
  have memT {i : ℕ} {x : List DyckStep × List DyckStep × List DyckStep} : x ∈ T i ↔
      (Good (k - 1) i x.1 ∧ P x.1) ∧ IsDip k x.2.1 ∧ Good k (n - k - i) x.2.2 ∧
        x.2.2.head? = some U := by
    simp only [hT, Finset.mem_product, Finset.mem_filter, mem_goodSet, mem_dipSet]
  have hsub : (goodSet (k - 1) n).filter P ⊆ (goodSet k n).filter P := by
    intro l hl
    rw [Finset.mem_filter, mem_goodSet] at hl ⊢
    exact ⟨hl.1.mono, hl.2⟩
  have hdiff : (goodSet k n).filter P \ (goodSet (k - 1) n).filter P =
      (Finset.range (n - k + 1)).biUnion fun i => (T i).image glue3 := by
    ext l
    simp only [Finset.mem_sdiff, Finset.mem_filter, mem_goodSet, Finset.mem_biUnion,
      Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨⟨hl, hPl⟩, hnot⟩
      have hex := exists_start hk hl fun h => hnot ⟨h, hPl⟩
      obtain ⟨i, hai, hik, hA, hE, hB, hB1⟩ :=
        decompose hk hl (Nat.find_spec hex) fun b hb => Nat.find_min hex hb
      have hl3 := take_append_drop_three l (Nat.find hex) (2 * k)
      refine ⟨i, by omega, (l.take (Nat.find hex), (l.drop (Nat.find hex)).take (2 * k),
        l.drop (Nat.find hex + 2 * k)), memT.mpr ⟨⟨hA, ?_⟩, hE, hB, hB1⟩, hl3.symm⟩
      rw [hl3, hP _ _ _ hE] at hPl
      exact hPl
    · rintro ⟨i, hi, x, hx, rfl⟩
      obtain ⟨⟨hA, hPA⟩, hE, hB, hB1⟩ := memT.mp hx
      have hBne : x.2.2 ≠ [] := by rintro h; rw [h] at hB1; simp at hB1
      have hm : 1 ≤ n - k - i := by
        have := hB.length
        have := List.length_pos_iff.mpr hBne
        omega
      have hg := glue_good hk hA hE hB hB1
      rw [show i + k + (n - k - i) = n by omega] at hg
      exact ⟨⟨hg, (hP _ _ _ hE).mpr hPA⟩, fun h => glue_not_rec hk hA hE hB1 h.1.recover⟩
  have hdisj : ∀ i ∈ Finset.range (n - k + 1), ∀ j ∈ Finset.range (n - k + 1), i ≠ j →
      Disjoint ((T i).image glue3) ((T j).image glue3) := by
    intro i _ j _ hij
    rw [Finset.disjoint_left]
    intro l hli hlj
    rw [Finset.mem_image] at hli hlj
    obtain ⟨x, hx, rfl⟩ := hli
    obtain ⟨y, hy, hxy⟩ := hlj
    obtain ⟨⟨hA, -⟩, hE, -, -⟩ := memT.mp hx
    obtain ⟨⟨hA', -⟩, hE', -, -⟩ := memT.mp hy
    have s1 : Start k (glue3 x) x.1.length := glue_start hA hE
    have s2 : Start k (glue3 x) y.1.length := hxy ▸ glue_start hA' hE'
    have h1 := glue_start_min hk hA hE s2
    have h2 := glue_start_min (B := y.2.2) hk hA' hE' (hxy ▸ s1)
    have := hA.length
    have := hA'.length
    omega
  have hinj (i : ℕ) : Set.InjOn glue3 (T i : Set _) := by
    intro x hx y hy hxy
    obtain ⟨⟨hA, -⟩, hE, -, -⟩ := memT.mp (Finset.mem_coe.mp hx)
    obtain ⟨⟨hA', -⟩, hE', -, -⟩ := memT.mp (Finset.mem_coe.mp hy)
    simp only [glue3, List.append_assoc] at hxy
    obtain ⟨h1, h2⟩ := List.append_inj hxy (by rw [hA.length, hA'.length])
    obtain ⟨h3, h4⟩ := List.append_inj h2 (by rw [hE.1, hE'.1])
    exact Prod.ext h1 (Prod.ext h3 h4)
  rw [← Finset.card_sdiff_add_card_eq_card hsub, hdiff, Finset.card_biUnion hdisj, add_comm]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.card_image_of_injOn (hinj i), hT, Finset.card_product, Finset.card_product,
    card_dipSet]
  ring

private theorem good_steps_iff {n k : ℕ} (p : Fin (2 * n) → Bool) :
    Good k n (steps p) ↔ IsKDyckPath n k p ∧ Recovery p k := by
  constructor
  · intro h
    refine ⟨⟨?_, fun j hj => ?_, fun i hi => ?_⟩, fun i hi hneg => ?_⟩
    · have := h.final
      rwa [length_steps, dyckStepHeight_steps] at this
    · have := h.floor j
      rwa [dyckStepHeight_steps] at this
    · have := h.last _ (getLast?_steps p i hi)
      cases hp : p i
      · rfl
      · rw [hp] at this; simp [stepEquiv] at this
    · rw [← dyckStepHeight_steps] at hneg
      obtain ⟨t, h1, h2, h3, h4⟩ := h.recover (i + 1) (by omega) (by simp; omega) hneg
      exact ⟨t, h1, h2, by simpa using h3, by rwa [← dyckStepHeight_steps]⟩
  · rintro ⟨⟨hfin, hfloor, hlast⟩, hrec⟩
    refine ⟨length_steps p, by rw [length_steps, dyckStepHeight_steps, hfin], fun j => ?_,
      fun s hs => ?_, fun j hj hjl hneg => ?_⟩
    · by_cases hj : j ≤ 2 * n
      · rw [dyckStepHeight_steps]; exact hfloor j hj
      · rw [ht_of_le (by simp; omega), length_steps, dyckStepHeight_steps, hfin]; simp
    · have hne : steps p ≠ [] := by rintro h; rw [h] at hs; simp at hs
      have hn : 0 < 2 * n := by simpa using List.length_pos_iff.mpr hne
      rw [getLast?_steps p ⟨2 * n - 1, by omega⟩ (by simp; omega),
        hlast ⟨2 * n - 1, by omega⟩ (by simp; omega)] at hs
      simp only [stepEquiv, Equiv.coe_fn_mk, Bool.false_eq_true, ite_false,
        Option.some.injEq] at hs
      exact hs.symm
    · rw [length_steps] at hjl
      rw [dyckStepHeight_steps] at hneg
      obtain ⟨t, h1, h2, h3, h4⟩ := hrec (j - 1) (by omega) (by rwa [Nat.sub_add_cancel hj])
      rw [Nat.sub_add_cancel hj] at h1 h2
      exact ⟨t, h1, h2, by simpa using h3, by rwa [dyckStepHeight_steps]⟩

private theorem steps_injective {m : ℕ} : Function.Injective (steps (m := m)) := by
  intro p q h
  have h' : (fun i => stepEquiv (p i)) = fun i => stepEquiv (q i) := List.ofFn_injective h
  funext t
  exact stepEquiv.injective (congrFun h' t)

private theorem head?_steps {m : ℕ} (p : Fin m → Bool) (hm : 0 < m) :
    (steps p).head? = some (stepEquiv (p ⟨0, hm⟩)) := by
  rw [List.head?_eq_getElem?]
  simp [steps, hm]

private theorem preferencePath_zero {n : ℕ} {α : Fin n → ℕ} (ha : ∀ i, 1 ≤ α i ∧ α i ≤ n)
    (hm : Monotone α) (hn : 0 < 2 * n) :
    preferencePath α ⟨0, hn⟩ = true ↔ ∃ i : Fin n, i.val = 0 ∧ α i = 1 := by
  rw [preferencePath_true_iff ha hm]
  simp only [upIndex]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨i, by omega, by have := ha i; omega⟩
  · rintro ⟨i, h0, h1⟩
    exact ⟨i, by omega⟩

private theorem card_eq_of_iff {n k : ℕ} (hn : 1 ≤ n) (P : (Fin n → ℕ) → Prop)
    [DecidablePred P] (Q : List DyckStep → Prop) [DecidablePred Q]
    (hPQ : ∀ α : Fin n → ℕ, (∀ i, 1 ≤ α i ∧ α i ≤ n) → Monotone α →
      (P α ↔ Q (steps (preferencePath α)))) :
    (((Fintype.piFinset fun _ : Fin n => Finset.Icc 1 n).filter fun α =>
      (∀ i j : Fin n, i ≤ j → α i ≤ α j) ∧ IsNaplesParkingFunction k α).filter P).card =
      ((goodSet k n).filter Q).card := by
  classical
  refine Finset.card_bij (fun α _ => steps (preferencePath α)) ?_ ?_ ?_
  · intro α hα
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc] at hα
    obtain ⟨⟨hI, hmono, hnap⟩, hP⟩ := hα
    have hm : Monotone α := fun i j hij => hmono i j hij
    have hw := (ascToWalk (⟨α, hm, hnap⟩ : Asc n k)).property
    rw [Finset.mem_filter, mem_goodSet]
    exact ⟨(good_steps_iff _).mpr hw, (hPQ α hI hm).mp hP⟩
  · intro α₁ h₁ α₂ h₂ heq
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc] at h₁ h₂
    have e := steps_injective heq
    have : ascEquivWalk hn ⟨α₁, fun i j hij => h₁.1.2.1 i j hij, h₁.1.2.2⟩ =
        ascEquivWalk hn ⟨α₂, fun i j hij => h₂.1.2.1 i j hij, h₂.1.2.2⟩ := Subtype.ext e
    exact congrArg Subtype.val ((ascEquivWalk hn).injective this)
  · intro l hl
    rw [Finset.mem_filter, mem_goodSet] at hl
    obtain ⟨hg, hQ⟩ := hl
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp (mem_image_steps hg.length)
    set a := (ascEquivWalk hn).symm ⟨p, (good_steps_iff p).mp hg⟩
    have ha : ascEquivWalk hn a = ⟨p, (good_steps_iff p).mp hg⟩ :=
      (ascEquivWalk hn).apply_symm_apply _
    have hp : preferencePath a.1 = p := congrArg Subtype.val ha
    have hI : ∀ i, 1 ≤ a.1 i ∧ a.1 i ≤ n := a.2.2.1
    refine ⟨a.1, ?_, by rw [hp]⟩
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
    exact ⟨⟨hI, fun i j hij => a.2.1 hij, a.2.2⟩, (hPQ a.1 hI a.2.1).mpr (by rw [hp]; exact hQ)⟩

private theorem goodSet_zero (k : ℕ) : goodSet k 0 = {[]} := by
  ext l
  rw [mem_goodSet, Finset.mem_singleton]
  constructor
  · intro h
    simpa using h.length
  · rintro rfl
    exact ⟨rfl, by simp, fun j => by simp [dyckStepHeight_nil], fun s hs => by simp at hs,
      fun j hj hjl => by simp at hjl; omega⟩

private theorem count_eq (n k : ℕ) : ascendingNaplesCount n k = (goodSet k n).card := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [goodSet_zero, Finset.card_singleton, ascendingNaplesCount, Finset.card_eq_one]
    refine ⟨fun i => i.elim0, ?_⟩
    ext α
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_singleton]
    constructor
    · intro _; funext i; exact i.elim0
    · rintro rfl
      refine ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, ?_⟩
      simp [naplesPark]
  · have := card_eq_of_iff (k := k) hn (fun _ => True) (fun _ => True) fun _ _ _ => Iff.rfl
    simpa [ascendingNaplesCount] using this

private theorem oneCount_eq (n k : ℕ) :
    ascendingNaplesOneCount n k = ((goodSet k n).filter fun l => l.head? = some U).card := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [goodSet_zero]
    simp [ascendingNaplesOneCount, Finset.filter_singleton]
  · have := card_eq_of_iff (k := k) hn (fun α => ∃ i : Fin n, i.val = 0 ∧ α i = 1)
      (fun l => l.head? = some U) fun α hI hm => by
        rw [head?_steps _ (by omega), ← preferencePath_zero hI hm (by omega)]
        cases preferencePath α ⟨0, by omega⟩ <;> simp [stepEquiv]
    rw [Finset.filter_filter] at this
    simpa [ascendingNaplesOneCount, and_assoc] using this

private theorem head_glue {k : ℕ} (hk : 1 ≤ k) (A E B : List DyckStep) (hE : IsDip k E) :
    (A ++ E ++ B).head? = some U ↔ A.head? = some U := by
  cases A with
  | cons a A => simp
  | nil =>
    simp only [List.nil_append, List.head?_nil, reduceCtorEq, iff_false]
    have hEne : 0 < E.length := by have := hE.1; omega
    obtain ⟨s, hs⟩ : ∃ s, E[0]? = some s := ⟨E[0], List.getElem?_eq_getElem hEne⟩
    have h1 := hE.one hk
    rw [ht_succ_of_get hs] at h1
    rw [List.head?_append, List.head?_eq_getElem?, hs]
    cases s
    · simp at h1
    · simp

end ascendingNaplesCount_recurrence

open ascendingNaplesCount_recurrence DyckStep in
/-- **Recurrence for ascending $k$-Naples parking functions, for every length.** Let $I_{n,k}$ be
the number of weakly increasing $k$-Naples parking functions of length $n$, let $U_{n,k}$ be the
number of those whose first entry is $1$, and let $C_k$ be the $k$-th Catalan number. For every
natural number $k \ge 1$ and every natural number $n$,
$$I_{n,k} = I_{n,k-1} + C_k \sum_{i=0}^{n-k} I_{i,k-1} \, U_{n-k-i,k}$$
and
$$U_{n,k} = U_{n,k-1} + C_k \sum_{i=0}^{n-k} U_{i,k-1} \, U_{n-k-i,k},$$
where, as in natural-number subtraction, $n - k = 0$ when $n \le k$. The source states this for
$1 \le k \le n - 1$ (Theorem 3) and remarks that for $n \le k$ there are no new $k$-Naples parking
functions of length $n$ (Remark 7); here the case $n = k$ contributes the single term
$I_{0,k-1} U_{0,k} = 0$, and for $n < k$ the sum is the term $I_{0,k-1} U_{0,k} = 0$ as well.

Source: J. P. Carvalho, P. E. Harris, G. Rojas Kirby, N. Tripeny and A. R. Vindas Meléndez,
*Enumerating k-Naples Parking Functions through Catalan Objects*, INTEGERS 24 (2024),
Article A44, Theorem 3 and Remark 7. -/
public theorem ascendingNaplesCount_recurrence_of_one_le {n k : ℕ} (hk : 1 ≤ k) :
    ascendingNaplesCount n k = ascendingNaplesCount n (k - 1) + catalan k *
        ∑ i ∈ Finset.range (n - k + 1),
          ascendingNaplesCount i (k - 1) * ascendingNaplesOneCount (n - k - i) k ∧
      ascendingNaplesOneCount n k = ascendingNaplesOneCount n (k - 1) + catalan k *
        ∑ i ∈ Finset.range (n - k + 1),
          ascendingNaplesOneCount i (k - 1) * ascendingNaplesOneCount (n - k - i) k := by
  classical
  simp only [count_eq, oneCount_eq]
  refine ⟨?_, card_filter_goodSet hk (fun l => l.head? = some U) fun A E B hE =>
    head_glue hk A E B hE⟩
  simpa using card_filter_goodSet (n := n) hk (fun _ => True) fun _ _ _ _ => Iff.rfl

/-- **Recurrence for ascending $k$-Naples parking functions.** Let $I_{n,k}$ be the number of
weakly increasing $k$-Naples parking functions of length $n$, let $U_{n,k}$ be the number of
those whose first entry is $1$, and let $C_k$ be the $k$-th Catalan number. For all natural
numbers $n$ and $k$ with $1 \le k \le n - 1$,
$$I_{n,k} = I_{n,k-1} + C_k \sum_{i=0}^{n-k} I_{i,k-1} \, U_{n-k-i,k}$$
and
$$U_{n,k} = U_{n,k-1} + C_k \sum_{i=0}^{n-k} U_{i,k-1} \, U_{n-k-i,k}.$$

Source: J. P. Carvalho, P. E. Harris, G. Rojas Kirby, N. Tripeny and A. R. Vindas Meléndez,
*Enumerating k-Naples Parking Functions through Catalan Objects*, INTEGERS 24 (2024),
Article A44, Theorem 3. -/
public theorem ascendingNaplesCount_recurrence {n k : ℕ} (hk : 1 ≤ k) (_hkn : k + 1 ≤ n) :
    ascendingNaplesCount n k = ascendingNaplesCount n (k - 1) + catalan k *
        ∑ i ∈ Finset.range (n - k + 1),
          ascendingNaplesCount i (k - 1) * ascendingNaplesOneCount (n - k - i) k ∧
      ascendingNaplesOneCount n k = ascendingNaplesOneCount n (k - 1) + catalan k *
        ∑ i ∈ Finset.range (n - k + 1),
          ascendingNaplesOneCount i (k - 1) * ascendingNaplesOneCount (n - k - i) k :=
  ascendingNaplesCount_recurrence_of_one_le hk

end MetaMathlibExt
