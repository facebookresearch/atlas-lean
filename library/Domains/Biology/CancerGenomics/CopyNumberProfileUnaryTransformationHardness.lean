/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ExactCoverBy3SetsDefs
public import CSLibExt.Computability.Complexity.Defs
public import Domains.Biology.CancerGenomics.CopyNumberProfileTransformation
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.ExactCoverBy3SetsSatDecPolyManyOneRedExactCoverBy3Sets
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import MathlibExt.Computability.TuringMachine.Composition
import Mathlib.Tactic.LinearCombination

/-!
# Strong NP-hardness of copy-number profile transformation, unary form

For the model of `Domains.Biology.CancerGenomics.CopyNumberProfileTransformation`,
`WantedExt.Biology.CopyNumberProfileWanted.stronglyNPHard_transformation` states that the
transformation problem with all numbers in unary
(`WantedExt.Biology.CopyNumberProfileWanted.unaryTransformationProblem`) is NP-hard for every
fixed deletion-permissive unit-cost function, also when the profiles have only positive entries
and when only deletions are allowed.

It follows from `exists_bounded_reduction`: EXACT COVER BY 3-SETS reduces to the transformation
problem in polynomial time, by one map for all these cost functions, with positive copy numbers
that are polynomially bounded in the number of positions. This reduction is derived here.
-/

@[expose] public section

namespace Domains.Biology.CancerGenomics.CopyNumberProfileUnaryTransformationHardness

open CopyNumberProfileTransformation Finset
open MetaMathlibExt.Complexity.NPComplete.ExactCoverBy3Sets
open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop

/-! ### Weights that identify triples -/

-- In base `3 * M ^ 3 + 1`, the digits of a sum of three codes of numbers below `M` are the sums of
-- the numbers, of their squares and of their cubes.
private def code (M x : ℕ) : ℕ := x + (3 * M ^ 3 + 1) * (x ^ 2 + (3 * M ^ 3 + 1) * x ^ 3)

-- The constant part of a weight exceeds every sum of codes that occurs in the reduction. The cap on
-- `x` keeps weights polynomial in `M` and changes nothing for `x ≤ M`.
private def weight (M x : ℕ) : ℕ := M * code M M + 1 + code M (min x M)

-- The last digit in base `D` and the rest are unique.
private theorem digits {D a b c d : ℕ} (ha : a < D) (hc : c < D) (h : a + D * b = c + D * d) :
    a = c ∧ b = d := by
  have hac : a = c := by
    simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hc] using
      congrArg (· % D) h
  subst hac
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left (by omega) (Nat.add_left_cancel h)⟩

-- The first three power sums of three numbers determine the numbers.
private theorem mem_of_power_sums {a b c x y z : ℕ} (h₁ : a + b + c = x + y + z)
    (h₂ : a ^ 2 + b ^ 2 + c ^ 2 = x ^ 2 + y ^ 2 + z ^ 2)
    (h₃ : a ^ 3 + b ^ 3 + c ^ 3 = x ^ 3 + y ^ 3 + z ^ 3) : a = x ∨ a = y ∨ a = z := by
  zify at h₁ h₂ h₃
  have h : 6 * (((a : ℤ) - x) * ((a - y) * (a - z))) = 0 := by
    linear_combination (6 * (a : ℤ) ^ 2 - 3 * a * (a + b + c + x + y + z) +
      ((a + b + c) ^ 2 + (a + b + c) * (x + y + z) + (x + y + z) ^ 2) -
      3 * (x ^ 2 + y ^ 2 + z ^ 2)) * h₁ + (3 * a - 3 * (a + b + c)) * h₂ + 2 * h₃
  rcases mul_eq_zero.1 ((mul_eq_zero.1 h).resolve_left (by norm_num)) with h | h
  · omega
  · rcases mul_eq_zero.1 h with h | h <;> omega

private theorem sum_pow_lt {M k : ℕ} {s : Finset ℕ} (hs : s.card = 3) (hM : ∀ x ∈ s, x < M)
    (hk : k ≤ 3) : ∑ x ∈ s, x ^ k < 3 * M ^ 3 + 1 := by
  have h : ∑ x ∈ s, x ^ k ≤ s.card • M ^ 3 := sum_le_card_nsmul _ _ _ fun x hx =>
    (Nat.pow_le_pow_left (hM x hx).le k).trans
      (Nat.pow_le_pow_right ((Nat.zero_le x).trans_lt (hM x hx)) hk)
  rw [hs, smul_eq_mul] at h
  omega

private theorem eq_of_sum_code {M : ℕ} {s t : Finset ℕ} (hs : s.card = 3) (ht : t.card = 3)
    (hsM : ∀ x ∈ s, x < M) (htM : ∀ x ∈ t, x < M)
    (h : ∑ x ∈ s, code M x = ∑ x ∈ t, code M x) : s = t := by
  have hsum (r : Finset ℕ) : ∑ x ∈ r, code M x = ∑ x ∈ r, x ^ 1 +
      (3 * M ^ 3 + 1) * (∑ x ∈ r, x ^ 2 + (3 * M ^ 3 + 1) * ∑ x ∈ r, x ^ 3) := by
    simp only [code, sum_add_distrib, mul_sum, mul_add, pow_one]
  rw [hsum, hsum] at h
  obtain ⟨h₁, h⟩ := digits (sum_pow_lt hs hsM (by omega)) (sum_pow_lt ht htM (by omega)) h
  obtain ⟨h₂, h₃⟩ := digits (sum_pow_lt hs hsM (by omega)) (sum_pow_lt ht htM (by omega)) h
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_eq_three.1 hs
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := card_eq_three.1 ht
  simp only [sum_insert, mem_insert, mem_singleton, hab, hac, hbc, hxy, hxz, hyz, or_self,
    not_false_eq_true, sum_singleton, pow_one, ← add_assoc] at h₁ h₂ h₃
  refine eq_of_subset_of_card_le (fun w hw => ?_) (by omega)
  simp only [mem_insert, mem_singleton] at hw ⊢
  rcases hw with rfl | rfl | rfl
  · exact mem_of_power_sums h₁ h₂ h₃
  · exact mem_of_power_sums (b := a) (c := c) (by omega) (by omega) (by omega)
  · exact mem_of_power_sums (b := a) (c := b) (by omega) (by omega) (by omega)

private theorem code_mono (M : ℕ) : Monotone (code M) := fun x y h => by
  unfold code
  gcongr

-- If the numbers of `s` weigh as much as the triples `S t` for `t ∈ T`, then `s` has three times
-- as many elements as `T`, and the codes have the same sum too.
private theorem card_and_sum_of_sum_weight {m : ℕ} {S : ℕ → Finset ℕ} {s T : Finset ℕ}
    (hs : s ⊆ range (3 * m)) (hT : T ⊆ range m)
    (hS : ∀ t ∈ T, (S t).card = 3 ∧ S t ⊆ range (3 * m))
    (h : ∑ x ∈ s, weight (3 * m) x = ∑ t ∈ T, ∑ x ∈ S t, weight (3 * m) x) :
    s.card = 3 * T.card ∧ ∑ x ∈ s, code (3 * m) x = ∑ t ∈ T, ∑ x ∈ S t, code (3 * m) x := by
  set M := 3 * m with hM
  have hw (r : Finset ℕ) (hr : r ⊆ range M) : ∑ x ∈ r, weight M x =
      ∑ x ∈ r, code M x + (M * code M M + 1) * r.card := by
    rw [add_comm, mul_comm, ← smul_eq_mul, ← sum_const, ← sum_add_distrib]
    exact sum_congr rfl fun x hx => by rw [weight, min_eq_left (mem_range.1 (hr hx)).le]
  have hle (r : Finset ℕ) (hr : r ⊆ range M) : ∑ x ∈ r, code M x ≤ r.card * code M M := by
    simpa using sum_le_card_nsmul r (code M) (code M M) fun x hx =>
      code_mono M (mem_range.1 (hr hx)).le
  rw [hw s hs, sum_congr rfl fun t ht => (hw (S t) (hS t ht).2).trans (by rw [(hS t ht).1]),
    sum_add_distrib, sum_const, smul_eq_mul, mul_left_comm] at h
  have h₁ : ∑ x ∈ s, code M x < M * code M M + 1 := by
    have := (hle s hs).trans (Nat.mul_le_mul_right _ (card_le_card hs))
    rw [card_range] at this
    omega
  have h₂ : ∑ t ∈ T, ∑ x ∈ S t, code M x < M * code M M + 1 := by
    have h₃ : ∑ t ∈ T, ∑ x ∈ S t, code M x ≤ T.card • (3 * code M M) :=
      sum_le_card_nsmul _ _ _ fun t ht => by simpa [(hS t ht).1] using hle (S t) (hS t ht).2
    have h₄ := Nat.mul_le_mul_right (3 * code M M) (card_le_card hT)
    rw [card_range, show m * (3 * code M M) = M * code M M by rw [hM]; ring] at h₄
    rw [smul_eq_mul] at h₃
    omega
  obtain ⟨h₃, h₄⟩ := digits h₁ h₂ h
  exact ⟨by omega, h₃⟩

/-! ### Events as edges -/

variable {n : ℕ}

-- The event `e` is an edge between the vertices `e.s` and `e.t + 1` of `{0, …, n}`. The events of
-- `E` leave at least `n + 1 - E.length` connected components, which `c` labels.
private theorem exists_labels (E : List (Event n)) :
    ∃ c : ℕ → ℕ, (∀ e ∈ E, c e.s = c (e.t + 1)) ∧
      n + 1 ≤ ((range (n + 1)).image c).card + E.length := by
  induction E with
  | nil => exact ⟨id, by simp, by simp⟩
  | cons e E ih =>
    obtain ⟨c, hc, hcard⟩ := ih
    let c' : ℕ → ℕ := fun i => if c i = c e.s then c (e.t + 1) else c i
    refine ⟨c', fun e' he' => ?_, ?_⟩
    · rcases List.mem_cons.1 he' with rfl | he'
      · simp [c']
      · simp only [c', hc e' he']
    · have hsub : (range (n + 1)).image c ⊆ insert (c e.s) ((range (n + 1)).image c') := by
        intro a ha
        obtain ⟨i, hi, rfl⟩ := mem_image.1 ha
        by_cases h : c i = c e.s
        · exact h ▸ mem_insert_self _ _
        · exact mem_insert_of_mem (mem_image.2 ⟨i, hi, by simp [c', h]⟩)
      have := (card_le_card hsub).trans (card_insert_le _ _)
      rw [List.length_cons]
      omega

-- The total change that the events of `E` make at the position `i`; it is `0` for `n ≤ i`.
private def change (E : List (Event n)) (i : ℕ) : ℤ :=
  (E.map fun e => if (e.s : ℕ) ≤ i ∧ i ≤ e.t then e.δ else 0).sum

private theorem change_eq_netChange (E : List (Event n)) (i : Fin n) :
    change E i = netChange E i :=
  congrArg List.sum (List.map_congr_left fun _ _ => if_congr Iff.rfl rfl rfl)

private theorem change_eq_zero (E : List (Event n)) {i : ℕ} (hi : n ≤ i) : change E i = 0 := by
  refine List.sum_eq_zero fun x hx => ?_
  obtain ⟨e, -, rfl⟩ := List.mem_map.1 hx
  exact ite_eq_right fun h => absurd e.t.isLt (by omega)

private theorem change_append (E F : List (Event n)) (i : ℕ) :
    change (E ++ F) i = change E i + change F i := by
  simp only [change, List.map_append, List.sum_append]

private theorem change_flatMap {α : Type*} (l : List α) (f : α → List (Event n)) (i : ℕ) :
    change (l.flatMap f) i = (l.map fun x => change (f x) i).sum := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [List.flatMap_cons, change_append, ih, List.map_cons, List.sum_cons]

-- The increment of `w` at `i`.
private def jump (w : ℕ → ℤ) : ℕ → ℤ
  | 0 => w 0
  | i + 1 => w (i + 1) - w i

-- The increments of the total change add up to zero over each connected component.
private theorem sum_jump_change {c : ℕ → ℕ} (a : ℕ) (E : List (Event n))
    (hc : ∀ e ∈ E, c e.s = c (e.t + 1)) :
    ∑ i ∈ range (n + 1) with c i = a, jump (change E) i = 0 := by
  induction E with
  | nil =>
    refine sum_eq_zero fun i _ => ?_
    cases i <;> simp [jump, change]
  | cons e E ih =>
    have hs := e.s.isLt
    have ht := e.t.isLt
    have hst : (e.s : ℕ) ≤ e.t := e.s_le_t
    have h (i : ℕ) : jump (change (e :: E)) i = ((if i = e.s then e.δ else 0) -
        if i = e.t + 1 then e.δ else 0) + jump (change E) i := by
      cases i <;> simp only [jump, change, List.map_cons, List.sum_cons] <;> split_ifs <;>
        first | contradiction | omega
    rw [sum_congr rfl fun i _ => h i, sum_add_distrib, sum_sub_distrib, ih fun e' he' =>
      hc e' (List.mem_cons_of_mem _ he'), sum_ite_eq', sum_ite_eq']
    simp only [mem_filter, mem_range, hc e List.mem_cons_self, show (e.s : ℕ) < n + 1 by omega,
      show (e.t : ℕ) + 1 < n + 1 by omega, true_and, sub_self, add_zero]

/-! ### The profile of an instance -/

-- For the triples `S t` with `t < m` on the numbers below `3 * q`, the source profile exceeds the
-- target by `wave` at each position: it climbs by the weight of each number `x < 3 * q`, moves to
-- the total weight of all triples, and falls by the weight of each triple.
private def wave (q m : ℕ) (S : ℕ → Finset ℕ) (i : ℕ) : ℕ :=
  if i < 3 * q then ∑ x ∈ range (3 * q), if x ≤ i then weight (3 * m) x else 0
  else ∑ t ∈ range m, if i ≤ 3 * q + t then ∑ x ∈ S t, weight (3 * m) x else 0

private theorem jump_wave_of_lt {q m : ℕ} (S : ℕ → Finset ℕ) {x : ℕ} (hx : x < 3 * q) :
    jump (fun i => (wave q m S i : ℤ)) x = weight (3 * m) x := by
  cases x with
  | zero => simp only [jump, wave, hx, ↓reduceIte, Nat.le_zero, sum_ite_eq', mem_range]
  | succ x =>
    have h : ∑ y ∈ range (3 * q), (if y ≤ x + 1 then weight (3 * m) y else 0) =
        ∑ y ∈ range (3 * q), (if y ≤ x then weight (3 * m) y else 0) + weight (3 * m) (x + 1) := by
      rw [show weight (3 * m) (x + 1) = ∑ y ∈ range (3 * q),
        if y = x + 1 then weight (3 * m) y else 0 by simp [hx], ← sum_add_distrib]
      exact sum_congr rfl fun y _ => by split_ifs <;> omega
    simp only [jump, wave, hx, (Nat.lt_succ_self x).trans hx, ↓reduceIte, h]
    push_cast
    ring

private theorem jump_wave_add {q m : ℕ} (S : ℕ → Finset ℕ) {t : ℕ} (ht : t < m) :
    jump (fun i => (wave q m S i : ℤ)) (3 * q + 1 + t) =
      -(∑ x ∈ S t, weight (3 * m) x : ℕ) := by
  have h : ∑ r ∈ range m, (if 3 * q + t ≤ 3 * q + r then ∑ x ∈ S r, weight (3 * m) x else 0) =
      ∑ r ∈ range m, (if 3 * q + t + 1 ≤ 3 * q + r then ∑ x ∈ S r, weight (3 * m) x else 0) +
        ∑ x ∈ S t, weight (3 * m) x := by
    rw [show ∑ x ∈ S t, weight (3 * m) x = ∑ r ∈ range m,
      if r = t then ∑ x ∈ S r, weight (3 * m) x else 0 by simp [ht], ← sum_add_distrib]
    exact sum_congr rfl fun y _ => by split_ifs <;> omega
  rw [show 3 * q + 1 + t = 3 * q + t + 1 by omega]
  simp only [jump, wave, show ¬ 3 * q + t + 1 < 3 * q by omega, show ¬ 3 * q + t < 3 * q by omega,
    ↓reduceIte, h]
  push_cast
  ring

/-! ### Exact covers and components -/

-- The triples with an index in the image of `φ` cover each number below `3 * q` exactly once, and
-- `φ x` is the index of the triple that covers `x`.
private def Covers (q m : ℕ) (S : ℕ → Finset ℕ) (φ : ℕ → ℕ) : Prop :=
  ∀ x < 3 * q, φ x < m ∧ ∀ y, y ∈ S (φ x) ↔ y < 3 * q ∧ φ y = φ x

-- Label the vertices `0, …, 3 * q + 1 + m` with at least `q + 2` labels so that the increments of
-- `wave` add up to zero over the vertices with each label. Then the triples have an exact cover.
private theorem exists_covers_of_labels {q m : ℕ} (hqm : q ≤ m) {S : ℕ → Finset ℕ}
    (hS : ∀ t < m, (S t).card = 3 ∧ S t ⊆ range (3 * q)) {c : ℕ → ℕ}
    (hcard : q + 2 ≤ ((range (3 * q + 1 + m + 1)).image c).card)
    (hzero : ∀ a, ∑ i ∈ range (3 * q + 1 + m + 1) with c i = a,
      jump (fun i => (wave q m S i : ℤ)) i = 0) : ∃ φ, Covers q m S φ := by
  have hrange : range (3 * q) ⊆ range (3 * m) := range_subset_range.2 (by omega)
  -- The labels of the components that contain neither `3 * q` nor the last vertex.
  let A := (((range (3 * q + 1 + m + 1)).image c).erase (c (3 * q))).erase (c (3 * q + 1 + m))
  have hA : q ≤ A.card := by
    have h₁ := pred_card_le_card_erase (a := c (3 * q)) (s := (range (3 * q + 1 + m + 1)).image c)
    have h₂ : _ ≤ A.card := pred_card_le_card_erase
    omega
  -- The numbers and the triples in the component `a` have the same weight.
  let s (a : ℕ) := (range (3 * q)).filter fun x => c x = a
  let T (a : ℕ) := (range m).filter fun t => c (3 * q + 1 + t) = a
  have hbal (a : ℕ) (ha : a ∈ A) : (s a).card = 3 * (T a).card ∧
      ∑ x ∈ s a, code (3 * m) x = ∑ t ∈ T a, ∑ x ∈ S t, code (3 * m) x := by
    refine card_and_sum_of_sum_weight ((filter_subset _ _).trans hrange) (filter_subset _ _)
      (fun t ht => ?_) ?_
    · obtain ⟨h₁, h₂⟩ := hS t (mem_range.1 (mem_filter.1 ht).1)
      exact ⟨h₁, h₂.trans hrange⟩
    · have h := hzero a
      obtain ⟨h₁, h₂⟩ := mem_erase.1 ha
      have h₃ := (mem_erase.1 h₂).1
      rw [sum_filter, sum_range_succ, sum_range_add, sum_range_succ, ite_eq_right h₃.symm,
        ite_eq_right h₁.symm, add_zero, add_zero, sum_congr rfl fun x hx => by
          rw [jump_wave_of_lt S (mem_range.1 hx)], sum_congr (s₁ := range m) rfl fun t ht => by
          rw [jump_wave_add S (mem_range.1 ht)], ← sum_filter, ← sum_filter, sum_neg_distrib,
        ← sub_eq_add_neg, sub_eq_zero] at h
      exact_mod_cast h
  have hle (a : ℕ) (ha : a ∈ A) : 3 ≤ (s a).card := by
    obtain ⟨h₁, h₂⟩ := mem_erase.1 ha
    obtain ⟨h₃, h₄⟩ := mem_erase.1 h₂
    obtain ⟨i, hi, rfl⟩ := mem_image.1 h₄
    have hi' := mem_range.1 hi
    have h := (hbal _ ha).1
    rcases lt_trichotomy i (3 * q) with hlt | rfl | hgt
    · have : 0 < (s (c i)).card := card_pos.2 ⟨i, mem_filter.2 ⟨mem_range.2 hlt, rfl⟩⟩
      omega
    · exact absurd rfl h₃
    · obtain ⟨t, rfl⟩ : ∃ t, i = 3 * q + 1 + t := ⟨i - (3 * q + 1), by omega⟩
      have htm : t < m := lt_of_le_of_ne (by omega) fun h => h₁ (by rw [h])
      have : 0 < (T (c (3 * q + 1 + t))).card :=
        card_pos.2 ⟨t, mem_filter.2 ⟨mem_range.2 htm, rfl⟩⟩
      omega
  -- These components number at least `q` and have at least three of the `3 * q` numbers each, so
  -- each has exactly three, and together they have all.
  let B := (range (3 * q)).filter fun x => c x ∈ A
  have hB : B.card = ∑ a ∈ A, (s a).card := by
    rw [card_eq_sum_card_fiberwise (s := B) (f := c) (t := A) fun x hx => (mem_filter.1 hx).2]
    refine sum_congr rfl fun a ha => congrArg card ?_
    ext x
    simp only [B, s, mem_filter]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2 ▸ ha⟩, h.2⟩⟩
  have hBle : B.card ≤ 3 * q := (card_filter_le _ _).trans (card_range _).le
  have hsum : ∑ a ∈ A, 3 ≤ ∑ a ∈ A, (s a).card := sum_le_sum hle
  have hconst : ∑ a ∈ A, 3 = A.card * 3 := by rw [sum_const, smul_eq_mul]
  have hthree := (sum_eq_sum_iff_of_le hle).1 (by omega)
  have hall : B = range (3 * q) :=
    eq_of_subset_of_card_le (filter_subset _ _) (by rw [card_range]; omega)
  have key (a : ℕ) (ha : a ∈ A) : ∃ t < m, ∀ y, y ∈ S t ↔ y < 3 * q ∧ c y = a := by
    obtain ⟨h₁, h₂⟩ := hbal a ha
    have h₃ := hthree a ha
    obtain ⟨t, ht⟩ := card_eq_one.1 (show (T a).card = 1 by omega)
    have htm : t < m := mem_range.1 (mem_filter.1 (ht ▸ mem_singleton_self t : t ∈ T a)).1
    rw [ht, sum_singleton] at h₂
    have hst := eq_of_sum_code h₃.symm (hS t htm).1
      (fun x hx => mem_range.1 (hrange (filter_subset _ _ hx)))
      (fun x hx => mem_range.1 (hrange ((hS t htm).2 hx))) h₂
    exact ⟨t, htm, fun y => by rw [← hst, mem_filter, mem_range]⟩
  choose! ψ hψm hψ using key
  have hmem (x : ℕ) (hx : x < 3 * q) : c x ∈ A :=
    (mem_filter.1 (hall ▸ mem_range.2 hx : x ∈ B)).2
  refine ⟨fun x => ψ (c x), fun x hx => ⟨hψm _ (hmem x hx), fun y => ?_⟩⟩
  rw [hψ _ (hmem x hx)]
  refine and_congr_right fun hy => ⟨congrArg ψ, fun h => ?_⟩
  have h₁ := (hψ _ (hmem y hy) y).2 ⟨hy, rfl⟩
  rw [show ψ (c y) = ψ (c x) from h] at h₁
  exact ((hψ _ (hmem x hx) y).1 h₁).2

-- A cover has `q` triples, and the numbers that `φ` sends to a chosen index are those of its
-- triple.
private theorem Covers.image {q m : ℕ} {S : ℕ → Finset ℕ}
    (hS : ∀ t < m, (S t).card = 3 ∧ S t ⊆ range (3 * q)) {φ : ℕ → ℕ} (hφ : Covers q m S φ) :
    (range (3 * q)).image φ ⊆ range m ∧ ((range (3 * q)).image φ).card = q ∧
      ∀ t ∈ (range (3 * q)).image φ, (range (3 * q)).filter (fun x => φ x = t) = S t := by
  have hsub : (range (3 * q)).image φ ⊆ range m := fun t ht => by
    obtain ⟨x, hx, rfl⟩ := mem_image.1 ht
    exact mem_range.2 (hφ x (mem_range.1 hx)).1
  have hfib (t : ℕ) (ht : t ∈ (range (3 * q)).image φ) :
      (range (3 * q)).filter (fun x => φ x = t) = S t := by
    obtain ⟨x, hx, rfl⟩ := mem_image.1 ht
    ext y
    rw [mem_filter, mem_range, (hφ x (mem_range.1 hx)).2]
  have h := card_eq_sum_card_image φ (range (3 * q))
  rw [card_range, sum_congr rfl fun t ht => (congrArg card (hfib t ht)).trans
    (hS t (mem_range.1 (hsub ht))).1, sum_const, smul_eq_mul] at h
  exact ⟨hsub, by omega, hfib⟩

/-! ### Deletions from an exact cover -/

-- The deletion of `w` copies at the positions `a, …, b`, or no event when that is not an event.
private def deletion (n a b w : ℕ) : List (Event n) :=
  if h : a ≤ b ∧ b < n ∧ 0 < w then
    [⟨⟨a, h.1.trans_lt h.2.1⟩, ⟨b, h.2.1⟩, -w, h.1, by omega⟩]
  else []

private theorem length_deletion_le (n a b w : ℕ) : (deletion n a b w).length ≤ 1 := by
  unfold deletion
  split_ifs <;> simp

private theorem neg_of_mem_deletion {a b w : ℕ} {e : Event n} (he : e ∈ deletion n a b w) :
    e.δ < 0 := by
  unfold deletion at he
  split_ifs at he with h
  · obtain rfl := List.mem_singleton.1 he
    simpa using h.2.2
  · simp at he

private theorem change_deletion {a b w : ℕ} (hb : b < n) (i : ℕ) :
    change (deletion n a b w) i = -((if a ≤ i ∧ i ≤ b then w else 0 : ℕ) : ℤ) := by
  unfold deletion
  split_ifs with h h' h' <;> simp [change] <;> omega

-- One deletion for each number, ending at the triple that covers it, and one for each triple that
-- is not chosen.
private theorem exists_deletions {q m : ℕ} {S : ℕ → Finset ℕ}
    (hS : ∀ t < m, (S t).card = 3 ∧ S t ⊆ range (3 * q)) {φ : ℕ → ℕ} (hφ : Covers q m S φ) :
    ∃ E : List (Event (3 * q + m + 1)), E.length ≤ 2 * q + m ∧ (∀ e ∈ E, e.δ < 0) ∧
      ∀ i < 3 * q + m + 1, change E i = -(wave q m S i : ℤ) := by
  let T := (range (3 * q)).image φ
  obtain ⟨hTm, hTq, hfib⟩ : T ⊆ range m ∧ T.card = q ∧
    ∀ t ∈ T, (range (3 * q)).filter (fun x => φ x = t) = S t := hφ.image hS
  refine ⟨((List.range (3 * q)).flatMap fun x =>
      deletion _ x (3 * q + φ x) (weight (3 * m) x)) ++ (List.range m).flatMap fun t =>
        if t ∈ T then [] else deletion _ (3 * q) (3 * q + t) (∑ x ∈ S t, weight (3 * m) x),
    ?_, fun e he => ?_, fun i hi => ?_⟩
  · have h₁ : ∑ x ∈ range (3 * q), (deletion (3 * q + m + 1) x (3 * q + φ x)
        (weight (3 * m) x)).length ≤ (range (3 * q)).card • 1 :=
      sum_le_card_nsmul _ _ _ fun x _ => length_deletion_le _ _ _ _
    have h₂ : ∑ t ∈ range m, (if t ∈ T then [] else deletion (3 * q + m + 1) (3 * q) (3 * q + t)
        (∑ x ∈ S t, weight (3 * m) x)).length ≤ ((range m).filter (· ∉ T)).card := by
      rw [card_filter]
      refine sum_le_sum fun t _ => ?_
      split_ifs
      · simp
      · exact length_deletion_le _ _ _ _
    have h₃ := card_le_card hTm
    rw [filter_notMem_eq_sdiff, card_sdiff_of_subset hTm, card_range, hTq] at h₂
    rw [card_range, smul_eq_mul, mul_one] at h₁
    rw [card_range, hTq] at h₃
    rw [List.length_append, List.length_flatMap, List.length_flatMap]
    change ∑ x ∈ range (3 * q), _ + ∑ t ∈ range m, _ ≤ _
    omega
  · rcases List.mem_append.1 he with he | he <;> obtain ⟨x, -, hx⟩ := List.mem_flatMap.1 he
    · exact neg_of_mem_deletion hx
    · split_ifs at hx
      · simp at hx
      · exact neg_of_mem_deletion hx
  · have h₁ (t : ℕ) (ht : t ∈ range m) : change (if t ∈ T then [] else
        deletion (3 * q + m + 1) (3 * q) (3 * q + t) (∑ x ∈ S t, weight (3 * m) x)) i =
        -((if t ∈ T then 0 else if 3 * q ≤ i ∧ i ≤ 3 * q + t then
          ∑ x ∈ S t, weight (3 * m) x else 0 : ℕ) : ℤ) := by
      have := mem_range.1 ht
      by_cases h : t ∈ T
      · simp [h, change]
      · rw [ite_eq_right h, ite_eq_right h, change_deletion (by omega)]
    rw [change_append, change_flatMap, change_flatMap]
    change ∑ x ∈ range (3 * q), _ + ∑ t ∈ range m, _ = _
    rw [sum_congr rfl fun x hx => change_deletion (by
      have := (hφ x (mem_range.1 hx)).1; omega) i, sum_congr rfl h₁, sum_neg_distrib,
      sum_neg_distrib, ← neg_add, neg_inj, ← Nat.cast_sum, ← Nat.cast_sum, ← Nat.cast_add,
      Nat.cast_inj, wave]
    split_ifs with hi'
    · rw [sum_congr rfl fun x _ => if_congr (show x ≤ i ∧ i ≤ 3 * q + φ x ↔ x ≤ i by omega) rfl rfl,
        sum_eq_zero (s := range m) fun t _ => by split_ifs <;> first | rfl | omega, add_zero]
    · rw [← sum_fiberwise_of_maps_to (t := range m) (g := φ) fun x hx =>
        mem_range.2 (hφ x (mem_range.1 hx)).1, ← sum_add_distrib]
      refine sum_congr rfl fun t _ => ?_
      rw [sum_congr rfl fun x hx => if_congr (show x ≤ i ∧ i ≤ 3 * q + φ x ↔ i ≤ 3 * q + t by
        have h₂ := mem_range.1 (mem_filter.1 hx).1
        have h₃ := (mem_filter.1 hx).2
        omega) rfl rfl]
      by_cases h : t ∈ T
      · rw [hfib t h, ite_eq_left h, add_zero]
        split_ifs <;> simp
      · rw [filter_eq_empty_iff.2 fun x hx hxt => h (mem_image.2 ⟨x, hx, hxt⟩), sum_empty,
          ite_eq_right h, zero_add]
        exact if_congr (by omega) rfl rfl

private theorem applySeq_eq_of_neg {u v : Profile n} (hv : ∀ i, 0 < v i) {E : List (Event n)}
    (hE : ∀ e ∈ E, e.δ < 0) (h : ∀ i, (v i : ℤ) = u i + netChange E i) : applySeq u E = v := by
  induction E generalizing u with
  | nil => exact funext fun i => by simpa using (h i).symm
  | cons e E ih =>
    have hE' : ∀ e' ∈ E, e'.δ < 0 := fun e' he' => hE e' (List.mem_cons_of_mem _ he')
    refine ih hE' fun i => ?_
    have h₁ := h i
    have h₂ := hv i
    have h₃ := hE e List.mem_cons_self
    have h₄ : netChange E i ≤ 0 := by
      refine (List.sum_le_length_nsmul _ 0 fun x hx => ?_).trans (smul_zero _).le
      obtain ⟨e', he', rfl⟩ := List.mem_map.1 hx
      split_ifs
      · exact (hE' e' he').le
      · rfl
    rw [netChange_cons] at h₁
    by_cases ha : e.Affects i
    · simp only [Event.apply, ha, true_and, ↓reduceIte] at h₁ ⊢
      split_ifs <;> omega
    · simp only [Event.apply, ha, false_and, ↓reduceIte] at h₁ ⊢
      omega

private theorem seqCost_le_length {f : CostFunction} (hf : IsDeletionPermissive f) (u : Profile n)
    {E : List (Event n)} (hE : ∀ e ∈ E, e.δ < 0) : seqCost f u E ≤ E.length := by
  induction E generalizing u with
  | nil => simp
  | cons e E ih =>
    rw [seqCost_cons, List.length_cons, Nat.cast_succ, add_comm]
    exact add_le_add (ih _ fun e' he' => hE e' (List.mem_cons_of_mem _ he'))
      (Finset.sup_le fun i _ => (hf _ _ (hE e List.mem_cons_self)).le)

private theorem distance_le_iff {q m : ℕ} (hn : n = 3 * q + m + 1) (hqm : q ≤ m)
    {S : ℕ → Finset ℕ} (hS : ∀ t < m, (S t).card = 3 ∧ S t ⊆ range (3 * q)) {f : CostFunction}
    (hf : IsUnitCost f) (hdel : IsDeletionPermissive f) {u v : Profile n}
    (hu : ∀ i, u i = wave q m S i + 1) (hv : ∀ i, v i = 1) :
    distance f u v ≤ ((2 * q + m : ℕ) : ℕ∞) ↔ ∃ φ, Covers q m S φ := by
  subst hn
  constructor
  · intro h
    have hex : ∃ E, applySeq u E = v := by
      by_contra hne
      have htop : distance f u v = ⊤ := iInf₂_eq_top.2 fun E hE => absurd ⟨E, hE⟩ hne
      exact ENat.natCast_ne_top _ (top_le_iff.1 (htop ▸ h))
    obtain ⟨E, hE, hcost⟩ := exists_seqCost_eq_distance f hex
    have hlen : E.length ≤ 2 * q + m := by
      exact_mod_cast (length_le_seqCost hf u E).trans (hcost.le.trans h)
    have hchange (i : ℕ) (hi : i ≤ 3 * q + m + 1) : change E i = -(wave q m S i : ℤ) := by
      rcases hi.lt_or_eq with hi | rfl
      · have h₁ := applySeq_eq_add_netChange (u := u) (E := E)
          (fun j => by rw [hE, hv]; exact one_pos) ⟨i, hi⟩
        rw [hE, hv, hu, ← change_eq_netChange] at h₁
        push_cast at h₁
        omega
      · rw [change_eq_zero E le_rfl, wave, ite_eq_right (by omega),
          sum_eq_zero fun t ht => ite_eq_right (by have := mem_range.1 ht; omega)]
        rfl
    obtain ⟨c, hc, hcard⟩ := exists_labels E
    rw [show 3 * q + m + 1 + 1 = 3 * q + 1 + m + 1 by omega] at hcard
    refine exists_covers_of_labels hqm hS (c := c) (by omega) fun a => ?_
    have h₁ := sum_jump_change a E hc
    rw [show 3 * q + m + 1 + 1 = 3 * q + 1 + m + 1 by omega, sum_congr rfl fun i hi =>
      show jump (change E) i = -jump (fun i => (wave q m S i : ℤ)) i by
        have hi' := mem_range.1 (mem_filter.1 hi).1
        cases i with
        | zero => exact hchange 0 (by omega)
        | succ i => simp only [jump, hchange i (by omega), hchange (i + 1) (by omega)]; ring,
      sum_neg_distrib, neg_eq_zero] at h₁
    exact h₁
  · rintro ⟨φ, hφ⟩
    obtain ⟨E, hlen, hneg, hE⟩ := exists_deletions hS hφ
    have happ : applySeq u E = v := applySeq_eq_of_neg (fun i => by rw [hv]; exact one_pos) hneg
      fun i => by
        rw [hv, hu, ← change_eq_netChange, hE i i.isLt]
        push_cast
        ring
    exact (iInf₂_le E happ).trans ((seqCost_le_length hdel u hneg).trans (by exact_mod_cast hlen))

/-! ### Instances of EXACT COVER BY 3-SETS -/

-- The numbers in the triple with index `t`.
private def triple (C : List (List ℕ)) (t : ℕ) : Finset ℕ := (C.getD t []).toFinset

private theorem triple_spec {q : ℕ} {C : List (List ℕ)} (hw : WellFormed (q, C)) (t : ℕ)
    (ht : t < C.length) : (triple C t).card = 3 ∧ triple C t ⊆ range (3 * q) := by
  obtain ⟨h₁, h₂, h₃⟩ := hw C[t] (List.getElem_mem ht)
  rw [triple, List.getD_eq_getElem _ _ ht]
  exact ⟨by rw [List.toFinset_card_of_nodup h₂, h₁],
    fun x hx => mem_range.2 (h₃ x (List.mem_toFinset.1 hx))⟩

private theorem feasible_iff {q : ℕ} {C : List (List ℕ)} (hw : WellFormed (q, C)) :
    ExactCoverBy3SetsFeasible (q, C) ↔ ∃ φ, Covers q C.length (triple C) φ := by
  constructor
  · rintro ⟨sub, hsub, h⟩
    choose! σ hσ hu using h
    have hlt (x : ℕ) (hx : x < 3 * q) : C.idxOf (σ x) < C.length :=
      List.idxOf_lt_length_of_mem (hsub.subset (hσ x hx).1)
    have hget (x : ℕ) (hx : x < 3 * q) : triple C (C.idxOf (σ x)) = (σ x).toFinset := by
      rw [triple, List.getD_eq_getElem _ _ (hlt x hx), List.getElem_idxOf (hlt x hx)]
    refine ⟨fun x => C.idxOf (σ x), fun x hx => ⟨hlt x hx, fun y => ?_⟩⟩
    rw [hget x hx, List.mem_toFinset]
    constructor
    · intro hy
      have hyq : y < 3 * q := (hw _ (hsub.subset (hσ x hx).1)).2.2 y hy
      exact ⟨hyq, congrArg C.idxOf (hu y hyq (σ x) ⟨(hσ x hx).1, hy⟩).symm⟩
    · rintro ⟨hy, he⟩
      have h := hget y hy
      rw [show C.idxOf (σ y) = C.idxOf (σ x) from he, hget x hx] at h
      exact List.mem_toFinset.1 (h ▸ List.mem_toFinset.2 (hσ y hy).2)
  · rintro ⟨φ, hφ⟩
    classical
    refine ⟨C.filter fun s => decide (∃ x < 3 * q, C.getD (φ x) [] = s), List.filter_sublist,
      fun x hx => ⟨C.getD (φ x) [], ⟨List.mem_filter.2 ⟨?_, by simpa using ⟨x, hx, rfl⟩⟩,
        List.mem_toFinset.1 (((hφ x hx).2 x).2 ⟨hx, rfl⟩)⟩, ?_⟩⟩
    · rw [List.getD_eq_getElem _ _ (hφ x hx).1]
      exact List.getElem_mem _
    · rintro s ⟨hs, hxs⟩
      obtain ⟨y, hy, rfl⟩ := of_decide_eq_true (List.mem_filter.1 hs).2
      rw [(((hφ y hy).2 x).1 (List.mem_toFinset.2 hxs)).2]

/-! ### Polynomial time -/

section Tally

variable {α β : Type} [MetaMathlibExt.BitstringEncoding α] [MetaMathlibExt.BitstringEncoding β]

-- `f` is computed in polynomial time with its values in unary.
private def Tally (f : α → ℕ) : Prop := PolyRaw fun a => List.replicate (f a) true

private theorem Tally.congr {f g : α → ℕ} (hf : Tally f) (h : ∀ a, f a = g a) : Tally g :=
  PolyRaw.congr hf fun a => by rw [h a]

private theorem Tally.length {l : α → List β} (hl : PolyRaw l) : Tally fun a => (l a).length :=
  (PolyRaw.listMap (f := fun _ _ => true) hl (PolyRaw.const true)).congr fun _ => List.map_const'

private theorem Tally.const (k : ℕ) : Tally fun _ : α => k := PolyRaw.const _

private theorem Tally.add {f g : α → ℕ} (hf : Tally f) (hg : Tally g) :
    Tally fun a => f a + g a :=
  (PolyRaw.append hf hg).congr fun _ => List.replicate_append_replicate

private theorem Tally.sum {l : α → List β} {f : α → β → ℕ} (hl : PolyRaw l)
    (hf : Tally fun p : α × β => f p.1 p.2) : Tally fun a => ((l a).map (f a)).sum :=
  (PolyRaw.listFlatMap (f := fun a b => List.replicate (f a b) true) hl hf).congr fun a => by
    dsimp only
    induction l a with
    | nil => rfl
    | cons b l ih => rw [List.flatMap_cons, ih, List.map_cons, List.sum_cons, List.replicate_add]

private theorem Tally.mul {f g : α → ℕ} (hf : Tally f) (hg : Tally g) :
    Tally fun a => f a * g a :=
  (Tally.sum (f := fun a _ => g a) hf (PolyRaw.fst.comp hg)).congr fun a => by simp

private theorem Tally.pow {f : α → ℕ} (hf : Tally f) (k : ℕ) : Tally fun a => f a ^ k := by
  induction k with
  | zero => simpa using Tally.const 1
  | succ k ih => simpa only [pow_succ] using ih.mul hf

private theorem Tally.ite {p : α → Prop} [∀ a, Decidable (p a)] {f g : α → ℕ}
    (hp : PolyRaw fun a => decide (p a)) (hf : Tally f) (hg : Tally g) :
    Tally fun a => if p a then f a else g a :=
  (PolyRaw.ite hp hf hg).congr fun a => by by_cases h : p a <;> simp [h]

private theorem Tally.nat {f : α → ℕ} (hf : Tally f) : PolyRaw f :=
  (PolyRaw.comp hf PolyRaw.length).congr fun _ => List.length_replicate

private theorem Tally.range {f : α → ℕ} (hf : Tally f) : PolyRaw fun a => List.range (f a) :=
  (PolyRaw.comp hf PolyRaw.rangeLength).congr fun _ => by rw [List.length_replicate]

private theorem Tally.eval {f : α → ℕ} (hf : Tally f) (p : Polynomial ℕ) :
    Tally fun a => p.eval (f a) :=
  (PolyRaw.comp hf (PolyRaw.of_bits (polyReplicate p))).congr fun _ => by
    rw [List.length_replicate]

private theorem Tally.min {f g : α → ℕ} (hf : PolyRaw f) (hg : Tally g) :
    Tally fun a => min (f a) (g a) := by
  have h (k n : ℕ) : ((List.range n).map fun i => if i < k then 1 else 0).sum = Min.min k n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.sum_append, ih, List.map_singleton,
        List.sum_singleton]
      split_ifs <;> omega
  exact (Tally.sum (f := fun a i => if i < f a then 1 else 0) hg.range
    (Tally.ite ((PolyRaw.snd.pair (PolyRaw.fst.comp hf)).comp PolyRaw.natLt) (Tally.const 1)
      (Tally.const 0))).congr fun a => h _ _

private theorem polyRaw_le {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun a => decide (f a ≤ g a) :=
  ((hf.pair (hg.comp PolyRaw.succ)).comp PolyRaw.natLt).congr fun _ => by simp

private theorem Tally.weight {m x : α → ℕ} (hm : Tally m) (hx : PolyRaw x) :
    Tally fun a => weight (3 * m a) (x a) := by
  have hcode {M x : α → ℕ} (hM : Tally M) (hx : Tally x) : Tally fun a => code (M a) (x a) := by
    have hD : Tally fun a => 3 * M a ^ 3 + 1 :=
      ((Tally.const 3).mul (hM.pow 3)).add (Tally.const 1)
    exact hx.add (hD.mul ((hx.pow 2).add (hD.mul (hx.pow 3))))
  have hM := (Tally.const 3).mul hm
  exact ((hM.mul (hcode hM hM)).add (Tally.const 1)).add (hcode hM (Tally.min hx hM))

private theorem Tally.count {l : α → List ℕ} {x : α → ℕ} (hl : PolyRaw l) (hx : PolyRaw x) :
    Tally fun a => (l a).count (x a) := by
  refine (Tally.sum (f := fun a y => if y = x a then 1 else 0) hl
    (Tally.ite ((PolyRaw.snd.pair (PolyRaw.fst.comp hx)).comp PolyRaw.natEq)
      (Tally.const 1) (Tally.const 0))).congr fun a => ?_
  induction l a with
  | nil => rfl
  | cons y l ih => rw [List.map_cons, List.sum_cons, ih, List.count_cons, add_comm]; simp

end Tally

/-! ### The reduction -/

private abbrev Inst := ExactCoverBy3SetsInstance

-- `wave` for the triples of the list `C`.
private def waveList (q : ℕ) (C : List (List ℕ)) (i : ℕ) : ℕ :=
  if i < 3 * q then
    ((List.range (3 * q)).map fun x => if x ≤ i then weight (3 * C.length) x else 0).sum
  else (C.zipIdx.map fun p =>
    if i ≤ 3 * q + p.2 then (p.1.map (weight (3 * C.length))).sum else 0).sum

private theorem waveList_eq {q : ℕ} {C : List (List ℕ)} (hw : WellFormed (q, C)) (i : ℕ) :
    waveList q C i = wave q C.length (triple C) i := by
  unfold waveList wave
  split_ifs
  · rfl
  · have h : C.zipIdx = (List.range C.length).map fun t => (C.getD t [], t) :=
      List.ext_getElem (by simp) fun t h₁ h₂ => by simp at h₁; simp [h₁]
    rw [h, List.map_map]
    change ∑ t ∈ range C.length, _ = _
    refine sum_congr rfl fun t ht => ?_
    have ht' := mem_range.1 ht
    simp only [Function.comp_apply, triple]
    rw [List.sum_toFinset _ (by
      rw [List.getD_eq_getElem _ _ ht']
      exact (hw _ (List.getElem_mem ht')).2.1)]

-- The profiles and the budget. The number of requested triples is capped for polynomial time; this
-- changes nothing when `i.1 ≤ i.2.length`.
private def build (i : Inst) : List ℕ × List ℕ × ℕ :=
  ((List.range (3 * min i.1 i.2.length + i.2.length + 1)).map fun j =>
      waveList (min i.1 i.2.length) i.2 j + 1,
    (List.range (3 * min i.1 i.2.length + i.2.length + 1)).map fun _ => 1,
    2 * min i.1 i.2.length + i.2.length)

private theorem tally_length : Tally fun i : Inst => i.2.length := Tally.length PolyRaw.snd

private theorem tally_min : Tally fun i : Inst => min i.1 i.2.length :=
  Tally.min PolyRaw.fst tally_length

private theorem tally_waveList :
    Tally fun p : Inst × ℕ => waveList (min p.1.1 p.1.2.length) p.1.2 p.2 := by
  have hN : Tally fun p : Inst × ℕ => 3 * min p.1.1 p.1.2.length :=
    (Tally.const 3).mul (PolyRaw.fst.comp tally_min)
  have hm : Tally fun p : Inst × ℕ => p.1.2.length := PolyRaw.fst.comp tally_length
  have h₁ : Tally fun p : (Inst × ℕ) × ℕ =>
      if p.2 ≤ p.1.2 then weight (3 * p.1.1.2.length) p.2 else 0 :=
    Tally.ite (polyRaw_le PolyRaw.snd (PolyRaw.fst.comp PolyRaw.snd))
      (Tally.weight (PolyRaw.fst.comp hm) PolyRaw.snd) (Tally.const 0)
  have h₂ : Tally fun p : (Inst × ℕ) × List ℕ × ℕ =>
      if p.1.2 ≤ 3 * min p.1.1.1 p.1.1.2.length + p.2.2 then
        (p.2.1.map (weight (3 * p.1.1.2.length))).sum else 0 :=
    Tally.ite (polyRaw_le (PolyRaw.fst.comp PolyRaw.snd)
      ((PolyRaw.fst.comp hN.nat).natAdd PolyRaw.snd_snd))
      (Tally.sum (f := fun (p : (Inst × ℕ) × List ℕ × ℕ) x => weight (3 * p.1.1.2.length) x)
        PolyRaw.snd_fst (Tally.weight (PolyRaw.fst.comp (PolyRaw.fst.comp hm)) PolyRaw.snd))
      (Tally.const 0)
  have h₃ := Tally.sum (f := fun p x => if x ≤ p.2 then weight (3 * p.1.2.length) x else 0)
    hN.range h₁
  have h₄ := Tally.sum (f := fun (p : Inst × ℕ) (c : List ℕ × ℕ) =>
    if p.2 ≤ 3 * min p.1.1 p.1.2.length + c.2 then
      (c.1.map (weight (3 * p.1.2.length))).sum else 0)
    ((PolyRaw.fst.comp PolyRaw.snd).comp PolyRaw.zipIdx) h₂
  have h₅ : PolyRaw fun p : Inst × ℕ => decide (p.2 < 3 * min p.1.1 p.1.2.length) :=
    (PolyRaw.snd.pair hN.nat).comp PolyRaw.natLt
  exact Tally.ite h₅ h₃ h₄

private theorem poly_build : PolyRaw build := by
  have hlen : PolyRaw fun i : Inst => List.range (3 * min i.1 i.2.length + i.2.length + 1) :=
    ((((Tally.const 3).mul tally_min).add tally_length).add (Tally.const 1)).range
  have hw : PolyRaw fun p : Inst × ℕ => waveList (min p.1.1 p.1.2.length) p.1.2 p.2 + 1 :=
    (tally_waveList.add (Tally.const 1)).nat
  have hu : PolyRaw fun i : Inst => (List.range (3 * min i.1 i.2.length + i.2.length + 1)).map
      fun j => waveList (min i.1 i.2.length) i.2 j + 1 := PolyRaw.listMap hlen hw
  have hv : PolyRaw fun i : Inst => (List.range (3 * min i.1 i.2.length + i.2.length + 1)).map
      fun _ => 1 := PolyRaw.listMap hlen (PolyRaw.const 1)
  have hk : PolyRaw fun i : Inst => 2 * min i.1 i.2.length + i.2.length :=
    (((Tally.const 2).mul tally_min).add tally_length).nat
  exact (hu.pair (hv.pair hk)).congr fun _ => rfl

-- `0` when `s` consists of three distinct numbers below `N`, and positive otherwise.
private def faults (N : ℕ) (s : List ℕ) : ℕ :=
  (if s.length = 3 then 0 else 1) + (s.map fun x => if s.count x = 1 ∧ x < N then 0 else 1).sum

private theorem faults_eq_zero_iff {N : ℕ} {s : List ℕ} :
    faults N s = 0 ↔ s.length = 3 ∧ s.Nodup ∧ ∀ x ∈ s, x < N := by
  simp only [faults, Nat.add_eq_zero_iff, ite_eq_left_iff, one_ne_zero, imp_false, not_not,
    List.sum_eq_zero_iff, List.forall_mem_map, forall_and, List.nodup_iff_count_eq_one]

private theorem tally_faults : Tally fun p : Inst × List ℕ => faults (3 * p.1.1) p.2 := by
  have hN : PolyRaw fun p : (Inst × List ℕ) × ℕ => 3 * p.1.1.1 :=
    (PolyRaw.const 3).natMul (PolyRaw.fst.comp (PolyRaw.fst.comp PolyRaw.fst))
  have hx : PolyRaw fun p : (Inst × List ℕ) × ℕ => p.2 := PolyRaw.snd
  have hcount : Tally fun p : (Inst × List ℕ) × ℕ => p.1.2.count p.2 :=
    Tally.count (PolyRaw.fst.comp PolyRaw.snd) hx
  have h₁ : Tally fun p : (Inst × List ℕ) × ℕ =>
      if p.1.2.count p.2 = 1 ∧ p.2 < 3 * p.1.1.1 then 0 else 1 :=
    Tally.ite ((PolyRaw.boolOp (· && ·) ((hcount.nat.pair (PolyRaw.const 1)).comp PolyRaw.natEq)
      ((hx.pair hN).comp PolyRaw.natLt)).congr fun p => by simp) (Tally.const 0) (Tally.const 1)
  have h₂ : Tally fun p : Inst × List ℕ => if p.2.length = 3 then 0 else 1 :=
    Tally.ite (((PolyRaw.snd.comp PolyRaw.length).pair (PolyRaw.const 3)).comp PolyRaw.natEq)
      (Tally.const 0) (Tally.const 1)
  exact h₂.add (Tally.sum (l := fun p : Inst × List ℕ => p.2) (f := fun p x =>
    if p.2.count x = 1 ∧ x < 3 * p.1.1 then 0 else 1) PolyRaw.snd h₁)

-- The test for well-formed instances that request at most as many triples as they have.
private def good (i : Inst) : Bool :=
  decide ((i.2.map (faults (3 * i.1))).sum ≤ 0) && decide (i.1 ≤ i.2.length)

private theorem good_iff (i : Inst) : good i = true ↔ WellFormed i ∧ i.1 ≤ i.2.length := by
  simp only [good, Bool.and_eq_true, decide_eq_true_eq, Nat.le_zero, List.sum_eq_zero_iff,
    List.forall_mem_map, faults_eq_zero_iff, WellFormed]

private theorem poly_good : PolyRaw good :=
  PolyRaw.boolOp (· && ·)
    (polyRaw_le (Tally.sum (l := fun i : Inst => i.2) (f := fun i s => faults (3 * i.1) s)
      PolyRaw.snd tally_faults).nat (PolyRaw.const 0))
    (polyRaw_le PolyRaw.fst (PolyRaw.snd.comp PolyRaw.length))

-- A well-formed instance without an exact cover.
private def noInst : Inst := (2, [[0, 1, 2], [0, 1, 2]])

private theorem noInst_wellFormed : WellFormed noInst := by
  unfold WellFormed noInst
  decide

private theorem noInst_not_feasible : ¬ ExactCoverBy3SetsFeasible noInst := by
  rintro ⟨sub, hsub, h⟩
  obtain ⟨s, ⟨hs, h₅⟩, -⟩ := h 5 (by decide)
  have := hsub.subset hs
  simp only [noInst, List.mem_cons, List.not_mem_nil, or_false, or_self] at this
  simp [this] at h₅

-- The instance that `x` encodes, or `noInst` when there is none or it fails the test `good`.
private def pick (x : List Bool) : Inst :=
  (bitDecode (α := Inst) x).elim noInst fun i => if good i then i else noInst

private theorem poly_pick : IsPolyTime pick :=
  PolyRaw.decodeElim
    (polyCanonical_prod polyCanonical_nat
      (polyCanonical_list (polyCanonical_list polyCanonical_nat)))
    (polyDecodable_prod polyDecodable_nat
      (polyDecodable_list (polyDecodable_list polyDecodable_nat)))
    (PolyRaw.ite poly_good PolyRaw.id (PolyRaw.const noInst)) noInst

private theorem pick_spec (x : List Bool) : WellFormed (pick x) ∧ (pick x).1 ≤ (pick x).2.length ∧
    (exactCoverBy3SetsDec x = true ↔ ExactCoverBy3SetsFeasible (pick x)) := by
  unfold pick exactCoverBy3SetsDec
  cases bitDecode (α := Inst) x with
  | none => exact ⟨noInst_wellFormed, le_rfl, iff_of_false (by simp) noInst_not_feasible⟩
  | some i =>
    simp only [Option.elim_some, decide_eq_true_eq]
    by_cases h : good i = true
    · obtain ⟨h₁, h₂⟩ := (good_iff i).1 h
      rw [ite_eq_left h]
      exact ⟨h₁, h₂, and_iff_right h₁⟩
    · rw [ite_eq_right h]
      refine ⟨noInst_wellFormed, le_rfl, iff_of_false ?_ noInst_not_feasible⟩
      rintro ⟨h₁, h₂⟩
      refine h ((good_iff i).2 ⟨h₁, ?_⟩)
      obtain ⟨φ, hφ⟩ := (feasible_iff h₁).1 h₂
      obtain ⟨h₃, h₄, -⟩ := hφ.image (triple_spec h₁)
      simpa [h₄] using card_le_card h₃

private theorem weight_le (M x : ℕ) : weight M x ≤ M * code M M + 1 + code M M :=
  Nat.add_le_add_left (code_mono M (min_le_right x M)) _

private theorem wave_le {q m : ℕ} (hqm : q ≤ m) {S : ℕ → Finset ℕ}
    (hS : ∀ t < m, (S t).card = 3 ∧ S t ⊆ range (3 * q)) (i : ℕ) :
    wave q m S i ≤ 3 * m * (3 * m * code (3 * m) (3 * m) + 1 + code (3 * m) (3 * m)) := by
  set W := 3 * m * code (3 * m) (3 * m) + 1 + code (3 * m) (3 * m)
  have hle (r : Finset ℕ) : ∑ x ∈ r, weight (3 * m) x ≤ r.card * W := by
    simpa using sum_le_card_nsmul r (weight (3 * m)) W fun x _ => weight_le _ x
  unfold wave
  split_ifs
  · rw [← sum_filter]
    refine (hle _).trans (Nat.mul_le_mul_right _ ((card_filter_le _ _).trans ?_))
    rw [card_range]
    omega
  · have h := sum_le_card_nsmul (range m) (fun t => if i ≤ 3 * q + t then
      ∑ x ∈ S t, weight (3 * m) x else 0) (3 * W) fun t ht => by
        split_ifs
        · simpa [(hS t (mem_range.1 ht)).1] using hle (S t)
        · exact Nat.zero_le _
    rw [card_range, smul_eq_mul] at h
    exact h.trans (by rw [← mul_assoc, mul_comm m 3])

-- **EXACT COVER BY 3-SETS reduces to copy-number profile transformation.** One polynomial-time map
-- `r` from bit strings to instances `(u, v, k)` serves every unit-cost deletion-permissive cost
-- function. The profiles are nonempty, they have the same number of positions, and their copy
-- numbers and the budget `k` are bounded by a polynomial in that number; the copy numbers are
-- positive.
theorem exists_bounded_reduction :
    ∃ (r : List Bool → List ℕ × List ℕ × ℕ) (p : Polynomial ℕ), IsPolyTime r ∧
      ∀ x, 0 < (r x).1.length ∧ IsBoundedInstance p (r x) ∧ (r x).2.2 ≤ p.eval (r x).1.length ∧
        ∀ f : CostFunction, IsUnitCost f → IsDeletionPermissive f →
          (exactCoverBy3SetsDec x = true ↔
            distance f (fun i : Fin (r x).1.length => (r x).1.getD i 0)
              (fun i => (r x).2.1.getD i 0) ≤ ((r x).2.2 : ℕ∞)) := by
  let M : Polynomial ℕ := 3 * Polynomial.X
  let c : Polynomial ℕ := M + (3 * M ^ 3 + 1) * (M ^ 2 + (3 * M ^ 3 + 1) * M ^ 3)
  let p : Polynomial ℕ := M * (M * c + 1 + c) + 1
  refine ⟨fun x => build (pick x), p, poly_pick.comp poly_build.isPolyTime, fun x => ?_⟩
  obtain ⟨hw, hle, hdec⟩ := pick_spec x
  beta_reduce
  generalize pick x = i at hw hle hdec ⊢
  obtain ⟨q, C⟩ := i
  have hq : min q C.length = q := min_eq_left hle
  have hu : (build (q, C)).1.length = 3 * q + C.length + 1 := by simp [build, hq]
  have hv : (build (q, C)).2.1.length = 3 * q + C.length + 1 := by simp [build, hq]
  have hk : (build (q, C)).2.2 = 2 * q + C.length := by simp [build, hq]
  have hp (a : ℕ) : p.eval a = 3 * a * (3 * a * code (3 * a) (3 * a) + 1 +
      code (3 * a) (3 * a)) + 1 := by simp [p, c, M, code]
  have hmono : p.eval C.length ≤ p.eval (3 * q + C.length + 1) :=
    MetaMathlibExt.TM2Composition.eval_mono p (by omega)
  have hw' (j : ℕ) : waveList q C j + 1 ≤ p.eval C.length := by
    rw [waveList_eq hw, hp]
    exact Nat.succ_le_succ (wave_le hle (triple_spec hw) j)
  refine ⟨by omega, ⟨hu.trans hv.symm, fun a ha => ?_⟩, ?_, fun f hf hdel => ?_⟩
  · rw [hu]
    have h₁ : 1 ≤ p.eval C.length := by rw [hp]; omega
    simp only [build, hq, List.mem_append, List.mem_map] at ha
    rcases ha with ⟨j, -, rfl⟩ | ⟨j, -, rfl⟩
    · exact ⟨by omega, (hw' j).trans hmono⟩
    · exact ⟨one_pos, h₁.trans hmono⟩
  · rw [hk, hu, hp]
    exact Nat.le_succ_of_le ((show 2 * q + C.length ≤ 3 * (3 * q + C.length + 1) by omega).trans
      (Nat.le_mul_of_pos_right _ (by omega)))
  · rw [hdec, feasible_iff hw, hk, distance_le_iff hu hle (triple_spec hw) hf hdel
      (fun j => ?_) (fun j => ?_)]
    · rw [List.getD_eq_getElem _ _ j.isLt, ← waveList_eq hw]
      simp [build, hq]
    · rw [List.getD_eq_getElem _ _ (by have := j.isLt; omega)]
      simp [build]

/-! ### Unary encodings -/

-- The natural numbers with their unary encoding.
private def Unary : Type := ℕ

private instance instBitstringEncodingUnary : MetaMathlibExt.BitstringEncoding Unary where
  toEncoding := Computability.unaryEncodingNat

private abbrev UnaryInstance := List Unary × List Unary × Unary

private theorem Tally.unary {α : Type} [MetaMathlibExt.BitstringEncoding α] {f : α → ℕ}
    (hf : Tally f) : PolyRaw (β := Unary) f := by
  have h : PolyRaw (β := Unary) fun l : List Bool => l.length :=
    ⟨StreamScan.marks [true], StreamScan.polyBlocks _ _ _, fun l => by
      rw [PolyRaw.encode_list, StreamScan.marks_frames, List.length_map]
      change _ = Computability.unaryEncodeNat l.length
      induction l.length with
      | zero => rfl
      | succ k ih => rw [List.replicate_succ, List.flatten_cons, ih]; rfl⟩
  exact (PolyRaw.comp hf h).congr fun _ => List.length_replicate

-- The numbers of the instance `i` capped at `p.eval n`, where `n` is the number of positions.
private def cap (p : Polynomial ℕ) (i : List ℕ × List ℕ × ℕ) : List ℕ × List ℕ × ℕ :=
  (i.1.map (min · (p.eval i.1.length)), i.2.1.map (min · (p.eval i.1.length)),
    min i.2.2 (p.eval i.1.length))

private theorem poly_cap (p : Polynomial ℕ) : PolyRaw (β := UnaryInstance) (cap p) := by
  have hp : Tally fun i : List ℕ × List ℕ × ℕ => p.eval i.1.length :=
    (Tally.length PolyRaw.fst).eval p
  have hcap {l : List ℕ × List ℕ × ℕ → List ℕ} (hl : PolyRaw l) : PolyRaw (β := List Unary)
      fun i : List ℕ × List ℕ × ℕ => ((l i).map (min · (p.eval i.1.length)) : List ℕ) :=
    PolyRaw.listMap (β := Unary) (f := fun i a => (min a (p.eval i.1.length) : ℕ)) hl
      (Tally.min PolyRaw.snd (PolyRaw.fst.comp hp)).unary
  exact PolyRaw.pair (β := List Unary) (γ := List Unary × Unary) (hcap PolyRaw.fst)
    (PolyRaw.pair (β := List Unary) (γ := Unary) (hcap PolyRaw.snd_fst)
      (Tally.min PolyRaw.snd_snd hp).unary)

private theorem cap_eq {p : Polynomial ℕ} {i : List ℕ × List ℕ × ℕ} (hi : IsBoundedInstance p i)
    (hk : i.2.2 ≤ p.eval i.1.length) : cap p i = i := by
  have h {l : List ℕ} (hl : ∀ a ∈ l, a ≤ p.eval i.1.length) :
      l.map (min · (p.eval i.1.length)) = l :=
    (List.map_congr_left fun a ha => min_eq_left (hl a ha)).trans (List.map_id' l)
  rw [cap, h fun a ha => (hi.2 a (List.mem_append_left _ ha)).2,
    h fun a ha => (hi.2 a (List.mem_append_right _ ha)).2, min_eq_left hk]

end Domains.Biology.CancerGenomics.CopyNumberProfileUnaryTransformationHardness

namespace WantedExt.Biology.CopyNumberProfileWanted

open Domains.Biology.CancerGenomics.CopyNumberProfileTransformation

open Classical in
/-- For fixed `f`, decode the input as two profiles `u`, `v` and a budget `k`, reading each unary
natural-number field by its bit length. Reject a failed parse. Accept exactly when the profiles
are nonempty and equally long, both are positive if `positiveOnly` is set, and their minimum
transformation cost is at most `k`, allowing only deletions if `deletionsOnly` is set. The cost
and distance are those of the shared copy-number model; allowing only deletions gives every event
with a nonnegative increment cost `⊤`. -/
noncomputable def unaryTransformationProblem (f : CostFunction)
    (positiveOnly deletionsOnly : Bool) : Cslib.Complexity.DecisionProblem := by
  letI : MetaMathlibExt.BitstringEncoding ℕ :=
    { toEncoding := Computability.unaryEncodingNat }
  exact fun bits =>
    match MetaMathlibExt.BitstringEncoding.bitDecode
        (α := List ℕ × List ℕ × ℕ) bits with
    | none => false
    | some (u, v, k) => decide (
        0 < u.length ∧ u.length = v.length ∧
        (positiveOnly = true → ∀ c ∈ u ++ v, 0 < c) ∧
        distance (fun x => if deletionsOnly = true ∧ 0 ≤ x.2 then ⊤ else f x)
          (fun i : Fin u.length => u.getD i 0) (fun i => v.getD i 0) ≤ (k : ℕ∞))

open Domains.Biology.CancerGenomics.CopyNumberProfileUnaryTransformationHardness
open MetaMathlibExt.BitstringEncoding

open Classical in
private theorem unaryTransformationProblem_bitEncode (f : CostFunction)
    (positiveOnly deletionsOnly : Bool) (i : List ℕ × List ℕ × ℕ) :
    unaryTransformationProblem f positiveOnly deletionsOnly (bitEncode (α := UnaryInstance) i) =
      decide (0 < i.1.length ∧ i.1.length = i.2.1.length ∧
        (positiveOnly = true → ∀ c ∈ i.1 ++ i.2.1, 0 < c) ∧
        distance (fun x => if deletionsOnly = true ∧ 0 ≤ x.2 then ⊤ else f x)
          (fun j : Fin i.1.length => i.1.getD j 0) (fun j => i.2.1.getD j 0) ≤ (i.2.2 : ℕ∞)) := by
  have h := bitDecode_bitEncode (α := UnaryInstance) i
  unfold unaryTransformationProblem
  split
  · next h' => exact absurd (h.symm.trans h') (by simp)
  · next h' =>
    cases Option.some.inj (h.symm.trans h')
    rfl

/-- **Strong NP-hardness of copy-number profile transformation, unary form.** For every fixed
deletion-permissive unit-cost function, deciding whether the minimum transformation cost is at
most the given budget is NP-hard with all numerical inputs encoded in unary, for each choice of
restricting both input profiles to positive entries and restricting all events to deletions. The
profiles are nonempty and have equal dimensions, and the cost function is a parameter, not
encoded input. This is the unary-encoding counterpart of
`boundedTransformationDec_stronglyNPHard` in
`WantedExt.Biology.CancerGenomics.CopyNumberProfileTransformationWanted`, which states the
binary-encoded problem restricted to polynomially bounded copy numbers.

Source: G. Cordonnier and M. Lafond, "Comparing copy-number profiles under multi-copy
amplifications and deletions", BMC Genomics 21(Suppl 2):198 (2020), Theorem 1.
https://doi.org/10.1186/s12864-020-6611-3 -/
public theorem stronglyNPHard_transformation (f : CostFunction)
    (hunit : IsUnitCost f) (hdeletion : IsDeletionPermissive f)
    (positiveOnly deletionsOnly : Bool) :
    Cslib.Complexity.NPHard (unaryTransformationProblem f positiveOnly deletionsOnly) := by
  obtain ⟨r, p, hr, h⟩ := exists_bounded_reduction
  refine .of_polyManyOneRed (.of_polyManyOneRed
    Cslib.Complexity.CookLevin.Hardness.satDec_npHard
    MetaMathlibExt.Complexity.NPComplete.ExactCoverBy3Sets.satDec_polyManyOneRed_exactCoverBy3Sets)
    ⟨fun x => bitEncode (α := UnaryInstance) (cap p (r x)),
      (hr.comp (poly_cap p).isPolyTime).comp
        MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode, fun x => ?_⟩
  obtain ⟨hlen, hbound, hk, hdist⟩ := h x
  beta_reduce
  rw [cap_eq hbound hk, Bool.eq_iff_iff, unaryTransformationProblem_bitEncode, decide_eq_true_eq,
    hdist (fun x => if deletionsOnly = true ∧ 0 ≤ x.2 then ⊤ else f x) (fun c δ => ?_)
      (fun c δ hδ => ?_)]
  · exact ⟨fun h => ⟨hlen, hbound.1, fun _ c hc => (hbound.2 c hc).1, h⟩, fun h => h.2.2.2⟩
  · dsimp only
    split_ifs
    exacts [Or.inr rfl, hunit c δ]
  · dsimp only
    rw [ite_eq_right fun h => absurd h.2 (by omega), hdeletion c δ hδ]

end WantedExt.Biology.CopyNumberProfileWanted
