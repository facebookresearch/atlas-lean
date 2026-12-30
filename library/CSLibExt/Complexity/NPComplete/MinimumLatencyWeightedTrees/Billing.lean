/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinimumLatencyWeightedTrees.Profile
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Sum.Basic
import Mathlib.Tactic.Ring

/-!
# Inversions between paired visits on different arms
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MinimumLatencyWeightedTrees.Loads

open Finset

variable {n m : ℕ}

/-- Indices for the `2 * m` steps between neighbouring positions of an arm. -/
abbrev Gap (m : ℕ) := Fin m × Bool
/-- Indices for the jobs: arm positions, a marker and a guard for each gap, and the final job. -/
abbrev Token (n m : ℕ) := (Fin n × Fin (2 * m + 1)) ⊕ ((Gap m × Bool) ⊕ Unit)

/-- The arm position at which a gap begins. -/
def start (d : Gap m) := 2 * d.1.val + if d.2 then 1 else 0

/-- Every gap begins before the last arm position. -/
theorem start_lt (d : Gap m) : start d < 2 * m := by
  unfold start
  split <;> omega

/-- Different gaps begin at different arm positions. -/
theorem start_inj : Function.Injective (start (m := m)) := by
  rintro ⟨a, u⟩ ⟨b, v⟩ he
  cases u <;> cases v <;> simp [start] at he ⊢ <;> omega

/-- Position `k` on the arm of item `i`, with `k` capped at `2 * m`. -/
def point (i : Fin n) (k : ℕ) : Token n m :=
  .inl (i, ⟨min k (2 * m), by omega⟩)

/-- The marker job of a gap. -/
def marker (d : Gap m) : Token n m := .inr (.inl (d, false))

private def guardAt (d : Gap m) : Token n m := .inr (.inl (d, true))

/-- The heavy final job. -/
def lastJob : Token n m := .inr (.inr ())

/-- The depth of a job. -/
def ratio : Token n m → ℕ
  | .inl (_, k) => 2 * k.val
  | .inr (.inl (d, u)) => 2 * start d + if u then 2 else 1
  | .inr (.inr _) => 4 * m + 2

/-- The mass of the marker of a gap, for total weight `s` and group target `b`. -/
def price (s b : ℕ) (d : Gap m) : ℕ :=
  let x := (d.1.val + 1) * b
  if d.2 then 2 * (1 + (s - x)) else 2 * (1 + x)

/-- The mass of a job. -/
def mass (s b P : ℕ) (w : Fin n → ℕ) : Token n m → ℕ
  | .inl (i, _) => w i
  | .inr (.inl (d, u)) => if u then guardWeight m s else price s b d
  | .inr (.inr _) => P * terminalScale m s

/-- The items charged at a gap: those in groups up to its index, or the other items. -/
def side (d : Gap m) (f : Fin n → ℕ) : Finset (Fin n) :=
  if d.2 then univ.filter (fun i => f i < d.1.val + 1)
  else (univ.filter (fun i => f i < d.1.val + 1))ᶜ

/-- The job just before a gap: a position on the arm of an item, or the marker. -/
def before (d : Gap m) : Option (Fin n) → Token n m
  | none => marker d
  | some i => point i (start d)

/-- The job just after a gap: a position on the arm of an item, or the marker. -/
def after (d : Gap m) : Option (Fin n) → Token n m
  | none => marker d
  | some i => point i (start d + 1)

private def radius : Option (Fin n) → ℕ
  | none => 0
  | some _ => 1

/-- The marker together with the items charged at a gap. -/
def keys (d : Gap m) (f : Fin n → ℕ) : Finset (Option (Fin n)) :=
  insert none ((side d f).image some)

/-- The pair formed by one job after a gap and one job before the same gap. -/
def cell (p : Gap m × Option (Fin n) × Option (Fin n)) : Token n m × Token n m :=
  (after p.1 p.2.1, before p.1 p.2.2)

private theorem cell_inj : Function.Injective (cell (m := m) (n := n)) := by
  rintro ⟨d, a, b⟩ ⟨e, c, h⟩ he
  have hd := start_lt d
  have hh := start_lt e
  have heq : d = e ∧ a = c := by
    have he' := congrArg Prod.fst he
    cases a <;> cases c <;>
      simp only [cell, after, marker, point, Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq,
        Fin.mk.injEq, Option.some.injEq, and_true, reduceCtorEq] at he' ⊢
    · exact he'
    · exact ⟨start_inj (by omega), he'.1⟩
  obtain ⟨rfl, rfl⟩ := heq
  have he' := congrArg Prod.snd he
  cases b <;> cases h <;>
    simp only [cell, before, point, marker, Sum.inl.injEq, Prod.mk.injEq, and_true,
      Option.some.injEq, true_and, reduceCtorEq] at he' ⊢
  exact he'

/-- If `p.1` is visited before `p.2`, the masses times the drop in depth; otherwise zero. -/
def inv (v g : Token n m → ℕ) (p : Token n m × Token n m) :=
  if g p.1 < g p.2 then v p.1 * v p.2 * (ratio p.1 - ratio p.2) else 0

open Classical in
/-- The pairs of jobs after and before a gap, taken over all gaps and the items charged there. -/
noncomputable def billed (f : Fin n → ℕ) (m : ℕ) : Finset (Token n m × Token n m) :=
  ((univ : Finset (Gap m)).sigma fun d => keys d f ×ˢ keys d f).image
    (fun p => cell (p.1, p.2))

variable {g v : Token n m → ℕ} {s b P : ℕ} {w f : Fin n → ℕ}

/-- On the arm of each item `i`, the visit order `g` is paired at `f i`. -/
def Paired (g : Token n m → ℕ) (f : Fin n → ℕ) : Prop :=
  ∀ i, Pairs m (fun k => g (point i k)) (f i)

/-- The visit order `g` gives equal values only to jobs on the same arm. -/
def Exclusive (g : Token n m → ℕ) : Prop :=
  ∀ x y, g x = g y → x = y ∨ ∃ i j k, x = point i j ∧ y = point i k

private theorem grade_eq (hp : Paired g f) (d : Gap m) (a : Option (Fin n)) (ha : a ∈ keys d f) :
    g (after d a) = g (before d a) := by
  rcases d with ⟨t, u⟩
  cases a with
  | none => rfl
  | some i =>
    have hi := hp i t.val t.isLt
    cases u <;> simp only [keys, side, Bool.false_eq_true, ↓reduceIte, Order.lt_add_one_iff,
      compl_filter, not_le, mem_insert, reduceCtorEq, mem_image, mem_filter, mem_univ, true_and,
      Option.some.injEq, exists_eq_right, false_or, after, start, add_zero, before] at ha ⊢
    · rw [ite_eq_right (by omega : ¬f i ≤ t.val)] at hi
      exact hi
    · rw [ite_eq_left (by omega : f i ≤ t.val)] at hi
      exact hi.symm

private theorem grade_inj (he : Exclusive g) (d : Gap m) :
    Function.Injective fun a => g (before d a) := by
  intro a b hab
  rcases he _ _ hab with h | ⟨i, j, k, h, h'⟩
  · cases a <;> cases b <;>
      simp only [before, marker, point, reduceCtorEq, Sum.inl.injEq, Prod.mk.injEq, and_true,
        Option.some.injEq] at h ⊢
    exact h
  · cases a <;> cases b <;>
      simp only [before, marker, point, reduceCtorEq, Sum.inl.injEq, Prod.mk.injEq,
        Fin.mk.injEq, Option.some.injEq] at h h' ⊢
    exact h.1.trans h'.1.symm

private theorem diff_eq (d : Gap m) (a c : Option (Fin n)) :
    ratio (after d a) - ratio (before d c) = radius a + radius c := by
  have h := start_lt d
  cases a <;> cases c <;>
    simp [after, before, ratio, point, marker, radius] <;> omega

private theorem triangle {X : Type} (K : Finset X) (A r h : X → ℕ)
    (hi : Function.Injective h) :
    (∑ i ∈ K, ∑ j ∈ K, if h i < h j then A i * A j * (r i + r j) else 0) +
      ∑ i ∈ K, A i ^ 2 * r i = (∑ i ∈ K, A i * r i) * ∑ i ∈ K, A i := by
  classical
  let z (i j : X) := if h i < h j then A i * A j * (r i + r j) else 0
  let y (i j : X) := A i * r i * A j
  have pointwise (i j : X) : z i j + z j i + (if i = j then 2 * (A i ^ 2 * r i) else 0) =
      y i j + y j i := by
    unfold z y
    rcases lt_trichotomy (h i) (h j) with hl | he | hl
    · rw [ite_eq_left hl, ite_eq_right hl.not_gt, ite_eq_right (mt (congrArg h) hl.ne)]
      ring
    · obtain rfl := hi he
      simp
      ring
    · rw [ite_eq_right hl.not_gt, ite_eq_left hl, ite_eq_right (mt (congrArg h) hl.ne')]
      ring
  have H := sum_congr (s₁ := K) rfl fun i _ =>
    sum_congr (s₁ := K) rfl fun j _ => pointwise i j
  simp only [sum_add_distrib, sum_ite_eq] at H
  have d : (∑ i ∈ K, if i ∈ K then 2 * (A i ^ 2 * r i) else 0) =
      2 * ∑ i ∈ K, A i ^ 2 * r i := by
    rw [mul_sum]
    exact sum_congr rfl fun i hi => ite_eq_left hi
  rw [d, sum_comm (f := fun i j => z j i), sum_comm (f := fun i j => y j i)] at H
  change (∑ i ∈ K, ∑ j ∈ K, z i j) + _ = _
  rw [sum_mul]
  simp_rw [mul_sum]
  change _ = ∑ i ∈ K, ∑ j ∈ K, y i j
  omega

private theorem bill_gap (hp : Paired g f) (he : Exclusive g) (d : Gap m) :
    (∑ a ∈ keys d f, ∑ c ∈ keys d f,
      inv (mass s b P w) g (after d a, before d c)) + ∑ i ∈ side d f, w i ^ 2 =
      (∑ i ∈ side d f, w i) ^ 2 + price s b d * ∑ i ∈ side d f, w i := by
  let A := fun a => mass s b P w (before d a)
  have e (a : Option (Fin n)) : mass s b P w (after d a) = A a := by cases a <;> rfl
  have h := triangle (keys d f) A radius _ (grade_inj he d)
  have hd : (∑ i ∈ keys d f, A i ^ 2 * radius i) = ∑ i ∈ side d f, w i ^ 2 := by
    rw [keys, sum_insert (by simp), sum_image (by exact Option.some_injective _ |>.injOn)]
    simp [A, before, mass, point, radius]
  have h₁ : (∑ i ∈ keys d f, A i * radius i) = ∑ i ∈ side d f, w i := by
    rw [keys, sum_insert (by simp), sum_image (by exact Option.some_injective _ |>.injOn)]
    simp [A, before, mass, point, radius]
  have h₂ : (∑ i ∈ keys d f, A i) = price s b d + ∑ i ∈ side d f, w i := by
    rw [keys, sum_insert (by simp), sum_image (by exact Option.some_injective _ |>.injOn)]
    rfl
  rw [hd, h₁, h₂] at h
  refine Eq.trans ?_ (h.trans (by ring))
  apply congrArg (· + ∑ i ∈ side d f, w i ^ 2)
  refine sum_congr rfl fun a ha => sum_congr rfl fun c _ => ?_
  unfold inv
  dsimp only
  rw [grade_eq hp d a ha, diff_eq, e]

/-- For a paired, exclusive order, the billed cost plus `m` times `∑ i, w i ^ 2` is the charges. -/
theorem bill_eq (hp : Paired g f) (he : Exclusive g) (hs : (∑ i, w i) = s) :
    (∑ p ∈ billed f m, inv (mass s b P w) g p) + m * ∑ i, w i ^ 2 = charges m s b w f := by
  classical
  have hinj : Function.Injective (fun p : Σ _ : Gap m, Option (Fin n) × Option (Fin n) =>
      cell (p.1, p.2)) := by
    rintro ⟨d, x⟩ ⟨e, y⟩ h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (cell_inj h)
    rfl
  rw [billed, sum_image hinj.injOn, sum_sigma, Fintype.sum_prod_type, charges,
    ← Fin.sum_univ_eq_sum_range (fun t => penalty s ((t + 1) * b) (loadBefore w f (t + 1))) m]
  have hc : m * (∑ i, w i ^ 2) = ∑ _ : Fin m, ∑ i, w i ^ 2 := by simp
  rw [hc, ← sum_add_distrib]
  refine sum_congr rfl fun t _ => ?_
  rw [Fintype.sum_bool, sum_product, sum_product]
  let R := side (t, true) f
  have hR : ∑ i ∈ R, w i = loadBefore w f (t.val + 1) := by simp [R, side, sum_filter, loadBefore]
  have hL : ∑ i ∈ side (t, false) f, w i = s - loadBefore w f (t.val + 1) := by
    have ht := sum_add_sum_compl R w
    rw [hR, hs] at ht
    change ∑ i ∈ Rᶜ, w i = _
    omega
  have hsq : (∑ i, w i ^ 2) = (∑ i ∈ side (t, true) f, w i ^ 2) +
      ∑ i ∈ side (t, false) f, w i ^ 2 := (sum_add_sum_compl R _).symm
  dsimp only [cell]
  rw [hsq, add_add_add_comm, bill_gap hp he, bill_gap hp he, hL]
  unfold R at hR
  rw [hR, add_comm]
  rfl

/-- The sum over the items of the weight times the number of separate visits to the arm. -/
def setup (w : Fin n → ℕ) (g : Token n m → ℕ) :=
  ∑ i, w i * #(visits m (fun k => g (point i k)))

/-- The inversion, setup and squared-weight costs of the order `g` fit the allowed bound. -/
def Cheap (s b P : ℕ) (w : Fin n → ℕ) (g : Token n m → ℕ) : Prop :=
  (∑ p, inv (mass s b P w) g p) + terminalScale m s * setup w g + m * ∑ i, w i ^ 2 ≤
    (m + 1) * s * terminalScale m s + excess m s b

private theorem setup_bound (hc : Cheap s b P w g) : setup w g ≤ (m + 1) * s := by
  by_contra! h
  have hd := Nat.mul_le_mul_left (terminalScale m s) h
  rw [Nat.mul_succ, Nat.mul_comm (terminalScale m s) ((m + 1) * s)] at hd
  have := excess_lt m s b
  unfold Cheap at hc
  omega

/-- Every arm position below `2 * m` is the beginning of a gap. -/
theorem gap_exists (k : ℕ) (hk : k < 2 * m) : ∃ d : Gap m, start d = k := by
  refine ⟨(⟨k / 2, by omega⟩, decide (k % 2 = 1)), ?_⟩
  simp [start]
  split <;> omega

private theorem arm_separated (hc : Cheap s b P w g) (he : Exclusive g) (hw : ∀ i, 0 < w i)
    (i : Fin n) : Separated m (fun k => g (point i k)) := by
  intro j k hjk hk
  obtain ⟨d, hd⟩ := gap_exists (m := m) j (by omega)
  have small (a b' : Token n m) : inv (mass s b P w) g (a, b') < guardWeight m s := by
    have hinv := single_le_sum (f := inv (mass s b P w) g) (fun _ _ => Nat.zero_le _)
      (mem_univ (a, b'))
    have := excess_lt m s b
    unfold Cheap at hc
    rw [guardWeight, Nat.mul_add, Nat.mul_one, Nat.mul_comm (terminalScale m s)]
    omega
  have ord (x y : Token n m) (hr : ratio x < ratio y)
      (hv : guardWeight m s ≤ mass s b P w y * mass s b P w x)
      (hne : g x ≠ g y) : g x < g y := by
    by_contra! h
    have hh := small y x
    rw [inv, ite_eq_left (show g y < g x by omega)] at hh
    exact (not_lt_of_ge (hv.trans (Nat.le_mul_of_pos_right _ (Nat.sub_pos_of_lt hr)))) hh
  apply lt_trans (b := g (guardAt d))
  · apply ord
    · simp [guardAt, point, ratio, hd]; omega
    · exact Nat.le_mul_of_pos_right _ (hw i)
    · intro h
      rcases he _ _ h with he' | ⟨a, p, q, -, he'⟩ <;> simp [guardAt, point] at he'
  · apply ord
    · simp [guardAt, point, ratio, hd]; omega
    · exact Nat.le_mul_of_pos_left _ (hw i)
    · intro h
      rcases he _ _ h with he' | ⟨a, p, q, he', -⟩ <;> simp [guardAt, point] at he'

/-- Positive weights of total `m * b` with a cheap, exclusive visit order are balanced. -/
theorem balanced_of_cheap (hc : Cheap s b P w g) (he : Exclusive g)
    (hw : ∀ i, 0 < w i) (hs : (∑ i, w i) = s) (hb : s = m * b) : Balanced m b w := by
  have hsep := arm_separated hc he hw
  have htotal : (∑ i, w i * (m + 1)) = (m + 1) * s := by rw [← sum_mul, hs, mul_comm]
  have hlo (i : Fin n) := Nat.mul_le_mul_left (w i) (visits_lower (hsep i))
  have hu := setup_bound hc
  have hv : ∀ i : Fin n, #(visits m (fun k => g (point i k))) ≤ m + 1 := by
    intro i
    by_contra! hi
    have hlt : (∑ i, w i * (m + 1)) < setup w g :=
      sum_lt_sum (fun j _ => hlo j) ⟨i, mem_univ _, Nat.mul_lt_mul_of_pos_left hi (hw i)⟩
    exact (not_lt_of_ge hu) (htotal ▸ hlt)
  choose f _ hf using fun i => paired_of_visits (hsep i) (hv i)
  refine ⟨hs.trans hb, f, (charges_iff hs hb).mp ?_⟩
  rw [← bill_eq (P := P) (g := g) hf he hs]
  have hinv := sum_le_sum_of_subset (f := inv (mass s b P w) g) (subset_univ (billed f m))
  have hlow : (m + 1) * s ≤ setup w g := htotal ▸ sum_le_sum (fun j _ => hlo j)
  have hmul := Nat.mul_le_mul_right (terminalScale m s) hlow
  rw [Nat.mul_comm (setup w g)] at hmul
  unfold Cheap at hc
  omega

end MetaMathlibExt.Complexity.NPComplete.MinimumLatencyWeightedTrees.Loads
