/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import MathlibExt.Combinatorics.Enumerative.Partition.RookDecomposition
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Data.Finset.NatAntidiagonal
import Mathlib.Data.Int.ModEq
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import MathlibExt.Combinatorics.Enumerative.Partition.RookThreeFormula

/-!
# Complete rook decomposition generating functions and rank-four formulas

This module proves the remaining results from N. Guru Sharan, "Rook Decomposition of the
Partition Function", *Journal of Integer Sequences* 29 (2026), Article 26.2.6:

- The linear recurrence for $R_3(n)$ (`maxRookPartitionCount_three_recurrence`).
- The rational generating functions for $R_4(n)$ and $R_5(n)$
  (`maxRookPartitionCount_four_genFun`, `maxRookPartitionCount_five_genFun`), proved uniformly
  via a disjoint decomposition of Young diagrams with max-rook number $k$ by the smallest
  missing cell $(i, k - i)$ on the $(k + 1)$-staircase.
- The quasi-polynomial formula, congruence modulo $p$, and cubic asymptotic for $R_4(n)$
  (`maxRookPartitionCount_four_formula`, `maxRookPartitionCount_four_modEq`,
  `maxRookPartitionCount_four_isEquivalent`).
-/

namespace MetaMathlibExt

open PowerSeries

/-- **Linear recurrence for $R_3(n)$.** Let $R_3(n)$ be the number of partitions of $n$ with
max-rook number $3$. For every natural number $n > 14$,
$R_3(n) = 2R_3(n-1) - R_3(n-2) + R_3(n-3) - 2R_3(n-4) + R_3(n-5)$.

Source: N. Guru Sharan, *Rook Decomposition of the Partition Function*,
Journal of Integer Sequences 29 (2026), Article 26.2.6, Corollary 3
(`jis-2026-26.2.6-cor-3`). -/
public theorem maxRookPartitionCount_three_recurrence (n : ℕ) (hn : 14 < n) :
    (maxRookPartitionCount 3 n : ℤ) =
      2 * maxRookPartitionCount 3 (n - 1) - maxRookPartitionCount 3 (n - 2) +
        maxRookPartitionCount 3 (n - 3) - 2 * maxRookPartitionCount 3 (n - 4) +
        maxRookPartitionCount 3 (n - 5) := by
  have hval (k : ℕ) (hk : 9 < k) :
      (maxRookPartitionCount 3 k : ℤ) =
        6 * ((k / 3 : ℕ) : ℤ) ^ 2 +
          ![-15, -11, -7] ⟨k % 3, Nat.mod_lt _ (by decide)⟩ * ((k / 3 : ℕ) : ℤ) +
          ![7, 2, -1] ⟨k % 3, Nat.mod_lt _ (by decide)⟩ := by
    have hdiv : 3 * (k / 3) + k % 3 = k := Nat.div_add_mod k 3
    have h := maxRookPartitionCount_three_formula (k / 3) ⟨k % 3, Nat.mod_lt _ (by decide)⟩
      (by dsimp only; omega)
    simpa [hdiv] using h
  rw [hval n (by omega), hval (n - 1) (by omega), hval (n - 2) (by omega),
    hval (n - 3) (by omega), hval (n - 4) (by omega), hval (n - 5) (by omega)]
  set m := n / 3 with hm_def
  have hm : 5 ≤ m := by omega
  have c1 : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by omega
  have c2 : ((m - 2 : ℕ) : ℤ) = (m : ℤ) - 2 := by omega
  have hmod : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hmod with hr | hr | hr
  · have d1 : (n - 1) / 3 = m - 1 := by omega
    have d2 : (n - 2) / 3 = m - 1 := by omega
    have d3 : (n - 3) / 3 = m - 1 := by omega
    have d4 : (n - 4) / 3 = m - 2 := by omega
    have d5 : (n - 5) / 3 = m - 2 := by omega
    have r1 : (n - 1) % 3 = 2 := by omega
    have r2 : (n - 2) % 3 = 1 := by omega
    have r3 : (n - 3) % 3 = 0 := by omega
    have r4 : (n - 4) % 3 = 2 := by omega
    have r5 : (n - 5) % 3 = 1 := by omega
    simp only [d1, d2, d3, d4, d5, hr, r1, r2, r3, r4, r5]
    norm_num [c1, c2]; ring
  · have d1 : (n - 1) / 3 = m := by omega
    have d2 : (n - 2) / 3 = m - 1 := by omega
    have d3 : (n - 3) / 3 = m - 1 := by omega
    have d4 : (n - 4) / 3 = m - 1 := by omega
    have d5 : (n - 5) / 3 = m - 2 := by omega
    have r1 : (n - 1) % 3 = 0 := by omega
    have r2 : (n - 2) % 3 = 2 := by omega
    have r3 : (n - 3) % 3 = 1 := by omega
    have r4 : (n - 4) % 3 = 0 := by omega
    have r5 : (n - 5) % 3 = 2 := by omega
    simp only [d1, d2, d3, d4, d5, hr, r1, r2, r3, r4, r5]
    norm_num [c1, c2]; ring
  · have d1 : (n - 1) / 3 = m := by omega
    have d2 : (n - 2) / 3 = m := by omega
    have d3 : (n - 3) / 3 = m - 1 := by omega
    have d4 : (n - 4) / 3 = m - 1 := by omega
    have d5 : (n - 5) / 3 = m - 1 := by omega
    have r1 : (n - 1) % 3 = 1 := by omega
    have r2 : (n - 2) % 3 = 0 := by omega
    have r3 : (n - 3) % 3 = 2 := by omega
    have r4 : (n - 4) % 3 = 1 := by omega
    have r5 : (n - 5) % 3 = 0 := by omega
    simp only [d1, d2, d3, d4, d5, hr, r1, r2, r3, r4, r5]
    norm_num [c1]; ring

namespace RookGenFunEngine

open Finset Finset.HasAntidiagonal YoungDiagram PowerSeries

/-! ### Weight enumerators on types with finite fibers -/

private noncomputable def enumerator {α : Type*} (w : α → ℕ) : ℤ⟦X⟧ :=
  mk fun n ↦ (Nat.card {a // w a = n} : ℤ)

private def finiteFibers {α : Type*} (w : α → ℕ) : Prop :=
  ∀ n, Finite {a // w a = n}

private theorem finiteFibers_subtype {α : Type*} {w : α → ℕ} (hw : finiteFibers w)
    (p : α → Prop) : finiteFibers (fun a : Subtype p ↦ w a.1) := by
  intro n
  let _ := hw n
  exact Finite.of_injective (fun a ↦ (⟨a.1.1, a.2⟩ : {x // w x = n}))
    (fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (fun x : {x // w x = n} ↦ x.1) h)))

private theorem enumerator_congr {α β : Type*} (u : α → ℕ) (v : β → ℕ)
    (e : α ≃ β) (h : ∀ a, u a = v (e a)) : enumerator u = enumerator v := by
  ext n
  simp only [enumerator, coeff_mk]
  exact_mod_cast Nat.card_congr (e.subtypeEquiv fun a ↦ by rw [h a])

private def sumFiberEquiv {α β : Type*} (u : α → ℕ) (v : β → ℕ) (n : ℕ) :
    {z : α × β // u z.1 + v z.2 = n} ≃
      (Σ m : antidiagonal n, {a // u a = m.1.1} × {b // v b = m.1.2}) where
  toFun z := ⟨⟨(u z.1.1, v z.1.2), mem_antidiagonal.mpr z.2⟩, ⟨z.1.1, rfl⟩, ⟨z.1.2, rfl⟩⟩
  invFun z := ⟨(z.2.1.1, z.2.2.1), by
    rw [z.2.1.2, z.2.2.2]
    exact mem_antidiagonal.mp z.1.2⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨⟨i, j⟩, hij⟩, ⟨a, ha⟩, ⟨b, hb⟩⟩
    cases ha
    cases hb
    rfl

private theorem enumerator_prod {α β : Type*} {u : α → ℕ} {v : β → ℕ}
    (hu : finiteFibers u) (hv : finiteFibers v) :
    enumerator (fun z : α × β ↦ u z.1 + v z.2) = enumerator u * enumerator v := by
  ext n
  let _ (m : antidiagonal n) : Finite ({a // u a = m.1.1} × {b // v b = m.1.2}) :=
    have := hu m.1.1
    have := hv m.1.2
    inferInstance
  rw [coeff_mul]
  simp only [enumerator, coeff_mk]
  rw [Nat.card_congr (sumFiberEquiv u v n), Nat.card_sigma, Nat.cast_sum]
  simp only [Nat.card_prod, Nat.cast_mul]
  exact sum_attach (antidiagonal n) (fun m ↦
    (Nat.card {a // u a = m.1} : ℤ) * (Nat.card {b // v b = m.2} : ℤ))

private theorem enumerator_sum {α β : Type*} {u : α → ℕ} {v : β → ℕ}
    (hu : finiteFibers u) (hv : finiteFibers v) :
    enumerator (Sum.elim u v) = enumerator u + enumerator v := by
  ext n
  let _ := hu n
  let _ := hv n
  let e : {z : α ⊕ β // Sum.elim u v z = n} ≃
      {a // u a = n} ⊕ {b // v b = n} :=
    { toFun := fun ⟨z, hz⟩ ↦ match z with
        | .inl a => .inl ⟨a, hz⟩
        | .inr b => .inr ⟨b, hz⟩
      invFun := fun z ↦ match z with
        | .inl a => ⟨.inl a.1, a.2⟩
        | .inr b => ⟨.inr b.1, b.2⟩
      left_inv := by rintro ⟨_ | _, _⟩ <;> rfl
      right_inv := by rintro (_ | _) <;> rfl }
  simp [enumerator, Nat.card_congr e]

private theorem enumerator_sigma {ι : Type*} [Fintype ι] {α : ι → Type*}
    {w : ∀ i, α i → ℕ} (hw : ∀ i, finiteFibers (w i)) :
    enumerator (fun z : Σ i, α i ↦ w z.1 z.2) = ∑ i : ι, enumerator (w i) := by
  ext n
  let _ (i : ι) : Finite {a : α i // w i a = n} := hw i n
  let e : {z : Σ i, α i // w z.1 z.2 = n} ≃ Σ i : ι, {a : α i // w i a = n} :=
    { toFun := fun ⟨⟨i, a⟩, h⟩ ↦ ⟨i, ⟨a, h⟩⟩
      invFun := fun ⟨i, ⟨a, h⟩⟩ ↦ ⟨⟨i, a⟩, h⟩
      left_inv := by rintro ⟨⟨_, _⟩, _⟩; rfl
      right_inv := by rintro ⟨_, ⟨_, _⟩⟩; rfl }
  rw [map_sum]
  simp only [enumerator, coeff_mk]
  rw [Nat.card_congr e, Nat.card_sigma, Nat.cast_sum]

private theorem enumerator_split {α : Type*} {w : α → ℕ} (hw : finiteFibers w)
    (p : α → Prop) :
    enumerator w = enumerator (fun a : Subtype p ↦ w a.1) +
      enumerator (fun a : {a // ¬p a} ↦ w a.1) := by
  classical
  rw [← enumerator_sum (finiteFibers_subtype hw p) (finiteFibers_subtype hw _)]
  exact (enumerator_congr _ _ (Equiv.sumCompl p) (by intro a; cases a <;> rfl)).symm

private theorem enumerator_shift {α : Type*} (w : α → ℕ) (k : ℕ) :
    enumerator (fun a ↦ k + w a) = X ^ k * enumerator w := by
  ext n
  rw [coeff_X_pow_mul']
  simp only [enumerator, coeff_mk]
  split_ifs with h
  · have e : {a // k + w a = n} ≃ {a // w a = n - k} :=
      Equiv.subtypeEquivRight fun a ↦ by omega
    rw [Nat.card_congr e]
  · have : IsEmpty {a // k + w a = n} := ⟨fun a ↦ h (by
      have ha : k + w a.1 = n := a.2
      omega)⟩
    simp

private theorem enumerator_zero {α : Type*} [Nonempty α] [Subsingleton α] :
    enumerator (fun _ : α ↦ 0) = 1 := by
  ext n
  cases n with
  | zero => simp [enumerator, Nat.card_unique]
  | succ n => simp [enumerator, coeff_one]

/-! ### Staircase-excess arm sequences and bounded Catalan sequences -/

private def ArmSeq (s : ℕ) :=
  { e : Fin s → ℕ // ∀ (r : ℕ) (h : r + 1 < s), e ⟨r + 1, h⟩ ≤ e ⟨r, by omega⟩ + 1 }

private def armWeight {s : ℕ} (e : ArmSeq s) : ℕ := ∑ r : Fin s, e.1 r

private theorem finiteFibers_armWeight (s : ℕ) : finiteFibers (armWeight (s := s)) := by
  intro n
  refine Finite.of_injective
    (fun x : {e : ArmSeq s // armWeight e = n} ↦
      fun r : Fin s ↦ (⟨x.1.1 r, by
        have hle : x.1.1 r ≤ ∑ i : Fin s, x.1.1 i :=
          Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ r)
        have hx : ∑ i : Fin s, x.1.1 i = n := x.2
        omega⟩ : Fin (n + 1))) ?_
  intro a b h
  apply Subtype.ext
  apply Subtype.ext
  funext r
  have hr := congrArg (fun f : Fin s → Fin (n + 1) ↦ (f r).1) h
  simpa using hr

private noncomputable def armGen (s : ℕ) : ℤ⟦X⟧ := enumerator (armWeight (s := s))

private theorem armGen_zero : armGen 0 = 1 := by
  let _ : Nonempty (ArmSeq 0) := ⟨⟨Fin.elim0, fun r h ↦ by omega⟩⟩
  let _ : Subsingleton (ArmSeq 0) := ⟨fun a b ↦ Subtype.ext (funext fun r ↦ Fin.elim0 r)⟩
  have hw : (armWeight (s := 0)) = fun _ ↦ 0 := funext fun _ ↦ by simp [armWeight]
  rw [armGen, hw]
  exact enumerator_zero

private def BoundAt (m top : ℕ) :=
  { f : Fin m → ℕ //
    (∀ h : 0 < m, f ⟨0, h⟩ ≤ top) ∧
    (∀ (r : ℕ) (h : r + 1 < m), f ⟨r + 1, h⟩ ≤ f ⟨r, by omega⟩ + 1) }

private def boundWeight {m top : ℕ} (f : BoundAt m top) : ℕ := ∑ r : Fin m, f.1 r

private theorem finiteFibers_boundWeight (m top : ℕ) :
    finiteFibers (boundWeight (m := m) (top := top)) := by
  intro n
  refine Finite.of_injective
    (fun x : {f : BoundAt m top // boundWeight f = n} ↦
      fun r : Fin m ↦ (⟨x.1.1 r, by
        have hle : x.1.1 r ≤ ∑ i : Fin m, x.1.1 i :=
          Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ r)
        have hx : ∑ i : Fin m, x.1.1 i = n := x.2
        omega⟩ : Fin (n + 1))) ?_
  intro a b h
  apply Subtype.ext
  apply Subtype.ext
  funext r
  have hr := congrArg (fun f : Fin m → Fin (n + 1) ↦ (f r).1) h
  simpa using hr

private noncomputable def boundAtGen (m top : ℕ) : ℤ⟦X⟧ :=
  enumerator (boundWeight (m := m) (top := top))

private theorem boundAtGen_zero (top : ℕ) : boundAtGen 0 top = 1 := by
  let _ : Nonempty (BoundAt 0 top) := ⟨⟨Fin.elim0, ⟨fun h ↦ by omega, fun r h ↦ by omega⟩⟩⟩
  let _ : Subsingleton (BoundAt 0 top) := ⟨fun a b ↦ Subtype.ext (funext fun r ↦ Fin.elim0 r)⟩
  have hw : (boundWeight (m := 0) (top := top)) = fun _ ↦ 0 := funext fun _ ↦ by simp [boundWeight]
  rw [boundAtGen, hw]
  exact enumerator_zero

private theorem boundAtGen_succ (m top : ℕ) :
    boundAtGen (m + 1) top = ∑ v : Fin (top + 1), X ^ (v : ℕ) * boundAtGen m (v + 1) := by
  let e : BoundAt (m + 1) top ≃ Σ v : Fin (top + 1), BoundAt m (v + 1) :=
    { toFun := fun f ↦
        ⟨⟨f.1 0, Nat.lt_succ_of_le (f.2.1 (Nat.succ_pos m))⟩,
          ⟨fun r ↦ f.1 r.succ,
            ⟨fun h ↦ by simpa [Fin.succ] using f.2.2 0 (Nat.succ_lt_succ h),
              fun r h ↦ by simpa [Fin.succ] using f.2.2 (r + 1) (Nat.succ_lt_succ h)⟩⟩⟩
      invFun := fun ⟨v, g⟩ ↦
        ⟨Fin.cons v.1 g.1,
          ⟨fun _ ↦ Nat.le_of_lt_succ v.2,
            fun r h ↦ by
              cases r with
              | zero =>
                have hm : 0 < m := by omega
                have hg := g.2.1 hm
                simpa [Fin.cons] using hg
              | succ r =>
                have hr : r + 1 < m := by omega
                have hg := g.2.2 r hr
                simpa [Fin.cons] using hg⟩⟩
      left_inv := fun f ↦ by
        apply Subtype.ext
        funext r
        refine Fin.cases ?_ ?_ r
        · simp
        · intro k; simp
      right_inv := fun ⟨v, g⟩ ↦ by
        refine Sigma.ext (Fin.ext rfl) ?_
        apply heq_of_eq
        apply Subtype.ext
        funext r
        simp }
  have hw : ∀ f : BoundAt (m + 1) top,
      boundWeight f = (e f).1.1 + boundWeight (e f).2 := by
    intro f
    unfold boundWeight
    rw [Fin.sum_univ_succ]
    rfl
  rw [boundAtGen,
    enumerator_congr boundWeight
      (fun z : Σ v : Fin (top + 1), BoundAt m (v + 1) ↦ z.1.1 + boundWeight z.2) e hw,
    enumerator_sigma (w := fun (v : Fin (top + 1)) (g : BoundAt m (v + 1)) ↦ v.1 + boundWeight g)
      (fun v ↦ by
        intro n
        have hfin := finiteFibers_boundWeight m (v.1 + 1) (n - v.1)
        refine Finite.of_injective
          (fun x : {g : BoundAt m (v.1 + 1) // v.1 + boundWeight g = n} ↦
            (⟨x.1, by omega⟩ : {g : BoundAt m (v.1 + 1) // boundWeight g = n - v.1}))
          (fun _ _ h ↦ Subtype.ext (congrArg (fun y : {g : BoundAt m (v.1 + 1) //
            boundWeight g = n - v.1} ↦ y.1) h)))]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [enumerator_shift, boundAtGen]

private theorem boundAtGen_one_zero : boundAtGen 0 1 = 1 := boundAtGen_zero 1

private theorem boundAtGen_one_one : boundAtGen 1 1 = 1 + X := by
  simp [boundAtGen_succ, boundAtGen_zero, Fin.sum_univ_succ]

private theorem boundAtGen_two_one : boundAtGen 2 1 = 1 + 2 * X + X ^ 2 + X ^ 3 := by
  simp only [boundAtGen_succ, boundAtGen_zero, Fin.sum_univ_succ, Fin.sum_univ_zero,
    Fin.val_zero, Fin.val_succ]
  norm_num
  ring

private theorem boundAtGen_three_one :
    boundAtGen 3 1 = 1 + 3 * X + 3 * X ^ 2 + 3 * X ^ 3 + 2 * X ^ 4 + X ^ 5 + X ^ 6 := by
  simp only [boundAtGen_succ, boundAtGen_zero, Fin.sum_univ_succ, Fin.sum_univ_zero,
    Fin.val_zero, Fin.val_succ]
  norm_num
  ring

private theorem boundAtGen_four_one :
    boundAtGen 4 1 =
      1 + 4 * X + 6 * X ^ 2 + 7 * X ^ 3 + 7 * X ^ 4 + 5 * X ^ 5 + 5 * X ^ 6 +
        3 * X ^ 7 + 2 * X ^ 8 + X ^ 9 + X ^ 10 := by
  simp only [boundAtGen_succ, boundAtGen_zero, Fin.sum_univ_succ, Fin.sum_univ_zero,
    Fin.val_zero, Fin.val_succ]
  norm_num
  ring

/-! ### Recurrence for `armGen s` -/

private theorem armGen_recurrence (s : ℕ) :
    (1 - X ^ s) * armGen s =
      ∑ i : Fin s, X ^ (i : ℕ) * (armGen i * boundAtGen (s - 1 - i) 1) := by
  classical
  have hsplit := enumerator_split (finiteFibers_armWeight s) (fun e : ArmSeq s ↦ ∀ r, 0 < e.1 r)
  -- Positive case: every entry is at least 1, so subtracting 1 shifts weight by s.
  let ePos : ArmSeq s ≃ {e : ArmSeq s // ∀ r, 0 < e.1 r} :=
    { toFun := fun e ↦
        ⟨⟨fun r ↦ e.1 r + 1, fun r h ↦ by dsimp only; have := e.2 r h; omega⟩,
          fun r ↦ Nat.succ_pos _⟩
      invFun := fun e ↦
        ⟨fun r ↦ e.1.1 r - 1, fun r h ↦ by
          dsimp only
          have h1 := e.1.2 r h
          have h2 := e.2 ⟨r, by omega⟩
          have h3 := e.2 ⟨r + 1, h⟩
          omega⟩
      left_inv := fun e ↦ Subtype.ext (funext fun r ↦ Nat.add_sub_cancel _ _)
      right_inv := fun e ↦ Subtype.ext (Subtype.ext (funext fun r ↦ by
        have := e.2 r; dsimp; omega)) }
  have hPos : enumerator (fun e : {e : ArmSeq s // ∀ r, 0 < e.1 r} ↦ armWeight e.1) =
      X ^ s * armGen s := by
    rw [armGen, ← enumerator_shift]
    exact (enumerator_congr _ _ ePos fun e ↦ by
      unfold armWeight
      change s + ∑ r : Fin s, e.1 r = ∑ r : Fin s, (e.1 r + 1)
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, mul_one, add_comm]).symm
  -- Zero-hit case: split by the smallest index i with e i = 0.
  let zeroSeq (z : Σ i : Fin s, ArmSeq i.1 × BoundAt (s - 1 - i.1) 1) :
      {e : ArmSeq s // ¬ ∀ r, 0 < e.1 r} :=
    ⟨⟨fun r ↦
        if h1 : r.1 < z.1.1 then z.2.1.1 ⟨r.1, h1⟩ + 1
        else if h2 : r.1 = z.1.1 then 0
        else z.2.2.1 ⟨r.1 - (z.1.1 + 1), by omega⟩,
      fun r hr ↦ by
        dsimp only
        by_cases h1 : r + 1 < z.1.1
        · have h0 : r < z.1.1 := by omega
          simp only [h1, h0, ↓reduceDIte]
          have := z.2.1.2 r h1; omega
        · by_cases h2 : r + 1 = z.1.1
          · have h0 : r < z.1.1 := by omega
            simp only [h2, lt_irrefl, h0, ↓reduceDIte]; omega
          · by_cases h3 : r = z.1.1
            · have h1' : ¬ (z.1.1 + 1 < z.1.1) := by omega
              have h2' : ¬ (z.1.1 + 1 = z.1.1) := by omega
              simp only [h3, h1', h2', lt_irrefl, ↓reduceDIte]
              have h0' : 0 < s - 1 - z.1.1 := by omega
              have hsuf := z.2.2.2.1 h0'
              have harg : (⟨z.1.1 + 1 - (z.1.1 + 1), by omega⟩ : Fin (s - 1 - z.1.1)) =
                  ⟨0, h0'⟩ := Fin.ext (by dsimp only; omega)
              rw [harg]; omega
            · have h0 : ¬ r < z.1.1 := by omega
              simp only [h1, h2, h0, h3, ↓reduceDIte]
              have hsuf := z.2.2.2.2 (r - (z.1.1 + 1)) (by omega)
              have harg : (⟨r + 1 - (z.1.1 + 1), by omega⟩ : Fin (s - 1 - z.1.1)) =
                  ⟨r - (z.1.1 + 1) + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
              rw [harg]; exact hsuf⟩,
      by
        intro hall
        have hi0 := hall z.1
        simp only [lt_irrefl, ↓reduceDIte] at hi0⟩
  let eZero : {e : ArmSeq s // ¬ ∀ r, 0 < e.1 r} ≃
      Σ i : Fin s, ArmSeq i.1 × BoundAt (s - 1 - i.1) 1 := by
    refine (Equiv.ofBijective zeroSeq ⟨?_, ?_⟩).symm
    · rintro ⟨i₁, pre₁, suf₁⟩ ⟨i₂, pre₂, suf₂⟩ h
      have hfun : ∀ r : Fin s, (zeroSeq ⟨i₁, pre₁, suf₁⟩).1.1 r =
          (zeroSeq ⟨i₂, pre₂, suf₂⟩).1.1 r :=
        fun r ↦ congrArg (fun y : {e : ArmSeq s // ¬ ∀ r, 0 < e.1 r} ↦ y.1.1 r) h
      have hi : i₁ = i₂ := by
        apply Fin.ext
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hv := hfun i₁
          simp only [zeroSeq, lt_irrefl, ↓reduceDIte, hlt] at hv
          omega
        · have hv := hfun i₂
          simp only [zeroSeq, lt_irrefl, ↓reduceDIte, hgt] at hv
          omega
      subst hi
      refine Sigma.ext rfl (heq_of_eq (Prod.ext ?_ ?_))
      · apply Subtype.ext
        funext r
        have hv := hfun ⟨r.1, by have hr := r.2; dsimp only at hr; omega⟩
        simp only [zeroSeq, r.2, ↓reduceDIte, Fin.eta] at hv
        dsimp only at hv ⊢
        omega
      · apply Subtype.ext
        funext u
        have hu := u.2
        dsimp only at hu
        have hv := hfun ⟨i₁.1 + 1 + u.1, by omega⟩
        have h1 : ¬ (i₁.1 + 1 + u.1 < i₁.1) := by omega
        have h2 : ¬ (i₁.1 + 1 + u.1 = i₁.1) := by omega
        simp only [zeroSeq, h1, h2, ↓reduceDIte] at hv
        have harg : (⟨i₁.1 + 1 + u.1 - (i₁.1 + 1), by omega⟩ : Fin (s - 1 - i₁.1)) = u :=
          Fin.ext (by dsimp; omega)
        rw [harg] at hv
        exact hv
    · rintro ⟨e, he⟩
      have hex : ∃ r : ℕ, ∃ h : r < s, e.1 ⟨r, h⟩ = 0 := by
        by_contra hall
        push Not at hall
        exact he fun r ↦ Nat.pos_of_ne_zero (hall r.1 r.2)
      let i := Nat.find hex
      have hi_spec : ∃ h : i < s, e.1 ⟨i, h⟩ = 0 := Nat.find_spec hex
      have hi_lt : i < s := hi_spec.1
      have hi_eq : e.1 ⟨i, hi_lt⟩ = 0 := hi_spec.2
      have hi_min : ∀ r : ℕ, (hr : r < i) → 0 < e.1 ⟨r, by omega⟩ := by
        intro r hr
        have hne := Nat.find_min hex hr
        push Not at hne
        exact Nat.pos_of_ne_zero (hne (by omega))
      refine ⟨⟨⟨i, hi_lt⟩,
        ⟨fun r ↦ e.1 ⟨r.1, by have := r.2; omega⟩ - 1, fun r hr ↦ by
          dsimp only at hr ⊢
          have h1 := e.2 r (by omega)
          have h2 := hi_min r (by omega)
          have h3 := hi_min (r + 1) hr
          omega⟩,
        ⟨fun u ↦ e.1 ⟨i + 1 + u.1, by have hu := u.2; dsimp only at hu; omega⟩,
          ⟨fun hm ↦ by
            dsimp only at hm ⊢
            have h1 := e.2 i (by omega)
            simp only [hi_eq, zero_add] at h1
            simpa [Nat.add_zero] using h1,
            fun r hr ↦ by
              dsimp only at hr ⊢
              have h1 := e.2 (i + 1 + r) (by omega)
              have harg : (⟨i + 1 + (r + 1), by omega⟩ : Fin s) =
                  ⟨(i + 1 + r) + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
              rw [harg]
              exact h1⟩⟩⟩, ?_⟩
      apply Subtype.ext
      apply Subtype.ext
      funext r
      dsimp only [zeroSeq]
      split_ifs with h1 h2
      · have hpos := hi_min r.1 h1
        have harg : (⟨r.1, by omega⟩ : Fin s) = r := Fin.ext rfl
        rw [harg] at hpos ⊢
        omega
      · have hr : r = ⟨i, hi_lt⟩ := Fin.ext h2
        rw [hr, hi_eq]
      · exact congrArg e.1 (Fin.ext (by dsimp; omega))
  have hZeroW : ∀ x : {e : ArmSeq s // ¬ ∀ r, 0 < e.1 r},
      armWeight x.1 = (eZero x).1.1 + (armWeight (eZero x).2.1 + boundWeight (eZero x).2.2) := by
    intro x
    have hx : zeroSeq (eZero x) = x := eZero.symm_apply_apply x
    generalize eZero x = z at hx ⊢
    rcases z with ⟨i, pre, suf⟩
    have hval : x.1.1 = (zeroSeq ⟨i, pre, suf⟩).1.1 :=
      congrArg (fun y : {e : ArmSeq s // ¬ ∀ r, 0 < e.1 r} ↦ y.1.1) hx.symm
    unfold armWeight boundWeight
    rw [hval]
    have hsum : ∑ r : Fin s, (zeroSeq ⟨i, pre, suf⟩).1.1 r =
        (∑ r : Fin i.1, (pre.1 r + 1)) + ∑ u : Fin (s - 1 - i.1), suf.1 u := by
      have hsplit1 : (Finset.univ : Finset (Fin s)) =
          (Finset.univ.filter fun r : Fin s ↦ r.1 < i.1) ∪
          (Finset.univ.filter fun r : Fin s ↦ ¬ r.1 < i.1) :=
        (Finset.filter_union_filter_not_eq _ _).symm
      rw [hsplit1, Finset.sum_union (Finset.disjoint_filter_filter_not _ _ _)]
      have hA : ∑ r ∈ Finset.univ.filter (fun r : Fin s ↦ r.1 < i.1),
            (zeroSeq ⟨i, pre, suf⟩).1.1 r = ∑ r : Fin i.1, (pre.1 r + 1) := by
        refine Finset.sum_bij (fun r hr ↦ ⟨r.1, (Finset.mem_filter.mp hr).2⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun a _ b _ h ↦ Fin.ext (congrArg (Fin.val (n := i.1)) h))
          (fun r _ ↦ ⟨⟨r.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.2⟩, rfl⟩)
          (fun r hr ↦ ?_)
        have hlt : r.1 < i.1 := (Finset.mem_filter.mp hr).2
        simp [zeroSeq, hlt]
      have hB : ∑ r ∈ Finset.univ.filter (fun r : Fin s ↦ ¬ r.1 < i.1),
            (zeroSeq ⟨i, pre, suf⟩).1.1 r = ∑ u : Fin (s - 1 - i.1), suf.1 u := by
        have hsplit2 : Finset.univ.filter (fun r : Fin s ↦ ¬ r.1 < i.1) =
            insert i (Finset.univ.filter (fun r : Fin s ↦ i.1 < r.1)) := by
          ext r
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff]
          omega
        rw [hsplit2, Finset.sum_insert (by simp)]
        have hi0 : (zeroSeq ⟨i, pre, suf⟩).1.1 i = 0 := by
          simp [zeroSeq]
        rw [hi0, zero_add]
        refine Finset.sum_bij (fun r hr ↦ ⟨r.1 - (i.1 + 1), by
            have := (Finset.mem_filter.mp hr).2; have := r.2; omega⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun a ha b hb h ↦ by
            have ha' := (Finset.mem_filter.mp ha).2
            have hb' := (Finset.mem_filter.mp hb).2
            have hv := congrArg (Fin.val (n := s - 1 - i.1)) h
            dsimp at hv
            exact Fin.ext (by omega))
          (fun u _ ↦ ⟨⟨i.1 + 1 + u.1, by have := u.2; have := i.2; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩,
            Fin.ext (by dsimp; omega)⟩)
          (fun r hr ↦ ?_)
        have hgt : i.1 < r.1 := (Finset.mem_filter.mp hr).2
        have h1 : ¬ r.1 < i.1 := by omega
        have h2 : ¬ r.1 = i.1 := by omega
        simp [zeroSeq, h1, h2]
      rw [hA, hB]
    rw [hsum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one]
    dsimp only
    omega
  have hZero : enumerator (fun e : {e : ArmSeq s // ¬ ∀ r, 0 < e.1 r} ↦ armWeight e.1) =
      ∑ i : Fin s, X ^ (i : ℕ) * (armGen i * boundAtGen (s - 1 - i) 1) := by
    rw [enumerator_congr (fun e : {e : ArmSeq s // ¬ ∀ r, 0 < e.1 r} ↦ armWeight e.1)
        (fun z : Σ i : Fin s, ArmSeq i.1 × BoundAt (s - 1 - i.1) 1 ↦
          z.1.1 + (armWeight z.2.1 + boundWeight z.2.2)) eZero hZeroW,
      enumerator_sigma
        (w := fun (i : Fin s) (p : ArmSeq i.1 × BoundAt (s - 1 - i.1) 1) ↦
          i.1 + (armWeight p.1 + boundWeight p.2))
        (fun i ↦ by
          intro n
          have hf1 := finiteFibers_armWeight i.1
          have hf2 := finiteFibers_boundWeight (s - 1 - i.1) 1
          have hprod : finiteFibers (fun p : ArmSeq i.1 × BoundAt (s - 1 - i.1) 1 ↦
              armWeight p.1 + boundWeight p.2) := by
            intro m
            let _ (a : antidiagonal m) :
                Fintype ({x : ArmSeq i.1 // armWeight x = a.1.1} ×
                  {y : BoundAt (s - 1 - i.1) 1 // boundWeight y = a.1.2}) :=
              have := hf1 a.1.1
              have := hf2 a.1.2
              Fintype.ofFinite _
            exact Finite.of_equiv _ (sumFiberEquiv armWeight boundWeight m).symm
          have hfin := hprod (n - i.1)
          exact Finite.of_injective
            (fun x : {p : ArmSeq i.1 × BoundAt (s - 1 - i.1) 1 //
                i.1 + (armWeight p.1 + boundWeight p.2) = n} ↦
              (⟨x.1, by omega⟩ : {p // armWeight p.1 + boundWeight p.2 = n - i.1}))
            (fun _ _ h ↦ Subtype.ext (congrArg (fun y : {p : ArmSeq i.1 ×
              BoundAt (s - 1 - i.1) 1 // armWeight p.1 + boundWeight p.2 = n - i.1} ↦ y.1) h)))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [enumerator_shift, enumerator_prod (finiteFibers_armWeight i.1)
      (finiteFibers_boundWeight (s - 1 - i.1) 1), armGen, boundAtGen]
  change armGen s = _ at hsplit
  rw [hPos, hZero] at hsplit
  rw [sub_mul, one_mul]
  exact (eq_sub_of_add_eq' hsplit.symm).symm

/-! ### Explicit cleared-denominator polynomials for `armGen 1` through `armGen 5` -/

private theorem armGen_one_cleared : (1 - X) * armGen 1 = 1 := by
  have h := armGen_recurrence 1
  simp only [Fin.sum_univ_one, Fin.val_zero, Nat.reduceSub, pow_zero, one_mul,
    armGen_zero, boundAtGen_one_zero, pow_one] at h
  exact h

private theorem armGen_two_cleared :
    (1 - X) * (1 - X ^ 2) * armGen 2 = 1 + X - X ^ 2 := by
  have h := armGen_recurrence 2
  simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, Nat.reduceSub, pow_zero, pow_one,
    one_mul, armGen_zero, boundAtGen_one_one, boundAtGen_one_zero, mul_one] at h
  calc
    (1 - X) * (1 - X ^ 2) * armGen 2 = (1 - X) * ((1 - X ^ 2) * armGen 2) := by ring
    _ = (1 - X) * (1 + X + X * armGen 1) := by rw [h]
    _ = (1 - X) * (1 + X) + X * ((1 - X) * armGen 1) := by ring
    _ = 1 + X - X ^ 2 := by rw [armGen_one_cleared]; ring

private theorem armGen_three_cleared :
    (1 - X) * (1 - X ^ 2) * (1 - X ^ 3) * armGen 3 =
      1 + 2 * X - X ^ 3 - 2 * X ^ 4 + X ^ 6 := by
  have h := armGen_recurrence 3
  simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceSub,
    pow_zero, pow_one, one_mul, armGen_zero, boundAtGen_two_one, boundAtGen_one_one,
    boundAtGen_one_zero, mul_one] at h
  calc
    (1 - X) * (1 - X ^ 2) * (1 - X ^ 3) * armGen 3
      = (1 - X) * (1 - X ^ 2) * ((1 - X ^ 3) * armGen 3) := by ring
    _ = (1 - X) * (1 - X ^ 2) *
          (1 + 2 * X + X ^ 2 + X ^ 3 + X * (armGen 1 * (1 + X)) + X ^ 2 * armGen 2) := by rw [h]
    _ = (1 - X) * (1 - X ^ 2) * (1 + 2 * X + X ^ 2 + X ^ 3) +
          X * (1 + X) * (1 - X ^ 2) * ((1 - X) * armGen 1) +
          X ^ 2 * ((1 - X) * (1 - X ^ 2) * armGen 2) := by ring
    _ = 1 + 2 * X - X ^ 3 - 2 * X ^ 4 + X ^ 6 := by
        rw [armGen_one_cleared, armGen_two_cleared]; ring

private theorem armGen_four_cleared :
    (1 - X) * (1 - X ^ 2) * (1 - X ^ 3) * (1 - X ^ 4) * armGen 4 =
      1 + 3 * X + 2 * X ^ 2 - 3 * X ^ 4 - 5 * X ^ 5 - X ^ 6 + 3 * X ^ 8 + 2 * X ^ 9 - X ^ 12 := by
  have h := armGen_recurrence 4
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ,
    Nat.reduceAdd, Nat.reduceSub, pow_zero, pow_one, one_mul, add_zero, armGen_zero,
    boundAtGen_three_one, boundAtGen_two_one, boundAtGen_one_one, boundAtGen_one_zero,
    mul_one] at h
  calc
    (1 - X) * (1 - X ^ 2) * (1 - X ^ 3) * (1 - X ^ 4) * armGen 4
      = (1 - X) * (1 - X ^ 2) * (1 - X ^ 3) * ((1 - X ^ 4) * armGen 4) := by ring
    _ = (1 - X) * (1 - X ^ 2) * (1 - X ^ 3) *
          (1 + 3 * X + 3 * X ^ 2 + 3 * X ^ 3 + 2 * X ^ 4 + X ^ 5 + X ^ 6) +
        X * (1 + 2 * X + X ^ 2 + X ^ 3) * (1 - X ^ 2) * (1 - X ^ 3) * ((1 - X) * armGen 1) +
        X ^ 2 * (1 + X) * (1 - X ^ 3) * ((1 - X) * (1 - X ^ 2) * armGen 2) +
        X ^ 3 * ((1 - X) * (1 - X ^ 2) * (1 - X ^ 3) * armGen 3) := by rw [h]; ring
    _ = 1 + 3 * X + 2 * X ^ 2 - 3 * X ^ 4 - 5 * X ^ 5 - X ^ 6 +
          3 * X ^ 8 + 2 * X ^ 9 - X ^ 12 := by
        rw [armGen_one_cleared, armGen_two_cleared, armGen_three_cleared]; ring

private theorem armGen_five_cleared :
    (1 - X) * (1 - X ^ 2) * (1 - X ^ 3) * (1 - X ^ 4) * (1 - X ^ 5) * armGen 5 =
      1 + 4 * X + 5 * X ^ 2 + 3 * X ^ 3 - X ^ 4 - 8 * X ^ 5 - 9 * X ^ 6 - 8 * X ^ 7 -
        2 * X ^ 8 + 5 * X ^ 9 + 9 * X ^ 10 + 7 * X ^ 11 + 3 * X ^ 12 - X ^ 13 -
        4 * X ^ 14 - 2 * X ^ 15 - 2 * X ^ 16 + X ^ 20 := by
  have h := armGen_recurrence 5
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ,
    Nat.reduceAdd, Nat.reduceSub, pow_zero, pow_one, one_mul, add_zero, armGen_zero,
    boundAtGen_four_one, boundAtGen_three_one, boundAtGen_two_one, boundAtGen_one_one,
    boundAtGen_one_zero, mul_one] at h
  calc
    (1 - X) * (1 - X ^ 2) * (1 - X ^ 3) * (1 - X ^ 4) * (1 - X ^ 5) * armGen 5
      = (1 - X) * (1 - X ^ 2) * (1 - X ^ 3) * (1 - X ^ 4) * ((1 - X ^ 5) * armGen 5) := by ring
    _ = (1 - X) * (1 - X ^ 2) * (1 - X ^ 3) * (1 - X ^ 4) *
          (1 + 4 * X + 6 * X ^ 2 + 7 * X ^ 3 + 7 * X ^ 4 + 5 * X ^ 5 + 5 * X ^ 6 +
            3 * X ^ 7 + 2 * X ^ 8 + X ^ 9 + X ^ 10) +
        X * (1 + 3 * X + 3 * X ^ 2 + 3 * X ^ 3 + 2 * X ^ 4 + X ^ 5 + X ^ 6) *
          (1 - X ^ 2) * (1 - X ^ 3) * (1 - X ^ 4) * ((1 - X) * armGen 1) +
        X ^ 2 * (1 + 2 * X + X ^ 2 + X ^ 3) * (1 - X ^ 3) * (1 - X ^ 4) *
          ((1 - X) * (1 - X ^ 2) * armGen 2) +
        X ^ 3 * (1 + X) * (1 - X ^ 4) * ((1 - X) * (1 - X ^ 2) * (1 - X ^ 3) * armGen 3) +
        X ^ 4 * ((1 - X) * (1 - X ^ 2) * (1 - X ^ 3) * (1 - X ^ 4) * armGen 4) := by rw [h]; ring
    _ = 1 + 4 * X + 5 * X ^ 2 + 3 * X ^ 3 - X ^ 4 - 8 * X ^ 5 - 9 * X ^ 6 - 8 * X ^ 7 -
          2 * X ^ 8 + 5 * X ^ 9 + 9 * X ^ 10 + 7 * X ^ 11 + 3 * X ^ 12 - X ^ 13 -
          4 * X ^ 14 - 2 * X ^ 15 - 2 * X ^ 16 + X ^ 20 := by
        rw [armGen_one_cleared, armGen_two_cleared, armGen_three_cleared, armGen_four_cleared]; ring

/-! ### General bijection between rank-`k` diagrams and pairs of staircase-excess arms -/

private def rankDiagram (k : ℕ) (i : Fin (k + 1)) (top : ArmSeq i.1) (bot : ArmSeq (k - i.1)) :
    YoungDiagram := by
  let M := k + 1 + armWeight top + armWeight bot
  refine ⟨((Finset.range M) ×ˢ (Finset.range M)).filter fun p ↦
      p.1 + p.2 < k ∨
      (∃ h : p.1 < i.1, p.2 < k - p.1 + 1 + top.1 ⟨p.1, h⟩) ∨
      (∃ h : p.2 < k - i.1, p.1 < k - p.2 + bot.1 ⟨p.2, h⟩), ?_⟩
  intro ⟨r₂, c₂⟩ ⟨r₁, c₁⟩ hle hmem
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hmem ⊢
  obtain ⟨⟨hr₂, hc₂⟩, hcond⟩ := hmem
  have hr : r₁ ≤ r₂ := hle.1
  have hc : c₁ ≤ c₂ := hle.2
  refine ⟨⟨by omega, by omega⟩, ?_⟩
  rcases hcond with hst | ⟨h2, hc2⟩ | ⟨h2, hr2⟩
  · exact Or.inl (by omega)
  · have h1 : r₁ < i.1 := by omega
    have hmono : ∀ r : ℕ, (h : r < i.1) → r₁ ≤ r →
        k - r + 1 + top.1 ⟨r, h⟩ ≤ k - r₁ + 1 + top.1 ⟨r₁, h1⟩ := by
      intro r
      induction r with
      | zero =>
        intro h hle
        have hr1 : r₁ = 0 := by omega
        subst hr1; exact le_rfl
      | succ r ih =>
        intro h hle
        by_cases heq : r₁ = r + 1
        · subst heq; exact le_rfl
        · have hprev := ih (by omega) (by omega)
          have hstep := top.2 r h
          omega
    have hbd := hmono r₂ h2 hr
    exact Or.inr (Or.inl ⟨h1, by omega⟩)
  · have h1 : c₁ < k - i.1 := by omega
    have hmono : ∀ c : ℕ, (h : c < k - i.1) → c₁ ≤ c →
        k - c + bot.1 ⟨c, h⟩ ≤ k - c₁ + bot.1 ⟨c₁, h1⟩ := by
      intro c
      induction c with
      | zero =>
        intro h hle
        have hc1 : c₁ = 0 := by omega
        subst hc1; exact le_rfl
      | succ c ih =>
        intro h hle
        by_cases heq : c₁ = c + 1
        · subst heq; exact le_rfl
        · have hprev := ih (by omega) (by omega)
          have hstep := bot.2 c h
          omega
    have hbd := hmono c₂ h2 hc
    exact Or.inr (Or.inr ⟨h1, by omega⟩)

private theorem mem_rankDiagram (k : ℕ) (i : Fin (k + 1)) (top : ArmSeq i.1)
    (bot : ArmSeq (k - i.1)) (r c : ℕ) :
    (r, c) ∈ rankDiagram k i top bot ↔
      r + c < k ∨
      (∃ h : r < i.1, c < k - r + 1 + top.1 ⟨r, h⟩) ∨
      (∃ h : c < k - i.1, r < k - c + bot.1 ⟨c, h⟩) := by
  change (r, c) ∈ (rankDiagram k i top bot).cells ↔ _
  simp only [rankDiagram, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  rcases h with hst | ⟨hr, hc⟩ | ⟨hc, hr⟩
  · omega
  · have hle : top.1 ⟨r, hr⟩ ≤ armWeight top :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ _)
    omega
  · have hle : bot.1 ⟨c, hc⟩ ≤ armWeight bot :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ _)
    omega

private theorem card_rankDiagram (k : ℕ) (i : Fin (k + 1)) (top : ArmSeq i.1)
    (bot : ArmSeq (k - i.1)) :
    (rankDiagram k i top bot).card =
      k * (k + 1) / 2 + (i.1 + (armWeight top + armWeight bot)) := by
  let S : Finset (ℕ × ℕ) :=
    (Finset.range k).biUnion fun r ↦ (Finset.range (k - r)).map
      ⟨fun c ↦ (r, c), fun _ _ h ↦ (Prod.mk.inj h).2⟩
  let T : Finset (ℕ × ℕ) :=
    (Finset.univ : Finset (Fin i.1)).biUnion fun r ↦
      (Finset.range (1 + top.1 r)).map
        ⟨fun d ↦ (r.1, k - r.1 + d), fun _ _ h ↦ by have := (Prod.mk.inj h).2; omega⟩
  let B : Finset (ℕ × ℕ) :=
    (Finset.univ : Finset (Fin (k - i.1))).biUnion fun c ↦
      (Finset.range (bot.1 c)).map
        ⟨fun d ↦ (k - c.1 + d, c.1), fun _ _ h ↦ by have := (Prod.mk.inj h).1; omega⟩
  have hmemS (r c : ℕ) : (r, c) ∈ S ↔ r + c < k := by
    simp only [S, Finset.mem_biUnion, Finset.mem_range, Finset.mem_map]
    constructor
    · rintro ⟨r', hr', c', hc', h⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      omega
    · intro h
      exact ⟨r, by omega, c, by omega, rfl⟩
  have hmemT (r c : ℕ) :
      (r, c) ∈ T ↔ ∃ h : r < i.1, k - r ≤ c ∧ c < k - r + 1 + top.1 ⟨r, h⟩ := by
    simp only [T, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_range, Finset.mem_map]
    constructor
    · rintro ⟨⟨r', hr'⟩, d, hd, h⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      dsimp only at hd ⊢
      exact ⟨hr', by omega, by omega⟩
    · rintro ⟨hr, hge, hlt⟩
      refine ⟨⟨r, hr⟩, c - (k - r), by omega, ?_⟩
      exact Prod.ext rfl (by change k - r + (c - (k - r)) = c; omega)
  have hmemB (r c : ℕ) :
      (r, c) ∈ B ↔ ∃ h : c < k - i.1, k - c ≤ r ∧ r < k - c + bot.1 ⟨c, h⟩ := by
    simp only [B, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_range, Finset.mem_map]
    constructor
    · rintro ⟨⟨c', hc'⟩, d, hd, h⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      dsimp only at hd ⊢
      exact ⟨hc', by omega, by omega⟩
    · rintro ⟨hc, hge, hlt⟩
      refine ⟨⟨c, hc⟩, r - (k - c), by omega, ?_⟩
      exact Prod.ext (by change k - c + (r - (k - c)) = r; omega) rfl
  have hcells : (rankDiagram k i top bot).cells = S ∪ (T ∪ B) := by
    ext ⟨r, c⟩
    rw [mem_cells, mem_rankDiagram, Finset.mem_union, Finset.mem_union, hmemS, hmemT, hmemB]
    constructor
    · rintro (hst | ⟨hr, hc⟩ | ⟨hc, hr⟩)
      · exact Or.inl hst
      · by_cases hlt : r + c < k
        · exact Or.inl hlt
        · exact Or.inr (Or.inl ⟨hr, by omega, hc⟩)
      · by_cases hlt : r + c < k
        · exact Or.inl hlt
        · exact Or.inr (Or.inr ⟨hc, by omega, hr⟩)
    · rintro (hst | ⟨hr, _, hc⟩ | ⟨hc, _, hr⟩)
      · exact Or.inl hst
      · exact Or.inr (Or.inl ⟨hr, hc⟩)
      · exact Or.inr (Or.inr ⟨hc, hr⟩)
  have hdisjST : Disjoint S (T ∪ B) := by
    rw [Finset.disjoint_left]
    rintro ⟨r, c⟩ hS hTB
    rw [hmemS] at hS
    rw [Finset.mem_union, hmemT, hmemB] at hTB
    rcases hTB with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega
  have hdisjTB : Disjoint T B := by
    rw [Finset.disjoint_left]
    rintro ⟨r, c⟩ hT hB
    rw [hmemT] at hT
    rw [hmemB] at hB
    obtain ⟨_, _, _⟩ := hT
    obtain ⟨_, _, _⟩ := hB
    omega
  have hcardS : S.card = k * (k + 1) / 2 := by
    rw [Finset.card_biUnion (fun a _ b _ hab ↦ by
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_map] at hp1 hp2
      obtain ⟨_, _, rfl⟩ := hp1
      obtain ⟨_, _, h⟩ := hp2
      exact hab (Prod.mk.inj h).1.symm)]
    simp only [Finset.card_map, Finset.card_range]
    clear S T B hmemS hmemT hmemB hcells hdisjST hdisjTB top bot i
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ']
      simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub, ih]
      have hmul : (k + 1) * (k + 1 + 1) = k * (k + 1) + 2 * (k + 1) := by ring
      rw [hmul, Nat.add_mul_div_left _ _ (by decide), add_comm]
  have hcardT : T.card = i.1 + armWeight top := by
    rw [Finset.card_biUnion (fun a _ b _ hab ↦ by
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_map] at hp1 hp2
      obtain ⟨_, _, rfl⟩ := hp1
      obtain ⟨_, _, h⟩ := hp2
      exact hab (Fin.ext (Prod.mk.inj h).1.symm))]
    simp only [Finset.card_map, Finset.card_range, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one, armWeight]
  have hcardB : B.card = armWeight bot := by
    rw [Finset.card_biUnion (fun a _ b _ hab ↦ by
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_map] at hp1 hp2
      obtain ⟨_, _, rfl⟩ := hp1
      obtain ⟨_, _, h⟩ := hp2
      exact hab (Fin.ext (Prod.mk.inj h).2.symm))]
    simp only [Finset.card_map, Finset.card_range, armWeight]
  change (rankDiagram k i top bot).cells.card = _
  rw [hcells, Finset.card_union_of_disjoint hdisjST, Finset.card_union_of_disjoint hdisjTB,
    hcardS, hcardT, hcardB]
  omega

private theorem rankDiagram_rook (k : ℕ) (i : Fin (k + 1)) (top : ArmSeq i.1)
    (bot : ArmSeq (k - i.1)) :
    boardMaxRookNumber (rankDiagram k i top bot).cells = k := by
  have hge : k ≤ boardMaxRookNumber (rankDiagram k i top bot).cells := by
    rw [le_boardMaxRookNumber_iff_hasStaircase]
    intro r c hrc
    exact (mem_rankDiagram k i top bot r c).mpr (Or.inl (by omega))
  have hnot : ¬ (k + 1 ≤ boardMaxRookNumber (rankDiagram k i top bot).cells) := by
    rw [le_boardMaxRookNumber_iff_hasStaircase]
    intro hst
    have hmem := hst i.1 (k - i.1) (by omega)
    rw [mem_rankDiagram] at hmem
    rcases hmem with h1 | ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
  omega

private noncomputable def rankDiagramEquiv (k : ℕ) :
    {μ : YoungDiagram // boardMaxRookNumber μ.cells = k} ≃
      Σ i : Fin (k + 1), ArmSeq i.1 × ArmSeq (k - i.1) := by
  refine Equiv.ofBijective
    (fun z : Σ i : Fin (k + 1), ArmSeq i.1 × ArmSeq (k - i.1) ↦
      (⟨rankDiagram k z.1 z.2.1 z.2.2, rankDiagram_rook k z.1 z.2.1 z.2.2⟩ :
        {μ : YoungDiagram // boardMaxRookNumber μ.cells = k})) ⟨?_, ?_⟩ |>.symm
  · rintro ⟨i₁, top₁, bot₁⟩ ⟨i₂, top₂, bot₂⟩ h
    have heq : rankDiagram k i₁ top₁ bot₁ = rankDiagram k i₂ top₂ bot₂ :=
      congrArg Subtype.val h
    have hi : i₁ = i₂ := by
      apply Fin.ext
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 : (i₁.1, k - i₁.1) ∉ rankDiagram k i₁ top₁ bot₁ := by
          rw [mem_rankDiagram]; push Not; exact ⟨by omega, fun h ↦ by omega, fun h ↦ by omega⟩
        have h2 : (i₁.1, k - i₁.1) ∈ rankDiagram k i₂ top₂ bot₂ := by
          rw [mem_rankDiagram]; exact Or.inr (Or.inl ⟨hlt, by omega⟩)
        exact h1 (heq ▸ h2)
      · have h1 : (i₂.1, k - i₂.1) ∉ rankDiagram k i₂ top₂ bot₂ := by
          rw [mem_rankDiagram]; push Not; exact ⟨by omega, fun h ↦ by omega, fun h ↦ by omega⟩
        have h2 : (i₂.1, k - i₂.1) ∈ rankDiagram k i₁ top₁ bot₁ := by
          rw [mem_rankDiagram]; exact Or.inr (Or.inl ⟨hgt, by omega⟩)
        exact h1 (heq.symm ▸ h2)
    subst hi
    refine Sigma.ext rfl (heq_of_eq (Prod.ext ?_ ?_))
    · apply Subtype.ext
      funext r
      have hiff (c : ℕ) : c < k - r.1 + 1 + top₁.1 r ↔ c < k - r.1 + 1 + top₂.1 r := by
        have hm := Iff.of_eq (congrArg (fun μ : YoungDiagram ↦ (r.1, c) ∈ μ) heq)
        simp only [mem_rankDiagram] at hm
        constructor
        · intro hc
          rcases hm.mp (Or.inr (Or.inl ⟨r.2, hc⟩)) with h1 | ⟨_, h2⟩ | ⟨h2, _⟩
          · omega
          · exact h2
          · omega
        · intro hc
          rcases hm.mpr (Or.inr (Or.inl ⟨r.2, hc⟩)) with h1 | ⟨_, h2⟩ | ⟨h2, _⟩
          · omega
          · exact h2
          · omega
      have hval := eq_of_forall_lt_iff hiff
      dsimp only at hval ⊢
      omega
    · apply Subtype.ext
      funext c
      have hiff (r : ℕ) : r < k - c.1 + bot₁.1 c ↔ r < k - c.1 + bot₂.1 c := by
        have hm := Iff.of_eq (congrArg (fun μ : YoungDiagram ↦ (r, c.1) ∈ μ) heq)
        simp only [mem_rankDiagram] at hm
        constructor
        · intro hr
          rcases hm.mp (Or.inr (Or.inr ⟨c.2, hr⟩)) with h1 | ⟨h2, _⟩ | ⟨_, h2⟩
          · omega
          · omega
          · exact h2
        · intro hr
          rcases hm.mpr (Or.inr (Or.inr ⟨c.2, hr⟩)) with h1 | ⟨h2, _⟩ | ⟨_, h2⟩
          · omega
          · omega
          · exact h2
      have hval := eq_of_forall_lt_iff hiff
      dsimp only at hval ⊢
      omega
  · rintro ⟨μ, hμ⟩
    have hst : HasStaircase k μ := (le_boardMaxRookNumber_iff_hasStaircase μ k).mp (by omega)
    have hnot : ¬ HasStaircase (k + 1) μ := by
      rw [← le_boardMaxRookNumber_iff_hasStaircase]; omega
    have hex : ∃ i : ℕ, i < k + 1 ∧ (i, k - i) ∉ μ := by
      by_contra hall
      push Not at hall
      apply hnot
      intro r c hrc
      have hc : c = k - r := by omega
      subst hc
      exact hall r (by omega)
    let i := Nat.find hex
    have hi_spec : i < k + 1 ∧ (i, k - i) ∉ μ := Nat.find_spec hex
    have hi_lt : i < k + 1 := hi_spec.1
    have hi_miss : (i, k - i) ∉ μ := hi_spec.2
    have hi_min : ∀ r < i, (r, k - r) ∈ μ := by
      intro r hr
      by_contra hmiss
      exact Nat.find_min hex hr ⟨by omega, hmiss⟩
    let top : ArmSeq i :=
      ⟨fun r ↦ μ.rowLen r.1 - (k - r.1 + 1), fun r hr ↦ by
        dsimp only
        have hanti : μ.rowLen (r + 1) ≤ μ.rowLen r := μ.rowLen_anti r (r + 1) (by omega)
        have hmem : (r, k - r) ∈ μ := hi_min r (by omega)
        have hlt : k - r < μ.rowLen r := mem_iff_lt_rowLen.mp hmem
        omega⟩
    let bot : ArmSeq (k - i) :=
      ⟨fun c ↦ μ.colLen c.1 - (k - c.1), fun c hc ↦ by
        dsimp only
        have hanti : μ.colLen (c + 1) ≤ μ.colLen c := μ.colLen_anti c (c + 1) (by omega)
        have hmem : (k - 1 - c, c) ∈ μ := hst (k - 1 - c) c (by omega)
        have hlt : k - 1 - c < μ.colLen c := mem_iff_lt_colLen.mp hmem
        omega⟩
    refine ⟨⟨⟨i, hi_lt⟩, top, bot⟩, Subtype.ext ?_⟩
    ext ⟨r, c⟩
    simp only [mem_cells, mem_rankDiagram]
    constructor
    · rintro (h1 | ⟨hr, hc⟩ | ⟨hc, hr⟩)
      · exact μ.up_left_mem le_rfl (show c ≤ k - 1 - r by omega)
          (hst r (k - 1 - r) (by omega))
      · have hmem : (r, k - r) ∈ μ := hi_min r hr
        have hlt : k - r < μ.rowLen r := mem_iff_lt_rowLen.mp hmem
        exact mem_iff_lt_rowLen.mpr (by dsimp [top] at hc; omega)
      · have hmem : (k - 1 - c, c) ∈ μ := hst (k - 1 - c) c (by omega)
        have hlt : k - 1 - c < μ.colLen c := mem_iff_lt_colLen.mp hmem
        exact mem_iff_lt_colLen.mpr (by dsimp [bot] at hr; omega)
    · intro hmem
      by_cases h1 : r + c < k
      · exact Or.inl h1
      · by_cases hr : r < i
        · have hrow : c < μ.rowLen r := mem_iff_lt_rowLen.mp hmem
          have hmem' : (r, k - r) ∈ μ := hi_min r hr
          have hlt : k - r < μ.rowLen r := mem_iff_lt_rowLen.mp hmem'
          exact Or.inr (Or.inl ⟨hr, by dsimp [top]; omega⟩)
        · have hc : c < k - i := by
            by_contra hc'
            exact hi_miss (μ.up_left_mem (by omega) (by omega) hmem)
          have hcol : r < μ.colLen c := mem_iff_lt_colLen.mp hmem
          have hmem' : (k - 1 - c, c) ∈ μ := hst (k - 1 - c) c (by omega)
          have hlt : k - 1 - c < μ.colLen c := mem_iff_lt_colLen.mp hmem'
          exact Or.inr (Or.inr ⟨hc, by dsimp [bot]; omega⟩)

private theorem maxRookPartitionCount_genFun_eq (k : ℕ) :
    mk (fun n => (maxRookPartitionCount k n : ℤ)) =
      X ^ (k * (k + 1) / 2) * ∑ i : Fin (k + 1), X ^ (i : ℕ) * (armGen i * armGen (k - i)) := by
  classical
  have hrook : mk (fun n => (maxRookPartitionCount k n : ℤ)) =
      enumerator (fun μ : {μ : YoungDiagram // boardMaxRookNumber μ.cells = k} ↦ μ.1.card) := by
    ext n
    simp only [enumerator, coeff_mk]
    apply congrArg (fun m : ℕ ↦ (m : ℤ))
    let e : {μ : {μ : YoungDiagram // boardMaxRookNumber μ.cells = k} // μ.1.card = n} ≃
        {p : Nat.Partition n // partitionMaxRookNumber p = k} :=
      (Equiv.subtypeSubtypeEquivSubtypeInter _ _).trans
        ((Equiv.subtypeEquivRight (fun _ ↦ and_comm)).trans
          (Equiv.subtypeSubtypeEquivSubtypeInter _ _).symm) |>.trans
        (YoungDiagram.equivPartition.subtypeEquiv (fun μ ↦ by
          change boardMaxRookNumber μ.1.cells = k ↔
            partitionMaxRookNumber (μ.1.toPartition μ.2) = k
          simp only [partitionMaxRookNumber, partitionFerrersBoard_eq_cells,
            ofPartition_toPartition]))
    rw [Nat.card_congr e]
    unfold maxRookPartitionCount
    rw [Nat.card_eq_fintype_card, ← Fintype.card_coe]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ by simp)
  rw [hrook]
  have hw : ∀ μ : {μ : YoungDiagram // boardMaxRookNumber μ.cells = k},
      μ.1.card = k * (k + 1) / 2 +
        ((rankDiagramEquiv k μ).1.1 +
          (armWeight (rankDiagramEquiv k μ).2.1 + armWeight (rankDiagramEquiv k μ).2.2)) := by
    intro μ
    have hsymm := (rankDiagramEquiv k).symm_apply_apply μ
    set z := rankDiagramEquiv k μ
    rcases z with ⟨i, top, bot⟩
    have hval : μ.1 = rankDiagram k i top bot := congrArg Subtype.val hsymm.symm
    rw [hval, card_rankDiagram]
  rw [enumerator_congr
      (fun μ : {μ : YoungDiagram // boardMaxRookNumber μ.cells = k} ↦ μ.1.card)
      (fun z : Σ i : Fin (k + 1), ArmSeq i.1 × ArmSeq (k - i.1) ↦
        k * (k + 1) / 2 + (z.1.1 + (armWeight z.2.1 + armWeight z.2.2)))
      (rankDiagramEquiv k) hw, enumerator_shift,
    enumerator_sigma
      (w := fun (i : Fin (k + 1)) (p : ArmSeq i.1 × ArmSeq (k - i.1)) ↦
        i.1 + (armWeight p.1 + armWeight p.2))
      (fun i ↦ by
        intro n
        have hf1 := finiteFibers_armWeight i.1
        have hf2 := finiteFibers_armWeight (k - i.1)
        have hprod : finiteFibers (fun p : ArmSeq i.1 × ArmSeq (k - i.1) ↦
            armWeight p.1 + armWeight p.2) := by
          intro m
          let _ (a : antidiagonal m) :
              Fintype ({x : ArmSeq i.1 // armWeight x = a.1.1} ×
                {y : ArmSeq (k - i.1) // armWeight y = a.1.2}) :=
            have := hf1 a.1.1
            have := hf2 a.1.2
            Fintype.ofFinite _
          exact Finite.of_equiv _ (sumFiberEquiv armWeight armWeight m).symm
        have hfin := hprod (n - i.1)
        exact Finite.of_injective
          (fun x : {p : ArmSeq i.1 × ArmSeq (k - i.1) //
              i.1 + (armWeight p.1 + armWeight p.2) = n} ↦
            (⟨x.1, by omega⟩ : {p // armWeight p.1 + armWeight p.2 = n - i.1}))
          (fun _ _ h ↦ Subtype.ext (congrArg (fun y : {p : ArmSeq i.1 × ArmSeq (k - i.1) //
            armWeight p.1 + armWeight p.2 = n - i.1} ↦ y.1) h)))]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [enumerator_shift, enumerator_prod (finiteFibers_armWeight i.1)
    (finiteFibers_armWeight (k - i.1)), armGen, armGen]

private theorem isUnit_one_sub_X_pow {d : ℕ} (hd : 0 < d) :
    IsUnit (1 - (X : ℤ⟦X⟧) ^ d) := by
  rw [PowerSeries.isUnit_iff_constantCoeff]
  simp [Nat.ne_of_gt hd]

end RookGenFunEngine

section

open RookGenFunEngine

/-- **Generating function of partitions with max-rook number 4.** Let $R_4(n)$ be the number of
partitions of $n$ with max-rook number $4$. In the ring of formal power series in $q$ with integer
coefficients,
$$(1-q)(1-q^2)(1-q^3)(1-q^4) \sum_{n \ge 0} R_4(n) q^n = q^{10} P(q),$$
where
$$P(q) = 1 + 4q + 6q^2 + 7q^3 + 6q^4 + 2q^5 - 5q^7 - 5q^8 - 5q^9 + q^{11} + 3q^{12} + 2q^{13} -
q^{16}.$$

Source: N. Guru Sharan, *Rook Decomposition of the Partition Function*,
Journal of Integer Sequences 29 (2026), Article 26.2.6, Theorem 4
(`jis-2026-26.2.6-thm-4`). -/
public theorem maxRookPartitionCount_four_genFun :
    (1 - X) * (1 - X ^ 2) * (1 - X ^ 3) * (1 - X ^ 4) *
        mk (fun n => (maxRookPartitionCount 4 n : ℤ)) =
      X ^ 10 * (1 + 4 * X + 6 * X ^ 2 + 7 * X ^ 3 + 6 * X ^ 4 + 2 * X ^ 5 - 5 * X ^ 7 -
        5 * X ^ 8 - 5 * X ^ 9 + X ^ 11 + 3 * X ^ 12 + 2 * X ^ 13 - X ^ 16) := by
  rw [maxRookPartitionCount_genFun_eq 4]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ,
    Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul, Nat.reduceDiv, pow_zero, pow_one,
    one_mul, mul_one, add_zero, armGen_zero]
  have hu1 : IsUnit ((1 - (X : ℤ⟦X⟧)) * (1 - X ^ 2)) :=
    (show IsUnit (1 - (X : ℤ⟦X⟧)) by simpa using isUnit_one_sub_X_pow (d := 1) (by decide)).mul
      (isUnit_one_sub_X_pow (d := 2) (by decide))
  apply hu1.mul_left_cancel
  calc
    _ = X ^ 10 * ((1 - X) * (1 - X ^ 2) * (1 + X ^ 4) *
            ((1 - X) * (1 - X ^ 2) * (1 - X ^ 3) * (1 - X ^ 4) * armGen 4) +
          (X + X ^ 3) * (1 - X ^ 2) * (1 - X ^ 4) *
            ((1 - X) * armGen 1) * ((1 - X) * (1 - X ^ 2) * (1 - X ^ 3) * armGen 3) +
          X ^ 2 * (1 - X ^ 3) * (1 - X ^ 4) *
            ((1 - X) * (1 - X ^ 2) * armGen 2) ^ 2) := by ring
    _ = _ := by
        rw [armGen_one_cleared, armGen_two_cleared, armGen_three_cleared, armGen_four_cleared]
        ring

/-- **Generating function of partitions with max-rook number 5.** Let $R_5(n)$ be the number of
partitions of $n$ with max-rook number $5$. In the ring of formal power series in $q$ with integer
coefficients,
$$(1-q)^2(1-q^3)(1-q^4)(1-q^5) \sum_{n \ge 0} R_5(n) q^n = q^{15} P(q),$$
where
$$P(q) = 1 + 4q + 6q^2 + 8q^3 + 8q^4 + 4q^5 + 4q^6 - 5q^7 - 5q^8 - 10q^9 - 7q^{10} -
5q^{11} + 4q^{13} + 6q^{14} + 7q^{15} + 2q^{17} - 4q^{18} - q^{19} - q^{20} - q^{21} +
q^{22} - q^{23} + q^{24}.$$

Source: N. Guru Sharan, *Rook Decomposition of the Partition Function*,
Journal of Integer Sequences 29 (2026), Article 26.2.6, Theorem 5
(`jis-2026-26.2.6-thm-5`). -/
public theorem maxRookPartitionCount_five_genFun :
    (1 - X) ^ 2 * (1 - X ^ 3) * (1 - X ^ 4) * (1 - X ^ 5) *
        mk (fun n => (maxRookPartitionCount 5 n : ℤ)) =
      X ^ 15 * (1 + 4 * X + 6 * X ^ 2 + 8 * X ^ 3 + 8 * X ^ 4 + 4 * X ^ 5 + 4 * X ^ 6 -
        5 * X ^ 7 - 5 * X ^ 8 - 10 * X ^ 9 - 7 * X ^ 10 - 5 * X ^ 11 + 4 * X ^ 13 +
        6 * X ^ 14 + 7 * X ^ 15 + 2 * X ^ 17 - 4 * X ^ 18 - X ^ 19 - X ^ 20 - X ^ 21 +
        X ^ 22 - X ^ 23 + X ^ 24) := by
  rw [maxRookPartitionCount_genFun_eq 5]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ,
    Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul, Nat.reduceDiv, pow_zero, pow_one,
    one_mul, mul_one, add_zero, armGen_zero]
  have hu2 : IsUnit ((1 - (X : ℤ⟦X⟧) ^ 2) ^ 2) :=
    (isUnit_one_sub_X_pow (d := 2) (by decide)).pow 2
  apply hu2.mul_left_cancel
  calc
    _ = X ^ 15 * ((1 - X) * (1 - X ^ 2) * (1 + X ^ 5) *
            ((1 - X) * (1 - X ^ 2) * (1 - X ^ 3) * (1 - X ^ 4) * (1 - X ^ 5) * armGen 5) +
          (X + X ^ 4) * (1 - X ^ 2) * (1 - X ^ 5) *
            ((1 - X) * armGen 1) *
            ((1 - X) * (1 - X ^ 2) * (1 - X ^ 3) * (1 - X ^ 4) * armGen 4) +
          (X ^ 2 + X ^ 3) * (1 - X ^ 4) * (1 - X ^ 5) *
            ((1 - X) * (1 - X ^ 2) * armGen 2) *
            ((1 - X) * (1 - X ^ 2) * (1 - X ^ 3) * armGen 3)) := by ring
    _ = _ := by
        rw [armGen_one_cleared, armGen_two_cleared, armGen_three_cleared, armGen_four_cleared,
          armGen_five_cleared]
        ring

end

/-! ### Quasi-polynomial formula, congruence, and asymptotics for $R_4(n)$ -/

private def rookFourQuasi (m : ℕ) (a : Fin 12) : ℤ :=
  192 * (m : ℤ) ^ 3 +
    ![-264, -216, -168, -120, -72, -24, 24, 72, 120, 168, 216, 264] a * (m : ℤ) ^ 2 +
    ![87, 44, 15, -12, -25, -36, -33, -28, -9, 12, 47, 84] a * m +
    ![-3, 5, 5, 7, 4, 3, -2, -3, -5, -5, -3, 3] a

private def rookFourSeq (n : ℕ) : ℤ :=
  if n ≤ 16 then
    match n with
    | 10 => 1
    | 11 => 5
    | 12 => 12
    | 13 => 24
    | 14 => 42
    | 15 => 66
    | 16 => 98
    | _ => 0
  else
    rookFourQuasi (n / 12) ⟨n % 12, Nat.mod_lt _ (by decide)⟩

private theorem rookFourSeq_recurrence (n : ℕ) (hn : 26 < n) :
    rookFourSeq n - rookFourSeq (n - 1) - rookFourSeq (n - 2) +
      2 * rookFourSeq (n - 5) - rookFourSeq (n - 8) - rookFourSeq (n - 9) +
      rookFourSeq (n - 10) = 0 := by
  let m := n / 12
  obtain ⟨a, ha⟩ : ∃ a : Fin 12, 12 * m + (a : ℕ) = n :=
    ⟨⟨n % 12, Nat.mod_lt _ (by decide)⟩, Nat.div_add_mod n 12⟩
  have hm : 2 ≤ m := by omega
  have hgt (k : ℕ) (hk : 16 < k) :
      rookFourSeq k = rookFourQuasi (k / 12) ⟨k % 12, Nat.mod_lt _ (by decide)⟩ := by
    simp [rookFourSeq, Nat.not_le_of_gt hk]
  rw [hgt n (by omega), hgt (n - 1) (by omega), hgt (n - 2) (by omega),
    hgt (n - 5) (by omega), hgt (n - 8) (by omega), hgt (n - 9) (by omega),
    hgt (n - 10) (by omega)]
  have cm : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by omega
  have hshift (r d : ℕ) (hr : r < 12) (hd : d ≤ 10) :
      rookFourQuasi ((12 * m + r - d) / 12) ⟨(12 * m + r - d) % 12, Nat.mod_lt _ (by decide)⟩ =
        if h : d ≤ r then
          rookFourQuasi m ⟨r - d, by omega⟩
        else
          rookFourQuasi (m - 1) ⟨12 + r - d, by omega⟩ := by
    split_ifs with h
    · have h1 : (12 * m + r - d) / 12 = m := by omega
      have h2 : (12 * m + r - d) % 12 = r - d := by omega
      simp only [h1, h2]
    · have h1 : (12 * m + r - d) / 12 = m - 1 := by omega
      have h2 : (12 * m + r - d) % 12 = 12 + r - d := by omega
      simp only [h1, h2]
  rw [← ha]
  have h0 : rookFourQuasi ((12 * m + (a : ℕ)) / 12)
        ⟨(12 * m + (a : ℕ)) % 12, Nat.mod_lt _ (by decide)⟩ = rookFourQuasi m a := by
    have h1 : (12 * m + (a : ℕ)) / 12 = m := by omega
    have h2 : (12 * m + (a : ℕ)) % 12 = (a : ℕ) := by omega
    simp only [h1, h2, Fin.eta]
  rw [h0, hshift a.1 1 a.2 (by decide), hshift a.1 2 a.2 (by decide),
    hshift a.1 5 a.2 (by decide), hshift a.1 8 a.2 (by decide),
    hshift a.1 9 a.2 (by decide), hshift a.1 10 a.2 (by decide)]
  fin_cases a <;>
    (simp only [rookFourQuasi];
     norm_num [cm];
     ring)

private theorem rookFourSeq_genFun :
    (1 - X) * (1 - X ^ 2) * (1 - X ^ 3) * (1 - X ^ 4) * mk rookFourSeq =
      X ^ 10 * (1 + 4 * X + 6 * X ^ 2 + 7 * X ^ 3 + 6 * X ^ 4 + 2 * X ^ 5 - 5 * X ^ 7 -
        5 * X ^ 8 - 5 * X ^ 9 + X ^ 11 + 3 * X ^ 12 + 2 * X ^ 13 - X ^ 16) := by
  have hden : (1 - (X : ℤ⟦X⟧)) * (1 - X ^ 2) * (1 - X ^ 3) * (1 - X ^ 4) =
      1 - X - X ^ 2 + 2 * X ^ 5 - X ^ 8 - X ^ 9 + X ^ 10 := by ring
  rw [hden]
  ext n
  have hcoeff (f : ℤ⟦X⟧) :
      coeff n ((1 - X - X ^ 2 + 2 * X ^ 5 - X ^ 8 - X ^ 9 + X ^ 10) * f) =
        coeff n f - (if 1 ≤ n then coeff (n - 1) f else 0) -
          (if 2 ≤ n then coeff (n - 2) f else 0) +
          2 * (if 5 ≤ n then coeff (n - 5) f else 0) -
          (if 8 ≤ n then coeff (n - 8) f else 0) -
          (if 9 ≤ n then coeff (n - 9) f else 0) +
          (if 10 ≤ n then coeff (n - 10) f else 0) := by
    have hexp : (1 - X - X ^ 2 + 2 * X ^ 5 - X ^ 8 - X ^ 9 + X ^ 10) * f =
        f - X ^ 1 * f - X ^ 2 * f + (2 : ℤ) • (X ^ 5 * f) - X ^ 8 * f -
          X ^ 9 * f + X ^ 10 * f := by
      simp only [zsmul_eq_mul, Int.cast_ofNat]
      ring
    rw [hexp]
    simp only [map_add, map_sub, map_zsmul, coeff_X_pow_mul']
    simp only [zsmul_eq_mul, Int.cast_ofNat]
  rw [hcoeff]
  simp only [coeff_mk]
  have hrhs : X ^ 10 * (1 + 4 * X + 6 * X ^ 2 + 7 * X ^ 3 + 6 * X ^ 4 + 2 * X ^ 5 -
        5 * X ^ 7 - 5 * X ^ 8 - 5 * X ^ 9 + X ^ 11 + 3 * X ^ 12 + 2 * X ^ 13 - X ^ 16) =
      (X ^ 10 + C 4 * X ^ 11 + C 6 * X ^ 12 + C 7 * X ^ 13 + C 6 * X ^ 14 + C 2 * X ^ 15 -
        C 5 * X ^ 17 - C 5 * X ^ 18 - C 5 * X ^ 19 + X ^ 21 + C 3 * X ^ 22 + C 2 * X ^ 23 -
        X ^ 26 : ℤ⟦X⟧) := by
    simp only [map_ofNat]
    ring
  rw [hrhs]
  simp only [map_add, map_sub, coeff_C_mul, coeff_X_pow]
  by_cases hn : 26 < n
  · have h1 : 1 ≤ n := by omega
    have h2 : 2 ≤ n := by omega
    have h5 : 5 ≤ n := by omega
    have h8 : 8 ≤ n := by omega
    have h9 : 9 ≤ n := by omega
    have h10 : 10 ≤ n := by omega
    simp only [h1, h2, h5, h8, h9, h10, ↓reduceIte]
    rw [rookFourSeq_recurrence n hn]
    have hne (k : ℕ) (hk : k ≤ 26) : ¬ n = k := by omega
    simp only [hne 10 (by decide), hne 11 (by decide), hne 12 (by decide), hne 13 (by decide),
      hne 14 (by decide), hne 15 (by decide), hne 17 (by decide), hne 18 (by decide),
      hne 19 (by decide), hne 21 (by decide), hne 22 (by decide), hne 23 (by decide),
      hne 26 (by decide), ↓reduceIte, mul_zero, add_zero, sub_zero]
  · have hle : n ≤ 26 := by omega
    interval_cases n <;> decide

/-- **Quasi-polynomial formula for partitions with max-rook number 4.** Let $R_4(n)$ be the number
of partitions of $n$ with max-rook number $4$. For all natural numbers $m$ and $a$ with
$0 \le a \le 11$ and $12m + a > 16$,
$$R_4(12m + a) = 192m^3 + b_a m^2 + c_a m + d_a,$$
where, listed for $a = 0, 1, \ldots, 11$,
$(b_a) = (-264, -216, -168, -120, -72, -24, 24, 72, 120, 168, 216, 264)$,
$(c_a) = (87, 44, 15, -12, -25, -36, -33, -28, -9, 12, 47, 84)$ and
$(d_a) = (-3, 5, 5, 7, 4, 3, -2, -3, -5, -5, -3, 3)$.

Source: N. Guru Sharan, *Rook Decomposition of the Partition Function*,
Journal of Integer Sequences 29 (2026), Article 26.2.6, Theorem 8, first part
(`jis-2026-26.2.6-thm-8`). -/
public theorem maxRookPartitionCount_four_formula (m : ℕ) (a : Fin 12)
    (h : 16 < 12 * m + (a : ℕ)) :
    (maxRookPartitionCount 4 (12 * m + (a : ℕ)) : ℤ) =
      192 * (m : ℤ) ^ 3 +
        ![-264, -216, -168, -120, -72, -24, 24, 72, 120, 168, 216, 264] a * (m : ℤ) ^ 2 +
        ![87, 44, 15, -12, -25, -36, -33, -28, -9, 12, 47, 84] a * m +
        ![-3, 5, 5, 7, 4, 3, -2, -3, -5, -5, -3, 3] a := by
  have hu : IsUnit ((1 - (X : ℤ⟦X⟧)) * (1 - X ^ 2) * (1 - X ^ 3) * (1 - X ^ 4)) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simp
  have heq : mk (fun n => (maxRookPartitionCount 4 n : ℤ)) = mk rookFourSeq :=
    hu.mul_left_cancel (maxRookPartitionCount_four_genFun.trans rookFourSeq_genFun.symm)
  have hcoeff := congrArg (coeff (12 * m + (a : ℕ))) heq
  simp only [coeff_mk] at hcoeff
  rw [hcoeff]
  have hgt : ¬ (12 * m + (a : ℕ) ≤ 16) := by omega
  simp only [rookFourSeq, hgt, ↓reduceIte]
  have hdiv : (12 * m + (a : ℕ)) / 12 = m := by omega
  have hmod : (12 * m + (a : ℕ)) % 12 = (a : ℕ) := by omega
  simp only [hdiv, hmod, Fin.eta]
  rfl

/-- **A congruence for partitions with max-rook number 4.** Let $R_4(n)$ be the number of
partitions of $n$ with max-rook number $4$. For all natural numbers $p \ge 2$ and $n > 16$,
$R_4(n + 12p) \equiv R_4(n) \pmod p$.

Source: N. Guru Sharan, *Rook Decomposition of the Partition Function*,
Journal of Integer Sequences 29 (2026), Article 26.2.6, Theorem 8, second part
(`jis-2026-26.2.6-thm-8`). -/
public theorem maxRookPartitionCount_four_modEq (p n : ℕ) (hp : 2 ≤ p) (hn : 16 < n) :
    maxRookPartitionCount 4 (n + 12 * p) ≡ maxRookPartitionCount 4 n [MOD p] := by
  have _ := hp
  let m := n / 12
  obtain ⟨a, ha⟩ : ∃ a : Fin 12, 12 * m + (a : ℕ) = n :=
    ⟨⟨n % 12, Nat.mod_lt _ (by decide)⟩, Nat.div_add_mod n 12⟩
  have h1 := maxRookPartitionCount_four_formula m a (by omega)
  have h2 := maxRookPartitionCount_four_formula (m + p) a (by omega)
  rw [ha] at h1
  rw [show 12 * (m + p) + (a : ℕ) = n + 12 * p by omega] at h2
  rw [← Int.natCast_modEq_iff, Int.modEq_iff_dvd, h1, h2]
  push_cast
  refine ⟨-(192 * (3 * (m : ℤ) ^ 2 + 3 * m * p + p ^ 2) +
    ![-264, -216, -168, -120, -72, -24, 24, 72, 120, 168, 216, 264] a * (2 * m + p) +
    ![87, 44, 15, -12, -25, -36, -33, -28, -9, 12, 47, 84] a), ?_⟩
  ring

/-- **Asymptotics of partitions with max-rook number 4.** Let $R_4(n)$ be the number of partitions
of $n$ with max-rook number $4$. Then $R_4(n) \sim n^3/9$ as $n \to \infty$.

Source: N. Guru Sharan, *Rook Decomposition of the Partition Function*,
Journal of Integer Sequences 29 (2026), Article 26.2.6, Corollary 9
(`jis-2026-26.2.6-cor-9`). -/
public theorem maxRookPartitionCount_four_isEquivalent :
    Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (maxRookPartitionCount 4 n : ℝ))
      (fun n => (n : ℝ) ^ 3 / 9) := by
  have hquad : Asymptotics.IsBigO Filter.atTop
      (fun n : ℕ => (maxRookPartitionCount 4 n : ℝ) - (n : ℝ) ^ 3 / 9)
      (fun n : ℕ => (n : ℝ) ^ 2) := by
    refine Asymptotics.IsBigO.of_bound 1600 ?_
    filter_upwards [Filter.eventually_gt_atTop (16 : ℕ)] with n hn
    let m := n / 12
    obtain ⟨a, ha⟩ : ∃ a : Fin 12, 12 * m + (a : ℕ) = n :=
      ⟨⟨n % 12, Nat.mod_lt _ (by decide)⟩, Nat.div_add_mod n 12⟩
    have hcount := maxRookPartitionCount_four_formula m a (ha.symm ▸ hn)
    rw [ha] at hcount
    set B : ℝ := ((![-264, -216, -168, -120, -72, -24, 24, 72, 120, 168, 216, 264] a : ℤ) : ℝ)
    set C : ℝ := ((![87, 44, 15, -12, -25, -36, -33, -28, -9, 12, 47, 84] a : ℤ) : ℝ)
    set D : ℝ := ((![-3, 5, 5, 7, 4, 3, -2, -3, -5, -5, -3, 3] a : ℤ) : ℝ)
    have hcount' : (maxRookPartitionCount 4 n : ℝ) =
        192 * (m : ℝ) ^ 3 + B * (m : ℝ) ^ 2 + C * m + D := by
      have hcast := congrArg (fun z : ℤ => (z : ℝ)) hcount
      push_cast at hcast
      exact hcast
    have hB : |B| ≤ 264 := by fin_cases a <;> norm_num [B]
    have hC : |C| ≤ 87 := by fin_cases a <;> norm_num [C]
    have hD : |D| ≤ 7 := by fin_cases a <;> norm_num [D]
    have ha0 : (0 : ℝ) ≤ (a : ℕ) := Nat.cast_nonneg _
    have ha11 : ((a : ℕ) : ℝ) ≤ 11 := by exact_mod_cast (show (a : ℕ) ≤ 11 by omega)
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have hm : (m : ℝ) ≤ n := by exact_mod_cast Nat.div_le_self n 12
    have hma : (n : ℝ) = 12 * (m : ℝ) + ((a : ℕ) : ℝ) := by exact_mod_cast ha.symm
    have hcancel : (maxRookPartitionCount 4 n : ℝ) - (n : ℝ) ^ 3 / 9 =
        (B - 48 * ((a : ℕ) : ℝ)) * (m : ℝ) ^ 2 +
          (C - 4 * ((a : ℕ) : ℝ) ^ 2) * m + (D - ((a : ℕ) : ℝ) ^ 3 / 9) := by
      rw [hcount', hma]; ring
    have h1 : |B - 48 * ((a : ℕ) : ℝ)| ≤ 800 := by
      have : |48 * ((a : ℕ) : ℝ)| ≤ 528 := by rw [abs_of_nonneg (by positivity)]; linarith
      linarith [abs_sub B (48 * ((a : ℕ) : ℝ))]
    have h2 : |C - 4 * ((a : ℕ) : ℝ) ^ 2| ≤ 600 := by
      have : |4 * ((a : ℕ) : ℝ) ^ 2| ≤ 484 := by rw [abs_of_nonneg (by positivity)]; nlinarith
      linarith [abs_sub C (4 * ((a : ℕ) : ℝ) ^ 2)]
    have h3 : |D - ((a : ℕ) : ℝ) ^ 3 / 9| ≤ 200 := by
      have : |((a : ℕ) : ℝ) ^ 3 / 9| ≤ 150 := by rw [abs_of_nonneg (by positivity)]; nlinarith
      linarith [abs_sub D (((a : ℕ) : ℝ) ^ 3 / 9)]
    have hm2 : (m : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := by nlinarith
    have hmn : (m : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    have h1n : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    change |(maxRookPartitionCount 4 n : ℝ) - (n : ℝ) ^ 3 / 9| ≤ 1600 * ‖(n : ℝ) ^ 2‖
    rw [Real.norm_of_nonneg (sq_nonneg _), hcancel]
    calc
      |(B - 48 * ((a : ℕ) : ℝ)) * (m : ℝ) ^ 2 + (C - 4 * ((a : ℕ) : ℝ) ^ 2) * m +
          (D - ((a : ℕ) : ℝ) ^ 3 / 9)|
        ≤ |(B - 48 * ((a : ℕ) : ℝ)) * (m : ℝ) ^ 2| + |(C - 4 * ((a : ℕ) : ℝ) ^ 2) * m| +
            |D - ((a : ℕ) : ℝ) ^ 3 / 9| := by
          linarith [abs_add_le ((B - 48 * ((a : ℕ) : ℝ)) * (m : ℝ) ^ 2 +
              (C - 4 * ((a : ℕ) : ℝ) ^ 2) * m) (D - ((a : ℕ) : ℝ) ^ 3 / 9),
            abs_add_le ((B - 48 * ((a : ℕ) : ℝ)) * (m : ℝ) ^ 2)
              ((C - 4 * ((a : ℕ) : ℝ) ^ 2) * m)]
      _ = |B - 48 * ((a : ℕ) : ℝ)| * (m : ℝ) ^ 2 + |C - 4 * ((a : ℕ) : ℝ) ^ 2| * m +
            |D - ((a : ℕ) : ℝ) ^ 3 / 9| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (m : ℝ)), abs_of_nonneg hm0]
      _ ≤ 800 * (n : ℝ) ^ 2 + 600 * (n : ℝ) ^ 2 + 200 * (n : ℝ) ^ 2 := by nlinarith
      _ = 1600 * (n : ℝ) ^ 2 := by ring
  have hcubic : Asymptotics.IsLittleO Filter.atTop (fun n : ℕ => (n : ℝ) ^ 2)
      (fun n => (n : ℝ) ^ 3) := by
    simpa only [Function.comp_def] using
      (Asymptotics.isLittleO_pow_pow_atTop_of_lt (𝕜 := ℝ) (show 2 < 3 by decide)).comp_tendsto
        tendsto_natCast_atTop_atTop
  have hdiv : (fun n : ℕ => (n : ℝ) ^ 3 / 9) = (fun n : ℕ => (1 / 9 : ℝ) * (n : ℝ) ^ 3) := by
    ext n; ring
  have hquad' : Asymptotics.IsBigO Filter.atTop
      ((fun n : ℕ => (maxRookPartitionCount 4 n : ℝ)) - fun n : ℕ => (1 / 9 : ℝ) * (n : ℝ) ^ 3)
      (fun n : ℕ => (n : ℝ) ^ 2) := by
    convert hquad using 1
    ext n
    simp only [Pi.sub_apply]
    ring
  rw [hdiv]
  exact (hquad'.trans_isLittleO hcubic).const_mul_right (by norm_num : (1 / 9 : ℝ) ≠ 0)

end MetaMathlibExt
