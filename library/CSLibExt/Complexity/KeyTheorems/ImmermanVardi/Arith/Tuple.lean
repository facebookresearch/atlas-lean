/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.KeyTheorems.ImmermanVardi.Arith.Small

/-!
# Immerman-Vardi arithmetic: first-order relations between tuple values

For `d`-tuples of vertices read as base-`n` numbers (`tupleVal`), equality, the successor,
adding a constant, the order, the largest value and equality with a constant are definable.
Each relation is stated for tuples picked out of the variables by arbitrary maps.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.ImmermanVardi.Arith

theorem tupleVal_comp_succ {n k d : ℕ} (v : Fin k → Fin n) (σ : Fin (d + 1) → Fin k) :
    tupleVal (v ∘ σ) = (v (σ 0) : ℕ) + n * tupleVal (v ∘ fun i => σ i.succ) := by
  rw [← tupleVal_cons]
  congr 1
  funext i
  exact Fin.cases rfl (fun _ => rfl) i

theorem append_comp_castAdd {α : Type*} {d k : ℕ} (w : Fin d → α) (v : Fin k → α) :
    Fin.append w v ∘ Fin.castAdd k = w :=
  funext (Fin.append_left w v)

theorem append_comp_natAdd {α : Type*} {d k j : ℕ} (w : Fin d → α) (v : Fin k → α)
    (σ : Fin j → Fin k) : Fin.append w v ∘ (Fin.natAdd d ∘ σ) = v ∘ σ :=
  funext fun i => Fin.append_right w v (σ i)

/-! ### Digit arithmetic -/

theorem digit_unique {n a b A B : ℕ} (ha : a < n) (hb : b < n) (h : a + n * A = b + n * B) :
    a = b ∧ A = B := by
  have hn : 0 < n := by omega
  have h1 : (a + n * A) / n = A ∧ (a + n * A) % n = a := (Nat.div_mod_unique hn).2 ⟨rfl, ha⟩
  have h2 : (b + n * B) / n = B ∧ (b + n * B) % n = b := (Nat.div_mod_unique hn).2 ⟨rfl, hb⟩
  rw [h] at h1
  exact ⟨h1.2.symm.trans h2.2, h1.1.symm.trans h2.1⟩

private theorem digit_succ_iff {n x y U W : ℕ} (hx : x < n) (hy : y < n) :
    x + n * U + 1 = y + n * W ↔ (x + 1 = y ∧ U = W) ∨ (x + 1 = n ∧ y = 0 ∧ U + 1 = W) := by
  rcases Nat.lt_or_ge (x + 1) n with h | h
  · constructor
    · intro e
      exact Or.inl (digit_unique h hy (by rw [← e]; ring))
    · rintro (⟨rfl, rfl⟩ | ⟨h', -, -⟩)
      · ring
      · omega
  · have hx1 : x + 1 = n := by omega
    constructor
    · intro e
      have := digit_unique (a := 0) (A := U + 1) (by omega) hy (by rw [← e, ← hx1]; ring)
      exact Or.inr ⟨hx1, this.1.symm, this.2⟩
    · rintro (⟨rfl, -⟩ | ⟨-, rfl, rfl⟩)
      · omega
      · rw [← hx1]
        ring

theorem digit_lt_iff {n x y U W : ℕ} (hx : x < n) (hy : y < n) :
    x + n * U < y + n * W ↔ U < W ∨ (U = W ∧ x < y) := by
  constructor
  · intro h
    rcases lt_trichotomy U W with h1 | rfl | h1
    · exact Or.inl h1
    · exact Or.inr ⟨rfl, by omega⟩
    · have : n * (W + 1) ≤ n * U := Nat.mul_le_mul_left n h1
      nlinarith
  · rintro (h1 | ⟨rfl, h1⟩)
    · have : n * (U + 1) ≤ n * W := Nat.mul_le_mul_left n h1
      nlinarith
    · omega

theorem digit_max_iff {n x U N : ℕ} (hx : x < n) :
    x + n * U + 1 = n * N ↔ x + 1 = n ∧ U + 1 = N := by
  have hn : 0 < n := by omega
  constructor
  · intro h
    rcases Nat.lt_or_ge (x + 1) n with h1 | h1
    · have := digit_unique (A := U) (b := 0) (B := N) h1 hn (by rw [← h]; ring)
      omega
    · have hx1 : x + 1 = n := by omega
      refine ⟨hx1, Nat.eq_of_mul_eq_mul_left hn ?_⟩
      rw [← h, ← hx1]
      ring
  · rintro ⟨h1, rfl⟩
    rw [← h1]
    ring

/-! ### Relations between tuple values -/

theorem isDef_tupleVal_eq {k d : ℕ} (σ τ : Fin d → Fin k) :
    IsDef k fun _ v => tupleVal (v ∘ σ) = tupleVal (v ∘ τ) :=
  (isDef_fintype_and fun i => isDef_eq (σ i) (τ i)).congr fun _ _ v => by
    rw [tupleVal_inj, funext_iff]
    rfl

private theorem isDef_tupleVal_succ : ∀ {d k : ℕ} (σ τ : Fin d → Fin k),
    IsDef k fun _ v => tupleVal (v ∘ σ) + 1 = tupleVal (v ∘ τ)
  | 0, k, σ, τ => (isDef_false k).congr fun _ _ v => by simp [tupleVal_zero_dim]
  | d + 1, k, σ, τ => by
    refine (((isDef_val_succ (σ 0) (τ 0)).and
      (isDef_tupleVal_eq (fun i => σ i.succ) (fun i => τ i.succ))).or
      ((isDef_isMax (σ 0)).and ((isDef_val_eq_zero (τ 0)).and
        (isDef_tupleVal_succ (fun i => σ i.succ) (fun i => τ i.succ))))).congr fun G _ v => ?_
    rw [tupleVal_comp_succ v σ, tupleVal_comp_succ v τ,
      digit_succ_iff (v (σ 0)).isLt (v (τ 0)).isLt]

theorem tableInvariant_tupleVal {k d : ℕ} (σ : Fin d → Fin k) (R : ℕ → ℕ → Prop) :
    TableInvariant fun G v => R G.1 (tupleVal (v ∘ σ)) := by
  intro G G' v v' hn _ hv h
  rw [← tupleVal_congr (v ∘ σ) (v' ∘ σ) hn fun i => hv (σ i), ← hn]
  exact h

end MetaMathlibExt.Complexity.KeyTheorems.ImmermanVardi.Arith

/-! ### Frozen statements used by the later constructions -/

namespace MetaMathlibExt.Complexity.KeyTheorems.ImmermanVardi

open MetaMathlibExt.Complexity.KeyTheorems.ImmermanVardi.Arith

theorem isDef_tupleVal_add_const {k d : ℕ} (σ τ : Fin d → Fin k) (c : ℕ) :
    IsDef k fun _ v => tupleVal (v ∘ σ) + c = tupleVal (v ∘ τ) := by
  induction c generalizing k with
  | zero => exact (isDef_tupleVal_eq σ τ).congr fun _ _ _ => by rw [Nat.add_zero]
  | succ c ih =>
    refine (isDef_exists_tuple d
      ((ih (k := d + k) (Fin.natAdd d ∘ σ) (Fin.castAdd k)).and
        (isDef_tupleVal_succ (Fin.castAdd k) (Fin.natAdd d ∘ τ)))).congr fun G hG v => ?_
    simp only [append_comp_castAdd, append_comp_natAdd]
    constructor
    · rintro ⟨w, h1, h2⟩
      omega
    · intro h
      have := tupleVal_lt (v ∘ τ)
      obtain ⟨w, hw⟩ := exists_tupleVal_eq hG (N := tupleVal (v ∘ σ) + c) (d := d) (by omega)
      exact ⟨w, hw.symm, by omega⟩

theorem isDef_tupleVal_eq_const {k d : ℕ} (σ : Fin d → Fin k) (c : ℕ) :
    IsDef k fun _ v => tupleVal (v ∘ σ) = c := by
  refine isDef_of_eventually (c + 1) (tableInvariant_tupleVal σ fun _ t => t = c)
    ((isDef_const k (0 < d ∨ c = 0)).and
      (isDef_fintype_and fun i : Fin d =>
        isDef_val_eq_const (σ i) (if (i : ℕ) = 0 then c else 0)))
    fun G v hc => ?_
  rw [tupleVal_eq_iff]
  refine and_congr ?_ (forall_congr' fun i => ?_)
  · rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp
    · exact ⟨fun _ => Or.inl hd, fun _ => lt_of_lt_of_le (by omega) (Nat.le_self_pow hd.ne' _)⟩
  · simp only [Function.comp_apply]
    split_ifs with hi
    · rw [hi, pow_zero, Nat.div_one, Nat.mod_eq_of_lt (by omega)]
    · rw [Nat.div_eq_of_lt (lt_of_lt_of_le (by omega : c < G.1) (Nat.le_self_pow hi _)),
        Nat.zero_mod]

end MetaMathlibExt.Complexity.KeyTheorems.ImmermanVardi
