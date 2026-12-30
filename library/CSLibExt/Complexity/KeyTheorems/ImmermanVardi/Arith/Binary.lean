/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.KeyTheorems.ImmermanVardi.Arith.Iter

/-!
# Immerman-Vardi arithmetic: the binary expansion of the number of vertices

On ordered graphs with `n` vertices, the quotients `n / 2 ^ i` (as pairs of vertices), the bit
length `Nat.size n`, the bits of `n`, and the reflections `x ↦ n - 1 - x` and
`x ↦ Nat.size n - 1 - x` of a vertex are FO + LFP definable.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.ImmermanVardi.Arith

private theorem lt_sq_of_two_le {n : ℕ} (h : 2 ≤ n) : n < n ^ 2 :=
  calc n = n ^ 1 := (pow_one n).symm
    _ < n ^ 2 := Nat.pow_lt_pow_right (by omega) (by norm_num)

private theorem six_mul_add_lt_two_pow : ∀ t, 6 ≤ t → 6 * t + 9 < 2 ^ t := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => norm_num
  | succ t _ ih =>
    rw [pow_succ]
    omega

theorem size_bound {n : ℕ} (h : 64 ≤ n) : 6 * n.size + 3 < n := by
  have h7 : 6 < n.size := Nat.lt_size.2 (by norm_num; omega)
  have h1 : 2 ^ (n.size - 1) ≤ n := Nat.lt_size.1 (by omega)
  have h2 := six_mul_add_lt_two_pow (n.size - 1) (by omega)
  omega

theorem tupleVal_two {n : ℕ} (w : Fin 2 → Fin n) : tupleVal w = w 0 + n * w 1 := by
  have h := tupleVal_cons (w 0) (Fin.tail w)
  rw [Fin.cons_self_tail, tupleVal_one] at h
  exact h

theorem tupleVal_three {n : ℕ} (w : Fin 3 → Fin n) :
    tupleVal w = w 0 + n * w 1 + n ^ 2 * w 2 := by
  have h := tupleVal_cons (w 0) (Fin.tail w)
  rw [Fin.cons_self_tail, tupleVal_two] at h
  rw [h]
  change (w 0 : ℕ) + n * ((w 1 : ℕ) + n * (w 2 : ℕ)) = _
  ring

private theorem isDef_tupleVal_eq_half {k : ℕ} (τ : Fin 2 → Fin k) (i : Fin k) :
    IsDef k fun G v => tupleVal (v ∘ τ) = G.1 / 2 ^ (v i : ℕ) := by
  have h := isDef_iter (d₁ := 1) (d₂ := 2) (fun n q => n / 2 ^ q) (fun _ W => W / 2)
    (fun n q => by rw [pow_succ, Nat.div_div_eq_div_mul])
    (fun τ => (isDef_tupleVal_eq_card τ).congr fun _ _ _ => by simp)
    (fun τ τ' => ((isDef_tupleVal_mul_add 2 0 τ τ').or
      (isDef_tupleVal_mul_add 2 1 τ τ')).congr fun _ _ _ => by omega)
    (fun _ => i) τ
  refine isDef_of_eventually 2
    (tableInvariant_of_vals fun n f => ∑ j : Fin 2, f (τ j) * n ^ (j : ℕ) = n / 2 ^ f i) h
    fun G v hn => ?_
  simp only [tupleVal_one, Function.comp_apply]
  refine ⟨fun h' => ⟨fun q _ => ?_, h'⟩, fun h' => h'.2⟩
  exact lt_of_le_of_lt (Nat.div_le_self _ _) (lt_sq_of_two_le hn)

theorem isDef_testBit {k : ℕ} (i : Fin k) : IsDef k fun G v => G.1.testBit (v i) = true := by
  have h := isDef_exists_tuple 2 ((isDef_tupleVal_eq_half (Fin.castAdd k) (Fin.natAdd 2 i)).and
    (isDef_exists_tuple 2
      (isDef_tupleVal_mul_add 2 1 (Fin.castAdd (2 + k)) (Fin.natAdd 2 ∘ Fin.castAdd k))))
  refine isDef_of_eventually 2 (tableInvariant_of_vals fun n f => n.testBit (f i) = true) h
    fun G v hn => ?_
  simp only [Fin.append_comp_castAdd, append_comp_natAdd, Fin.append_right]
  rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_iff]
  have hb : G.1 / 2 ^ (v i : ℕ) < G.1 ^ 2 :=
    lt_of_le_of_lt (Nat.div_le_self _ _) (lt_sq_of_two_le hn)
  generalize G.1 / 2 ^ (v i : ℕ) = N at hb ⊢
  constructor
  · intro h1
    obtain ⟨w, hw⟩ := exists_tupleVal_eq (n := G.1) (by omega) (d := 2) hb
    obtain ⟨w', hw'⟩ := exists_tupleVal_eq (n := G.1) (by omega) (d := 2) (N := N / 2) (by omega)
    exact ⟨w, hw, w', by omega⟩
  · rintro ⟨w, hw, w', hw'⟩
    omega

theorem isDef_val_eq_size {k : ℕ} (i : Fin k) : IsDef k fun G v => (v i : ℕ) = G.1.size := by
  have h1 := isDef_exists_tuple 2 ((isDef_tupleVal_eq_half (Fin.castAdd k) (Fin.natAdd 2 i)).and
    (isDef_tupleVal_eq_const (Fin.castAdd k) 0))
  have h2 := ((isDef_val_succ (0 : Fin (k + 1)) i.succ).and (isDef_exists_tuple 2
    ((isDef_tupleVal_eq_half (Fin.castAdd (k + 1)) (Fin.natAdd 2 0)).and
      (isDef_tupleVal_eq_const (Fin.castAdd (k + 1)) 0).not))).exists
  refine isDef_of_eventually 2 (tableInvariant_of_vals fun n f => f i = n.size) (h1.and h2)
    fun G v hn => ?_
  simp only [Fin.append_comp_castAdd, Fin.append_right, Fin.cons_zero, Fin.cons_succ]
  have hb : ∀ y : ℕ, G.1 / 2 ^ y < G.1 ^ 2 := fun y =>
    lt_of_le_of_lt (Nat.div_le_self _ _) (lt_sq_of_two_le hn)
  have hdiv : ∀ y : ℕ, G.1 / 2 ^ y = 0 ↔ G.1.size ≤ y := fun y => by
    rw [Nat.div_eq_zero_iff_lt (by positivity), Nat.size_le]
  have hpos : 0 < G.1.size := Nat.size_pos.2 (by omega)
  have e1 : (∃ w : Fin 2 → Fin G.1, tupleVal w = G.1 / 2 ^ (v i : ℕ) ∧ tupleVal w = 0) ↔
      G.1.size ≤ v i := by
    rw [← hdiv]
    constructor
    · rintro ⟨w, h1, h2⟩
      omega
    · intro h
      obtain ⟨w, hw⟩ :=
        exists_tupleVal_eq (n := G.1) (by omega) (d := 2) (N := 0) (pow_pos (by omega) 2)
      exact ⟨w, by omega, hw⟩
  have e2 : ∀ y : ℕ, (∃ w : Fin 2 → Fin G.1, tupleVal w = G.1 / 2 ^ y ∧ ¬ tupleVal w = 0) ↔
      ¬ G.1.size ≤ y := by
    intro y
    rw [← hdiv]
    constructor
    · rintro ⟨w, h1, h2⟩
      omega
    · intro h
      obtain ⟨w, hw⟩ := exists_tupleVal_eq (n := G.1) (by omega) (d := 2) (hb y)
      exact ⟨w, hw, by omega⟩
  simp only [e1, e2]
  have := (v i).isLt
  constructor
  · intro hx
    refine ⟨by omega, ⟨G.1.size - 1, by omega⟩, ?_, ?_⟩ <;> simp only <;> omega
  · rintro ⟨h1, a, h2, h3⟩
    omega

theorem isDef_val_compl {k : ℕ} (i j : Fin k) :
    IsDef k fun G v => (v j : ℕ) = G.1 - 1 - v i :=
  (isDef_tupleVal_sub (d₁ := 1) (d₂ := 1) (fun n => n - 1)
    (fun τ => (isDef_isMax (τ 0)).congr fun G hG v => by
      simp only [tupleVal_one, Function.comp_apply]
      omega) (fun _ => i) (fun _ => j)).congr fun G hG v => by
    simp only [tupleVal_one, Function.comp_apply, pow_one]
    omega

theorem isDef_val_eq_mul_size_add {k : ℕ} (i : Fin k) (a b : ℕ) :
    IsDef k fun G v => (v i : ℕ) = a * G.1.size + b := by
  have h := ((isDef_val_eq_size (0 : Fin (k + 1))).and (isDef_tupleVal_mul_add (d₁ := 1)
    (d₂ := 1) a b (fun _ => 0) (fun _ => i.succ))).exists
  refine isDef_of_eventually 64 (tableInvariant_of_vals fun n f => f i = a * n.size + b) h
    fun G v hn => ?_
  simp only [tupleVal_one, Function.comp_apply, Fin.cons_zero, Fin.cons_succ]
  constructor
  · intro hx
    exact ⟨⟨G.1.size, by have := size_bound hn; omega⟩, rfl, hx.symm⟩
  · rintro ⟨x, hx, h⟩
    rw [← hx]
    omega

theorem isDef_val_eq_size_sub {k : ℕ} (i j : Fin k) :
    IsDef k fun G v => (v j : ℕ) = G.1.size - 1 - v i := by
  have hS : ∀ {k : ℕ} (τ : Fin 1 → Fin k),
      IsDef k fun G v => tupleVal (v ∘ τ) = G.1.size - 1 := by
    intro k τ
    refine isDef_of_eventually 64 (tableInvariant_tupleVal τ fun n t => t = n.size - 1)
      ((isDef_val_eq_size (0 : Fin (k + 1))).and (isDef_val_succ (τ 0).succ 0)).exists
      fun G v hn => ?_
    simp only [tupleVal_one, Function.comp_apply, Fin.cons_zero, Fin.cons_succ]
    have := size_bound hn
    have hpos : 0 < G.1.size := Nat.size_pos.2 (by omega)
    constructor
    · intro hx
      exact ⟨⟨G.1.size, by omega⟩, rfl, by simp only; omega⟩
    · rintro ⟨x, hx, h⟩
      omega
  refine isDef_of_eventually 64 (tableInvariant_of_vals fun n f => f j = n.size - 1 - f i)
    (isDef_tupleVal_sub (d₁ := 1) (d₂ := 1) (fun n => n.size - 1) hS (fun _ => i) (fun _ => j))
    fun G v hn => ?_
  simp only [tupleVal_one, Function.comp_apply, pow_one]
  have := size_bound hn
  omega

end MetaMathlibExt.Complexity.KeyTheorems.ImmermanVardi.Arith
