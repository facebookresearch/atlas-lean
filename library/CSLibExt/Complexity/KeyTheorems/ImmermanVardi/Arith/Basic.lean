/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.KeyTheorems.ImmermanVardi.Definable

/-!
# Immerman-Vardi arithmetic: digits, tuple quantifiers and constants

Basic tools for the arithmetic of the machine input: the base-`n` digits of `tupleVal`,
existential quantifiers over tuples of vertices (for queries and for positive bodies), and
comparisons of a vertex with a constant.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.ImmermanVardi.Arith

/-! ### Base-`n` digits -/

theorem tupleVal_cons {n d : ℕ} (a : Fin n) (w : Fin d → Fin n) :
    tupleVal (Fin.cons a w : Fin (d + 1) → Fin n) = a + n * tupleVal w := by
  simp only [tupleVal, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.val_zero, pow_zero,
    mul_one, Fin.val_succ, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pow_succ]
  ring

theorem tupleVal_zero_dim {n : ℕ} (w : Fin 0 → Fin n) : tupleVal w = 0 := by
  simp [tupleVal]

theorem tupleVal_eq_iff {n : ℕ} : ∀ {d : ℕ} (w : Fin d → Fin n) (N : ℕ),
    tupleVal w = N ↔ N < n ^ d ∧ ∀ i, (w i : ℕ) = N / n ^ (i : ℕ) % n
  | 0, w, N => by
    rw [tupleVal_zero_dim]
    simp only [pow_zero, IsEmpty.forall_iff, and_true]
    omega
  | d + 1, w, N => by
    have hn : 0 < n := Nat.pos_of_ne_zero fun h => (h ▸ w 0).elim0
    rw [← Fin.cons_self_tail w, tupleVal_cons, Fin.forall_fin_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, Fin.val_zero, pow_zero, Nat.div_one, Fin.val_succ,
      pow_succ']
    have ih := tupleVal_eq_iff (Fin.tail w) (N / n)
    have hdm : N / n = tupleVal (Fin.tail w) ∧ N % n = w 0 ↔
        (w 0 : ℕ) + n * tupleVal (Fin.tail w) = N ∧ (w 0 : ℕ) < n := Nat.div_mod_unique hn
    have hw0 := (w 0).isLt
    constructor
    · intro h
      obtain ⟨h1, h2⟩ := hdm.2 ⟨h, hw0⟩
      obtain ⟨h3, h4⟩ := ih.1 h1.symm
      refine ⟨?_, h2.symm, fun i => ?_⟩
      · rw [Nat.div_lt_iff_lt_mul hn] at h3
        rwa [mul_comm]
      · rw [h4 i, Nat.div_div_eq_div_mul]
    · rintro ⟨h1, h2, h3⟩
      have h4 : tupleVal (Fin.tail w) = N / n := by
        refine ih.2 ⟨?_, fun i => ?_⟩
        · rw [Nat.div_lt_iff_lt_mul hn, mul_comm]
          exact h1
        · rw [h3 i, Nat.div_div_eq_div_mul]
      rw [h4, h2]
      exact Nat.mod_add_div N n

theorem tupleVal_lt {n d : ℕ} (w : Fin d → Fin n) : tupleVal w < n ^ d :=
  ((tupleVal_eq_iff w _).1 rfl).1

theorem exists_tupleVal_eq {n : ℕ} (hn : 0 < n) {d N : ℕ} (hN : N < n ^ d) :
    ∃ w : Fin d → Fin n, tupleVal w = N :=
  ⟨fun i => ⟨N / n ^ (i : ℕ) % n, Nat.mod_lt _ hn⟩, (tupleVal_eq_iff _ N).2 ⟨hN, fun _ => rfl⟩⟩

theorem tupleVal_inj {n d : ℕ} {w w' : Fin d → Fin n} : tupleVal w = tupleVal w' ↔ w = w' := by
  refine ⟨fun h => funext fun i => Fin.ext ?_, fun h => h ▸ rfl⟩
  have h1 := ((tupleVal_eq_iff w (tupleVal w')).1 h).2 i
  have h2 := ((tupleVal_eq_iff w' (tupleVal w')).1 rfl).2 i
  rw [h1, h2]

/-! ### Changing the number of variables -/

private theorem isDefR_cast {m a b : ℕ} (h : a = b) {B : RQuery m a} (hB : IsDefR m a B) :
    IsDefR m b fun G X v => B G X (v ∘ Fin.cast h) := by
  subst h
  exact hB.congr fun _ _ _ _ => Iff.rfl

/-! ### Existential quantifiers over tuples -/

theorem isDefR_exists_tuple {m k : ℕ} : ∀ (d : ℕ) {B : RQuery m (d + k)},
    IsDefR m (d + k) B →
      IsDefR m k fun G X v => ∃ w : Fin d → Fin G.1, B G X (Fin.append w v)
  | 0, B, hB => by
    refine (isDefR_cast (Nat.zero_add k) hB).congr fun G _ X v => ?_
    rw [Fin.exists_fin_zero_pi, Fin.append_left_nil _ _ rfl]
  | d + 1, B, hB => by
    refine (isDefR_exists_tuple d
      (IsDefR.exists (isDefR_cast (Nat.add_right_comm d 1 k) hB))).congr fun G _ X v => ?_
    simp only [Fin.exists_fin_succ_pi, Fin.append_cons]
    exact exists_comm

theorem isDef_exists_tuple {k : ℕ} : ∀ (d : ℕ) {P : Query (d + k)},
    IsDef (d + k) P → IsDef k fun G v => ∃ w : Fin d → Fin G.1, P G (Fin.append w v)
  | 0, P, hP => by
    refine (hP.comp (Fin.cast (Nat.zero_add k))).congr fun G _ v => ?_
    rw [Fin.exists_fin_zero_pi, Fin.append_left_nil _ _ rfl]
  | d + 1, P, hP => by
    refine (isDef_exists_tuple d
      (IsDef.exists (hP.comp (Fin.cast (Nat.add_right_comm d 1 k))))).congr fun G _ v => ?_
    simp only [Fin.exists_fin_succ_pi, Fin.append_cons]
    exact exists_comm

/-! ### Vertices and constants -/

theorem isDef_val_eq_zero {k : ℕ} (i : Fin k) : IsDef k fun _ v => (v i : ℕ) = 0 := by
  refine ((isDef_lt (0 : Fin (k + 1)) i.succ).not.forall).congr fun G _ v => ?_
  simp only [Fin.cons_zero, Fin.cons_succ]
  constructor
  · intro h
    by_contra h'
    exact h ⟨0, Nat.pos_of_ne_zero fun h0 => (h0 ▸ v i).elim0⟩
      (by rw [Fin.lt_def]; exact Nat.pos_of_ne_zero h')
  · intro h a ha
    rw [Fin.lt_def] at ha
    omega

theorem isDef_isMax {k : ℕ} (i : Fin k) :
    IsDef k fun G v => (v i : ℕ) + 1 = G.1 := by
  refine ((isDef_lt i.succ (0 : Fin (k + 1))).not.forall).congr fun G _ v => ?_
  simp only [Fin.cons_zero, Fin.cons_succ]
  have := (v i).isLt
  constructor
  · intro h
    by_contra h'
    exact h ⟨v i + 1, by omega⟩ (by rw [Fin.lt_def]; simp)
  · intro h a ha
    rw [Fin.lt_def] at ha
    have := a.isLt
    omega

theorem isDef_val_succ {k : ℕ} (i j : Fin k) :
    IsDef k fun _ v => (v i : ℕ) + 1 = v j := by
  have h := (isDef_lt i j).and
    ((((isDef_lt i.succ (0 : Fin (k + 1))).and (isDef_lt 0 j.succ)).not).forall)
  refine h.congr fun G _ v => ?_
  simp only [Fin.cons_zero, Fin.cons_succ, Fin.lt_def]
  constructor
  · rintro ⟨h1, h2⟩
    by_contra h3
    exact h2 ⟨v i + 1, by have := (v j).isLt; omega⟩
      ⟨Nat.lt_succ_self _, by change (v i : ℕ) + 1 < v j; omega⟩
  · intro h1
    refine ⟨by omega, fun a ⟨h2, h3⟩ => ?_⟩
    omega

end MetaMathlibExt.Complexity.KeyTheorems.ImmermanVardi.Arith

/-! ### Frozen statements used by the later constructions -/

namespace MetaMathlibExt.Complexity.KeyTheorems.ImmermanVardi

open MetaMathlibExt.Complexity.KeyTheorems.ImmermanVardi.Arith

theorem isDef_val_eq_const {k : ℕ} (i : Fin k) (c : ℕ) : IsDef k fun _ v => (v i : ℕ) = c := by
  induction c generalizing k with
  | zero => exact isDef_val_eq_zero i
  | succ c ih =>
    refine ((ih (k := k + 1) (0 : Fin (k + 1))).and
      (isDef_val_succ 0 i.succ)).exists.congr fun G _ v => ?_
    simp only [Fin.cons_zero, Fin.cons_succ]
    constructor
    · rintro ⟨a, h1, h2⟩
      omega
    · intro h
      exact ⟨⟨c, by have := (v i).isLt; omega⟩, rfl, by simp [h]⟩

theorem isDef_card_ge (N : ℕ) : IsDef 0 fun G _ => N ≤ G.1 := by
  cases N with
  | zero => exact (isDef_true 0).congr fun _ _ _ => by simp
  | succ N =>
    refine (isDef_val_eq_const (0 : Fin 1) N).exists.congr fun G _ v => ?_
    simp only [Fin.cons_zero]
    constructor
    · rintro ⟨a, ha⟩
      have := a.isLt
      omega
    · intro h
      exact ⟨⟨N, by omega⟩, rfl⟩

theorem isDef_card_eq (c : ℕ) : IsDef 0 fun G _ => G.1 = c :=
  ((isDef_card_ge c).and (isDef_card_ge (c + 1)).not).congr fun _ _ _ => by omega

end MetaMathlibExt.Complexity.KeyTheorems.ImmermanVardi

namespace MetaMathlibExt.Complexity.KeyTheorems.ImmermanVardi.Arith

-- A query about the number of vertices alone, in any number of variables.
theorem isDef_card_ge_k {k : ℕ} (N : ℕ) : IsDef k fun G _ => N ≤ G.1 :=
  (isDef_card_ge N).comp Fin.elim0

theorem isDef_card_eq_k {k : ℕ} (c : ℕ) : IsDef k fun G _ => G.1 = c :=
  (isDef_card_eq c).comp Fin.elim0

end MetaMathlibExt.Complexity.KeyTheorems.ImmermanVardi.Arith
