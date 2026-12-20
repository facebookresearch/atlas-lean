/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.KeyTheorems.ImmermanVardi.Arith.Tuple

/-!
# Immerman-Vardi arithmetic: iteration through least fixed points

If the start value `F 0` and the step `W ↦ H W` of a recursion `F (q + 1) = H (F q)` are
first-order relations between tuple values, then the graph of `q ↦ F q` (as long as all values
fit in the tuple) is FO + LFP definable: it is the least relation containing the start and closed
under the step. Instances: affine maps `q ↦ a q + b` between tuples of any lengths, and
countdowns `q ↦ S - q` from a definable start `S`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.ImmermanVardi.Arith

private theorem append_comp_castAdd' {α : Type*} {d k j : ℕ} (w : Fin d → α) (v : Fin k → α)
    (σ : Fin j → Fin d) : Fin.append w v ∘ (Fin.castAdd k ∘ σ) = w ∘ σ :=
  funext fun i => Fin.append_left w v (σ i)

private theorem append_comp_natAdd' {α : Type*} {d k : ℕ} (w : Fin d → α) (v : Fin k → α) :
    Fin.append w v ∘ Fin.natAdd d = v :=
  funext (Fin.append_right w v)

theorem tupleVal_one {n : ℕ} (w : Fin 1 → Fin n) : tupleVal w = w 0 := by
  simp [tupleVal]

private theorem isDef_iter_aux {d₁ d₂ : ℕ} (F H : ℕ → ℕ → ℕ)
    (hFH : ∀ n q, F n (q + 1) = H n (F n q))
    (h0 : ∀ {k : ℕ} (τ : Fin d₂ → Fin k), IsDef k fun G v => tupleVal (v ∘ τ) = F G.1 0)
    (hs : ∀ {k : ℕ} (τ τ' : Fin d₂ → Fin k),
      IsDef k fun G v => tupleVal (v ∘ τ) = H G.1 (tupleVal (v ∘ τ'))) :
    IsDef (d₁ + d₂) fun G v => (∀ q ≤ tupleVal (v ∘ Fin.castAdd d₂), F G.1 q < G.1 ^ d₂) ∧
      tupleVal (v ∘ Fin.natAdd d₁) = F G.1 (tupleVal (v ∘ Fin.castAdd d₂)) := by
  -- the body: the start, or one step from a tuple already in the relation
  have hB : IsDefR (d₁ + d₂) (d₁ + d₂) fun G X z =>
      (tupleVal (z ∘ Fin.castAdd d₂) = 0 ∧ tupleVal (z ∘ Fin.natAdd d₁) = F G.1 0) ∨
      ∃ z' : Fin (d₁ + d₂) → Fin G.1, X z' ∧
        tupleVal (z' ∘ Fin.castAdd d₂) + 1 = tupleVal (z ∘ Fin.castAdd d₂) ∧
        tupleVal (z ∘ Fin.natAdd d₁) = H G.1 (tupleVal (z' ∘ Fin.natAdd d₁)) := by
    have hstep := (isDef_tupleVal_add_const (Fin.castAdd (d₁ + d₂) ∘ Fin.castAdd d₂)
      (Fin.natAdd (d₁ + d₂) ∘ Fin.castAdd d₂) 1).and
        (hs (Fin.natAdd (d₁ + d₂) ∘ Fin.natAdd d₁) (Fin.castAdd (d₁ + d₂) ∘ Fin.natAdd d₁))
    refine ((IsDefR.lift ((isDef_tupleVal_eq_const (Fin.castAdd d₂) 0).and
      (h0 (Fin.natAdd d₁)))).or (isDefR_exists_tuple (d₁ + d₂)
        ((IsDefR.atom (Fin.castAdd (d₁ + d₂))).and (IsDefR.lift hstep)))).congr
      fun G _ X z => ?_
    simp only [append_comp_castAdd, append_comp_castAdd', append_comp_natAdd]
  refine (isDef_lfp hB).congr fun G hG z => ?_
  constructor
  · intro h
    apply h fun z => (∀ q ≤ tupleVal (z ∘ Fin.castAdd d₂), F G.1 q < G.1 ^ d₂) ∧
      tupleVal (z ∘ Fin.natAdd d₁) = F G.1 (tupleVal (z ∘ Fin.castAdd d₂))
    rintro w (⟨h1, h2⟩ | ⟨z', ⟨h1, h2⟩, h3, h4⟩)
    · refine ⟨fun q hq => ?_, by rw [h1, h2]⟩
      obtain rfl : q = 0 := by omega
      rw [← h2]
      exact tupleVal_lt _
    · refine ⟨fun q hq => ?_, by rw [← h3, hFH, ← h2, h4]⟩
      rcases Nat.lt_or_ge q (tupleVal (w ∘ Fin.castAdd d₂)) with hq' | hq'
      · exact h1 q (by omega)
      · obtain rfl : q = tupleVal (z' ∘ Fin.castAdd d₂) + 1 := by omega
        rw [hFH, ← h2, ← h4]
        exact tupleVal_lt _
  · rintro ⟨h1, h2⟩ X hX
    suffices ∀ N (z : Fin (d₁ + d₂) → Fin G.1), tupleVal (z ∘ Fin.castAdd d₂) = N →
        (∀ q ≤ N, F G.1 q < G.1 ^ d₂) → tupleVal (z ∘ Fin.natAdd d₁) = F G.1 N → X z from
      this _ z rfl h1 h2
    intro N
    induction N with
    | zero => exact fun z hz _ hw => hX z (Or.inl ⟨hz, hw⟩)
    | succ N ih =>
      intro z hz hq hw
      have hlt := tupleVal_lt (z ∘ Fin.castAdd d₂)
      obtain ⟨u, hu⟩ := exists_tupleVal_eq hG (d := d₁) (N := N) (by omega)
      obtain ⟨w, hw'⟩ := exists_tupleVal_eq hG (d := d₂) (N := F G.1 N) (hq N (by omega))
      refine hX z (Or.inr ⟨Fin.append u w, ih _ ?_ (fun q hq' => hq q (by omega)) ?_, ?_, ?_⟩)
      · rw [append_comp_castAdd, hu]
      · rw [append_comp_natAdd', hw']
      · rw [append_comp_castAdd, hu, hz]
      · rw [hw, hFH, append_comp_natAdd', hw']

theorem isDef_iter {d₁ d₂ : ℕ} (F H : ℕ → ℕ → ℕ) (hFH : ∀ n q, F n (q + 1) = H n (F n q))
    (h0 : ∀ {k : ℕ} (τ : Fin d₂ → Fin k), IsDef k fun G v => tupleVal (v ∘ τ) = F G.1 0)
    (hs : ∀ {k : ℕ} (τ τ' : Fin d₂ → Fin k),
      IsDef k fun G v => tupleVal (v ∘ τ) = H G.1 (tupleVal (v ∘ τ')))
    {k : ℕ} (σ : Fin d₁ → Fin k) (τ : Fin d₂ → Fin k) :
    IsDef k fun G v => (∀ q ≤ tupleVal (v ∘ σ), F G.1 q < G.1 ^ d₂) ∧
      tupleVal (v ∘ τ) = F G.1 (tupleVal (v ∘ σ)) :=
  ((isDef_iter_aux F H hFH h0 hs).comp (Fin.append σ τ)).congr fun _ _ v => by
    simp only [Function.comp_assoc, append_comp_castAdd, append_comp_natAdd']

theorem isDef_tupleVal_mul_add {d₁ d₂ k : ℕ} (a b : ℕ) (σ : Fin d₁ → Fin k)
    (τ : Fin d₂ → Fin k) : IsDef k fun _ v => a * tupleVal (v ∘ σ) + b = tupleVal (v ∘ τ) := by
  refine (isDef_iter (fun _ q => a * q + b) (fun _ W => W + a) (fun _ q => by ring)
    (fun τ => (isDef_tupleVal_eq_const τ b).congr fun _ _ _ => by simp)
    (fun τ τ' => (isDef_tupleVal_add_const τ' τ a).congr fun _ _ _ => eq_comm) σ τ).congr
    fun G _ v => ?_
  constructor
  · exact fun h => h.2.symm
  · intro h
    refine ⟨fun q hq => ?_, h.symm⟩
    have := tupleVal_lt (v ∘ τ)
    have : a * q ≤ a * tupleVal (v ∘ σ) := Nat.mul_le_mul_left a hq
    omega

theorem isDef_tupleVal_sub {d₁ d₂ : ℕ} (S : ℕ → ℕ)
    (hS : ∀ {k : ℕ} (τ : Fin d₂ → Fin k), IsDef k fun G v => tupleVal (v ∘ τ) = S G.1)
    {k : ℕ} (σ : Fin d₁ → Fin k) (τ : Fin d₂ → Fin k) :
    IsDef k fun G v => S G.1 < G.1 ^ d₂ ∧ tupleVal (v ∘ τ) = S G.1 - tupleVal (v ∘ σ) := by
  have hpred : ∀ {k : ℕ} (τ τ' : Fin d₂ → Fin k),
      IsDef k fun G v => tupleVal (v ∘ τ) = tupleVal (v ∘ τ') - 1 := fun τ τ' =>
    (((isDef_tupleVal_eq_const τ' 0).and (isDef_tupleVal_eq_const τ 0)).or
      (isDef_tupleVal_add_const τ τ' 1)).congr fun _ _ _ => by omega
  refine (isDef_iter (fun n q => S n - q) (fun _ W => W - 1) (fun _ q => by omega)
    (fun τ => (hS τ).congr fun _ _ _ => by simp) hpred σ τ).congr fun G _ v => ?_
  constructor
  · exact fun h => ⟨by simpa using h.1 0 (Nat.zero_le _), h.2⟩
  · exact fun h => ⟨fun q _ => lt_of_le_of_lt (Nat.sub_le _ _) h.1, h.2⟩

theorem isDef_tupleVal_eq_card {k d : ℕ} (σ : Fin d → Fin k) :
    IsDef k fun G v => tupleVal (v ∘ σ) = G.1 := by
  refine isDef_of_eventually 2 (tableInvariant_tupleVal σ fun n t => t = n)
    ((isDef_const k (1 < d)).and
      (isDef_fintype_and fun i : Fin d =>
        isDef_val_eq_const (σ i) (if (i : ℕ) = 1 then 1 else 0)))
    fun G v hn => ?_
  rw [tupleVal_eq_iff]
  refine and_congr ?_ (forall_congr' fun i => ?_)
  · constructor
    · intro h
      by_contra h'
      have : G.1 ^ d ≤ G.1 ^ 1 := Nat.pow_le_pow_right (by omega) (by omega)
      rw [pow_one] at this
      omega
    · intro h
      calc G.1 = G.1 ^ 1 := (pow_one _).symm
        _ < G.1 ^ d := Nat.pow_lt_pow_right (by omega) h
  · simp only [Function.comp_apply]
    split_ifs with hi
    · rw [hi, pow_one, Nat.div_self (by omega), Nat.mod_eq_of_lt (by omega)]
    · rcases Nat.lt_or_ge (i : ℕ) 1 with h0 | h2
      · obtain h0 : (i : ℕ) = 0 := by omega
        rw [h0, pow_zero, Nat.div_one, Nat.mod_self]
      · have : G.1 ^ 1 < G.1 ^ (i : ℕ) := Nat.pow_lt_pow_right (by omega) (by omega)
        rw [Nat.div_eq_of_lt (by simpa using this), Nat.zero_mod]

end MetaMathlibExt.Complexity.KeyTheorems.ImmermanVardi.Arith
