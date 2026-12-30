/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ArithmeticFunction.PrimeDistribution
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Choose
import Mathlib.Tactic.NormNum

/-!
# The six shifts and their simultaneous residue classes

For the sum translated by one shift we omit its own hit. Every choice of hits for the
remaining shifts then gives a primitive class for the translated variable.
-/

namespace MetaMathlibExt.SmoothPrimePairsEH

open Finset

noncomputable section

/-- The six shifts are the first six nonnegative multiples of 30. -/
@[expose] public def shift (i : Fin 6) : ℕ := 30 * i.val

/-- A fixed class modulo a positive integer divisible by every prime up to `10^10`,
with each of its six translates coprime to the modulus. -/
public structure Presieve (W v : ℕ) : Prop where
  pos : 0 < W
  avoid : ∀ i, (v + shift i).Coprime W
  large : ∀ {p : ℕ}, p.Prime → W.Coprime p → 10 ^ 10 < p

/-- Indicator of the class `a` modulo `q`. -/
@[expose] public def residue (q a n : ℕ) : ℝ := if n ≡ a [MOD q] then 1 else 0

/-- Indicator that `n` translated back by `b` hits one of the shifts in `K` modulo `p`. -/
@[expose] public def hit (K : Finset (Fin 6)) (b n p : ℕ) : ℝ :=
  if ∃ j ∈ K, n + shift j ≡ b [MOD p] then 1 else 0

private theorem avoid_small (p : ℕ) (hp : p.Prime) (j : Fin 6) :
    ((if p ≤ 5 then 1 else 30 : ℕ) + shift j).Coprime p := by
  by_cases h : p ≤ 6
  · have hsmall : ∀ q : Fin 7, q.val.Prime → ∀ i : Fin 6,
        ((if q.val ≤ 5 then 1 else 30) + shift i).Coprime q.val := by decide
    exact hsmall ⟨p, by omega⟩ hp j
  rw [ite_eq_right (by omega : ¬p ≤ 5), Nat.coprime_comm, hp.coprime_iff_not_dvd]
  unfold shift
  rw [show 30 + 30 * j.val = 30 * (1 + j.val) by rw [Nat.mul_add, Nat.mul_one]]
  intro hd
  rcases hp.dvd_mul.mp hd with h30 | hj
  · rw [show 30 = 2 * 3 * 5 by decide] at h30
    rcases hp.dvd_mul.mp h30 with h6 | h5
    · exact h (Nat.le_of_dvd (by decide) h6)
    · have := Nat.le_of_dvd (by decide) h5
      omega
  · have := Nat.le_of_dvd (by omega) hj
    omega

/-- There is a presieved progression for the six shifts. -/
public theorem exists_presieve : ∃ W v, Presieve W v := by
  let s := (range (10 ^ 10 + 1)).filter Nat.Prime
  have hp : ∀ p ∈ s, Nat.Prime p := fun p h => (mem_filter.mp h).2
  let u (p : ℕ) := if p ≤ 5 then 1 else 30
  obtain ⟨v, hv⟩ := Nat.chineseRemainderOfFinset u id s (fun p h => (hp p h).ne_zero)
    (fun p h q k => (Nat.coprime_primes (hp p h) (hp q k)).mpr)
  refine ⟨∏ p ∈ s, p, v, prod_pos fun p h => (hp p h).pos, ?_, ?_⟩
  · intro i
    apply Nat.coprime_prod_right_iff.mpr
    intro p h
    exact ((hv p h).add_right (shift i)).gcd_eq.trans (avoid_small p (hp p h) i)
  · intro p h hc
    by_contra! hle
    have hmem : p ∈ s := mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hle), h⟩
    exact (Nat.coprime_primes h h).mp (Nat.coprime_prod_left_iff.mp hc p hmem) rfl

variable {W v : ℕ} {t : Finset ℕ}

private theorem crt (a : ℕ) (u : ℕ → ℕ) (hp : ∀ p ∈ t, Nat.Prime p)
    (hc : ∀ p ∈ t, W.Coprime p) :
    ∃ x, ∀ n, n ≡ x [MOD W * ∏ p ∈ t, p] ↔ n ≡ a [MOD W] ∧ ∀ p ∈ t, n ≡ u p [MOD p] := by
  induction t using Finset.induction_on with
  | empty => exact ⟨a, by simp⟩
  | @insert p t hpt ih =>
    obtain ⟨y, hy⟩ := ih (fun q h => hp q (mem_insert_of_mem h))
      (fun q h => hc q (mem_insert_of_mem h))
    have hco : p.Coprime (W * ∏ q ∈ t, q) := by
      refine (hc p (mem_insert_self ..)).symm.mul_right (Nat.coprime_prod_right_iff.mpr ?_)
      intro q hq
      apply (Nat.coprime_primes (hp p (mem_insert_self ..)) (hp q (mem_insert_of_mem hq))).mpr
      exact fun h => hpt (h.symm ▸ hq)
    obtain ⟨x, hx, hx'⟩ := Nat.chineseRemainder hco (u p) y
    refine ⟨x, fun n => ?_⟩
    rw [prod_insert hpt, mul_left_comm W p, ← Nat.modEq_and_modEq_iff_modEq_mul hco,
      forall_mem_insert, and_left_comm, ← hy n]
    exact and_congr ⟨fun h => h.trans hx, fun h => h.trans hx.symm⟩
      ⟨fun h => h.trans hx', fun h => h.trans hx'.symm⟩

private theorem classes (H : Presieve W v) (K : Finset (Fin 6)) (b : ℕ)
    (hp : ∀ p ∈ t, Nat.Prime p) (hc : ∀ p ∈ t, W.Coprime p) :
    let q := W * ∏ p ∈ t, p
    ∃ a : Fin (K.card ^ t.card) → ℕ,
      (∀ n, residue W (v + b) n * ∏ p ∈ t, hit K b n p = ∑ f, residue q (a f) n) ∧
      ∀ f, a f ≡ v + b [MOD W] ∧ ∀ p ∈ t, ∃ j ∈ K, a f + shift j ≡ b [MOD p] := by
  classical
  let e : (↥t → ↥K) ≃ Fin (K.card ^ t.card) :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_coe])
  have big (p) (h : p ∈ t) : 150 < p := lt_trans (by decide) (H.large (hp p h) (hc p h))
  have build (f : ↥t → ↥K) : ∃ x, ∀ n, n ≡ x [MOD W * ∏ p ∈ t, p] ↔
      n ≡ v + b [MOD W] ∧ ∀ p : ↥t, n + shift (f p) ≡ b [MOD p] := by
    let u (p : ℕ) := if h : p ∈ t then b + p - shift (f ⟨p, h⟩) else 0
    obtain ⟨x, hx⟩ := crt (v + b) u hp hc
    refine ⟨x, fun n => ?_⟩
    rw [hx]
    apply and_congr_right
    intro _
    rw [← Finset.forall_coe (s := t) (p := fun p : ↥t => n ≡ u p [MOD p])]
    apply forall_congr'
    intro p
    have hb := big p p.property
    have hu : u p + shift (f p) = b + p := by
      simp only [u, dite_eq_left p.property]
      apply Nat.sub_add_cancel
      unfold shift
      omega
    constructor
    · intro h
      have h' := h.add_right (shift (f p))
      rwa [hu, Nat.modEq_add_modulus_iff] at h'
    · intro h
      apply Nat.ModEq.add_right_cancel (Nat.ModEq.refl (shift (f p)))
      rwa [hu, Nat.modEq_add_modulus_iff]
  choose a ha using build
  refine ⟨fun g => a (e.symm g), ?_, ?_⟩
  · intro n
    rw [← e.sum_comp]
    simp only [Equiv.symm_apply_apply, residue, hit, Finset.prod_boole]
    by_cases h : n ≡ v + b [MOD W] ∧ ∀ p ∈ t, ∃ j ∈ K, n + shift j ≡ b [MOD p]
    · have hex (p : ↥t) : ∃ j : ↥K, n + shift j ≡ b [MOD p] := by
        obtain ⟨j, hj, h'⟩ := h.2 p p.property
        exact ⟨⟨j, hj⟩, h'⟩
      choose f hf using hex
      rw [ite_eq_left h.1, ite_eq_left h.2, one_mul, sum_eq_single f,
        ite_eq_left ((ha f n).mpr ⟨h.1, hf⟩)]
      · intro g _ hg
        apply ite_eq_right
        intro he
        apply hg
        funext p
        have heq := Nat.ModEq.add_left_cancel (Nat.ModEq.refl n)
          ((((ha g n).mp he).2 p).trans (hf p).symm)
        have hb := big p p.property
        unfold shift at heq
        have := heq.eq_of_lt_of_lt (by omega) (by omega)
        exact Subtype.ext (Fin.ext (by omega))
      · simp
    · rw [sum_eq_zero]
      · split_ifs <;> first | exact (h ⟨by assumption, by assumption⟩).elim | simp
      · intro g _
        apply ite_eq_right
        intro he
        obtain ⟨hw, hg⟩ := (ha g n).mp he
        exact h ⟨hw, fun p hpt => ⟨g ⟨p, hpt⟩, (g ⟨p, hpt⟩).property, hg ⟨p, hpt⟩⟩⟩
  · intro g
    obtain ⟨hw, hg⟩ := (ha (e.symm g) _).mp (Nat.ModEq.refl _)
    exact ⟨hw, fun p hpt => ⟨_, (e.symm g ⟨p, hpt⟩).property, hg ⟨p, hpt⟩⟩⟩

/-- For a presieved class and a finite set of primes coprime to its modulus, simultaneous
hits have indicator the sum of `6 ^ t.card` class indicators modulo the combined product. -/
public theorem ordinary_classes (H : Presieve W v) (hp : ∀ p ∈ t, Nat.Prime p)
    (hc : ∀ p ∈ t, W.Coprime p) :
    ∃ a : Fin (6 ^ t.card) → ℕ, ∀ n,
      residue W v n * ∏ p ∈ t, hit univ 0 n p = ∑ f, residue (W * ∏ p ∈ t, p) (a f) n := by
  have h := classes H univ 0 hp hc
  rw [show (univ : Finset (Fin 6)).card = 6 by simp, Nat.add_zero] at h
  obtain ⟨a, ha, _⟩ := h
  exact ⟨a, ha⟩

private theorem primitive (H : Presieve W v) (i : Fin 6) (hp : ∀ p ∈ t, Nat.Prime p)
    (hc : ∀ p ∈ t, W.Coprime p) {x : ℕ} (hx : x ≡ v + shift i [MOD W])
    (hj : ∀ p ∈ t, ∃ j ∈ univ.erase i, x + shift j ≡ shift i [MOD p]) :
    x.Coprime (W * ∏ p ∈ t, p) := by
  refine Nat.Coprime.mul_right (hx.gcd_eq.trans (H.avoid i)) (Nat.coprime_prod_right_iff.mpr ?_)
  intro p h
  apply Nat.Coprime.symm
  apply (hp p h).coprime_iff_not_dvd.mpr
  intro hd
  obtain ⟨j, hj', he⟩ := hj p h
  have h0 := hd.modEq_zero_nat.add_right (shift j)
  rw [zero_add] at h0
  have hb := H.large (hp p h) (hc p h)
  have heq := h0.symm.trans he
  unfold shift at heq
  have := heq.eq_of_lt_of_lt (by omega) (by omega)
  exact (mem_erase.mp hj').1 (Fin.ext (by omega))

/-- For a presieved class and a finite set of primes coprime to its modulus, translate
by shift `i` and omit its hit. The simultaneous-hit indicator is a sum over `5 ^ t.card`
units modulo the combined product, using their least nonnegative representatives. -/
public theorem shifted_classes (H : Presieve W v) (i : Fin 6) (hp : ∀ p ∈ t, Nat.Prime p)
    (hc : ∀ p ∈ t, W.Coprime p) :
    let q := W * ∏ p ∈ t, p
    ∃ a : Fin (5 ^ t.card) → (ZMod q)ˣ, ∀ n,
      residue W (v + shift i) n * ∏ p ∈ t, hit (univ.erase i) (shift i) n p =
        ∑ f, residue q (a f).val.val n := by
  have h := classes H (univ.erase i) (shift i) hp hc
  rw [show (univ.erase i).card = 5 by simp [card_erase_of_mem]] at h
  obtain ⟨a, ha, hu⟩ := h
  refine ⟨fun f => ZMod.unitOfCoprime (a f) (primitive H i hp hc (hu f).1 (hu f).2), ?_⟩
  intro n
  rw [ha]
  apply sum_congr rfl
  intro f _
  unfold residue
  apply if_congr _ rfl rfl
  simp only [ZMod.coe_unitOfCoprime, ZMod.val_natCast, Nat.ModEq, Nat.mod_mod]

end

end MetaMathlibExt.SmoothPrimePairsEH
