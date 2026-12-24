/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Order.SupClosed
public import MathlibExt.GroupTheory.NilpotentClassFourVarietyLatticeKourovka3Problem53Defs
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# The lattice of group varieties is not locally finite

This module refutes local finiteness for the lattice of all group varieties (Kourovka 6.14,
second part). It does not address the lattice of locally finite varieties.
-/

namespace MathlibExt.GroupTheory.VarietyLatticeNotLocallyFiniteKourovka6Problem14Wanted

open MathlibExt.GroupTheory.NilpotentClassFourVarietyLatticeKourovka3Problem53Wanted
  (IsFullyInvariant)

/-- Kourovka 6.14, second lattice (A. V. Kuznetsov): the lattice of all varieties of groups is
locally finite. -/
@[expose] public def varietiesLatticeLocallyFinite : Prop :=
  ∀ S : Set (Subgroup (FreeGroup ℕ)), S.Finite → (∀ N ∈ S, IsFullyInvariant N) →
    (latticeClosure S).Finite

open PowerSeries
open scoped commutatorElement

section Expansion

variable {R : Type*} [Ring R]

-- The degree-n coefficient is allowed to vanish. Factoring on the right lets us use
-- cancellation by X even though the coefficient ring has zero divisors.
private def Leads (g : (PowerSeries R)ˣ) (n : ℕ) (a : R) : Prop :=
  constantCoeff (g : PowerSeries R) = 1 ∧ ∃ f : PowerSeries R,
    (g : PowerSeries R) - 1 = f * X ^ n ∧ constantCoeff f = a

variable {g h : (PowerSeries R)ˣ} {m n : ℕ} {a b : R}

private lemma Leads.unique (ha : Leads g n a) (hb : Leads g n b) : a = b := by
  obtain ⟨_, f, hf, rfl⟩ := ha
  obtain ⟨_, k, hk, rfl⟩ := hb
  rw [mul_X_pow_cancel (hf.symm.trans hk)]

private lemma leads_one (n : ℕ) : Leads (1 : (PowerSeries R)ˣ) n 0 :=
  ⟨by simp, 0, by simp⟩

private lemma Leads.mul (ha : Leads g n a) (hb : Leads h n b) : Leads (g * h) n (a + b) := by
  obtain ⟨cg, f, hf, rfl⟩ := ha
  obtain ⟨ch, k, hk, rfl⟩ := hb
  refine ⟨by simp [cg, ch], f + g.val * k, ?_, by simp [cg]⟩
  rw [Units.val_mul, add_mul, mul_assoc, ← hf, ← hk, mul_sub, mul_one]
  abel

private lemma Leads.pow (ha : Leads g n a) (k : ℕ) : Leads (g ^ k) n ((k : ℤ) • a) := by
  induction k with
  | zero => simpa using (leads_one (R := R) n)
  | succ k ih => simpa [pow_succ, add_smul] using ih.mul ha

private lemma Leads.inv_const (ha : Leads g n a) :
    constantCoeff (↑g⁻¹ : PowerSeries R) = 1 := by
  simpa only [map_mul, ha.1, mul_one, map_one] using congrArg constantCoeff (Units.inv_mul g)

private lemma Leads.inv (ha : Leads g n a) : Leads g⁻¹ n (-a) := by
  have hc := ha.inv_const
  obtain ⟨_, f, hf, rfl⟩ := ha
  refine ⟨hc, -(g⁻¹.val * f), ?_, by simp [hc]⟩
  rw [neg_mul, mul_assoc, ← hf, mul_sub, Units.inv_mul, mul_one, neg_sub]

private lemma tails_mul (f k : PowerSeries R) (m n : ℕ) :
    f * X ^ m * (k * X ^ n) = f * k * X ^ (m + n) := by
  rw [← mul_assoc, mul_assoc f, X_pow_mul, ← mul_assoc, mul_assoc, ← pow_add]

-- In the power series ring, ⁅g,h⁆ - 1 = (gh - hg)g⁻¹h⁻¹. The difference gh - hg is also
-- the ring bracket of g - 1 and h - 1, and both inverses have constant term 1.
private lemma Leads.bracket (ha : Leads g m a) (hb : Leads h n b) :
    Leads ⁅g, h⁆ (m + n) ⁅a, b⁆ := by
  have ci := ha.inv_const
  have cj := hb.inv_const
  obtain ⟨cg, f, hf, rfl⟩ := ha
  obtain ⟨ch, k, hk, rfl⟩ := hb
  have hdiff : g.val * h.val - h.val * g.val = (f * k - k * f) * X ^ (m + n) := by
    calc
      _ = (g.val - 1) * (h.val - 1) - (h.val - 1) * (g.val - 1) := by
        simp only [sub_mul, mul_sub, one_mul, mul_one]; abel
      _ = _ := by rw [hf, hk, tails_mul, tails_mul, add_comm n m, sub_mul]
  rw [commutatorElement_def]
  refine ⟨by simp [cg, ch, ci, cj], (f * k - k * f) * g⁻¹.val * h⁻¹.val, ?_,
    by simp [ci, cj, Ring.lie_def]⟩
  rw [mul_assoc _ _ (X ^ _), ← X_pow_mul, ← mul_assoc _ (X ^ _) _,
    mul_assoc _ _ (X ^ _), ← X_pow_mul, ← mul_assoc _ (X ^ _) _, ← hdiff,
    sub_mul, mul_assoc h.val, Units.mul_inv, mul_one, sub_mul, Units.mul_inv]
  rfl

end Expansion

-- Use the same bracket trees for the group words and their leading Lie polynomials.
private def first {T : Type*} [Bracket T T] (x y : T) : T :=
  let z := ⁅x, y⁆
  ⁅z, ⁅z, ⁅⁅z, x⁆, ⁅z, y⁆⁆⁆⁆

private def second {T : Type*} [Bracket T T] (x y : T) : T :=
  let z := ⁅x, y⁆
  ⁅⁅z, ⁅z, x⁆⁆, ⁅z, ⁅z, y⁆⁆⁆

section Covariance

variable {L : Type*} [LieRing L]

private lemma change_bracket (x y : L) (p q r s : ℤ) :
    ⁅p • x + q • y, r • x + s • y⁆ = (p * s - q * r) • ⁅x, y⁆ := by
  simp only [add_lie, lie_add, zsmul_lie, lie_zsmul, lie_self, smul_zero, zero_add, add_zero]
  rw [← lie_skew y x, smul_neg, smul_neg, sub_smul, mul_smul, mul_smul, sub_eq_add_neg,
    add_comm, smul_comm r q, smul_comm s p]

private lemma change_words (x y : L) (p q r s : ℤ) :
    first (p • x + q • y) (r • x + s • y) = (p * s - q * r) ^ 5 • first x y ∧
    second (p • x + q • y) (r • x + s • y) = (p * s - q * r) ^ 5 • second x y := by
  let z := ⁅x, y⁆
  have h (a b : ℤ) : ⁅z, a • x + b • y⁆ = a • ⁅z, x⁆ + b • ⁅z, y⁆ := by
    rw [lie_add, lie_zsmul, lie_zsmul]
  have k (a b : ℤ) : ⁅z, a • ⁅z, x⁆ + b • ⁅z, y⁆⁆ =
      a • ⁅z, ⁅z, x⁆⁆ + b • ⁅z, ⁅z, y⁆⁆ := by rw [lie_add, lie_zsmul, lie_zsmul]
  simp only [first, second, change_bracket x y p q r s, ← show z = ⁅x, y⁆ from rfl,
    zsmul_lie, lie_zsmul, h, k, change_bracket, pow_succ, pow_zero, one_mul, mul_smul, and_self]

end Covariance

private abbrev Mat := Matrix (Fin 3) (Fin 3) ℤ

private def A : Mat := !![0, 1, 0; 1, 0, 1; 1, 0, 0]
private def B : Mat := !![0, 0, 1; 0, 1, 0; 1, 0, 1]
private def U := first A B
private def V := second A B

private lemma entries : U 0 2 = -18 ∧ V 0 2 = 0 ∧ U 1 1 = 0 ∧ V 1 1 = -18 := by
  norm_num [U, V, first, second, Ring.lie_def, A, B, Matrix.mul_apply, Fin.sum_univ_succ]

private lemma independent (i j : ℤ) (h : i • U = j • V) : i = 0 ∧ j = 0 := by
  obtain ⟨hu, hv, hu', hv'⟩ := entries
  have h₁ := congrArg (fun M : Mat ↦ M 0 2) h
  have h₂ := congrArg (fun M : Mat ↦ M 1 1) h
  simp only [Matrix.smul_apply, hu, hv, hu', hv', zsmul_eq_mul, Int.cast_id] at h₁ h₂
  omega

private abbrev F := FreeGroup ℕ

private noncomputable def generator (a : Mat) : (PowerSeries Mat)ˣ :=
  (show IsUnit (1 + C a * X : PowerSeries Mat) from
    isUnit_iff_constantCoeff.mpr (by simp)).unit

private lemma generator_leads (a : Mat) : Leads (generator a) 1 a := by
  refine ⟨?_, C a, ?_⟩ <;> simp [generator]

private noncomputable def expansion : F →* (PowerSeries Mat)ˣ :=
  FreeGroup.lift fun i ↦ generator (if i = 0 then A else B)

private lemma linear_part (x : F) : ∃ p q : ℤ, Leads (expansion x) 1 (p • A + q • B) := by
  induction x using FreeGroup.induction_on with
  | one => exact ⟨0, 0, by simpa using (leads_one (R := Mat) 1)⟩
  | of i =>
    by_cases hi : i = 0
    · exact ⟨1, 0, by simpa [expansion, hi] using generator_leads A⟩
    · exact ⟨0, 1, by simpa [expansion, hi] using generator_leads B⟩
  | inv_of i ih =>
    obtain ⟨p, q, hp⟩ := ih
    exact ⟨-p, -q, by simpa [add_comm] using hp.inv⟩
  | mul x y hx hy =>
    obtain ⟨p, q, hp⟩ := hx
    obtain ⟨r, s, hr⟩ := hy
    exact ⟨p + r, q + s, by simpa [add_smul, add_add_add_comm] using hp.mul hr⟩

private lemma map_first {G H : Type*} [Group G] [Group H] (f : G →* H) (x y : G) :
    f (first x y) = first (f x) (f y) := by
  simp only [first, map_commutatorElement]

private lemma map_second {G H : Type*} [Group G] [Group H] (f : G →* H) (x y : G) :
    f (second x y) = second (f x) (f y) := by
  simp only [second, map_commutatorElement]

private lemma leading_words {R : Type*} [Ring R] {x y : (PowerSeries R)ˣ} {a b : R}
    (hx : Leads x 1 a) (hy : Leads y 1 b) :
    Leads (first x y) 10 (first a b) ∧ Leads (second x y) 10 (second a b) := by
  have hz := hx.bracket hy
  have hl := hz.bracket hx
  have hr := hz.bracket hy
  exact ⟨hz.bracket (hz.bracket (hl.bracket hr)), (hz.bracket hl).bracket (hz.bracket hr)⟩

private def u : F := first (FreeGroup.of 0) (FreeGroup.of 1)
private def v : F := second (FreeGroup.of 0) (FreeGroup.of 1)

private lemma leading_u : Leads (expansion u) 10 U := by
  have h₀ : Leads (expansion (FreeGroup.of 0)) 1 A := by
    simpa [expansion] using generator_leads A
  have h₁ : Leads (expansion (FreeGroup.of 1)) 1 B := by
    simpa [expansion] using generator_leads B
  rw [u, map_first]
  exact (leading_words h₀ h₁).1

private lemma synchronized (φ : F →* F) :
    ∃ t : ℤ, Leads (expansion (φ u)) 10 (t • U) ∧ Leads (expansion (φ v)) 10 (t • V) := by
  obtain ⟨p, q, h⟩ := linear_part (φ (FreeGroup.of 0))
  obtain ⟨r, s, k⟩ := linear_part (φ (FreeGroup.of 1))
  let instLieRingMat : LieRing Mat := LieRing.ofAssociativeRing
  obtain ⟨h₁, h₂⟩ := change_words A B p q r s
  have hw := leading_words h k
  rw [h₁, h₂] at hw
  refine ⟨(p * s - q * r) ^ 5, ?_⟩
  simpa only [u, v, U, V, map_first, map_second] using hw

-- Requiring the bound after every substitution, not just in our chosen expansion,
-- makes these subgroups fully invariant.
private noncomputable def line (P : Mat) : Subgroup F where
  carrier := {w | ∀ φ : F →* F, ∃ t : ℤ, Leads (expansion (φ w)) 10 (t • P)}
  one_mem' φ := ⟨0, by simpa using (leads_one (R := Mat) 10)⟩
  mul_mem' := by
    intro x y hx hy φ
    obtain ⟨i, hi⟩ := hx φ
    obtain ⟨j, hj⟩ := hy φ
    exact ⟨i + j, by simpa [add_smul] using hi.mul hj⟩
  inv_mem' := by
    intro x hx φ
    obtain ⟨i, hi⟩ := hx φ
    exact ⟨-i, by simpa using hi.inv⟩

private lemma line_invariant (P : Mat) : IsFullyInvariant (line P) := by
  rintro φ _ ⟨w, hw, rfl⟩ ψ
  exact hw (ψ.comp φ)

private instance instCharacteristicLine (P : Mat) : (line P).Characteristic :=
  Subgroup.characteristic_iff_map_le.mpr fun φ ↦ line_invariant P φ.toMonoidHom

-- All degree-ten coefficients lie in ℤ(nP), and the subgroup contains x^n.
-- When x = u and P = U, leading_u shows that this bound is attained.
private def Step (K : Subgroup F) (x : F) (P : Mat) (n : ℕ) : Prop :=
  K ≤ line ((n : ℤ) • P) ∧ x ^ n ∈ K

-- The join adds a multiple of cQ - P. On intersecting with the Q-axis, that multiple
-- must cancel the P-coordinate, so it is itself divisible by n.
private lemma project {x y : F} {P Q : Mat} {K : Subgroup F} {n : ℕ} (c : ℕ)
    (hind : ∀ i j : ℤ, i • P = j • Q → i = 0)
    (hsync : ∀ φ : F →* F, ∃ t : ℤ,
      Leads (expansion (φ x)) 10 (t • P) ∧ Leads (expansion (φ y)) 10 (t • Q))
    (hs : Step K x P n) :
    Step ((K ⊔ line ((c : ℤ) • Q - P)) ⊓ line Q) y Q (n * c) := by
  constructor
  · intro w hw φ
    obtain ⟨a, ha, b, hb, rfl⟩ := Subgroup.mem_sup_of_normal_right.mp hw.1
    obtain ⟨i, hi⟩ := hs.1 ha φ
    obtain ⟨j, hj⟩ := hb φ
    obtain ⟨k, hk⟩ := hw.2 φ
    rw [map_mul, map_mul] at hk
    have he := (hi.mul hj).unique hk
    rw [← mul_smul, smul_sub, ← mul_smul] at he
    have hj' : i * (n : ℤ) = j := by
      apply sub_eq_zero.mp
      apply hind _ (k - j * (c : ℤ))
      rw [sub_smul, sub_smul, ← he]
      abel
    subst j
    refine ⟨i, ?_⟩
    rw [map_mul, map_mul, Nat.cast_mul, ← mul_smul, ← mul_assoc]
    rw [add_comm, sub_add_cancel] at he
    rw [he]
    exact hk
  · refine ⟨Subgroup.mem_sup_of_normal_right.mpr
      ⟨x ^ n, hs.2, (x ^ n)⁻¹ * y ^ (n * c), ?_, mul_inv_cancel_left _ _⟩, ?_⟩
    · intro φ
      obtain ⟨t, ht, ht'⟩ := hsync φ
      refine ⟨(n : ℤ) * t, ?_⟩
      simp only [map_mul, map_inv, map_pow]
      have hl := (ht.pow n).inv.mul (ht'.pow (n * c))
      rw [Nat.cast_mul, ← mul_smul, ← mul_smul, mul_assoc, mul_comm (c : ℤ) t, ← mul_assoc,
        add_comm, ← sub_eq_add_neg, mul_smul ((n : ℤ) * t), ← smul_sub] at hl
      exact hl
    · intro φ
      obtain ⟨t, _, ht⟩ := hsync φ
      exact ⟨((n * c : ℕ) : ℤ) * t, by rw [map_pow, map_pow, mul_smul]; exact ht.pow _⟩

private noncomputable def axes : Set (Subgroup F) :=
  {line U, line V, line (V - U), line ((2 : ℤ) • U - V)}

private lemma steps (k : ℕ) : ∃ K ∈ latticeClosure axes, Step K u U (2 ^ k) := by
  have hu : line U ∈ latticeClosure axes := subset_latticeClosure (by simp [axes])
  induction k with
  | zero =>
    refine ⟨line U, hu, by simp, ?_⟩
    rw [pow_zero, pow_one]
    intro φ
    obtain ⟨t, ht, _⟩ := synchronized φ
    exact ⟨t, ht⟩
  | succ k ih =>
    obtain ⟨K, hK, hs⟩ := ih
    -- The projection onto the V-axis preserves the step; the return projection doubles it.
    have h₁ := project 1 (fun i j h ↦ (independent i j h).1) synchronized hs
    rw [mul_one, Nat.cast_one, one_smul] at h₁
    have h₂ := project (x := v) (y := u) (P := V) (Q := U) 2
      (fun i j h ↦ (independent j i h.symm).2) (fun φ ↦ by
        obtain ⟨t, ht, ht'⟩ := synchronized φ
        exact ⟨t, ht', ht⟩) h₁
    rw [pow_succ]
    refine ⟨_, ?_, h₂⟩
    have h : IsSublattice (latticeClosure axes) := isSublattice_latticeClosure
    have hV : line V ∈ latticeClosure axes := subset_latticeClosure (by simp [axes])
    have hd : line (V - U) ∈ latticeClosure axes := subset_latticeClosure (by simp [axes])
    have hK' := h.infClosed (h.supClosed hK hd) hV
    exact h.infClosed (h.supClosed hK' (subset_latticeClosure (by simp [axes]))) hu

private lemma step_dvd {K : Subgroup F} {n m : ℕ} (hs : Step K u U n) (hm : u ^ m ∈ K) :
    n ∣ m := by
  obtain ⟨t, ht⟩ := hs.1 hm (MonoidHom.id F)
  rw [MonoidHom.id_apply, map_pow, ← mul_smul] at ht
  have he := (leading_u.pow m).unique ht
  have hz : (m : ℤ) - t * n = 0 := by
    apply (independent _ 0 ?_).1
    rw [sub_smul, he, sub_self, zero_smul]
  exact Int.natCast_dvd_natCast.mp ⟨t, (sub_eq_zero.mp hz).trans (mul_comm _ _)⟩

/--
Resolved false: the Kourovka Archive answers 6.14 "No, they are not", citing Anokhin (1999); for the
second lattice, some finite set of varieties of groups generates an infinite sublattice. Source: E.
I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka Notebook, 21st
issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 6.14 (A. V. Kuznetsov);
resolution: M. I. Anokhin, Embedding lattices in lattices of varieties of groups, Izv. Math. 63, no.
4 (1999), 649-665, Corollary 1.2 (the lattice of locally finite group varieties is not locally
finite), as stated in the zbMATH review Zbl 0966.20015; Kourovka Archive, Problem 6.14: No, they are
not (Anokhin), https://doi.org/10.1070/IM1999v063n04ABEH000250.
-/
public theorem varietiesLatticeLocallyFinite_refuted : ¬ varietiesLatticeLocallyFinite := by
  intro h
  have hfin := h axes (by simp [axes]) (by
    intro N hN
    simp only [axes, Set.mem_insert_iff, Set.mem_singleton_iff] at hN
    rcases hN with rfl | rfl | rfl | rfl <;> exact line_invariant _)
  choose K hK hs using steps
  have hinj : Function.Injective K := by
    intro i j hij
    apply Nat.pow_right_injective (a := 2) le_rfl
    exact Nat.dvd_antisymm (step_dvd (hs i) (hij.symm ▸ (hs j).2))
      (step_dvd (hs j) (hij ▸ (hs i).2))
  exact (Set.infinite_range_of_injective hinj) (hfin.subset (Set.range_subset_iff.mpr hK))

end MathlibExt.GroupTheory.VarietyLatticeNotLocallyFiniteKourovka6Problem14Wanted
