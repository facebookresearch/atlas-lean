/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.Algebra.Module.ZMod
import Mathlib.FieldTheory.Finiteness
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic

/-!
# Prime order automorphisms of finite p-groups

For distinct primes `p` and `r`, an automorphism of order `r` conjugate to each of its
nonidentity powers forces the group to have order at least `p ^ (r - 1)`. We detect
the action on the central elements killed by `p` or descend to a smaller quotient.
In the linear case we sum translates of the Cayley–Hamilton relations.
-/

namespace DistinguishingSet

universe u

open Finset Polynomial

variable {p r : ℕ} [Fact r.Prime] {K : Type*} [Field K]

-- Summing over all dilations about k isolates the kth coefficient.
private lemma constant_coefficients {V : Type*} [AddCommGroup V] [Module K V]
    (b : ZMod r → K) (w : ZMod r → V) (hz : ∑ i, w i = 0)
    (hw : w 0 ≠ 0) (hr : (r : K) ≠ 0)
    (h : ∀ j : ZMod r, j ≠ 0 → ∀ t : ZMod r, ∑ i, b i • w (i * j + t) = 0) :
    ∀ k l : ZMod r, b k = b l := by
  have key (k : ZMod r) : (∑ i, b i) • w 0 = b k • (r • w 0) := by
    calc
      _ = ∑ j : ZMod r, ∑ i, b i • w ((i - k) * j) := by
        symm
        rw [Fintype.sum_eq_single (0 : ZMod r)]
        · simp [sum_smul]
        · intro j hj
          simpa only [sub_eq_add_neg, add_mul, neg_mul] using h j hj (-(k * j))
      _ = _ := by
        rw [sum_comm, Fintype.sum_eq_single k]
        · simp [ZMod.card, smul_comm (b k) r]
        · intro i hi
          have e : ∑ j : ZMod r, w ((i - k) * j) = 0 :=
            (Equiv.sum_comp (Equiv.mulLeft₀ (i - k) (sub_ne_zero.mpr hi)) w).trans hz
          rw [← smul_sum, e, smul_zero]
  intro k l
  apply smul_left_injective K
    (show r • w 0 ≠ 0 by rw [← Nat.cast_smul_eq_nsmul K]; exact smul_ne_zero hr hw)
  exact (key k).symm.trans (key l)

private theorem dimension {V : Type*} [AddCommGroup V] [Module K V] [Module.Finite K V]
    (hr : (r : K) ≠ 0) (A : Module.End K V) (ho : orderOf A = r)
    (hc : ∀ j : ZMod r, j ≠ 0 → IsConj A (A ^ j.val)) :
    r - 1 ≤ Module.finrank K V := by
  have hne := (orderOf_eq_prime_iff.mp ho).2
  by_contra! hsmall
  have red (n : ℕ) : A ^ (n % r) = A ^ n := by simpa only [ho] using pow_mod_orderOf A n
  have h1 : (1 : ZMod r).val = 1 := by
    simpa using ZMod.val_natCast_of_lt (Fact.out : r.Prime).one_lt
  let f (j : ZMod r) := A ^ j.val
  have add (i j : ZMod r) : f (i + j) = f i * f j := by
    unfold f
    rw [ZMod.val_add, ← pow_add, red]
  let b (i : ZMod r) := A.charpoly.coeff i.val
  let w (i : ZMod r) := f (i + 1) - f i
  have hw : w 0 ≠ 0 := by simpa [w, f, h1, sub_eq_zero] using hne
  have hz : ∑ i, w i = 0 := by
    unfold w
    rw [sum_sub_distrib, sub_eq_zero]
    exact Equiv.sum_comp (Equiv.addRight (1 : ZMod r)) f
  have hd : A.charpoly.natDegree < r - 1 := by rwa [LinearMap.charpoly_natDegree]
  have he (j : ZMod r) (hj : j ≠ 0) : ∑ i, b i • f (i * j) = 0 := by
    obtain ⟨e, he⟩ := hc j hj
    have eq : (A ^ j.val).charpoly = A.charpoly := by
      let u := LinearMap.GeneralLinearGroup.toLinearEquiv e
      have hconj : u.conj A = A ^ j.val := by
        change (e.val * A) * e.inv = _
        rw [he.eq, mul_assoc, e.val_inv, mul_one]
      rw [← hconj, u.charpoly_conj]
    have h := (A ^ j.val).aeval_self_charpoly
    rw [eq, aeval_eq_sum_range' (show A.charpoly.natDegree < r by omega)] at h
    refine Eq.trans (sum_bij (fun i _ => i.val) (fun i _ => mem_range.mpr i.val_lt)
      (fun _ _ _ _ e => ZMod.val_injective r e) ?_ ?_) h
    · intro i hi
      exact ⟨i, mem_univ _, ZMod.val_natCast_of_lt (mem_range.mp hi)⟩
    intro i _
    dsimp [b, f]
    rw [ZMod.val_mul, ← pow_mul, Nat.mul_comm i.val j.val, red]
  have tr (j : ZMod r) (hj : j ≠ 0) (t : ZMod r) : ∑ i, b i • w (i * j + t) = 0 := by
    have eq (l : ZMod r) : ∑ i, b i • f (i * j + l) = 0 := by
      simp_rw [add _ l, ← smul_mul_assoc, ← sum_mul, he j hj, zero_mul]
    simp only [w, add_assoc, smul_sub, sum_sub_distrib, eq, sub_zero]
  have hl : 0 < r := (Fact.out : r.Prime).pos
  have h := constant_coefficients b w hz hw hr tr
    (A.charpoly.natDegree : ZMod r) ((r - 1 : ℕ) : ZMod r)
  unfold b at h
  rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega),
    A.charpoly_monic.coeff_natDegree, coeff_eq_zero_of_natDegree_lt hd] at h
  exact one_ne_zero h

private theorem elementary_bound [Fact p.Prime] {Q : Type*} [CommGroup Q] [Finite Q]
    [Module (ZMod p) (Additive Q)]
    (hpr : p.Coprime r)
    (a : MulAut Q) (ha : orderOf a = r)
    (hc : ∀ j : ℕ, 0 < j → j < r → IsConj a (a ^ j)) :
    p ^ (r - 1) ≤ Nat.card Q := by
  have : Module.Finite (ZMod p) (Additive Q) := Module.Finite.of_finite
  let ρ : MulAut Q →* Module.End (ZMod p) (Additive Q) :=
    { toFun := fun f => (MulEquiv.toAdditive f).toAddMonoidHom.toZModLinearMap p
      map_one' := LinearMap.ext fun _ => rfl
      map_mul' := fun _ _ => LinearMap.ext fun _ => rfl }
  have ho : orderOf (ρ a) = r := by
    apply orderOf_eq_prime
    · rw [← map_pow, (orderOf_eq_prime_iff.mp ha).1, map_one]
    · intro h
      apply (orderOf_eq_prime_iff.mp ha).2
      exact DFunLike.ext _ _ fun (x : Q) =>
        congrArg (fun x : Additive Q => x.toMul) (LinearMap.congr_fun h (Additive.ofMul x))
  have hr : (r : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact (Fact.out : p.Prime).coprime_iff_not_dvd.mp hpr
  have hd := dimension hr (ρ a) ho fun j hj => by
    rw [← map_pow]
    exact ρ.map_isConj (hc j.val (Nat.pos_of_ne_zero ((ZMod.val_ne_zero j).mpr hj)) j.val_lt)
  change p ^ (r - 1) ≤ Nat.card (Additive Q)
  rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]
  exact Nat.pow_le_pow_right (Fact.out : p.Prime).pos hd

-- A coprime automorphism fixing a characteristic subgroup pointwise cannot
-- induce the identity on the quotient unless it is itself the identity.
private theorem moves_coset {Q : Type*} [Group Q] (hQ : IsPGroup p Q)
    (hpr : p.Coprime r) (a : MulAut Q) (ha : orderOf a = r)
    (Z : Subgroup Q) [Z.Characteristic] (hfix : MulAut.characteristic Z a = 1) :
    ∃ x : Q, (x : Q ⧸ Z) ≠ (a x : Q ⧸ Z) := by
  by_contra! hall
  apply (orderOf_eq_prime_iff.mp ha).2
  refine DFunLike.ext _ _ fun x => ?_
  let z := x⁻¹ * a x
  have hz : z ∈ Z := QuotientGroup.eq.mp (hall x)
  have hfixed : a z = z :=
    congrArg Subtype.val (DFunLike.congr_fun hfix (⟨z, hz⟩ : Z))
  have step (i : ℕ) : (a ^ i) x = x * z ^ i := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ', MulAut.mul_apply, ih, map_mul, map_pow, hfixed, pow_succ', ← mul_assoc]
      simp [z]
  have hzr : z ^ r = 1 := by
    have h := step r
    rw [(orderOf_eq_prime_iff.mp ha).1, MulAut.one_apply] at h
    exact (mul_left_cancel (h.symm.trans (mul_one x).symm))
  have he : z = 1 := (hQ.powEquiv hpr).injective (hzr.trans (one_pow r).symm)
  exact (inv_mul_eq_one.mp he).symm

private theorem central_layer (p : ℕ) [Fact p.Prime] {Q : Type*} [Group Q] [Finite Q]
    [Nontrivial Q] (hQ : IsPGroup p Q) :
    ∃ Z : Subgroup Q, Z.Characteristic ∧ Nontrivial Z ∧ Z ≤ Subgroup.center Q ∧
      ∀ x : Z, x ^ p = 1 := by
  let Z : Subgroup Q :=
    { carrier := {x | x ∈ Subgroup.center Q ∧ x ^ p = 1}
      one_mem' := ⟨(Subgroup.center Q).one_mem, one_pow _⟩
      mul_mem' := fun {x y} hx hy => by
        have h : Commute x y := Subgroup.mem_center_iff.mp hy.1 x
        exact ⟨(Subgroup.center Q).mul_mem hx.1 hy.1, by rw [h.mul_pow, hx.2, hy.2, one_mul]⟩
      inv_mem' := fun {x} hx =>
        ⟨(Subgroup.center Q).inv_mem hx.1, by rw [inv_pow, hx.2, inv_one]⟩ }
  refine ⟨Z, Subgroup.characteristic_iff_le_comap.mpr ?_, ?_, fun _ hx => hx.1,
    fun x => Subtype.ext x.property.2⟩
  · intro e x hx
    exact ⟨Subgroup.characteristic_iff_le_comap.mp inferInstance e hx.1,
      (map_pow e x p).symm.trans (by rw [hx.2, map_one])⟩
  · have := hQ.center_nontrivial
    have hd := (hQ.to_subgroup (Subgroup.center Q)).card_eq_or_dvd.resolve_left
      (Finite.one_lt_card_iff_nontrivial.mpr this).ne'
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' p hd
    obtain ⟨hpow, hne⟩ := orderOf_eq_prime_iff.mp hx
    have hm : x.val ∈ Z := ⟨x.property, congrArg Subtype.val hpow⟩
    exact ⟨⟨⟨x, hm⟩, 1, fun e => hne (Subtype.ext (congrArg Z.subtype e))⟩⟩

/-- Let `p` and `r` be distinct primes. If a finite `p`-group has an automorphism of order
`r` conjugate in the automorphism group to every power with exponent from `1` to `r - 1`,
then its order is at least `p ^ (r - 1)`. -/
public theorem prime_action_bound [Fact p.Prime] {Q : Type u} [Group Q] [Finite Q]
    (hQ : IsPGroup p Q) (hne : p ≠ r) (a : MulAut Q) (ha : orderOf a = r)
    (hc : ∀ j : ℕ, 0 < j → j < r → IsConj a (a ^ j)) :
    p ^ (r - 1) ≤ Nat.card Q := by
  induction hn : Nat.card Q using Nat.strong_induction_on generalizing Q with
  | ind n ih =>
    subst n
    have hpr := (Nat.coprime_primes (Fact.out : p.Prime) (Fact.out : r.Prime)).mpr hne
    have : Nontrivial Q := by
      by_contra! h
      exact (orderOf_eq_prime_iff.mp ha).2 (DFunLike.ext _ _ fun _ => Subsingleton.elim _ _)
    obtain ⟨Z, hZ, hnt, hle, hexp⟩ := central_layer p hQ
    have pass {H : Type u} [Group H] (f : MulAut Q →* H) (hf : f a ≠ 1) :
        orderOf (f a) = r ∧ ∀ j : ℕ, 0 < j → j < r → IsConj (f a) (f a ^ j) := by
      refine ⟨orderOf_eq_prime ?_ hf, fun j hj hjr => ?_⟩
      · rw [← map_pow, (orderOf_eq_prime_iff.mp ha).1, map_one]
      · rw [← map_pow]
        exact f.map_isConj (hc j hj hjr)
    by_cases h : MulAut.characteristic Z a = 1
    · let φ : MulAut Q →* MulAut (Q ⧸ Z) :=
        { toFun := fun e => QuotientGroup.congr Z Z e (Subgroup.characteristic_iff_map_eq.mp hZ e)
          map_one' := DFunLike.ext _ _ fun x => QuotientGroup.induction_on x fun _ => rfl
          map_mul' := fun _ _ => DFunLike.ext _ _ fun x =>
            QuotientGroup.induction_on x fun _ => rfl }
      obtain ⟨x, hx⟩ := moves_coset hQ hpr a ha Z h
      have hm : φ a ≠ 1 := fun he => hx (DFunLike.congr_fun he (x : Q ⧸ Z)).symm
      obtain ⟨ho, hp⟩ := pass φ hm
      have hlt : Nat.card (Q ⧸ Z) < Nat.card Q := by
        conv_rhs => rw [Z.card_eq_card_quotient_mul_card_subgroup]
        exact lt_mul_of_one_lt_right Nat.card_pos (Finite.one_lt_card_iff_nontrivial.mpr hnt)
      exact (ih _ hlt (hQ.to_quotient Z) (φ a) ho hp rfl).trans hlt.le
    · let : CommGroup Z := { Z.toGroup with
        mul_comm := fun x y => Subtype.ext (Subgroup.mem_center_iff.mp (hle y.property) x) }
      obtain ⟨ho, hp⟩ := pass (MulAut.characteristic Z) h
      let modZ : Module (ZMod p) (Additive Z) := AddCommGroup.zmodModule fun x =>
        congrArg Additive.ofMul (hexp x.toMul)
      exact (elementary_bound (Q := Z) hpr _ ho hp).trans Z.card_le_card_group

end DistinguishingSet
