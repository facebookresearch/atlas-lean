/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.RingTheory.PowerSeries.Substitution
public import MathlibExt.Combinatorics.AssociatedStirlingEulerian
public import MathlibExt.Combinatorics.RCyclePermCount
public import MathlibExt.Combinatorics.FixedPointFreeInvolutionWeights
public import MathlibExt.Combinatorics.UniformCycleLengthSeries
public import MathlibExt.Combinatorics.Enumerative.AssociatedStirlingEulerianCircularEulerianEqEulerian
public import MathlibExt.Combinatorics.Enumerative.AssociatedStirlingEulerianRMinusAssociatedStirlingEulerianSucc
public import MathlibExt.Combinatorics.Enumerative.AssociatedStirlingEulerianCircularRMinusPermEGFEq
public import MathlibExt.Combinatorics.Enumerative.AssociatedStirlingEulerianCircularRCyclePermEGFEq
public import MathlibExt.Combinatorics.Enumerative.AssociatedStirlingEulerianInvolutionExcedanceCycleSum
public import MathlibExt.Combinatorics.Enumerative.AssociatedStirlingEulerianPermEGFCycleCountEq
public import MathlibExt.Combinatorics.Enumerative.AssociatedStirlingEulerianRMinusAssociatedPermEGFEqExp
public import MathlibExt.Combinatorics.Enumerative.AssociatedStirlingEulerianFixedPointFreeInvolutionEGFQEqExp
public import MathlibExt.Combinatorics.Enumerative.AssociatedStirlingEulerianExpEulerianEGFPrimitive
public import MathlibExt.Combinatorics.Enumerative.AssociatedStirlingEulerianFirstPointsExcedanceCycleSumNegSucc
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort

/-!
# Cycle-weighted exponential formula for permutations of uniform cycle length

This module proves `MetaMathlibExt.rCyclePermEGF_q_eq_exp`.
-/

namespace MetaMathlibExt

@[expose] public section

section Helpers

open Equiv Equiv.Perm

private abbrev Circular (r : ℕ) :=
  {σ : Perm (Fin r) // 0 < r ∧ ∀ i j, σ.SameCycle i j}

private abbrev Uniform (r n : ℕ) :=
  {σ : Perm (Fin n) // IsRCyclePerm r n σ}

private def orbit {n : ℕ} (p : Perm (Fin n)) (i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (p.SameCycle i)

private theorem mem_orbit {n : ℕ} {p : Perm (Fin n)} {i j : Fin n} :
    j ∈ orbit p i ↔ p.SameCycle i j := by
  simp [orbit]

private theorem orbit_map {a b : ℕ} (e : Fin a ↪ Fin b)
    (p : Perm (Fin a)) (s : Perm (Fin b)) (h : ∀ i, e (p i) = s (e i)) (i : Fin a) :
    (orbit p i).map e = orbit s (e i) := by
  have hp (k : ℕ) : e ((p ^ k) i) = (s ^ k) (e i) := by
    induction k with
    | zero => simp
    | succ k ih => simp only [pow_succ', mul_apply, h, ih]
  ext j
  simp only [Finset.mem_map, mem_orbit]
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨k, hk⟩ := hy.exists_nat_pow_eq
    exact ⟨(k : ℤ), by rw [zpow_natCast, ← hp, hk]⟩
  · intro hj
    obtain ⟨k, hk⟩ := hj.exists_nat_pow_eq
    exact ⟨(p ^ k) i, ⟨(k : ℤ), by rw [zpow_natCast]⟩, (hp k).trans hk⟩

private def blockEquiv {N r m : ℕ} (S : Finset (Fin N))
    (hr : S.card = r) (hm : Sᶜ.card = m) : Fin r ⊕ Fin m ≃ Fin N :=
  (Equiv.sumCongr (S.orderIsoOfFin hr).toEquiv
    ((Sᶜ.orderIsoOfFin hm).toEquiv.trans
      (Equiv.subtypeEquivRight (fun _ => Finset.mem_compl)))).trans
    (Equiv.sumCompl (· ∈ S))

private theorem blockEquiv_inl {N r m : ℕ} (S : Finset (Fin N))
    (hr : S.card = r) (hm : Sᶜ.card = m) (i : Fin r) :
    blockEquiv S hr hm (Sum.inl i) = S.orderEmbOfFin hr i := rfl

private theorem blockEquiv_inr {N r m : ℕ} (S : Finset (Fin N))
    (hr : S.card = r) (hm : Sᶜ.card = m) (i : Fin m) :
    blockEquiv S hr hm (Sum.inr i) = Sᶜ.orderEmbOfFin hm i := rfl

private def join {N r m : ℕ} (S : Finset (Fin N)) (hr : S.card = r) (hm : Sᶜ.card = m)
    (p : Perm (Fin r)) (q : Perm (Fin m)) : Perm (Fin N) :=
  (blockEquiv S hr hm).permCongr (Equiv.sumCongr p q)

private theorem join_left {N r m : ℕ} {S : Finset (Fin N)} {hr : S.card = r}
    {hm : Sᶜ.card = m} (p : Perm (Fin r)) (q : Perm (Fin m)) (i : Fin r) :
    join S hr hm p q (S.orderEmbOfFin hr i) = S.orderEmbOfFin hr (p i) := by
  simp [join, ← blockEquiv_inl S hr hm]

private theorem join_right {N r m : ℕ} {S : Finset (Fin N)} {hr : S.card = r}
    {hm : Sᶜ.card = m} (p : Perm (Fin r)) (q : Perm (Fin m)) (i : Fin m) :
    join S hr hm p q (Sᶜ.orderEmbOfFin hm i) = Sᶜ.orderEmbOfFin hm (q i) := by
  simp [join, ← blockEquiv_inr S hr hm]

private theorem join_excedances {N r m : ℕ} (S : Finset (Fin N))
    (hr : S.card = r) (hm : Sᶜ.card = m) (p : Perm (Fin r)) (q : Perm (Fin m)) :
    excedanceCount N (join S hr hm p q) = excedanceCount r p + excedanceCount m q := by
  simp only [excedanceCount_eq_sum]
  rw [← (blockEquiv S hr hm).sum_comp, Fintype.sum_sum_type]
  simp only [blockEquiv_inl, blockEquiv_inr, join_left, join_right, OrderEmbedding.lt_iff_lt]

private theorem restrict_apply {N r : ℕ} {S : Finset (Fin N)} (hr : S.card = r)
    (s : Perm (Fin N)) (h : ∀ i, s i ∈ S ↔ i ∈ S) (i : Fin r) :
    S.orderEmbOfFin hr (((S.orderIsoOfFin hr).toEquiv.symm.permCongr (s.subtypePerm h)) i) =
      s (S.orderEmbOfFin hr i) := by
  change ((S.orderIsoOfFin hr).toEquiv
    (((S.orderIsoOfFin hr).toEquiv.symm.permCongr (s.subtypePerm h)) i)).val = _
  rw [Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply]
  rfl

-- Split off the cycle containing the first label and relabel both blocks increasingly.
private noncomputable def blockChoices {n r : ℕ} (S : Finset (Fin (n + 1)))
    (h0 : (0 : Fin (n + 1)) ∈ S) (hS : S.card = r) (hT : Sᶜ.card = n + 1 - r) :
    Circular r × Uniform r (n + 1 - r) ≃
      {s : Uniform r (n + 1) // orbit s.val 0 = S} := by
  classical
  let e := S.orderEmbOfFin hS
  let f := Sᶜ.orderEmbOfFin hT
  have hmem : ∀ i, i ∈ S ↔ i ∈ Set.range e := by simp [e]
  have hcompl : ∀ i, i ∉ S ↔ i ∈ Set.range f := by simp [f]
  have hfull (p : Circular r) (i : Fin r) : (orbit p.val i).map e.toEmbedding = S := by
    ext j
    simpa [orbit, p.property.2] using (hmem j).symm
  refine Equiv.ofBijective (fun pq => ?_) ⟨?_, ?_⟩
  · obtain ⟨p, q⟩ := pq
    let s := join S hS hT p.val q.val
    have hl (i : Fin r) : orbit s (e i) = S :=
      (orbit_map e.toEmbedding p.val s (fun j => (join_left p.val q.val j).symm) i).symm.trans
        (hfull p i)
    have hright (i : Fin (n + 1 - r)) : (orbit s (f i)).card = r := by
      change (orbit s (f.toEmbedding i)).card = r
      rw [← orbit_map f.toEmbedding q.val s (fun j => (join_right p.val q.val j).symm),
        Finset.card_map]
      exact q.property i
    refine ⟨⟨s, fun i => ?_⟩, ?_⟩
    · by_cases hi : i ∈ S
      · obtain ⟨j, rfl⟩ := (hmem i).mp hi
        change (orbit s (e j)).card = r
        rw [hl, hS]
      · obtain ⟨j, rfl⟩ := (hcompl i).mp hi
        exact hright j
    · obtain ⟨j, hj⟩ := (hmem 0).mp h0
      rw [← hj, hl]
  · rintro ⟨p, q⟩ ⟨p', q'⟩ H
    have Hs := congrArg (fun z : {s : Uniform r (n + 1) // orbit s.val 0 = S} =>
      z.val.val) H
    apply Prod.ext
    · apply Subtype.ext
      apply Equiv.ext
      intro i
      apply e.injective
      have h := congrArg (fun s : Perm (Fin (n + 1)) => s (S.orderEmbOfFin hS i)) Hs
      exact (join_left p.val q.val i).symm.trans (h.trans (join_left p'.val q'.val i))
    · apply Subtype.ext
      apply Equiv.ext
      intro i
      apply f.injective
      have h := congrArg (fun s : Perm (Fin (n + 1)) => s (Sᶜ.orderEmbOfFin hT i)) Hs
      exact (join_right p.val q.val i).symm.trans (h.trans (join_right p'.val q'.val i))
  · rintro ⟨⟨s, hs⟩, hsS⟩
    have hinv (i : Fin (n + 1)) : s i ∈ S ↔ i ∈ S := by
      rw [← hsS, mem_orbit, mem_orbit, sameCycle_apply_right]
    have hinv' (i : Fin (n + 1)) : s i ∈ Sᶜ ↔ i ∈ Sᶜ := by
      simpa only [Finset.mem_compl] using not_congr (hinv i)
    let p := (S.orderIsoOfFin hS).toEquiv.symm.permCongr (s.subtypePerm hinv)
    let q := (Sᶜ.orderIsoOfFin hT).toEquiv.symm.permCongr (s.subtypePerm hinv')
    have hp (i : Fin r) : e (p i) = s (e i) := restrict_apply hS s hinv i
    have hq (i : Fin (n + 1 - r)) : f (q i) = s (f i) := restrict_apply hT s hinv' i
    have hpos : 0 < r := hS ▸ Finset.card_pos.mpr ⟨0, h0⟩
    have hpc (i j : Fin r) : p.SameCycle i j := by
      have hi : s.SameCycle 0 (e i) :=
        mem_orbit.mp (hsS ▸ (S.orderEmbOfFin_mem hS i))
      have hj : s.SameCycle 0 (e j) :=
        mem_orbit.mp (hsS ▸ (S.orderEmbOfFin_mem hS j))
      have hj' : e j ∈ (orbit p i).map e.toEmbedding := by
        rw [orbit_map e.toEmbedding p s hp]
        exact mem_orbit.mpr (hi.symm.trans hj)
      obtain ⟨k, hk, hkj⟩ := Finset.mem_map.mp hj'
      have : k = j := e.injective hkj
      exact mem_orbit.mp (this ▸ hk)
    have hqc : IsRCyclePerm r (n + 1 - r) q := by
      intro i
      have hc := congrArg Finset.card (orbit_map f.toEmbedding q s hq i)
      exact (Finset.card_map _).symm.trans (hc.trans (hs (f i)))
    refine ⟨(⟨p, hpos, hpc⟩, ⟨q, hqc⟩), ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    change join S hS hT p q = s
    apply Equiv.ext
    intro i
    by_cases hi : i ∈ S
    · obtain ⟨j, rfl⟩ := (hmem i).mp hi
      exact (join_left p q j).trans (hp j)
    · obtain ⟨j, rfl⟩ := (hcompl i).mp hi
      exact (join_right p q j).trans (hq j)

private theorem cycleCount_mul {r n : ℕ} (hr : 2 ≤ r) (p : Uniform r n) :
    cycleQuotientCount p.val * r = n := by
  obtain ⟨hf, hl⟩ := (isRCyclePerm_iff p.val).mp p.property
  have hs : p.val.supportFinset = Finset.univ := Finset.eq_univ_iff_forall.mpr fun i =>
    mem_supportFinset_iff.mpr fun hi => by have := hf i hi; omega
  have ht : p.val.cycleType = Multiset.replicate p.val.cycleType.card r :=
    Multiset.eq_replicate.mpr ⟨rfl, hl⟩
  have hc := congrArg Multiset.sum ht
  rw [sum_cycleType, hs, Finset.card_univ, Fintype.card_fin, Multiset.sum_replicate,
    nsmul_eq_mul, Nat.cast_id] at hc
  rw [cycleQuotientCount_eq, card_fixedPoints, sum_cycleType, hs, Finset.card_univ,
    Nat.sub_self, add_zero]
  exact hc.symm

private def markedBlocks (n r : ℕ) : Finset (Finset (Fin (n + 1))) :=
  Finset.univ.filter (fun S => 0 ∈ S ∧ S.card = r)

private theorem card_markedBlocks (n r : ℕ) (hr : 0 < r) :
    (markedBlocks n r).card = n.choose (r - 1) := by
  let B := (Finset.univ.erase (0 : Fin (n + 1))).powersetCard (r - 1)
  have hB : markedBlocks n r = B.image (insert 0) := by
    ext S
    simp only [markedBlocks, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨h0, hS⟩
      refine ⟨S.erase 0, Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, Finset.insert_erase h0⟩
      · intro i hi
        exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hi).1, Finset.mem_univ _⟩
      · rw [Finset.card_erase_of_mem h0, hS]
    · rintro ⟨T, hT, rfl⟩
      obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hT
      have h0 : 0 ∉ T := fun h => (Finset.mem_erase.mp (hsub h)).1 rfl
      rw [Finset.card_insert_of_notMem h0, hcard, Nat.sub_add_cancel hr]
      exact ⟨Finset.mem_insert_self _ _, rfl⟩
  have hinj : Set.InjOn (fun T : Finset (Fin (n + 1)) => insert 0 T)
      (↑B : Set (Finset (Fin (n + 1)))) := by
    intro T hT U hU h
    have notMem (V : Finset (Fin (n + 1))) (hV : V ∈ B) : 0 ∉ V :=
      fun hv => (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hV).1 hv)).1 rfl
    simpa only [Finset.erase_insert (notMem T hT), Finset.erase_insert (notMem U hU)]
      using congrArg (fun V : Finset (Fin (n + 1)) => V.erase 0) h
  rw [hB, Finset.card_image_of_injOn hinj]
  simp [B]

section

variable {R : Type*} [CommRing R]

private noncomputable def cycleWeight (x : R) (r : ℕ) : R := by
  classical
  exact ∑ p : Circular r, x ^ excedanceCount r p.val

private noncomputable def uniformWeight (x q : R) (r n : ℕ) : R :=
  ∑ p : Uniform r n, x ^ excedanceCount n p.val * q ^ cycleQuotientCount p.val

private theorem uniformWeight_eq (x q : R) (r n : ℕ) :
    uniformWeight x q r n =
      ∑ p ∈ Finset.univ.filter (IsRCyclePerm r n),
        x ^ excedanceCount n p * q ^ cycleQuotientCount p := by
  classical
  symm
  exact Finset.sum_subtype _ (fun _ => by simp) _

private theorem uniformWeight_succ (x q : R) (r n : ℕ) (hr : 2 ≤ r) :
    uniformWeight x q r (n + 1) =
      (n.choose (r - 1) : R) *
        (q * cycleWeight x r * uniformWeight x q r (n + 1 - r)) := by
  classical
  let label (s : Uniform r (n + 1)) : ↥(markedBlocks n r) :=
    ⟨orbit s.val 0, by
      simp only [markedBlocks, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨mem_orbit.mpr (SameCycle.refl _ _), s.property 0⟩⟩
  let choices (S : ↥(markedBlocks n r)) :
      Circular r × Uniform r (n + 1 - r) ≃ {s // label s = S} := by
    have h := (Finset.mem_filter.mp S.property).2
    have hc : (S.val)ᶜ.card = n + 1 - r := by
      rw [Finset.card_compl, Fintype.card_fin, h.2]
    exact (blockChoices S.val h.1 h.2 hc).trans
      (Equiv.subtypeEquivRight fun s =>
        ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩)
  let w (s : Uniform r (n + 1)) := x ^ excedanceCount (n + 1) s.val *
    q ^ cycleQuotientCount s.val
  have hweight (S : ↥(markedBlocks n r)) (p : Circular r)
      (t : Uniform r (n + 1 - r)) :
      w (choices S (p, t)).val =
        q * (x ^ excedanceCount r p.val *
          (x ^ excedanceCount (n + 1 - r) t.val * q ^ cycleQuotientCount t.val)) := by
    let s := (choices S (p, t)).val
    have hS := (Finset.mem_filter.mp S.property).2.2
    have hle : r ≤ n + 1 := by simpa [hS] using Finset.card_le_univ S.val
    have hc : cycleQuotientCount s.val = cycleQuotientCount t.val + 1 := by
      apply Nat.eq_of_mul_eq_mul_right (by omega : 0 < r)
      rw [Nat.add_mul, one_mul, cycleCount_mul hr s, cycleCount_mul hr t]
      omega
    have hex : excedanceCount (n + 1) s.val =
        excedanceCount r p.val + excedanceCount (n + 1 - r) t.val :=
      join_excedances S.val hS _ _ _
    change x ^ excedanceCount (n + 1) s.val * q ^ cycleQuotientCount s.val = _
    rw [hex, hc, pow_add, pow_succ]
    ac_rfl
  change ∑ s, w s = _
  rw [← (Equiv.sigmaFiberEquiv label).sum_comp w, Fintype.sum_sigma]
  calc
    _ = ∑ S : ↥(markedBlocks n r), q * cycleWeight x r *
          uniformWeight x q r (n + 1 - r) := by
      apply Finset.sum_congr rfl
      intro S _
      change (∑ s : {s // label s = S}, w s.val) = _
      rw [← (choices S).sum_comp (fun s => w s.val), Fintype.sum_prod_type]
      simp only [hweight, cycleWeight, uniformWeight, Finset.mul_sum, Finset.sum_mul, mul_assoc]
      exact Finset.sum_comm
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe,
        card_markedBlocks n r (by omega), nsmul_eq_mul]

variable [Algebra ℚ R]

private theorem cycleWeight_eq (x : R) (r : ℕ) (hr : 2 ≤ r) :
    ((r.factorial : ℚ)⁻¹) • cycleWeight x r =
      ((r.factorial : ℚ)⁻¹) •
        (x * ∑ p : Perm (Fin (r - 1)), x ^ excedanceCount (r - 1) p) := by
  classical
  have h := congrArg (PowerSeries.coeff r) (circularRCyclePermEGF_eq x r hr)
  rw [coeff_permExcedanceCycleEGF, PowerSeries.coeff_C_mul_X_pow] at h
  have hs : cycleWeight x r =
      ∑ p ∈ Finset.univ.filter (fun p : Perm (Fin r) => 0 < r ∧ ∀ i j, p.SameCycle i j),
        x ^ excedanceCount r p := by
    symm
    exact Finset.sum_subtype _ (fun _ => by simp) _
  simpa [hs] using h

private theorem factorial_succ_smul (n : ℕ) (a : R) :
    (((n + 1).factorial : ℚ)⁻¹) • a * (n + 1) = ((n.factorial : ℚ)⁻¹) • a := by
  have h := congrArg (PowerSeries.coeff n) (PowerSeries.derivative_exp R)
  simp only [PowerSeries.coeff_derivative, PowerSeries.coeff_exp] at h
  simpa only [Algebra.smul_def, one_div, mul_assoc, mul_left_comm, mul_comm] using
    congrArg (fun c => c * a) h

private theorem factorial_choose_smul (n j : ℕ) (hj : j ≤ n) (a b : R) :
    ((n.factorial : ℚ)⁻¹) • ((n.choose j : R) * (a * b)) =
      (((j.factorial : ℚ)⁻¹) • a) * ((((n - j).factorial : ℚ)⁻¹) • b) := by
  have hc : (n.choose j : ℚ) * (j.factorial : ℚ) * ((n - j).factorial : ℚ) =
      (n.factorial : ℚ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hj
  have hq : (n.factorial : ℚ)⁻¹ * (n.choose j : ℚ) =
      (j.factorial : ℚ)⁻¹ * ((n - j).factorial : ℚ)⁻¹ := by
    field_simp
    nlinarith [hc]
  rw [smul_mul_smul_comm, ← hq, mul_smul]
  simp [Algebra.smul_def]

private theorem derivative_uniform (x q a : R) (r : ℕ) (hr : 2 ≤ r)
    (ha : a = ((r.factorial : ℚ)⁻¹) • cycleWeight x r) :
    PowerSeries.derivative (permExcedanceCycleEGF (IsRCyclePerm r) x q) =
      PowerSeries.derivative (PowerSeries.C (q * a) * PowerSeries.X ^ r) *
        permExcedanceCycleEGF (IsRCyclePerm r) x q := by
  apply PowerSeries.ext
  intro n
  simp only [PowerSeries.coeff_derivative, PowerSeries.derivative_C_mul_X_pow, mul_assoc,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul', coeff_permExcedanceCycleEGF,
    ← uniformWeight_eq]
  rw [factorial_succ_smul, uniformWeight_succ x q r n hr]
  by_cases hn : r - 1 ≤ n
  · have hh : (q * a) * (r : R) =
        (((r - 1).factorial : ℚ)⁻¹) • (q * cycleWeight x r) := by
      rw [ha, mul_smul_comm]
      obtain ⟨j, rfl⟩ : ∃ j, r = j + 1 := ⟨r - 1, by omega⟩
      simpa only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] using
        factorial_succ_smul j (q * cycleWeight x (j + 1))
    have hsub : n + 1 - r = n - (r - 1) := by omega
    rw [ite_eq_left hn, factorial_choose_smul n (r - 1) hn, hsub]
    simp only [← mul_assoc, hh]
  · rw [ite_eq_right hn, Nat.choose_eq_zero_of_lt (by omega)]
    simp

private theorem eq_of_derivative (a f g : PowerSeries R)
    (hf : PowerSeries.derivative f = a * f) (hg : PowerSeries.derivative g = a * g)
    (h0 : PowerSeries.constantCoeff f = PowerSeries.constantCoeff g) : f = g := by
  apply PowerSeries.ext
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simpa only [PowerSeries.coeff_zero_eq_constantCoeff] using h0
    | succ n =>
      have hp : PowerSeries.coeff n (a * f) = PowerSeries.coeff n (a * g) := by
        rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
        apply Finset.sum_congr rfl
        intro p hp
        have hpn := Finset.mem_antidiagonal.mp hp
        rw [ih p.2 (by omega)]
      have h := congrArg (PowerSeries.coeff n) hf
      have h' := congrArg (PowerSeries.coeff n) hg
      rw [PowerSeries.coeff_derivative] at h h'
      have hu : IsUnit (n + 1 : R) := by
        have hq : IsUnit (n + 1 : ℚ) := isUnit_iff_ne_zero.mpr (by positivity)
        simpa only [map_add, map_natCast, map_one] using hq.map (algebraMap ℚ R)
      exact hu.mul_right_cancel (h.trans (hp.trans h'.symm))

end

end Helpers

/-- **Cycle-weighted exponential formula for $r$-cycle permutations.** Let $R$ be a commutative
$\mathbb{Q}$-algebra, $x, q \in R$, and let $r \ge 2$ be a natural number. For a permutation
$\sigma$ of $\{0, \dots, n-1\}$ write $e(\sigma)$ for its number of excedances (indices $i$ with
$\sigma(i) > i$) and $c(\sigma)$ for its number of cycles, fixed points included, and let
$A_{r-1}(x) = \sum_{\sigma \in S_{r-1}} x^{e(\sigma)}$. Call $\sigma$ an $r$-cycle permutation
when every cycle of $\sigma$, fixed points included, has exactly $r$ elements, and let
$A^{(r)}(q,x,u) = \sum_{n \ge 0} \sum_{\sigma} x^{e(\sigma)} q^{c(\sigma)} u^n/n! \in R[[u]]$,
the inner sum over the $r$-cycle permutations $\sigma$ of $\{0, \dots, n-1\}$. Then
$$A^{(r)}(q,x,u) = \exp\left(\frac{q\, x\, A_{r-1}(x)\, u^r}{r!}\right),$$
where $\exp$ of a series with zero constant term is its substitution into the exponential series.

Source: Imboa-Navalona Manjaka Rakotoson and Fanja Rakotondrajao, *Associated
Stirling Eulerian Numbers and Their q-Analogues*, Journal of Integer Sequences 28
(2025), Article 25.5.7, Theorem 23 (`jis-2025-25.5.7-thm-23`). -/
public theorem rCyclePermEGF_q_eq_exp {R : Type*} [CommRing R] [Algebra ℚ R]
    (x q : R) (r : ℕ) (hr : 2 ≤ r) :
    permExcedanceCycleEGF (IsRCyclePerm r) x q =
      PowerSeries.subst
        (PowerSeries.C q * (PowerSeries.C (((r.factorial : ℚ)⁻¹) •
          (x * ∑ σ : Equiv.Perm (Fin (r - 1)), x ^ excedanceCount (r - 1) σ)) *
          PowerSeries.X ^ r))
        (PowerSeries.exp R)
    := by
  classical
  let a := ((r.factorial : ℚ)⁻¹) •
    (x * ∑ σ : Equiv.Perm (Fin (r - 1)), x ^ excedanceCount (r - 1) σ)
  let F : PowerSeries R := PowerSeries.C (q * a) * PowerSeries.X ^ r
  have hF : PowerSeries.constantCoeff F = 0 := by
    simp [F, show r ≠ 0 by omega]
  rw [← mul_assoc, ← map_mul]
  change _ = PowerSeries.subst F (PowerSeries.exp R)
  apply eq_of_derivative (PowerSeries.derivative F)
  · exact derivative_uniform x q a r hr (cycleWeight_eq x r hr).symm
  · rw [PowerSeries.derivative_subst (PowerSeries.HasSubst.of_constantCoeff_zero' hF),
      PowerSeries.derivative_exp, mul_comm]
  · have hExp : PowerSeries.constantCoeff (PowerSeries.subst F (PowerSeries.exp R)) =
        PowerSeries.constantCoeff (PowerSeries.exp R) :=
      PowerSeries.constantCoeff_subst_of_constantCoeff_zero hF (PowerSeries.exp R)
    rw [hExp, ← PowerSeries.coeff_zero_eq_constantCoeff]
    have he (s : Equiv.Perm (Fin 0)) : IsRCyclePerm r 0 s :=
      fun i => Fin.elim0 i
    simpa [coeff_permExcedanceCycleEGF, he] using (coeff_zero_permExcedanceCycleEGF_true x q)

end

end MetaMathlibExt
