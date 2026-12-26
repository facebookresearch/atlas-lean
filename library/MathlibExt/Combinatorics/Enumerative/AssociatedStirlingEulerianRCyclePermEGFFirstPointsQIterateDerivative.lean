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
import Mathlib.GroupTheory.Perm.ViaEmbedding

/-!
# Cycle-weighted derivatives for separated first points

This module proves `rCyclePermEGF_firstPoints_q_iterate_derivative` by removing the
cycle containing the last marked point and counting the choices of its unmarked labels.
-/

namespace MetaMathlibExt

section Helpers

open scoped Finset
open PowerSeries

private theorem eq_of_linear_derivative {R : Type*} [CommRing R] [Algebra ℚ R]
    (a f g : PowerSeries R) (hf : PowerSeries.derivative f = a * f)
    (hg : PowerSeries.derivative g = a * g)
    (h0 : PowerSeries.constantCoeff f = PowerSeries.constantCoeff g) : f = g := by
  classical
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
      have he : PowerSeries.coeff (n + 1) f * (n + 1) =
          PowerSeries.coeff (n + 1) g * (n + 1) := h.trans (hp.trans h'.symm)
      have hu : IsUnit (n + 1 : R) := by
        have hq : IsUnit (n + 1 : ℚ) := isUnit_iff_ne_zero.mpr (by positivity)
        simpa only [map_add, map_natCast, map_one] using hq.map (algebraMap ℚ R)
      exact hu.mul_right_cancel he

private theorem eq_subst_exp_of_derivative {R : Type*} [CommRing R] [Algebra ℚ R]
    (F A : PowerSeries R) (hF : PowerSeries.constantCoeff F = 0)
    (hA : PowerSeries.constantCoeff A = 1)
    (hd : PowerSeries.derivative A = PowerSeries.derivative F * A) :
    A = PowerSeries.subst F (PowerSeries.exp R) := by
  apply eq_of_linear_derivative (PowerSeries.derivative F) A _ hd
  · rw [PowerSeries.derivative_subst (PowerSeries.HasSubst.of_constantCoeff_zero' hF),
      PowerSeries.derivative_exp, mul_comm]
  · rw [hA]
    symm
    exact (PowerSeries.constantCoeff_subst_of_constantCoeff_zero hF
      (PowerSeries.exp R)).trans (by simp)

private theorem factorial_succ_weight {R : Type*} [CommRing R] [Algebra ℚ R]
    (n : ℕ) (a : R) :
    (((n + 1).factorial : ℚ)⁻¹) • a * (n + 1) = ((n.factorial : ℚ)⁻¹) • a := by
  have h := congrArg (PowerSeries.coeff n) (PowerSeries.derivative_exp R)
  simp only [PowerSeries.coeff_derivative, PowerSeries.coeff_exp] at h
  simpa only [Algebra.smul_def, one_div, mul_assoc, mul_left_comm, mul_comm] using
    congrArg (fun c => c * a) h

private theorem factorial_choose_weight {R : Type*} [CommRing R] [Algebra ℚ R]
    (n j : ℕ) (hj : j ≤ n) (a b : R) :
    (((j.factorial : ℚ)⁻¹) • a) * ((((n - j).factorial : ℚ)⁻¹) • b) =
      ((n.factorial : ℚ)⁻¹) • ((n.choose j : R) * a * b) := by
  have hc : (n.choose j : ℚ) * (j.factorial : ℚ) * ((n - j).factorial : ℚ) =
      (n.factorial : ℚ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hj
  have hn : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hjf : (j.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
  have hnj : ((n - j).factorial : ℚ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero (n - j)
  have hq : (j.factorial : ℚ)⁻¹ * ((n - j).factorial : ℚ)⁻¹ =
      (n.factorial : ℚ)⁻¹ * (n.choose j : ℚ) := by
    field_simp
    nlinarith [hc]
  simp only [Algebra.smul_def]
  calc
    _ = algebraMap ℚ R ((j.factorial : ℚ)⁻¹ * ((n - j).factorial : ℚ)⁻¹) * (a * b) := by
      rw [map_mul]
      ring
    _ = _ := by rw [hq, map_mul, map_natCast]; ring

private theorem card_mul_cycleQuotientCount {r n : ℕ} (hr : 2 ≤ r)
    (σ : Equiv.Perm (Fin n)) (hσ : IsRCyclePerm r n σ) :
    cycleQuotientCount σ * r = n := by
  obtain ⟨hfixed, hlength⟩ := (isRCyclePerm_iff σ).mp hσ
  have hmoved (i : Fin n) : σ i ≠ i := fun hi => by
    have := hfixed i hi
    omega
  have hs : σ.supportFinset = Finset.univ :=
    Finset.eq_univ_of_forall fun i => Equiv.Perm.mem_supportFinset_iff.mpr (hmoved i)
  have : IsEmpty (Function.fixedPoints σ) := ⟨fun i => hmoved i.val i.property⟩
  have ht : σ.cycleType = Multiset.replicate σ.cycleType.card r :=
    Multiset.eq_replicate.mpr ⟨rfl, hlength⟩
  have hsum := σ.sum_cycleType
  rw [hs, Finset.card_univ, Fintype.card_fin] at hsum
  rw [cycleQuotientCount_eq, Fintype.card_of_isEmpty, add_zero]
  conv_rhs => rw [← hsum, ht, Multiset.sum_replicate, nsmul_eq_mul, Nat.cast_id]

private abbrev BlockChoice {N : ℕ} (m : Fin N) (k : ℕ) :=
  ↥((Finset.Ioi m).powersetCard k)

private def markedBlock {N k : ℕ} {m : Fin N} (t : BlockChoice m k) : Finset (Fin N) :=
  insert m t.val

private theorem markedBlock_mem {N k : ℕ} {m : Fin N} (t : BlockChoice m k) :
    m ∈ markedBlock t := Finset.mem_insert_self _ _

private theorem markedBlock_le {N k : ℕ} {m : Fin N} (t : BlockChoice m k)
    {i : Fin N} (hi : i ∈ markedBlock t) : m ≤ i := by
  rcases Finset.mem_insert.mp hi with rfl | hi
  · exact le_rfl
  · exact (Finset.mem_Ioi.mp ((Finset.mem_powersetCard.mp t.property).1 hi)).le

private theorem markedBlock_card {N k : ℕ} {m : Fin N} (t : BlockChoice m k) :
    (markedBlock t).card = k + 1 := by
  have hm : m ∉ t.val := fun h => (lt_irrefl m)
    (Finset.mem_Ioi.mp ((Finset.mem_powersetCard.mp t.property).1 h))
  rw [markedBlock, Finset.card_insert_of_notMem hm, (Finset.mem_powersetCard.mp t.property).2]

private theorem markedBlock_compl_card {N k : ℕ} {m : Fin N} (t : BlockChoice m k) :
    (markedBlock t)ᶜ.card = N - (k + 1) := by
  rw [Finset.card_compl, Fintype.card_fin, markedBlock_card]

-- The increasing relabeling of the complement fixes the labels before the marked point.
private theorem compl_rank {N k : ℕ} {m : Fin N} (t : BlockChoice m k)
    (i : Fin (N - (k + 1)))
    (hi : (markedBlock t)ᶜ.orderEmbOfFin (markedBlock_compl_card t) i < m) :
    ((markedBlock t)ᶜ.orderEmbOfFin (markedBlock_compl_card t) i).val = i.val := by
  let e := (markedBlock t)ᶜ.orderEmbOfFin (markedBlock_compl_card t)
  have he : (Finset.Iio i).map e.toEmbedding = Finset.Iio (e i) := by
    ext j
    simp only [Finset.mem_map, Finset.mem_Iio, RelEmbedding.coe_toEmbedding]
    constructor
    · rintro ⟨l, hl, rfl⟩
      exact e.strictMono hl
    · intro hj
      have hj' : j ∉ markedBlock t := fun h => (not_lt_of_ge (markedBlock_le t h))
        (hj.trans hi)
      obtain ⟨l, rfl⟩ : j ∈ Set.range e := by simpa [e] using hj'
      exact ⟨l, e.lt_iff_lt.mp hj, rfl⟩
  simpa only [Finset.card_map, Fin.card_Iio] using (congrArg Finset.card he).symm

private theorem compl_lt_mark_iff {N k : ℕ} {m : Fin N} (t : BlockChoice m k)
    (i : Fin (N - (k + 1))) :
    ((markedBlock t)ᶜ.orderEmbOfFin (markedBlock_compl_card t) i).val < m.val ↔
      i.val < m.val := by
  let e := (markedBlock t)ᶜ.orderEmbOfFin (markedBlock_compl_card t)
  change (e i : ℕ) < m.val ↔ i.val < m.val
  constructor
  · intro h
    rwa [compl_rank t i h] at h
  · intro h
    let j : Fin N := ⟨i.val, h.trans m.isLt⟩
    have hj : j < m := h
    have hj' : j ∉ markedBlock t := fun hm => (not_lt_of_ge (markedBlock_le t hm)) hj
    obtain ⟨l, hl⟩ : j ∈ Set.range e := by simpa [e] using hj'
    have hlm : e l < m := hl.symm ▸ hj
    have hli : l = i := Fin.ext ((compl_rank t l hlm).symm.trans
      (congrArg Fin.val hl))
    subst l
    exact hlm

private abbrev CircularPerm (n : ℕ) :=
  {p : Equiv.Perm (Fin n) // 0 < n ∧ ∀ i j, p.SameCycle i j}

private abbrev SeparatedPerm (r s n : ℕ) :=
  {p : Equiv.Perm (Fin n) // IsRCyclePerm r n p ∧ FirstPointsInDistinctCycles s n p}

private noncomputable def joinMarked {N k : ℕ} {m : Fin N} (t : BlockChoice m k)
    (p : Equiv.Perm (Fin (k + 1))) (q : Equiv.Perm (Fin (N - (k + 1)))) :
    Equiv.Perm (Fin N) :=
  spliceBlocks (markedBlock t) (markedBlock_card t) (markedBlock_compl_card t) p q

private theorem joinMarked_orbit {N k : ℕ} {m : Fin N} (t : BlockChoice m k)
    (p : Equiv.Perm (Fin (k + 1))) (q : Equiv.Perm (Fin (N - (k + 1)))) :
    orbitFinset (joinMarked t p q) m = markedBlock t ↔ ∀ i j, p.SameCycle i j :=
  spliceBlocks_orbit_eq_iff _ _ _ p q (markedBlock_mem t)

private theorem filter_sameCycle_eq_orbit {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    Finset.univ.filter (σ.SameCycle i) = orbitFinset σ i := by
  ext j
  simp [mem_orbitFinset]

private theorem joinMarked_condition {N k : ℕ} {m : Fin N} (t : BlockChoice m k)
    (p : Equiv.Perm (Fin (k + 1))) (q : Equiv.Perm (Fin (N - (k + 1))))
    (hp : ∀ i j, p.SameCycle i j) :
    (IsRCyclePerm (k + 1) N (joinMarked t p q) ∧
      FirstPointsInDistinctCycles (m.val + 1) N (joinMarked t p q)) ↔
    (IsRCyclePerm (k + 1) (N - (k + 1)) q ∧
      FirstPointsInDistinctCycles m.val (N - (k + 1)) q) := by
  classical
  let e := (markedBlock t).orderEmbOfFin (markedBlock_card t)
  let f := (markedBlock t)ᶜ.orderEmbOfFin (markedBlock_compl_card t)
  have hleft (i : Fin (k + 1)) :
      orbitFinset (joinMarked t p q) (e i) = markedBlock t :=
    (spliceBlocks_orbit_eq_iff _ _ _ p q ((markedBlock t).orderEmbOfFin_mem _ i)).mpr hp
  have hright (i : Fin (N - (k + 1))) :
      (orbitFinset q i).map f.toEmbedding = orbitFinset (joinMarked t p q) (f i) :=
    spliceBlocks_orbit_right _ _ _ p q i
  have hsize (i : Fin (N - (k + 1))) :
      (orbitFinset (joinMarked t p q) (f i)).card = (orbitFinset q i).card := by
    rw [← hright, Finset.card_map]
  have hsame (i j : Fin (N - (k + 1))) :
      (joinMarked t p q).SameCycle (f i) (f j) ↔ q.SameCycle i j := by
    rw [← mem_orbitFinset, ← hright, ← mem_orbitFinset, Finset.mem_map]
    change (∃ a, a ∈ orbitFinset q i ∧ f a = f j) ↔ j ∈ orbitFinset q i
    simp only [f.injective.eq_iff, exists_eq_right]
  have horbit := (joinMarked_orbit t p q).mpr hp
  constructor
  · rintro ⟨hsize', hsep⟩
    refine ⟨fun i => ?_, fun i j hi hj hij => ?_⟩
    · rw [filter_sameCycle_eq_orbit, ← hsize i]
      simpa only [filter_sameCycle_eq_orbit] using hsize' (f i)
    · apply f.injective
      exact hsep (f i) (f j) (Nat.lt_succ_of_lt ((compl_lt_mark_iff t i).mpr hi))
        (Nat.lt_succ_of_lt ((compl_lt_mark_iff t j).mpr hj)) ((hsame i j).mpr hij)
  · rintro ⟨hsize', hsep⟩
    refine ⟨fun i => ?_, fun i j hi hj hij => ?_⟩
    · rw [filter_sameCycle_eq_orbit]
      by_cases hm : i ∈ markedBlock t
      · obtain ⟨l, rfl⟩ : i ∈ Set.range e := by simpa [e] using hm
        rw [hleft, markedBlock_card]
      · obtain ⟨l, rfl⟩ : i ∈ Set.range f := by simpa [f] using hm
        rw [hsize]
        simpa only [filter_sameCycle_eq_orbit] using hsize' l
    · have hmarked {a b : Fin N} (ha : a ∈ markedBlock t) (ha' : a.val < m.val + 1)
          (hb : b.val < m.val + 1) (hab : (joinMarked t p q).SameCycle a b) : a = b := by
        have ham : a = m := le_antisymm (Nat.le_of_lt_succ ha') (markedBlock_le t ha)
        subst a
        have hb' := mem_orbitFinset.mpr hab
        rw [horbit] at hb'
        exact le_antisymm (markedBlock_le t hb') (Nat.le_of_lt_succ hb)
      by_cases hm : i ∈ markedBlock t
      · exact hmarked hm hi hj hij
      by_cases hm' : j ∈ markedBlock t
      · exact (hmarked hm' hj hi hij.symm).symm
      obtain ⟨a, rfl⟩ : i ∈ Set.range f := by simpa [f] using hm
      obtain ⟨b, rfl⟩ : j ∈ Set.range f := by simpa [f] using hm'
      have hf (l : Fin (N - (k + 1))) : f l ≠ m := by
        intro h
        have := Finset.mem_compl.mp ((markedBlock t)ᶜ.orderEmbOfFin_mem
          (markedBlock_compl_card t) l)
        exact this (h.symm ▸ markedBlock_mem t)
      have ha : f a < m := lt_of_le_of_ne (Nat.le_of_lt_succ hi) (hf a)
      have hb : f b < m := lt_of_le_of_ne (Nat.le_of_lt_succ hj) (hf b)
      exact congrArg f (hsep a b ((compl_lt_mark_iff t a).mp ha)
        ((compl_lt_mark_iff t b).mp hb) ((hsame a b).mp hij))

private noncomputable def splitAtMark {N k : ℕ} (m : Fin N) :
    BlockChoice m k × (CircularPerm (k + 1) × SeparatedPerm (k + 1) m.val (N - (k + 1))) ≃
      SeparatedPerm (k + 1) (m.val + 1) N := by
  classical
  let join : BlockChoice m k ×
      (CircularPerm (k + 1) × SeparatedPerm (k + 1) m.val (N - (k + 1))) →
      SeparatedPerm (k + 1) (m.val + 1) N :=
    fun ⟨t, p, q⟩ => ⟨joinMarked t p.val q.val,
      (joinMarked_condition t p.val q.val p.property.2).mpr q.property⟩
  refine Equiv.ofBijective join ⟨?_, ?_⟩
  · rintro ⟨t, p, q⟩ ⟨t', p', q'⟩ h
    have he : joinMarked t p.val q.val = joinMarked t' p'.val q'.val := congrArg Subtype.val h
    have ht : markedBlock t = markedBlock t' := by
      rw [← (joinMarked_orbit t p.val q.val).mpr p.property.2, he,
        (joinMarked_orbit t' p'.val q'.val).mpr p'.property.2]
    have ht' : t = t' := by
      apply Subtype.ext
      have hm (u : BlockChoice m k) : m ∉ u.val := fun hm =>
        (lt_irrefl m) (Finset.mem_Ioi.mp ((Finset.mem_powersetCard.mp u.property).1 hm))
      simpa only [markedBlock, Finset.erase_insert (hm t), Finset.erase_insert (hm t')]
        using congrArg (fun b : Finset (Fin N) => b.erase m) ht
    subst t'
    have hpair : (p.val, q.val) = (p'.val, q'.val) :=
      spliceBlocks_injective _ (markedBlock_card t) (markedBlock_compl_card t) he
    exact Prod.ext rfl (Prod.ext (Subtype.ext (congrArg Prod.fst hpair))
      (Subtype.ext (congrArg Prod.snd hpair)))
  · rintro ⟨σ, hσ, hsep⟩
    let b := orbitFinset σ m
    have hm : m ∈ b := mem_orbitFinset.mpr (Equiv.Perm.SameCycle.refl _ _)
    have ht₁ : b.erase m ⊆ Finset.Ioi m := by
      intro i hi
      obtain ⟨him, hi⟩ := Finset.mem_erase.mp hi
      apply Finset.mem_Ioi.mpr
      by_contra! h
      exact him ((hsep m i (Nat.lt_succ_self _) (Nat.lt_succ_of_le h)
        (mem_orbitFinset.mp hi)).symm)
    have ht₂ : (b.erase m).card = k := by
      rw [Finset.card_erase_of_mem hm]
      have hc : b.card = k + 1 := by
        simpa only [b, filter_sameCycle_eq_orbit] using hσ m
      omega
    let t : BlockChoice m k := ⟨b.erase m, Finset.mem_powersetCard.mpr ⟨ht₁, ht₂⟩⟩
    have hb : markedBlock t = b := Finset.insert_erase hm
    have hpres (i : Fin N) : σ i ∈ markedBlock t ↔ i ∈ markedBlock t := by
      rw [hb, mem_orbitFinset, mem_orbitFinset, Equiv.Perm.sameCycle_apply_right]
    let p := restrictBlock (markedBlock t) (markedBlock_card t) σ hpres
    let q := restrictBlock (markedBlock t)ᶜ (markedBlock_compl_card t) σ (fun i =>
      by simpa only [Finset.mem_compl] using not_congr (hpres i))
    have hjoin : joinMarked t p q = σ :=
      spliceBlocks_restrictBlock _ _ _ σ hpres
    have hp : ∀ i j, p.SameCycle i j := (joinMarked_orbit t p q).mp (by rw [hjoin, hb])
    have hq := (joinMarked_condition t p q hp).mp (hjoin.symm ▸ And.intro hσ hsep)
    exact ⟨⟨t, ⟨p, Nat.succ_pos k, hp⟩, ⟨q, hq⟩⟩, Subtype.ext hjoin⟩

private noncomputable def circularWeight {R : Type*} [CommRing R] (x : R) (n : ℕ) : R :=
  ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) =>
    0 < n ∧ ∀ i j, σ.SameCycle i j), x ^ excedanceCount n σ

private noncomputable def separatedWeight {R : Type*} [CommRing R]
    (x q : R) (r s n : ℕ) : R :=
  ∑ σ ∈ Finset.univ.filter (fun σ =>
    IsRCyclePerm r n σ ∧ FirstPointsInDistinctCycles s n σ),
    x ^ excedanceCount n σ * q ^ cycleQuotientCount σ

private theorem separatedWeight_succ {R : Type*} [CommRing R] (x q : R)
    (n s k : ℕ) (hk : 2 ≤ k + 1) :
    separatedWeight x q (k + 1) (s + 1) (n + s + 1) =
      (n.choose k : R) * (q * circularWeight x (k + 1)) *
        separatedWeight x q (k + 1) s ((n + s + 1) - (k + 1)) := by
  classical
  let m : Fin (n + s + 1) := ⟨s, by omega⟩
  let e := splitAtMark (k := k) m
  have hw (a : BlockChoice m k ×
      (CircularPerm (k + 1) × SeparatedPerm (k + 1) s (n + s + 1 - (k + 1)))) :
      x ^ excedanceCount (n + s + 1) (e a).val * q ^ cycleQuotientCount (e a).val =
        q * (x ^ excedanceCount (k + 1) a.2.1.val *
          (x ^ excedanceCount _ a.2.2.val * q ^ cycleQuotientCount a.2.2.val)) := by
    obtain ⟨t, p, π⟩ := a
    change x ^ excedanceCount _ (joinMarked t p.val π.val) *
      q ^ cycleQuotientCount (e (t, p, π)).val = _
    rw [joinMarked, spliceBlocks_excedances, pow_add]
    have h₁ := card_mul_cycleQuotientCount hk _ (e (t, p, π)).property.1
    have h₂ := card_mul_cycleQuotientCount hk _ π.property.1
    have hb : k + 1 ≤ n + s + 1 := by
      simpa [markedBlock_card] using Finset.card_le_univ (markedBlock t)
    have hcount : cycleQuotientCount (e (t, p, π)).val =
        cycleQuotientCount π.val + 1 := by
      apply Nat.eq_of_mul_eq_mul_right (Nat.succ_pos k)
      rw [h₁, Nat.add_mul, h₂, one_mul]
      omega
    rw [hcount, pow_succ]
    ring
  have hc : (∑ p : CircularPerm (k + 1), x ^ excedanceCount (k + 1) p.val) =
      circularWeight x (k + 1) := by
    rw [circularWeight]
    exact (Finset.sum_subtype
      (Finset.univ.filter (fun p : Equiv.Perm (Fin (k + 1)) =>
        0 < k + 1 ∧ ∀ i j, p.SameCycle i j))
      (fun _ => by simp) (fun p => x ^ excedanceCount (k + 1) p)).symm
  have hs (j : ℕ) : (∑ π : SeparatedPerm (k + 1) s j,
      x ^ excedanceCount j π.val * q ^ cycleQuotientCount π.val) =
      separatedWeight x q (k + 1) s j := by
    rw [separatedWeight]
    exact (Finset.sum_subtype
      (Finset.univ.filter (fun p : Equiv.Perm (Fin j) =>
        IsRCyclePerm (k + 1) j p ∧ FirstPointsInDistinctCycles s j p))
      (fun _ => by simp) (fun p => x ^ excedanceCount j p * q ^ cycleQuotientCount p)).symm
  have hcard : Fintype.card (BlockChoice m k) = n.choose k := by
    rw [Fintype.card_coe, Finset.card_powersetCard, Fin.card_Ioi]
    congr 1
    change n + s + 1 - 1 - s = n
    omega
  rw [separatedWeight, Finset.sum_subtype
    (p := fun π => IsRCyclePerm (k + 1) (n + s + 1) π ∧
      FirstPointsInDistinctCycles (s + 1) (n + s + 1) π)
    _ (fun _ => by simp)]
  rw [← e.sum_comp (fun σ => x ^ excedanceCount _ σ.val * q ^ cycleQuotientCount σ.val)]
  simp only [Fintype.sum_prod_type, hw, ← Finset.mul_sum]
  rw [hs, ← Finset.sum_mul, hc]
  simp only [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
  ring

private theorem circularWeight_eq {R : Type*} [CommRing R] [Algebra ℚ R] (x : R)
    (r : ℕ) (hr : 2 ≤ r) :
    circularWeight x r = x * ∑ σ : Equiv.Perm (Fin (r - 1)), x ^ excedanceCount (r - 1) σ := by
  have h := congrArg (PowerSeries.coeff r) (circularRCyclePermEGF_eq x r hr)
  rw [coeff_permExcedanceCycleEGF, PowerSeries.coeff_C_mul_X_pow] at h
  simp only [and_true, one_pow, mul_one, ↓reduceIte] at h
  change ((r.factorial : ℚ)⁻¹) • circularWeight x r = _ at h
  have hfac : (r.factorial : ℚ) ≠ 0 := by positivity
  simpa only [smul_smul, mul_inv_cancel₀ hfac, one_smul] using
    congrArg (fun a : R => (r.factorial : ℚ) • a) h

private noncomputable def separatedEGF {R : Type*} [CommRing R] [Algebra ℚ R]
    (x q : R) (r s : ℕ) : PowerSeries R :=
  permExcedanceCycleEGF
    (fun n σ => IsRCyclePerm r n σ ∧ FirstPointsInDistinctCycles s n σ) x q

private noncomputable def pointedEGF {R : Type*} [CommRing R] [Algebra ℚ R]
    (x q : R) (r s : ℕ) : PowerSeries R :=
  (PowerSeries.derivative (R := R))^[s] (separatedEGF x q r s)

private theorem coeff_pointedEGF {R : Type*} [CommRing R] [Algebra ℚ R]
    (x q : R) (r s n : ℕ) :
    PowerSeries.coeff n (pointedEGF x q r s) =
      ((n.factorial : ℚ)⁻¹) • separatedWeight x q r s (n + s) := by
  have h (f : PowerSeries R) (j n : ℕ)
      (w : ℕ → R) (hw : ∀ n, PowerSeries.coeff n f = ((n.factorial : ℚ)⁻¹) • w n) :
      PowerSeries.coeff n ((PowerSeries.derivative (R := R))^[j] f) =
        ((n.factorial : ℚ)⁻¹) • w (n + j) := by
    induction j generalizing n with
    | zero => simpa using hw n
    | succ j ih =>
      rw [Function.iterate_succ_apply', PowerSeries.coeff_derivative, ih, factorial_succ_weight]
      rw [show n + 1 + j = n + (j + 1) by omega]
  exact h _ s n _ (fun n => coeff_permExcedanceCycleEGF _ x q n)

private noncomputable def cycleKernel {R : Type*} [CommRing R] [Algebra ℚ R]
    (x : R) (k : ℕ) : PowerSeries R :=
  PowerSeries.C (((k.factorial : ℚ)⁻¹) •
    ∑ σ : Equiv.Perm (Fin k), x ^ excedanceCount k σ) * PowerSeries.X ^ k

private theorem pointedEGF_succ {R : Type*} [CommRing R] [Algebra ℚ R]
    (x q : R) (k s : ℕ) (hk : 2 ≤ k + 1) :
    pointedEGF x q (k + 1) (s + 1) =
      PowerSeries.C (q * x) * cycleKernel x k * pointedEGF x q (k + 1) s := by
  have hc := circularWeight_eq x (k + 1) hk
  change circularWeight x (k + 1) =
    x * ∑ σ : Equiv.Perm (Fin k), x ^ excedanceCount k σ at hc
  ext n
  rw [coeff_pointedEGF, show n + (s + 1) = n + s + 1 by omega,
    separatedWeight_succ x q n s k hk, hc]
  simp only [cycleKernel, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
  by_cases h : k ≤ n
  · rw [ite_eq_left h, coeff_pointedEGF, show n + s + 1 - (k + 1) = n - k + s by omega]
    rw [← mul_assoc, factorial_choose_weight n k h]
    simp only [Algebra.smul_def]
    ring
  · rw [ite_eq_right h, Nat.choose_eq_zero_of_lt (by omega)]
    simp

private theorem separatedEGF_eq {R : Type*} [CommRing R] [Algebra ℚ R]
    (x q : R) (r s : ℕ) (hs : s ≤ 1) :
    separatedEGF x q r s = permExcedanceCycleEGF (IsRCyclePerm r) x q := by
  have hsep (n : ℕ) (σ : Equiv.Perm (Fin n)) : FirstPointsInDistinctCycles s n σ := by
    intro i j hi hj _
    exact Fin.ext (by omega)
  ext n
  simp only [separatedEGF, coeff_permExcedanceCycleEGF, hsep, and_true]

private theorem constantCoeff_uniform {R : Type*} [CommRing R] [Algebra ℚ R]
    (x q : R) (r : ℕ) :
    PowerSeries.constantCoeff (permExcedanceCycleEGF (IsRCyclePerm r) x q) = 1 := by
  have h (σ : Equiv.Perm (Fin 0)) : IsRCyclePerm r 0 σ := fun i => Fin.elim0 i
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_permExcedanceCycleEGF]
  simp [h, excedanceCount, cycleQuotientCount_eq]

private theorem derivative_uniform {R : Type*} [CommRing R] [Algebra ℚ R]
    (x q : R) (k : ℕ) (hk : 2 ≤ k + 1) :
    PowerSeries.derivative (permExcedanceCycleEGF (IsRCyclePerm (k + 1)) x q) =
      PowerSeries.C (q * x) * cycleKernel x k *
        permExcedanceCycleEGF (IsRCyclePerm (k + 1)) x q := by
  have h := pointedEGF_succ x q k 0 hk
  simpa only [pointedEGF, Nat.zero_add, Function.iterate_one, Function.iterate_zero,
    id_eq, separatedEGF_eq x q _ 1 le_rfl, separatedEGF_eq x q _ 0 (Nat.zero_le _)] using h

private theorem uniform_eq_exp {R : Type*} [CommRing R] [Algebra ℚ R]
    (x q : R) (k : ℕ) (hk : 2 ≤ k + 1) (L : PowerSeries R)
    (hL0 : PowerSeries.constantCoeff L = 0)
    (hL : PowerSeries.subst L (PowerSeries.exp R) =
      permExcedanceCycleEGF (IsRCyclePerm (k + 1)) x 1) :
    permExcedanceCycleEGF (IsRCyclePerm (k + 1)) x q =
      PowerSeries.subst (PowerSeries.C q * L) (PowerSeries.exp R) := by
  have hunit : IsUnit (permExcedanceCycleEGF (IsRCyclePerm (k + 1)) x 1) :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [constantCoeff_uniform]; exact isUnit_one)
  have hderiv : PowerSeries.derivative L = PowerSeries.C x * cycleKernel x k := by
    apply hunit.mul_right_cancel
    have he := congrArg (fun F : PowerSeries R => PowerSeries.derivative F) hL
    rw [PowerSeries.derivative_subst (PowerSeries.HasSubst.of_constantCoeff_zero' hL0),
      PowerSeries.derivative_exp, hL, derivative_uniform x 1 k hk, one_mul, mul_comm] at he
    exact he
  apply eq_subst_exp_of_derivative
  · rw [map_mul, hL0, mul_zero]
  · exact constantCoeff_uniform x q (k + 1)
  · simp only [derivative_uniform x q k hk, Derivation.leibniz, PowerSeries.derivative_C,
      smul_eq_mul, mul_zero, add_zero, hderiv, map_mul, mul_assoc]

private theorem pointedEGF_eq {R : Type*} [CommRing R] [Algebra ℚ R]
    (x q : R) (r s : ℕ) (hr : 2 ≤ r) (L : PowerSeries R)
    (hL0 : PowerSeries.constantCoeff L = 0)
    (hL : PowerSeries.subst L (PowerSeries.exp R) = permExcedanceCycleEGF (IsRCyclePerm r) x 1) :
    pointedEGF x q r s = PowerSeries.C (q ^ s * x ^ s) * (cycleKernel x (r - 1)) ^ s *
      PowerSeries.subst (PowerSeries.C q * L) (PowerSeries.exp R) := by
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  induction s with
  | zero =>
    simpa only [pointedEGF, Function.iterate_zero, id_eq, separatedEGF_eq x q _ 0 (Nat.zero_le _),
      pow_zero, mul_one, map_one, one_mul] using uniform_eq_exp x q k hr L hL0 hL
  | succ s ih =>
    rw [pointedEGF_succ x q k s hr, ih]
    simp only [pow_succ, map_mul]
    ring

end Helpers

@[expose] public section

/-- **Cycle-weighted derivative formula for $r$-cycle permutations with separated first points.**
Let $R$ be a commutative $\mathbb{Q}$-algebra, $x, q \in R$, and let $r, s$ be natural numbers
with $r \ge 2$. For a permutation $\sigma$ of $\{0, \dots, n-1\}$ write $e(\sigma)$ for its
number of excedances (indices $i$ with $\sigma(i) > i$) and $c(\sigma)$ for its number of cycles,
fixed points included, and let $A_j(x) = \sum_{\sigma \in S_j} x^{e(\sigma)}$. Call $\sigma$ an
$r$-cycle permutation when every cycle of $\sigma$, fixed points included, has exactly $r$
elements, and say that its first $s$ points are separated when the points $i < \min(s, n)$ lie
in pairwise distinct cycles. Let
$A^{(r)}(x,u) = \sum_{n \ge 0} \sum_{\sigma} x^{e(\sigma)} u^n/n! \in R[[u]]$, the inner sum over
the $r$-cycle permutations $\sigma$ of $\{0, \dots, n-1\}$, and let
$F(u) = \sum_{n \ge 0} \sum_{\sigma} x^{e(\sigma)} q^{c(\sigma)} u^n/n!$, the inner sum over the
$r$-cycle permutations $\sigma$ of $\{0, \dots, n-1\}$ whose first $s$ points are separated. If
$L \in R[[u]]$ has zero constant term and $\exp(L) = A^{(r)}(x,u)$, where $\exp$ of a series
with zero constant term is its substitution into the exponential series, then the $s$-th
derivative of $F$ with respect to $u$ is
$$F^{(s)}(u) = q^s x^s \left(\frac{A_{r-1}(x)\, u^{r-1}}{(r-1)!}\right)^s \exp(qL).$$

Source: Imboa-Navalona Manjaka Rakotoson and Fanja Rakotondrajao, *Associated
Stirling Eulerian Numbers and Their q-Analogues*, Journal of Integer Sequences 28
(2025), Article 25.5.7, Theorem 29 (`jis-2025-25.5.7-thm-29`). -/
public theorem rCyclePermEGF_firstPoints_q_iterate_derivative {R : Type*} [CommRing R]
    [Algebra ℚ R] (x q : R) (r s : ℕ) (hr : 2 ≤ r) (L : PowerSeries R)
    (hL0 : PowerSeries.constantCoeff L = 0)
    (hL : PowerSeries.subst L (PowerSeries.exp R) = permExcedanceCycleEGF (IsRCyclePerm r) x 1) :
    (PowerSeries.derivative (R := R))^[s]
        (permExcedanceCycleEGF
          (fun n σ => IsRCyclePerm r n σ ∧ FirstPointsInDistinctCycles s n σ) x q) =
      PowerSeries.C (q ^ s * x ^ s) *
        (PowerSeries.C ((((r - 1).factorial : ℚ)⁻¹) •
          ∑ σ : Equiv.Perm (Fin (r - 1)), x ^ excedanceCount (r - 1) σ) *
          PowerSeries.X ^ (r - 1)) ^ s *
        PowerSeries.subst (PowerSeries.C q * L) (PowerSeries.exp R)
    := by
  classical
  exact pointedEGF_eq x q r s hr L hL0 hL

end

end MetaMathlibExt
