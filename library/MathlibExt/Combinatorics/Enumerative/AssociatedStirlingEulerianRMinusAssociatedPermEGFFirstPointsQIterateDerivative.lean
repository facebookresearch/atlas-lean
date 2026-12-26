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
import Mathlib.Order.Interval.Finset.Fin

/-!
# Cycle weights with separated initial points

`MetaMathlibExt.rMinusAssociatedPermEGF_firstPoints_q_iterate_derivative` follows by
removing the cycle of the last distinguished point and relabelling the complement
in increasing order.
-/

namespace MetaMathlibExt

@[expose] public section

section Helpers

/-- Cycle-length characterization of `IsRMinusAssociatedCyclePerm`. -/
private theorem isRMinus_iff {r n : ℕ} (σ : Equiv.Perm (Fin n)) :
    IsRMinusAssociatedCyclePerm r n σ ↔
      ∀ i : Fin n, (Finset.univ.filter (σ.SameCycle i)).card ≤ r := by
  have key : ∀ i, σ i ≠ i →
      Finset.univ.filter (σ.SameCycle i) = (σ.cycleOf i).supportFinset := by
    intro i hi
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [Equiv.Perm.mem_supportFinset_cycleOf_iff]
    exact ⟨fun h => ⟨h, Equiv.Perm.mem_supportFinset_iff.mpr hi⟩, fun h => h.1⟩
  have fixed : ∀ i, σ i = i → Finset.univ.filter (σ.SameCycle i) = {i} := by
    intro i hi
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro h
      exact (h.eq_of_left hi).symm
    · rintro rfl
      exact Equiv.Perm.SameCycle.refl σ j
  constructor
  · rintro ⟨h1, h2⟩ i
    by_cases hi : σ i = i
    · rw [fixed i hi, Finset.card_singleton]
      exact h1 i hi
    · rw [key i hi]
      apply h2
      rw [Multiset.mem_toFinset, Equiv.Perm.cycleType_def, Multiset.mem_map]
      exact ⟨σ.cycleOf i, Finset.mem_val.mpr
        (Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr (Equiv.Perm.mem_supportFinset_iff.mpr hi)),
        rfl⟩
  · intro h
    constructor
    · intro i hi
      have hle := h i
      rw [fixed i hi, Finset.card_singleton] at hle
      exact hle
    · intro k hk
      rw [Multiset.mem_toFinset, Equiv.Perm.cycleType_def, Multiset.mem_map] at hk
      obtain ⟨c, hc, rfl⟩ := hk
      have hc' : c ∈ σ.cycleFactorsFinset := Finset.mem_val.mp hc
      obtain ⟨a, ha⟩ := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc').1.nonempty_support
      have hca : c = σ.cycleOf a := Equiv.Perm.cycle_is_cycleOf ha hc'
      have hσa : σ a ≠ a :=
        Equiv.Perm.mem_supportFinset_iff.mp (Equiv.Perm.mem_cycleFactorsFinset_support_le hc' ha)
      simp only [Function.comp_apply]
      rw [hca, ← key a hσa]
      exact h a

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


private abbrev good (r s n : ℕ) (p : Equiv.Perm (Fin n)) :=
  IsRMinusAssociatedCyclePerm r n p ∧ FirstPointsInDistinctCycles s n p

private abbrev circle (r n : ℕ) (p : Equiv.Perm (Fin n)) :=
  (0 < n ∧ ∀ i j, p.SameCycle i j) ∧ n ≤ r

private theorem bounded_iff {r n : ℕ} (p : Equiv.Perm (Fin n)) :
    IsRMinusAssociatedCyclePerm r n p ↔ ∀ i, (orbitFinset p i).card ≤ r := by
  rw [isRMinus_iff]
  have h (i : Fin n) : Finset.univ.filter (p.SameCycle i) = orbitFinset p i := by
    ext j
    simp [mem_orbitFinset]
  simp only [h]

-- Increasing enumeration of a set containing the initial segment preserves that segment.
private theorem initial_segment {N b : ℕ} (t : Finset (Fin N)) (hb : t.card = b)
    (z : Fin N) (ht : ∀ x < z, x ∈ t) (i : Fin b) :
    t.orderEmbOfFin hb i < z ↔ i.val < z.val := by
  let e := t.orderEmbOfFin hb
  have h (x : Fin N) (hx : x < z) : x ∈ Set.range e := by simpa [e] using ht x hx
  constructor
  · intro hi
    have hs : (Finset.Iio i).map e.toEmbedding ⊆ Finset.Iio z := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
      exact Finset.mem_Iio.mpr ((e.strictMono (Finset.mem_Iio.mp hy)).trans hi)
    have hn : e i ∉ (Finset.Iio i).map e.toEmbedding := by simp
    have hc := Finset.card_lt_card (show (Finset.Iio i).map e.toEmbedding ⊂ Finset.Iio z from
      ⟨hs, fun hu => hn (hu (Finset.mem_Iio.mpr hi))⟩)
    simpa using hc
  · intro hi
    by_contra! hz
    have hs : Finset.Iio z ⊆ (Finset.Iio i).map e.toEmbedding := by
      intro x hx
      obtain ⟨y, rfl⟩ := h x (Finset.mem_Iio.mp hx)
      exact Finset.mem_map.mpr ⟨y, Finset.mem_Iio.mpr
        (e.lt_iff_lt.mp ((Finset.mem_Iio.mp hx).trans_le hz)), rfl⟩
    exact hi.not_ge (by simpa using Finset.card_le_card hs)

private theorem splice_good {N a b r : ℕ} (t : Finset (Fin N))
    (ha : t.card = a) (hb : tᶜ.card = b) (z : Fin N) (hz : z ∈ t)
    (ht : ∀ x < z, x ∈ tᶜ) (p : Equiv.Perm (Fin a)) (u : Equiv.Perm (Fin b))
    (hp : ∀ i j, p.SameCycle i j) :
    good r (z.val + 1) N (spliceBlocks t ha hb p u) ↔ a ≤ r ∧ good r z.val b u := by
  let σ := spliceBlocks t ha hb p u
  let e := tᶜ.orderEmbOfFin hb
  have ho : orbitFinset σ z = t := (spliceBlocks_orbit_eq_iff t ha hb p u hz).mpr hp
  have hc (i : Fin b) : (orbitFinset σ (e i)).card = (orbitFinset u i).card := by
    rw [← Finset.card_map (f := e.toEmbedding) (s := orbitFinset u i)]
    exact congrArg Finset.card (spliceBlocks_orbit_right t ha hb p u i).symm
  have he := initial_segment tᶜ hb z ht
  unfold good
  rw [bounded_iff, bounded_iff]
  constructor
  · rintro ⟨h, hs⟩
    refine ⟨by rw [← ha, ← ho]; exact h z, fun i => by rw [← hc]; exact h _, ?_⟩
    intro i j hi hj hij
    exact e.injective (hs (e i) (e j) (Nat.lt_succ_of_lt ((he i).mpr hi))
      (Nat.lt_succ_of_lt ((he j).mpr hj)) ((splice_sameCycle_right t ha hb p u i j).mpr hij))
  · rintro ⟨hr, h, hs⟩
    constructor
    · intro x
      by_cases hx : x ∈ t
      · have hh : orbitFinset σ x = t := (spliceBlocks_orbit_eq_iff t ha hb p u hx).mpr hp
        change (orbitFinset σ x).card ≤ r
        rwa [hh, ha]
      · obtain ⟨i, rfl⟩ : x ∈ Set.range e := by simpa [e] using hx
        exact (hc i).trans_le (h i)
    · intro x y hx hy hxy
      have hz' (w : Fin N) (hw : w.val < z.val + 1) (hwz : σ.SameCycle z w) : w = z := by
        have hm : w ∈ t := ho ▸ mem_orbitFinset.mpr hwz
        exact le_antisymm (Nat.le_of_lt_succ hw)
          (le_of_not_gt fun hl => Finset.mem_compl.mp (ht w hl) hm)
      rcases (show x ≤ z from Nat.le_of_lt_succ hx).eq_or_lt with rfl | hxl
      · exact (hz' y hy hxy).symm
      rcases (show y ≤ z from Nat.le_of_lt_succ hy).eq_or_lt with rfl | hyl
      · exact hz' x hx hxy.symm
      obtain ⟨i, rfl⟩ : x ∈ Set.range e := by simpa [e] using ht x hxl
      obtain ⟨j, rfl⟩ : y ∈ Set.range e := by simpa [e] using ht y hyl
      exact congrArg e (hs i j ((he i).mp hxl) ((he j).mp hyl)
        ((splice_sameCycle_right t ha hb p u i j).mp hxy))

variable {R : Type*} [CommRing R] (x q : R)

private noncomputable def weight {n : ℕ} (σ : Equiv.Perm (Fin n)) : R :=
  x ^ excedanceCount n σ * q ^ cycleQuotientCount σ

private noncomputable def total (r s n : ℕ) : R :=
  ∑ σ ∈ Finset.univ.filter (good r s n), weight x q σ

private noncomputable def cycles (r n : ℕ) : R :=
  ∑ σ ∈ Finset.univ.filter (circle r n), x ^ excedanceCount n σ

private theorem fiber_sum {N a b : ℕ} (r : ℕ) (t : Finset (Fin N))
    (ha : t.card = a) (hb : tᶜ.card = b) (z : Fin N) (hz : z ∈ t)
    (ht : ∀ y < z, y ∈ tᶜ) :
    ∑ σ ∈ (Finset.univ.filter (good r (z.val + 1) N)).filter
        (fun σ => orbitFinset σ z = t), weight x q σ =
      q * cycles x r a * total x q r z.val b := by
  classical
  have hpos : 0 < a := ha ▸ Finset.card_pos.mpr ⟨z, hz⟩
  unfold cycles total
  rw [Finset.mul_sum _ _ q, Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_bij (fun w _ => spliceBlocks t ha hb w.1 w.2) ?_ ?_ ?_ ?_
  · rintro ⟨p, u⟩ hw
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    exact ⟨(splice_good t ha hb z hz ht p u hw.1.1.2).mpr ⟨hw.1.2, hw.2⟩,
      (spliceBlocks_orbit_eq_iff t ha hb p u hz).mpr hw.1.1.2⟩
  · exact fun _ _ _ _ h => spliceBlocks_injective t ha hb h
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    have hpres (y : Fin N) : σ y ∈ t ↔ y ∈ t := by
      rw [← hσ.2, mem_orbitFinset, mem_orbitFinset, Equiv.Perm.sameCycle_apply_right]
    let p := restrictBlock t ha σ hpres
    let u := restrictBlock tᶜ hb σ (fun y => by
      simpa only [Finset.mem_compl] using not_congr (hpres y))
    have he : spliceBlocks t ha hb p u = σ := spliceBlocks_restrictBlock t ha hb σ hpres
    have hp := (spliceBlocks_orbit_eq_iff t ha hb p u hz).mp (by rw [he, hσ.2])
    have hg := (splice_good (r := r) t ha hb z hz ht p u hp).mp (he.symm ▸ hσ.1)
    refine ⟨(p, u), ?_, he⟩
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨⟨⟨hpos, hp⟩, hg.1⟩, hg.2⟩
  · rintro ⟨p, u⟩ hw
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hw
    simp only [weight, spliceBlocks_excedances, cycleQuotientCount_splice,
      cycleQuotientCount_circular p hpos hw.1.1.2, pow_add, pow_one]
    ring

-- Once the size is fixed, the other labels of the marked cycle can be any
-- subset of that size among the undistinguished points.
private theorem total_succ (r s n : ℕ) :
    total x q r (s + 1) (n + s + 1) =
      ∑ j ∈ Finset.range (n + 1), (n.choose j : R) *
        (q * cycles x r (j + 1) * total x q r s (n - j + s)) := by
  classical
  let z : Fin (n + s + 1) := ⟨s, by omega⟩
  let U := Finset.univ.filter (good r (s + 1) (n + s + 1))
  let label (σ : Equiv.Perm (Fin (n + s + 1))) := (orbitFinset σ z).erase z
  have hz (σ : Equiv.Perm (Fin (n + s + 1))) : z ∈ orbitFinset σ z :=
    mem_orbitFinset.mpr (Equiv.Perm.SameCycle.refl _ _)
  have hc : (Finset.Ioi z).card = n := by rw [Fin.card_Ioi]; dsimp [z]; omega
  have hsub (σ) (hσ : σ ∈ U) : label σ ⊆ Finset.Ioi z := by
    intro y hy
    obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hy
    apply Finset.mem_Ioi.mpr
    by_contra! hle
    exact hne (((Finset.mem_filter.mp hσ).2.2 z y (Nat.lt_succ_self s)
      (Nat.lt_succ_of_le hle) (mem_orbitFinset.mp hm)).symm)
  have hsize (σ) (hσ : σ ∈ U) : (label σ).card ∈ Finset.range (n + 1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le ((Finset.card_le_card (hsub σ hσ)).trans_eq hc))
  change ∑ σ ∈ U, weight x q σ = _
  rw [← Finset.sum_fiberwise_of_maps_to hsize]
  apply Finset.sum_congr rfl
  intro j hj
  have hjn := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have hmap (σ) (hσ : σ ∈ U.filter fun p => (label p).card = j) :
      label σ ∈ (Finset.Ioi z).powersetCard j :=
    Finset.mem_powersetCard.mpr ⟨hsub σ (Finset.mem_filter.mp hσ).1,
      (Finset.mem_filter.mp hσ).2⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmap]
  have hcard : ((Finset.Ioi z).powersetCard j).card = n.choose j := by
    rw [Finset.card_powersetCard, hc]
  rw [← hcard, ← nsmul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_congr rfl
  intro t ht
  obtain ⟨hts, htj⟩ := Finset.mem_powersetCard.mp ht
  have hzt : z ∉ t := fun h => lt_irrefl z (Finset.mem_Ioi.mp (hts h))
  have ha : (insert z t).card = j + 1 := by rw [Finset.card_insert_of_notMem hzt, htj]
  have hb : (insert z t)ᶜ.card = n - j + s := by
    rw [Finset.card_compl, Fintype.card_fin, ha]
    omega
  have hpre (y) (hy : y < z) : y ∈ (insert z t)ᶜ := by
    rw [Finset.mem_compl, Finset.mem_insert]
    exact fun h => h.elim hy.ne (fun h' => hy.asymm (Finset.mem_Ioi.mp (hts h')))
  have he : (U.filter fun p => (label p).card = j).filter (fun p => label p = t) =
      U.filter (fun p => orbitFinset p z = insert z t) := by
    ext p
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨hp, _⟩, he⟩
      exact ⟨hp, by rw [← he]; exact (Finset.insert_erase (hz p)).symm⟩
    · rintro ⟨hp, he⟩
      have hl : label p = t := by simp only [label, he, Finset.erase_insert hzt]
      exact ⟨⟨hp, hl ▸ htj⟩, hl⟩
  rw [he]
  exact fiber_sum x q r _ ha hb z (Finset.mem_insert_self _ _) hpre

variable [Algebra ℚ R]

private noncomputable def marked (r s : ℕ) : PowerSeries R :=
  permExcedanceCycleEGF (good r s) x q

private noncomputable def factor (r : ℕ) : PowerSeries R :=
  PowerSeries.derivative (permExcedanceCycleEGF (circle r) x 1)

private theorem coeff_marked (r s n : ℕ) :
    PowerSeries.coeff n ((PowerSeries.derivative (R := R))^[s] (marked x q r s)) =
      (n.factorial : ℚ)⁻¹ • total x q r s (n + s) := by
  suffices ∀ k m : ℕ, PowerSeries.coeff m
      ((PowerSeries.derivative (R := R))^[k] (marked x q r s)) =
        (m.factorial : ℚ)⁻¹ • total x q r s (m + k) from this s n
  intro k
  induction k with
  | zero =>
    intro m
    exact coeff_permExcedanceCycleEGF (good r s) x q m
  | succ k ih =>
    intro m
    rw [Function.iterate_succ_apply', PowerSeries.coeff_derivative, ih,
      factorial_succ_weight, Nat.add_right_comm m 1 k, Nat.add_assoc]

private theorem coeff_factor (r n : ℕ) :
    PowerSeries.coeff n (factor x r) = (n.factorial : ℚ)⁻¹ • cycles x r (n + 1) := by
  rw [factor, PowerSeries.coeff_derivative, coeff_permExcedanceCycleEGF, factorial_succ_weight]
  simp only [one_pow, mul_one, cycles]

private theorem step (r s : ℕ) :
    (PowerSeries.derivative (R := R))^[s + 1] (marked x q r (s + 1)) =
      PowerSeries.C q * (factor x r *
        (PowerSeries.derivative (R := R))^[s] (marked x q r s)) := by
  apply PowerSeries.ext
  intro n
  rw [coeff_marked, ← Nat.add_assoc, total_succ, Finset.smul_sum,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [coeff_factor, coeff_marked, factorial_choose_weight n j
    (Nat.le_of_lt_succ (Finset.mem_range.mp hj))]
  simp only [Algebra.smul_def]
  ring

private theorem unmarked (r s : ℕ) (hs : s ≤ 1) :
    marked x q r s = permExcedanceCycleEGF (IsRMinusAssociatedCyclePerm r) x q := by
  apply PowerSeries.ext
  intro n
  have h (σ : Equiv.Perm (Fin n)) : FirstPointsInDistinctCycles s n σ := by
    intro i j hi hj _
    exact Fin.ext (by omega)
  simp only [marked, coeff_permExcedanceCycleEGF, good, h, and_true]

private theorem unmarked_derivative (r : ℕ) :
    PowerSeries.derivative (permExcedanceCycleEGF (IsRMinusAssociatedCyclePerm r) x q) =
      PowerSeries.C q * (factor x r *
        permExcedanceCycleEGF (IsRMinusAssociatedCyclePerm r) x q) := by
  have h := step x q r 0
  rw [unmarked x q r 1 le_rfl, unmarked x q r 0 (by decide)] at h
  exact h

private theorem unmarked_const (r : ℕ) :
    PowerSeries.constantCoeff (permExcedanceCycleEGF (IsRMinusAssociatedCyclePerm r) x q) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, ← coeff_zero_permExcedanceCycleEGF_true x q]
  have h (σ : Equiv.Perm (Fin 0)) : IsRMinusAssociatedCyclePerm r 0 σ :=
    (bounded_iff σ).mpr fun i => Fin.elim0 i
  simp only [coeff_permExcedanceCycleEGF, h]

private theorem weighted_exp (r : ℕ) (L : PowerSeries R)
    (hL0 : PowerSeries.constantCoeff L = 0)
    (hL : PowerSeries.subst L (PowerSeries.exp R) =
      permExcedanceCycleEGF (IsRMinusAssociatedCyclePerm r) x 1) :
    marked x q r 0 = PowerSeries.subst (PowerSeries.C q * L) (PowerSeries.exp R) := by
  have hu : IsUnit (permExcedanceCycleEGF (IsRMinusAssociatedCyclePerm r) x 1) :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [unmarked_const]; exact isUnit_one)
  have hd : PowerSeries.derivative L = factor x r := by
    apply hu.mul_right_cancel
    have h := congrArg PowerSeries.derivative hL
    rw [PowerSeries.derivative_subst (PowerSeries.HasSubst.of_constantCoeff_zero' hL0),
      PowerSeries.derivative_exp, hL, unmarked_derivative, map_one, one_mul, mul_comm] at h
    exact h
  rw [unmarked x q r 0 (by decide)]
  apply eq_subst_exp_of_derivative
  · simp [hL0]
  · exact unmarked_const x q r
  · rw [unmarked_derivative, Derivation.leibniz, PowerSeries.derivative_C, hd]
    simp [smul_eq_mul, mul_assoc]

private theorem factor_eq (r : ℕ) (hr : 1 ≤ r) :
    factor x r = 1 + ∑ i ∈ Finset.Icc 1 (r - 1),
      PowerSeries.C (((i.factorial : ℚ)⁻¹) •
        (x * ∑ σ : Equiv.Perm (Fin i), x ^ excedanceCount i σ)) * PowerSeries.X ^ i := by
  unfold factor circle
  rw [circularRMinusPermEGF_eq x r hr, map_add, PowerSeries.derivative_X, map_sum]
  simp only [PowerSeries.derivative_C_mul_X_pow, Nat.cast_add, Nat.cast_one,
    factorial_succ_weight, Nat.add_sub_cancel]

end Helpers

/-- **Cycle-weighted derivative formula for permutations with cycle lengths at most $r$ and
separated first points.** Let $R$ be a commutative $\mathbb{Q}$-algebra, $x, q \in R$, and let
$r, s$ be natural numbers with $r \ge 1$. For a permutation $\sigma$ of $\{0, \dots, n-1\}$
write $e(\sigma)$ for its number of excedances (indices $i$ with $\sigma(i) > i$) and $c(\sigma)$
for its number of cycles, fixed points included, and let
$A_j(x) = \sum_{\sigma \in S_j} x^{e(\sigma)}$. Say that the first $s$ points of $\sigma$ are
separated when the points $i < \min(s, n)$ lie in pairwise distinct cycles. Let
$A^{r-}(x,u) = \sum_{n \ge 0} \sum_{\sigma} x^{e(\sigma)} u^n/n! \in R[[u]]$, the inner sum over
the permutations $\sigma$ of $\{0, \dots, n-1\}$ all of whose cycles, fixed points included, have
at most $r$ elements, and let
$F(u) = \sum_{n \ge 0} \sum_{\sigma} x^{e(\sigma)} q^{c(\sigma)} u^n/n!$, the inner sum over the
permutations $\sigma$ of $\{0, \dots, n-1\}$ with all cycles of at most $r$ elements whose first
$s$ points are separated. If $L \in R[[u]]$ has zero constant term and $\exp(L) = A^{r-}(x,u)$,
where $\exp$ of a series with zero constant term is its substitution into the exponential
series, then the $s$-th derivative of $F$ with respect to $u$ is
$$F^{(s)}(u) = q^s \left(1 + x \sum_{i=1}^{r-1} \frac{A_i(x)\, u^i}{i!}\right)^s \exp(qL).$$

The hypothesis $r \ge 1$ is needed: for $r = 0$ and $s = 1$ the left side is $0$ and the right
side is $q$.

Source: Imboa-Navalona Manjaka Rakotoson and Fanja Rakotondrajao, *Associated
Stirling Eulerian Numbers and Their q-Analogues*, Journal of Integer Sequences 28
(2025), Article 25.5.7, Theorem 19 (`jis-2025-25.5.7-thm-19`). -/
public theorem rMinusAssociatedPermEGF_firstPoints_q_iterate_derivative {R : Type*}
    [CommRing R] [Algebra ℚ R] (x q : R) (r s : ℕ) (hr : 1 ≤ r) (L : PowerSeries R)
    (hL0 : PowerSeries.constantCoeff L = 0)
    (hL : PowerSeries.subst L (PowerSeries.exp R) =
      permExcedanceCycleEGF (IsRMinusAssociatedCyclePerm r) x 1) :
    (PowerSeries.derivative (R := R))^[s]
        (permExcedanceCycleEGF
          (fun n σ => IsRMinusAssociatedCyclePerm r n σ ∧ FirstPointsInDistinctCycles s n σ)
          x q) =
      PowerSeries.C (q ^ s) *
        (1 + ∑ i ∈ Finset.Icc 1 (r - 1),
          PowerSeries.C (((i.factorial : ℚ)⁻¹) •
            (x * ∑ σ : Equiv.Perm (Fin i), x ^ excedanceCount i σ)) * PowerSeries.X ^ i) ^ s *
        PowerSeries.subst (PowerSeries.C q * L) (PowerSeries.exp R)
    := by
  rw [← factor_eq x r hr]
  change (PowerSeries.derivative (R := R))^[s] (marked x q r s) = _
  induction s with
  | zero => simp [weighted_exp x q r L hL0 hL]
  | succ s ih =>
    rw [step, ih, pow_succ, pow_succ, map_mul]
    ring

end

end MetaMathlibExt
