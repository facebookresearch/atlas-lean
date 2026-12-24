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
import Mathlib.RingTheory.PowerSeries.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Excedances with distinguished points and a prescribed cycle count

`MetaMathlibExt.fixedPointsPermEGF_cycleCount_iterate_derivative` separates the cycles
containing distinguished points from the remaining cycles, which cannot be singletons.
-/

namespace MetaMathlibExt

@[expose] public section

section Helpers

-- The ordered block decomposition follows the proof of `permEGF_cycleCount_eq`.
private theorem logOf_subst_exp {R : Type*} [CommRing R] [Algebra ℚ R]
    (L : PowerSeries R) (hL0 : PowerSeries.constantCoeff L = 0) :
    PowerSeries.logOf (PowerSeries.subst L (PowerSeries.exp R)) = L := by
  have hsubst : PowerSeries.HasSubst L :=
    PowerSeries.HasSubst.of_constantCoeff_zero' hL0
  rw [PowerSeries.logOf_eq]
  have hsub : PowerSeries.subst L (PowerSeries.exp R) - 1 =
      PowerSeries.subst L (PowerSeries.exp R - 1) := by
    rw [PowerSeries.subst_sub hsubst]
    simp [← PowerSeries.coe_substAlgHom hsubst]
  rw [hsub, ← PowerSeries.subst_comp_subst_apply
    (PowerSeries.HasSubst.exp_sub_one (A := R)) hsubst]
  rw [PowerSeries.subst_log_exp_sub_one R, PowerSeries.subst_X hsubst]

private abbrev good (s k n : ℕ) (σ : Equiv.Perm (Fin n)) :=
  ((∀ i : Fin n, σ i = i → (i : ℕ) < s) ∧ FirstPointsInDistinctCycles s n σ) ∧
    cycleQuotientCount σ = k

-- Removing point s leaves s distinguished points. When d = s = 0, the point
-- being removed is ordinary and its cycle must have at least two elements.
private abbrev circ (s d n : ℕ) (σ : Equiv.Perm (Fin n)) :=
  (0 < n ∧ ∀ i j, σ.SameCycle i j) ∧ (s < d ∨ 1 < n)

private abbrev pivot (n s : ℕ) : Fin (n + s + 1) := ⟨s, by omega⟩

private abbrev Choice (n s j : ℕ) := ↥((Finset.Ioi (pivot n s)).powersetCard j)

private abbrev block {n s j : ℕ} (t : Choice n s j) := insert (pivot n s) t.val

private theorem above {n s j : ℕ} (t : Choice n s j) {i} (hi : i ∈ t.val) :
    s < i.val :=
  show pivot n s < i from Finset.mem_Ioi.mp ((Finset.mem_powersetCard.mp t.property).1 hi)

private theorem blockCard {n s j : ℕ} (t : Choice n s j) :
    (block t).card = j + 1 := by
  rw [block, Finset.card_insert_of_notMem (fun h => lt_irrefl s (above t h)),
    (Finset.mem_powersetCard.mp t.property).2]

private theorem restCard {n s j : ℕ} (t : Choice n s j) :
    (block t)ᶜ.card = n - j + s := by
  have h := Finset.card_le_card (Finset.mem_powersetCard.mp t.property).1
  rw [(Finset.mem_powersetCard.mp t.property).2, Fin.card_Ioi] at h
  rw [Finset.card_compl, Fintype.card_fin, blockCard]
  dsimp [pivot] at h
  omega

private theorem prefix_mem {n s j : ℕ} (t : Choice n s j) (i : Fin (n + s + 1))
    (hi : i.val < s) : i ∈ (block t)ᶜ := by
  apply Finset.mem_compl.mpr
  intro h
  rcases Finset.mem_insert.mp h with rfl | h
  · exact lt_irrefl s hi
  · exact (above t h).not_ge hi.le

-- The complement contains the entire initial segment below s.
private theorem prefix_iff {n s j : ℕ} (t : Choice n s j) (i : Fin (n - j + s)) :
    ((block t)ᶜ.orderEmbOfFin (restCard t) i).val < s ↔ i.val < s := by
  let e := (block t)ᶜ.orderEmbOfFin (restCard t)
  have hcard : ((Finset.Iio i).map e.toEmbedding).card = i.val := by
    rw [Finset.card_map, Fin.card_Iio]
  constructor
  · intro h
    have hsub : (Finset.Iio i).map e.toEmbedding ⊆ Finset.Iio (e i) := by
      intro a ha
      obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp ha
      exact Finset.mem_Iio.mpr (e.strictMono (Finset.mem_Iio.mp hu))
    have H := Finset.card_le_card hsub
    rw [hcard, Fin.card_Iio] at H
    exact lt_of_le_of_lt H h
  · intro hi
    change (e i).val < s
    by_contra! h
    have hsub : Finset.Iio (pivot n s) ⊆ (Finset.Iio i).map e.toEmbedding := by
      intro a ha
      have ha' : a.val < s := show a < pivot n s from Finset.mem_Iio.mp ha
      obtain ⟨u, rfl⟩ : a ∈ Set.range e := by
        simpa only [e, Finset.range_orderEmbOfFin, Finset.mem_coe] using prefix_mem t a ha'
      exact Finset.mem_map.mpr ⟨u, Finset.mem_Iio.mpr (e.lt_iff_lt.mp
        (show (e u).val < (e i).val from ha'.trans_le h)), rfl⟩
    have H := Finset.card_le_card hsub
    rw [hcard, Fin.card_Iio] at H
    exact hi.not_ge H

private theorem fixed_orbit {N : ℕ} (σ : Equiv.Perm (Fin N)) {i a : Fin N}
    (hi : σ i = i) (h : σ.SameCycle i a) : i = a := by
  obtain ⟨m, rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ', Equiv.Perm.mul_apply, ← ih, hi]

private noncomputable abbrev joinBlock {n s j : ℕ} (t : Choice n s j)
    (p : Equiv.Perm (Fin (j + 1))) (q : Equiv.Perm (Fin (n - j + s))) :=
  spliceBlocks (block t) (blockCard t) (restCard t) p q

private theorem join_iff {n s j d k : ℕ} (hd : d = s + 1 ∨ (s = 0 ∧ d = 0))
    (t : Choice n s j) (p : Equiv.Perm (Fin (j + 1))) (q : Equiv.Perm (Fin (n - j + s)))
    (hp : ∀ i j, p.SameCycle i j) :
    good d (k + 1) _ (joinBlock t p q) ↔ circ s d _ p ∧ good s k _ q := by
  let σ := joinBlock t p q
  let e := (block t)ᶜ.orderEmbOfFin (restCard t)
  have horb : orbitFinset σ (pivot n s) = block t :=
    (spliceBlocks_orbit_eq_iff _ _ _ p q (Finset.mem_insert_self _ _)).mpr hp
  have hcount : cycleQuotientCount σ = 1 + cycleQuotientCount q := by
    unfold σ joinBlock
    rw [cycleQuotientCount_splice, cycleQuotientCount_circular p
      (Nat.succ_pos _) hp]
  have hrel (u v) : σ.SameCycle (e u) (e v) ↔ q.SameCycle u v :=
    splice_sameCycle_right _ _ _ _ _ _ _
  have hfix (u) : σ (e u) = e u ↔ q u = u := by
    constructor
    · intro hu
      have h := (hrel u (q u)).mpr ((Equiv.Perm.SameCycle.refl q u).apply_right)
      exact (e.injective (h.eq_of_left hu)).symm
    · intro hu
      have hm : σ (e u) ∈ orbitFinset σ (e u) :=
        mem_orbitFinset.mpr ((Equiv.Perm.SameCycle.refl σ (e u)).apply_right)
      have hor : (orbitFinset q u).map e.toEmbedding = orbitFinset σ (e u) :=
        spliceBlocks_orbit_right _ _ _ _ _ _
      rw [← hor] at hm
      obtain ⟨v, hv, he⟩ := Finset.mem_map.mp hm
      exact he.symm.trans (congrArg (fun j => e j) ((mem_orbitFinset.mp hv).eq_of_left hu).symm)
  have hsmall (u) : (e u).val < d ↔ u.val < s := by
    have hne : e u ≠ pivot n s := fun h =>
      Finset.mem_compl.mp (Finset.orderEmbOfFin_mem _ (restCard t) u)
        (Finset.mem_insert.mpr (Or.inl h))
    have : (e u).val ≠ s := fun h => hne (Fin.ext h)
    rw [← prefix_iff t u]
    change (e u).val < d ↔ (e u).val < s
    omega
  constructor
  · rintro ⟨⟨hf, hr⟩, hc⟩
    change cycleQuotientCount σ = _ at hc
    refine ⟨⟨⟨Nat.succ_pos _, hp⟩, ?_⟩, ⟨⟨fun u hu => (hsmall u).mp
      (hf _ ((hfix u).mpr hu)), fun u v hu hv h => e.injective (hr _ _
        ((hsmall u).mpr hu) ((hsmall v).mpr hv) ((hrel u v).mpr h))⟩, by omega⟩⟩
    by_cases hj : j = 0
    · have ht := Finset.card_eq_zero.mp ((Finset.mem_powersetCard.mp t.property).2.trans hj)
      have hm : σ (pivot n s) ∈ orbitFinset σ (pivot n s) :=
        mem_orbitFinset.mpr (by rw [Equiv.Perm.sameCycle_apply_right])
      rw [horb, block, ht, Finset.insert_empty, Finset.mem_singleton] at hm
      exact Or.inl (hf _ hm)
    · omega
  · rintro ⟨⟨_, hj⟩, ⟨⟨hf, hr⟩, hc⟩⟩
    refine ⟨⟨?_, ?_⟩, show cycleQuotientCount σ = _ by omega⟩
    · intro i hi
      by_cases hm : i ∈ block t
      · rw [← horb, mem_orbitFinset] at hm
        have he := fixed_orbit σ hi hm.symm
        subst i
        have ht : t.val = ∅ := by
          apply Finset.eq_empty_of_forall_notMem
          intro a ha
          have ha' : a ∈ orbitFinset σ (pivot n s) := by
            rw [horb]; exact Finset.mem_insert_of_mem ha
          have h := fixed_orbit σ hi (mem_orbitFinset.mp ha')
          exact (above t ha).ne (congrArg Fin.val h)
        have h := (Finset.mem_powersetCard.mp t.property).2
        rw [ht, Finset.card_empty] at h
        change s < d
        omega
      · obtain ⟨u, rfl⟩ : i ∈ Set.range e := by simpa [e, and_comm] using hm
        exact (hsmall u).mpr (hf u ((hfix u).mp hi))
    · intro i l hi hl hil
      have hmem (a : Fin (n + s + 1)) (ha : a.val < d) (hm : a ∈ block t) :
          a = pivot n s := by
        rcases Finset.mem_insert.mp hm with h | h
        · exact h
        · have := above t h
          omega
      by_cases hm : i ∈ block t
      · have he := hmem i hi hm
        rw [← horb, mem_orbitFinset] at hm
        exact he.trans (hmem l hl (by rw [← horb, mem_orbitFinset]; exact hm.trans hil)).symm
      have hn : l ∉ block t := by
        rw [← horb, mem_orbitFinset] at hm ⊢
        exact fun h => hm (h.trans hil.symm)
      obtain ⟨u, rfl⟩ : i ∈ Set.range e := by simpa [e, and_comm] using hm
      obtain ⟨v, rfl⟩ : l ∈ Set.range e := by simpa [e, and_comm] using hn
      exact congrArg e (hr u v ((hsmall u).mp hi) ((hsmall v).mp hl) ((hrel u v).mp hil))

private abbrev Cases (n s d k : ℕ) :=
  Σ j : ↥(Finset.range (n + 1)), Choice n s j.val ×
    ({p // circ s d (j.val + 1) p} × {q // good s k (n - j.val + s) q})

private noncomputable def glue {n s d k : ℕ} (c : Cases n s d k) :=
  joinBlock c.2.1 c.2.2.1.val c.2.2.2.val

private theorem glue_injective (n s d k : ℕ) :
    Function.Injective (glue (n := n) (s := s) (d := d) (k := k)) := by
  rintro ⟨j, t, p, q⟩ ⟨j', t', p', q'⟩ h
  change joinBlock t p.val q.val = joinBlock t' p'.val q'.val at h
  have ho : block t = block t' := by
    rw [← (spliceBlocks_orbit_eq_iff _ (blockCard t) (restCard t) p.val q.val
      (Finset.mem_insert_self _ _)).mpr p.property.1.2]
    change orbitFinset (joinBlock t p.val q.val) (pivot n s) = _
    rw [h]
    exact (spliceBlocks_orbit_eq_iff _ _ _ _ _ (Finset.mem_insert_self _ _)).mpr
      p'.property.1.2
  have ht : t.val = t'.val := by
    have he (l) (u : Choice n s l) : (block u).erase (pivot n s) = u.val :=
      Finset.erase_insert (fun h => lt_irrefl s (above u h))
    rw [← he _ t, ho, he]
  have hj : j = j' := Subtype.ext
    ((Finset.mem_powersetCard.mp t.property).2.symm.trans
      ((congrArg Finset.card ht).trans (Finset.mem_powersetCard.mp t'.property).2))
  subst j'
  have ht' : t = t' := Subtype.ext ht
  subst t'
  have he : (p.val, q.val) = (p'.val, q'.val) :=
    spliceBlocks_injective _ (blockCard t) (restCard t) h
  have hp : p = p' := Subtype.ext (congrArg Prod.fst he)
  have hq : q = q' := Subtype.ext (congrArg Prod.snd he)
  subst p' q'
  rfl

private theorem glue_bijective (n s d k : ℕ) (hd : d = s + 1 ∨ (s = 0 ∧ d = 0)) :
    Function.Bijective (fun c : Cases n s d k =>
      (⟨glue c, (join_iff hd c.2.1 _ _ c.2.2.1.property.1.2).mpr
        ⟨c.2.2.1.property, c.2.2.2.property⟩⟩ : {σ // good d (k + 1) (n + s + 1) σ})) := by
  refine ⟨fun _ _ h => glue_injective n s d k (congrArg Subtype.val h), ?_⟩
  rintro ⟨σ, hσ⟩
  let a := pivot n s
  let u := (orbitFinset σ a).erase a
  have hu : u ⊆ Finset.Ioi a := by
    intro i hi
    obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hi
    apply Finset.mem_Ioi.mpr
    by_contra! h
    apply hne
    have hlt : i.val < s := show i < a from lt_of_le_of_ne h hne
    exact hσ.1.2 i a (by omega) (show s < d by omega) (mem_orbitFinset.mp hm).symm
  have hn : (Finset.Ioi a).card = n := by
    rw [Fin.card_Ioi]; dsimp [a, pivot]; omega
  let j : ↥(Finset.range (n + 1)) :=
    ⟨u.card, Finset.mem_range.mpr (Nat.lt_succ_of_le ((Finset.card_le_card hu).trans_eq hn))⟩
  let t : Choice n s j.val := ⟨u, Finset.mem_powersetCard.mpr ⟨hu, rfl⟩⟩
  have hs : block t = orbitFinset σ a :=
    Finset.insert_erase (mem_orbitFinset.mpr (.refl _ _))
  have hpres (i) : σ i ∈ block t ↔ i ∈ block t := by
    rw [hs, mem_orbitFinset, mem_orbitFinset, Equiv.Perm.sameCycle_apply_right]
  let p := restrictBlock _ (blockCard t) σ hpres
  let q := restrictBlock _ (restCard t) σ (fun i =>
    by simpa only [Finset.mem_compl] using not_congr (hpres i))
  have he : joinBlock t p q = σ := spliceBlocks_restrictBlock _ _ _ σ hpres
  have hp : ∀ i j, p.SameCycle i j := by
    apply (spliceBlocks_orbit_eq_iff _ (blockCard t) (restCard t) p q
      (Finset.mem_insert_self _ _)).mp
    change orbitFinset (joinBlock t p q) a = _
    rw [he, hs]
  have H := (join_iff (k := k) hd t p q hp).mp (by rw [he]; exact hσ)
  exact ⟨⟨j, t, ⟨p, H.1⟩, ⟨q, H.2⟩⟩, Subtype.ext he⟩

variable {R : Type*} [CommRing R]

private noncomputable def weight (x : R) {m : ℕ} (P : Equiv.Perm (Fin m) → Prop)
    [DecidablePred P] : R :=
  ∑ σ : {σ // P σ}, x ^ excedanceCount m σ.val

private theorem pointing (x : R) (n s d k : ℕ) (hd : d = s + 1 ∨ (s = 0 ∧ d = 0)) :
    weight x (good d (k + 1) (n + s + 1)) =
      ∑ j ∈ Finset.range (n + 1), (n.choose j : R) *
        (weight x (circ s d (j + 1)) * weight x (good s k (n - j + s))) := by
  let E := Equiv.ofBijective _ (glue_bijective n s d k hd)
  rw [← Finset.sum_coe_sort (Finset.range (n + 1)) (fun j => (n.choose j : R) *
    (weight x (circ s d (j + 1)) * weight x (good s k (n - j + s))))]
  unfold weight
  rw [← E.sum_comp, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_prod_type]
  have hcard : Fintype.card (Choice n s j.val) = n.choose j.val := by
    rw [Fintype.card_coe, Finset.card_powersetCard, Fin.card_Ioi]
    congr 1
    dsimp [pivot]
    omega
  rw [← hcard, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Fintype.sum_prod_type, Fintype.sum_mul_sum]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  -- The weight is multiplicative because both blocks use increasing labels.
  change x ^ excedanceCount _ (joinBlock t p.val q.val) = _
  rw [joinBlock, spliceBlocks_excedances, pow_add]

variable [Algebra ℚ R]

private theorem coeff_shift (x : R) (P : ∀ m, Equiv.Perm (Fin m) → Prop)
    [∀ m, DecidablePred (P m)] (s n : ℕ) :
    PowerSeries.coeff n ((PowerSeries.derivative (R := R))^[s]
      (permExcedanceCycleEGF P x 1)) =
      ((n.factorial : ℚ)⁻¹) • weight x (P (n + s)) := by
  induction s generalizing n with
  | zero =>
    rw [Function.iterate_zero_apply, coeff_permExcedanceCycleEGF]
    simp only [one_pow, mul_one, Nat.add_zero, weight]
    rw [Finset.sum_subtype (Finset.univ.filter (P n)) (p := P n) (fun _ => by simp)
      (fun σ => x ^ excedanceCount n σ)]
  | succ s ih =>
    rw [Function.iterate_succ_apply', PowerSeries.coeff_derivative, ih,
      show n + 1 + s = n + (s + 1) by omega, Algebra.smul_def, Algebra.smul_def]
    have he : ((n + 1).factorial : ℚ)⁻¹ * ((n : ℚ) + 1) = (n.factorial : ℚ)⁻¹ := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, mul_inv_rev, mul_assoc,
        inv_mul_cancel₀ (by positivity), mul_one]
    rw [← he, map_mul, map_add, map_natCast, map_one]
    ring

-- Differentiation removes the factorials for distinguished labels. The binomial
-- choice of the other labels in the marked cycle then gives a Cauchy product.
private theorem split_series (x : R) (s d k : ℕ) (hd : d = s + 1 ∨ (s = 0 ∧ d = 0)) :
    (PowerSeries.derivative (R := R))^[s + 1] (permExcedanceCycleEGF (good d (k + 1)) x 1) =
      PowerSeries.derivative (permExcedanceCycleEGF (circ s d) x 1) *
        (PowerSeries.derivative (R := R))^[s] (permExcedanceCycleEGF (good s k) x 1) := by
  ext n
  rw [coeff_shift, ← Nat.add_assoc, pointing x n s d k hd, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b => PowerSeries.coeff a (PowerSeries.derivative
        (permExcedanceCycleEGF (circ s d) x 1)) * PowerSeries.coeff b
          ((PowerSeries.derivative (R := R))^[s] (permExcedanceCycleEGF (good s k) x 1))) n,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [show PowerSeries.coeff j (PowerSeries.derivative
    (permExcedanceCycleEGF (circ s d) x 1)) = _ from coeff_shift x (circ s d) 1 j,
    coeff_shift]
  have hchoose : (n.choose j : ℚ) * (j.factorial : ℚ) * ((n - j).factorial : ℚ) =
      (n.factorial : ℚ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial
      (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
  have he : (n.factorial : ℚ)⁻¹ * (n.choose j : ℚ) =
      (j.factorial : ℚ)⁻¹ * ((n - j).factorial : ℚ)⁻¹ := by
    have hn := Nat.cast_ne_zero (R := ℚ) |>.mpr (Nat.factorial_ne_zero n)
    have hj' := Nat.cast_ne_zero (R := ℚ) |>.mpr (Nat.factorial_ne_zero j)
    have hm := Nat.cast_ne_zero (R := ℚ) |>.mpr (Nat.factorial_ne_zero (n - j))
    field_simp
    linear_combination hchoose
  simp only [Algebra.smul_def]
  have h := congrArg (algebraMap ℚ R) he
  simp only [map_mul, map_natCast] at h
  linear_combination (weight x (circ s d (j + 1)) * weight x (good s k (n - j + s))) * h

private noncomputable abbrev cycles (x : R) :=
  permExcedanceCycleEGF (fun n σ => 0 < n ∧ ∀ i j, σ.SameCycle i j) x 1

private theorem cycles_zero (x : R) : PowerSeries.constantCoeff (cycles x) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, cycles, coeff_permExcedanceCycleEGF]
  simp

private theorem cycles_marked (x : R) (s : ℕ) :
    permExcedanceCycleEGF (circ s (s + 1)) x 1 = cycles x := by
  ext n
  rw [coeff_permExcedanceCycleEGF, cycles, coeff_permExcedanceCycleEGF]
  simp [circ]

private theorem cycles_unmarked (x : R) :
    permExcedanceCycleEGF (circ 0 0) x 1 = cycles x - PowerSeries.X := by
  ext n
  rw [coeff_permExcedanceCycleEGF, map_sub, cycles, coeff_permExcedanceCycleEGF,
    PowerSeries.coeff_X]
  match n with
  | 0 => simp [circ]
  | 1 =>
    have he : excedanceCount 1 (1 : Equiv.Perm (Fin 1)) = 0 := by decide
    have hc (i j : Fin 1) : (1 : Equiv.Perm (Fin 1)).SameCycle i j := by
      rw [Subsingleton.elim i j]
    simp only [Finset.univ_unique, Finset.filter_singleton]
    simp [circ, he, hc]
  | n + 2 => simp [circ]

private theorem empty_count (x : R) (k : ℕ) :
    PowerSeries.constantCoeff (permExcedanceCycleEGF (good 0 k) x 1) =
      if k = 0 then 1 else 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_permExcedanceCycleEGF]
  have he : excedanceCount 0 (1 : Equiv.Perm (Fin 0)) = 0 := by decide
  have hc : cycleQuotientCount (1 : Equiv.Perm (Fin 0)) = 0 := by
    rw [cycleQuotientCount_eq]
    simp
  simp only [Finset.univ_unique, Finset.filter_singleton]
  cases k <;> simp [good, FirstPointsInDistinctCycles, he, hc]

private theorem zero_cycles (x : R) : permExcedanceCycleEGF (good 0 0) x 1 = 1 := by
  ext n
  cases n with
  | zero => rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, empty_count]; simp
  | succ n =>
    rw [coeff_permExcedanceCycleEGF]
    have hcard : (Finset.univ.filter
        (fun σ : Equiv.Perm (Fin (n + 1)) => cycleQuotientCount σ = 0)).card = 0 := by
      rw [← Fintype.card_subtype]
      simpa only [cycleQuotientCount_eq, Nat.stirlingFirst_succ_zero] using
        card_perm_cycleCount_eq_stirlingFirst (n + 1) 0
    have h : Finset.univ.filter (good 0 0 (n + 1)) = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro σ hσ
      have hm : σ ∈ Finset.univ.filter (fun τ : Equiv.Perm (Fin (n + 1)) =>
          cycleQuotientCount τ = 0) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ σ, (Finset.mem_filter.mp hσ).2.2⟩
      rw [Finset.card_eq_zero.mp hcard] at hm
      exact Finset.notMem_empty _ hm
    rw [h]
    simp

private theorem derangements (x : R) (k : ℕ) :
    permExcedanceCycleEGF (good 0 k) x 1 =
      ((k.factorial : ℚ)⁻¹) • (cycles x - PowerSeries.X) ^ k := by
  induction k with
  | zero => simpa using zero_cycles x
  | succ k ih =>
    let := HasUniqueDiv.of_module_rat R
    apply PowerSeries.derivative.ext
    · have hd := split_series x 0 0 k (.inr ⟨rfl, rfl⟩)
      rw [Function.iterate_one, Function.iterate_zero_apply, cycles_unmarked] at hd
      rw [hd, ih, map_rat_smul (PowerSeries.derivative (R := R)),
        PowerSeries.derivative_pow, Nat.add_sub_cancel]
      have hkp1 : (((k + 1 : ℕ)) : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
      have hfact : (((k + 1).factorial : ℕ) : ℚ) =
          (((k + 1 : ℕ)) : ℚ) * (((k.factorial : ℕ)) : ℚ) := by
        exact_mod_cast Nat.factorial_succ k
      have hscal : ((((k.factorial : ℕ))) : ℚ)⁻¹ =
          ((((k + 1).factorial : ℕ)) : ℚ)⁻¹ * (((k + 1 : ℕ)) : ℚ) := by
        rw [hfact, mul_inv_rev, mul_assoc, inv_mul_cancel₀ hkp1, mul_one]
      have hcast : ((k + 1 : ℕ) : PowerSeries R) =
          algebraMap ℚ (PowerSeries R) (((k + 1 : ℕ)) : ℚ) :=
        (map_natCast _ _).symm
      rw [Algebra.smul_def, Algebra.smul_def, hcast]
      have hsR := congrArg (algebraMap ℚ (PowerSeries R)) hscal
      simp only [map_mul] at hsR
      linear_combination
        (PowerSeries.derivative (cycles x - PowerSeries.X) * (cycles x - PowerSeries.X) ^ k) * hsR
    · rw [empty_count, PowerSeries.constantCoeff_smul, map_pow, map_sub, cycles_zero]
      simp

private theorem primitive_exists (A : PowerSeries R) :
    ∃ P : PowerSeries R, PowerSeries.constantCoeff P = 0 ∧ PowerSeries.derivative P = A := by
  let P := PowerSeries.mk fun n =>
    (n : ℚ)⁻¹ • PowerSeries.coeff (n - 1) A
  refine ⟨P, ?_, ?_⟩
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    unfold P
    rw [PowerSeries.coeff_mk]
    simp
  · ext n
    unfold P
    rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mk, Nat.add_sub_cancel,
      Algebra.smul_def, mul_right_comm]
    have h : ((n + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    have he := congrArg (algebraMap ℚ R) (inv_mul_cancel₀ h)
    rw [map_mul, map_one, map_natCast _ (n + 1), Nat.cast_succ (R := R)] at he
    rw [he, one_mul]

private theorem same_solution (F A B : PowerSeries R) (hF : PowerSeries.constantCoeff F = 0)
    (hA : PowerSeries.derivative A = A * PowerSeries.derivative F)
    (hB : PowerSeries.derivative B = B * PowerSeries.derivative F)
    (h0 : PowerSeries.constantCoeff A = PowerSeries.constantCoeff B) : A = B := by
  let := HasUniqueDiv.of_module_rat R
  let E := PowerSeries.subst (-F) (PowerSeries.exp R)
  have hn : PowerSeries.constantCoeff (-F) = 0 := by simp [hF]
  have he : PowerSeries.constantCoeff E = 1 := by
    rw [PowerSeries.constantCoeff_eq, PowerSeries.constantCoeff_subst_of_constantCoeff_zero hn,
      PowerSeries.constantCoeff_exp, map_one]
  have hu : IsUnit E := PowerSeries.isUnit_iff_constantCoeff.mpr (he ▸ isUnit_one)
  have hd : PowerSeries.derivative E = -(E * PowerSeries.derivative F) := by
    unfold E
    rw [PowerSeries.derivative_subst (PowerSeries.HasSubst.of_constantCoeff_zero' hn),
      PowerSeries.derivative_exp, map_neg, mul_neg]
  apply hu.mul_left_cancel
  apply PowerSeries.derivative.ext
  · rw [Derivation.leibniz, Derivation.leibniz, hA, hB, hd]
    simp only [smul_eq_mul]
    ring
  · simp [h0]

-- The primitive identity gives L' = x A - (x - 1). Hence L' and A exp((x - 1)u)
-- solve the same first-order equation with constant coefficient one.
private theorem cycle_derivative (x : R) :
    PowerSeries.derivative (cycles x) = permExcedanceCycleEGF (fun _ _ => True) x 1 *
      PowerSeries.subst (PowerSeries.C (x - 1) * PowerSeries.X) (PowerSeries.exp R) := by
  let A := permExcedanceCycleEGF (fun _ _ => True) x 1
  let T := PowerSeries.C (x - 1) * PowerSeries.X
  have ht : PowerSeries.constantCoeff T = 0 := by simp [T]
  obtain ⟨P, hp, hd⟩ := primitive_exists A
  have hf : PowerSeries.constantCoeff (PowerSeries.C x * P - T) = 0 := by simp [hp, ht]
  have hc : cycles x = PowerSeries.C x * P - T := by
    rw [← logOf_subst_exp _ (cycles_zero x), ← logOf_subst_exp _ hf]
    exact congrArg PowerSeries.logOf ((exp_circularPermEGF_eq_permEGF x).trans
      (exp_eulerianEGF_primitive x P hp hd).symm)
  have ha : PowerSeries.derivative A = A * PowerSeries.derivative (cycles x) := by
    have he : PowerSeries.subst (cycles x) (PowerSeries.exp R) = A :=
      exp_circularPermEGF_eq_permEGF x
    conv => lhs; rw [← he]
    rw [PowerSeries.derivative_subst (PowerSeries.HasSubst.of_constantCoeff_zero'
      (cycles_zero x)), PowerSeries.derivative_exp, he]
  have hz : PowerSeries.constantCoeff A = 1 := by
    simpa only [PowerSeries.coeff_zero_eq_constantCoeff_apply] using
      coeff_zero_permExcedanceCycleEGF_true x (1 : R)
  have hc' : PowerSeries.derivative (cycles x) =
      PowerSeries.C x * A - PowerSeries.C (x - 1) := by
    rw [hc]
    simp [T, Derivation.leibniz, smul_eq_mul, hd]
  let E := PowerSeries.subst T (PowerSeries.exp R)
  change PowerSeries.derivative (cycles x) = A * E
  apply same_solution (cycles x + T) _ _ (by simp [cycles_zero, ht])
  · rw [hc', map_sub, Derivation.leibniz, ha, map_add, hc']
    simp [T, Derivation.leibniz, smul_eq_mul]
    ring
  · have he : PowerSeries.derivative E = E * PowerSeries.derivative T := by
      unfold E
      rw [PowerSeries.derivative_subst (PowerSeries.HasSubst.of_constantCoeff_zero' ht),
        PowerSeries.derivative_exp]
    rw [Derivation.leibniz, ha, he, map_add]
    simp only [smul_eq_mul]
    ring
  · have he : PowerSeries.constantCoeff E = 1 := by
      unfold E
      rw [PowerSeries.constantCoeff_eq, PowerSeries.constantCoeff_subst_of_constantCoeff_zero ht,
        PowerSeries.constantCoeff_exp, map_one]
    simp [hc', hz, he]

end Helpers

/-- **Excedance generating function of s-fixed-points permutations with k cycles.** Let $R$ be a
commutative $\mathbb{Q}$-algebra, $x \in R$, and $s \le k$ natural numbers. Call a permutation
$\sigma$ of $\{0, \dots, n-1\}$ an $s$-fixed-points permutation if every fixed point of $\sigma$
is less than $s$ and any two points less than $s$ in the same cycle of $\sigma$ are equal. Write
$e(\sigma)$ for the number of $i$ with $\sigma(i) > i$ and $c(\sigma)$ for the number of cycles
of $\sigma$, fixed points included. Let $A(x,u) = \sum_{n \ge 0} \sum_{\sigma} x^{e(\sigma)}
u^n/n!$ over all permutations $\sigma$ of $\{0, \dots, n-1\}$, and let $F_k(x,u)$ be the same
series restricted to the $s$-fixed-points permutations with $c(\sigma) = k$. Then for every
formal power series $L$ in $u$ over $R$ with zero constant term and $\exp(L) = A(x,u)$,
$$\frac{d^s}{du^s} F_k(x,u) = \left(A(x,u) \exp((x-1)u)\right)^s \frac{(L - u)^{k-s}}{(k-s)!}.$$

Here $L - u$ is the paper's $\ln(A(x,u) \exp(-u))$.

Source: Imboa-Navalona Manjaka Rakotoson and Fanja Rakotondrajao, *Associated
Stirling Eulerian Numbers and Their q-Analogues*, Journal of Integer Sequences 28
(2025), Article 25.5.7, Theorem 58 (`jis-2025-25.5.7-thm-58`). -/
public theorem fixedPointsPermEGF_cycleCount_iterate_derivative {R : Type*}
    [CommRing R] [Algebra ℚ R] (x : R) (s k : ℕ) (hk : s ≤ k) (L : PowerSeries R)
    (hL0 : PowerSeries.constantCoeff L = 0)
    (hL : PowerSeries.subst L (PowerSeries.exp R) =
      permExcedanceCycleEGF (fun _ _ => True) x 1) :
    (PowerSeries.derivative (R := R))^[s]
        (permExcedanceCycleEGF
          (fun n σ => ((∀ i : Fin n, σ i = i → (i : ℕ) < s) ∧
            FirstPointsInDistinctCycles s n σ) ∧ cycleQuotientCount σ = k) x 1) =
      (permExcedanceCycleEGF (fun _ _ => True) x 1 *
          PowerSeries.subst (PowerSeries.C (x - 1) * PowerSeries.X) (PowerSeries.exp R)) ^ s *
        ((((k - s).factorial : ℚ)⁻¹) • (L - PowerSeries.X) ^ (k - s))
    := by
  have he : L = cycles x := by
    rw [← logOf_subst_exp _ hL0, ← logOf_subst_exp _ (cycles_zero x)]
    exact congrArg PowerSeries.logOf (hL.trans (exp_circularPermEGF_eq_permEGF x).symm)
  rw [he, ← cycle_derivative]
  induction s generalizing k with
  | zero => simpa using derangements x k
  | succ s ih =>
    cases k with
    | zero => omega
    | succ k =>
      change (PowerSeries.derivative (R := R))^[s + 1]
        (permExcedanceCycleEGF (good (s + 1) (k + 1)) x 1) = _
      rw [split_series x s (s + 1) k (.inl rfl), cycles_marked, ih k (by omega),
        Nat.succ_sub_succ_eq_sub, pow_succ', mul_assoc]

end

end MetaMathlibExt
