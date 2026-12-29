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
# Prescribed cycle lengths through marked points

This module proves `MetaMathlibExt.prescribedCycleLengthsInEGF_q_iterate_derivative`.
-/

namespace MetaMathlibExt

@[expose] public section

section Helpers

private theorem splice_sameCycle_mem_right {N a b : ℕ} (s : Finset (Fin N))
    (ha : s.card = a) (hb : sᶜ.card = b) (p : Equiv.Perm (Fin a))
    (q : Equiv.Perm (Fin b)) (u : Fin b) (y : Fin N)
    (h : (spliceBlocks s ha hb p q).SameCycle (sᶜ.orderEmbOfFin hb u) y) :
    y ∈ sᶜ := by
  have hy := mem_orbitFinset.mpr h
  rw [← spliceBlocks_orbit_right s ha hb p q u] at hy
  obtain ⟨v, _, rfl⟩ := Finset.mem_map.mp hy
  exact sᶜ.orderEmbOfFin_mem hb v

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

open Equiv (Perm)

/-- The allowed lengths of marked and unmarked cycles, with all marks in distinct cycles. -/
private def Allowed (s : ℕ) (A : ℕ → Finset ℕ) (U : Finset ℕ)
    (n : ℕ) (σ : Perm (Fin n)) : Prop :=
  (FirstPointsInDistinctCycles s n σ ∧ ∀ i : Fin n, (i : ℕ) < s →
    (orbitFinset σ i).card ∈ A i) ∧
    ∀ i : Fin n, (∀ j : Fin n, (j : ℕ) < s → ¬ σ.SameCycle i j) →
      (orbitFinset σ i).card ∈ U

private noncomputable instance (s : ℕ) (A : ℕ → Finset ℕ) (U : Finset ℕ) (n : ℕ) :
    DecidablePred (Allowed s A U n) :=
  fun _ => Classical.propDecidable _

private theorem orbitFinset_fin {N : ℕ} (σ : Perm (Fin N)) (i : Fin N) :
    orbitFinset σ i = Finset.univ.filter (σ.SameCycle i) := by
  ext j
  simp [mem_orbitFinset]

private theorem orbit_eq_of_sameCycle {N : ℕ} {σ : Perm (Fin N)} {i j : Fin N}
    (h : σ.SameCycle i j) : orbitFinset σ i = orbitFinset σ j := by
  ext y
  simp only [mem_orbitFinset]
  exact ⟨h.symm.trans, h.trans⟩

private theorem perm_mem_orbit_iff {N : ℕ} (σ : Perm (Fin N)) (i y : Fin N) :
    σ y ∈ orbitFinset σ i ↔ y ∈ orbitFinset σ i := by
  have h : σ.SameCycle y (σ y) := ⟨1, by simp⟩
  simp only [mem_orbitFinset]
  exact ⟨fun hy => hy.trans h.symm, fun hy => hy.trans h⟩

/-- The last marked point, before the interval of unmarked labels. -/
private def mark (s n : ℕ) : Fin (s + 1 + n) := ⟨s, by omega⟩

/-- The labels of a cycle containing the last mark and a chosen subset of unmarked labels. -/
private def markedBlock (s : ℕ) {n : ℕ} (t : Finset (Fin n)) : Finset (Fin (s + 1 + n)) :=
  insert (mark s n) (t.map (Fin.natAddEmb (s + 1)))

private theorem mem_markedBlock {s n : ℕ} {t : Finset (Fin n)} {i : Fin (s + 1 + n)} :
    i ∈ markedBlock s t ↔ i = mark s n ∨ ∃ j ∈ t, (Fin.natAddEmb (s + 1)) j = i := by
  simp [markedBlock]

private theorem mark_mem_block (s : ℕ) {n : ℕ} (t : Finset (Fin n)) :
    mark s n ∈ markedBlock s t :=
  mem_markedBlock.mpr (Or.inl rfl)

private theorem tail_ge {s n : ℕ} (j : Fin n) :
    s + 1 ≤ ((Fin.natAddEmb (s + 1)) j : ℕ) := by
  simp [Fin.natAddEmb_apply]

private theorem earlier_notMem_block {s n : ℕ} (t : Finset (Fin n))
    {i : Fin (s + 1 + n)} (hi : (i : ℕ) < s) : i ∉ markedBlock s t := by
  rw [mem_markedBlock]
  rintro (rfl | ⟨j, _, rfl⟩)
  · exact (Nat.lt_irrefl s) hi
  · exact (by have := tail_ge (s := s) j; omega : False)

private theorem block_card {s n : ℕ} (t : Finset (Fin n)) :
    (markedBlock s t).card = t.card + 1 := by
  rw [markedBlock, Finset.card_insert_of_notMem, Finset.card_map]
  intro h
  obtain ⟨j, _, hj⟩ := Finset.mem_map.mp h
  have hge := tail_ge (s := s) j
  rw [hj] at hge
  exact (by change s + 1 ≤ s at hge; omega : False)

private theorem block_compl_card {s n : ℕ} (t : Finset (Fin n)) (j : ℕ) (ht : t.card = j) :
    (markedBlock s t)ᶜ.card = s + (n - j) := by
  have h := Finset.card_le_univ t
  rw [Fintype.card_fin, ht] at h
  rw [Finset.card_compl, Fintype.card_fin, block_card, ht]
  omega

private noncomputable def blockLabels {s n : ℕ} (S : Finset (Fin (s + 1 + n))) :
    Finset (Fin n) :=
  Finset.univ.filter (fun j => Fin.natAddEmb (s + 1) j ∈ S)

private theorem blockLabels_block {s n : ℕ} (t : Finset (Fin n)) :
    blockLabels (markedBlock s t) = t := by
  ext j
  simp only [blockLabels, Finset.mem_filter, Finset.mem_univ, true_and, mem_markedBlock]
  constructor
  · rintro (h | ⟨k, hk, hkj⟩)
    · have hge := tail_ge (s := s) j
      rw [h] at hge
      change s + 1 ≤ s at hge
      omega
    · rwa [(Fin.natAddEmb (s + 1)).injective hkj] at hk
  · exact fun hj => Or.inr ⟨j, hj, rfl⟩

private theorem block_blockLabels {s n : ℕ} (S : Finset (Fin (s + 1 + n)))
    (hs : mark s n ∈ S) (he : ∀ i ∈ S, s ≤ (i : ℕ)) :
    markedBlock s (blockLabels S) = S := by
  ext i
  rw [mem_markedBlock]
  constructor
  · rintro (rfl | ⟨j, hj, rfl⟩)
    · exact hs
    · simpa [blockLabels] using hj
  · intro hi
    by_cases heq : (i : ℕ) = s
    · exact Or.inl (Fin.ext heq)
    · have hil := he i hi
      let j : Fin n := ⟨i.val - (s + 1), by have := i.isLt; omega⟩
      have hji : Fin.natAddEmb (s + 1) j = i := by
        apply Fin.ext
        change s + 1 + (i.val - (s + 1)) = i.val
        omega
      refine Or.inr ⟨j, ?_, hji⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hji.symm ▸ hi⟩

-- Increasing relabeling fixes any initial interval contained in the image.
private theorem initial_orderEmb_eq {a b s : ℕ} (e : Fin a ↪o Fin b)
    (h : ∀ i : Fin b, (i : ℕ) < s → i ∈ Set.range e) (i : Fin a) (hi : (i : ℕ) < s)
    (hb : s ≤ b) : (e i : ℕ) = i := by
  generalize hk : i.val = k at hi ⊢
  induction k using Nat.strong_induction_on generalizing i with
  | ind k ih =>
    have hkb : k < b := by omega
    obtain ⟨j, hj⟩ := h ⟨k, hkb⟩ hi
    have hval : (e j : ℕ) = k := congrArg Fin.val hj
    have hji : ¬ j < i := by
      intro hjlt
      have hjk : j.val < k := by
        change j.val < i.val at hjlt
        omega
      exact (Nat.ne_of_lt hjk) ((ih j.val hjk j rfl (by omega)).symm.trans hval)
    by_contra hne
    have hij : i < j := lt_of_le_of_ne (le_of_not_gt hji) (fun he => hne (he ▸ hval))
    have hlt : (e i : ℕ) < k := by
      have hh := e.strictMono hij
      change (e i).val < (e j).val at hh
      omega
    have hlt' : (e i : ℕ) < i := by omega
    let v : Fin a := ⟨(e i).val, by have := i.isLt; omega⟩
    have hv : (e v : ℕ) = v := ih v.val hlt v rfl (by
      change (e i).val < s
      omega)
    have hvi : v < i := hlt'
    exact (ne_of_lt (e.strictMono hvi)) (Fin.ext hv)

private theorem compl_orderEmb_initial {s n j : ℕ} (t : Finset (Fin n)) (ht : t.card = j)
    (i : Fin (s + (n - j))) (hi : (i : ℕ) < s) :
    ((markedBlock s t)ᶜ.orderEmbOfFin (block_compl_card t j ht) i : ℕ) = i := by
  apply initial_orderEmb_eq _ _ i hi (by omega)
  intro k hk
  simpa only [Finset.range_orderEmbOfFin, Finset.coe_compl, Set.mem_compl_iff,
    Finset.mem_coe] using earlier_notMem_block t hk

private theorem mem_markedBlock_le {s n : ℕ} {t : Finset (Fin n)}
    {i : Fin (s + 1 + n)} (hi : i ∈ markedBlock s t) (h : (i : ℕ) < s + 1) :
    i = mark s n := by
  rcases mem_markedBlock.mp hi with he | ⟨j, _, rfl⟩
  · exact he
  · have := tail_ge (s := s) j
    omega

private theorem allowed_splice_iff {s n j : ℕ} (t : Finset (Fin n)) (ht : t.card = j)
    (p : Perm (Fin (j + 1))) (v : Perm (Fin (s + (n - j))))
    (hp : ∀ i k, p.SameCycle i k) (A : ℕ → Finset ℕ) (U : Finset ℕ) :
    Allowed (s + 1) A U (s + 1 + n)
        (spliceBlocks (markedBlock s t) ((block_card t).trans (congrArg (· + 1) ht))
          (block_compl_card t j ht) p v) ↔
      j + 1 ∈ A s ∧ Allowed s A U (s + (n - j)) v := by
  let S := markedBlock s t
  have ha : S.card = j + 1 := (block_card t).trans (congrArg (· + 1) ht)
  have hb : Sᶜ.card = s + (n - j) := block_compl_card t j ht
  let σ := spliceBlocks S ha hb p v
  let e := Sᶜ.orderEmbOfFin hb
  have hval (u : Fin (s + (n - j))) (hu : (u : ℕ) < s) : (e u : ℕ) = u :=
    compl_orderEmb_initial t ht u hu
  have hmark (u : Fin (s + (n - j))) : (e u : ℕ) < s + 1 ↔ (u : ℕ) < s := by
    refine ⟨fun h => ?_, fun h => by rw [hval u h]; omega⟩
    have hn : e u ∉ S := Finset.mem_compl.mp (Sᶜ.orderEmbOfFin_mem hb u)
    have hl : (e u : ℕ) < s := by
      by_contra! hh
      have he : e u = mark s n := Fin.ext (by change (e u).val = s; omega)
      exact hn (he ▸ mark_mem_block s t)
    let w : Fin (s + (n - j)) := ⟨(e u).val, by omega⟩
    have hw : e w = e u := Fin.ext (hval w hl)
    exact e.injective hw ▸ hl
  have horb (i : Fin (s + 1 + n)) (hi : i ∈ S) : orbitFinset σ i = S :=
    (spliceBlocks_orbit_eq_iff S ha hb p v hi).mpr hp
  have hcard (i : Fin (s + (n - j))) :
      (orbitFinset σ (e i)).card = (orbitFinset v i).card := by
    rw [← spliceBlocks_orbit_right S ha hb p v, Finset.card_map]
  have hout (i : Fin (s + (n - j))) : ¬ σ.SameCycle (e i) (mark s n) := by
    intro h
    have hm := splice_sameCycle_mem_right S ha hb p v _ _ h
    exact (Finset.mem_compl.mp hm) (mark_mem_block s t)
  have hsc (i k : Fin (s + (n - j))) :
      σ.SameCycle (e i) (e k) ↔ v.SameCycle i k :=
    splice_sameCycle_right S ha hb p v i k
  have hrest (i : Fin (s + (n - j))) :
      (∀ k : Fin (s + 1 + n), (k : ℕ) < s + 1 → ¬ σ.SameCycle (e i) k) ↔
        (∀ k : Fin (s + (n - j)), (k : ℕ) < s → ¬ v.SameCycle i k) := by
    constructor
    · intro H k hk hv
      exact H (e k) ((hmark k).mpr hk) ((hsc i k).mpr hv)
    · intro H k hk hv
      by_cases hks : k ∈ S
      · exact hout i (mem_markedBlock_le hks hk ▸ hv)
      · obtain ⟨w, rfl⟩ : k ∈ Set.range e := by simpa [e] using hks
        exact H w ((hmark w).mp hk) ((hsc i w).mp hv)
  change Allowed (s + 1) A U _ σ ↔ _
  constructor
  · rintro ⟨⟨hd, hlength⟩, hU⟩
    refine ⟨?_, ⟨⟨?_, ?_⟩, ?_⟩⟩
    · have H := hlength (mark s n) (by change s < s + 1; omega)
      rw [horb _ (mark_mem_block s t), ha] at H
      exact H
    · intro i k hi hk hik
      exact e.injective (hd _ _ ((hmark i).mpr hi) ((hmark k).mpr hk) ((hsc i k).mpr hik))
    · intro i hi
      simpa only [hcard, hval i hi] using hlength (e i) ((hmark i).mpr hi)
    · intro i hi
      simpa only [hcard] using hU (e i) ((hrest i).mpr hi)
  · rintro ⟨hA, ⟨⟨hd, hlength⟩, hU⟩⟩
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro i k hi hk hik
      by_cases his : i ∈ S
      · have hks : k ∈ S := by
          rw [← horb _ his]
          exact mem_orbitFinset.mpr hik
        exact (mem_markedBlock_le his hi).trans (mem_markedBlock_le hks hk).symm
      · have hks : k ∉ S := by
          intro hks
          apply his
          rw [← horb _ hks]
          exact mem_orbitFinset.mpr hik.symm
        obtain ⟨u, rfl⟩ : i ∈ Set.range e := by simpa [e] using his
        obtain ⟨w, rfl⟩ : k ∈ Set.range e := by simpa [e] using hks
        exact congrArg e (hd _ _ ((hmark u).mp hi) ((hmark w).mp hk) ((hsc u w).mp hik))
    · intro i hi
      by_cases his : i ∈ S
      · rw [horb _ his, ha, mem_markedBlock_le his hi]
        exact hA
      · obtain ⟨u, rfl⟩ : i ∈ Set.range e := by simpa [e] using his
        rw [hcard, hval _ ((hmark u).mp hi)]
        exact hlength _ ((hmark u).mp hi)
    · intro i hi
      by_cases his : i ∈ S
      · exfalso
        apply hi (mark s n) (by change s < s + 1; omega)
        apply mem_orbitFinset.mp
        rw [horb _ his]
        exact mark_mem_block s t
      · obtain ⟨u, rfl⟩ : i ∈ Set.range e := by simpa [e] using his
        rw [hcard]
        exact hU u ((hrest u).mp hi)

private abbrev BlockChoice (n j : ℕ) := ↥((Finset.univ : Finset (Fin n)).powersetCard j)

private theorem choice_card {n j : ℕ} (t : BlockChoice n j) : t.val.card = j :=
  (Finset.mem_powersetCard.mp t.property).2

private abbrev Cases (s n : ℕ) (A : ℕ → Finset ℕ) (U : Finset ℕ) :=
  Σ j : ↥(Finset.range (n + 1)), BlockChoice n j.val ×
    ({p : Perm (Fin (j.val + 1)) // (∀ i k, p.SameCycle i k) ∧ j.val + 1 ∈ A s} ×
      {v : Perm (Fin (s + (n - j.val))) // Allowed s A U (s + (n - j.val)) v})

/-- Join a permutation on the marked block with a permutation on its complement. -/
private noncomputable def joinChoice {s n j : ℕ} (t : BlockChoice n j)
    (p : Perm (Fin (j + 1))) (v : Perm (Fin (s + (n - j)))) : Perm (Fin (s + 1 + n)) :=
  spliceBlocks (markedBlock s t.val) ((block_card _).trans (congrArg (· + 1) (choice_card t)))
    (block_compl_card _ _ (choice_card t)) p v

private noncomputable def joinCase {s n : ℕ} {A : ℕ → Finset ℕ} {U : Finset ℕ}
    (c : Cases s n A U) : {σ : Perm (Fin (s + 1 + n)) // Allowed (s + 1) A U _ σ} :=
  ⟨joinChoice c.2.1 c.2.2.1.val c.2.2.2.val,
    (allowed_splice_iff _ (choice_card c.2.1) _ _ c.2.2.1.property.1 A U).mpr
      ⟨c.2.2.1.property.2, c.2.2.2.property⟩⟩

private theorem joinChoice_orbit {s n j : ℕ} (t : BlockChoice n j)
    (p : Perm (Fin (j + 1))) (v : Perm (Fin (s + (n - j))))
    (hp : ∀ i k, p.SameCycle i k) :
    orbitFinset (joinChoice t p v) (mark s n) = markedBlock s t.val :=
  (spliceBlocks_orbit_eq_iff _ _ _ _ _ (mark_mem_block s t.val)).mpr hp

private theorem joinChoice_injective {s n j : ℕ} (t : BlockChoice n j) :
    Function.Injective fun (pv : Perm (Fin (j + 1)) × Perm (Fin (s + (n - j)))) =>
      joinChoice t pv.1 pv.2 :=
  spliceBlocks_injective (markedBlock s t.val)
    ((block_card _).trans (congrArg (· + 1) (choice_card t)))
    (block_compl_card _ _ (choice_card t))

private theorem joinCase_injective (s n : ℕ) (A : ℕ → Finset ℕ) (U : Finset ℕ) :
    Function.Injective (joinCase (s := s) (n := n) (A := A) (U := U)) := by
  rintro ⟨j, t, p, v⟩ ⟨k, u, p', v'⟩ h
  have hval : joinChoice t p.val v.val = joinChoice u p'.val v'.val :=
    congrArg (fun σ : {σ : Perm (Fin (s + 1 + n)) // Allowed (s + 1) A U _ σ} => σ.val) h
  clear h
  have hb : markedBlock s t.val = markedBlock s u.val := by
    rw [← joinChoice_orbit t p.val v.val p.property.1, hval,
      joinChoice_orbit u p'.val v'.val p'.property.1]
  have ht : t.val = u.val := by
    simpa only [blockLabels_block] using congrArg blockLabels hb
  have hj : j = k := Subtype.ext
    ((choice_card t).symm.trans ((congrArg Finset.card ht).trans (choice_card u)))
  subst k
  have hu : t = u := Subtype.ext ht
  subst u
  have hv : (p.val, v.val) = (p'.val, v'.val) := joinChoice_injective t hval
  have hp : p = p' := Subtype.ext (congrArg Prod.fst hv)
  have hq : v = v' := Subtype.ext (congrArg Prod.snd hv)
  subst p' v'
  rfl

private theorem joinCase_surjective (s n : ℕ) (A : ℕ → Finset ℕ) (U : Finset ℕ) :
    Function.Surjective (joinCase (s := s) (n := n) (A := A) (U := U)) := by
  intro σ
  let S := orbitFinset σ.val (mark s n)
  let t := blockLabels S
  let j := t.card
  have hS : markedBlock s t = S := by
    apply block_blockLabels S (mem_orbitFinset.mpr (Perm.SameCycle.refl _ _))
    intro i hi
    by_contra! hlt
    have he := σ.property.1.1 (mark s n) i (by change s < s + 1; omega)
      (by omega) (mem_orbitFinset.mp hi)
    exact (Nat.ne_of_lt hlt) (congrArg Fin.val he.symm)
  let j' : ↥(Finset.range (n + 1)) := ⟨j, by
    have h := Finset.card_le_univ t
    rw [Fintype.card_fin] at h
    exact Finset.mem_range.mpr (by omega)⟩
  let t' : BlockChoice n j'.val := ⟨t, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩⟩
  have ha : (markedBlock s t).card = j + 1 := block_card t
  have hb : (markedBlock s t)ᶜ.card = s + (n - j) := block_compl_card t j rfl
  have hpres : ∀ i, σ.val i ∈ markedBlock s t ↔ i ∈ markedBlock s t := by
    rw [hS]
    exact perm_mem_orbit_iff σ.val (mark s n)
  let p := restrictBlock (markedBlock s t) ha σ.val hpres
  let v := restrictBlock (markedBlock s t)ᶜ hb σ.val
      (fun i => by simpa only [Finset.mem_compl] using not_congr (hpres i))
  have hjoin : spliceBlocks (markedBlock s t) ha hb p v = σ.val :=
    spliceBlocks_restrictBlock _ _ _ _ _
  have hp : ∀ i k, p.SameCycle i k := by
    apply (spliceBlocks_orbit_eq_iff _ _ _ _ _ (mark_mem_block s t)).mp
    rw [hjoin, hS]
  have hv := (allowed_splice_iff t (rfl : t.card = j) p v hp A U).mp
    (hjoin.symm ▸ σ.property)
  refine ⟨⟨j', t', ⟨p, hp, hv.1⟩, ⟨v, hv.2⟩⟩, Subtype.ext ?_⟩
  exact hjoin

/-- The total excedance and cycle weight of the permutations satisfying the length conditions. -/
private noncomputable def weight {R : Type*} [CommRing R] (x q : R)
    (s : ℕ) (A : ℕ → Finset ℕ) (U : Finset ℕ) (n : ℕ) : R :=
  ∑ σ : {σ : Perm (Fin n) // Allowed s A U n σ},
    x ^ excedanceCount n σ.val * q ^ cycleQuotientCount σ.val

/-- The weight of an eligible circular permutation, leaving its cycle weight separate. -/
private noncomputable def circleWeight {R : Type*} [CommRing R] (x : R)
    (V : Finset ℕ) (j : ℕ) : R :=
  ∑ p : {p : Perm (Fin (j + 1)) // (∀ i k, p.SameCycle i k) ∧ j + 1 ∈ V},
    x ^ excedanceCount (j + 1) p.val

-- The block has one marked label and a subset of the free labels of size j.
private theorem weight_split {R : Type*} [CommRing R] (x q : R)
    (s n : ℕ) (A : ℕ → Finset ℕ) (U : Finset ℕ) :
    weight x q (s + 1) A U (s + 1 + n) =
      ∑ j ∈ Finset.range (n + 1), (n.choose j : R) *
        ((q * circleWeight x (A s) j) * weight x q s A U (s + (n - j))) := by
  classical
  let e : Cases s n A U ≃ {σ : Perm (Fin (s + 1 + n)) // Allowed (s + 1) A U _ σ} :=
    Equiv.ofBijective joinCase ⟨joinCase_injective s n A U, joinCase_surjective s n A U⟩
  unfold weight
  rw [← e.sum_comp (fun σ => x ^ excedanceCount _ σ.val * q ^ cycleQuotientCount σ.val),
    Fintype.sum_sigma]
  rw [← Finset.sum_coe_sort (Finset.range (n + 1))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_prod_type]
  have hterm (t : BlockChoice n j.val) :
      (∑ a : {p : Perm (Fin (j.val + 1)) //
          (∀ i k, p.SameCycle i k) ∧ j.val + 1 ∈ A s} ×
          {v : Perm (Fin (s + (n - j.val))) // Allowed s A U _ v},
        x ^ excedanceCount _ (joinCase (⟨j, t, a⟩ : Cases s n A U)).val *
          q ^ cycleQuotientCount (joinCase (⟨j, t, a⟩ : Cases s n A U)).val) =
        (q * circleWeight x (A s) j.val) *
          (∑ v : {v : Perm (Fin (s + (n - j.val))) // Allowed s A U _ v},
            x ^ excedanceCount _ v.val * q ^ cycleQuotientCount v.val) := by
    have hq : q * circleWeight x (A s) j.val =
        ∑ p : {p : Perm (Fin (j.val + 1)) //
          (∀ i k, p.SameCycle i k) ∧ j.val + 1 ∈ A s},
          q * x ^ excedanceCount (j.val + 1) p.val := by
      rw [circleWeight, Finset.mul_sum]
    rw [hq, Finset.sum_mul, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [joinCase, joinChoice, spliceBlocks_excedances, cycleQuotientCount_splice,
      cycleQuotientCount_circular p.val (Nat.succ_pos _) p.property.1, pow_add, pow_one]
    ring
  change (∑ t : BlockChoice n j.val, ∑ a,
    x ^ excedanceCount _ (joinCase (⟨j, t, a⟩ : Cases s n A U)).val *
      q ^ cycleQuotientCount (joinCase (⟨j, t, a⟩ : Cases s n A U)).val) = _
  simp only [hterm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

open PowerSeries

/-- Exponential generating series in the number of labels other than the marked labels. -/
private noncomputable def series {R : Type*} [CommRing R] [Algebra ℚ R] (x q : R)
    (s : ℕ) (A : ℕ → Finset ℕ) (U : Finset ℕ) : PowerSeries R :=
  PowerSeries.mk fun n => ((n.factorial : ℚ)⁻¹) • weight x q s A U (s + n)

/-- Exponential generating series for the other labels in a cycle with one marked point. -/
private noncomputable def circleSeries {R : Type*} [CommRing R] [Algebra ℚ R]
    (x : R) (V : Finset ℕ) : PowerSeries R :=
  PowerSeries.mk fun n => ((n.factorial : ℚ)⁻¹) • circleWeight x V n

private theorem coeff_egf_allowed {R : Type*} [CommRing R] [Algebra ℚ R] (x q : R)
    (s : ℕ) (A : ℕ → Finset ℕ) (U : Finset ℕ) (n : ℕ) :
    coeff n (permExcedanceCycleEGF (Allowed s A U) x q) =
      ((n.factorial : ℚ)⁻¹) • weight x q s A U n := by
  rw [coeff_permExcedanceCycleEGF, weight, Finset.sum_subtype]
  intro σ
  simp

private theorem iterate_derivative_eq_series {R : Type*} [CommRing R] [Algebra ℚ R]
    (x q : R) (s : ℕ) (A : ℕ → Finset ℕ) (U : Finset ℕ) :
    (PowerSeries.derivative (R := R))^[s] (permExcedanceCycleEGF (Allowed s A U) x q) =
      series x q s A U := by
  have h (k n : ℕ) : coeff n ((PowerSeries.derivative (R := R))^[k]
      (permExcedanceCycleEGF (Allowed s A U) x q)) =
        ((n.factorial : ℚ)⁻¹) • weight x q s A U (k + n) := by
    induction k generalizing n with
    | zero => simpa only [Function.iterate_zero, id_eq, Nat.zero_add] using
        coeff_egf_allowed x q s A U n
    | succ k ih =>
      rw [Function.iterate_succ_apply', PowerSeries.coeff_derivative, ih,
        factorial_succ_weight, show k + (n + 1) = k + 1 + n by omega]
  ext n
  rw [series, coeff_mk, h]

private theorem series_succ {R : Type*} [CommRing R] [Algebra ℚ R]
    (x q : R) (s : ℕ) (A : ℕ → Finset ℕ) (U : Finset ℕ) :
    series x q (s + 1) A U = (C q * circleSeries x (A s)) * series x q s A U := by
  ext n
  rw [series, coeff_mk, weight_split, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun j k => coeff j (C q * circleSeries x (A s)) * coeff k (series x q s A U))]
  simp only [PowerSeries.coeff_C_mul, circleSeries, series, coeff_mk, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hq : q * ((j.factorial : ℚ)⁻¹ • circleWeight x (A s) j) =
      (j.factorial : ℚ)⁻¹ • (q * circleWeight x (A s) j) := by
    simp only [Algebra.smul_def, mul_left_comm]
  rw [hq, factorial_choose_weight n j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))]
  simp only [mul_assoc]

private theorem allowed_zero_iff {n : ℕ} (A : ℕ → Finset ℕ) (U : Finset ℕ)
    (σ : Perm (Fin n)) :
    Allowed 0 A U n σ ↔ ∀ i : Fin n, (orbitFinset σ i).card ∈ U := by
  simp [Allowed, FirstPointsInDistinctCycles]

private theorem allowed_one_iff {n : ℕ} (U : Finset ℕ) (σ : Perm (Fin (n + 1))) :
    Allowed 1 (fun _ => U) U (n + 1) σ ↔
      ∀ i : Fin (n + 1), (orbitFinset σ i).card ∈ U := by
  constructor
  · rintro ⟨⟨_, hL⟩, hU⟩ i
    let z : Fin (n + 1) := ⟨0, Nat.succ_pos n⟩
    by_cases h : σ.SameCycle i z
    · rw [orbit_eq_of_sameCycle h]
      exact hL z (by change 0 < 1; decide)
    · apply hU i
      intro j hj
      have he : j = z := Fin.ext (by change _ = 0; omega)
      exact he.symm ▸ h
  · intro h
    refine ⟨⟨?_, fun i _ => h i⟩, fun i _ => h i⟩
    intro i j hi hj _
    exact Fin.ext (by omega)

private theorem weight_congr {R : Type*} [CommRing R] (x q : R) (s t : ℕ)
    (A B : ℕ → Finset ℕ) (U : Finset ℕ) (n : ℕ)
    (h : ∀ σ, Allowed s A U n σ ↔ Allowed t B U n σ) :
    weight x q s A U n = weight x q t B U n := by
  exact ((Equiv.subtypeEquivRight h).sum_comp
    (fun σ => x ^ excedanceCount n σ.val * q ^ cycleQuotientCount σ.val))

private theorem series_zero_congr {R : Type*} [CommRing R] [Algebra ℚ R]
    (x q : R) (A B : ℕ → Finset ℕ) (U : Finset ℕ) :
    series x q 0 A U = series x q 0 B U := by
  ext n
  simp only [series, coeff_mk]
  rw [weight_congr x q 0 0 A B U _ (fun σ =>
    (allowed_zero_iff A U σ).trans (allowed_zero_iff B U σ).symm)]

-- Pointing at the first label gives the differential equation for the unmarked series.
private theorem derivative_unmarked {R : Type*} [CommRing R] [Algebra ℚ R]
    (x q : R) (U : Finset ℕ) :
    PowerSeries.derivative (series x q 0 (fun _ => U) U) =
      (C q * circleSeries x U) * series x q 0 (fun _ => U) U := by
  rw [← series_succ x q 0 (fun _ => U) U]
  ext n
  rw [PowerSeries.coeff_derivative]
  simp only [series, coeff_mk, Nat.zero_add]
  rw [factorial_succ_weight, Nat.add_comm 1 n]
  rw [weight_congr x q 0 1 (fun _ => U) (fun _ => U) U _
    (fun σ => (allowed_zero_iff _ U σ).trans (allowed_one_iff U σ).symm)]

private theorem unmarked_constantCoeff {R : Type*} [CommRing R] [Algebra ℚ R]
    (x q : R) (A : ℕ → Finset ℕ) (U : Finset ℕ) :
    constantCoeff (series x q 0 A U) = 1 := by
  rw [← coeff_zero_eq_constantCoeff]
  simp only [series, coeff_mk, Nat.zero_add, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul]
  have h (σ : Perm (Fin 0)) : Allowed 0 A U 0 σ :=
    (allowed_zero_iff A U σ).mpr (fun i => Fin.elim0 i)
  let a : {σ : Perm (Fin 0) // Allowed 0 A U 0 σ} := ⟨1, h 1⟩
  have : Unique {σ : Perm (Fin 0) // Allowed 0 A U 0 σ} :=
    ⟨⟨a⟩, fun _ => Subsingleton.elim _ _⟩
  have hc : cycleQuotientCount (1 : Perm (Fin 0)) = 0 := by
    rw [cycleQuotientCount_eq]
    simp
  have he : excedanceCount 0 (1 : Perm (Fin 0)) = 0 := by decide
  unfold weight
  rw [Finset.univ_unique, Finset.sum_singleton]
  have hd : (default : {σ : Perm (Fin 0) // Allowed 0 A U 0 σ}).val = 1 :=
    Subsingleton.elim _ _
  rw [hd, he, hc, pow_zero, pow_zero, mul_one]

private theorem unmarked_eq_egf {R : Type*} [CommRing R] [Algebra ℚ R]
    (x q : R) (A : ℕ → Finset ℕ) (U : Finset ℕ) :
    series x q 0 A U = permExcedanceCycleEGF
      (fun n σ => ∀ i : Fin n, (Finset.univ.filter (σ.SameCycle i)).card ∈ U) x q := by
  rw [← iterate_derivative_eq_series]
  simp only [Function.iterate_zero, id_eq]
  ext n
  rw [coeff_permExcedanceCycleEGF, coeff_permExcedanceCycleEGF]
  congr 1
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext σ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, allowed_zero_iff, orbitFinset_fin]

private theorem unmarked_eq_exp {R : Type*} [CommRing R] [Algebra ℚ R]
    (x q : R) (A : ℕ → Finset ℕ) (U : Finset ℕ) (L : PowerSeries R)
    (hL0 : constantCoeff L = 0)
    (hL : subst L (PowerSeries.exp R) = series x 1 0 (fun _ => U) U) :
    series x q 0 A U = subst (C q * L) (PowerSeries.exp R) := by
  rw [series_zero_congr x q A (fun _ => U) U]
  have h₁ := derivative_unmarked x (1 : R) U
  simp only [map_one, one_mul] at h₁
  have h₂ : PowerSeries.derivative (series x 1 0 (fun _ => U) U) =
      PowerSeries.derivative L * series x 1 0 (fun _ => U) U := by
    rw [← hL, PowerSeries.derivative_subst (PowerSeries.HasSubst.of_constantCoeff_zero' hL0),
      PowerSeries.derivative_exp, mul_comm]
  have hunit : IsUnit (series x 1 0 (fun _ => U) U) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, unmarked_constantCoeff]
    exact isUnit_one
  have hD := hunit.mul_right_cancel (h₂.symm.trans h₁)
  apply eq_subst_exp_of_derivative (C q * L)
  · simp [hL0]
  · exact unmarked_constantCoeff _ _ _ _
  · rw [Derivation.leibniz, PowerSeries.derivative_C, smul_eq_mul, smul_eq_mul,
      mul_zero, add_zero, hD]
    exact derivative_unmarked x q U

private theorem circleSeries_singleton {R : Type*} [CommRing R] [Algebra ℚ R]
    (x : R) (r : ℕ) (hr : 2 ≤ r) :
    circleSeries x {r} =
      C x * (C ((((r - 1).factorial : ℚ)⁻¹) •
        ∑ σ : Perm (Fin (r - 1)), x ^ excedanceCount (r - 1) σ) * X ^ (r - 1)) := by
  classical
  have h := circularRCyclePermEGF_eq x r hr
  ext n
  simp only [circleSeries, coeff_mk, coeff_C_mul, coeff_X_pow]
  by_cases hn : n = r - 1
  · subst n
    have hrn : r - 1 + 1 = r := by omega
    have h' := congrArg (coeff (r - 1)) (congrArg (PowerSeries.derivative (R := R)) h)
    rw [PowerSeries.coeff_derivative, PowerSeries.coeff_derivative, coeff_permExcedanceCycleEGF,
      coeff_C_mul_X_pow, ite_eq_left hrn, factorial_succ_weight] at h'
    rw [show (r.factorial : ℚ) = ((r - 1 + 1).factorial : ℚ) by rw [hrn],
      factorial_succ_weight] at h'
    simp only [one_pow, mul_one] at h'
    simp only [ite_true, mul_one, mul_smul_comm]
    rw [← h']
    unfold circleWeight
    congr 1
    symm
    refine Finset.sum_subtype (p := fun σ : Perm (Fin (r - 1 + 1)) =>
      (∀ i k, σ.SameCycle i k) ∧ r - 1 + 1 ∈ ({r} : Finset ℕ)) _ ?_
      (fun σ => x ^ excedanceCount (r - 1 + 1) σ)
    intro σ
    simp [hrn, Nat.lt_of_lt_of_le (by decide : 0 < 2) hr]
  · rw [ite_eq_right hn]
    have hne : n + 1 ∉ ({r} : Finset ℕ) := by
      simp only [Finset.mem_singleton]
      omega
    have : IsEmpty
        {p : Perm (Fin (n + 1)) // (∀ i k, p.SameCycle i k) ∧ n + 1 ∈ ({r} : Finset ℕ)} :=
      ⟨fun p => hne p.property.2⟩
    simp [circleWeight]

/-- The Eulerian monomial associated to a marked cycle of length `r`. -/
private noncomputable def markedMonomial {R : Type*} [CommRing R] [Algebra ℚ R]
    (x : R) (r : ℕ) : PowerSeries R :=
  C ((((r - 1).factorial : ℚ)⁻¹) •
    ∑ σ : Perm (Fin (r - 1)), x ^ excedanceCount (r - 1) σ) * X ^ (r - 1)

private theorem series_prescribed {R : Type*} [CommRing R] [Algebra ℚ R]
    (x q : R) (s : ℕ) (r : ℕ → ℕ) (hr : ∀ i < s, 2 ≤ r i) (U : Finset ℕ) :
    series x q s (fun i => {r i}) U =
      C (q ^ s * x ^ s) * (∏ i ∈ Finset.range s, markedMonomial x (r i)) *
        series x q 0 (fun i => {r i}) U := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [series_succ, ih (fun i hi => hr i (by omega)),
      circleSeries_singleton x (r s) (hr s (by omega)), Finset.prod_range_succ,
      pow_succ, pow_succ]
    simp only [map_mul]
    unfold markedMonomial
    ac_rfl

end Helpers

open Polynomial

/-- **$q$-analogue of the derivative formula for prescribed cycle lengths through the first $s$
points, other cycle lengths in a set $\mathcal{R}$.** Let $R$ be a commutative
$\mathbb{Q}$-algebra, $x, q \in R$, $s \in \mathbb{N}$, $r : \mathbb{N} \to \mathbb{N}$ with
$r(i) \ge 2$ for all $i < s$, and $\mathcal{R}$ a finite set of natural numbers, each at least
$2$. For a permutation $\sigma$ of $\{0, \dots, n-1\}$ let $e(\sigma)$ be the number of $i$ with
$\sigma(i) > i$ and $c(\sigma)$ the number of cycles of $\sigma$, fixed points included, and for
$m \ge 0$ let $A_m(x) = \sum_{\sigma} x^{e(\sigma)}$ over all permutations $\sigma$ of
$\{0, \dots, m-1\}$. Let $B(x,u) = \sum_{n \ge 0} \frac{u^n}{n!} \sum_{\sigma} x^{e(\sigma)}$,
the inner sum over the permutations $\sigma$ of $\{0, \dots, n-1\}$ all of whose cycles (fixed
points included) have length in $\mathcal{R}$. Let
$F(q,x,u) = \sum_{n \ge 0} \frac{u^n}{n!} \sum_{\sigma} x^{e(\sigma)} q^{c(\sigma)}$, the inner
sum over the permutations $\sigma$ of $\{0, \dots, n-1\}$ in which no two distinct points less
than $s$ lie in the same cycle, each point $i < s$ lies in a cycle of length $r(i)$, and every
cycle containing no point less than $s$ has length in $\mathcal{R}$. If $L \in R[[u]]$ has zero
constant term and $\exp(L) = B(x,u)$, where $\exp(G) = \sum_{m \ge 0} G^m/m!$, then the $s$-th
derivative in $u$ is
$$\frac{d^s}{du^s} F(q,x,u) = q^s x^s \Bigl(\prod_{i=0}^{s-1}
\frac{A_{r(i)-1}(x)\, u^{r(i)-1}}{(r(i)-1)!}\Bigr) \exp(qL).$$

Source: Imboa-Navalona Manjaka Rakotoson and Fanja Rakotondrajao, *Associated
Stirling Eulerian Numbers and Their q-Analogues*, Journal of Integer Sequences 28
(2025), Article 25.5.7, Theorem 66 (`jis-2025-25.5.7-thm-66`). -/
public theorem prescribedCycleLengthsInEGF_q_iterate_derivative {R : Type*}
    [CommRing R] [Algebra ℚ R] (x q : R) (s : ℕ) (r : ℕ → ℕ) (hr : ∀ i < s, 2 ≤ r i)
    (ℛ : Finset ℕ) (hℛ : ∀ m ∈ ℛ, 2 ≤ m) (L : PowerSeries R)
    (hL0 : PowerSeries.constantCoeff L = 0)
    (hL : PowerSeries.subst L (PowerSeries.exp R) =
      permExcedanceCycleEGF
        (fun n σ => ∀ i : Fin n, (Finset.univ.filter (σ.SameCycle i)).card ∈ ℛ) x 1) :
    (PowerSeries.derivative (R := R))^[s]
        (permExcedanceCycleEGF
          (fun n σ => (FirstPointsInDistinctCycles s n σ ∧ ∀ i : Fin n, (i : ℕ) < s →
            (Finset.univ.filter (σ.SameCycle i)).card = r i) ∧
            ∀ i : Fin n, (∀ j : Fin n, (j : ℕ) < s → ¬ σ.SameCycle i j) →
              (Finset.univ.filter (σ.SameCycle i)).card ∈ ℛ) x q) =
      PowerSeries.C (q ^ s * x ^ s) *
        (∏ i ∈ Finset.range s,
          PowerSeries.C ((((r i - 1).factorial : ℚ)⁻¹) •
            ∑ σ : Equiv.Perm (Fin (r i - 1)), x ^ excedanceCount (r i - 1) σ) *
            PowerSeries.X ^ (r i - 1)) *
        PowerSeries.subst (PowerSeries.C q * L) (PowerSeries.exp R)
    := by
  have hU : ℛ.filter (fun m => 2 ≤ m) = ℛ := Finset.filter_eq_self.mpr hℛ
  have hExp := unmarked_eq_exp x q (fun i => {r i}) (ℛ.filter (fun m => 2 ≤ m)) L hL0
    (by rwa [hU, unmarked_eq_egf])
  rw [hU] at hExp
  have he : permExcedanceCycleEGF
      (fun n σ => (FirstPointsInDistinctCycles s n σ ∧ ∀ i : Fin n, (i : ℕ) < s →
        (Finset.univ.filter (σ.SameCycle i)).card = r i) ∧
        ∀ i : Fin n, (∀ j : Fin n, (j : ℕ) < s → ¬ σ.SameCycle i j) →
          (Finset.univ.filter (σ.SameCycle i)).card ∈ ℛ) x q =
      permExcedanceCycleEGF (Allowed s (fun i => {r i}) ℛ) x q := by
    ext n
    rw [coeff_permExcedanceCycleEGF, coeff_permExcedanceCycleEGF]
    congr 1
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Allowed, orbitFinset_fin,
      Finset.mem_singleton]
  rw [he, iterate_derivative_eq_series, series_prescribed x q s r hr,
    hExp]
  rfl

end

end MetaMathlibExt
