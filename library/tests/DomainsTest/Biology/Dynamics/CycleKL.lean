/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.CycleKL
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Tests for the cycle-KL decomposition

The reversible pair has concentrations away from equilibrium and nonzero entropy rates.
A directed three-cycle exercises the decomposition for a nonsymmetric generator.
-/

open Finset
open scoped ENNReal

namespace MathlibExtTest.Biology.Dynamics.CycleKL

open MathlibExt.Biology.Dynamics.ComplexBalanced

private def reversible : ReactionNetwork Unit Bool where
  src r _ := if r then 1 else 0
  prod r _ := if r then 0 else 1

private noncomputable instance : Fintype reversible.complexes := Fintype.ofFinite _

private def reference : Unit → ℝ := fun _ => 1

private def concentration : Unit → ℝ := fun _ => 2

private lemma concentration_pos (s : Unit) : 0 < concentration s := by
  norm_num [concentration]

private lemma reversible_balanced : reversible.IsComplexBalanced (fun _ => 1) reference := by
  intro z
  classical
  rw [sum_filter, sum_filter, Fintype.sum_bool, Fintype.sum_bool]
  simp only [ReactionNetwork.rate, reference, one_pow, prod_const_one, mul_one, reversible,
    Bool.false_eq_true, ite_false, ite_true]
  exact add_comm _ _

private noncomputable def reversibleGenerator :=
  reversible.descaledAdjacency (fun _ => 1) reference

private lemma reversible_symmetric : reversibleGenerator.transpose = reversibleGenerator := by
  ext i j
  change reversibleGenerator j i = reversibleGenerator i j
  by_cases h : i = j
  · rw [h]
  · unfold reversibleGenerator ReactionNetwork.descaledAdjacency
    rw [Fintype.sum_bool, Fintype.sum_bool]
    have hi (r : Bool) : ¬ (reversible.src r = i.val ∧ i = j) := fun hr => h hr.2
    have hj (r : Bool) : ¬ (reversible.src r = j.val ∧ j = i) := fun hr => h hr.2.symm
    simp only [hi, hj, ite_false, sub_zero]
    simp [ReactionNetwork.rate, reference, reversible, and_comm, add_comm]

private lemma reversibleGenerator_ne_zero : reversibleGenerator ≠ 0 := by
  let i : reversible.complexes := ⟨reversible.src false, Or.inl ⟨false, rfl⟩⟩
  let j : reversible.complexes := ⟨reversible.prod false, Or.inr ⟨false, rfl⟩⟩
  have h : reversibleGenerator j i = 1 := by
    norm_num [reversibleGenerator, ReactionNetwork.descaledAdjacency, ReactionNetwork.rate,
      reference, Fintype.sum_bool, reversible, i, j, Subtype.ext_iff, funext_iff]
  intro hz
  rw [hz] at h
  exact zero_ne_one h

local notation "reversibleDecomposition" =>
  (exists_cycle_kl_decomposition reversible (fun _ => 1) reference
    (fun _ => zero_lt_one) (fun _ => zero_lt_one) reversible_balanced)

example :
    (∀ i, ∑ j, reversibleGenerator j i = 0) ∧ (∀ j, ∑ i, reversibleGenerator j i = 0) :=
  ⟨reversibleDecomposition.1, reversibleDecomposition.2.1⟩

private noncomputable def activity := reversible.complexActivity reference concentration

-- The nonzero generator forces at least one cycle. Its two shifts give finite KL terms.
example :
    ∃ (V : Finset reversible.complexes) (σ : Equiv.Perm reversible.complexes) (w : ℝ),
      let Z := ∑ i ∈ V, activity i
      0 < w ∧ V.Nonempty ∧ V.card = 2 ∧ σ.IsCycleOn (↑V : Set reversible.complexes) ∧
      (∀ i ∉ V, σ i = i) ∧ (∀ i ∈ V, reversible.Reacts i.val (σ i).val) ∧
      0 < Z ∧ (∀ i ∈ V, 0 < cycleProbability V activity i) ∧
      (∑ i, cycleProbability V activity i) = 1 ∧
      (∀ τ : Equiv.Perm reversible.complexes, τ = σ ∨ τ = σ.symm →
        cycleKL V activity τ ≠ ⊤ ∧
        (∑ i ∈ V, activity i * Real.log (activity i / activity (τ i))) =
          Z * (cycleKL V activity τ).toReal) ∧
      -(w * Z * (cycleKL V activity σ).toReal) ≤ 0 ∧
      0 ≤ w * Z * (cycleKL V activity σ.symm).toReal := by
  classical
  obtain ⟨m, V, σ, w, hw, hcycle, hA, htwo, hrates⟩ := reversibleDecomposition.2.2.2.2
  have hm : 0 < m := by
    by_contra h
    have hm0 : m = 0 := by omega
    subst m
    exact reversibleGenerator_ne_zero (hA.trans (by simp))
  let α : Fin m := ⟨0, hm⟩
  obtain ⟨hcard, hcyc, hfix, hedge⟩ := hcycle α
  obtain ⟨hZ, hp, hsum, hf, hr, hlogf, hlogr, hrel, hesc⟩ :=
    (hrates concentration concentration_pos).2.1 α
  refine ⟨V α, σ α, w α, hw α, card_pos.mp (zero_lt_two.trans_le hcard),
    htwo reversible_symmetric α, hcyc, hfix, hedge, hZ, hp, hsum, ?_, hrel, hesc⟩
  intro τ hτ
  rcases hτ with rfl | rfl
  · exact ⟨hf, hlogf⟩
  · exact ⟨hr, hlogr⟩

private noncomputable def relaxation :=
  reversible.helmholtzRate (fun _ => 1) reference concentration

private noncomputable def escape :=
  ∑ s, (Real.log (concentration s) - Real.log (reference s)) *
    reversible.escapeField (fun _ => 1) reference concentration s

-- Both expansions agree termwise with the signs of the corresponding total rates.
example :
    ∃ (m : ℕ) (V : Fin m → Finset reversible.complexes)
      (σ : Fin m → Equiv.Perm reversible.complexes) (w : Fin m → ℝ),
      let Z := fun α => ∑ i ∈ V α, activity i
      (∑ α, w α * ∑ i ∈ V α, activity i * Real.log (activity i / activity (σ α i))) =
        (∑ α, w α * Z α * (cycleKL (V α) activity (σ α)).toReal) ∧
      (∑ α, w α * ∑ i ∈ V α, activity i * Real.log (activity i / activity ((σ α).symm i))) =
        (∑ α, w α * Z α * (cycleKL (V α) activity (σ α).symm).toReal) ∧
      relaxation ≤ 0 ∧ 0 ≤ escape ∧ escape = -relaxation := by
  obtain ⟨m, V, σ, w, _, _, _, _, hrates⟩ := reversibleDecomposition.2.2.2.2
  obtain ⟨_, _, hlog, hkl, hrel, hlog', hkl', hesc, hopp⟩ :=
    hrates concentration concentration_pos
  exact ⟨m, V, σ, w, neg_inj.mp (hlog.symm.trans hkl), hlog'.symm.trans hkl', hrel, hesc,
    hopp reversible_symmetric⟩

private lemma reversible_relaxation_field (s : Unit) :
    reversible.massActionField (fun _ => 1) concentration s = -1 := by
  norm_num [ReactionNetwork.massActionField, concentration, Fintype.sum_bool, reversible]

private lemma reversible_escape_field (s : Unit) :
    reversible.escapeField (fun _ => 1) reference concentration s = 1 := by
  obtain ⟨_, _, _, _, _, _, _, _, hrates⟩ := reversibleDecomposition.2.2.2.2
  have hf := (hrates concentration concentration_pos).1 s
  have hentry (i j : reversible.complexes) : reversibleGenerator i j = reversibleGenerator j i :=
    congrFun (congrFun reversible_symmetric j) i
  change reversible.massActionField (fun _ => 1) concentration s =
    ∑ j, (j.val s : ℝ) * ∑ i, reversibleGenerator j i * activity i at hf
  change -(∑ j, (j.val s : ℝ) * ∑ i, reversibleGenerator i j * activity i) = 1
  calc
    _ = -(∑ j, (j.val s : ℝ) * ∑ i, reversibleGenerator j i * activity i) := by
      congr 1
      exact sum_congr rfl fun j _ => congrArg ((j.val s : ℝ) * ·)
        (sum_congr rfl fun i _ => congrArg (· * activity i) (hentry i j))
    _ = _ := by rw [← hf, reversible_relaxation_field, neg_neg]

private noncomputable def entropy (c : Unit → ℝ) :=
  ReactionNetwork.pseudoHelmholtz reference c + ∑ s, reference s

example :
    HasDerivAt (fun t : ℝ => entropy (fun _ => 2 - t)) (-Real.log 2) 0 ∧
    HasDerivAt (fun t : ℝ => entropy (fun _ => 2 + t)) (Real.log 2) 0 := by
  let x (t : ℝ) (_ : Unit) := 2 - t
  let y (t : ℝ) (_ : Unit) := 2 + t
  have hx : x 0 = concentration := by funext s; norm_num [x, concentration]
  have hy : y 0 = concentration := by funext s; norm_num [y, concentration]
  have hxd : HasDerivAt x (reversible.massActionField (fun _ => 1) (x 0)) 0 := by
    rw [hx, hasDerivAt_pi]
    intro s
    rw [reversible_relaxation_field]
    simpa [x] using (hasDerivAt_id (0 : ℝ)).const_sub 2
  have hyd : HasDerivAt y (reversible.escapeField (fun _ => 1) reference (y 0)) 0 := by
    rw [hy, hasDerivAt_pi]
    intro s
    rw [reversible_escape_field]
    simpa [y] using (hasDerivAt_id (0 : ℝ)).const_add 2
  constructor
  · have hd := reversibleDecomposition.2.2.1 x 0 hxd (hx.symm ▸ concentration_pos)
    rw [hx] at hd
    simpa [entropy, x, ReactionNetwork.helmholtzRate, concentration, reference,
      reversible_relaxation_field] using hd
  · have hd := reversibleDecomposition.2.2.2.1 y 0 hyd (hy.symm ▸ concentration_pos)
    rw [hy] at hd
    simpa [entropy, y, concentration, reference, reversible_escape_field] using hd

private def directed : ReactionNetwork Unit (Fin 3) where
  src r _ := r.val
  prod r _ := (r + 1).val

private noncomputable instance : Fintype directed.complexes := Fintype.ofFinite _

private lemma directed_balanced : directed.IsComplexBalanced (fun _ => 1) reference := by
  intro z
  classical
  rw [sum_filter, sum_filter, Fin.sum_univ_three, Fin.sum_univ_three]
  norm_num [ReactionNetwork.rate, reference, directed, Fin.val_add]
  ac_rfl

private lemma directed_no_reverse {y z : Unit → ℕ} (h : directed.Reacts y z)
    (h' : directed.Reacts z y) : False := by
  obtain ⟨r, hsrc, hprod⟩ := h
  obtain ⟨r', hsrc', hprod'⟩ := h'
  have hr : r + 1 = r' := Fin.ext (congrFun (hprod.trans hsrc'.symm) ())
  have he : r' + 1 = r := Fin.ext (congrFun (hprod'.trans hsrc.symm) ())
  have he' : r + (1 + 1) = r + 0 := by rw [← add_assoc, hr, he, add_zero]
  exact (by decide : (1 + 1 : Fin 3) ≠ 0) (add_left_cancel he')

private noncomputable def directedGenerator :=
  directed.descaledAdjacency (fun _ => 1) reference

example :
    directedGenerator.transpose ≠ directedGenerator ∧
      ∃ (m : ℕ) (V : Fin m → Finset directed.complexes)
        (σ : Fin m → Equiv.Perm directed.complexes) (w : Fin m → ℝ),
        0 < m ∧ (∀ α, 3 ≤ (V α).card) ∧
          directedGenerator = ∑ α, w α • cycleAdjacency (V α) (σ α) := by
  let i : directed.complexes := ⟨directed.src 0, Or.inl ⟨0, rfl⟩⟩
  let j : directed.complexes := ⟨directed.prod 0, Or.inr ⟨0, rfl⟩⟩
  have hji : directedGenerator j i = 1 := by
    unfold directedGenerator ReactionNetwork.descaledAdjacency
    rw [Fin.sum_univ_three]
    norm_num [ReactionNetwork.rate, reference, directed, i, j, Subtype.ext_iff, funext_iff,
      Fin.val_add]
  have hij : directedGenerator i j = 0 := by
    unfold directedGenerator ReactionNetwork.descaledAdjacency
    rw [Fin.sum_univ_three]
    norm_num [ReactionNetwork.rate, reference, directed, i, j, Subtype.ext_iff, funext_iff,
      Fin.val_add]
  refine ⟨fun h => ?_, ?_⟩
  · have hentry : directedGenerator j i = directedGenerator i j :=
      congrFun (congrFun h i) j
    rw [hji, hij] at hentry
    exact one_ne_zero hentry
  · obtain ⟨m, V, σ, w, _, hcycle, hA, _, _⟩ :=
      (exists_cycle_kl_decomposition directed (fun _ => 1) reference
        (fun _ => zero_lt_one) (fun _ => zero_lt_one) directed_balanced).2.2.2.2
    refine ⟨m, V, σ, w, ?_, ?_, hA⟩
    · by_contra h
      have hm0 : m = 0 := by omega
      subst m
      have hz : directedGenerator = 0 := hA.trans (by simp)
      rw [hz] at hji
      exact zero_ne_one hji
    · intro α
      obtain ⟨hcard, hcyc, _, hedge⟩ := hcycle α
      by_contra h
      have htwo : (V α).card = 2 := by omega
      obtain ⟨v, hv⟩ := card_pos.mp (zero_lt_two.trans_le hcard)
      have hround := hcyc.pow_card_apply hv
      rw [htwo, pow_two, Equiv.Perm.mul_apply] at hround
      have hv' : σ α v ∈ V α := hcyc.apply_mem_iff.mpr hv
      have hback := hedge (σ α v) hv'
      rw [hround] at hback
      exact directed_no_reverse (hedge v hv) hback

private def selfReaction : ReactionNetwork Unit Unit where
  src _ _ := 1
  prod _ _ := 1

private noncomputable instance : Fintype selfReaction.complexes := Fintype.ofFinite _

-- A self-reaction alone forces the empty cycle family and zero entropy rates.
example :
    selfReaction.helmholtzRate (fun _ => 1) reference concentration = 0 ∧
      (∑ s, (Real.log (concentration s) - Real.log (reference s)) *
        selfReaction.escapeField (fun _ => 1) reference concentration s) = 0 := by
  have hcb : selfReaction.IsComplexBalanced (fun _ => 1) reference := fun _ => rfl
  obtain ⟨m, V, _, _, _, hcycle, _, _, hrates⟩ :=
    (exists_cycle_kl_decomposition selfReaction (fun _ => 1) reference
      (fun _ => zero_lt_one) (fun _ => zero_lt_one) hcb).2.2.2.2
  have hval (v : selfReaction.complexes) : v.val = fun _ => 1 := by
    rcases v.property with ⟨r, hr⟩ | ⟨r, hr⟩ <;> exact hr.symm
  have hsize : Fintype.card selfReaction.complexes ≤ 1 :=
    Fintype.card_le_one_iff.mpr fun u v => Subtype.ext ((hval u).trans (hval v).symm)
  have hm : m = 0 := by
    by_contra hn
    let α : Fin m := ⟨0, Nat.pos_of_ne_zero hn⟩
    have hV : (V α).card ≤ Fintype.card selfReaction.complexes := card_le_univ _
    have hmin := (hcycle α).1
    omega
  subst m
  obtain ⟨_, _, _, hrel, _, _, hesc, _, _⟩ := hrates concentration concentration_pos
  exact ⟨hrel.trans (by simp), hesc.trans (by simp)⟩

end MathlibExtTest.Biology.Dynamics.CycleKL
