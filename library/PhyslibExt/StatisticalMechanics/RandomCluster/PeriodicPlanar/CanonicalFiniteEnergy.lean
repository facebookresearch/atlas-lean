/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.StatisticalMechanics.RandomCluster.InfiniteFiniteEnergy
public import PhyslibExt.StatisticalMechanics.RandomCluster.PeriodicPlanar.CanonicalErgodicity

/-!
# Finite energy for the buffered infinite-volume FK measures

For `0 < p < 1` and `q ≥ 1`, opening or closing any edge, or inserting any finite edge pattern,
maps the buffered infinite-volume random-cluster measure to an absolutely continuous measure.

## i. Overview

In the finite-volume FK measure on a buffered box, the conditional probability that an edge is open
or closed given all other edges is bounded below by a constant `cFE p q > 0`. This gives
`cFE p q · μ(setOpen e ⁻¹' S) ≤ μ(S)` for cylinder events at every finite volume, the bound passes
to the weak limits, and a monotone-class argument extends it to all measurable sets. Hence the maps
`setOpen e`, `setClosed e`, and `setPattern I eta` push the measure to an absolutely continuous one,
which is the finite-energy property used by Burton–Keane.
`freeBufferedInfiniteVolume_hasFiniteEnergy`, `wiredBufferedInfiniteVolume_hasFiniteEnergy`, and
`freeBufferedInfiniteVolume_setPattern_absolutelyContinuous` are proved unconditionally, with only
`0 < p < 1` and `1 ≤ q`.

## ii. Key results

- `PeriodicGraph.freeBufferedInfiniteVolume_setPattern_absolutelyContinuous` : inserting a finite
  edge pattern maps the free limit to an absolutely continuous measure.
- `PeriodicGraph.freeBufferedInfiniteVolume_hasFiniteEnergy` : the free buffered infinite-volume FK
  measure has finite energy.
- `PeriodicGraph.wiredBufferedInfiniteVolume_hasFiniteEnergy` : the wired buffered infinite-volume
  FK measure has finite energy.

## iii. Table of contents

- A. Restriction commutes with opening and closing edges
- B. Single-edge bounds in finite volume
- C. Single-edge bounds in infinite volume
- D. Absolute continuity and finite energy

## iv. References

- G. Grimmett, *The Random-Cluster Model*, Springer (2006).
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal StatMech

set_option linter.unusedSectionVars false

namespace StatMech.FK.PeriodicPlanar

variable {V : Type*} [Countable V] [DecidableEq V]

/-! ## A. Restriction commutes with opening and closing edges -/

omit [Countable V] in
lemma PeriodicGraph.bufferedRestrictLE_setOpen
    (P : PeriodicGraph V) {N m : Nat} (hNm : N <= m)
    (e : Sym2 (P.BufferedVertex N))
    (omega : ConfigSpace (Sym2 (P.BufferedVertex m))) :
    P.bufferedRestrictLE hNm
        (setOpen (Sym2.map (P.bufferedVertexInclLE hNm) e) omega) =
      setOpen e (P.bufferedRestrictLE hNm omega) := by
  exact Function.update_comp_eq_of_injective omega
    (Sym2.map.injective (P.bufferedVertexInclLE hNm).injective) e true

omit [Countable V] in
lemma PeriodicGraph.bufferedRestrict_setOpen
    (P : PeriodicGraph V) (N : Nat)
    (e : Sym2 (P.BufferedVertex N))
    (omega : ConfigSpace (Sym2 V)) :
    P.bufferedRestrict N
        (setOpen (P.edgeIncl (P.bufferedRadius N) e) omega) =
      setOpen e (P.bufferedRestrict N omega) := by
  exact Function.update_comp_eq_of_injective omega
    (P.edgeIncl_injective (P.bufferedRadius N)) e true

omit [Countable V] in
lemma PeriodicGraph.bufferedRestrictLE_setClosed
    (P : PeriodicGraph V) {N m : Nat} (hNm : N <= m)
    (e : Sym2 (P.BufferedVertex N))
    (omega : ConfigSpace (Sym2 (P.BufferedVertex m))) :
    P.bufferedRestrictLE hNm
        (setClosed (Sym2.map (P.bufferedVertexInclLE hNm) e) omega) =
      setClosed e (P.bufferedRestrictLE hNm omega) := by
  exact Function.update_comp_eq_of_injective omega
    (Sym2.map.injective (P.bufferedVertexInclLE hNm).injective) e false

omit [Countable V] in
lemma PeriodicGraph.bufferedRestrict_setClosed
    (P : PeriodicGraph V) (N : Nat)
    (e : Sym2 (P.BufferedVertex N))
    (omega : ConfigSpace (Sym2 V)) :
    P.bufferedRestrict N
        (setClosed (P.edgeIncl (P.bufferedRadius N) e) omega) =
      setClosed e (P.bufferedRestrict N omega) := by
  exact Function.update_comp_eq_of_injective omega
    (P.edgeIncl_injective (P.bufferedRadius N)) e false

/-! ## B. Single-edge bounds in finite volume -/

omit [Countable V] in
private lemma PeriodicGraph.bufferedRestrictLE_setPattern_singleton
    (P : PeriodicGraph V) {N m : ℕ} (hNm : N ≤ m)
    (e : Sym2 (P.BufferedVertex N)) (b : Bool)
    (omega : ConfigSpace (Sym2 (P.BufferedVertex m))) :
    P.bufferedRestrictLE hNm
        (setPattern {Sym2.map (P.bufferedVertexInclLE hNm) e} (fun _ => b) omega) =
      Function.update (P.bufferedRestrictLE hNm omega) e b := by
  funext x
  have hinj := Sym2.map.injective (P.bufferedVertexInclLE hNm).injective
  simp [PeriodicGraph.bufferedRestrictLE, setPattern, hinj.eq_iff, Function.update_apply]

lemma PeriodicGraph.freeBufferedMeasure_singleOpen_preimage_bound
    (P : PeriodicGraph V) {N m : Nat} (hNm : N <= m)
    {p q : Real} (hp : 0 < p) (hp1 : p < 1) (hq : 1 <= q)
    (e : Sym2 (P.BufferedVertex N))
    (S : Set (ConfigSpace (Sym2 (P.BufferedVertex N)))) :
    cFE p q *
        (P.freeBufferedMeasure m hp hp1 (zero_lt_one.trans_le hq) : Measure _).real
          (P.bufferedCylinder N (setOpen e ⁻¹' S)) <=
      (P.freeBufferedMeasure m hp hp1 (zero_lt_one.trans_le hq) : Measure _).real
        (P.bufferedCylinder N S) := by
  have hbound := cFE_pow_mul_bcPreimage_le_event (P.bufferedGraph m) ⊥ hp hp1 hq
    {Sym2.map (P.bufferedVertexInclLE hNm) e} (fun _ => true) (P.bufferedRestrictLE hNm ⁻¹' S)
  simpa only [P.freeBufferedMeasure_real_cylinder hNm, Finset.card_singleton, pow_one,
    bcProb_bot_eq_fkProb, Set.preimage_preimage, P.bufferedRestrictLE_setPattern_singleton,
    setOpen] using hbound

lemma PeriodicGraph.wiredBufferedMeasure_singleOpen_preimage_bound
    (P : PeriodicGraph V) {N m : Nat} (hNm : N <= m)
    {p q : Real} (hp : 0 < p) (hp1 : p < 1) (hq : 1 <= q)
    (e : Sym2 (P.BufferedVertex N))
    (S : Set (ConfigSpace (Sym2 (P.BufferedVertex N)))) :
    cFE p q *
        (P.wiredBufferedMeasure m hp hp1 (zero_lt_one.trans_le hq) : Measure _).real
          (P.bufferedCylinder N (setOpen e ⁻¹' S)) <=
      (P.wiredBufferedMeasure m hp hp1 (zero_lt_one.trans_le hq) : Measure _).real
        (P.bufferedCylinder N S) := by
  have hbound := cFE_pow_mul_bcPreimage_le_event (P.bufferedGraph m)
    (Lattice.boundaryCliqueGraph (P.bufferedBoundary m)) hp hp1 hq
    {Sym2.map (P.bufferedVertexInclLE hNm) e} (fun _ => true) (P.bufferedRestrictLE hNm ⁻¹' S)
  simpa only [P.wiredBufferedMeasure_real_cylinder hNm, Finset.card_singleton, pow_one,
    bcProb_clique_eq_wiredFkProb, Set.preimage_preimage, P.bufferedRestrictLE_setPattern_singleton,
    setOpen] using hbound

/-! ## C. Single-edge bounds in infinite volume -/

lemma PeriodicGraph.freeBufferedInfiniteVolume_singleOpen_cylinder_bound
    (P : PeriodicGraph V) (N : Nat)
    {p q : Real} (hp : 0 < p) (hp1 : p < 1) (hq : 1 <= q)
    (e : Sym2 (P.BufferedVertex N))
    (S : Set (ConfigSpace (Sym2 (P.BufferedVertex N)))) :
    cFE p q *
        (P.freeBufferedInfiniteVolume hp hp1 (zero_lt_one.trans_le hq) : Measure _).real
          (P.bufferedCylinder N (setOpen e ⁻¹' S)) <=
      (P.freeBufferedInfiniteVolume hp hp1 (zero_lt_one.trans_le hq) : Measure _).real
        (P.bufferedCylinder N S) := by
  have hpre := (P.freeBufferedMeasure_weakConverges hp hp1 hq).tendsto_real_of_isClopen
    (P.bufferedCylinder_isClopen N (setOpen e ⁻¹' S))
  have hbase := (P.freeBufferedMeasure_weakConverges hp hp1 hq).tendsto_real_of_isClopen
    (P.bufferedCylinder_isClopen N S)
  have hc : Tendsto (fun _ : Nat => cFE p q) atTop (nhds (cFE p q)) :=
    tendsto_const_nhds
  apply le_of_tendsto_of_tendsto (hc.mul hpre) hbase
  filter_upwards [eventually_ge_atTop N] with m hm
  exact P.freeBufferedMeasure_singleOpen_preimage_bound hm hp hp1 hq e S

lemma PeriodicGraph.wiredBufferedInfiniteVolume_singleOpen_cylinder_bound
    (P : PeriodicGraph V) (N : Nat)
    {p q : Real} (hp : 0 < p) (hp1 : p < 1) (hq : 1 <= q)
    (e : Sym2 (P.BufferedVertex N))
    (S : Set (ConfigSpace (Sym2 (P.BufferedVertex N)))) :
    cFE p q *
        (P.wiredBufferedInfiniteVolume hp hp1
          (zero_lt_one.trans_le hq) : Measure _).real
          (P.bufferedCylinder N (setOpen e ⁻¹' S)) <=
      (P.wiredBufferedInfiniteVolume hp hp1
        (zero_lt_one.trans_le hq) : Measure _).real
        (P.bufferedCylinder N S) := by
  have hpre :=
    (P.wiredBufferedMeasure_weakConverges hp hp1 hq).tendsto_real_of_isClopen
      (P.bufferedCylinder_isClopen N (setOpen e ⁻¹' S))
  have hbase :=
    (P.wiredBufferedMeasure_weakConverges hp hp1 hq).tendsto_real_of_isClopen
      (P.bufferedCylinder_isClopen N S)
  have hc : Tendsto (fun _ : Nat => cFE p q) atTop (nhds (cFE p q)) :=
    tendsto_const_nhds
  apply le_of_tendsto_of_tendsto (hc.mul hpre) hbase
  filter_upwards [eventually_ge_atTop N] with m hm
  exact P.wiredBufferedMeasure_singleOpen_preimage_bound hm hp hp1 hq e S

lemma PeriodicGraph.freeBufferedMeasure_singleClosed_preimage_bound
    (P : PeriodicGraph V) {N m : Nat} (hNm : N <= m)
    {p q : Real} (hp : 0 < p) (hp1 : p < 1) (hq : 1 <= q)
    (e : Sym2 (P.BufferedVertex N))
    (S : Set (ConfigSpace (Sym2 (P.BufferedVertex N)))) :
    cFE p q *
        (P.freeBufferedMeasure m hp hp1 (zero_lt_one.trans_le hq) : Measure _).real
          (P.bufferedCylinder N (setClosed e ⁻¹' S)) <=
      (P.freeBufferedMeasure m hp hp1 (zero_lt_one.trans_le hq) : Measure _).real
        (P.bufferedCylinder N S) := by
  have hbound := cFE_pow_mul_bcPreimage_le_event (P.bufferedGraph m) ⊥ hp hp1 hq
    {Sym2.map (P.bufferedVertexInclLE hNm) e} (fun _ => false) (P.bufferedRestrictLE hNm ⁻¹' S)
  simpa only [P.freeBufferedMeasure_real_cylinder hNm, Finset.card_singleton, pow_one,
    bcProb_bot_eq_fkProb, Set.preimage_preimage, P.bufferedRestrictLE_setPattern_singleton,
    setClosed] using hbound

lemma PeriodicGraph.freeBufferedInfiniteVolume_singleClosed_cylinder_bound
    (P : PeriodicGraph V) (N : Nat)
    {p q : Real} (hp : 0 < p) (hp1 : p < 1) (hq : 1 <= q)
    (e : Sym2 (P.BufferedVertex N))
    (S : Set (ConfigSpace (Sym2 (P.BufferedVertex N)))) :
    cFE p q *
        (P.freeBufferedInfiniteVolume hp hp1 (zero_lt_one.trans_le hq) : Measure _).real
          (P.bufferedCylinder N (setClosed e ⁻¹' S)) <=
      (P.freeBufferedInfiniteVolume hp hp1 (zero_lt_one.trans_le hq) : Measure _).real
        (P.bufferedCylinder N S) := by
  have hpre := (P.freeBufferedMeasure_weakConverges hp hp1 hq).tendsto_real_of_isClopen
    (P.bufferedCylinder_isClopen N (setClosed e ⁻¹' S))
  have hbase := (P.freeBufferedMeasure_weakConverges hp hp1 hq).tendsto_real_of_isClopen
    (P.bufferedCylinder_isClopen N S)
  have hc : Tendsto (fun _ : Nat => cFE p q) atTop (nhds (cFE p q)) :=
    tendsto_const_nhds
  apply le_of_tendsto_of_tendsto (hc.mul hpre) hbase
  filter_upwards [eventually_ge_atTop N] with m hm
  exact P.freeBufferedMeasure_singleClosed_preimage_bound hm hp hp1 hq e S

omit [Countable V] in
private lemma PeriodicGraph.exists_bufferedCylinder_with_edge
    (P : PeriodicGraph V) (e : Sym2 V) {C : Set (ConfigSpace (Sym2 V))}
    (hC : C ∈ measurableCylinders (fun _ : Sym2 V => Bool)) :
    ∃ (N : ℕ) (eb : Sym2 (P.BufferedVertex N)) (T : Set (ConfigSpace (Sym2 (P.BufferedVertex N)))),
      P.edgeIncl (P.bufferedRadius N) eb = e ∧ P.bufferedCylinder N T = C := by
  rw [mem_measurableCylinders] at hC
  obtain ⟨s, S, _, rfl⟩ := hC
  obtain ⟨N, hN⟩ := P.exists_bufferedLevel_edges (insert e s)
  obtain ⟨eb, hebe⟩ := hN e (Finset.mem_insert_self e s)
  exact ⟨N, eb, _, hebe, (P.fullCylinder_eq_bufferedCylinder N s S
    (fun x hx => hN x (Finset.mem_insert_of_mem hx))).symm⟩

lemma PeriodicGraph.freeBufferedInfiniteVolume_singleOpen_fullCylinder_bound
    (P : PeriodicGraph V) {p q : Real}
    (hp : 0 < p) (hp1 : p < 1) (hq : 1 <= q)
    (e : Sym2 V) (C : Set (ConfigSpace (Sym2 V)))
    (hC : C ∈ measurableCylinders (fun _ : Sym2 V => Bool)) :
    cFE p q *
        (P.freeBufferedInfiniteVolume hp hp1 (zero_lt_one.trans_le hq) : Measure _).real
          (setOpen e ⁻¹' C) <=
      (P.freeBufferedInfiniteVolume hp hp1 (zero_lt_one.trans_le hq) : Measure _).real C := by
  obtain ⟨N, eb, T, rfl, rfl⟩ := P.exists_bufferedCylinder_with_edge e hC
  simpa only [PeriodicGraph.bufferedCylinder, Set.preimage_preimage, P.bufferedRestrict_setOpen]
    using P.freeBufferedInfiniteVolume_singleOpen_cylinder_bound N hp hp1 hq eb T

lemma PeriodicGraph.wiredBufferedInfiniteVolume_singleOpen_fullCylinder_bound
    (P : PeriodicGraph V) {p q : Real}
    (hp : 0 < p) (hp1 : p < 1) (hq : 1 <= q)
    (e : Sym2 V) (C : Set (ConfigSpace (Sym2 V)))
    (hC : C ∈ measurableCylinders (fun _ : Sym2 V => Bool)) :
    cFE p q *
        (P.wiredBufferedInfiniteVolume hp hp1
          (zero_lt_one.trans_le hq) : Measure _).real (setOpen e ⁻¹' C) <=
      (P.wiredBufferedInfiniteVolume hp hp1
        (zero_lt_one.trans_le hq) : Measure _).real C := by
  obtain ⟨N, eb, T, rfl, rfl⟩ := P.exists_bufferedCylinder_with_edge e hC
  simpa only [PeriodicGraph.bufferedCylinder, Set.preimage_preimage, P.bufferedRestrict_setOpen]
    using P.wiredBufferedInfiniteVolume_singleOpen_cylinder_bound N hp hp1 hq eb T

lemma PeriodicGraph.freeBufferedInfiniteVolume_singleClosed_fullCylinder_bound
    (P : PeriodicGraph V) {p q : Real}
    (hp : 0 < p) (hp1 : p < 1) (hq : 1 <= q)
    (e : Sym2 V) (C : Set (ConfigSpace (Sym2 V)))
    (hC : C ∈ measurableCylinders (fun _ : Sym2 V => Bool)) :
    cFE p q *
        (P.freeBufferedInfiniteVolume hp hp1 (zero_lt_one.trans_le hq) : Measure _).real
          (setClosed e ⁻¹' C) <=
      (P.freeBufferedInfiniteVolume hp hp1 (zero_lt_one.trans_le hq) : Measure _).real C := by
  obtain ⟨N, eb, T, rfl, rfl⟩ := P.exists_bufferedCylinder_with_edge e hC
  simpa only [PeriodicGraph.bufferedCylinder, Set.preimage_preimage, P.bufferedRestrict_setClosed]
    using P.freeBufferedInfiniteVolume_singleClosed_cylinder_bound N hp hp1 hq eb T

/-! ## D. Absolute continuity and finite energy -/

lemma PeriodicGraph.freeBufferedInfiniteVolume_setOpen_absolutelyContinuous
    (P : PeriodicGraph V) {p q : Real}
    (hp : 0 < p) (hp1 : p < 1) (hq : 1 <= q) (e : Sym2 V) :
    (P.freeBufferedInfiniteVolume hp hp1 (zero_lt_one.trans_le hq) : Measure _).map
        (setOpen e) ≪
      (P.freeBufferedInfiniteVolume hp hp1 (zero_lt_one.trans_le hq) : Measure _) := by
  let mu : Measure (ConfigSpace (Sym2 V)) :=
    P.freeBufferedInfiniteVolume hp hp1 (zero_lt_one.trans_le hq)
  apply map_absolutelyContinuous_of_real_preimage_bound mu
    (setOpen e) (measurable_setOpen e) (cFE p q) (cFE_pos hp hp1 hq)
  intro A hA
  exact pattern_bound_of_cylinders mu (setOpen e) (measurable_setOpen e)
    (cFE p q) (cFE_pos hp hp1 hq).le
    (P.freeBufferedInfiniteVolume_singleOpen_fullCylinder_bound hp hp1 hq e) A hA

lemma PeriodicGraph.wiredBufferedInfiniteVolume_setOpen_absolutelyContinuous
    (P : PeriodicGraph V) {p q : Real}
    (hp : 0 < p) (hp1 : p < 1) (hq : 1 <= q) (e : Sym2 V) :
    (P.wiredBufferedInfiniteVolume hp hp1
      (zero_lt_one.trans_le hq) : Measure _).map (setOpen e) ≪
      (P.wiredBufferedInfiniteVolume hp hp1
        (zero_lt_one.trans_le hq) : Measure _) := by
  let mu : Measure (ConfigSpace (Sym2 V)) :=
    P.wiredBufferedInfiniteVolume hp hp1 (zero_lt_one.trans_le hq)
  apply map_absolutelyContinuous_of_real_preimage_bound mu
    (setOpen e) (measurable_setOpen e) (cFE p q) (cFE_pos hp hp1 hq)
  intro A hA
  exact pattern_bound_of_cylinders mu (setOpen e) (measurable_setOpen e)
    (cFE p q) (cFE_pos hp hp1 hq).le
    (P.wiredBufferedInfiniteVolume_singleOpen_fullCylinder_bound
      hp hp1 hq e) A hA

lemma PeriodicGraph.freeBufferedInfiniteVolume_setClosed_absolutelyContinuous
    (P : PeriodicGraph V) {p q : Real}
    (hp : 0 < p) (hp1 : p < 1) (hq : 1 <= q) (e : Sym2 V) :
    (P.freeBufferedInfiniteVolume hp hp1 (zero_lt_one.trans_le hq) : Measure _).map
        (setClosed e) ≪
      (P.freeBufferedInfiniteVolume hp hp1 (zero_lt_one.trans_le hq) : Measure _) := by
  let mu : Measure (ConfigSpace (Sym2 V)) :=
    P.freeBufferedInfiniteVolume hp hp1 (zero_lt_one.trans_le hq)
  apply map_absolutelyContinuous_of_real_preimage_bound mu
    (setClosed e) (measurable_setClosed e) (cFE p q) (cFE_pos hp hp1 hq)
  intro A hA
  exact pattern_bound_of_cylinders mu (setClosed e) (measurable_setClosed e)
    (cFE p q) (cFE_pos hp hp1 hq).le
    (P.freeBufferedInfiniteVolume_singleClosed_fullCylinder_bound hp hp1 hq e) A hA

/-- Inserting a finite edge pattern maps the free buffered infinite-volume FK measure to an
absolutely continuous measure. Assumes `0 < p < 1` and `q ≥ 1`. -/
lemma PeriodicGraph.freeBufferedInfiniteVolume_setPattern_absolutelyContinuous
    (P : PeriodicGraph V) {p q : Real}
    (hp : 0 < p) (hp1 : p < 1) (hq : 1 <= q)
    (I : Finset (Sym2 V)) (eta : ConfigSpace ↥I) :
    (P.freeBufferedInfiniteVolume hp hp1 (zero_lt_one.trans_le hq) : Measure _).map
        (setPattern I eta) ≪
      (P.freeBufferedInfiniteVolume hp hp1 (zero_lt_one.trans_le hq) : Measure _) := by
  exact setPattern_absolutelyContinuous_of_single
    (P.freeBufferedInfiniteVolume hp hp1 (zero_lt_one.trans_le hq) : Measure _)
    (fun e => P.freeBufferedInfiniteVolume_setOpen_absolutelyContinuous hp hp1 hq e)
    (fun e => P.freeBufferedInfiniteVolume_setClosed_absolutelyContinuous hp hp1 hq e)
    I eta

omit [Countable V] in
lemma forceOpenFinset_insert (e : Sym2 V) (F : Finset (Sym2 V)) :
    forceOpenFinset (insert e F) = setOpen e ∘ forceOpenFinset F := by
  funext omega x
  by_cases hxe : x = e
  · subst x
    simp [forceOpenFinset]
  · change forceOpenFinset (insert e F) omega x =
      setOpen e (forceOpenFinset F omega) x
    rw [setOpen_of_ne hxe]
    simp only [forceOpenFinset, Finset.mem_insert]
    by_cases hxF : x ∈ F <;> simp [hxe, hxF]

omit [Countable V] in
lemma hasFiniteEnergy_of_singleOpen
    (mu : Measure (ConfigSpace (Sym2 V)))
    (hone : ∀ e : Sym2 V, mu.map (setOpen e) ≪ mu) :
    HasFiniteEnergy mu := by
  intro F
  induction F using Finset.induction with
  | empty =>
      have hempty : forceOpenFinset (∅ : Finset (Sym2 V)) = id := by
        funext omega x
        simp [forceOpenFinset]
      rw [hempty, Measure.map_id]
  | @insert e F he ih =>
      have hmap := ih.map (measurable_setOpen e)
      have htrans := hmap.trans (hone e)
      rw [Measure.map_map (measurable_setOpen e)
        (measurable_forceOpenFinset F)] at htrans
      rwa [← forceOpenFinset_insert e F] at htrans

/-- For `0 < p < 1` and `q ≥ 1`, the free buffered infinite-volume FK measure has finite energy. -/
lemma PeriodicGraph.freeBufferedInfiniteVolume_hasFiniteEnergy
    (P : PeriodicGraph V) {p q : Real}
    (hp : 0 < p) (hp1 : p < 1) (hq : 1 <= q) :
    HasFiniteEnergy
      (P.freeBufferedInfiniteVolume hp hp1 (zero_lt_one.trans_le hq) :
        Measure (ConfigSpace (Sym2 V))) := by
  apply hasFiniteEnergy_of_singleOpen (V := V)
    (P.freeBufferedInfiniteVolume hp hp1 (zero_lt_one.trans_le hq) :
      Measure (ConfigSpace (Sym2 V)))
  intro e
  exact P.freeBufferedInfiniteVolume_setOpen_absolutelyContinuous hp hp1 hq e

/-- For `0 < p < 1` and `q ≥ 1`, the wired buffered infinite-volume FK measure has finite energy. -/
lemma PeriodicGraph.wiredBufferedInfiniteVolume_hasFiniteEnergy
    (P : PeriodicGraph V) {p q : Real}
    (hp : 0 < p) (hp1 : p < 1) (hq : 1 <= q) :
    HasFiniteEnergy
      (P.wiredBufferedInfiniteVolume hp hp1 (zero_lt_one.trans_le hq) :
        Measure (ConfigSpace (Sym2 V))) := by
  apply hasFiniteEnergy_of_singleOpen (V := V)
    (P.wiredBufferedInfiniteVolume hp hp1 (zero_lt_one.trans_le hq) :
      Measure (ConfigSpace (Sym2 V)))
  intro e
  exact P.wiredBufferedInfiniteVolume_setOpen_absolutelyContinuous hp hp1 hq e

end StatMech.FK.PeriodicPlanar
