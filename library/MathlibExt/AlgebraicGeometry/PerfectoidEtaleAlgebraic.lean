/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.PerfectoidEtaleNeighborhoods
public import MathlibExt.AlgebraicGeometry.PerfectoidGenericCopies
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import MathlibExt.AlgebraicGeometry.PerfectoidPointSections
import MathlibExt.AlgebraicGeometry.PerfectoidRationalLocalization
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Multiset

/-!
# Approximation in étale neighbourhoods

At a closed point of an algebraically closed field pair, functions in an étale neighbourhood
are limits of elements algebraic over the image of the base.
-/

noncomputable section
namespace MathlibExt.AlgebraicGeometry.PerfectoidSiteComparison

open CategoryTheory Filter Polynomial
open AffinePerfectoidVSite PerfectoidLocalModels
open MathlibExt.RingTheory.CompleteHuberPairModels
open scoped Topology

variable {p : ℕ} [Fact p.Prime] {L P Q : Affine p} {l : Space p L}

/-- An element lies in the closure of `S` exactly when `S` meets every ball around it. -/
public theorem mem_topologicalClosure_iff (hl : IsClosedPoint L l) (S : Subring L.ring)
    (x : L.ring) : x ∈ S.topologicalClosure ↔
      ∀ r : L.ring, r ≠ 0 → ∃ y ∈ S, l.1.relation.vlt (x - y) r := by
  let _ := hl.1.toField
  let _ := l.1.relation
  change x ∈ closure (S : Set L.ring) ↔ _
  rw [mem_closure_iff]
  constructor
  · intro h r hr
    obtain ⟨y, hy, hy'⟩ := h _ ((l.2.1 r).preimage (show Continuous (fun y ↦ x - y) from
      continuous_const.sub continuous_id)) (by change ¬r ≤ᵥ x - x; rwa [sub_self, hl.2.1])
    exact ⟨y, hy', hy⟩
  · intro h U hU hx
    have ho : {z : L.ring | x - z ∈ U} ∈ 𝓝 0 :=
      (hU.preimage (continuous_const.sub continuous_id)).mem_nhds (by simpa)
    obtain ⟨V, hV, hv⟩ := L.uniform _ ho
    obtain ⟨n, hn⟩ := L.parameter_nilpotent.exists_pow_mem_of_mem_nhds hV
    obtain ⟨y, hy, he⟩ := h _ (pow_ne_zero n L.parameter.ne_zero)
    have hb := (hl.2.2 _).mp ((ValuativeRel.div_vle_one_iff
      (pow_ne_zero n L.parameter.ne_zero)).mpr (show x - y <ᵥ _ from he).vle)
    refine ⟨y, ?_, hy⟩
    have := hv _ hn _ (L.plus_bound hb)
    change x - _ * _ ∈ U at this
    rwa [mul_div_cancel₀ _ (pow_ne_zero n L.parameter.ne_zero), sub_sub_cancel] at this

private lemma inv_closure (hl : IsClosedPoint L l) (S : Subring L.ring) :
    letI := hl.1.toField
    (∀ x ∈ S, x⁻¹ ∈ S) → ∀ x ∈ S.topologicalClosure, x⁻¹ ∈ S.topologicalClosure := by
  let _ := hl.1.toField
  intro hi x hx
  let _ := l.1.relation
  let v := ValuativeRel.valuation L.ring
  by_cases hz : x = 0
  · simp [hz]
  apply (mem_topologicalClosure_iff hl S _).mpr
  intro r hr
  let t := r * x * x
  obtain ⟨s, hs, hsx, hst⟩ : ∃ s : L.ring, s ≠ 0 ∧ v s ≤ v x ∧ v s ≤ v t := by
    rcases le_total (v x) (v t) with h | h
    · exact ⟨x, hz, le_rfl, h⟩
    · exact ⟨t, mul_ne_zero (mul_ne_zero hr hz) hz, h, le_rfl⟩
  obtain ⟨y, hy, he⟩ := (mem_topologicalClosure_iff hl S _).mp hx s hs
  have h := v.vlt_iff_lt.mp he
  have hyx : v y = v x := by simpa using v.map_sub_eq_of_lt_left (h.trans_le hsx)
  have hy0 := v.ne_zero_iff.mp (hyx ▸ v.ne_zero_iff.mpr hz : v y ≠ 0)
  refine ⟨_, hi y hy, v.vlt_iff_lt.mpr ?_⟩
  rw [inv_sub_inv hz hy0, map_div₀, v.map_sub_swap, map_mul, hyx,
    div_lt_iff₀ (mul_pos (v.pos_iff.mpr hz) (v.pos_iff.mpr hz))]
  simpa [t, map_mul, mul_assoc] using h.trans_le hst

private lemma rational_closure (S : Subring L.ring) (hi : ∀ x y : L.ring,
    x ∈ S → x * y = 1 → y ∈ S) (hS : IsClosed (S : Set L.ring)) (D : RationalModel p P)
    (k : L ⟶ D.affine) (h : ∀ x, k.hom (D.map.hom x) ∈ S) (x : D.affine.ring) : k.hom x ∈ S := by
  obtain ⟨u, hu, _⟩ := D.fractions
  apply (hS.preimage k.continuous).closure_subset_iff.mpr _ (D.denseRange_fraction u hu x)
  rintro _ ⟨⟨a, n⟩, rfl⟩
  change k.hom (D.map.hom a * (↑u⁻¹ : D.affine.ring) ^ n) ∈ S
  rw [map_mul, map_pow]
  exact S.mul_mem (h a) (S.pow_mem (hi _ _ (h D.denominator)
    (by rw [← hu, ← map_mul, Units.mul_inv, map_one])) _)

-- In an algebraically closed valued field pair, the closure of the algebraic closure of a subring
-- is integrally closed.
/-- If `L` is algebraically closed, the closure of `algebraicClosure R` is integrally closed. -/
public theorem mem_closure_of_isIntegral (hl : IsClosedPoint L l) (R : Subring L.ring)
    (x : L.ring) :
    letI := hl.1.toField
    IsAlgClosed L.ring →
    IsIntegral (Subalgebra.algebraicClosure R L.ring).toSubring.topologicalClosure x →
    x ∈ (Subalgebra.algebraicClosure R L.ring).toSubring.topologicalClosure := by
  let _ := hl.1.toField
  intro hL hx
  let _ := l.1.relation
  let v := ValuativeRel.valuation L.ring
  let A := Subalgebra.algebraicClosure R L.ring
  let S := A.toSubring.topologicalClosure
  obtain ⟨q, hq, h⟩ := hx
  let n := q.natDegree
  apply (mem_topologicalClosure_iff hl A.toSubring x).mpr
  intro r hr
  by_cases hx : x = 0
  · exact ⟨0, A.toSubring.zero_mem, by rw [hx, sub_zero]; exact ValuativeRel.zero_vlt_iff.mpr hr⟩
  have happ (i : Fin n) : ∃ y : A,
      v (((q.coeff i).val - y.val) * x ^ (i : ℕ)) < v r ^ n := by
    obtain ⟨y, hy, e⟩ := (mem_topologicalClosure_iff hl A.toSubring _).mp (q.coeff i).property _
      (div_ne_zero (pow_ne_zero n hr) (pow_ne_zero (i : ℕ) hx))
    refine ⟨⟨y, hy⟩, ?_⟩
    have h' := v.vlt_iff_lt.mp e
    rw [map_div₀, map_pow, lt_div_iff₀ (v.pos_iff.mpr (pow_ne_zero _ hx))] at h'
    rw [map_mul]
    exact h'
  choose y hy using happ
  let f : Polynomial A := X ^ n + ∑ i : Fin n, C (y i) * X ^ (i : ℕ)
  have hm : f.Monic := monic_X_pow_add (degree_sum_fin_lt y)
  let j := algebraMap A L.ring
  let g := f.map j
  have hg : g.Monic := hm.map j
  have hgdeg : g.natDegree = n := by
    rw [show g = f.map j from rfl, hm.natDegree_map]
    exact natDegree_eq_of_degree_eq_some (by
      rw [show f = _ from rfl, degree_add_eq_left_of_degree_lt (by
        rw [degree_X_pow]; exact degree_sum_fin_lt y), degree_X_pow])
  have hsmall : v (g.eval x) < v r ^ n := by
    have he : (∑ i : Fin n, ((q.coeff i).val - (y i).val) * x ^ (i : ℕ)) = 0 - g.eval x := by
      have hq' : (∑ i : Fin n, (q.coeff i).val * x ^ (i : ℕ)) + x ^ n = 0 := by
        rw [Fin.sum_univ_eq_sum_range (fun i ↦ (q.coeff i).val * x ^ i)]
        rw [eval₂_eq_sum_range, Finset.sum_range_succ, hq.coeff_natDegree, map_one, one_mul] at h
        exact h
      simp only [sub_mul, Finset.sum_sub_distrib]
      have heval : g.eval x = x ^ n + ∑ i : Fin n, (y i).val * x ^ (i : ℕ) := by
        simp [g, f, eval_map, eval₂_finsetSum, j]
      rw [heval, eq_neg_of_add_eq_zero_left hq']
      abel
    have h' := v.map_sum_lt (s := Finset.univ) (pow_ne_zero n (v.ne_zero_iff.mpr hr))
      (fun i _ ↦ hy i)
    rwa [he, zero_sub, v.map_neg] at h'
  by_contra! hbad
  have hsplit := IsAlgClosed.splits g
  have hb (y : L.ring) (hy : y ∈ g.roots) : v r ≤ v (x - y) := by
    have ha : IsAlgebraic A y := ⟨f, hm.ne_zero, by
      rw [← eval_map_algebraMap]; exact (mem_roots hg.ne_zero).mp hy⟩
    have hr' : IsAlgebraic R y := (Algebra.IsAlgebraic.isAlgebraic_iff R A).mpr ha
    exact le_of_not_gt fun h ↦ hbad y hr' (v.vlt_iff_lt.mpr h)
  apply hsmall.not_ge
  rw [hsplit.eval_eq_prod_roots_of_monic hg, map_multiset_prod, Multiset.map_map]
  have h' := Multiset.prod_map_le_prod_map₀ (s := g.roots) (fun _ ↦ v r)
    (fun y ↦ v (x - y)) (fun _ _ ↦ zero_le) hb
  simpa [← hsplit.natDegree_eq_card_roots, hgdeg] using h'

-- Values of functions in étale neighbourhoods at a closed point of an algebraically closed
-- field pair can be approximated to any parameter precision by elements algebraic over the base.
/-- If `L` is algebraically closed, `V.point` takes values near elements algebraic over `P`. -/
public theorem exists_algebraic_near {Q P L : Affine p} {g : Q ⟶ P} {l : Space p L}
    (hl : IsClosedPoint L l) (hL : HasRoots L.ring) (i : L ⟶ Q) (V : EtaleNbhd g)
    (a : V.space.ring) (n : ℕ) :
    ∃ y : L.ring, l.1.relation.vle ((i ≫ V.point).hom a - y)
        ((i ≫ g).hom (P.parameter : P.ring) ^ n) ∧ IsAlgebraic (i ≫ g).hom.range y := by
  let _ := hl.1.toField
  let _ := l.1.relation
  have : IsAlgClosed L.ring := .of_exists_root _ fun q hq hirr ↦ hL q hq hirr.natDegree_pos.ne'
  let f := (i ≫ g).hom
  let R := f.range
  let A := Subalgebra.algebraicClosure R L.ring
  let S := A.toSubring.topologicalClosure
  have hinv (x y : L.ring) (hx : x ∈ S) (he : x * y = 1) : y ∈ S := by
    rw [← inv_eq_of_mul_eq_one_right he]
    exact inv_closure hl A.toSubring (fun _ h ↦ IsAlgebraic.inv_iff.mpr h) _ hx
  obtain ⟨C⟩ := V.etale (spaceMap p (i ≫ V.point) l)
  obtain ⟨b, hb, _⟩ := factor_at_closed hl C.source (i ≫ V.point) C.point
  let d := b ≫ C.identification.hom
  let e : C.cover ⟶ C.target.affine := C.coverMap
  let k : L ⟶ C.cover := d ≫ C.opening.map
  have sq : (C.source.map : C.source.affine ⟶ V.space) ≫ V.toBase =
      C.identification.hom ≫ C.opening.map ≫ e ≫ C.target.map := RingMap.ext _ _ C.square
  have fac : (k ≫ e) ≫ C.target.map = i ≫ g := by
    simp only [k, d, Category.assoc, ← sq]
    rw [← Category.assoc, hb, Category.assoc, V.fac]
  have ht : ∀ z, (k ≫ e).hom z ∈ S := by
    apply rational_closure S hinv A.toSubring.isClosed_topologicalClosure C.target (k ≫ e)
    intro z
    change ((k ≫ e) ≫ C.target.map).hom z ∈ S
    rw [fac]
    exact A.toSubring.le_topologicalClosure (A.algebraMap_mem (f.rangeRestrict z))
  have hk (z : C.cover.ring) : k.hom z ∈ S := by
    let : Algebra C.target.affine.ring C.cover.ring := e.hom.toAlgebra
    have : Module.Finite C.target.affine.ring C.cover.ring := C.finite_etale.1
    apply mem_closure_of_isIntegral hl R _ ‹IsAlgClosed L.ring›
    exact IsIntegral.map_of_comp_eq ((k ≫ e).hom.codRestrict S ht) k.hom rfl
      (Algebra.IsIntegral.isIntegral z)
  have ha : (i ≫ V.point).hom a ∈ S := by
    have h' : d ≫ C.identification.inv ≫ C.source.map = i ≫ V.point := by
      simp only [d, Category.assoc, Iso.hom_inv_id_assoc, hb]
    rw [← h']
    exact rational_closure S hinv A.toSubring.isClosed_topologicalClosure C.opening d hk _
  obtain ⟨y, hy, he⟩ := (mem_topologicalClosure_iff hl A.toSubring _).mp ha _
    (pow_ne_zero n (P.parameter.isUnit.map f).ne_zero)
  exact ⟨y, (show _ <ᵥ _ from he).vle, hy⟩

end MathlibExt.AlgebraicGeometry.PerfectoidSiteComparison
