/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Internal.UniversalBundleObstruction.PencilMultiplicity
public import MathlibExt.LinearAlgebra.Internal.UniversalBundleObstruction.PencilDisplacement

@[expose] public noncomputable section

/-!
# Equality cases at the special pencil
-/

namespace MathlibExt.LinearAlgebra.SectionPencil.Internal

open Module

universe u
variable {k K V : Type u} [Field k] [Field K] [Algebra k K]
  [AddCommGroup V] [Module k V] [Module K V] [IsScalarTower k K V] {n : ℕ}

-- Injection of the special kernel.
def graphMap (b : K) : V →ₗ[K] V × V :=
  ((-b) • (LinearMap.id : V →ₗ[K] V)).prod LinearMap.id

-- A section in the special kernel in a fixed multiplicity direction.
def special (b : K) : (Fin n → k) →ₗ[k] V →ₗ[K] (Fin n → V × V) where
  toFun w := LinearMap.pi fun i ↦ w i • graphMap b
  map_add' x y := by ext v i <;> simp [add_smul]
  map_smul' a x := by ext v i <;> simp [mul_smul]

-- Coordinates of the special kernel.
def second (K V : Type u) [Field K] [AddCommGroup V] [Module K V]
    (i : Fin n) : (Fin n → V × V) →ₗ[K] V :=
  (LinearMap.snd K V V).comp (LinearMap.proj i)

-- Special columns are weighted vectors in the graph of multiplication by `-b`.
private theorem special_apply (b : K) (w : Fin n → k) (x : V) :
    special b w x = weighted w (graphMap b x) := rfl

-- The two components of a special column.
theorem special_apply' (b : K) (w : Fin n → k) (x : V) (i : Fin n) :
    special b w x i = (-(b • (w i • x)), w i • x) := by
  change (w i • ((-b) • x), w i • x) = _
  rw [neg_smul, smul_neg, smul_comm]

-- The copy of the section space in each coordinate at the special parameter.
def graphSpace (P : Submodule k V) (b : K) : Submodule k (V × V) :=
  P.map ((graphMap b).restrictScalars k)

-- Membership in the special graph is read on the second component.
theorem mem_graphSpace {P : Submodule k V} {b : K} {y : V × V} :
    y ∈ graphSpace P b ↔ y.2 ∈ P ∧ y.1 + b • y.2 = 0 := by
  constructor
  · rintro ⟨v, hv, rfl⟩
    refine ⟨hv, ?_⟩
    change (-b) • v + b • v = 0
    rw [neg_smul, neg_add_cancel]
  · rintro ⟨hv, hy⟩
    refine ⟨y.2, hv, Prod.ext ?_ rfl⟩
    change (-b) • y.2 = y.1
    rw [neg_smul, ← eq_neg_of_add_eq_zero_left hy]

variable {P : Submodule k V} {b : K} {U : Submodule k (Fin n → V × V)}
  {R : Submodule K (Fin n → V × V)}

-- A limiting pair with the critical dimension ratio.
structure Tight (P : Submodule k V) (b : K) (U : Submodule k (Fin n → V × V))
    (R : Submodule K (Fin n → V × V)) : Prop where
  stable : Expands K P
  graph : ∀ x ∈ U, ∀ i, x i ∈ graphSpace P b
  incl : ∀ x ∈ U, x ∈ R
  dim : finrank k P * finrank K R ≤ finrank K V * finrank k U

-- Coordinates of a critical pair form a subspace of a sum of copies.
theorem Tight.copies (t : Tight P b U R) : Copies P (second K V) U R where
  incl := t.incl
  maps := fun x hx i ↦ (mem_graphSpace.mp (t.graph x hx i)).1
  separates := by
    intro x hx h
    funext i
    have he : (x i).2 = 0 := h i
    have hg := (mem_graphSpace.mp (t.graph x hx i)).2
    rw [he, smul_zero, add_zero] at hg
    exact Prod.ext hg he

variable [FiniteDimensional K V] [FiniteDimensional k U] [FiniteDimensional k P]

omit [FiniteDimensional k P] in
-- There is no room for any extra rank in a critical pair.
private theorem Tight.span_eq (t : Tight P b U R) : Submodule.span K
    (U : Set (Fin n → V × V)) = R := by
  let S := Submodule.span K (U : Set (Fin n → V × V))
  have h : Copies P (second K V) U S :=
    { t.copies with incl := fun _ hx ↦ Submodule.subset_span hx }
  exact Submodule.eq_of_le_of_finrank_le (Submodule.span_le.mpr fun x hx ↦ t.incl x hx)
    (Nat.le_of_mul_le_mul_left (t.dim.trans (h.bound t.stable)) t.stable.pos)

variable [IsAlgClosed k]

-- Projecting a critical pair along any section functional gives a multiplicity direction.
private theorem Tight.polar (t : Tight P b U R) (φ : V →ₗ[k] k) (x : Fin n → V × V) (hx : x ∈ U) :
    (fun i ↦ φ (x i).2) ∈ directions P U (special b) := by
  intro v
  obtain ⟨y, hy, h⟩ := t.copies.polar t.stable t.dim φ v.val v.property x hx
  have he : special b (fun i ↦ φ (x i).2) v.val = y := by
    funext i
    have h1 : (y i).2 = φ (x i).2 • v.val := h i
    rw [special_apply', ← h1]
    exact Prod.ext (eq_neg_of_add_eq_zero_left (mem_graphSpace.mp (t.graph y hy i)).2).symm rfl
  exact he.symm ▸ hy

-- A row annihilating the multiplicity space annihilates the whole limiting span.
theorem Tight.contract_eq_zero (t : Tight P b U R) (q : Fin n → k)
    (hq : ∀ w ∈ directions P U (special b), ∑ i,
      q i * w i = 0) : R ≤ LinearMap.ker (contract K q) := by
  rw [← t.span_eq]
  apply Submodule.span_le.mpr
  intro x hx
  have hy : (∑ i, q i • (x i).2) = 0 := by
    apply (forall_dual_apply_eq_zero_iff k _).mp
    intro φ
    rw [map_sum]
    simp only [map_smul, smul_eq_mul]
    exact hq _ (t.polar φ x hx)
  have hgraph : contract K q x ∈ graphSpace P b := by
    change (∑ i, q i • x i) ∈ graphSpace P b
    exact (graphSpace P b).sum_mem fun i _ ↦ (graphSpace P b).smul_mem _ (t.graph x hx i)
  have hy' : (contract K q x).2 = 0 := by
    change (∑ i, q i • x i).2 = 0
    simpa only [Prod.snd_sum, Prod.smul_snd] using hy
  have hx' := (mem_graphSpace.mp hgraph).2
  rw [hy', smul_zero, add_zero] at hx'
  exact Prod.ext hx' hy'

omit [Algebra k K] [IsScalarTower k K V] [FiniteDimensional K V] [IsAlgClosed k] in
private theorem exists_test (h : Expands K P) : ∃ x : P, ∃ φ : V →ₗ[k] k, φ x.val = 1 := by
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show P ≠ ⊥ from fun he ↦ h.pos.ne' (Submodule.finrank_eq_zero.mpr he))
  obtain ⟨φ, hφ⟩ := not_forall.mp ((forall_dual_apply_eq_zero_iff k v).not.mpr hv0)
  exact ⟨⟨v, hv⟩, (φ v)⁻¹ • φ, inv_mul_cancel₀ hφ⟩

-- A displacement in the special kernel comes from moving the multiplicity subspace.
theorem Tight.vertical (t : Tight P b U R) (E : P →ₗ[k] (Fin n → V × V))
    (hE : ∀ v i, E v i ∈ graphSpace P b)
    (F : V →ₗ[K] (Fin n → V × V)) (hF : ∀ v : P, E v - F v.val ∈ R) :
    ∃ w : Fin n → k, ∀ v : P, E v + special b w v.val ∈ U := by
  let W := directions P U (special b)
  obtain ⟨x, φ, hφ⟩ := exists_test t.stable
  let z := fun i ↦ φ (E x i).2
  refine ⟨-z, fun v ↦ ?_⟩
  have hw : ∀ w ∈ W, ∀ u ∈ graphSpace P b, weighted w u ∈ U := by
    rintro w h u ⟨y, hy, rfl⟩
    exact h (⟨y, hy⟩ : P)
  have : FiniteDimensional k (graphSpace P b) := by unfold graphSpace; infer_instance
  refine mem_of_contract (K := K) W U hw _ (fun i ↦ ?_) (fun q hq ↦ ?_)
  · apply (graphSpace P b).add_mem (hE v i)
    exact (graphSpace P b).smul_mem (-z i) (show graphMap b v.val ∈ graphSpace P b from
      ⟨v.val, v.property, rfl⟩)
  · let A := (contract K q).comp F
    have he (y : P) : contract K q (E y) = A y.val := by
      have h := t.contract_eq_zero q hq (hF y)
      rw [LinearMap.mem_ker, map_sub] at h
      exact sub_eq_zero.mp h
    have hm (y : P) : A y.val ∈ graphSpace P b := by
      rw [← he]
      change (∑ i, q i • E y i) ∈ graphSpace P b
      exact (graphSpace P b).sum_mem fun i _ ↦ (graphSpace P b).smul_mem _ (hE y i)
    obtain ⟨c, hc⟩ := t.stable.schur ((LinearMap.snd K V V).comp A)
      (fun y hy ↦ (mem_graphSpace.mp (hm ⟨y, hy⟩)).1)
    have hz : (∑ i, q i * z i) = c := by
      have hc' : (A x.val).2 = c • x.val := hc x.val x.property
      rw [← he] at hc'
      have hd := congrArg φ hc'
      change φ (∑ i, q i • E x i).2 = φ (c • x.val) at hd
      simpa only [Prod.snd_sum, Prod.smul_snd, map_sum, map_smul, hφ, smul_eq_mul, mul_one] using hd
    have ha : A v.val = c • graphMap b v.val := by
      have hc' : (A v.val).2 = c • v.val := hc _ v.property
      refine Prod.ext ?_ hc'
      change (A v.val).1 = c • ((-b) • v.val)
      rw [eq_neg_of_add_eq_zero_left (mem_graphSpace.mp (hm v)).2, hc', neg_smul, smul_neg,
        smul_comm c b]
    rw [map_add, he, ha, special_apply, contract_weighted]
    simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, hz, neg_smul, add_neg_cancel]

-- The multiplicity space of a nonzero critical pair is nonzero.
theorem Tight.directions_ne_bot (t : Tight P b U R) (hU : U ≠ ⊥) :
    directions P U (special b) ≠ (⊥ : Submodule k (Fin n → k)) := by
  obtain ⟨w, hw, h⟩ := t.copies.line t.stable t.dim hU
  have hmem : w ∈ directions P U (special b) := by
    intro v
    obtain ⟨y, hy, he⟩ := h v.val v.property
    have he' : special b w v.val = y := by
      funext i
      have h1 : (y i).2 = w i • v.val := he i
      rw [special_apply', ← h1]
      exact Prod.ext (eq_neg_of_add_eq_zero_left (mem_graphSpace.mp (t.graph y hy i)).2).symm rfl
    exact he'.symm ▸ hy
  exact fun h0 ↦ hw ((Submodule.mem_bot k).mp (h0 ▸ hmem))

omit [FiniteDimensional k U] [FiniteDimensional k P] [IsAlgClosed k] in
-- In less than full rank the multiplicity space is proper.
theorem Tight.directions_ne_top (t : Tight P b U R) (hr : finrank K R < n * finrank K V) :
    directions P U (special b) ≠ (⊤ : Submodule k (Fin n → k)) := by
  classical
  intro htop
  let π := (LinearMap.pi (second (n := n) K V)).domRestrict R
  have hm : ∀ w : Fin n → k, ∀ x : V, weighted w x ∈ LinearMap.range π := by
    intro w x
    have hw : w ∈ directions P U (special b) := by rw [htop]; trivial
    have h1 : Submodule.span K (P : Set V) ≤ R.comap (special b w) :=
      Submodule.span_le.mpr (fun v hv ↦ t.incl _ (hw ⟨v, hv⟩))
    have hx : x ∈ Submodule.span K (P : Set V) := by rw [t.stable.full]; trivial
    exact ⟨⟨_, h1 hx⟩, rfl⟩
  have hf : LinearMap.range π = ⊤ := by
    apply top_unique
    intro x _
    have he : ∑ i : Fin n, weighted (Pi.single i (1 : k)) (x i) = x := by
      ext j
      simp [Finset.sum_apply, weighted, Pi.single_apply, ite_smul]
    rw [← he]
    exact (LinearMap.range π).sum_mem (fun i _ ↦ hm _ _)
  have hb := π.finrank_range_le
  rw [hf, finrank_top, finrank_pi_fintype] at hb
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hb
  exact hr.not_ge hb

end MathlibExt.LinearAlgebra.SectionPencil.Internal
