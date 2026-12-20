/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame

import Mathlib.Geometry.Manifold.Algebra.Structures

/-!
# Local frames and local trivialisations of vector bundles

Let `V → M` be a `C^n` vector bundle whose model fiber `F` is finite-dimensional over a complete
nontrivially normed field `𝕜`. Mathlib constructs a `C^n` local frame from a local trivialisation
and a basis of `F` (`Bundle.Trivialization.localFrame`,
`Bundle.Trivialization.isLocalFrameOn_localFrame_baseSet`). This file goes the other way and
also completes partial frames.

* Completion: every linearly independent family of vectors in one fiber `V x` is part of the
  values at `x` of a `C^n` local frame on a neighbourhood of `x`
  (`exists_isLocalFrameOn_apply_eq`), and a family of sections that is `C^n` near `p` and
  linearly independent at `p` is part of a `C^n` local frame on a neighbourhood of `p`
  (`exists_isLocalFrameOn_extend`).
* From frames to trivialisations: a local frame `s` on an open set `U`, indexed like a basis
  `b` of `F`, defines a trivialisation `IsLocalFrameOn.trivialization` with base set `U`,
  sending `s i x` to `(x, b i)`. It is linear on fibers and, when the frame is `C^n`, it is
  `C^n` on its source and its inverse is `C^n` on its target
  (`IsLocalFrameOn.contMDiffOn_trivialization`,
  `IsLocalFrameOn.contMDiffOn_trivialization_symm`).
* A global frame thus gives a `C^n` diffeomorphism of the total space with `M × F` over `M`
  (`IsLocalFrameOn.diffeomorphProd`).

The smoothness of the trivialisation is checked at each point against the trivialisation of the
bundle's atlas there: in it, the coefficients of a vector in the frame are given by Cramer's rule
in terms of the matrix of the frame, whose determinant does not vanish. The constructed
trivialisation is not claimed to belong to the bundle's `trivializationAtlas`, which is data
chosen with the bundle.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics 218,
  Springer, 2013, Proposition 10.15 (a), (b), Proposition 10.19 and Corollary 10.20.
* Adapted from a Lean formalization by Tsutomu Okano (toskua).
-/

@[expose] public section

open Bundle Filter Function Module Matrix Set

open scoped Topology Bundle Manifold ContDiff

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle 𝕜 F V]
  {n : ℕ∞ω} {ι : Type*} {s : ι → (x : M) → V x} {U : Set M} {x : M}

/-! ### Auxiliary linear algebra -/

omit [CompleteSpace 𝕜] in
/-- A linearly independent family in `F` is part of a basis of `F` indexed by
`Fin (finrank 𝕜 F)`. -/
private theorem exists_basis_fin_extend {κ : Type*} {w : κ → F} (hw : LinearIndependent 𝕜 w) :
    ∃ (b : Basis (Fin (finrank 𝕜 F)) 𝕜 F) (f : κ ↪ Fin (finrank 𝕜 F)), ∀ i, b (f i) = w i := by
  classical
  let W := Submodule.span 𝕜 (Set.range w)
  obtain ⟨C, hC⟩ := W.exists_isCompl
  let b₀ := ((Basis.span hw).prod (Basis.ofVectorSpace 𝕜 C)).map
    (Submodule.prodEquivOfIsCompl W C hC)
  let eq := b₀.indexEquiv (Module.finBasis 𝕜 F)
  refine ⟨b₀.reindex eq, ⟨eq ∘ Sum.inl, eq.injective.comp Sum.inl_injective⟩, fun i ↦ ?_⟩
  simp [b₀]

omit [CompleteSpace 𝕜] in
/-- The determinant of a square matrix of scalar functions which are `C^n` within `w` at `x`
is `C^n` within `w` at `x`. -/
private theorem contMDiffWithinAt_det_of_entries {N : Type*} [TopologicalSpace N]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] {H' : Type*} [TopologicalSpace H']
    {J : ModelWithCorners 𝕜 E' H'} [ChartedSpace H' N] {κ : Type*} [Fintype κ] [DecidableEq κ]
    {A : N → Matrix κ κ 𝕜} {w : Set N} {y : N}
    (hA : ∀ p q, ContMDiffWithinAt J 𝓘(𝕜) n (fun z ↦ A z p q) w y) :
    ContMDiffWithinAt J 𝓘(𝕜) n (fun z ↦ (A z).det) w y := by
  simp_rw [det_apply]
  refine ContMDiffWithinAt.sum fun σ _ ↦ ?_
  have hprod : ContMDiffWithinAt J 𝓘(𝕜) n (fun z ↦ ∏ r, A z (σ r) r) w y :=
    ContMDiffWithinAt.prod fun r _ ↦ hA _ _
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
  · simpa [h] using hprod
  · simpa [h] using hprod.neg

omit [CompleteSpace 𝕜] in
/-- Cramer's rule with variable coefficients: if `A z` and `c z` depend on `z` through scalar
functions that are `C^n` at `y`, and `det (A y) ≠ 0`, then each entry
`cramer (A z) (c z) j / det (A z)` of the solution of `A z * v = c z` is `C^n` at `y`. -/
private theorem contMDiffAt_cramer_div_det {N : Type*} [TopologicalSpace N]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] {H' : Type*} [TopologicalSpace H']
    {J : ModelWithCorners 𝕜 E' H'} [ChartedSpace H' N] {κ : Type*} [Fintype κ] [DecidableEq κ]
    {A : N → Matrix κ κ 𝕜} {c : N → κ → 𝕜} {y : N}
    (hA : ∀ p q, ContMDiffAt J 𝓘(𝕜) n (fun z ↦ A z p q) y)
    (hc : ∀ p, ContMDiffAt J 𝓘(𝕜) n (fun z ↦ c z p) y) (hdet : (A y).det ≠ 0) (j : κ) :
    ContMDiffAt J 𝓘(𝕜) n (fun z ↦ cramer (A z) (c z) j / (A z).det) y := by
  simp_rw [← contMDiffWithinAt_univ] at hA hc ⊢
  have hnum : ContMDiffWithinAt J 𝓘(𝕜) n (fun z ↦ cramer (A z) (c z) j) univ y := by
    simp_rw [cramer_apply]
    refine contMDiffWithinAt_det_of_entries fun p q ↦ ?_
    by_cases hq : q = j
    · subst hq
      simpa [updateCol_apply] using hc p
    · simpa [updateCol_apply, hq] using hA p q
  exact hnum.div₀ (contMDiffWithinAt_det_of_entries hA) hdet

/-- The matrix whose `j`-th column holds the coordinates in the basis `b` of the vector `s j x`
read in the trivialisation `e`. -/
private def frameCoordMatrix (e : Trivialization F (π F V)) (s : ι → (x : M) → V x)
    (b : Basis ι 𝕜 F) (x : M) : Matrix ι ι 𝕜 :=
  Matrix.of fun p j ↦ b.repr (e ⟨x, s j x⟩).2 p

omit [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F] in
private theorem frameMatrix_eq_toMatrix (e : Trivialization F (π F V))
    [MemTrivializationAtlas e] (hxe : x ∈ e.baseSet) (s : ι → (x : M) → V x)
    (b : Basis ι 𝕜 F) :
    frameCoordMatrix e s b x = b.toMatrix fun j ↦ e.linearEquivAt 𝕜 x hxe (s j x) := by
  ext p j
  simp [frameCoordMatrix, Basis.toMatrix_apply, Trivialization.linearEquivAt_apply]

omit [CompleteSpace 𝕜] in
/-- If the matrix of a family of vectors of the fiber over `x` is invertible, the family is a
basis of that fiber. -/
private theorem isBasis_of_det_frameMatrix_ne_zero [Fintype ι] [DecidableEq ι]
    (e : Trivialization F (π F V))
    [MemTrivializationAtlas e] (hxe : x ∈ e.baseSet) (s : ι → (x : M) → V x)
    (b : Basis ι 𝕜 F) (h : (frameCoordMatrix e s b x).det ≠ 0) :
    LinearIndependent 𝕜 (s · x) ∧ ⊤ ≤ Submodule.span 𝕜 (Set.range (s · x)) := by
  let Φ := e.linearEquivAt 𝕜 x hxe
  have hdet : IsUnit (b.det fun j ↦ Φ (s j x)) := by
    rw [Basis.det_apply, ← frameMatrix_eq_toMatrix e hxe s b]
    exact h.isUnit
  have hli : LinearIndependent 𝕜 (s · x) :=
    LinearIndependent.of_comp Φ.toLinearMap ((b.is_basis_iff_det).2 hdet).1
  have : FiniteDimensional 𝕜 (V x) := Module.Finite.equiv Φ.symm
  refine ⟨hli, (hli.span_eq_top_of_card_eq_finrank' ?_).ge⟩
  rw [Φ.finrank_eq, finrank_eq_card_basis b]

namespace IsLocalFrameOn

omit [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F] [VectorBundle 𝕜 F V] in
/-- The coefficients of a combination of frame vectors are its scalars. -/
private theorem coeff_sum_smul [Fintype ι] (hs : IsLocalFrameOn I F n s U) (hx : x ∈ U)
    (c : ι → 𝕜) (i : ι) : hs.coeff i x (∑ j, c j • s j x) = c i := by
  have h : (∑ j, c j • s j x) = ∑ j, c j • hs.toBasisAt hx j := by simp
  rw [h]
  simp only [IsLocalFrameOn.coeff, hx, dite_true, Basis.coord_apply, Basis.repr_sum_self]

omit [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F] [VectorBundle 𝕜 F V] in
/-- A vector of the fiber is the combination of the frame vectors with its coefficients. -/
private theorem sum_coeff_smul [Fintype ι] (hs : IsLocalFrameOn I F n s U) (hx : x ∈ U)
    (v : V x) : ∑ i, hs.coeff i x v • s i x = v := by
  simpa [IsLocalFrameOn.coeff, hx] using (hs.toBasisAt hx).sum_repr v

omit [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F] in
/-- In a trivialisation, the matrix of a local frame is invertible, and Cramer's rule gives the
coefficients of a vector in the frame. -/
private theorem det_frameMatrix_ne_zero_and_coeff_eq [Fintype ι] [DecidableEq ι]
    (hs : IsLocalFrameOn I F n s U) (b : Basis ι 𝕜 F) (e : Trivialization F (π F V))
    [MemTrivializationAtlas e] (hxU : x ∈ U) (hxe : x ∈ e.baseSet) :
    (frameCoordMatrix e s b x).det ≠ 0 ∧ ∀ (v : V x) (i : ι),
      hs.coeff i x v = cramer (frameCoordMatrix e s b x) ⇑(b.repr (e ⟨x, v⟩).2) i /
        (frameCoordMatrix e s b x).det := by
  let Φ := e.linearEquivAt 𝕜 x hxe
  let β : Basis ι 𝕜 F := (hs.toBasisAt hxU).map Φ
  have hA : frameCoordMatrix e s b x = b.toMatrix β := by
    rw [frameMatrix_eq_toMatrix e hxe]
    congr 1
    ext j
    simp [β, Φ]
  have hdet : IsUnit (frameCoordMatrix e s b x).det := by
    rw [hA]
    let := b.invertibleToMatrix β
    exact isUnit_det_of_invertible _
  refine ⟨hdet.ne_zero, fun v i ↦ ?_⟩
  have hc : ⇑(b.repr (e ⟨x, v⟩).2) = frameCoordMatrix e s b x *ᵥ β.repr (Φ v) := by
    rw [hA, Basis.toMatrix_mulVec_repr]
    rfl
  have hcoeff : hs.coeff i x v = β.repr (Φ v) i := by
    simp [IsLocalFrameOn.coeff, hxU, β, Basis.map_repr]
  rw [hcoeff, hc, cramer_eq_adjugate_mulVec, mulVec_mulVec, adjugate_mul, smul_mulVec,
    one_mulVec, Pi.smul_apply, smul_eq_mul, mul_div_cancel_left₀ _ hdet.ne_zero]

end IsLocalFrameOn

/-- The entries of the matrix of a family of sections that are `C^n` within `w` at `x` are `C^n`
within `w` at `x`. -/
private theorem contMDiffWithinAt_frameMatrix_apply [ContMDiffVectorBundle n F V I]
    (e : Trivialization F (π F V)) [MemTrivializationAtlas e] {w : Set M}
    (hxe : x ∈ e.baseSet) (hs : ∀ j, CMDiffAt[w] n (T% (s j)) x) (b : Basis ι 𝕜 F) (p j : ι) :
    ContMDiffWithinAt I 𝓘(𝕜) n (fun y ↦ frameCoordMatrix e s b y p j) w x := by
  have hrepr : ContMDiff 𝓘(𝕜, F) 𝓘(𝕜) n (fun v : F ↦ b.repr v p) :=
    (LinearMap.toContinuousLinearMap (b.coord p)).contMDiff
  exact hrepr.contMDiffAt.comp_contMDiffWithinAt x
    ((e.contMDiffWithinAt_section_iff w hxe).1 (hs j))

/-! ### Completing linearly independent families to local frames -/

omit [CompleteSpace 𝕜] in
/-- Let `V` be a `C^n` vector bundle whose model fiber `F` is finite-dimensional over a
nontrivially normed field. For every linearly independent family `v : κ → V x` of vectors in the
fiber over `x`, there are an open neighbourhood `U` of `x`, a `C^n` local frame
`s : Fin (finrank 𝕜 F) → Π y, V y` of `V` on `U` and an injective map
`f : κ ↪ Fin (finrank 𝕜 F)` such that `s (f i) x = v i` for every `i`. -/
theorem exists_isLocalFrameOn_apply_eq [ContMDiffVectorBundle n F V I] {κ : Type*} (x : M)
    {v : κ → V x} (hv : LinearIndependent 𝕜 v) :
    ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ ∃ (s : Fin (finrank 𝕜 F) → (y : M) → V y)
      (f : κ ↪ Fin (finrank 𝕜 F)), IsLocalFrameOn I F n s U ∧ ∀ i, s (f i) x = v i := by
  let e := trivializationAt F V x
  have hxe : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  let Φ := e.linearEquivAt 𝕜 x hxe
  obtain ⟨b, f, hb⟩ := exists_basis_fin_extend (hv.map' Φ.toLinearMap Φ.ker)
  refine ⟨e.baseSet, e.open_baseSet, hxe, e.localFrame b, f,
    e.isLocalFrameOn_localFrame_baseSet I n b, fun i ↦ ?_⟩
  rw [e.localFrame_apply_of_mem_baseSet b hxe]
  simp [Trivialization.basisAt, hb, Φ, e.symm_apply_apply_mk hxe]

/-- Let `V` be a `C^n` vector bundle whose model fiber `F` is finite-dimensional over a complete
nontrivially normed field. Let `s₀ : κ → Π x, V x` be a family of sections which are `C^n` on an
open set `U`, and let `p ∈ U` be a point at which the vectors `s₀ i p` are linearly independent.
Then there are an open neighbourhood `W ⊆ U` of `p`, a `C^n` local frame
`s : Fin (finrank 𝕜 F) → Π x, V x` of `V` on `W` and an injective map
`f : κ ↪ Fin (finrank 𝕜 F)` such that `s (f i) = s₀ i` for every `i`. -/
theorem exists_isLocalFrameOn_extend [ContMDiffVectorBundle n F V I] {κ : Type*}
    {s₀ : κ → (x : M) → V x} (hU : IsOpen U) (hs₀ : ∀ i, CMDiff[U] n (T% (s₀ i))) {p : M}
    (hp : p ∈ U) (hli : LinearIndependent 𝕜 (s₀ · p)) :
    ∃ W : Set M, IsOpen W ∧ p ∈ W ∧ W ⊆ U ∧ ∃ (s : Fin (finrank 𝕜 F) → (x : M) → V x)
      (f : κ ↪ Fin (finrank 𝕜 F)), IsLocalFrameOn I F n s W ∧ ∀ i, s (f i) = s₀ i := by
  classical
  let e := trivializationAt F V p
  have hpe : p ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' p
  let Φ := e.linearEquivAt 𝕜 p hpe
  obtain ⟨b, f, hb⟩ := exists_basis_fin_extend (hli.map' Φ.toLinearMap Φ.ker)
  have ht := e.isLocalFrameOn_localFrame_baseSet I n b
  -- Complete the given sections by the frame of `e` induced by `b`.
  let S : Fin (finrank 𝕜 F) → (x : M) → V x := Function.extend f s₀ (e.localFrame b)
  have hSf (i : κ) : S (f i) = s₀ i := f.injective.extend_apply s₀ _ i
  have hSt {j : Fin (finrank 𝕜 F)} (hj : ¬∃ i, f i = j) : S j = e.localFrame b j :=
    Function.extend_apply' _ _ _ hj
  have hSp (j : Fin (finrank 𝕜 F)) : Φ (S j p) = b j := by
    by_cases hj : ∃ i, f i = j
    · obtain ⟨i, rfl⟩ := hj
      simp [hSf, hb]
    · rw [hSt hj, e.localFrame_apply_of_mem_baseSet b hpe]
      simp [Trivialization.basisAt, Φ, e.apply_mk_symm hpe]
  let O := U ∩ e.baseSet
  have hO : IsOpen O := hU.inter e.open_baseSet
  have hS (j : Fin (finrank 𝕜 F)) : CMDiff[O] n (T% (S j)) := by
    by_cases hj : ∃ i, f i = j
    · obtain ⟨i, rfl⟩ := hj
      rw [hSf]
      exact (hs₀ i).mono inter_subset_left
    · rw [hSt hj]
      exact (ht.contMDiffOn j).mono inter_subset_right
  -- The frame matrix is the identity at `p`, so its determinant stays nonzero near `p`.
  let d : M → 𝕜 := fun x ↦ (frameCoordMatrix e S b x).det
  have hd : ContinuousOn d O := fun x hx ↦
    (contMDiffWithinAt_det_of_entries fun q j ↦ contMDiffWithinAt_frameMatrix_apply e hx.2
      (fun j ↦ hS j x hx) b q j).continuousWithinAt
  have hdp : d p = 1 := by
    have : frameCoordMatrix e S b p = 1 := by
      rw [frameMatrix_eq_toMatrix e hpe]
      simp only [Φ] at hSp
      simp [hSp]
    simp [d, this]
  refine ⟨O ∩ d ⁻¹' {0}ᶜ, hd.isOpen_inter_preimage hO isOpen_compl_singleton,
    ⟨⟨hp, hpe⟩, by simp [hdp]⟩, fun x hx ↦ hx.1.1, S, f, ?_, hSf⟩
  exact
    { linearIndependent := fun hx ↦ (isBasis_of_det_frameMatrix_ne_zero e hx.1.2 S b hx.2).1
      generating := fun hx ↦ (isBasis_of_det_frameMatrix_ne_zero e hx.1.2 S b hx.2).2
      contMDiffOn := fun j ↦ (hS j).mono inter_subset_left }

/-! ### The trivialisation defined by a local frame -/

namespace IsLocalFrameOn

omit [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F] [VectorBundle 𝕜 F V] in
/-- A `C^n` local frame on a set is a `C^m` local frame on that set for every `m ≤ n`. -/
theorem of_le {m : ℕ∞ω} (hs : IsLocalFrameOn I F n s U) (hmn : m ≤ n) :
    IsLocalFrameOn I F m s U where
  linearIndependent := hs.linearIndependent
  generating := hs.generating
  contMDiffOn i := (hs.contMDiffOn i).of_le hmn

/-- Let `s` be a `C^n` local frame of a `C^n` vector bundle `V` on an open set `U`, where the
model fiber `F` is finite-dimensional over a complete nontrivially normed field, and let `b` be a
basis of `F` indexed like the frame. The map from the total space to `M × F` sending `z` to
`(π z, ∑ i, cᵢ • b i)`, where the `cᵢ` are the coefficients of `z` in the frame, is `C^n` on
`π ⁻¹' U`. -/
theorem contMDiffOn_prodMk_sum_coeff_smul [ContMDiffVectorBundle n F V I] [Fintype ι]
    (hs : IsLocalFrameOn I F n s U) (hU : IsOpen U) (b : Basis ι 𝕜 F) :
    ContMDiffOn (I.prod 𝓘(𝕜, F)) (I.prod 𝓘(𝕜, F)) n
      (fun z : TotalSpace F V ↦ (z.proj, ∑ i, hs.coeff i z.proj z.2 • b i))
      (TotalSpace.proj ⁻¹' U) := by
  classical
  intro z₀ hz₀
  let e := trivializationAt F V z₀.proj
  have hxe : z₀.proj ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' _
  let A := frameCoordMatrix e s b
  -- The forward map, read in the trivialisation `e` near `z₀`.
  let G : M × F → M × F := fun r ↦
    (r.1, ∑ i, (cramer (A r.1) ⇑(b.repr r.2) i / (A r.1).det) • b i)
  have hEq : ∀ z : TotalSpace F V, z.proj ∈ U ∩ e.baseSet →
      G (e z) = (z.proj, ∑ i, hs.coeff i z.proj z.2 • b i) := by
    rintro z ⟨hzU, hze⟩
    have h₁ : (e z).1 = z.proj := e.coe_fst' hze
    simp only [G, h₁]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [(det_frameMatrix_ne_zero_and_coeff_eq hs b e hzU hze).2 z.2 i]
  have hentry : ∀ y ∈ U ∩ e.baseSet, ∀ p j, ContMDiffAt I 𝓘(𝕜) n (fun y ↦ A y p j) y := by
    rintro y ⟨hyU, hye⟩ p j
    rw [← contMDiffWithinAt_univ]
    exact contMDiffWithinAt_frameMatrix_apply e hye (fun j ↦
      ((hs.contMDiffOn j).contMDiffAt (hU.mem_nhds hyU)).contMDiffWithinAt) b p j
  have hq : (e z₀).1 ∈ U ∩ e.baseSet := by
    rw [e.coe_fst' hxe]
    exact ⟨hz₀, hxe⟩
  have hrepr (p : ι) : ContMDiff 𝓘(𝕜, F) 𝓘(𝕜) n (fun v : F ↦ b.repr v p) :=
    (LinearMap.toContinuousLinearMap (b.coord p)).contMDiff
  have hG : ContMDiffAt (I.prod 𝓘(𝕜, F)) (I.prod 𝓘(𝕜, F)) n G (e z₀) := by
    refine contMDiffAt_fst.prodMk (ContMDiffAt.sum fun i _ ↦ ?_)
    exact (contMDiffAt_cramer_div_det (fun p j ↦ (hentry _ hq p j).comp _ contMDiffAt_fst)
      (fun p ↦ (hrepr p).contMDiffAt.comp _ contMDiffAt_snd)
      (det_frameMatrix_ne_zero_and_coeff_eq hs b e hq.1 hq.2).1 i).smul contMDiffAt_const
  refine (hG.comp z₀ (e.contMDiffAt (e.mem_source.2 hxe))).contMDiffWithinAt.congr_of_eventuallyEq
    ?_ (hEq z₀ ⟨hz₀, hxe⟩).symm
  filter_upwards [nhdsWithin_le_nhds
    ((FiberBundle.continuous_proj F V).continuousAt.preimage_mem_nhds
      ((hU.inter e.open_baseSet).mem_nhds ⟨hz₀, hxe⟩))] with z hz
  exact (hEq z hz).symm

/-- Let `s` be a `C^n` local frame of a `C^n` vector bundle `V` on an open set `U`, where the
model fiber `F` is finite-dimensional over a complete nontrivially normed field, and let `b` be a
basis of `F` indexed like the frame. The map from `M × F` to the total space sending `(x, w)` to
`∑ i, wᵢ • s i x`, where the `wᵢ` are the coordinates of `w` in `b`, is `C^n` on `U × F`. -/
theorem contMDiffOn_mk_sum_repr_smul [ContMDiffVectorBundle n F V I] [Fintype ι]
    (hs : IsLocalFrameOn I F n s U) (hU : IsOpen U) (b : Basis ι 𝕜 F) :
    ContMDiffOn (I.prod 𝓘(𝕜, F)) (I.prod 𝓘(𝕜, F)) n
      (fun q : M × F ↦ (⟨q.1, ∑ i, b.repr q.2 i • s i q.1⟩ : TotalSpace F V)) (U ×ˢ univ) := by
  intro q₀ hq₀
  let e := trivializationAt F V q₀.1
  have hxe : q₀.1 ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' _
  rw [e.contMDiffWithinAt_iff (e.mem_source.2 hxe)]
  refine ⟨contMDiffWithinAt_fst, ?_⟩
  have hEq : ∀ q : M × F, q.1 ∈ e.baseSet →
      (e ⟨q.1, ∑ i, b.repr q.2 i • s i q.1⟩).2 = ∑ i, b.repr q.2 i • (e ⟨q.1, s i q.1⟩).2 := by
    intro q hq
    have hΦ (v : V q.1) : (e ⟨q.1, v⟩).2 = e.linearEquivAt 𝕜 q.1 hq v :=
      (e.linearEquivAt_apply q.1 hq v).symm
    simp only [hΦ, map_sum, map_smul]
  have hrepr (p : ι) : ContMDiff 𝓘(𝕜, F) 𝓘(𝕜) n (fun v : F ↦ b.repr v p) :=
    (LinearMap.toContinuousLinearMap (b.coord p)).contMDiff
  have hsmooth : ContMDiffAt (I.prod 𝓘(𝕜, F)) 𝓘(𝕜, F) n
      (fun q : M × F ↦ ∑ i, b.repr q.2 i • (e ⟨q.1, s i q.1⟩).2) q₀ :=
    ContMDiffAt.sum fun i _ ↦ ((hrepr i).contMDiffAt.comp q₀ contMDiffAt_snd).smul
      (((e.contMDiffAt_section_iff hxe).1
        ((hs.contMDiffOn i).contMDiffAt (hU.mem_nhds hq₀.1))).comp q₀ contMDiffAt_fst)
  refine hsmooth.contMDiffWithinAt.congr_of_eventuallyEq ?_ (hEq q₀ hxe)
  filter_upwards [nhdsWithin_le_nhds
    (continuous_fst.continuousAt.preimage_mem_nhds (e.open_baseSet.mem_nhds hxe))] with q hq
  exact hEq q hq

/-- The local trivialisation of `V` over an open set `U` defined by a local frame `s` of `V` on
`U` (of any smoothness class) and a basis `b` of the model fiber `F` indexed like the frame,
where `F` is finite-dimensional over a complete nontrivially normed field. It sends a vector `v`
of the fiber over `x ∈ U` to `(x, ∑ i, cᵢ • b i)`, where the `cᵢ` are the coefficients of `v` in
the frame, so that `s i x` goes to `(x, b i)`; its inverse sends `(x, w)` to `∑ i, wᵢ • s i x`,
where the `wᵢ` are the coordinates of `w` in `b`. Its base set is `U`. It is not claimed to
belong to the bundle's `trivializationAtlas`. -/
noncomputable def trivialization [Fintype ι] (hs : IsLocalFrameOn I F n s U) (hU : IsOpen U)
    (b : Basis ι 𝕜 F) : Trivialization F (π F V) where
  toFun z := (z.proj, ∑ i, hs.coeff i z.proj z.2 • b i)
  invFun q := ⟨q.1, ∑ i, b.repr q.2 i • s i q.1⟩
  source := π F V ⁻¹' U
  target := U ×ˢ univ
  map_source' _ hz := ⟨hz, mem_univ _⟩
  map_target' _ hq := hq.1
  left_inv' := by
    rintro ⟨x, v⟩ hx
    change TotalSpace.mk x (∑ i, b.repr (∑ j, hs.coeff j x v • b j) i • s i x) = ⟨x, v⟩
    simp only [Basis.repr_sum_self]
    rw [hs.sum_coeff_smul hx v]
  right_inv' := by
    rintro ⟨x, w⟩ ⟨hx, -⟩
    change (x, ∑ i, hs.coeff i x (∑ j, b.repr w j • s j x) • b i) = (x, w)
    simp only [hs.coeff_sum_smul hx, b.sum_repr]
  open_source := hU.preimage (FiberBundle.continuous_proj F V)
  open_target := hU.prod isOpen_univ
  continuousOn_toFun :=
    (contMDiffOn_prodMk_sum_coeff_smul (hs.of_le (zero_le : (0 : ℕ∞ω) ≤ n)) hU b).continuousOn
  continuousOn_invFun :=
    (contMDiffOn_mk_sum_repr_smul (hs.of_le (zero_le : (0 : ℕ∞ω) ≤ n)) hU b).continuousOn
  baseSet := U
  open_baseSet := hU
  source_eq := rfl
  target_eq := rfl
  proj_toFun _ _ := rfl

section Local

variable [Fintype ι] (hs : IsLocalFrameOn I F n s U) (hU : IsOpen U) (b : Basis ι 𝕜 F)

/-- The base set of the trivialisation defined by a local frame on `U` is `U`. -/
@[simp]
theorem trivialization_baseSet : (hs.trivialization hU b).baseSet = U :=
  rfl

/-- The trivialisation defined by a frame sends `z` to `(π z, ∑ i, cᵢ • b i)`, where the `cᵢ`
are the coefficients of `z` in the frame. -/
theorem trivialization_apply (z : TotalSpace F V) :
    hs.trivialization hU b z = (z.proj, ∑ i, hs.coeff i z.proj z.2 • b i) :=
  rfl

/-- The inverse of the trivialisation defined by a frame sends `(x, w)` to `∑ i, wᵢ • s i x`,
where the `wᵢ` are the coordinates of `w` in the basis `b`. -/
theorem trivialization_symm_apply (q : M × F) :
    (hs.trivialization hU b).toOpenPartialHomeomorph.symm q =
      ⟨q.1, ∑ i, b.repr q.2 i • s i q.1⟩ :=
  rfl

/-- The trivialisation defined by a frame `s` on `U` and a basis `b` sends `s i x` to `(x, b i)`
for every `x ∈ U`. -/
@[simp]
theorem trivialization_apply_frame (hx : x ∈ U) (i : ι) :
    hs.trivialization hU b ⟨x, s i x⟩ = (x, b i) := by
  classical
  have h : s i x = ∑ j, (Pi.single i 1 : ι → 𝕜) j • s j x := by
    simp [Pi.single_apply]
  rw [trivialization_apply]
  dsimp only
  rw [h]
  simp only [hs.coeff_sum_smul hx]
  simp [Pi.single_apply]

/-- The inverse of the trivialisation defined by a frame `s` and a basis `b` sends `(x, b i)` to
`s i x`, so the frame is recovered from the trivialisation and `b`. -/
@[simp]
theorem trivialization_symm_apply_basis (i : ι) :
    (hs.trivialization hU b).toOpenPartialHomeomorph.symm (x, b i) = ⟨x, s i x⟩ := by
  classical
  simp [trivialization_symm_apply, Finsupp.single_apply]

/-- The trivialisation defined by a frame is linear on each fiber over its base set. -/
instance isLinear_trivialization : (hs.trivialization hU b).IsLinear 𝕜 where
  linear x hx :=
    { map_add v w := by simp [trivialization_apply, add_smul, Finset.sum_add_distrib]
      map_smul c v := by simp [trivialization_apply, Finset.smul_sum, smul_smul] }

/-- Let `s` be a `C^n` local frame of a `C^n` vector bundle `V` on an open set `U`, where the
model fiber `F` is finite-dimensional over a complete nontrivially normed field, and let `b` be a
basis of `F` indexed like the frame. The trivialisation defined by `s` and `b` is `C^n` on its
source `π ⁻¹' U`. -/
theorem contMDiffOn_trivialization [ContMDiffVectorBundle n F V I] :
    ContMDiffOn (I.prod 𝓘(𝕜, F)) (I.prod 𝓘(𝕜, F)) n (hs.trivialization hU b)
      (hs.trivialization hU b).source :=
  contMDiffOn_prodMk_sum_coeff_smul hs hU b

/-- Let `s` be a `C^n` local frame of a `C^n` vector bundle `V` on an open set `U`, where the
model fiber `F` is finite-dimensional over a complete nontrivially normed field, and let `b` be a
basis of `F` indexed like the frame. The inverse of the trivialisation defined by `s` and `b` is
`C^n` on its target `U × F`. -/
theorem contMDiffOn_trivialization_symm [ContMDiffVectorBundle n F V I] :
    ContMDiffOn (I.prod 𝓘(𝕜, F)) (I.prod 𝓘(𝕜, F)) n
      (hs.trivialization hU b).toOpenPartialHomeomorph.symm (hs.trivialization hU b).target :=
  contMDiffOn_mk_sum_repr_smul hs hU b

end Local

end IsLocalFrameOn

/-! ### Global frames -/

namespace IsLocalFrameOn

variable [Fintype ι] (hs : IsLocalFrameOn I F n s univ)

/-- A `C^n` global frame `s` of a `C^n` vector bundle `V`, whose model fiber `F` is
finite-dimensional over a complete nontrivially normed field, and a basis `b` of `F` indexed like
the frame define a `C^n` diffeomorphism from the total space of `V` to `M × F`: it sends a vector
`v` of the fiber over `x` to `(x, ∑ i, cᵢ • b i)`, where the `cᵢ` are the coefficients of `v` in
the frame. It is the trivialisation `hs.trivialization isOpen_univ b`, whose base set is all of
`M`. -/
noncomputable def diffeomorphProd [ContMDiffVectorBundle n F V I] (b : Basis ι 𝕜 F) :
    TotalSpace F V ≃ₘ^n⟮I.prod 𝓘(𝕜, F), I.prod 𝓘(𝕜, F)⟯ M × F where
  toFun := hs.trivialization isOpen_univ b
  invFun := (hs.trivialization isOpen_univ b).toOpenPartialHomeomorph.symm
  left_inv z := (hs.trivialization isOpen_univ b).toOpenPartialHomeomorph.left_inv
    (mem_univ z.proj)
  right_inv q := (hs.trivialization isOpen_univ b).toOpenPartialHomeomorph.right_inv
    ⟨mem_univ q.1, mem_univ q.2⟩
  contMDiff_toFun := contMDiffOn_univ.1 <|
    (hs.contMDiffOn_trivialization isOpen_univ b).mono fun z _ ↦ mem_univ z.proj
  contMDiff_invFun := contMDiffOn_univ.1 <|
    (hs.contMDiffOn_trivialization_symm isOpen_univ b).mono fun q _ ↦
      ⟨mem_univ q.1, mem_univ q.2⟩

/-- The diffeomorphism defined by a global frame sends `z` to `(π z, ∑ i, cᵢ • b i)`, where the
`cᵢ` are the coefficients of `z` in the frame. -/
theorem diffeomorphProd_apply [ContMDiffVectorBundle n F V I] (b : Basis ι 𝕜 F)
    (z : TotalSpace F V) :
    hs.diffeomorphProd b z = (z.proj, ∑ i, hs.coeff i z.proj z.2 • b i) :=
  rfl

/-- The inverse of the diffeomorphism defined by a global frame `s` sends `(x, w)` to
`∑ i, wᵢ • s i x`, where the `wᵢ` are the coordinates of `w` in the basis `b`. -/
theorem diffeomorphProd_symm_apply [ContMDiffVectorBundle n F V I] (b : Basis ι 𝕜 F)
    (q : M × F) :
    (hs.diffeomorphProd b).symm q = ⟨q.1, ∑ i, b.repr q.2 i • s i q.1⟩ :=
  rfl

/-- The diffeomorphism defined by a global frame `s` and a basis `b` sends `s i x` to
`(x, b i)`. -/
@[simp]
theorem diffeomorphProd_apply_frame [ContMDiffVectorBundle n F V I] (b : Basis ι 𝕜 F) (x : M)
    (i : ι) : hs.diffeomorphProd b ⟨x, s i x⟩ = (x, b i) :=
  hs.trivialization_apply_frame isOpen_univ b (mem_univ x) i

end IsLocalFrameOn
