/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ReverseMinkowski.LatticeDet
public import Mathlib.LinearAlgebra.Dimension.Localization
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# Sublattices, quotient lattices and the uncrossing inequality

Let `L` be a lattice (a discrete `ℤ`-submodule) of a finite-dimensional real inner product space
and `L'` a primitive sublattice of `L`. The quotient lattice `quotLattice L L'` is the orthogonal
projection of `L` onto the orthogonal complement of the real span of `L'`. This file proves the
facts about sublattices and quotient lattices that the reverse Minkowski theorem uses.

## Main results

* `discreteTopology_quotLattice`, `finrank_quotLattice`, `latticeDet_eq_mul_latticeDet_quotLattice`:
  the quotient lattice is a lattice of rank `rank L - rank L'`, and
  `det L = det L' * det (L / L')`;
* `quotLattice_le_orthogonal`, `isZLattice_comap_quotLattice`, `isZLattice_comap_span`: the
  quotient lattice lives in the orthogonal complement `W ᗮ` of `W = span ℝ L'`; seen inside `W ᗮ`
  it has full rank when `L` has full rank in `E`, and `L'` has full rank inside `W`;
* `latticeDet_sup_of_orthogonal`: the determinant of an orthogonal direct sum is the product of
  the determinants;
* `latticeDet_le_of_le_of_finrank_eq`: a sublattice of full rank has determinant at least that
  of the lattice; `saturation L L'` is a primitive sublattice of the same rank as `L'` and of
  determinant at most `latticeDet L'`;
* `liftLattice`: every sublattice `M` of `L / L'` is the quotient `liftLattice L L' M / L'` of a
  sublattice between `L'` and `L`, with `det (liftLattice L L' M) = det L' * det M`;
* `finrank_inf_add_finrank_sup`, `latticeDet_inf_mul_latticeDet_sup_le`: the uncrossing lemma
  (Lemma 2.4 of Regev and Stephens-Davidowitz (not read; unverified));
* `sqrt_det_transpose_mul_eq_latticeDet`: the basis-matrix formula `√(det (Bᵀ B))` for the
  determinant of a lattice in `ℝⁿ` agrees with `latticeDet`.

## References

* O. Regev, N. Stephens-Davidowitz, *A reverse Minkowski theorem*, Annals of Mathematics 199(1),
  2024; arXiv:1611.05979v6, Sections 2.1 and 2.4 (numbering of arXiv v6) (not read; unverified).
-/

@[expose] public section

namespace MathlibExt.GeometryOfNumbers

set_option autoImplicit false

open Module Real Submodule
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ### Gram determinants under projections -/

/-- Let $E$ be a finite-dimensional real inner product space, $a = (a_i)_{i \in I}$ and
$c = (c_j)_{j \in J}$ two families indexed by finite sets, $K \subseteq E$ the real span of the
$a_i$, and $\pi$ the orthogonal projection of $E$ onto $K^\perp$. Then
$\det G(a, c) = \det G(a) \det G(\pi c)$, where $(a, c)$ is the concatenated family,
$\pi c = (\pi(c_j))_{j \in J}$, and $G(v) = (\langle v_i, v_j\rangle)_{i,j}$ denotes the Gram matrix
of a family $v$. -/
theorem det_gram_sum_elim_of_span_eq {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (a : ι → E) (c : κ → E) (K : Submodule ℝ E)
    (hK : span ℝ (Set.range a) = K) :
    (Matrix.gram ℝ (Sum.elim a c)).det =
      (Matrix.gram ℝ a).det * (Matrix.gram ℝ (fun j ↦ Kᗮ.starProjection (c j))).det := by
  subst hK
  exact det_gram_sum_elim a c

/-- Let $E$ be a finite-dimensional real inner product space, $K \subseteq E$ a real subspace with
orthogonal projection $p$ onto $K$, $a = (a_i)_{i \in I}$ a family indexed by a finite set, and
$x \in E$. Then the distance from $p(x)$ to the real span of the vectors $p(a_i)$ is at most the
distance from $x$ to the real span of the vectors $a_i$. -/
theorem norm_starProjection_orthogonal_span_le (K : Submodule ℝ E) {ι : Type*} [Finite ι]
    (a : ι → E) (x : E) :
    ‖(span ℝ (Set.range fun i ↦ K.starProjection (a i)))ᗮ.starProjection (K.starProjection x)‖ ≤
      ‖(span ℝ (Set.range a))ᗮ.starProjection x‖ := by
  have := Fintype.ofFinite ι
  have hw : K.starProjection ((span ℝ (Set.range a)).starProjection x) ∈
      span ℝ (Set.range fun i ↦ K.starProjection (a i)) := by
    obtain ⟨α, hα⟩ := (mem_span_range_iff_exists_fun ℝ).1
      (starProjection_apply_mem (span ℝ (Set.range a)) x)
    rw [← hα, map_sum]
    exact sum_mem fun i _ ↦ by
      rw [map_smul]
      exact smul_mem _ _ (subset_span ⟨i, rfl⟩)
  rw [starProjection_orthogonal_val, starProjection_orthogonal_val]
  calc ‖K.starProjection x -
        (span ℝ (Set.range fun i ↦ K.starProjection (a i))).starProjection (K.starProjection x)‖
      ≤ ‖K.starProjection x - K.starProjection ((span ℝ (Set.range a)).starProjection x)‖ := by
        rw [starProjection_minimal]
        refine ciInf_le ⟨0, ?_⟩
          (⟨_, hw⟩ : span ℝ (Set.range fun i ↦ K.starProjection (a i)))
        rintro _ ⟨z, rfl⟩
        exact norm_nonneg _
    _ = ‖K.starProjection (x - (span ℝ (Set.range a)).starProjection x)‖ := by rw [map_sub]
    _ ≤ ‖x - (span ℝ (Set.range a)).starProjection x‖ := K.norm_starProjection_apply_le _

private theorem det_gram_starProjection_le_fin (K : Submodule ℝ E) :
    ∀ (n : ℕ) (v : Fin n → E),
      (Matrix.gram ℝ (fun i ↦ K.starProjection (v i))).det ≤ (Matrix.gram ℝ v).det
  | 0, v => by simp
  | n + 1, v => by
    let a : Fin n → E := fun i ↦ v (Fin.castAdd 1 i)
    let c : Fin 1 → E := fun j ↦ v (Fin.natAdd n j)
    have hv : v ∘ finSumFinEquiv = Sum.elim a c := by
      ext (i | j) <;> simp [a, c]
    have hPv : (fun i ↦ K.starProjection (v i)) ∘ finSumFinEquiv =
        Sum.elim (fun i ↦ K.starProjection (a i)) (fun j ↦ K.starProjection (c j)) := by
      ext (i | j) <;> simp [a, c]
    rw [← det_gram_comp_equiv v finSumFinEquiv,
      ← det_gram_comp_equiv (fun i ↦ K.starProjection (v i)) finSumFinEquiv, hv, hPv,
      det_gram_sum_elim, det_gram_sum_elim]
    have ih := det_gram_starProjection_le_fin K n a
    have h0 : 0 ≤ (Matrix.gram ℝ fun i ↦ K.starProjection (a i)).det :=
      Matrix.PosSemidef.det_nonneg (Matrix.posSemidef_gram ℝ _)
    have h1 : (Matrix.gram ℝ fun j ↦
          (span ℝ (Set.range fun i ↦ K.starProjection (a i)))ᗮ.starProjection
            (K.starProjection (c j))).det ≤
        (Matrix.gram ℝ fun j ↦ (span ℝ (Set.range a))ᗮ.starProjection (c j)).det := by
      simp only [Matrix.det_fin_one, Matrix.gram_apply, real_inner_self_eq_norm_sq]
      gcongr
      exact norm_starProjection_orthogonal_span_le K a (c 0)
    have h2 : 0 ≤ (Matrix.gram ℝ fun j ↦
        (span ℝ (Set.range fun i ↦ K.starProjection (a i)))ᗮ.starProjection
          (K.starProjection (c j))).det :=
      Matrix.PosSemidef.det_nonneg (Matrix.posSemidef_gram ℝ _)
    exact mul_le_mul ih h1 h2 (h0.trans ih)

/-- **Gram determinants under an orthogonal projection.** Let $E$ be a finite-dimensional real inner
product space, $K \subseteq E$ a real subspace with orthogonal projection $p$ onto $K$, and $v =
(v_i)_{i \in I}$ a family indexed by a finite set. Then $\det G(p v) \le \det G(v)$, where $p v =
(p(v_i))_{i \in I}$ and $G(v) = (\langle v_i, v_j\rangle)_{i,j}$ denotes the Gram matrix of a family
$v$. -/
theorem det_gram_starProjection_le (K : Submodule ℝ E) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : ι → E) :
    (Matrix.gram ℝ (fun i ↦ K.starProjection (v i))).det ≤ (Matrix.gram ℝ v).det := by
  let e := Fintype.equivFin ι
  rw [← det_gram_comp_equiv v e.symm,
    ← det_gram_comp_equiv (fun i ↦ K.starProjection (v i)) e.symm]
  exact det_gram_starProjection_le_fin K _ (v ∘ e.symm)

/-! ### Primitive sublattices and quotient lattices -/

omit [FiniteDimensional ℝ E] in
/-- Let $E$ be a real inner product space and $L' \subseteq N \subseteq L$ three
$\mathbb{Z}$-submodules of $E$. If $L'$ is primitive in $L$, then $L'$ is primitive in $N$, where
$L'$ is primitive in $L$ when $L' \subseteq L$ and every point of $L$ in the real span of $L'$ lies
in $L'$ (and likewise for $N$). -/
theorem IsPrimitive.mono {L N L' : Submodule ℤ E} (hp : IsPrimitive L L') (hL'N : L' ≤ N)
    (hNL : N ≤ L) : IsPrimitive N L' :=
  ⟨hL'N, fun x hx ↦ hp.2 x (hNL hx)⟩

/-- Let $E$ be a finite-dimensional real inner product space, $L, L' \subseteq E$ two
$\mathbb{Z}$-submodules; let $W = \operatorname{span}_{\mathbb{R}} L'$ and let $\pi$ be the
orthogonal projection of $E$ onto the orthogonal complement $W^\perp$. Then a vector $y \in E$ lies
in the quotient lattice $L/L' = \pi(L)$ if and only if $y = \pi(x)$ for some $x \in L$. -/
theorem mem_quotLattice {L L' : Submodule ℤ E} {y : E} :
    y ∈ quotLattice L L' ↔ ∃ x ∈ L, (span ℝ (L' : Set E))ᗮ.starProjection x = y :=
  Iff.rfl

/-- Let $E$ be a finite-dimensional real inner product space and $L' \subseteq L$ two
$\mathbb{Z}$-submodules of $E$ with $L'$ primitive in $L$, where $L'$ is primitive in $L$ when
$L' \subseteq L$ and every point of $L$ in the real span of $L'$ lies in $L'$; let
$W = \operatorname{span}_{\mathbb{R}} L'$ and let $\pi$ be the orthogonal projection of $E$ onto the
orthogonal complement $W^\perp$. Then a vector $x \in L$ has $\pi(x) = 0$ if and only if $x \in L'$.
-/
theorem starProjection_eq_zero_iff_of_isPrimitive {L L' : Submodule ℤ E} (hp : IsPrimitive L L')
    {x : E} (hx : x ∈ L) : (span ℝ (L' : Set E))ᗮ.starProjection x = 0 ↔ x ∈ L' := by
  rw [starProjection_apply_eq_zero_iff, orthogonal_orthogonal]
  exact ⟨hp.2 x hx, fun h ↦ subset_span h⟩

/-- Let $E$ be a finite-dimensional real inner product space, $L, L' \subseteq E$ two
$\mathbb{Z}$-submodules; let $W = \operatorname{span}_{\mathbb{R}} L'$ and let $\pi$ be the
orthogonal projection of $E$ onto the orthogonal complement $W^\perp$. Then the quotient lattice
$L/L' = \pi(L)$ is contained in $W^\perp$. -/
theorem quotLattice_le_orthogonal (L L' : Submodule ℤ E) :
    quotLattice L L' ≤ (span ℝ (L' : Set E))ᗮ.restrictScalars ℤ := by
  intro y hy
  obtain ⟨x, -, rfl⟩ := mem_quotLattice.1 hy
  exact starProjection_apply_mem _ x

/-- Let $E$ be a finite-dimensional real inner product space, $L_1, L_2, L' \subseteq E$ three
$\mathbb{Z}$-submodules; let $W = \operatorname{span}_{\mathbb{R}} L'$ and let $\pi$ be the
orthogonal projection of $E$ onto the orthogonal complement $W^\perp$. Then
$\pi(L_1 + L_2) = \pi(L_1) + \pi(L_2)$: the quotient lattice $(L_1 + L_2)/L'$ is the sum of the
quotient lattices $L_1/L'$ and $L_2/L'$, where $M/L' = \pi(M)$. -/
theorem quotLattice_sup (L₁ L₂ L' : Submodule ℤ E) :
    quotLattice (L₁ ⊔ L₂) L' = quotLattice L₁ L' ⊔ quotLattice L₂ L' :=
  Submodule.map_sup _ _ _

/-- **Ranks of a primitive sublattice and its quotient.** Let $E$ be a finite-dimensional real inner
product space, $L \subseteq E$ a discrete $\mathbb{Z}$-submodule, and $L'$ a $\mathbb{Z}$-submodule
primitive in $L$, where $L'$ is primitive in $L$ when $L' \subseteq L$ and every point of $L$ in the
real span of $L'$ lies in $L'$; let $W = \operatorname{span}_{\mathbb{R}} L'$ and let $\pi$ be the
orthogonal projection of $E$ onto the orthogonal complement $W^\perp$. Then
$\operatorname{rank}(L/L') + \operatorname{rank} L' = \operatorname{rank} L$ for the quotient
lattice $L/L' = \pi(L)$, with ranks as $\mathbb{Z}$-modules. -/
theorem finrank_quotLattice_add_finrank {L L' : Submodule ℤ E} [DiscreteTopology L]
    (hp : IsPrimitive L L') : finrank ℤ (quotLattice L L') + finrank ℤ L' = finrank ℤ L := by
  let g : L →ₗ[ℤ] E :=
    ((span ℝ (L' : Set E))ᗮ.starProjection.toLinearMap.restrictScalars ℤ).comp L.subtype
  have hrange : LinearMap.range g = quotLattice L L' := by
    rw [LinearMap.range_comp, Submodule.range_subtype]
    rfl
  have hker : LinearMap.ker g = L'.comap L.subtype := by
    ext x
    simp only [LinearMap.mem_ker, Submodule.mem_comap, g, LinearMap.comp_apply,
      LinearMap.coe_restrictScalars, ContinuousLinearMap.coe_coe, Submodule.coe_subtype]
    exact starProjection_eq_zero_iff_of_isPrimitive hp x.2
  have h := (LinearMap.ker g).finrank_quotient_add_finrank
  rw [g.quotKerEquivRange.finrank_eq, hrange, hker,
    (Submodule.comapSubtypeEquivOfLe hp.1).finrank_eq] at h
  exact h

/-- An adapted family for a primitive sublattice: a basis `a` of `L'` and vectors `c` of `L`
such that `a, c` is a basis of `L` and the projections of `c` form a basis of `L / L'`. -/
private theorem exists_adapted {L L' : Submodule ℤ E} [DiscreteTopology L]
    (hp : IsPrimitive L L') :
    ∃ (k : ℕ) (a : Fin (finrank ℤ L') → E) (c : Fin k → E),
      span ℤ (Set.range a) = L' ∧ LinearIndependent ℝ a ∧
      span ℤ (Set.range (Sum.elim a c)) = L ∧ LinearIndependent ℝ (Sum.elim a c) ∧
      quotLattice L L' =
        span ℤ (Set.range fun j ↦ (span ℝ (L' : Set E))ᗮ.starProjection (c j)) ∧
      LinearIndependent ℝ (fun j ↦ (span ℝ (L' : Set E))ᗮ.starProjection (c j)) ∧
      (Matrix.gram ℝ (Sum.elim a c)).det = (Matrix.gram ℝ a).det *
        (Matrix.gram ℝ fun j ↦ (span ℝ (L' : Set E))ᗮ.starProjection (c j)).det := by
  have := discreteTopology_of_le hp.1
  have : Module.Finite ℤ (quotLattice L L') := Module.Finite.map L _
  have : Module.Free ℤ (quotLattice L L') := by
    have : Module ℚ E := Module.compHom E (algebraMap ℚ ℝ)
    have : HasUniqueDiv E := .of_module_rat _
    infer_instance
  let d := finBasis ℤ (quotLattice L L')
  choose c hcL hcP using fun j ↦ (mem_quotLattice.1 (d j).2)
  let b' := finBasis ℤ L'
  let a : Fin (finrank ℤ L') → E := fun i ↦ (b' i : E)
  have ha : span ℤ (Set.range a) = L' := span_range_basis_coe L' b'
  have haR : span ℝ (Set.range a) = span ℝ (L' : Set E) := by
    rw [← span_span_of_tower ℤ, ha]
  have hspan : span ℤ (Set.range (Sum.elim a c)) = L := by
    apply le_antisymm
    · rw [span_le]
      rintro _ ⟨i | j, rfl⟩
      · exact hp.1 (b' i).2
      · exact hcL j
    · intro x hx
      obtain ⟨y, hyx⟩ : ∃ y : quotLattice L L',
          (y : E) = (span ℝ (L' : Set E))ᗮ.starProjection x :=
        ⟨⟨_, mem_quotLattice.2 ⟨x, hx, rfl⟩⟩, rfl⟩
      have hy : (span ℝ (L' : Set E))ᗮ.starProjection x = ∑ j, (d.repr y j) • (d j : E) := by
        rw [← hyx]
        conv_lhs => rw [← d.sum_repr y]
        rw [Submodule.coe_sum]
        rfl
      have hzspan : ∑ j, d.repr y j • c j ∈ span ℤ (Set.range (Sum.elim a c)) :=
        sum_mem fun j _ ↦ zsmul_mem
          (subset_span ⟨Sum.inr j, rfl⟩ : c j ∈ span ℤ (Set.range (Sum.elim a c))) _
      have hzL : ∑ j, d.repr y j • c j ∈ L := sum_mem fun j _ ↦ zsmul_mem (hcL j) _
      have hPz : (span ℝ (L' : Set E))ᗮ.starProjection (∑ j, d.repr y j • c j) =
          (span ℝ (L' : Set E))ᗮ.starProjection x := by
        rw [map_sum, hy]
        simp [map_zsmul, hcP]
      have hxz : x - ∑ j, d.repr y j • c j ∈ L' :=
        (starProjection_eq_zero_iff_of_isPrimitive hp (sub_mem hx hzL)).1
          (by rw [map_sub, hPz, sub_self])
      have : x - ∑ j, d.repr y j • c j ∈ span ℤ (Set.range (Sum.elim a c)) :=
        span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨Sum.inl i, rfl⟩) (ha.ge hxz)
      simpa using add_mem this hzspan
  have hcard : Fintype.card (Fin (finrank ℤ L') ⊕ Fin (finrank ℤ (quotLattice L L'))) =
      finrank ℤ L := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, add_comm,
      finrank_quotLattice_add_finrank hp]
  have hli : LinearIndependent ℝ (Sum.elim a c) := by
    rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, ← span_span_of_tower ℤ, hspan,
      ← finrank_eq_finrank_span, hcard]
  have hdet := det_gram_sum_elim_of_span_eq a c _ haR
  have hPc : (fun j ↦ (span ℝ (L' : Set E))ᗮ.starProjection (c j)) = fun j ↦ (d j : E) :=
    funext hcP
  have hd : LinearIndependent ℝ (fun j ↦ (span ℝ (L' : Set E))ᗮ.starProjection (c j)) := by
    apply Matrix.linearIndependent_of_det_gram_ne_zero
    intro h0
    have hpos := (Matrix.posDef_gram_of_linearIndependent hli).det_pos
    rw [hdet, h0, mul_zero] at hpos
    exact lt_irrefl _ hpos
  refine ⟨_, a, c, ha, linearIndependent_real_of_basis L' b', hspan, hli, ?_, hd, hdet⟩
  rw [hPc]
  exact (span_range_basis_coe _ d).symm

/-- **Discreteness of the quotient lattice.** Let $E$ be a finite-dimensional real inner product
space, $L \subseteq E$ a discrete $\mathbb{Z}$-submodule, and $L'$ a $\mathbb{Z}$-submodule
primitive in $L$, where $L'$ is primitive in $L$ when $L' \subseteq L$ and every point of $L$ in the
real span of $L'$ lies in $L'$; let $W = \operatorname{span}_{\mathbb{R}} L'$ and let $\pi$ be the
orthogonal projection of $E$ onto the orthogonal complement $W^\perp$. Then the quotient lattice
$L/L' = \pi(L)$ is discrete. -/
theorem discreteTopology_quotLattice {L L' : Submodule ℤ E} [DiscreteTopology L]
    (hp : IsPrimitive L L') : DiscreteTopology (quotLattice L L') := by
  obtain ⟨k, a, c, -, -, -, -, hq, hd, -⟩ := exists_adapted hp
  rw [hq]
  exact discreteTopology_span_of_linearIndependent hd

/-- **Rank of the quotient lattice.** Let $E$ be a finite-dimensional real inner product space,
$L \subseteq E$ a discrete $\mathbb{Z}$-submodule, and $L'$ a $\mathbb{Z}$-submodule primitive in
$L$, where $L'$ is primitive in $L$ when $L' \subseteq L$ and every point of $L$ in the real span of
$L'$ lies in $L'$; let $W = \operatorname{span}_{\mathbb{R}} L'$ and let $\pi$ be the orthogonal
projection of $E$ onto the orthogonal complement $W^\perp$. Then
$\operatorname{rank}(L/L') = \operatorname{rank} L - \operatorname{rank} L'$ for the quotient
lattice $L/L' = \pi(L)$, with ranks as $\mathbb{Z}$-modules and truncated subtraction of natural
numbers (here $\operatorname{rank} L' \le \operatorname{rank} L$, so the difference is the ordinary
one). -/
theorem finrank_quotLattice {L L' : Submodule ℤ E} [DiscreteTopology L]
    (hp : IsPrimitive L L') : finrank ℤ (quotLattice L L') = finrank ℤ L - finrank ℤ L' := by
  have := finrank_quotLattice_add_finrank hp
  omega

/-- **Determinant of the quotient lattice.** Let $E$ be a finite-dimensional real inner product
space, $L \subseteq E$ a discrete $\mathbb{Z}$-submodule, and $L'$ a $\mathbb{Z}$-submodule
primitive in $L$, where $L'$ is primitive in $L$ when $L' \subseteq L$ and every point of $L$ in the
real span of $L'$ lies in $L'$; let $W = \operatorname{span}_{\mathbb{R}} L'$ and let $\pi$ be the
orthogonal projection of $E$ onto the orthogonal complement $W^\perp$. Then
$\det L = \det L' \cdot \det (L/L')$ for the quotient lattice $L/L' = \pi(L)$, where $\det$ denotes
the determinant of a lattice (the square root of the determinant of the Gram matrix of a
$\mathbb{Z}$-basis; $1$ for the zero lattice, and $0$ for a $\mathbb{Z}$-submodule that is not
discrete). -/
theorem latticeDet_eq_mul_latticeDet_quotLattice {L L' : Submodule ℤ E} [DiscreteTopology L]
    (hp : IsPrimitive L L') : latticeDet L = latticeDet L' * latticeDet (quotLattice L L') := by
  obtain ⟨k, a, c, ha, haL, hspan, hli, hq, hd, hdet⟩ := exists_adapted hp
  have h1 : latticeDet L = √(Matrix.gram ℝ (Sum.elim a c)).det := by
    rw [← latticeDet_span hli, hspan]
  have h2 : latticeDet L' = √(Matrix.gram ℝ a).det := by
    rw [← latticeDet_span haL, ha]
  rw [h1, h2, hq, latticeDet_span hd, hdet,
    Real.sqrt_mul (Matrix.PosSemidef.det_nonneg (Matrix.posSemidef_gram ℝ _))]

omit [FiniteDimensional ℝ E] in
/-- Let $E$ be a real inner product space, $W \subseteq E$ a real subspace, and $M \subseteq E$ a
discrete $\mathbb{Z}$-submodule. Then $M \cap W$, regarded as a $\mathbb{Z}$-submodule of $W$, is
discrete. -/
theorem discreteTopology_comap_subtype (W : Submodule ℝ E) (M : Submodule ℤ E)
    [DiscreteTopology M] : DiscreteTopology (M.comap (W.subtype.restrictScalars ℤ)) :=
  ZLattice.comap_discreteTopology ℝ M (e := W.subtype) continuous_subtype_val
    Subtype.val_injective

omit [FiniteDimensional ℝ E] in
/-- Let $E$ be a real inner product space, $W \subseteq E$ a real subspace, and $M \subseteq W$ a
$\mathbb{Z}$-submodule. Then $M$, regarded as a $\mathbb{Z}$-submodule of $W$, has the same rank as
a $\mathbb{Z}$-module as $M$. -/
theorem finrank_comap_subtype (W : Submodule ℝ E) (M : Submodule ℤ E)
    (hM : M ≤ W.restrictScalars ℤ) :
    finrank ℤ (M.comap (W.subtype.restrictScalars ℤ)) = finrank ℤ M :=
  (Submodule.comapSubtypeEquivOfLe (p := M) (q := W.restrictScalars ℤ) hM).finrank_eq

/-- Let $E$ be a finite-dimensional real inner product space and $M \subseteq E$ a discrete
$\mathbb{Z}$-submodule whose rank as a $\mathbb{Z}$-module equals $\dim E$. Then $M$ has full rank:
its real span is $E$. -/
theorem isZLattice_of_finrank_eq (M : Submodule ℤ E) [DiscreteTopology M]
    (h : finrank ℤ M = finrank ℝ E) : IsZLattice ℝ M :=
  ⟨Submodule.eq_top_of_finrank_eq ((finrank_eq_finrank_span M).symm.trans h)⟩

/-- **Full rank of a lattice in its span.** Let $E$ be a finite-dimensional real inner product
space, $L' \subseteq E$ a discrete $\mathbb{Z}$-submodule, and
$W = \operatorname{span}_{\mathbb{R}} L'$. Then $L'$, regarded as a $\mathbb{Z}$-submodule of the
inner product space $W$ (where it is discrete as well), has real span $W$. -/
theorem isZLattice_comap_span (L' : Submodule ℤ E) [DiscreteTopology L'] :
    haveI := discreteTopology_comap_subtype (span ℝ (L' : Set E)) L'
    IsZLattice ℝ (L'.comap ((span ℝ (L' : Set E)).subtype.restrictScalars ℤ)) := by
  have := discreteTopology_comap_subtype (span ℝ (L' : Set E)) L'
  apply isZLattice_of_finrank_eq
  rw [finrank_comap_subtype (span ℝ (L' : Set E)) L'
    fun x (hx : x ∈ L') ↦ (subset_span hx : x ∈ span ℝ (L' : Set E)), finrank_eq_finrank_span]

/-- **Full rank of the quotient lattice in the orthogonal complement.** Let $E$ be a
finite-dimensional real inner product space, $L \subseteq E$ a discrete $\mathbb{Z}$-submodule of
full rank (its real span is $E$), and $L'$ a $\mathbb{Z}$-submodule primitive in $L$, where $L'$ is
primitive in $L$ when $L' \subseteq L$ and every point of $L$ in the real span of $L'$ lies in $L'$;
let $W = \operatorname{span}_{\mathbb{R}} L'$ and let $\pi$ be the orthogonal projection of $E$ onto
the orthogonal complement $W^\perp$. Then the quotient lattice $L/L' = \pi(L)$, regarded as a
$\mathbb{Z}$-submodule of the inner product space $W^\perp$ (where it is discrete), has real span
$W^\perp$. -/
theorem isZLattice_comap_quotLattice {L L' : Submodule ℤ E} [DiscreteTopology L]
    [IsZLattice ℝ L] (hp : IsPrimitive L L') :
    haveI := discreteTopology_quotLattice hp
    haveI := discreteTopology_comap_subtype (span ℝ (L' : Set E))ᗮ (quotLattice L L')
    IsZLattice ℝ
      ((quotLattice L L').comap ((span ℝ (L' : Set E))ᗮ.subtype.restrictScalars ℤ)) := by
  have := discreteTopology_of_le hp.1
  have := discreteTopology_quotLattice hp
  have := discreteTopology_comap_subtype (span ℝ (L' : Set E))ᗮ (quotLattice L L')
  apply isZLattice_of_finrank_eq
  rw [finrank_comap_subtype _ _ (quotLattice_le_orthogonal L L')]
  have h1 := finrank_quotLattice_add_finrank hp
  have h2 := ZLattice.rank ℝ L
  have h3 := finrank_eq_finrank_span L'
  have h4 := Submodule.finrank_add_finrank_orthogonal (span ℝ (L' : Set E))
  omega

/-! ### Orthogonal direct sums -/

omit [FiniteDimensional ℝ E] in
/-- Let $E$ be a real inner product space and $a = (a_i)_{i \in I}$, $c = (c_j)_{j \in J}$ two
families indexed by finite sets, each linearly independent over $\mathbb{R}$, with
$\langle a_i, c_j\rangle = 0$ for all $i$ and $j$. Then the concatenated family $(a, c)$ is linearly
independent over $\mathbb{R}$. -/
theorem linearIndependent_sum_elim_of_orthogonal {ι κ : Type*} [Finite ι] [Finite κ]
    {a : ι → E} {c : κ → E} (ha : LinearIndependent ℝ a) (hc : LinearIndependent ℝ c)
    (h : ∀ i j, ⟪a i, c j⟫ = 0) : LinearIndependent ℝ (Sum.elim a c) := by
  classical
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite κ
  apply Matrix.linearIndependent_of_det_gram_ne_zero
  rw [det_gram_sum_elim_of_orthogonal a c h]
  exact (mul_pos (Matrix.posDef_gram_of_linearIndependent ha).det_pos
    (Matrix.posDef_gram_of_linearIndependent hc).det_pos).ne'

/-- **Discreteness and determinant of an orthogonal direct sum.** Let $E$ be a finite-dimensional
real inner product space and $L_1, L_2 \subseteq E$ two discrete $\mathbb{Z}$-submodules with
$\langle x, y\rangle = 0$ for all $x \in L_1$ and $y \in L_2$. Then $L_1 + L_2$ is discrete and
$\det (L_1 + L_2) = \det L_1 \det L_2$, where $\det$ denotes the determinant of a lattice (the
square root of the determinant of the Gram matrix of a $\mathbb{Z}$-basis; $1$ for the zero lattice,
and $0$ for a $\mathbb{Z}$-submodule that is not discrete). -/
theorem discreteTopology_sup_and_latticeDet_sup {L₁ L₂ : Submodule ℤ E} [DiscreteTopology L₁]
    [DiscreteTopology L₂] (h : ∀ x ∈ L₁, ∀ y ∈ L₂, ⟪x, y⟫ = 0) :
    DiscreteTopology ↥(L₁ ⊔ L₂) ∧ latticeDet (L₁ ⊔ L₂) = latticeDet L₁ * latticeDet L₂ := by
  let a := fun i ↦ (finBasis ℤ L₁ i : E)
  let c := fun j ↦ (finBasis ℤ L₂ j : E)
  have hli : LinearIndependent ℝ (Sum.elim a c) :=
    linearIndependent_sum_elim_of_orthogonal (linearIndependent_real_of_basis L₁ _)
      (linearIndependent_real_of_basis L₂ _) fun i j ↦ h _ (finBasis ℤ L₁ i).2 _ (finBasis ℤ L₂ j).2
  have hspan : span ℤ (Set.range (Sum.elim a c)) = L₁ ⊔ L₂ := by
    rw [Set.Sum.elim_range, span_union, span_range_basis_coe, span_range_basis_coe]
  refine ⟨hspan ▸ discreteTopology_span_of_linearIndependent hli, ?_⟩
  rw [← hspan, latticeDet_span hli, latticeDet_eq_of_basis L₁ (finBasis ℤ L₁),
    latticeDet_eq_of_basis L₂ (finBasis ℤ L₂),
    det_gram_sum_elim_of_orthogonal a c fun i j ↦ h _ (finBasis ℤ L₁ i).2 _ (finBasis ℤ L₂ j).2,
    Real.sqrt_mul (Matrix.PosSemidef.det_nonneg (Matrix.posSemidef_gram ℝ _))]

/-- **Discreteness of an orthogonal direct sum.** Let $E$ be a finite-dimensional real inner product
space, $W \subseteq E$ a real subspace, and $L_1 \subseteq W$, $L_2 \subseteq W^\perp$ two discrete
$\mathbb{Z}$-submodules. Then $L_1 + L_2$ is discrete. -/
theorem discreteTopology_sup_of_orthogonal (W : Submodule ℝ E) {L₁ L₂ : Submodule ℤ E}
    [DiscreteTopology L₁] [DiscreteTopology L₂] (h₁ : L₁ ≤ W.restrictScalars ℤ)
    (h₂ : L₂ ≤ Wᗮ.restrictScalars ℤ) : DiscreteTopology ↥(L₁ ⊔ L₂) :=
  (discreteTopology_sup_and_latticeDet_sup fun _ hx _ hy ↦
    Submodule.inner_right_of_mem_orthogonal (h₁ hx) (h₂ hy)).1

/-- **Determinant of an orthogonal direct sum.** Let $E$ be a finite-dimensional real inner product
space, $W \subseteq E$ a real subspace, and $L_1 \subseteq W$, $L_2 \subseteq W^\perp$ two discrete
$\mathbb{Z}$-submodules. Then $\det (L_1 + L_2) = \det L_1 \det L_2$, where $\det$ denotes the
determinant of a lattice (the square root of the determinant of the Gram matrix of a
$\mathbb{Z}$-basis; $1$ for the zero lattice, and $0$ for a $\mathbb{Z}$-submodule that is not
discrete). -/
theorem latticeDet_sup_of_orthogonal (W : Submodule ℝ E) {L₁ L₂ : Submodule ℤ E}
    [DiscreteTopology L₁] [DiscreteTopology L₂] (h₁ : L₁ ≤ W.restrictScalars ℤ)
    (h₂ : L₂ ≤ Wᗮ.restrictScalars ℤ) :
    latticeDet (L₁ ⊔ L₂) = latticeDet L₁ * latticeDet L₂ :=
  (discreteTopology_sup_and_latticeDet_sup fun _ hx _ hy ↦
    Submodule.inner_right_of_mem_orthogonal (h₁ hx) (h₂ hy)).2

/-! ### Sublattices of finite index and saturation -/

/-- **Sublattices of finite index.** Let $E$ be a finite-dimensional real inner product space,
$L \subseteq E$ a discrete $\mathbb{Z}$-submodule, and $L' \subseteq L$ a $\mathbb{Z}$-submodule of
the same rank as $L$. Then $\det L \le \det L'$, where $\det$ denotes the determinant of a lattice
(the square root of the determinant of the Gram matrix of a $\mathbb{Z}$-basis; $1$ for the zero
lattice, and $0$ for a $\mathbb{Z}$-submodule that is not discrete). -/
theorem latticeDet_le_of_le_of_finrank_eq {L L' : Submodule ℤ E} [DiscreteTopology L]
    (hle : L' ≤ L) (hr : finrank ℤ L' = finrank ℤ L) : latticeDet L ≤ latticeDet L' := by
  have := discreteTopology_of_le hle
  let b := finBasis ℤ L
  let b' : Basis (Fin (finrank ℤ L)) ℤ L' := (finBasis ℤ L').reindex (finCongr hr)
  let M : Matrix (Fin (finrank ℤ L)) (Fin (finrank ℤ L)) ℤ :=
    Matrix.of fun i j ↦ b.repr ⟨b' j, hle (b' j).2⟩ i
  have hM : ∀ j, (b' j : E) = ∑ i, M i j • (b i : E) := by
    intro j
    conv_lhs => rw [show (b' j : E) = ((⟨b' j, hle (b' j).2⟩ : L) : E) from rfl,
      ← b.sum_repr ⟨b' j, hle (b' j).2⟩]
    rw [Submodule.coe_sum]
    rfl
  rw [latticeDet_eq_of_basis L b, latticeDet_eq_of_basis L' b',
    det_gram_eq_of_int_matrix _ _ M hM]
  apply Real.sqrt_le_sqrt
  have hpos := det_gram_pos_of_basis L' b'
  rw [det_gram_eq_of_int_matrix _ _ M hM] at hpos
  have hG := (det_gram_pos_of_basis L b).le
  have hM0 : M.det ≠ 0 := by
    rintro h
    simp [h] at hpos
  have h1 : (1 : ℤ) ≤ M.det ^ 2 := by
    have := Int.one_le_abs hM0
    nlinarith [sq_abs M.det, abs_nonneg M.det]
  have h2 : (1 : ℝ) ≤ ((M.det : ℤ) : ℝ) ^ 2 := by exact_mod_cast h1
  nlinarith

/-- **Saturation.** Let $E$ be a real inner product space and $L, L' \subseteq E$ two
$\mathbb{Z}$-submodules. The saturation of $L'$ in $L$ is
$L \cap \operatorname{span}_{\mathbb{R}} L'$, the set of points of $L$ that lie in the real span of
$L'$.

Source: defined here. -/
noncomputable def saturation (L L' : Submodule ℤ E) : Submodule ℤ E :=
  L ⊓ (span ℝ (L' : Set E)).restrictScalars ℤ

omit [FiniteDimensional ℝ E] in
/-- Let $E$ be a real inner product space and $L, L' \subseteq E$ two $\mathbb{Z}$-submodules. Then
the saturation $L \cap \operatorname{span}_{\mathbb{R}} L'$ of $L'$ in $L$ is contained in $L$. -/
theorem saturation_le (L L' : Submodule ℤ E) : saturation L L' ≤ L := inf_le_left

omit [FiniteDimensional ℝ E] in
/-- Let $E$ be a real inner product space and $L' \subseteq L$ two $\mathbb{Z}$-submodules of $E$.
Then $L'$ is contained in the saturation $L \cap \operatorname{span}_{\mathbb{R}} L'$ of $L'$ in
$L$. -/
theorem le_saturation {L L' : Submodule ℤ E} (hle : L' ≤ L) : L' ≤ saturation L L' :=
  le_inf hle fun x (hx : x ∈ L') ↦ (subset_span hx : x ∈ span ℝ (L' : Set E))

omit [FiniteDimensional ℝ E] in
/-- Let $E$ be a real inner product space and $L' \subseteq L$ two $\mathbb{Z}$-submodules of $E$.
Then the saturation $L \cap \operatorname{span}_{\mathbb{R}} L'$ of $L'$ in $L$ has the same real
span as $L'$. -/
theorem span_saturation {L L' : Submodule ℤ E} (hle : L' ≤ L) :
    span ℝ (saturation L L' : Set E) = span ℝ (L' : Set E) := by
  apply le_antisymm
  · rw [span_le]
    exact fun x hx ↦ (Submodule.mem_inf.1 hx).2
  · exact span_mono (le_saturation hle)

omit [FiniteDimensional ℝ E] in
/-- **Primitivity of the saturation.** Let $E$ be a real inner product space and $L' \subseteq L$
two $\mathbb{Z}$-submodules of $E$. Then the saturation $S = L \cap \operatorname{span}_{\mathbb{R}}
L'$ of $L'$ in $L$ is primitive in $L$: $S \subseteq L$, and every point of $L$ in the real span of
$S$ lies in $S$. -/
theorem isPrimitive_saturation {L L' : Submodule ℤ E} (hle : L' ≤ L) :
    IsPrimitive L (saturation L L') := by
  refine ⟨saturation_le L L', fun x hx hxs ↦ Submodule.mem_inf.2 ⟨hx, ?_⟩⟩
  rw [span_saturation hle] at hxs
  exact hxs

/-- **Rank of the saturation.** Let $E$ be a finite-dimensional real inner product space,
$L \subseteq E$ a discrete $\mathbb{Z}$-submodule, and $L' \subseteq L$ a $\mathbb{Z}$-submodule.
Then the saturation $L \cap \operatorname{span}_{\mathbb{R}} L'$ of $L'$ in $L$ has the same rank as
$L'$, as $\mathbb{Z}$-modules. -/
theorem finrank_saturation {L L' : Submodule ℤ E} [DiscreteTopology L] (hle : L' ≤ L) :
    finrank ℤ (saturation L L') = finrank ℤ L' := by
  have := discreteTopology_of_le (saturation_le L L')
  have := discreteTopology_of_le hle
  rw [finrank_eq_finrank_span, finrank_eq_finrank_span L', span_saturation hle]

/-- **Determinant of the saturation.** Let $E$ be a finite-dimensional real inner product space,
$L \subseteq E$ a discrete $\mathbb{Z}$-submodule, and $L' \subseteq L$ a $\mathbb{Z}$-submodule.
Then $\det (L \cap \operatorname{span}_{\mathbb{R}} L') \le \det L'$, where $\det$ denotes the
determinant of a lattice (the square root of the determinant of the Gram matrix of a
$\mathbb{Z}$-basis; $1$ for the zero lattice, and $0$ for a $\mathbb{Z}$-submodule that is not
discrete). -/
theorem latticeDet_saturation_le {L L' : Submodule ℤ E} [DiscreteTopology L] (hle : L' ≤ L) :
    latticeDet (saturation L L') ≤ latticeDet L' := by
  have := discreteTopology_of_le (saturation_le L L')
  exact latticeDet_le_of_le_of_finrank_eq (le_saturation hle) (finrank_saturation hle).symm

/-! ### Lifting sublattices of the quotient -/

/-- **Lift of a sublattice of the quotient.** Let $E$ be a finite-dimensional real inner product
space, $L, L', M \subseteq E$ three $\mathbb{Z}$-submodules; let
$W = \operatorname{span}_{\mathbb{R}} L'$ and let $\pi$ be the orthogonal projection of $E$ onto the
orthogonal complement $W^\perp$. The lift of $M$ is $\{x \in L : \pi(x) \in M\}$, the set of points
of $L$ whose projection lies in $M$. It is used for $M$ contained in the quotient lattice
$L/L' = \pi(L)$, but the definition makes sense for every $M$.

Source: defined here. -/
noncomputable def liftLattice (L L' M : Submodule ℤ E) : Submodule ℤ E :=
  L ⊓ M.comap ((span ℝ (L' : Set E))ᗮ.starProjection.toLinearMap.restrictScalars ℤ)

/-- Let $E$ be a finite-dimensional real inner product space, $L, L', M \subseteq E$ three
$\mathbb{Z}$-submodules; let $W = \operatorname{span}_{\mathbb{R}} L'$ and let $\pi$ be the
orthogonal projection of $E$ onto the orthogonal complement $W^\perp$. Then the lift
$N = \{x \in L : \pi(x) \in M\}$ of $M$ is contained in $L$. -/
theorem liftLattice_le (L L' M : Submodule ℤ E) : liftLattice L L' M ≤ L := inf_le_left

/-- Let $E$ be a finite-dimensional real inner product space, $L' \subseteq L$ two
$\mathbb{Z}$-submodules of $E$ and $M \subseteq E$ any $\mathbb{Z}$-submodule; let
$W = \operatorname{span}_{\mathbb{R}} L'$ and let $\pi$ be the orthogonal projection of $E$ onto the
orthogonal complement $W^\perp$. Then $L'$ is contained in the lift $N = \{x \in L : \pi(x) \in M\}$
of $M$. -/
theorem le_liftLattice {L L' : Submodule ℤ E} (M : Submodule ℤ E) (hle : L' ≤ L) :
    L' ≤ liftLattice L L' M := by
  intro x hx
  refine Submodule.mem_inf.2 ⟨hle hx, ?_⟩
  change (span ℝ (L' : Set E))ᗮ.starProjection x ∈ M
  rw [(starProjection_apply_eq_zero_iff _).2
    (Submodule.le_orthogonal_orthogonal _ (subset_span hx))]
  exact zero_mem M

/-- Let $E$ be a finite-dimensional real inner product space, $L' \subseteq L$ two
$\mathbb{Z}$-submodules of $E$ with $L'$ primitive in $L$, where $L'$ is primitive in $L$ when
$L' \subseteq L$ and every point of $L$ in the real span of $L'$ lies in $L'$, and $M \subseteq E$
any $\mathbb{Z}$-submodule; let $W = \operatorname{span}_{\mathbb{R}} L'$ and let $\pi$ be the
orthogonal projection of $E$ onto the orthogonal complement $W^\perp$. Then $L'$ is primitive in the
lift $N = \{x \in L : \pi(x) \in M\}$ of $M$. -/
theorem isPrimitive_liftLattice {L L' : Submodule ℤ E} (M : Submodule ℤ E)
    (hp : IsPrimitive L L') : IsPrimitive (liftLattice L L' M) L' :=
  hp.mono (le_liftLattice M hp.1) (liftLattice_le L L' M)

/-- **Projection of the lift.** Let $E$ be a finite-dimensional real inner product space,
$L, L', M \subseteq E$ three $\mathbb{Z}$-submodules; let $W = \operatorname{span}_{\mathbb{R}} L'$
and let $\pi$ be the orthogonal projection of $E$ onto the orthogonal complement $W^\perp$, and
assume that $M$ is contained in the quotient lattice $L/L' = \pi(L)$. Then the lift
$N = \{x \in L : \pi(x) \in M\}$ of $M$ has quotient lattice $N/L' = \pi(N) = M$. -/
theorem quotLattice_liftLattice {L L' M : Submodule ℤ E} (hM : M ≤ quotLattice L L') :
    quotLattice (liftLattice L L' M) L' = M := by
  apply le_antisymm
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_quotLattice.1 hy
    exact (Submodule.mem_inf.1 hx).2
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_quotLattice.1 (hM hy)
    exact mem_quotLattice.2 ⟨x, Submodule.mem_inf.2 ⟨hx, hy⟩, rfl⟩

/-- **Uniqueness of the lift.** Let $E$ be a finite-dimensional real inner product space,
$L, L', M, N \subseteq E$ four $\mathbb{Z}$-submodules with $L'$ primitive in $L$, where $L'$ is
primitive in $L$ when $L' \subseteq L$ and every point of $L$ in the real span of $L'$ lies in $L'$,
and $L' \subseteq N \subseteq L$; let $W = \operatorname{span}_{\mathbb{R}} L'$ and let $\pi$ be the
orthogonal projection of $E$ onto the orthogonal complement $W^\perp$. If $\pi(N) = M$, that is, if
the quotient lattice $N/L'$ is $M$, then $N = \{x \in L : \pi(x) \in M\}$, the lift of $M$. -/
theorem eq_liftLattice {L L' M N : Submodule ℤ E} (hp : IsPrimitive L L') (hL'N : L' ≤ N)
    (hNL : N ≤ L) (hN : quotLattice N L' = M) : N = liftLattice L L' M := by
  apply le_antisymm
  · intro x hx
    exact Submodule.mem_inf.2 ⟨hNL hx, hN ▸ mem_quotLattice.2 ⟨x, hx, rfl⟩⟩
  · intro x hx
    obtain ⟨hxL, hxM⟩ := Submodule.mem_inf.1 hx
    have hxM' : (span ℝ (L' : Set E))ᗮ.starProjection x ∈ quotLattice N L' := by
      rw [hN]
      exact hxM
    obtain ⟨n, hn, hnx⟩ := mem_quotLattice.1 hxM'
    have : x - n ∈ L' :=
      (starProjection_eq_zero_iff_of_isPrimitive hp (sub_mem hxL (hNL hn))).1
        (by rw [map_sub, hnx, sub_self])
    simpa using add_mem (hL'N this) hn

/-- **Primitivity of the lift.** Let $E$ be a finite-dimensional real inner product space,
$L, L', M \subseteq E$ three $\mathbb{Z}$-submodules; let $W = \operatorname{span}_{\mathbb{R}} L'$
and let $\pi$ be the orthogonal projection of $E$ onto the orthogonal complement $W^\perp$. If $M$
is primitive in the quotient lattice $L/L' = \pi(L)$, then the lift $N = \{x \in L : \pi(x) \in M\}$
of $M$ is primitive in $L$, where $L'$ is primitive in $L$ when $L' \subseteq L$ and every point of
$L$ in the real span of $L'$ lies in $L'$. -/
theorem isPrimitive_liftLattice_left {L L' M : Submodule ℤ E}
    (hM : IsPrimitive (quotLattice L L') M) : IsPrimitive L (liftLattice L L' M) := by
  refine ⟨liftLattice_le L L' M, fun x hx hxs ↦ Submodule.mem_inf.2 ⟨hx, ?_⟩⟩
  change (span ℝ (L' : Set E))ᗮ.starProjection x ∈ M
  have h1 : (span ℝ (L' : Set E))ᗮ.starProjection x ∈
      (span ℝ (liftLattice L L' M : Set E)).map
        (span ℝ (L' : Set E))ᗮ.starProjection.toLinearMap :=
    mem_map_of_mem hxs
  rw [Submodule.map_span] at h1
  have h2 : (span ℝ (L' : Set E))ᗮ.starProjection x ∈ span ℝ (M : Set E) := by
    refine span_mono ?_ h1
    rintro _ ⟨y, hy, rfl⟩
    exact (Submodule.mem_inf.1 hy).2
  exact hM.2 _ (mem_quotLattice.2 ⟨x, hx, rfl⟩) h2

/-- **Determinant of the lift.** Let $E$ be a finite-dimensional real inner product space,
$L \subseteq E$ a discrete $\mathbb{Z}$-submodule, $L'$ a $\mathbb{Z}$-submodule primitive in $L$,
where $L'$ is primitive in $L$ when $L' \subseteq L$ and every point of $L$ in the real span of $L'$
lies in $L'$, and $M$ a $\mathbb{Z}$-submodule; let $W = \operatorname{span}_{\mathbb{R}} L'$ and
let $\pi$ be the orthogonal projection of $E$ onto the orthogonal complement $W^\perp$, and assume
that $M$ is contained in the quotient lattice $L/L' = \pi(L)$. Then the lift
$N = \{x \in L : \pi(x) \in M\}$ of $M$ has $\det N = \det L' \det M$, where $\det$ denotes the
determinant of a lattice (the square root of the determinant of the Gram matrix of a
$\mathbb{Z}$-basis; $1$ for the zero lattice, and $0$ for a $\mathbb{Z}$-submodule that is not
discrete). -/
theorem latticeDet_liftLattice {L L' M : Submodule ℤ E} [DiscreteTopology L]
    (hp : IsPrimitive L L') (hM : M ≤ quotLattice L L') :
    latticeDet (liftLattice L L' M) = latticeDet L' * latticeDet M := by
  have := discreteTopology_of_le (liftLattice_le L L' M)
  rw [latticeDet_eq_mul_latticeDet_quotLattice (isPrimitive_liftLattice M hp),
    quotLattice_liftLattice hM]

/-- **Rank of the lift.** Let $E$ be a finite-dimensional real inner product space, $L \subseteq E$
a discrete $\mathbb{Z}$-submodule, $L'$ a $\mathbb{Z}$-submodule primitive in $L$, where $L'$ is
primitive in $L$ when $L' \subseteq L$ and every point of $L$ in the real span of $L'$ lies in $L'$,
and $M$ a $\mathbb{Z}$-submodule; let $W = \operatorname{span}_{\mathbb{R}} L'$ and let $\pi$ be the
orthogonal projection of $E$ onto the orthogonal complement $W^\perp$, and assume that $M$ is
contained in the quotient lattice $L/L' = \pi(L)$. Then the lift $N = \{x \in L : \pi(x) \in M\}$ of
$M$ has $\operatorname{rank} N = \operatorname{rank} L' + \operatorname{rank} M$, with ranks as
$\mathbb{Z}$-modules. -/
theorem finrank_liftLattice {L L' M : Submodule ℤ E} [DiscreteTopology L]
    (hp : IsPrimitive L L') (hM : M ≤ quotLattice L L') :
    finrank ℤ (liftLattice L L' M) = finrank ℤ L' + finrank ℤ M := by
  have := discreteTopology_of_le (liftLattice_le L L' M)
  have := finrank_quotLattice_add_finrank (isPrimitive_liftLattice M hp)
  rw [quotLattice_liftLattice hM] at this
  omega

/-- **Lifting sublattices of the quotient.** Let $E$ be a finite-dimensional real inner product
space, $L \subseteq E$ a discrete $\mathbb{Z}$-submodule, $L'$ a $\mathbb{Z}$-submodule primitive in
$L$, where $L'$ is primitive in $L$ when $L' \subseteq L$ and every point of $L$ in the real span of
$L'$ lies in $L'$, and $M$ a $\mathbb{Z}$-submodule; let $W = \operatorname{span}_{\mathbb{R}} L'$
and let $\pi$ be the orthogonal projection of $E$ onto the orthogonal complement $W^\perp$, and
assume that $M$ is contained in the quotient lattice $L/L' = \pi(L)$. Then there is a
$\mathbb{Z}$-submodule $N$ with $L' \subseteq N \subseteq L$, $L'$ primitive in $N$, quotient
lattice $N/L' = \pi(N) = M$, and $\det N = \det L' \det M$, where $\det$ denotes the determinant of
a lattice (the square root of the determinant of the Gram matrix of a $\mathbb{Z}$-basis; $1$ for
the zero lattice, and $0$ for a $\mathbb{Z}$-submodule that is not discrete); moreover $N$ is
primitive in $L$ whenever $M$ is primitive in $\pi(L)$. -/
theorem exists_eq_quotLattice {L L' M : Submodule ℤ E} [DiscreteTopology L]
    (hp : IsPrimitive L L') (hM : M ≤ quotLattice L L') :
    ∃ N : Submodule ℤ E, L' ≤ N ∧ N ≤ L ∧ IsPrimitive N L' ∧ quotLattice N L' = M ∧
      latticeDet N = latticeDet L' * latticeDet M ∧
      (IsPrimitive (quotLattice L L') M → IsPrimitive L N) :=
  ⟨liftLattice L L' M, le_liftLattice M hp.1, liftLattice_le L L' M, isPrimitive_liftLattice M hp,
    quotLattice_liftLattice hM, latticeDet_liftLattice hp hM, isPrimitive_liftLattice_left⟩

/-! ### Uncrossing -/

/-- **Uncrossing, ranks.** Let $E$ be a finite-dimensional real inner product space, $L \subseteq E$
a discrete $\mathbb{Z}$-submodule, and $L_1, L_2 \subseteq L$ two $\mathbb{Z}$-submodules. Then,
with ranks as $\mathbb{Z}$-modules,

$$\operatorname{rank}(L_1 \cap L_2) + \operatorname{rank}(L_1 + L_2)
= \operatorname{rank} L_1 + \operatorname{rank} L_2.$$ -/
theorem finrank_inf_add_finrank_sup {L L₁ L₂ : Submodule ℤ E} [DiscreteTopology L]
    (h₁ : L₁ ≤ L) (h₂ : L₂ ≤ L) :
    finrank ℤ ↥(L₁ ⊓ L₂) + finrank ℤ ↥(L₁ ⊔ L₂) = finrank ℤ L₁ + finrank ℤ L₂ := by
  have := discreteTopology_of_le h₁
  have := discreteTopology_of_le h₂
  have := discreteTopology_of_le (sup_le h₁ h₂)
  have := discreteTopology_of_le (inf_le_left.trans h₁ : L₁ ⊓ L₂ ≤ L)
  have h := Submodule.rank_sup_add_rank_inf_eq L₁ L₂
  rw [← Module.finrank_eq_rank, ← Module.finrank_eq_rank, ← Module.finrank_eq_rank,
    ← Module.finrank_eq_rank] at h
  norm_cast at h
  omega

/-- Let $E$ be a finite-dimensional real inner product space and $M_1, M_2 \subseteq E$ two
$\mathbb{Z}$-submodules with $M_1 \cap M_2 = \{0\}$ and $M_1 + M_2$ discrete. Then
$\det (M_1 + M_2) \le \det M_1 \det M_2$, where $\det$ denotes the determinant of a lattice (the
square root of the determinant of the Gram matrix of a $\mathbb{Z}$-basis; $1$ for the zero lattice,
and $0$ for a $\mathbb{Z}$-submodule that is not discrete). -/
theorem latticeDet_sup_le_of_inf_eq_bot {M₁ M₂ : Submodule ℤ E} [DiscreteTopology ↥(M₁ ⊔ M₂)]
    (h : M₁ ⊓ M₂ = ⊥) : latticeDet (M₁ ⊔ M₂) ≤ latticeDet M₁ * latticeDet M₂ := by
  have := discreteTopology_of_le (le_sup_left : M₁ ≤ M₁ ⊔ M₂)
  have := discreteTopology_of_le (le_sup_right : M₂ ≤ M₁ ⊔ M₂)
  let a := fun i ↦ (finBasis ℤ M₁ i : E)
  let c := fun j ↦ (finBasis ℤ M₂ j : E)
  have hspan : span ℤ (Set.range (Sum.elim a c)) = M₁ ⊔ M₂ := by
    rw [Set.Sum.elim_range, span_union, span_range_basis_coe, span_range_basis_coe]
  have hrank : finrank ℤ ↥(M₁ ⊔ M₂) = finrank ℤ M₁ + finrank ℤ M₂ := by
    have := finrank_inf_add_finrank_sup (L := M₁ ⊔ M₂) le_sup_left le_sup_right
    rw [h, finrank_bot] at this
    omega
  have hli : LinearIndependent ℝ (Sum.elim a c) := by
    rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, ← span_span_of_tower ℤ, hspan,
      ← finrank_eq_finrank_span, hrank]
    simp
  rw [← hspan, latticeDet_span hli, latticeDet_eq_of_basis M₁ (finBasis ℤ M₁),
    latticeDet_eq_of_basis M₂ (finBasis ℤ M₂),
    ← Real.sqrt_mul (det_gram_pos_of_basis M₁ _).le]
  apply Real.sqrt_le_sqrt
  rw [det_gram_sum_elim]
  exact mul_le_mul_of_nonneg_left (det_gram_starProjection_le _ _)
    (det_gram_pos_of_basis M₁ _).le

/-- **Uncrossing.** Let $E$ be a finite-dimensional real inner product space, $L \subseteq E$ a
discrete $\mathbb{Z}$-submodule, and $L_1, L_2$ two $\mathbb{Z}$-submodules primitive in $L$, where
a $\mathbb{Z}$-submodule $L'$ is primitive in $L$ when $L' \subseteq L$ and every point of $L$ in
the real span of $L'$ lies in $L'$. Then
$\det (L_1 \cap L_2) \det (L_1 + L_2) \le \det L_1 \det L_2$, where $\det$ denotes the determinant
of a lattice (the square root of the determinant of the Gram matrix of a $\mathbb{Z}$-basis; $1$ for
the zero lattice, and $0$ for a $\mathbb{Z}$-submodule that is not discrete).

Source: O. Regev and N. Stephens-Davidowitz, *A reverse Minkowski theorem*, Annals of Mathematics
199 (2024); arXiv:1611.05979v6, Section 2.4, Lemma 2.4, the determinant inequality (numbering of
arXiv v6) (not read; unverified). -/
theorem latticeDet_inf_mul_latticeDet_sup_le {L L₁ L₂ : Submodule ℤ E} [DiscreteTopology L]
    (h₁ : IsPrimitive L L₁) (h₂ : IsPrimitive L L₂) :
    latticeDet (L₁ ⊓ L₂) * latticeDet (L₁ ⊔ L₂) ≤ latticeDet L₁ * latticeDet L₂ := by
  have hI : IsPrimitive L (L₁ ⊓ L₂) :=
    ⟨inf_le_left.trans h₁.1, fun x hx hxs ↦ Submodule.mem_inf.2
      ⟨h₁.2 x hx (span_mono (SetLike.coe_subset_coe.2 inf_le_left) hxs),
        h₂.2 x hx (span_mono (SetLike.coe_subset_coe.2 inf_le_right) hxs)⟩⟩
  have := discreteTopology_of_le h₁.1
  have := discreteTopology_of_le h₂.1
  have := discreteTopology_of_le (sup_le h₁.1 h₂.1)
  have hS := latticeDet_eq_mul_latticeDet_quotLattice
    (hI.mono (inf_le_left.trans le_sup_left) (sup_le h₁.1 h₂.1))
  have hL₁ := latticeDet_eq_mul_latticeDet_quotLattice (hI.mono inf_le_left h₁.1)
  have hL₂ := latticeDet_eq_mul_latticeDet_quotLattice (hI.mono inf_le_right h₂.1)
  have hdisc : DiscreteTopology ↥(quotLattice (L₁ ⊔ L₂) (L₁ ⊓ L₂)) :=
    discreteTopology_quotLattice (hI.mono (inf_le_left.trans le_sup_left) (sup_le h₁.1 h₂.1))
  rw [quotLattice_sup] at hS hdisc
  have hbot : quotLattice L₁ (L₁ ⊓ L₂) ⊓ quotLattice L₂ (L₁ ⊓ L₂) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro y hy
    obtain ⟨hy₁, hy₂⟩ := Submodule.mem_inf.1 hy
    obtain ⟨x₁, hx₁, rfl⟩ := mem_quotLattice.1 hy₁
    obtain ⟨x₂, hx₂, hx₂y⟩ := mem_quotLattice.1 hy₂
    have h12 : x₁ - x₂ ∈ L₁ ⊓ L₂ :=
      (starProjection_eq_zero_iff_of_isPrimitive hI (sub_mem (h₁.1 hx₁) (h₂.1 hx₂))).1
        (by rw [map_sub, hx₂y, sub_self])
    have hx₁₂ : x₁ ∈ L₂ := by
      simpa using add_mem (Submodule.mem_inf.1 h12).2 hx₂
    exact (starProjection_eq_zero_iff_of_isPrimitive hI (h₁.1 hx₁)).2
      (Submodule.mem_inf.2 ⟨hx₁, hx₁₂⟩)
  have hle := latticeDet_sup_le_of_inf_eq_bot hbot
  have hI0 := latticeDet_nonneg (L₁ ⊓ L₂)
  rw [hS, hL₁, hL₂]
  calc latticeDet (L₁ ⊓ L₂) *
        (latticeDet (L₁ ⊓ L₂) *
          latticeDet (quotLattice L₁ (L₁ ⊓ L₂) ⊔ quotLattice L₂ (L₁ ⊓ L₂)))
      ≤ latticeDet (L₁ ⊓ L₂) * (latticeDet (L₁ ⊓ L₂) *
          (latticeDet (quotLattice L₁ (L₁ ⊓ L₂)) * latticeDet (quotLattice L₂ (L₁ ⊓ L₂)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle hI0) hI0
    _ = _ := by ring

/-! ### The basis-matrix formula for the determinant -/

/-- **Basis-matrix formula.** Let $n$ be a natural number, $\mathbb{R}^n$ the Euclidean space, and
$L \subseteq \mathbb{R}^n$ a discrete $\mathbb{Z}$-submodule of rank $k$. Let $B$ be the real
$n \times k$ matrix whose columns are the vectors of the $\mathbb{Z}$-basis of $L$ that the
definition of the determinant of a lattice fixes. Then $\sqrt{\det (B^T B)} = \det L$, where $\det$
denotes the determinant of a lattice (the square root of the determinant of the Gram matrix of a
$\mathbb{Z}$-basis; $1$ for the zero lattice, and $0$ for a $\mathbb{Z}$-submodule that is not
discrete). -/
theorem sqrt_det_transpose_mul_eq_latticeDet {n : ℕ}
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology L] :
    let B : Matrix (Fin n) (Fin (finrank ℤ L)) ℝ := (Matrix.of fun i ↦ (finBasis ℤ L) i).transpose
    √(B.transpose * B).det = latticeDet L := by
  intro B
  rw [latticeDet_eq_sqrt_det_gram]
  congr 2
  ext i j
  simp [B, Matrix.mul_apply, Matrix.gram_apply, PiLp.inner_apply, mul_comm]

end MathlibExt.GeometryOfNumbers
