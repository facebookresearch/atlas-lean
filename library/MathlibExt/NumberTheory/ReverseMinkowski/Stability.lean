/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ReverseMinkowski.DetFinite
public import MathlibExt.NumberTheory.ReverseMinkowski.LatticeMass
public import MathlibExt.NumberTheory.ReverseMinkowski.Sublattice
public import MathlibExt.NumberTheory.ReverseMinkowski.Voronoi

/-!
# Stable lattices

This file proves the properties of stable lattices that the proof of the reverse Minkowski
theorem of Regev and Stephens-Davidowitz (not read; unverified) uses.

* `IsStable.closedBall_subset_voronoiCell`: since the nonzero vectors of a stable lattice have
  norm at least `1` (`one_le_norm_of_isStable`), its Voronoi cell contains the ball of radius
  `1/2`.
* `IsStable.sup`: the orthogonal direct sum of two stable lattices is stable.
* `IsStable.comap_span` and `IsStable.comap_quotLattice`: for a stable lattice `L` and a primitive
  sublattice `L'` of determinant `1`, the lattices `L'` and `L / L'`, moved into the real span `W`
  of `L'` and into `Wᗮ`, are stable, and of full rank there when `L` has full rank.
* `exists_isStable_latticeMass_le`: for a full-rank lattice `L` all of whose sublattices have
  determinant at least `1`, there is a full-rank stable lattice `M` of the same space with
  `ρ_s(L) ≤ ρ_s(M)`. The proof follows O. Regev and N. Stephens-Davidowitz, *A reverse
  Minkowski theorem*, Annals of Mathematics 199 (2024); arXiv:1611.05979v6,
  Section 4.2, proof of Theorem 1.2 (not read; unverified), but uses only the first step of the
  canonical filtration: a nonzero primitive sublattice `L₁` of least slope
  `log det(L₁) / rank(L₁)`, rescaled to determinant `1`, is stable, the rescaled quotient satisfies
  the hypothesis again, and induction on the dimension finishes.

## References

* O. Regev and N. Stephens-Davidowitz, *A reverse Minkowski theorem*, Annals of Mathematics 199
  (2024); arXiv:1611.05979v6, Section 2.4, Lemma 2.4 and Proposition 2.5 (not read; unverified).
* O. Regev and N. Stephens-Davidowitz, *A reverse Minkowski theorem*, Annals of Mathematics 199
  (2024); arXiv:1611.05979v6, Section 4.2, proof of Theorem 1.2 (not read; unverified).
-/

@[expose] public section

namespace MathlibExt.GeometryOfNumbers

set_option autoImplicit false

universe u

open Module Real Submodule
open scoped RealInnerProductSpace

section Basic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Discreteness from a nonzero determinant.** Let $E$ be a finite-dimensional real inner
product space and $L$ a $\mathbb{Z}$-submodule of $E$ with $\det(L) \neq 0$. Then $L$ is discrete.

The determinant of a discrete $\mathbb{Z}$-submodule with $\mathbb{Z}$-basis $b_1, \dots, b_k$ is
$\sqrt{\det(\langle b_i, b_j \rangle)_{i,j}}$ (so the zero lattice has determinant $1$), and a
$\mathbb{Z}$-submodule that is not discrete is given determinant $0$. -/
theorem discreteTopology_of_latticeDet_ne_zero {L : Submodule ℤ E} (h : latticeDet L ≠ 0) :
    DiscreteTopology L := by
  by_contra hL
  exact h (by simp [latticeDet, hL])

/-- **Lattices of rank zero.** Let $E$ be a finite-dimensional real inner product space and $L$ a
discrete $\mathbb{Z}$-submodule of $E$ of rank $0$. Then $\det(L) = 1$, the Gram determinant of the
empty basis.

The determinant of a discrete $\mathbb{Z}$-submodule with $\mathbb{Z}$-basis $b_1, \dots, b_k$ is
$\sqrt{\det(\langle b_i, b_j \rangle)_{i,j}}$ (so the zero lattice has determinant $1$), and a
$\mathbb{Z}$-submodule that is not discrete is given determinant $0$. -/
theorem latticeDet_eq_one_of_finrank_eq_zero (L : Submodule ℤ E) [DiscreteTopology L]
    (h : finrank ℤ L = 0) : latticeDet L = 1 := by
  rw [latticeDet_eq_sqrt_det_gram]
  have : IsEmpty (Fin (finrank ℤ L)) := by rw [h]; infer_instance
  simp [Matrix.det_isEmpty]

end Basic

section Subspace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (W : Submodule ℝ E)

omit [FiniteDimensional ℝ E] in
private theorem mem_of_mem_map_subtype {N : Submodule ℤ W} {x : E}
    (hx : x ∈ N.map (W.subtype.restrictScalars ℤ)) : x ∈ W := by
  obtain ⟨z, _, rfl⟩ := Submodule.mem_map.1 hx
  exact z.2

omit [FiniteDimensional ℝ E] in
private theorem mk_mem_of_mem_map_subtype {N : Submodule ℤ W} {x : E}
    (hx : x ∈ N.map (W.subtype.restrictScalars ℤ)) :
    (⟨x, mem_of_mem_map_subtype W hx⟩ : W) ∈ N := by
  obtain ⟨z, hz, rfl⟩ := Submodule.mem_map.1 hx
  exact hz

omit [FiniteDimensional ℝ E] in
/-- **Discreteness from a subspace to the whole space.** Let $W$ be a real subspace of a real
inner product space $E$. A $\mathbb{Z}$-submodule of $W$ is regarded as a $\mathbb{Z}$-submodule of
$E$ through the inclusion of $W$ in $E$. If a $\mathbb{Z}$-submodule $N$ of $W$ is discrete, then
$N$ is discrete as a $\mathbb{Z}$-submodule of $E$. -/
theorem discreteTopology_map_subtype (N : Submodule ℤ W) [DiscreteTopology N] :
    DiscreteTopology (N.map (W.subtype.restrictScalars ℤ)) := by
  refine DiscreteTopology.of_continuous_injective
    (f := fun y : N.map (W.subtype.restrictScalars ℤ) ↦
      (⟨⟨(y : E), mem_of_mem_map_subtype W y.2⟩, mk_mem_of_mem_map_subtype W y.2⟩ : N)) ?_ ?_
  · exact (continuous_subtype_val.subtype_mk _).subtype_mk _
  · intro a b h
    exact Subtype.ext (congrArg (fun z : N ↦ ((z : W) : E)) h)

omit [FiniteDimensional ℝ E] in
/-- **Discreteness from the whole space to a subspace.** Let $W$ be a real subspace of a real
inner product space $E$. A $\mathbb{Z}$-submodule of $W$ is regarded as a $\mathbb{Z}$-submodule of
$E$ through the inclusion of $W$ in $E$. If a $\mathbb{Z}$-submodule $N$ of $W$ is discrete as a
$\mathbb{Z}$-submodule of $E$, then it is discrete as a $\mathbb{Z}$-submodule of $W$. -/
theorem discreteTopology_of_map_subtype (N : Submodule ℤ W)
    [DiscreteTopology (N.map (W.subtype.restrictScalars ℤ))] : DiscreteTopology N := by
  refine DiscreteTopology.of_continuous_injective
    (f := fun z : N ↦ (⟨((z : W) : E), Submodule.mem_map_of_mem z.2⟩ :
      N.map (W.subtype.restrictScalars ℤ))) ?_ ?_
  · exact (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  · intro a b h
    have h' := congrArg Subtype.val h
    simp only at h'
    exact Subtype.ext (Subtype.ext h')

omit [FiniteDimensional ℝ E] in
/-- **Submodules contained in a subspace.** Let $W$ be a real subspace of a real inner product space
$E$. A $\mathbb{Z}$-submodule of $W$ is regarded as a $\mathbb{Z}$-submodule of $E$ through the
inclusion of $W$ in $E$. A $\mathbb{Z}$-submodule $L$ of $E$ contained in $W$ is a
$\mathbb{Z}$-submodule of $W$, and regarding it again as a $\mathbb{Z}$-submodule of $E$ gives back
$L$. -/
theorem map_comap_subtype {L : Submodule ℤ E} (hL : L ≤ W.restrictScalars ℤ) :
    (L.comap (W.subtype.restrictScalars ℤ)).map (W.subtype.restrictScalars ℤ) = L := by
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact hz
  · intro hx
    exact ⟨⟨x, hL hx⟩, hx, rfl⟩

omit [FiniteDimensional ℝ E] in
/-- **Submodules of a subspace, regarded in the whole space.** Let $W$ be a real subspace of a real
inner product space $E$. A $\mathbb{Z}$-submodule of $W$ is regarded as a $\mathbb{Z}$-submodule of
$E$ through the inclusion of $W$ in $E$. Every $\mathbb{Z}$-submodule of $W$, regarded as a
$\mathbb{Z}$-submodule of $E$, is contained in $W$. -/
theorem map_subtype_le (N : Submodule ℤ W) :
    N.map (W.subtype.restrictScalars ℤ) ≤ W.restrictScalars ℤ :=
  fun _ hx ↦ mem_of_mem_map_subtype W hx

omit [FiniteDimensional ℝ E] in
/-- **Back from the whole space to the subspace.** Let $W$ be a real subspace of a real inner
product space $E$. A $\mathbb{Z}$-submodule of $W$ is regarded as a $\mathbb{Z}$-submodule of $E$
through the inclusion of $W$ in $E$. For a $\mathbb{Z}$-submodule $N$ of $W$, the points of $W$ that
lie in $N$ regarded as a subset of $E$ are exactly the points of $N$. -/
theorem comap_map_subtype (N : Submodule ℤ W) :
    (N.map (W.subtype.restrictScalars ℤ)).comap (W.subtype.restrictScalars ℤ) = N :=
  Submodule.comap_map_eq_of_injective Subtype.val_injective N

/-- **The determinant and the ambient space.** Let $W$ be a real subspace of a
finite-dimensional real inner product space $E$. A $\mathbb{Z}$-submodule of $W$ is regarded as a
$\mathbb{Z}$-submodule of $E$ through the inclusion of $W$ in $E$. For a discrete
$\mathbb{Z}$-submodule $N$ of $W$, the determinant of $N$ as a $\mathbb{Z}$-submodule of $E$ equals
its determinant as a $\mathbb{Z}$-submodule of $W$.

The determinant of a discrete $\mathbb{Z}$-submodule with $\mathbb{Z}$-basis $b_1, \dots, b_k$ is
$\sqrt{\det(\langle b_i, b_j \rangle)_{i,j}}$ (so the zero lattice has determinant $1$), and a
$\mathbb{Z}$-submodule that is not discrete is given determinant $0$. -/
theorem latticeDet_map_subtype (N : Submodule ℤ W) [DiscreteTopology N] :
    latticeDet (N.map (W.subtype.restrictScalars ℤ)) = latticeDet N := by
  classical
  have := discreteTopology_map_subtype W N
  let e := Submodule.equivMapOfInjective (W.subtype.restrictScalars ℤ) Subtype.val_injective N
  let b := (finBasis ℤ N).map e
  rw [latticeDet_eq_of_basis _ b, latticeDet_eq_sqrt_det_gram]
  congr 2

omit [FiniteDimensional ℝ E] in
/-- **The rank and the ambient space.** Let $W$ be a real subspace of a real inner
product space $E$. A $\mathbb{Z}$-submodule of $W$ is regarded as a $\mathbb{Z}$-submodule of $E$
through the inclusion of $W$ in $E$. A $\mathbb{Z}$-submodule $N$ of $W$ has the same rank as a
$\mathbb{Z}$-submodule of $W$ and of $E$. Here the rank is the cardinal rank as a natural number:
a finite rank is returned as it is, and an infinite rank is reported as $0$. -/
theorem finrank_map_subtype (N : Submodule ℤ W) :
    finrank ℤ (N.map (W.subtype.restrictScalars ℤ)) = finrank ℤ N :=
  (Submodule.equivMapOfInjective (W.subtype.restrictScalars ℤ) Subtype.val_injective
    N).finrank_eq.symm

omit [FiniteDimensional ℝ E] in
/-- **The Gaussian mass and the ambient space.** Let $W$ be a real subspace of a real
inner product space $E$. A $\mathbb{Z}$-submodule of $W$ is regarded as a $\mathbb{Z}$-submodule of
$E$ through the inclusion of $W$ in $E$. For every real number $s$ and every $\mathbb{Z}$-submodule
$N$ of $W$, the Gaussian mass $\rho_s(N) = \sum_{y \in N} e^{-\pi \|y\|^2/s^2}$ is the same whether
$N$ is regarded in $W$ or in $E$. A sum that does not converge is given the value $0$, and for
$s = 0$ the convention $x/0 = 0$ makes every term equal to $1$. -/
theorem latticeMass_map_subtype (s : ℝ) (N : Submodule ℤ W) :
    latticeMass s (N.map (W.subtype.restrictScalars ℤ)) = latticeMass s N := by
  unfold latticeMass
  let e := (Submodule.equivMapOfInjective (W.subtype.restrictScalars ℤ) Subtype.val_injective
    N).toEquiv
  rw [← e.tsum_eq]
  congr 1

/-- **Stability and the ambient space.** Let $W$ be a real subspace of a
finite-dimensional real inner product space $E$. A $\mathbb{Z}$-submodule of $W$ is regarded as a
$\mathbb{Z}$-submodule of $E$ through the inclusion of $W$ in $E$. A $\mathbb{Z}$-submodule $N$ of
$W$ is stable as a $\mathbb{Z}$-submodule of $E$ if and only if it is stable as a
$\mathbb{Z}$-submodule of $W$.

A $\mathbb{Z}$-submodule $L$ is stable when $\det(L) = 1$ and $\det(L') \ge 1$ for every subgroup
$L' \subseteq L$. The determinant of a discrete $\mathbb{Z}$-submodule with $\mathbb{Z}$-basis
$b_1, \dots, b_k$ is $\sqrt{\det(\langle b_i, b_j \rangle)_{i,j}}$ (so the zero lattice has
determinant $1$), and a $\mathbb{Z}$-submodule that is not discrete is given determinant $0$. -/
theorem isStable_map_subtype_iff (N : Submodule ℤ W) :
    IsStable (N.map (W.subtype.restrictScalars ℤ)) ↔ IsStable N := by
  constructor
  · intro h
    have : DiscreteTopology (N.map (W.subtype.restrictScalars ℤ)) :=
      discreteTopology_of_latticeDet_ne_zero (by rw [h.1]; norm_num)
    have := discreteTopology_of_map_subtype W N
    refine ⟨by rw [← latticeDet_map_subtype W N, h.1], fun M hM ↦ ?_⟩
    have := discreteTopology_of_le hM
    rw [← latticeDet_map_subtype W M]
    exact h.2 _ (Submodule.map_mono hM)
  · intro h
    have : DiscreteTopology N := discreteTopology_of_latticeDet_ne_zero (by rw [h.1]; norm_num)
    refine ⟨by rw [latticeDet_map_subtype W N, h.1], fun M hM ↦ ?_⟩
    have hMW : M ≤ W.restrictScalars ℤ := hM.trans (map_subtype_le W N)
    have hc : M.comap (W.subtype.restrictScalars ℤ) ≤ N := by
      rw [← comap_map_subtype W N]
      exact Submodule.comap_mono hM
    have := discreteTopology_of_le hc
    rw [← map_comap_subtype W hMW, latticeDet_map_subtype W]
    exact h.2 _ hc

omit [FiniteDimensional ℝ E] in
/-- **Real spans in a subspace.** Let $W$ be a real subspace of a real inner product space $E$. A
$\mathbb{Z}$-submodule of $W$ is regarded as a $\mathbb{Z}$-submodule of $E$ through the inclusion
of $W$ in $E$. For a $\mathbb{Z}$-submodule $N$ of $W$, the real span of $N$ in $E$ is the real span
of $N$ in $W$, regarded as a subspace of $E$. -/
theorem span_map_subtype (N : Submodule ℤ W) :
    span ℝ (N.map (W.subtype.restrictScalars ℤ) : Set E) = (span ℝ (N : Set W)).map W.subtype := by
  rw [Submodule.map_span]
  congr 1

omit [FiniteDimensional ℝ E] in
/-- **Full rank in a subspace.** Let $W$ be a real subspace of a real inner product space $E$. A
$\mathbb{Z}$-submodule of $W$ is regarded as a $\mathbb{Z}$-submodule of $E$ through the inclusion
of $W$ in $E$. If the real span of a $\mathbb{Z}$-submodule $L$ of $E$ is $W$ (so that
$L \subseteq W$), then $L$, regarded as a $\mathbb{Z}$-submodule of $W$, spans $W$ over
$\mathbb{R}$. -/
theorem span_comap_subtype_eq_top {L : Submodule ℤ E} (hspan : span ℝ (L : Set E) = W) :
    span ℝ ((L.comap (W.subtype.restrictScalars ℤ) : Submodule ℤ W) : Set W) = ⊤ := by
  have hL : L ≤ W.restrictScalars ℤ := fun x hx ↦ by
    rw [Submodule.restrictScalars_mem, ← hspan]
    exact Submodule.subset_span hx
  apply Submodule.map_injective_of_injective W.injective_subtype
  rw [← span_map_subtype, map_comap_subtype W hL, hspan, Submodule.map_subtype_top]

end Subspace

section Scale

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Scaled lattice.** Let $E$ be a real inner product space, $c$ a real number and $L$ a
$\mathbb{Z}$-submodule of $E$. The scaled lattice is $cL = \{cx : x \in L\}$, a
$\mathbb{Z}$-submodule of $E$; for $c = 0$ it is $\{0\}$.

Source: O. Regev and N. Stephens-Davidowitz, *A reverse Minkowski theorem*, Annals of Mathematics
199 (2024); arXiv:1611.05979v6, Section 2.4, Proposition 2.5 (2) (not read; unverified). -/
noncomputable abbrev scaleLattice (c : ℝ) (L : Submodule ℤ E) : Submodule ℤ E :=
  L.map ((c • LinearMap.id : E →ₗ[ℝ] E).restrictScalars ℤ)

omit [FiniteDimensional ℝ E] in
/-- **Membership in a scaled lattice.** Let $E$ be a real inner product space. For a real number $c$
and a $\mathbb{Z}$-submodule $L$ of $E$, $cL = \{cx : x \in L\}$. For $c \neq 0$, a vector $x \in E$
lies in $cL$ if and only if $c^{-1}x \in L$. -/
theorem mem_scaleLattice {c : ℝ} (hc : c ≠ 0) {L : Submodule ℤ E} {x : E} :
    x ∈ scaleLattice c L ↔ c⁻¹ • x ∈ L := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa [smul_smul, inv_mul_cancel₀ hc] using hy
  · intro hx
    exact ⟨c⁻¹ • x, hx, by simp [smul_smul, mul_inv_cancel₀ hc]⟩

omit [FiniteDimensional ℝ E] in
/-- **Scaling twice.** Let $E$ be a real inner product space. For a real number $c$ and a
$\mathbb{Z}$-submodule $L$ of $E$, $cL = \{cx : x \in L\}$. For all real numbers $c$ and $c'$,
zero included, $c(c'L) = (cc')L$. -/
theorem scaleLattice_scaleLattice (c c' : ℝ) (L : Submodule ℤ E) :
    scaleLattice c (scaleLattice c' L) = scaleLattice (c * c') L := by
  simp only [scaleLattice, ← Submodule.map_comp]
  congr 1
  ext x
  simp [smul_smul]

omit [FiniteDimensional ℝ E] in
/-- **Scaling by one.** Let $E$ be a real inner product space. For a real number $c$ and a
$\mathbb{Z}$-submodule $L$ of $E$, $cL = \{cx : x \in L\}$. Then $1 \cdot L = L$. -/
theorem scaleLattice_one (L : Submodule ℤ E) : scaleLattice 1 L = L := by
  ext x
  rw [mem_scaleLattice one_ne_zero, inv_one, one_smul]

omit [FiniteDimensional ℝ E] in
/-- **Scaling and inclusions.** Let $E$ be a real inner product space. For a real number $c$
and a $\mathbb{Z}$-submodule $L$ of $E$, $cL = \{cx : x \in L\}$. For $\mathbb{Z}$-submodules
$L \subseteq L'$ of $E$, $cL \subseteq cL'$ for every real number $c$. -/
theorem scaleLattice_mono {c : ℝ} {L L' : Submodule ℤ E} (h : L ≤ L') :
    scaleLattice c L ≤ scaleLattice c L' :=
  Submodule.map_mono h

omit [FiniteDimensional ℝ E] in
/-- **Scaling within a subspace.** Let $E$ be a real inner product space. For a real number $c$
and a $\mathbb{Z}$-submodule $L$ of $E$, $cL = \{cx : x \in L\}$. If $L$ is contained in a real
subspace $W$ of $E$, then so is $cL$, for every real number $c$. -/
theorem scaleLattice_le_restrictScalars {c : ℝ} {L : Submodule ℤ E} {W : Submodule ℝ E}
    (h : L ≤ W.restrictScalars ℤ) : scaleLattice c L ≤ W.restrictScalars ℤ := by
  rintro _ ⟨y, hy, rfl⟩
  exact W.smul_mem c (h hy)

omit [FiniteDimensional ℝ E] in
/-- **Subgroups of a scaled lattice.** Let $E$ be a real inner product space. For a real number $c$
and a $\mathbb{Z}$-submodule $L$ of $E$, $cL = \{cx : x \in L\}$. For $c \neq 0$ and
$\mathbb{Z}$-submodules $L$ and $N$ of $E$, $N \subseteq cL$ if and only if $c^{-1}N \subseteq L$.
-/
theorem le_scaleLattice_iff {c : ℝ} (hc : c ≠ 0) {L N : Submodule ℤ E} :
    N ≤ scaleLattice c L ↔ scaleLattice c⁻¹ N ≤ L := by
  constructor
  · intro h x hx
    rw [mem_scaleLattice (inv_ne_zero hc), inv_inv] at hx
    have := h hx
    rwa [mem_scaleLattice hc, smul_smul, inv_mul_cancel₀ hc, one_smul] at this
  · intro h x hx
    rw [mem_scaleLattice hc]
    apply h
    rw [mem_scaleLattice (inv_ne_zero hc), inv_inv, smul_smul, mul_inv_cancel₀ hc, one_smul]
    exact hx

omit [FiniteDimensional ℝ E] in
/-- **Undoing a scaling.** Let $E$ be a real inner product space. For a real number $c$ and a
$\mathbb{Z}$-submodule $L$ of $E$, $cL = \{cx : x \in L\}$. For $c \neq 0$ and every
$\mathbb{Z}$-submodule $N$ of $E$, $c(c^{-1}N) = N$. -/
theorem scaleLattice_inv_scaleLattice {c : ℝ} (hc : c ≠ 0) (N : Submodule ℤ E) :
    scaleLattice c (scaleLattice c⁻¹ N) = N := by
  rw [scaleLattice_scaleLattice, mul_inv_cancel₀ hc, scaleLattice_one]

omit [FiniteDimensional ℝ E] in
/-- **Discreteness of a scaled lattice.** Let $E$ be a real inner product space. For a real number
$c$ and a $\mathbb{Z}$-submodule $L$ of $E$, $cL = \{cx : x \in L\}$. If $c \neq 0$ and $L$ is
discrete, then $cL$ is discrete. -/
theorem discreteTopology_scaleLattice {c : ℝ} (hc : c ≠ 0) (L : Submodule ℤ E)
    [DiscreteTopology L] : DiscreteTopology (scaleLattice c L) := by
  refine DiscreteTopology.of_continuous_injective
    (f := fun y : scaleLattice c L ↦ (⟨c⁻¹ • (y : E), (mem_scaleLattice hc).1 y.2⟩ : L)) ?_ ?_
  · exact (continuous_const.smul continuous_subtype_val).subtype_mk _
  · intro a b h
    have := congrArg (fun z : L ↦ c • (z : E)) h
    simp only [smul_smul, mul_inv_cancel₀ hc, one_smul] at this
    exact Subtype.ext this

omit [FiniteDimensional ℝ E] in
/-- **Injectivity of scaling.** Let $E$ be a real inner product space and $c \neq 0$ a real number.
The map $x \mapsto cx$ of $E$ to itself is injective. -/
theorem injective_smul_restrictScalars {c : ℝ} (hc : c ≠ 0) :
    Function.Injective ((c • LinearMap.id : E →ₗ[ℝ] E).restrictScalars ℤ) :=
  fun x y hxy ↦ smul_right_injective E hc (by simpa using hxy)

omit [FiniteDimensional ℝ E] in
/-- **Rank of a scaled lattice.** Let $E$ be a real inner product space. For a real number $c$ and
a $\mathbb{Z}$-submodule $L$ of $E$, $cL = \{cx : x \in L\}$. For $c \neq 0$, $cL$ and $L$ have the
same rank. Here the rank is the cardinal rank as a natural number: a finite rank is returned as it
is, and an infinite rank is reported as $0$. -/
theorem finrank_scaleLattice {c : ℝ} (hc : c ≠ 0) (L : Submodule ℤ E) :
    finrank ℤ (scaleLattice c L) = finrank ℤ L :=
  (Submodule.equivMapOfInjective _ (injective_smul_restrictScalars hc) L).finrank_eq.symm

omit [FiniteDimensional ℝ E] in
/-- **Real span of a scaled lattice.** Let $E$ be a real inner product space. For a real number
$c$ and a $\mathbb{Z}$-submodule $L$ of $E$, $cL = \{cx : x \in L\}$. For $c \neq 0$, $cL$ and $L$
have the same real span. -/
theorem span_scaleLattice {c : ℝ} (hc : c ≠ 0) (L : Submodule ℤ E) :
    span ℝ (scaleLattice c L : Set E) = span ℝ (L : Set E) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    intro x hx
    have := (mem_scaleLattice hc).1 hx
    have hx' : x = c • (c⁻¹ • x) := by rw [smul_smul, mul_inv_cancel₀ hc, one_smul]
    rw [hx']
    exact Submodule.smul_mem _ _ (Submodule.subset_span this)
  · rw [Submodule.span_le]
    intro x hx
    have hx' : x = c⁻¹ • (c • x) := by rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
    rw [hx']
    refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    rw [SetLike.mem_coe, mem_scaleLattice hc, smul_smul, inv_mul_cancel₀ hc, one_smul]
    exact hx

end Scale

section Stable

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Discreteness of stable lattices.** Let $E$ be a finite-dimensional real inner product space.
Every stable $\mathbb{Z}$-submodule of $E$ is discrete.

A $\mathbb{Z}$-submodule $L$ is stable when $\det(L) = 1$ and $\det(L') \ge 1$ for every subgroup
$L' \subseteq L$. The determinant of a discrete $\mathbb{Z}$-submodule with $\mathbb{Z}$-basis
$b_1, \dots, b_k$ is $\sqrt{\det(\langle b_i, b_j \rangle)_{i,j}}$ (so the zero lattice has
determinant $1$), and a $\mathbb{Z}$-submodule that is not discrete is given determinant $0$. -/
theorem IsStable.discreteTopology {L : Submodule ℤ E} (h : IsStable L) : DiscreteTopology L :=
  discreteTopology_of_latticeDet_ne_zero (by rw [h.1]; norm_num)

/-- **Inner ball of the Voronoi cell of a stable lattice.** Let $E$ be a finite-dimensional real
inner product space and $L$ a stable $\mathbb{Z}$-submodule of $E$. Then the Voronoi cell
$V(L) = \{x \in E : \langle x, y \rangle \le \|y\|^2/2 \text{ for all } y \in L\}$ contains the
closed ball of radius $1/2$ about $0$.

A $\mathbb{Z}$-submodule $L$ is stable when $\det(L) = 1$ and $\det(L') \ge 1$ for every subgroup
$L' \subseteq L$. The determinant of a discrete $\mathbb{Z}$-submodule with $\mathbb{Z}$-basis
$b_1, \dots, b_k$ is $\sqrt{\det(\langle b_i, b_j \rangle)_{i,j}}$ (so the zero lattice has
determinant $1$), and a $\mathbb{Z}$-submodule that is not discrete is given determinant $0$. -/
theorem IsStable.closedBall_subset_voronoiCell {L : Submodule ℤ E} (h : IsStable L) :
    Metric.closedBall (0 : E) (1 / 2) ⊆ voronoiCell L :=
  MathlibExt.GeometryOfNumbers.closedBall_subset_voronoiCell fun _ hy hy0 ↦
    one_le_norm_of_isStable h hy hy0

/-- **Sublattices of determinant one.** Let $E$ be a finite-dimensional real inner product space,
$L$ a stable $\mathbb{Z}$-submodule of $E$ and $L' \subseteq L$ a subgroup with $\det(L') = 1$. Then
$L'$ is stable.

A $\mathbb{Z}$-submodule $L$ is stable when $\det(L) = 1$ and $\det(L') \ge 1$ for every subgroup
$L' \subseteq L$. The determinant of a discrete $\mathbb{Z}$-submodule with $\mathbb{Z}$-basis
$b_1, \dots, b_k$ is $\sqrt{\det(\langle b_i, b_j \rangle)_{i,j}}$ (so the zero lattice has
determinant $1$), and a $\mathbb{Z}$-submodule that is not discrete is given determinant $0$. -/
theorem IsStable.of_le {L L' : Submodule ℤ E} (h : IsStable L) (hle : L' ≤ L)
    (hdet : latticeDet L' = 1) : IsStable L' :=
  ⟨hdet, fun M hM ↦ h.2 M (hM.trans hle)⟩

/-- **A sublattice of a stable lattice in its own span.** Let $E$ be a finite-dimensional real inner
product space, $L$ a stable $\mathbb{Z}$-submodule of $E$ and $L' \subseteq L$ a subgroup with
$\det(L') = 1$. Let $W$ be the real span of $L'$. Then $L'$, regarded as a $\mathbb{Z}$-submodule of
the inner product space $W$, is stable.

A $\mathbb{Z}$-submodule $L$ is stable when $\det(L) = 1$ and $\det(L') \ge 1$ for every subgroup
$L' \subseteq L$. The determinant of a discrete $\mathbb{Z}$-submodule with $\mathbb{Z}$-basis
$b_1, \dots, b_k$ is $\sqrt{\det(\langle b_i, b_j \rangle)_{i,j}}$ (so the zero lattice has
determinant $1$), and a $\mathbb{Z}$-submodule that is not discrete is given determinant $0$. -/
theorem IsStable.comap_span {L L' : Submodule ℤ E} (h : IsStable L) (hle : L' ≤ L)
    (hdet : latticeDet L' = 1) :
    IsStable (L'.comap ((span ℝ (L' : Set E)).subtype.restrictScalars ℤ)) := by
  have hW : L' ≤ (span ℝ (L' : Set E)).restrictScalars ℤ := fun x hx ↦ Submodule.subset_span hx
  rw [← isStable_map_subtype_iff, map_comap_subtype _ hW]
  exact h.of_le hle hdet

omit [FiniteDimensional ℝ E] in
/-- **Full rank of a lattice in its own span.** Let $E$ be a real inner product space, $L'$ a
$\mathbb{Z}$-submodule of $E$ and $W$ its real span. Then $L'$, regarded as a $\mathbb{Z}$-submodule
of $W$, spans $W$ over $\mathbb{R}$. -/
theorem span_comap_span_eq_top (L' : Submodule ℤ E) :
    span ℝ ((L'.comap ((span ℝ (L' : Set E)).subtype.restrictScalars ℤ) :
      Submodule ℤ (span ℝ (L' : Set E))) : Set (span ℝ (L' : Set E))) = ⊤ :=
  span_comap_subtype_eq_top _ rfl

/-- **The span of a quotient lattice.** Let $E$ be a finite-dimensional real inner product space.
For $\mathbb{Z}$-submodules $L$ and $L'$ of $E$, let $W$ be the real span of $L'$ and $W^\perp$ its
orthogonal complement; the projection $\pi_{W^\perp}(L)$ of $L$ onto $W^\perp$ is the quotient
lattice $L/L'$ when $L'$ is primitive in $L$. If $L$ spans $E$ over $\mathbb{R}$, then the real span
of $\pi_{W^\perp}(L)$ is $W^\perp$. -/
theorem span_quotLattice (L L' : Submodule ℤ E) (hL : span ℝ (L : Set E) = ⊤) :
    span ℝ (quotLattice L L' : Set E) = (span ℝ (L' : Set E))ᗮ := by
  set W := span ℝ (L' : Set E)
  have h1 : (quotLattice L L' : Set E) = (Wᗮ.starProjection : E →ₗ[ℝ] E) '' (L : Set E) := by
    rw [quotLattice, Submodule.map_coe]; rfl
  rw [h1, Submodule.span_image, hL, Submodule.map_top]
  apply le_antisymm
  · rintro _ ⟨y, rfl⟩
    exact Submodule.starProjection_apply_mem _ _
  · intro x hx
    exact ⟨x, (Submodule.starProjection_eq_self_iff).2 hx⟩

/-- **The quotient of a stable lattice.** Let $E$ be a finite-dimensional real inner product space,
$L$ a stable $\mathbb{Z}$-submodule of $E$ and $L'$ a primitive sublattice of $L$ (that is,
$L' \subseteq L$ and every point of $L$ in the real span of $L'$ lies in $L'$) with $\det(L') = 1$.
Let $W$ be the real span of $L'$. Then the quotient lattice $L/L' = \pi_{W^\perp}(L)$, the
orthogonal projection of $L$ onto the orthogonal complement $W^\perp$, is stable as a
$\mathbb{Z}$-submodule of the inner product space $W^\perp$.

A $\mathbb{Z}$-submodule $L$ is stable when $\det(L) = 1$ and $\det(L') \ge 1$ for every subgroup
$L' \subseteq L$. The determinant of a discrete $\mathbb{Z}$-submodule with $\mathbb{Z}$-basis
$b_1, \dots, b_k$ is $\sqrt{\det(\langle b_i, b_j \rangle)_{i,j}}$ (so the zero lattice has
determinant $1$), and a $\mathbb{Z}$-submodule that is not discrete is given determinant $0$. -/
theorem IsStable.comap_quotLattice {L L' : Submodule ℤ E} (h : IsStable L)
    (hp : IsPrimitive L L') (hdet : latticeDet L' = 1) :
    IsStable ((quotLattice L L').comap ((span ℝ (L' : Set E))ᗮ.subtype.restrictScalars ℤ)) := by
  have := h.discreteTopology
  rw [← isStable_map_subtype_iff, map_comap_subtype _ (quotLattice_le_orthogonal L L')]
  refine ⟨?_, fun M hM ↦ ?_⟩
  · have := latticeDet_eq_mul_latticeDet_quotLattice hp
    rw [h.1, hdet, one_mul] at this
    exact this.symm
  · have := h.2 _ (liftLattice_le L L' M)
    rwa [latticeDet_liftLattice hp hM, hdet, one_mul] at this

/-- **Full rank of a quotient lattice in its space.** Let $E$ be a finite-dimensional real inner
product space. For $\mathbb{Z}$-submodules $L$ and $L'$ of $E$, let $W$ be the real span of $L'$ and
$W^\perp$ its orthogonal complement; the projection $\pi_{W^\perp}(L)$ of $L$ onto $W^\perp$ is the
quotient lattice $L/L'$ when $L'$ is primitive in $L$. If $L$ spans $E$ over $\mathbb{R}$, then
$\pi_{W^\perp}(L)$, regarded as a $\mathbb{Z}$-submodule of $W^\perp$, spans $W^\perp$ over
$\mathbb{R}$. -/
theorem span_comap_quotLattice_eq_top (L L' : Submodule ℤ E) (hL : span ℝ (L : Set E) = ⊤) :
    span ℝ (((quotLattice L L').comap ((span ℝ (L' : Set E))ᗮ.subtype.restrictScalars ℤ) :
      Submodule ℤ (span ℝ (L' : Set E))ᗮ) : Set (span ℝ (L' : Set E))ᗮ) = ⊤ :=
  span_comap_subtype_eq_top _ (span_quotLattice L L' hL)

/-- **Orthogonal sums of stable lattices.** Let $E$ be a finite-dimensional real inner product space
and $W$ a real subspace of $E$. If $L_1 \subseteq W$ and $L_2 \subseteq W^\perp$ are stable
$\mathbb{Z}$-submodules of $E$, then $L_1 + L_2 = \{x + y : x \in L_1,\ y \in L_2\}$ is stable.

A $\mathbb{Z}$-submodule $L$ is stable when $\det(L) = 1$ and $\det(L') \ge 1$ for every subgroup
$L' \subseteq L$. The determinant of a discrete $\mathbb{Z}$-submodule with $\mathbb{Z}$-basis
$b_1, \dots, b_k$ is $\sqrt{\det(\langle b_i, b_j \rangle)_{i,j}}$ (so the zero lattice has
determinant $1$), and a $\mathbb{Z}$-submodule that is not discrete is given determinant $0$.

Source: O. Regev and N. Stephens-Davidowitz, *A reverse Minkowski theorem*, Annals of Mathematics
199 (2024); arXiv:1611.05979v6, Section 2.4, Proposition 2.5 (iii) (not read; unverified). -/
theorem IsStable.sup {W : Submodule ℝ E} {L₁ L₂ : Submodule ℤ E}
    (h₁ : L₁ ≤ W.restrictScalars ℤ) (h₂ : L₂ ≤ Wᗮ.restrictScalars ℤ) (hs₁ : IsStable L₁)
    (hs₂ : IsStable L₂) : IsStable (L₁ ⊔ L₂) := by
  have := hs₁.discreteTopology
  have := hs₂.discreteTopology
  have hdisc := discreteTopology_sup_of_orthogonal W h₁ h₂
  have hdet := latticeDet_sup_of_orthogonal W h₁ h₂
  have := hdisc
  refine ⟨by rw [hdet, hs₁.1, hs₂.1, one_mul], fun M hM ↦ ?_⟩
  set pr : E →ₗ[ℤ] E := (Wᗮ.starProjection : E →ₗ[ℝ] E).restrictScalars ℤ with hpr
  have hpr₁ : ∀ x ∈ L₁, pr x = 0 := fun x hx ↦ by
    simp [pr, (Submodule.starProjection_eq_self_iff).2 (h₁ hx)]
  have hpr₂ : ∀ x ∈ L₂, pr x = x := fun x hx ↦ by
    simpa [pr] using (Submodule.starProjection_eq_self_iff (K := Wᗮ)).2 (h₂ hx)
  -- decomposition of the vectors of `L₁ ⊔ L₂`
  have hdec : ∀ x ∈ L₁ ⊔ L₂, x - pr x ∈ L₁ ∧ pr x ∈ L₂ := by
    intro x hx
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hx
    rw [map_add, hpr₁ y hy, hpr₂ z hz, zero_add, add_sub_cancel_right]
    exact ⟨hy, hz⟩
  obtain ⟨S, hSp, hSdet⟩ : ∃ S, IsPrimitive (L₁ ⊔ L₂) S ∧ latticeDet S ≤ latticeDet M :=
    ⟨_, isPrimitive_saturation hM, latticeDet_saturation_le hM⟩
  -- `L₁` is a primitive sublattice of `L₁ ⊔ L₂`
  have hp₁ : IsPrimitive (L₁ ⊔ L₂) L₁ := by
    refine ⟨le_sup_left, fun x hx hxs ↦ ?_⟩
    have hxW : x ∈ W := ((Submodule.span_le (R := ℝ) (p := W)).2 fun y hy ↦ h₁ hy) hxs
    have h0 : pr x = 0 := by
      simp [pr, (Submodule.starProjection_eq_self_iff).2 hxW]
    simpa [h0] using (hdec x hx).1
  set P := S.map pr with hP
  have hPL₂ : P ≤ L₂ := by
    rintro _ ⟨y, hy, rfl⟩
    exact (hdec y (hSp.1 hy)).2
  have hPW : P ≤ Wᗮ.restrictScalars ℤ := hPL₂.trans h₂
  have := discreteTopology_of_le hPL₂
  have hsup : S ⊔ L₁ = L₁ ⊔ P := by
    apply le_antisymm
    · refine sup_le (fun x hx ↦ ?_) le_sup_left
      have hx' : x = (x - pr x) + pr x := by abel
      rw [hx']
      exact Submodule.add_mem _ (Submodule.mem_sup_left (hdec x (hSp.1 hx)).1)
        (Submodule.mem_sup_right ⟨x, hx, rfl⟩)
    · refine sup_le le_sup_right ?_
      rintro _ ⟨x, hx, rfl⟩
      have hx' : pr x = x - (x - pr x) := by abel
      rw [hx']
      exact Submodule.sub_mem _ (Submodule.mem_sup_left hx)
        (Submodule.mem_sup_right (hdec x (hSp.1 hx)).1)
  have hunc := latticeDet_inf_mul_latticeDet_sup_le hSp hp₁
  have hinf : 1 ≤ latticeDet (S ⊓ L₁) := hs₁.2 _ inf_le_right
  have hsupdet : 1 ≤ latticeDet (S ⊔ L₁) := by
    rw [hsup, latticeDet_sup_of_orthogonal W h₁ hPW, hs₁.1, one_mul]
    exact hs₂.2 _ hPL₂
  rw [hs₁.1, mul_one] at hunc
  calc (1 : ℝ) ≤ latticeDet (S ⊓ L₁) * latticeDet (S ⊔ L₁) := by nlinarith
    _ ≤ latticeDet S := hunc
    _ ≤ latticeDet M := hSdet

end Stable



section Reduction

private theorem exists_isStable_latticeMass_le_aux {s : ℝ} (hs : 0 < s) :
    ∀ (n : ℕ) (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
      finrank ℝ E = n → ∀ (L : Submodule ℤ E) [DiscreteTopology L], span ℝ (L : Set E) = ⊤ →
      (∀ L' : Submodule ℤ E, L' ≤ L → 1 ≤ latticeDet L') →
      ∃ (M : Submodule ℤ E) (_ : DiscreteTopology M), span ℝ (M : Set E) = ⊤ ∧ IsStable M ∧
        latticeMass s L ≤ latticeMass s M := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro E _ _ _ hn L _ hLspan hL
  have : IsZLattice ℝ L := ⟨hLspan⟩
  have hrank : finrank ℤ L = n := by rw [ZLattice.rank ℝ L, hn]
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · exact ⟨L, inferInstance, hLspan,
      ⟨latticeDet_eq_one_of_finrank_eq_zero L (by rw [hrank, h0]), hL⟩, le_rfl⟩
  -- sublattices of least determinant in each rank `1, …, n`
  have hmin : ∀ i : Fin n, ∃ L' : Submodule ℤ E, L' ≤ L ∧ finrank ℤ L' = (i : ℕ) + 1 ∧
      ∀ L'' : Submodule ℤ E, L'' ≤ L → finrank ℤ L'' = (i : ℕ) + 1 →
        latticeDet L' ≤ latticeDet L'' :=
    fun i ↦ exists_latticeDet_min L ((i : ℕ) + 1) (by rw [hrank]; omega)
  choose f hfL hfrank hfmin using hmin
  have : Nonempty (Fin n) := ⟨⟨0, hpos⟩⟩
  -- the least slope `μ`
  obtain ⟨i₀, hi₀⟩ := Finite.exists_min
    (fun i : Fin n ↦ Real.log (latticeDet (f i)) / (((i : ℕ) : ℝ) + 1))
  set μ := Real.log (latticeDet (f i₀)) / (((i₀ : ℕ) : ℝ) + 1) with hμ
  have hμ0 : 0 ≤ μ :=
    div_nonneg (Real.log_nonneg (hL _ (hfL i₀))) (by positivity)
  have hkey : ∀ N : Submodule ℤ E, N ≤ L → (finrank ℤ N : ℝ) * μ ≤ Real.log (latticeDet N) := by
    intro N hN
    have hdetN : 1 ≤ latticeDet N := hL N hN
    by_cases hj : finrank ℤ N = 0
    · simp [hj, Real.log_nonneg hdetN]
    · have hjn : finrank ℤ N ≤ n := hrank ▸ Submodule.finrank_mono hN
      set i : Fin n := ⟨finrank ℤ N - 1, by omega⟩ with hi
      have hfi : (i : ℕ) + 1 = finrank ℤ N := by simp only [hi]; omega
      have h1 : μ ≤ Real.log (latticeDet (f i)) / (((i : ℕ) : ℝ) + 1) := hi₀ i
      have h2 : latticeDet (f i) ≤ latticeDet N := hfmin i N hN hfi.symm
      have hpos' : 0 < latticeDet (f i) := lt_of_lt_of_le one_pos (hL _ (hfL i))
      have h3 : Real.log (latticeDet (f i)) ≤ Real.log (latticeDet N) := Real.log_le_log hpos' h2
      have hi1 : ((i : ℕ) : ℝ) + 1 = finrank ℤ N := by exact_mod_cast hfi
      have hjpos : (0 : ℝ) < finrank ℤ N := Nat.cast_pos.2 (Nat.pos_of_ne_zero hj)
      rw [hi1, le_div_iff₀ hjpos] at h1
      linarith
  -- the primitive sublattice `S` of least slope
  obtain ⟨S, hSp, hSrank, hSdet⟩ : ∃ S, IsPrimitive L S ∧ finrank ℤ S = finrank ℤ (f i₀) ∧
      latticeDet S ≤ latticeDet (f i₀) :=
    ⟨_, isPrimitive_saturation (hfL i₀), finrank_saturation (hfL i₀),
      latticeDet_saturation_le (hfL i₀)⟩
  set k := (i₀ : ℕ) + 1 with hk
  have hSrank' : finrank ℤ S = k := by rw [hSrank, hfrank]
  have hSL : S ≤ L := hSp.1
  have := discreteTopology_of_le hSL
  have hSpos : 0 < latticeDet S := lt_of_lt_of_le one_pos (hL S hSL)
  have hSlog : Real.log (latticeDet S) = (k : ℝ) * μ := by
    have h1 := hkey S hSL
    have h2 : Real.log (latticeDet S) ≤ Real.log (latticeDet (f i₀)) :=
      Real.log_le_log hSpos hSdet
    have h3 : Real.log (latticeDet (f i₀)) = (k : ℝ) * μ := by
      rw [hμ, hk]; push_cast; field_simp
    rw [hSrank'] at h1
    linarith
  -- the scaling factor `α = exp (-μ) = det(S) ^ (-1 / k)`
  set α := Real.exp (-μ) with hα
  have hα0 : 0 < α := Real.exp_pos _
  have hα1 : α ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hαne : α ≠ 0 := hα0.ne'
  have hαpow : ∀ j : ℕ, |α| ^ j = Real.exp (-((j : ℝ) * μ)) := fun j ↦ by
    rw [abs_of_pos hα0, hα, ← Real.exp_nat_mul]
    congr 1
    ring
  have hscale_ge : ∀ N : Submodule ℤ E, ∀ _ : DiscreteTopology N,
      (finrank ℤ N : ℝ) * μ ≤ Real.log (latticeDet N) → 0 < latticeDet N →
        1 ≤ latticeDet (scaleLattice α N) := by
    intro N _ hlog hpos
    rw [latticeDet_map_smul _ hαne, hαpow]
    have h1 : Real.exp ((finrank ℤ N : ℝ) * μ) ≤ latticeDet N := by
      rw [← Real.exp_log hpos]
      exact Real.exp_le_exp.2 hlog
    calc (1 : ℝ) = Real.exp (-((finrank ℤ N : ℝ) * μ)) * Real.exp ((finrank ℤ N : ℝ) * μ) := by
          rw [← Real.exp_add]; simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
  set W := span ℝ (S : Set E) with hWdef
  set L₁ := scaleLattice α S with hL₁def
  have hL₁W : L₁ ≤ W.restrictScalars ℤ :=
    scaleLattice_le_restrictScalars (fun x hx ↦ Submodule.subset_span hx)
  have hL₁disc : DiscreteTopology L₁ := discreteTopology_scaleLattice hαne S
  have hL₁ : IsStable L₁ := by
    refine ⟨?_, fun N hN ↦ ?_⟩
    · rw [hL₁def, latticeDet_map_smul _ hαne, hαpow, hSrank', ← Real.exp_log hSpos, hSlog,
        ← Real.exp_add]
      simp
    · have hN0 : scaleLattice α⁻¹ N ≤ S := (le_scaleLattice_iff hαne).1 hN
      have := discreteTopology_of_le (hN0.trans hSL)
      rw [← scaleLattice_inv_scaleLattice hαne N]
      exact hscale_ge _ inferInstance (hkey _ (hN0.trans hSL))
        (lt_of_lt_of_le one_pos (hL _ (hN0.trans hSL)))
  -- the rescaled quotient, moved into `Wᗮ`
  set Q := quotLattice L S with hQdef
  have hQdisc : DiscreteTopology Q := discreteTopology_quotLattice hSp
  set Q₁ := scaleLattice α Q with hQ₁def
  have hQ₁disc : DiscreteTopology Q₁ := discreteTopology_scaleLattice hαne Q
  have hQ₁W : Q₁ ≤ Wᗮ.restrictScalars ℤ :=
    scaleLattice_le_restrictScalars (quotLattice_le_orthogonal L S)
  set Q' := Q₁.comap (Wᗮ.subtype.restrictScalars ℤ) with hQ'def
  have hQ'map : Q'.map (Wᗮ.subtype.restrictScalars ℤ) = Q₁ := map_comap_subtype _ hQ₁W
  have : DiscreteTopology (Q'.map (Wᗮ.subtype.restrictScalars ℤ)) := by
    rw [hQ'map]; infer_instance
  have hQ'disc : DiscreteTopology Q' := discreteTopology_of_map_subtype _ Q'
  have hQ'span : span ℝ (Q' : Set Wᗮ) = ⊤ := by
    refine span_comap_subtype_eq_top _ ?_
    rw [hQ₁def, span_scaleLattice hαne, span_quotLattice L S hLspan]
  have hWne : W ≠ ⊥ := by
    intro hW
    have hS0 : S = ⊥ := by
      rw [eq_bot_iff]
      intro x hx
      have hxW : x ∈ W := Submodule.subset_span hx
      rw [hW, Submodule.mem_bot] at hxW
      rw [hxW]
      exact Submodule.zero_mem _
    rw [hS0, finrank_bot ℤ E] at hSrank'
    omega
  have hdimF : finrank ℝ Wᗮ < n := by
    have h1 := Submodule.finrank_add_finrank_orthogonal W
    have h2 : finrank ℝ W ≠ 0 := fun h ↦ hWne (Submodule.finrank_eq_zero.1 h)
    omega
  have hQ'sub : ∀ N : Submodule ℤ Wᗮ, N ≤ Q' → 1 ≤ latticeDet N := by
    intro N hN
    have := discreteTopology_of_le hN
    rw [← latticeDet_map_subtype Wᗮ N]
    set N' := N.map (Wᗮ.subtype.restrictScalars ℤ) with hN'def
    have hN'Q₁ : N' ≤ Q₁ := by rw [← hQ'map]; exact Submodule.map_mono hN
    have hN0 : scaleLattice α⁻¹ N' ≤ Q := (le_scaleLattice_iff hαne).1 hN'Q₁
    have := discreteTopology_of_le hN0
    obtain ⟨M', hM'L, hM'rank, hM'det⟩ : ∃ M', M' ≤ L ∧
        finrank ℤ M' = finrank ℤ S + finrank ℤ (scaleLattice α⁻¹ N') ∧
        latticeDet M' = latticeDet S * latticeDet (scaleLattice α⁻¹ N') :=
      ⟨_, liftLattice_le _ _ _, finrank_liftLattice hSp hN0, latticeDet_liftLattice hSp hN0⟩
    have h1 := hkey M' hM'L
    have hM'1 := hL M' hM'L
    have hN0pos : 0 < latticeDet (scaleLattice α⁻¹ N') := by
      by_contra hc
      rw [not_lt] at hc
      have := latticeDet_nonneg (scaleLattice α⁻¹ N')
      have h0 : latticeDet (scaleLattice α⁻¹ N') = 0 := le_antisymm hc this
      rw [hM'det, h0, mul_zero] at hM'1
      linarith
    rw [hM'det, Real.log_mul hSpos.ne' hN0pos.ne', hSlog, hM'rank, hSrank'] at h1
    push_cast at h1
    rw [← scaleLattice_inv_scaleLattice hαne N']
    exact hscale_ge _ inferInstance (by nlinarith [h1]) hN0pos
  obtain ⟨M₂, hM₂disc, hM₂span, hM₂st, hM₂mass⟩ :=
    ih (finrank ℝ Wᗮ) hdimF Wᗮ rfl Q' hQ'span hQ'sub
  have := hM₂disc
  set M₂' := M₂.map (Wᗮ.subtype.restrictScalars ℤ) with hM₂'def
  have : DiscreteTopology M₂' := discreteTopology_map_subtype _ M₂
  have hM₂'W : M₂' ≤ Wᗮ.restrictScalars ℤ := map_subtype_le _ M₂
  have hM₂'st : IsStable M₂' := (isStable_map_subtype_iff _ M₂).2 hM₂st
  have hMdisc := discreteTopology_sup_of_orthogonal W hL₁W hM₂'W
  refine ⟨L₁ ⊔ M₂', hMdisc, ?_, hL₁.sup hL₁W hM₂'W hM₂'st, ?_⟩
  · rw [eq_top_iff, ← Submodule.sup_orthogonal_of_hasOrthogonalProjection (K := W)]
    refine sup_le ?_ ?_
    · calc W = span ℝ (L₁ : Set E) := (span_scaleLattice hαne S).symm
        _ ≤ _ := Submodule.span_mono (SetLike.coe_subset_coe.2 le_sup_left)
    · calc Wᗮ = span ℝ (M₂' : Set E) := by
            rw [hM₂'def, span_map_subtype, hM₂span, Submodule.map_subtype_top]
        _ ≤ _ := Submodule.span_mono (SetLike.coe_subset_coe.2 le_sup_right)
  · have hm1 := latticeMass_le_mul_quotLattice hSp hs
    have hm2 := latticeMass_le_map_smul S hs hα0 hα1
    have hm3 := latticeMass_le_map_smul Q hs hα0 hα1
    have hm4 : latticeMass s Q₁ = latticeMass s Q' := by
      rw [← hQ'map, latticeMass_map_subtype]
    have hm5 : latticeMass s M₂' = latticeMass s M₂ := latticeMass_map_subtype _ s M₂
    rw [latticeMass_orthogonal_sup hL₁W hM₂'W hs, hm5]
    calc latticeMass s L ≤ latticeMass s S * latticeMass s Q := hm1
      _ ≤ latticeMass s L₁ * latticeMass s Q₁ :=
          mul_le_mul hm2 hm3 (latticeMass_nonneg _ _) (latticeMass_nonneg _ _)
      _ = latticeMass s L₁ * latticeMass s Q' := by rw [hm4]
      _ ≤ latticeMass s L₁ * latticeMass s M₂ :=
          mul_le_mul_of_nonneg_left hM₂mass (latticeMass_nonneg _ _)

/-- **Reduction to stable lattices.** Let $E$ be a finite-dimensional real inner product space,
$L \subseteq E$ a full-rank lattice, that is, a discrete $\mathbb{Z}$-submodule of $E$ whose real
span is $E$, such that $\det(L') \ge 1$ for every subgroup $L' \subseteq L$, and $s > 0$. Then there
is a full-rank lattice $M \subseteq E$ that is stable and satisfies $\rho_s(L) \le \rho_s(M)$, where
$\rho_s(L) = \sum_{y \in L} e^{-\pi \|y\|^2/s^2}$ is the Gaussian mass of $L$ at parameter $s$ (a
sum that does not converge is given the value $0$).

A $\mathbb{Z}$-submodule $L$ is stable when $\det(L) = 1$ and $\det(L') \ge 1$ for every subgroup
$L' \subseteq L$. The determinant of a discrete $\mathbb{Z}$-submodule with $\mathbb{Z}$-basis
$b_1, \dots, b_k$ is $\sqrt{\det(\langle b_i, b_j \rangle)_{i,j}}$ (so the zero lattice has
determinant $1$), and a $\mathbb{Z}$-submodule that is not discrete is given determinant $0$. -/
theorem exists_isStable_latticeMass_le {E : Type u}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L]
    (h : ∀ L' : Submodule ℤ E, L' ≤ L → 1 ≤ latticeDet L') {s : ℝ} (hs : 0 < s) :
    ∃ (M : Submodule ℤ E) (_ : DiscreteTopology M) (_ : IsZLattice ℝ M), IsStable M ∧
      latticeMass s L ≤ latticeMass s M := by
  obtain ⟨M, hM, hspan, hst, hmass⟩ :=
    exists_isStable_latticeMass_le_aux hs _ E rfl L IsZLattice.span_top h
  exact ⟨M, hM, ⟨hspan⟩, hst, hmass⟩

end Reduction

end MathlibExt.GeometryOfNumbers
