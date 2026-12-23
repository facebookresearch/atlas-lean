/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.RegularSingularConnections
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import MathlibExt.Analysis.Complex.RationalSingularities
import MathlibExt.Analysis.Matrix.ProductRule
import MathlibExt.Analysis.ODE.HolomorphicLinear

/-!
# Solution sheaves of rational connections and their morphisms

Let `A` be a square matrix of rational functions with poles in a finite set `S ⊆ ℂ`. The presheaf
of holomorphic solutions of `v' = A v` on `ℂ \ S` is already a sheaf (`solutionPresheaf_isSheaf`),
so its sections are the sections of the solution sheaf (`isIso_solutionUnit`), and every vector is
the value at a given point of a solution defined near that point (`exists_solutionSections_eq`).

Every morphism from the solution sheaf of `A` to that of `B` is given by a holomorphic matrix
function `G` on `ℂ \ S` with `G' = B G - G A`, acting by `v ↦ G v` (`exists_horizontal_of_hom`).
Neither connection has to be regular singular.
-/

public section

namespace MathlibExt.AlgebraicGeometry.RegularSingularConnections

open CategoryTheory Filter Metric Opposite Set TopologicalSpace
open scoped Topology Matrix

variable (S : Finset ℂ) {r s : ℕ} {A : Matrix (Fin r) (Fin r) RationalFunctions}
  {B : Matrix (Fin s) (Fin s) RationalFunctions} (hA : PolesWithin S A) (hB : PolesWithin S B)

/-! ### The solution presheaf is a sheaf -/

private lemma mem_ambientOpen {S} {U : Opens (puncturedLine S)} {z : ℂ} :
    z ∈ ambientOpen S U ↔ ∃ h : z ∉ S, (⟨z, h⟩ : puncturedLine S) ∈ U :=
  ⟨fun ⟨x, hx, h⟩ ↦ h ▸ ⟨x.2, hx⟩, fun ⟨h, hz⟩ ↦ ⟨⟨z, h⟩, hz, rfl⟩⟩

/-- The affine points of an open subset of the punctured line $\mathbb{C} \setminus S$ form an open
subset of $\mathbb{C}$. -/
theorem isOpen_ambientOpen (U : Opens (puncturedLine S)) : IsOpen (ambientOpen S U) :=
  (S.finite_toSet.isClosed.isOpen_compl : IsOpen {z : ℂ | z ∉ S}).isOpenMap_subtype_val _ U.isOpen

variable {S hA hB} in
private lemma hasDerivAt_section {U : Opens (puncturedLine S)} (v : solutionSections S A hA U)
    {z : ℂ} (hz : z ∈ ambientOpen S U) :
    HasDerivAt (fun w ↦ ⇑(v.1 w)) (evaluatedAt hA z *ᵥ v.1 z) z :=
  hasDerivAt_pi.2 fun i ↦ (v.2.2 z hz i).hasDerivAt ((isOpen_ambientOpen S U).mem_nhds hz)

variable {S hA hB} in
private lemma section_ext {U : Opens (puncturedLine S)} {v w : solutionSections S A hA U}
    (h : ∀ z ∈ ambientOpen S U, v.1 z = w.1 z) : v = w := by
  apply Subtype.ext
  funext z
  by_cases hz : z ∈ ambientOpen S U
  · exact h z hz
  · rw [v.2.1 z hz, w.2.1 z hz]

variable {S hA hB} in
private lemma restrictSolution_apply {U V : Opens (puncturedLine S)} (h : V ≤ U)
    (v : solutionSections S A hA U) {z : ℂ} (hz : z ∈ ambientOpen S V) :
    (restrictSolution S A hA h v).1 z = v.1 z := by
  simp [restrictSolution, hz]

/-- A function that solves the equation on an open set agrees there with a section. -/
private lemma exists_section (U : Opens (puncturedLine S)) (f : ℂ → EuclideanSpace ℂ (Fin r))
    (hf : ∀ z ∈ ambientOpen S U, HasDerivAt (fun w ↦ ⇑(f w)) (evaluatedAt hA z *ᵥ f z) z) :
    ∃ v : solutionSections S A hA U, ∀ z ∈ ambientOpen S U, v.1 z = f z := by
  classical
  have h {z} (hz : z ∈ ambientOpen S U) : (ambientOpen S U).indicator f z = f z :=
    indicator_of_mem hz f
  refine ⟨⟨(ambientOpen S U).indicator f, fun z hz ↦ indicator_of_notMem hz f, fun z hz i ↦ ?_⟩,
    fun z hz ↦ h hz⟩
  rw [h hz]
  exact (hasDerivAt_pi.1 (hf z hz) i).hasDerivWithinAt.congr (fun w hw ↦ by rw [h hw])
    (by rw [h hz])

/-- **Solutions glue.** For a square matrix $A$ of rational functions with poles in the finite set
$S \subset \mathbb{C}$, the presheaf of holomorphic solutions of $v' = A v$ on the open subsets of
$\mathbb{C} \setminus S$ is a sheaf. -/
theorem solutionPresheaf_isSheaf : TopCat.Presheaf.IsSheaf (solutionPresheaf S A hA) := by
  classical
  rw [TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing]
  intro ι U t ht
  change ∀ i, solutionSections S A hA (U i) at t
  have hcompat {i j} {z : ℂ} (hi : z ∈ ambientOpen S (U i)) (hj : z ∈ ambientOpen S (U j)) :
      (t i).1 z = (t j).1 z := by
    obtain ⟨h, hi⟩ := mem_ambientOpen.mp hi
    have hz : z ∈ ambientOpen S (U i ⊓ U j) :=
      mem_ambientOpen.mpr ⟨h, hi, (mem_ambientOpen.mp hj).2⟩
    exact (restrictSolution_apply inf_le_left (t i) hz).symm.trans
      ((congrArg (fun u : solutionSections S A hA (U i ⊓ U j) ↦ u.1 z) (ht i j)).trans
        (restrictSolution_apply inf_le_right (t j) hz))
  have hsup {z : ℂ} (hz : z ∈ ambientOpen S (iSup U)) : ∃ i, z ∈ ambientOpen S (U i) := by
    obtain ⟨h, hz⟩ := mem_ambientOpen.mp hz
    exact (Opens.mem_iSup.mp hz).imp fun i hi ↦ mem_ambientOpen.mpr ⟨h, hi⟩
  let g : ℂ → EuclideanSpace ℂ (Fin r) := fun z ↦
    if h : ∃ i, z ∈ ambientOpen S (U i) then (t h.choose).1 z else 0
  have hg {i} {z : ℂ} (hz : z ∈ ambientOpen S (U i)) : g z = (t i).1 z := by
    have h : ∃ i, z ∈ ambientOpen S (U i) := ⟨i, hz⟩
    simp only [g, dite_eq_left h]
    exact hcompat h.choose_spec hz
  obtain ⟨v, hv⟩ := exists_section S hA (iSup U) g fun z hz ↦ by
    obtain ⟨i, hi⟩ := hsup hz
    rw [hg hi]
    refine (hasDerivAt_section (t i) hi).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_ambientOpen S (U i)).mem_nhds hi] with w hw
    rw [hg hw]
  refine ⟨v, fun i ↦ ?_, fun w hw ↦ ?_⟩
  · refine section_ext fun z hz ↦ ?_
    exact (restrictSolution_apply (le_iSup U i) v hz).trans
      ((hv z (ambientOpen_mono S (le_iSup U i) hz)).trans (hg hz))
  · refine section_ext fun z hz ↦ ?_
    obtain ⟨i, hi⟩ := hsup hz
    rw [hv z hz, hg hi]
    exact (restrictSolution_apply (le_iSup U i) w hi).symm.trans
      (congrArg (fun u : solutionSections S A hA (U i) ↦ u.1 z) (hw i))

/-- For a square matrix $A$ of rational functions with poles in the finite set
$S \subset \mathbb{C}$, the canonical map from the presheaf of holomorphic solutions of $v' = A v$
on $\mathbb{C} \setminus S$ to its sheafification, the solution sheaf, is an isomorphism. -/
theorem isIso_solutionUnit : IsIso (solutionUnit S A hA) :=
  isIso_toSheafify _ (solutionPresheaf_isSheaf S hA)

/-! ### Local frames and uniqueness of solutions -/

/-- Near every point `z₀` of the punctured line there are solutions `e j` whose values at `z₀` are
the standard basis, and the matrix with these columns has an inverse `Ψ` with `Ψ' = -Ψ A`. -/
private lemma exists_frame {z₀ : ℂ} (hz₀ : z₀ ∉ S) :
    ∃ U : Opens (puncturedLine S), z₀ ∈ ambientOpen S U ∧
      ∃ (e : Fin r → solutionSections S A hA U) (Ψ : ℂ → Matrix (Fin r) (Fin r) ℂ),
        (∀ j, (e j).1 z₀ = EuclideanSpace.single j 1) ∧ ∀ z ∈ ambientOpen S U,
          HasDerivAt Ψ (-(Ψ z * evaluatedAt hA z)) z ∧
          (Matrix.of fun i j ↦ (e j).1 z i) * Ψ z = 1 ∧
          Ψ z * (Matrix.of fun i j ↦ (e j).1 z i) = 1 := by
  have hdiff (i j) : DifferentiableOn ℂ (fun z ↦ evaluated A z i j) {z : ℂ | z ∉ S} := fun z hz ↦
    ((((A i j).analyticAt_eval_or_pole z).resolve_right fun h ↦
      hA z hz i j h.1).2.differentiableAt).differentiableWithinAt
  obtain ⟨ρ, hρ, hρS, Φ, Ψ, hΦ₀, h⟩ :=
    MathlibExt.Analysis.ODE.HolomorphicLinear.exists_fundamentalMatrix
      (S.finite_toSet.isClosed.isOpen_compl.mem_nhds hz₀) hdiff
  let U : Opens (puncturedLine S) :=
    ⟨Subtype.val ⁻¹' ball z₀ ρ, isOpen_ball.preimage continuous_subtype_val⟩
  have hU {z : ℂ} (hz : z ∈ ambientOpen S U) : z ∈ ball z₀ ρ := (mem_ambientOpen.mp hz).2
  have hzU : z₀ ∈ ambientOpen S U := mem_ambientOpen.mpr ⟨hz₀, mem_ball_self hρ⟩
  choose e he using fun j ↦ exists_section S hA U (fun z ↦ WithLp.toLp 2 fun i ↦ Φ z i j)
    fun z hz ↦ hasDerivAt_pi.2 fun i ↦ hasDerivAt_matrix.1 (h z (hU hz)).1 i j
  have heΦ {z : ℂ} (hz : z ∈ ambientOpen S U) : (Matrix.of fun i j ↦ (e j).1 z i) = Φ z := by
    ext i j
    rw [Matrix.of_apply, he j z hz]
  refine ⟨U, hzU, e, Ψ, fun j ↦ ?_, fun z hz ↦ ?_⟩
  · ext i
    rw [he j z₀ hzU, hΦ₀]
    simp [Matrix.one_apply]
  · rw [heΦ hz]
    exact (h z (hU hz)).2

variable {S hA hB} in
/-- A solution that vanishes at a point vanishes near it. -/
private lemma eventually_eq_zero {U : Opens (puncturedLine S)} (v : solutionSections S A hA U)
    {z₀ : ℂ} (hz₀ : z₀ ∈ ambientOpen S U) (h : v.1 z₀ = 0) : ∀ᶠ z in 𝓝 z₀, v.1 z = 0 := by
  obtain ⟨W, hW, e, Ψ, -, hΨ⟩ := exists_frame S hA (mem_ambientOpen.mp hz₀).1
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp
    ((isOpen_ambientOpen S U).inter (isOpen_ambientOpen S W)) z₀ ⟨hz₀, hW⟩
  -- `Ψ v` has zero derivative on a ball around `z₀`.
  have hd (z : ℂ) (hz : z ∈ ball z₀ ρ) : HasDerivAt (fun w ↦ Ψ w *ᵥ v.1 w) 0 z := by
    have h := (hΨ z (hball hz).2).1.matrix_mulVec (hasDerivAt_section v (hball hz).1)
    rwa [Matrix.neg_mulVec, Matrix.mulVec_mulVec, neg_add_cancel] at h
  filter_upwards [ball_mem_nhds z₀ hρ] with z hz
  have hc : Ψ z *ᵥ v.1 z = 0 := by
    rw [IsOpen.is_const_of_deriv_eq_zero isOpen_ball (convex_ball z₀ ρ).isPreconnected
      (fun w hw ↦ (hd w hw).differentiableAt.differentiableWithinAt) (fun w hw ↦ (hd w hw).deriv)
      hz (mem_ball_self hρ), h]
    exact Matrix.mulVec_zero _
  have hv : ⇑(v.1 z) = 0 := by
    rw [← Matrix.one_mulVec ⇑(v.1 z), ← (hΨ z (hball hz).2).2.1, ← Matrix.mulVec_mulVec, hc,
      Matrix.mulVec_zero]
  ext i
  exact congrFun hv i

/-- **Local solutions with a prescribed value.** Let $A$ be an $r \times r$ matrix of rational
functions with poles in the finite set $S \subset \mathbb{C}$. For every
$z_0 \in \mathbb{C} \setminus S$ and $c \in \mathbb{C}^r$ there are an open neighbourhood of $z_0$
in $\mathbb{C} \setminus S$ and a holomorphic solution $v$ of $v' = A v$ on it with
$v(z_0) = c$. -/
theorem exists_solutionSections_eq {z₀ : ℂ} (hz₀ : z₀ ∉ S) (c : EuclideanSpace ℂ (Fin r)) :
    ∃ (U : Opens (puncturedLine S)) (v : solutionSections S A hA U),
      z₀ ∈ ambientOpen S U ∧ v.1 z₀ = c := by
  obtain ⟨U, hU, e, -, he, -⟩ := exists_frame S hA hz₀
  refine ⟨U, ∑ j, c j • e j, hU, ?_⟩
  ext i
  simp [he, Finset.sum_apply, Pi.single_apply]

/-! ### Morphisms of solution sheaves -/

section Hom

variable {S hA hB}
variable {T : ∀ U : Opens (puncturedLine S),
    solutionSections S A hA U →ₗ[ℂ] solutionSections S B hB U}
  (hT : ∀ (U V : Opens (puncturedLine S)) (h : V ≤ U) (v : solutionSections S A hA U),
    T V (restrictSolution S A hA h v) = restrictSolution S B hB h (T U v))

include hT in
/-- The value at a point of the image of a solution under a natural map depends only on the value
of the solution there. -/
private lemma apply_eq_of_apply_eq {U V : Opens (puncturedLine S)} {v : solutionSections S A hA U}
    {w : solutionSections S A hA V} {z₀ : ℂ} (hU : z₀ ∈ ambientOpen S U)
    (hV : z₀ ∈ ambientOpen S V) (h : v.1 z₀ = w.1 z₀) : (T U v).1 z₀ = (T V w).1 z₀ := by
  -- The two solutions agree on a neighbourhood `N` of `z₀`.
  obtain ⟨hzS, hzU⟩ := mem_ambientOpen.mp hU
  have hzV := (mem_ambientOpen.mp hV).2
  have hUV : z₀ ∈ ambientOpen S (U ⊓ V) := mem_ambientOpen.mpr ⟨hzS, hzU, hzV⟩
  let d := restrictSolution S A hA inf_le_left v - restrictSolution S A hA inf_le_right w
  have hd {z : ℂ} (hz : z ∈ ambientOpen S (U ⊓ V)) : d.1 z = v.1 z - w.1 z := by
    simp [d, restrictSolution_apply _ _ hz]
  obtain ⟨O, hO, hOo, hzO⟩ := _root_.eventually_nhds_iff.mp
    (eventually_eq_zero d hUV (by rw [hd hUV, h, sub_self]))
  let N : Opens (puncturedLine S) :=
    (U ⊓ V) ⊓ ⟨Subtype.val ⁻¹' O, hOo.preimage continuous_subtype_val⟩
  have hNU : N ≤ U := inf_le_left.trans inf_le_left
  have hNV : N ≤ V := inf_le_left.trans inf_le_right
  have hzN : z₀ ∈ ambientOpen S N := mem_ambientOpen.mpr ⟨hzS, ⟨hzU, hzV⟩, hzO⟩
  have hvw : restrictSolution S A hA hNU v = restrictSolution S A hA hNV w :=
    section_ext fun z hz ↦ by
      rw [restrictSolution_apply hNU v hz, restrictSolution_apply hNV w hz, ← sub_eq_zero,
        ← hd (ambientOpen_mono S inf_le_left hz)]
      exact hO z (mem_ambientOpen.mp hz).2.2
  simpa only [hT, restrictSolution_apply _ _ hzN] using congrArg (fun u ↦ (T N u).1 z₀) hvw

include hT in
/-- A natural linear map of solutions is the action of a horizontal holomorphic matrix. -/
private lemma exists_horizontal_of_natural :
    ∃ G : ℂ → Matrix (Fin s) (Fin r) ℂ,
      (∀ z, z ∉ S → HasDerivAt G (evaluatedAt hB z * G z - G z * evaluatedAt hA z) z) ∧
      ∀ (U : Opens (puncturedLine S)) (v : solutionSections S A hA U),
        ∀ z ∈ ambientOpen S U, ⇑((T U v).1 z) = G z *ᵥ v.1 z := by
  classical
  choose W hW e Ψ he hΨ using fun (z : ℂ) (hz : z ∉ S) ↦ exists_frame S hA hz
  let G : ℂ → Matrix (Fin s) (Fin r) ℂ := fun z ↦
    if hz : z ∉ S then Matrix.of fun i j ↦ (T (W z hz) (e z hz j)).1 z i else 0
  have hGT (U : Opens (puncturedLine S)) (v : solutionSections S A hA U) (z : ℂ)
      (hz : z ∈ ambientOpen S U) : ⇑((T U v).1 z) = G z *ᵥ v.1 z := by
    have hzS := (mem_ambientOpen.mp hz).1
    rw [apply_eq_of_apply_eq hT hz (hW z hzS) (w := ∑ j, v.1 z j • e z hzS j) (by
      ext i; simp [he, Finset.sum_apply, Pi.single_apply])]
    ext i
    simp [G, hzS, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
  refine ⟨G, fun z₀ hz₀ ↦ ?_, hGT⟩
  -- Near `z₀`, `G` is the image of the local frame times the inverse of the frame.
  let F : ℂ → Matrix (Fin s) (Fin r) ℂ := fun z ↦
    Matrix.of fun i j ↦ (T (W z₀ hz₀) (e z₀ hz₀ j)).1 z i
  have hGF : ∀ z ∈ ambientOpen S (W z₀ hz₀), G z = F z * Ψ z₀ hz₀ z := by
    intro z hz
    have h : F z = G z * Matrix.of fun i j ↦ (e z₀ hz₀ j).1 z i := by
      ext i j
      exact congrFun (hGT _ (e z₀ hz₀ j) z hz) i
    rw [h, Matrix.mul_assoc, (hΨ z₀ hz₀ z hz).2.1, Matrix.mul_one]
  have hF : HasDerivAt F (evaluatedAt hB z₀ * F z₀) z₀ := hasDerivAt_matrix.2 fun i j ↦
    hasDerivAt_pi.1 (hasDerivAt_section (T _ (e z₀ hz₀ j)) (hW z₀ hz₀)) i
  have h := hF.matrix_mul (hΨ z₀ hz₀ z₀ (hW z₀ hz₀)).1
  rw [Matrix.mul_neg, ← Matrix.mul_assoc, Matrix.mul_assoc (evaluatedAt hB z₀), ← sub_eq_add_neg,
    ← hGF z₀ (hW z₀ hz₀)] at h
  refine hasDerivAt_matrix.2 fun i j ↦ (hasDerivAt_matrix.1 h i j).congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_ambientOpen S _).mem_nhds (hW z₀ hz₀)] with z hz
  rw [hGF z hz]

end Hom

/-- **Morphisms of solution sheaves come from horizontal matrices.** Let $A$ and $B$ be square
matrices of rational functions with poles in the finite set $S \subset \mathbb{C}$, of sizes $r$ and
$s$, and let $\varphi$ be a morphism from the sheaf of holomorphic solutions of $v' = A v$ on
$\mathbb{C} \setminus S$ to that of $w' = B w$. Then there is a function $G$ from $\mathbb{C}$ to
the complex $s \times r$ matrices such that $G'(z) = B(z)\,G(z) - G(z)\,A(z)$ at every
$z \in \mathbb{C} \setminus S$, with $G'$ the complex derivative, and $\varphi$ sends every solution
$v$ of $v' = A v$ on an open subset of $\mathbb{C} \setminus S$ to the solution
$z \mapsto G(z)\,v(z)$ of $w' = B w$. -/
theorem exists_horizontal_of_hom (φ : solutionSheaf S A hA ⟶ solutionSheaf S B hB) :
    ∃ G : ℂ → Matrix (Fin s) (Fin r) ℂ,
      (∀ z, z ∉ S → HasDerivAt G (evaluatedAt hB z * G z - G z * evaluatedAt hA z) z) ∧
      ∀ (U : Opens (puncturedLine S)) (v : solutionSections S A hA U),
        ∃ w : solutionSections S B hB U,
          (∀ z ∈ ambientOpen S U, ⇑(w.1 z) = G z *ᵥ v.1 z) ∧
          φ.hom.app (op U) ((solutionUnit S A hA).app (op U) v) =
            (solutionUnit S B hB).app (op U) w := by
  have := isIso_solutionUnit S hB
  let ψ : solutionPresheaf S A hA ⟶ solutionPresheaf S B hB :=
    solutionUnit S A hA ≫ φ.hom ≫ inv (solutionUnit S B hB)
  have hψ : ψ ≫ solutionUnit S B hB = solutionUnit S A hA ≫ φ.hom := by simp [ψ]
  obtain ⟨G, hG, hGT⟩ := exists_horizontal_of_natural (T := fun U ↦ (ψ.app (op U)).hom)
    fun U V h v ↦ congrArg (fun f ↦ f.hom v) (ψ.naturality (homOfLE h).op)
  exact ⟨G, hG, fun U v ↦ ⟨(ψ.app (op U)).hom v, hGT U v,
    congrArg (fun f ↦ (f.app (op U)).hom v) hψ.symm⟩⟩

end MathlibExt.AlgebraicGeometry.RegularSingularConnections
