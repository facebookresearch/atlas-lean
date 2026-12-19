/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Algebra.Projectivization
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Mathlib.Topology.Homotopy.Basic
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Eigenspace.Minpoly

/-!
# Homotopies through injective complex linear maps

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  author's online edition at Hatcher's Cornell page, retrieved 12 Dec 2026,
  §3.2, Theorem 3.19, pp. 220–221,
  and §4.2, Examples 4.53–4.54, pp. 381–383 (complex frames). Page numbers are printed pages.
-/

public noncomputable section

open Function Set Topology
open scoped unitInterval LinearAlgebra.Projectivization

namespace Complex.LinearPencil

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

/-- **Only finitely many members of a linear pencil lose injectivity.**
Let $f,g:V\to W$ be linear maps over a field, with $V$ finite dimensional and $f$
injective. Only finitely many scalars $z$ make $f+z(g-f)$ noninjective. No dimension
bound on the target and no injectivity assumption on $g$ are required.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §4.2, Example 4.53, p. 382, for interpolation through independent
frames in the infinite-dimensional contraction. The finite-exception pencil statement is
derived here and is not asserted there. -/
theorem finite_bad [FiniteDimensional K V] (f g : V →ₗ[K] W) (hf : Injective f) :
    {z : K | ¬Injective (AffineMap.lineMap f g z)}.Finite := by
  obtain ⟨l, hl⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  let A : Module.End K V := l.comp (g - f)
  refine (A.finite_hasEigenvalue.image (fun μ : K => -μ⁻¹)).subset ?_
  intro z hz
  have hn : z ≠ 0 := by rintro rfl; exact hz (by simpa using hf)
  obtain ⟨v, hv, hv0⟩ : ∃ v, AffineMap.lineMap f g z v = 0 ∧ v ≠ 0 := by
    by_contra! h; exact hz ((injective_iff_map_eq_zero _).mpr h)
  have h : v + z • A v = 0 := by
    have e := congrArg l hv
    change l (z • (g - f) v + f v) = l 0 at e
    rw [add_comm] at e
    rwa [map_add, map_smul, map_zero, show l (f v) = v from LinearMap.congr_fun hl v] at e
  refine ⟨-z⁻¹, Module.End.hasEigenvalue_of_hasEigenvector (x := v) ⟨?_, hv0⟩, by simp⟩
  rw [Module.End.mem_eigenspace_iff]
  have e : z • A v = -v := eq_neg_of_add_eq_zero_right h
  calc A v = z⁻¹ • (z • A v) := by rw [smul_smul, inv_mul_cancel₀ hn, one_smul]
       _ = (-z⁻¹) • v := by rw [e, smul_neg, neg_smul]

section Parameter

variable {E F : Type*} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
  [AddCommGroup F] [Module ℂ F]

/-- **Injective complex linear maps are joined inside their affine pencil.**
For two injective complex linear maps $f,g:E\to F$ with finite-dimensional source,
there is a continuous complex parameter path from zero to one such that every map
$f+z(g-f)$ along the path remains injective. This includes a zero-dimensional source.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §4.2, Examples 4.53–4.54, pp. 382–383, for connectivity of finite
complex orthonormal frame spaces. Connecting arbitrary injections inside this particular
affine pencil, without requiring isometries, is derived here. -/
theorem exists_parameter (f g : E →ₗ[ℂ] F) (hf : Injective f) (hg : Injective g) :
    ∃ p : Path (0 : ℂ) 1, ∀ t, Injective (AffineMap.lineMap f g (p t)) := by
  have h := (finite_bad f g hf).countable.isPathConnected_compl_of_one_lt_rank
    (by rw [Complex.rank_real_complex]; norm_num)
  obtain ⟨p, hp⟩ := h.joinedIn (x := 0) (y := 1) (by
    change ¬¬Injective (AffineMap.lineMap f g 0)
    rw [AffineMap.lineMap_apply_zero]; exact not_not.mpr hf) (by
    change ¬¬Injective (AffineMap.lineMap f g 1)
    rw [AffineMap.lineMap_apply_one]; exact not_not.mpr hg)
  exact ⟨p, fun t => not_not.mp (hp t)⟩

omit [FiniteDimensional ℂ E] in
private lemma quotient_injective (A : Submodule ℂ E) (B : Submodule ℂ F) (f : E →ₗ[ℂ] F)
    (h : B.comap f = A) : Injective (A.mapQ B f h.ge) := by
  rw [← LinearMap.ker_eq_bot, Submodule.ker_mapQ, h]
  rw [eq_bot_iff, Submodule.map_le_iff_le_comap, Submodule.comap_bot, Submodule.ker_mkQ]

/-- **Interpolating complex injections with a fixed inverse image of a subspace.**
Suppose two injective complex linear maps from a finite-dimensional space have the same
inverse image $A$ of a target subspace $B$. A single continuous path of affine parameters
from zero to one gives injective maps along the pencil whose inverse image of $B$ is always
exactly $A$. Neither the restrictions to $A$ nor their images inside $B$ must coincide.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition at Hatcher's Cornell page, retrieved 12 Dec 2026,
§3.2, Theorem 3.19, pp. 220–221, for the coordinate projective
subspaces whose intersection is a point. The simultaneous path on the ambient and quotient
spaces is derived here. -/
theorem exists_parameter_comap (f g : E →ₗ[ℂ] F) (hf : Injective f) (hg : Injective g)
    (A : Submodule ℂ E) (B : Submodule ℂ F) (h₀ : B.comap f = A) (h₁ : B.comap g = A) :
    ∃ p : Path (0 : ℂ) 1, ∀ t, let L := AffineMap.lineMap f g (p t)
      Injective L ∧ B.comap L = A := by
  let f' := A.mapQ B f h₀.ge
  let g' := A.mapQ B g h₁.ge
  let bad (f g : E →ₗ[ℂ] F) := {z : ℂ | ¬Injective (AffineMap.lineMap f g z)}
  let bad' := {z : ℂ | ¬Injective (AffineMap.lineMap f' g' z)}
  have hf' := quotient_injective A B f h₀
  have hg' := quotient_injective A B g h₁
  have fin : (bad f g ∪ bad').Finite := (finite_bad f g hf).union (finite_bad f' g' hf')
  have conn := fin.countable.isPathConnected_compl_of_one_lt_rank
    (by rw [Complex.rank_real_complex]; norm_num)
  have start : (0 : ℂ) ∈ (bad f g ∪ bad')ᶜ := by
    simpa only [bad, bad', mem_compl_iff, mem_union, mem_ofPred_eq, AffineMap.lineMap_apply_zero,
      not_or, not_not] using And.intro hf hf'
  have stop : (1 : ℂ) ∈ (bad f g ∪ bad')ᶜ := by
    simpa only [bad, bad', mem_compl_iff, mem_union, mem_ofPred_eq, AffineMap.lineMap_apply_one,
      not_or, not_not] using And.intro hg hg'
  obtain ⟨p, hp⟩ := conn.joinedIn 0 start 1 stop
  refine ⟨p, fun t => ⟨not_not.mp (fun h => hp t (Or.inl h)), ?_⟩⟩
  have hi : Injective (AffineMap.lineMap f' g' (p t)) := not_not.mp (fun h => hp t (Or.inr h))
  ext v
  have e : B.mkQ (AffineMap.lineMap f g (p t) v) = AffineMap.lineMap f' g' (p t) (A.mkQ v) := by
    change B.mkQ (p t • (g v - f v) + f v) = p t • (B.mkQ (g v) - B.mkQ (f v)) + B.mkQ (f v)
    rw [map_add, map_smul, map_sub]
  change AffineMap.lineMap f g (p t) v ∈ B ↔ v ∈ A
  rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.Quotient.mk_eq_zero]
  change B.mkQ _ = 0 ↔ A.mkQ v = 0
  rw [e]; exact (AffineMap.lineMap f' g' (p t)).map_eq_zero_iff hi

end Parameter

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

private lemma continuous_eval (f g : E →ₗ[ℂ] F) (p : Path (0 : ℂ) 1) :
    Continuous fun q : I × E => AffineMap.lineMap f g (p q.1) q.2 :=
  ((p.continuous.comp continuous_fst).smul ((g - f).continuous_of_finiteDimensional.comp
    continuous_snd)).add (f.continuous_of_finiteDimensional.comp continuous_snd)

abbrev projectiveMap (f : E →ₗ[ℂ] F) (hf : Injective f) : C(ℙ ℂ E, ℙ ℂ F) :=
  ⟨Projectivization.map f hf, Projectivization.continuous_map hf f.continuous_of_finiteDimensional⟩

/-- **Projectivizing an injective path in a linear pencil.**
A continuous path of complex parameters from zero to one along which the affine pencil of
two linear injections remains injective induces a homotopy of their projective maps. Its
value at each time is induced by the linear map at that same parameter.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition at Hatcher's Cornell page, retrieved 12 Dec 2026,
§3.2, proof of Theorem 3.19, p. 221, for passing a homogeneous
coordinate deformation to projective space. The construction for paths
$t\mapsto(1-p(t))f+p(t)g$ of injective linear maps in the pencil of $f$ and $g$, along a path
$p$ from $0$ to $1$ in $\mathbb C$, with finite-dimensional source, is derived here. -/
def projectivePath (f g : E →ₗ[ℂ] F) (hf : Injective f) (hg : Injective g)
    (p : Path (0 : ℂ) 1) (h : ∀ t, Injective (AffineMap.lineMap f g (p t))) :
    (projectiveMap f hf).Homotopy (projectiveMap g hg) := by
  refine { toFun := fun q => projectiveMap _ (h q.1) q.2
           continuous_toFun := ?_, map_zero_left := ?_, map_one_left := ?_ }
  · apply (IsOpenQuotientMap.id.prodMap (Projectivization.isOpenQuotientMap_mk' (K := ℂ)
      (V := E))).isQuotientMap.continuous_iff.mpr
    apply Projectivization.continuous_mk
    exact (continuous_eval f g p).comp (continuous_fst.prodMk
      (continuous_subtype_val.comp continuous_snd))
  · intro x; simp [projectiveMap, p.source]
  · intro x; simp [projectiveMap, p.target]

lemma projectivePath_apply (f g : E →ₗ[ℂ] F) (hf : Injective f) (hg : Injective g)
    (p : Path (0 : ℂ) 1) (h : ∀ t, Injective (AffineMap.lineMap f g (p t))) (t : I) (x : ℙ ℂ E) :
    projectivePath f g hf hg p h (t, x) = projectiveMap _ (h t) x := by rfl

/-- **Homotopy between complex projective linear inclusions.**
Any two maps of projective spaces induced by injective complex linear maps from the same
finite-dimensional normed space to a fixed normed target are homotopic. At every time the
map is induced by an injection in their complex linear pencil.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition at Hatcher's Cornell page, retrieved 12 Dec 2026,
§3.2, Theorem 3.19, pp. 220–221, for the coordinate projective
inclusions in the ring calculation. The homotopy for arbitrary linear injections and its
pencil constraint are derived here. -/
theorem projective_homotopy (f g : E →ₗ[ℂ] F) (hf : Injective f) (hg : Injective g) :
    ∃ H : (projectiveMap f hf).Homotopy (projectiveMap g hg),
      ∃ p : Path (0 : ℂ) 1, ∃ h : ∀ t, Injective (AffineMap.lineMap f g (p t)),
        ∀ t x, H (t, x) = projectiveMap _ (h t) x := by
  obtain ⟨p, h⟩ := exists_parameter f g hf hg
  exact ⟨projectivePath f g hf hg p h, p, h, projectivePath_apply f g hf hg p h⟩

/-- **A common projective image is constant along the injective pencil.**
If two complex linear injections send a given source line to the same target line, every
injective member of their affine pencil sends that source line to the same target line.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition at Hatcher's Cornell page, retrieved 12 Dec 2026,
§3.2, Theorem 3.19, pp. 220–221, for the homogeneous-coordinate
model in the projective calculation. The pointwise pencil criterion is derived here. -/
lemma projective_pencil_eq (f g : E →ₗ[ℂ] F) (hf : Injective f) (hg : Injective g)
    (z : ℂ) (hz : Injective (AffineMap.lineMap f g z)) (x : ℙ ℂ E)
    (hx : projectiveMap f hf x = projectiveMap g hg x) :
    projectiveMap (AffineMap.lineMap f g z) hz x = projectiveMap f hf x := by
  induction x using Projectivization.ind with | h v hv =>
    change Projectivization.mk ℂ (f v) _ = Projectivization.mk ℂ (g v) _ at hx
    obtain ⟨b, hb⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mp hx.symm
    apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr
    refine ⟨1 + z * (b - 1), ?_⟩
    change _ = z • (g v - f v) + f v
    rw [add_comm (z • _)]
    rw [← hb, add_smul, one_smul, mul_smul, sub_smul, one_smul]

/-- **A projective homotopy stationary on all common images.**
The projective maps of two injective complex linear maps with finite-dimensional source
are homotopic relative to their entire coincidence set: each line whose *image line* is
the same at both ends keeps that image throughout. The two maps need not agree on any
nonzero vector on that line.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition at Hatcher's Cornell page, retrieved 12 Dec 2026,
§3.2, Theorem 3.19, pp. 220–221, for coordinate subspaces in the
projective-space calculation. Stationarity on the projective coincidence set is derived here. -/
theorem homotopicRel_coincidence (f g : E →ₗ[ℂ] F) (hf : Injective f) (hg : Injective g) :
    (projectiveMap f hf).HomotopicRel (projectiveMap g hg)
      {x | projectiveMap f hf x = projectiveMap g hg x} := by
  obtain ⟨H, p, h, he⟩ := projective_homotopy f g hf hg
  refine ⟨⟨H, fun t x hx => ?_⟩⟩
  change H (t, x) = projectiveMap f hf x
  rw [he]
  exact projective_pencil_eq f g hf hg _ _ x hx

end Complex.LinearPencil
