/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Rational approximations to linear subspaces

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

Attribution and modification notice (Apache License 2.0, Section 4):
taken from leanprover/lean-eval at commit
38361be884302c7edce1908c4aef8296eb2cb27e, module `LeanEval.NumberTheory.LinearSubspaces` —
annals_linear_subspaces (manifest `manifests/problems/annals_linear_subspaces.toml`, rev 1,
submitter Justus Springer, status active) —
distributed under the Apache License, Version 2.0. lean-eval ships no
`NOTICE` file. Changes made: converted each `@[eval_problem]` theorem
into a Batteries `theorem_wanted` (data/instance holes into
`def_wanted`), replaced `EvalTools.Markers` with
`Batteries.Util.ProofWanted`, inlined any `LeanEval` helper modules,
and placed the declarations in the `MathlibExt.NumberTheory.LinearSubspacesWanted` namespace.
The statement is now proved here, with its definitions unchanged.
Source: N. de Saxcé, `Rational approximations to linear subspaces`, Annals of Math, 203 (3) 2026. Statement taken from https://github.com/ImperialCollegeLondon/AnnalsChallenge (v1.0.0, e32eb14), AnnalsChallenge/AnnalsOfMathematics/2026-203-3-LinearSubspaces.lean
-/
module

public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.Analysis.InnerProductSpace.ExteriorPower
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.LinearAlgebra.Projectivization.Basic
import MathlibExt.Analysis.InnerProductSpace.CauchyInterlacing
import MathlibExt.Geometry.Euclidean.Crystallographic.Normalization
import MathlibExt.LinearAlgebra.Matrix.PosDef.MinkowskiSecondTheorem
import MathlibExt.LinearAlgebra.Matrix.PosDef.SuccessiveMinimaCharacterization
import MathlibExt.LinearAlgebra.Matrix.PosSemidefDeterminant
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion
import Mathlib.Data.Nat.Prime.Int
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

@[expose] public section

namespace MathlibExt.NumberTheory.LinearSubspacesWanted
/-!
# Main Statement from Rational approximations to linear subspaces

We formalise the statement of the main result from N. de Saxcé,
`Rational approximations to linear subspaces`, Annals of Math, 203 (3) 2026.
-/

set_option autoImplicit false

noncomputable section

namespace LinearSubspaces

open ENNReal Real Module exteriorPower InnerProductGeometry

open scoped LinearAlgebra.Projectivization

variable {d : ℕ}

local notation "ℝᵈ" => EuclideanSpace ℝ (Fin d)

/-- **Distance between lines.** For lines $x$ and $y$ through the origin in $\mathbb{R}^d$, the
distance $\operatorname{dist}(x, y)$ is $\sin \theta$, where $\theta \in [0, \pi]$ is the angle
between nonzero vectors spanning $x$ and $y$. This is the usual distance on the projective
space. -/
def distLines (x y : ℙ ℝ ℝᵈ) : ℝ := sin (angle x.rep y.rep)

/-- **Distance from a line to a subspace.** For a line $x$ through the origin in $\mathbb{R}^d$
and a subspace $y$ of $\mathbb{R}^d$, the distance $\operatorname{dist}(x, y)$ is the infimum,
over all lines $y'$ contained in $y$, of the distance $\operatorname{dist}(x, y')$ between the
lines $x$ and $y'$. When $y = 0$ there is no such line and the value is $0$. -/
def distLineSubspace (x : ℙ ℝ ℝᵈ) (y : Submodule ℝ ℝᵈ) : ℝ :=
  ⨅ y' : {y' : ℙ ℝ ℝᵈ // y'.submodule ≤ y}, distLines x y'.1

/-- **Distance between subspaces.** For subspaces $x$ and $y$ of $\mathbb{R}^d$, the distance
$\operatorname{dist}(x, y)$ is defined as follows. If $\dim y \le \dim x$, it is the supremum,
over all lines $y'$ contained in $y$, of the distance $\operatorname{dist}(y', x)$ from the line
$y'$ to the subspace $x$. If $\dim y > \dim x$, it is the supremum, over all lines $x'$ contained
in $x$, of the distance $\operatorname{dist}(x', y)$ from the line $x'$ to the subspace $y$. A
supremum over no lines is $0$. -/
def distSubspaces (x y : Submodule ℝ ℝᵈ) : ℝ :=
  if finrank ℝ y ≤ finrank ℝ x then
    ⨆ y' : {y' : ℙ ℝ ℝᵈ // y'.submodule ≤ y}, distLineSubspace y'.1 x
  else
    ⨆ x' : {x' : ℙ ℝ ℝᵈ // x'.submodule ≤ x}, distLineSubspace x'.1 y

/-- **The integer lattice.** $\mathbb{Z}^d$ is the $\mathbb{Z}$-submodule of $\mathbb{R}^d$
spanned by the standard basis vectors, that is, the lattice of points with integer coordinates. -/
abbrev intPoints : Submodule ℤ ℝᵈ :=
  .span ℤ (Set.range (EuclideanSpace.basisFun (Fin d) ℝ).toBasis)

local notation "ℤᵈ" => intPoints

/-- **Integer points of a subspace.** For a subspace $V$ of $\mathbb{R}^d$, this is the set
$V \cap \mathbb{Z}^d$ of integer points of $V$, as a $\mathbb{Z}$-submodule of $V$. -/
def intPointsSubspace (V : Submodule ℝ ℝᵈ) : Submodule ℤ V :=
  ZLattice.comap ℝ ℤᵈ V.subtype

instance (V : Submodule ℝ ℝᵈ) : DiscreteTopology (intPointsSubspace V) :=
  ZLattice.comap_discreteTopology ℝ _ (by fun_prop) V.injective_subtype

/-- **Rational subspace.** A subspace $V$ of $\mathbb{R}^d$ is rational if $V \cap \mathbb{Z}^d$
is a full-rank lattice in $V$, that is, a discrete subgroup of $V$ that spans $V$ over
$\mathbb{R}$.

The paper does not state which definition of rational subspace it uses; this one is common
and is the most convenient for defining heights of rational subspaces. -/
abbrev IsRational (V : Submodule ℝ ℝᵈ) : Prop :=
  IsZLattice ℝ (intPointsSubspace V)

/-- **Chosen basis of a rational subspace.** For a rational subspace $V$ of $\mathbb{R}^d$, this
is a fixed choice of a $\mathbb{Z}$-basis of the lattice $V \cap \mathbb{Z}^d$, indexed by
$\{0, \dots, \dim V - 1\}$ and viewed as an $\mathbb{R}$-basis of $V$. -/
def chosenBasis (V : Submodule ℝ ℝᵈ) (hV : IsRational V) : Basis (Fin (finrank ℝ V)) ℝ V :=
  .ofZLatticeBasis ℝ _ <| .reindex (Free.chooseBasis ℤ (intPointsSubspace V)) <|
    Fintype.equivFinOfCardEq <| by rw [← finrank_eq_card_chooseBasisIndex, ZLattice.rank ℝ]

/-- **Height of a rational subspace.** For a rational subspace $V$ of $\mathbb{R}^d$ of dimension
$k$, let $v_1, \dots, v_k$ be the chosen basis of the lattice $V \cap \mathbb{Z}^d$. The height of
$V$ is $H(V) = \lVert v_1 \wedge \dots \wedge v_k \rVert$, where the exterior power
$\bigwedge^k \mathbb{R}^d$ carries the inner product whose value on decomposable elements
$u_1 \wedge \dots \wedge u_k$ and $w_1 \wedge \dots \wedge w_k$ is the Gram determinant
$\det(\langle u_i, w_j \rangle)_{i,j}$. -/
def height (V : Submodule ℝ ℝᵈ) (hV : IsRational V) : ℝ :=
  ‖ιMulti ℝ _ (V.subtype ∘ chosenBasis V hV)‖

/-- **Diophantine exponent.** Let $x$ be a subspace of $\mathbb{R}^d$ and let $k$ be a natural
number. For subspaces $v$ of $\mathbb{R}^d$ write $\operatorname{dist}(v, x)$ for the distance
between the subspaces $v$ and $x$, and for a rational subspace $v$ write $H(v)$ for its height.
The diophantine exponent $\beta_k(x)$ of $x$ for approximation by $k$-dimensional rational
subspaces is the infimum, taken in $[0, \infty]$, of the set of real numbers $\beta > 0$ for
which there is a real number $c > 0$ such that $\operatorname{dist}(v, x) \ge c \, H(v)^{-\beta}$
for every $k$-dimensional rational subspace $v$ of $\mathbb{R}^d$. In particular
$\beta_k(x) = \infty$ when there is no such $\beta$. -/
def diophantineExponent (k : ℕ) (x : Submodule ℝ ℝᵈ) : ℝ≥0∞ :=
  sInf (.ofReal '' {β : ℝ | β > 0 ∧ ∃ c > 0, ∀ v : Submodule ℝ ℝᵈ, finrank ℝ v = k →
    (hv : IsRational v) → distSubspaces v x ≥ c * height v hv ^ (-β)})

open scoped RealInnerProductSpace

private lemma residual_le (U : Submodule ℝ ℝᵈ) (v : ℝᵈ) {w : ℝᵈ} (hw : w ∈ U) :
    ‖Uᗮ.starProjection v‖ ≤ ‖v - w‖ := by
  rw [Submodule.starProjection_orthogonal_val, ← dist_eq_norm, ← dist_eq_norm,
    U.dist_starProjection_eq_infDist]
  exact Metric.infDist_le_dist_of_mem hw

private abbrev Lines (U : Submodule ℝ ℝᵈ) := {p : ℙ ℝ ℝᵈ // p.submodule ≤ U}

private lemma hasLines {U : Submodule ℝ ℝᵈ} (h : 0 < finrank ℝ U) : Nonempty (Lines U) := by
  obtain ⟨v, hv, hv0⟩ := U.ne_bot_iff.mp (by
    intro e; rw [e, finrank_bot] at h; exact (lt_irrefl _) h)
  exact ⟨⟨Projectivization.mk ℝ v hv0, by
    rwa [Projectivization.submodule_mk, Submodule.span_singleton_le_iff_mem]⟩⟩

private lemma rep_mem {U : Submodule ℝ ℝᵈ} (p : Lines U) : p.val.rep ∈ U := by
  rw [← Submodule.span_singleton_le_iff_mem, ← Projectivization.submodule_eq]
  exact p.property

private lemma sine_sq (v w : ℝᵈ) :
    (sin (angle v w) * ‖v‖) ^ 2 * ‖w‖ ^ 2 = ‖v‖ ^ 2 * ‖w‖ ^ 2 - ⟪v, w⟫ ^ 2 := by
  rw [← mul_pow, mul_assoc, sin_angle_mul_norm_mul_norm, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, ← sq, Real.sq_sqrt]
  have h := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm v w) 2
  rwa [sq_abs, mul_pow, ← sub_nonneg] at h

private lemma line_dist (p : ℙ ℝ ℝᵈ) (U : Submodule ℝ ℝᵈ) (hU : 0 < finrank ℝ U) :
    distLineSubspace p U = ‖Uᗮ.starProjection p.rep‖ / ‖p.rep‖ := by
  have := hasLines hU
  have hp := norm_pos_iff.mpr p.rep_ne_zero
  have hpy := Submodule.norm_sq_eq_add_norm_sq_starProjection p.rep U
  have he (q : Lines U) : ⟪p.rep, q.val.rep⟫ = ⟪U.starProjection p.rep, q.val.rep⟫ := by
    simpa [inner_sub_left, sub_eq_zero] using
      Submodule.starProjection_inner_eq_zero p.rep _ (rep_mem q)
  have hlo (q : Lines U) : ‖Uᗮ.starProjection p.rep‖ / ‖p.rep‖ ≤ distLines p q.val := by
    rw [div_le_iff₀ hp, distLines]
    apply le_of_sq_le_sq _ (mul_nonneg (sin_angle_nonneg ..) hp.le)
    apply le_of_mul_le_mul_right _ (pow_pos (norm_pos_iff.mpr q.val.rep_ne_zero) 2)
    rw [sine_sq, he]
    have h := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm
      (U.starProjection p.rep) q.val.rep) 2
    rw [sq_abs, mul_pow] at h
    linarith only [h, congrArg (· * ‖q.val.rep‖ ^ 2) hpy]
  refine le_antisymm ?_ (le_ciInf hlo)
  have hb : BddBelow (Set.range fun q : Lines U ↦ distLines p q.val) :=
    ⟨_, Set.forall_mem_range.mpr hlo⟩
  by_cases hz : U.starProjection p.rep = 0
  · obtain ⟨q⟩ := hasLines hU
    refine (ciInf_le hb q).trans ((Real.sin_le_one _).trans ?_)
    rw [le_div_iff₀ hp, one_mul]
    apply le_of_sq_le_sq _ (norm_nonneg _)
    simp [Submodule.starProjection_orthogonal_val, hz]
  let q : Lines U := ⟨Projectivization.mk ℝ _ hz, by
    rw [Projectivization.submodule_mk, Submodule.span_singleton_le_iff_mem]
    exact U.starProjection_apply_mem _⟩
  refine (ciInf_le hb q).trans ?_
  rw [le_div_iff₀ hp, distLines]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  apply le_of_mul_le_mul_right _ (pow_pos (norm_pos_iff.mpr q.val.rep_ne_zero) 2)
  rw [sine_sq, he]
  obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep ℝ _ hz
  change (c : ℝ) • U.starProjection p.rep = q.val.rep at hc
  rw [← hc, real_inner_smul_right, real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs, hpy]
  exact le_of_eq (by ring)

private def gap (U V : Submodule ℝ ℝᵈ) := ⨆ p : Lines U, distLineSubspace p.val V

private def Near (U V : Submodule ℝ ℝᵈ) (δ : ℝ) :=
  ∀ v ∈ U, ‖Vᗮ.starProjection v‖ ≤ δ * ‖v‖

private lemma near_iff {U V : Submodule ℝ ℝᵈ} (hu : 0 < finrank ℝ U)
    (hv : 0 < finrank ℝ V) (δ : ℝ) : Near U V δ ↔ gap U V ≤ δ := by
  have := hasLines hu
  have hb : BddAbove (Set.range fun p : Lines U ↦ distLineSubspace p.val V) := by
    refine ⟨1, Set.forall_mem_range.mpr fun p ↦ ?_⟩
    rw [line_dist _ _ hv, div_le_iff₀ (norm_pos_iff.mpr p.val.rep_ne_zero), one_mul]
    exact Vᗮ.norm_starProjection_apply_le _
  constructor
  · intro h
    refine ciSup_le fun p ↦ ?_
    rw [line_dist _ _ hv, div_le_iff₀ (norm_pos_iff.mpr p.val.rep_ne_zero)]
    exact h _ (rep_mem p)
  intro h v hU
  by_cases hz : v = 0
  · simp [hz]
  let p : Lines U := ⟨Projectivization.mk ℝ v hz, by
    rwa [Projectivization.submodule_mk, Submodule.span_singleton_le_iff_mem]⟩
  have e := (le_ciSup hb p).trans h
  rw [line_dist _ _ hv, div_le_iff₀ (norm_pos_iff.mpr p.val.rep_ne_zero)] at e
  obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep ℝ _ hz
  change (c : ℝ) • v = p.val.rep at hc
  rw [← hc, map_smul, norm_smul, norm_smul, mul_left_comm δ] at e
  exact le_of_mul_le_mul_left e (norm_pos_iff.mpr c.ne_zero)

private lemma near_reverse {U V : Submodule ℝ ℝᵈ} (huv : finrank ℝ U = finrank ℝ V)
    {δ : ℝ} (hδ : 0 ≤ δ) (h : Near U V δ) : Near V U (2 * δ) := by
  by_cases hd : 1 ≤ 2 * δ
  · exact fun v _ ↦ (Uᗮ.norm_starProjection_apply_le v).trans
      (le_mul_of_one_le_left (norm_nonneg _) hd)
  have hn (u : U) : ‖(u : ℝᵈ)‖ ≤ 2 * ‖V.starProjection u‖ := by
    have e := h u u.property
    rw [Submodule.starProjection_orthogonal_val] at e
    linarith [norm_le_norm_sub_add (u : ℝᵈ) (V.starProjection u),
      mul_le_mul_of_nonneg_right (le_of_not_ge hd) (norm_nonneg (u : ℝᵈ))]
  let f : U →ₗ[ℝ] V := V.orthogonalProjectionOnto.toLinearMap.comp U.subtype
  have hf : Function.Surjective f := by
    rw [← LinearMap.injective_iff_surjective_of_finrank_eq_finrank huv,
      ← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro u hu
    have e := hn u
    change ‖(u : ℝᵈ)‖ ≤ 2 * ‖(f u : ℝᵈ)‖ at e
    simpa [hu] using e
  intro v hv
  obtain ⟨u, hu⟩ := hf ⟨v, hv⟩
  have he : V.starProjection u = v := congrArg Subtype.val hu
  have e := h u u.property
  rw [Submodule.starProjection_orthogonal_val, he] at e
  have en := hn u
  rw [he] at en
  refine (residual_le U v u.property).trans ?_
  rw [norm_sub_rev]
  linarith [mul_le_mul_of_nonneg_left en hδ]

private lemma dist_bounds {U V : Submodule ℝ ℝᵈ} (hu : 0 < finrank ℝ U)
    (huv : finrank ℝ U ≤ finrank ℝ V) :
    0 ≤ distSubspaces U V ∧ Near U V (2 * distSubspaces U V) ∧
      ∀ δ : ℝ, 0 ≤ δ → Near U V δ → distSubspaces U V ≤ 2 * δ := by
  have hv := hu.trans_le huv
  have hn (A B : Submodule ℝ ℝᵈ) (ha : 0 < finrank ℝ A) (hb : 0 < finrank ℝ B) :
      0 ≤ gap A B := by
    obtain ⟨v, h, h0⟩ := A.ne_bot_iff.mp (by
      intro e; rw [e, finrank_bot] at ha; exact (lt_irrefl _) ha)
    exact nonneg_of_mul_nonneg_left ((norm_nonneg _).trans
      ((near_iff ha hb _).mpr le_rfl v h)) (norm_pos_iff.mpr h0)
  unfold distSubspaces
  split_ifs with he
  · have h := hn V U hv hu
    exact ⟨h, near_reverse (he.antisymm huv) h ((near_iff hv hu _).mpr le_rfl),
      fun δ hδ he' ↦ (near_iff hv hu _).mp (near_reverse (huv.antisymm he) hδ he')⟩
  · have h := hn U V hu hv
    exact ⟨h, (near_iff hu hv _).mpr (by change gap U V ≤ 2 * gap U V; linarith),
      fun δ hδ he' ↦ ((near_iff hu hv _).mp he').trans (by linarith)⟩

/-! ### Integral frames and Gram determinants -/

section Frames

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma gram_det (b : OrthonormalBasis (Fin d) ℝ E) (v : Fin d → E) :
    (Matrix.gram ℝ v).det = (b.toBasis.det v) ^ 2 := by
  have he : Matrix.of (fun i j ↦ b.repr (v j) i) = b.toBasis.toMatrix v := by
    ext i j
    rw [Matrix.of_apply, Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply]
  rw [Matrix.gram_eq_conjTranspose_mul b, he, Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.det_mul, Matrix.det_transpose, Basis.det_apply, sq]

private lemma det_upper (b : OrthonormalBasis (Fin d) ℝ E) (v : Fin d → E) :
    |b.toBasis.det v| ≤ ∏ i, ‖v i‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs, ← gram_det, ← Finset.prod_pow]
  simpa only [Matrix.gram_apply, real_inner_self_eq_norm_sq] using
    (Matrix.posSemidef_gram ℝ v).det_le_prod_diag

private lemma integer_bound {x : ℝ} (hx : x ≠ 0) (hz : x ∈ Set.range (algebraMap ℤ ℝ)) :
    1 ≤ |x| := by
  obtain ⟨n, rfl⟩ := hz
  change (n : ℝ) ≠ 0 at hx
  change 1 ≤ |(n : ℝ)|
  exact_mod_cast Int.one_le_abs (show n ≠ 0 by intro h; simp [h] at hx)

private lemma det_lower [FiniteDimensional ℝ E] (b : Basis (Fin d) ℝ E) (v : Fin d → E)
    (hli : LinearIndependent ℝ v) (hz : ∀ i, v i ∈ Submodule.span ℤ (Set.range b)) :
    1 ≤ |b.det v| := by
  apply integer_bound
  · exact ((b.is_basis_iff_det).mp ⟨hli, hli.span_eq_top_of_card_eq_finrank'
      (finrank_eq_card_basis b).symm⟩).ne_zero
  choose a ha using fun i ↦ (b.mem_span_iff_repr_mem ℤ _).mp (hz i)
  let A : Matrix (Fin d) (Fin d) ℤ := Matrix.of fun i j ↦ a j i
  refine ⟨A.det, ?_⟩
  rw [RingHom.map_det, Basis.det_apply]
  congr 1
  ext i j
  exact ha j i

private lemma gram_eval (v : Fin d → E) (z : Fin d → ℝ) :
    z ⬝ᵥ (Matrix.gram ℝ v).mulVec z = ‖∑ i, z i • v i‖ ^ 2 := by
  simpa only [star_trivial, real_inner_self_eq_norm_sq] using
    Matrix.star_dotProduct_gram_mulVec v z z

-- Use the same minima theorem on the ambient lattice and on a rational plane.
private lemma frame [FiniteDimensional ℝ E] (b : Basis (Fin d) ℝ E) (T : E →ₗ[ℝ] E)
    (ht : LinearMap.det T ≠ 0) :
    ∃ v : Fin d → E, LinearIndependent ℝ v ∧ (∀ i, v i ∈ Submodule.span ℤ (Set.range b)) ∧
      Monotone (fun i ↦ ‖T (v i)‖) ∧
      (∏ i, ‖T (v i)‖) ^ 2 ≤ (d : ℝ) ^ d * (Matrix.gram ℝ (T ∘ b)).det ∧
      ∀ (i : Fin d) (w : Fin d → E), LinearIndependent ℝ w →
        (∀ j, w j ∈ Submodule.span ℤ (Set.range b)) → ∀ B : ℝ, (∀ j ≤ i, ‖T (w j)‖ ≤ B) →
          ‖T (v i)‖ ≤ B := by
  have hT := (LinearMap.isUnit_iff_ker_eq_bot T).mp
    ((LinearMap.isUnit_iff_isUnit_det T).mpr (isUnit_iff_ne_zero.mpr ht))
  have hY := Matrix.posDef_gram_iff_linearIndependent.mpr (b.linearIndependent.map' T hT)
  obtain ⟨z, hz⟩ := Matrix.exists_isGreedyMinima hY
  let Z (i : Fin d) := (Int.cast ∘ z i : Fin d → ℝ)
  let v (i : Fin d) := b.equivFun.symm (Z i)
  have hev (i : Fin d) : Z i ⬝ᵥ (Matrix.gram ℝ (T ∘ b)).mulVec (Z i) = ‖T (v i)‖ ^ 2 := by
    simp only [gram_eval, v, Basis.equivFun_symm_apply, map_sum, map_smul, Function.comp_apply]
  refine ⟨v, hz.linearIndependent.map' b.equivFun.symm.toLinearMap
    (LinearMap.ker_eq_bot.mpr b.equivFun.symm.injective), ?_, ?_, ?_, ?_⟩
  · intro i
    apply (b.mem_span_iff_repr_mem ℤ _).mpr
    intro j
    refine ⟨z i j, ?_⟩
    change Z i j = b.equivFun (b.equivFun.symm (Z i)) j
    rw [LinearEquiv.apply_symm_apply]
  · intro i j hij
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [← hev, ← hev]
    exact hz.monotone hij
  · rw [← Finset.prod_pow]
    simp_rw [← hev]
    exact hz.prod_le_pow_mul_det hY
  intro i w hw hwz B hB
  choose y hy using fun j ↦ (b.mem_span_iff_repr_mem ℤ _).mp (hwz j)
  have he (j : Fin d) : (Int.cast ∘ y j : Fin d → ℝ) = b.equivFun (w j) := funext (hy j)
  apply le_of_sq_le_sq _ ((norm_nonneg _).trans (hB i le_rfl))
  rw [← hev]
  apply (hz.isLeast_linearIndependent i).2
  refine ⟨fun j ↦ y (Fin.castLE i.isLt j), ?_, ?_⟩
  · simp_rw [he]
    exact (hw.map' b.equivFun.toLinearMap (LinearMap.ker_eq_bot.mpr b.equivFun.injective)).comp
      _ (Fin.castLE_injective _)
  · intro j
    rw [he, gram_eval]
    simp only [Function.comp_apply, ← map_smul, ← map_sum, ← Basis.equivFun_symm_apply,
      LinearEquiv.symm_apply_apply]
    exact pow_le_pow_left₀ (norm_nonneg _) (hB _ (Nat.lt_succ_iff.mp j.isLt)) 2

end Frames

private lemma span_chosen (V : Submodule ℝ ℝᵈ) (hv : IsRational V) :
    Submodule.span ℤ (Set.range (chosenBasis V hv)) = intPointsSubspace V := by
  unfold chosenBasis
  exact Basis.ofZLatticeBasis_span ℝ _ _

private lemma height_sq (V : Submodule ℝ ℝᵈ) (hv : IsRational V) :
    height V hv ^ 2 = (Matrix.gram ℝ (chosenBasis V hv)).det := by
  unfold height
  rw [← real_inner_self_eq_norm_sq, inner_ιMulti_self]
  rfl

private lemma height_pos (V : Submodule ℝ ℝᵈ) (hv : IsRational V) : 0 < height V hv := by
  have h := (Matrix.posDef_gram_iff_linearIndependent.mpr
    (chosenBasis V hv).linearIndependent).det_pos
  rw [← height_sq] at h
  exact lt_of_le_of_ne (norm_nonneg _) (by intro e; rw [← e] at h; norm_num at h)

private lemma short_point (V : Submodule ℝ ℝᵈ) (hv : IsRational V) (hk : 0 < finrank ℝ V) :
    ∃ v ∈ V, v ∈ ℤᵈ ∧ v ≠ 0 ∧
      (‖v‖ ^ finrank ℝ V) ^ 2 ≤ (finrank ℝ V : ℝ) ^ finrank ℝ V * height V hv ^ 2 := by
  obtain ⟨v, hli, hz, hm, hp, -⟩ := frame (chosenBasis V hv) LinearMap.id (by simp)
  let i : Fin (finrank ℝ V) := ⟨0, hk⟩
  rw [span_chosen] at hz
  refine ⟨v i, (v i).property, hz i, fun e ↦ hli.ne_zero i (Subtype.ext e), ?_⟩
  rw [height_sq]
  refine le_trans ?_ hp
  apply pow_le_pow_left₀ (by positivity)
  simpa using Finset.prod_le_prod₀ (s := Finset.univ) (f := fun _ : Fin (finrank ℝ V) ↦ ‖v i‖)
    (fun _ _ ↦ norm_nonneg _) (fun j _ ↦ hm (show i ≤ j from Nat.zero_le _))

private lemma plane_height {k : ℕ} (v : Fin k → ℝᵈ) (hli : LinearIndependent ℝ v)
    (hz : ∀ i, v i ∈ ℤᵈ) :
    ∃ h : IsRational (Submodule.span ℝ (Set.range v)),
      height _ h ≤ ∏ i, ‖v i‖ := by
  let V := Submodule.span ℝ (Set.range v)
  let w : Fin k → V := fun i ↦ ⟨v i, Submodule.subset_span (Set.mem_range_self i)⟩
  have hli' : LinearIndependent ℝ w := LinearIndependent.of_comp V.subtype hli
  have he : k = finrank ℝ V := by simpa [V] using (finrank_span_eq_card hli).symm
  have hsp := hli'.span_eq_top_of_card_eq_finrank' ((Fintype.card_fin k).trans he)
  have hv : IsRational V := by
    constructor
    refine top_unique (hsp ▸ ?_ : ⊤ ≤ _)
    exact Submodule.span_mono (Set.range_subset_iff.mpr hz)
  refine ⟨hv, ?_⟩
  let e := finCongr he
  let a := (Basis.mk hli' hsp.ge).reindex e
  let b := chosenBasis V hv
  let o := stdOrthonormalBasis ℝ V
  have hi : ∀ i, a i ∈ Submodule.span ℤ (Set.range b) := by
    rw [show Submodule.span ℤ (Set.range b) = intPointsSubspace V from span_chosen V hv]
    intro i
    simp only [a, Basis.reindex_apply, Basis.mk_apply]
    exact hz _
  have hh : height V hv = |o.toBasis.det b| := by
    apply (sq_eq_sq₀ (height_pos V hv).le (abs_nonneg _)).mp
    rw [height_sq, sq_abs, ← gram_det]
  rw [hh]
  calc
    _ ≤ |o.toBasis.det b| * |b.det a| :=
      le_mul_of_one_le_right (abs_nonneg _) (det_lower b a a.linearIndependent hi)
    _ = |o.toBasis.det a| := by rw [← abs_mul, Basis.det_mul_det]
    _ ≤ ∏ i, ‖a i‖ := det_upper o a
    _ = ∏ i, ‖v i‖ := by
      simp only [a, Basis.reindex_apply, Basis.mk_apply]
      exact Equiv.prod_comp e.symm (fun i ↦ ‖v i‖)

/-! ### Logarithmic successive minima

Shrink the target plane by `exp (-t)`. Write `a i` for minus the log of the i-th
minimum. Their sum tracks the negative log determinant up to a bounded error.
-/

private def shrink (X : Submodule ℝ ℝᵈ) (t : ℝ) : ℝᵈ →ₗ[ℝ] ℝᵈ :=
  (Xᗮ.orthogonalScaling (exp (-t))).toLinearMap

private lemma shrink_apply (X : Submodule ℝ ℝᵈ) (t : ℝ) (v : ℝᵈ) :
    shrink X t v = exp (-t) • X.starProjection v + Xᗮ.starProjection v := by
  rw [shrink, ContinuousLinearMap.coe_coe, Submodule.orthogonalScaling_apply,
    Submodule.starProjection_orthogonal_val, _root_.sub_sub_cancel, add_comm]

private lemma shrink_det (X : Submodule ℝ ℝᵈ) (t : ℝ) :
    LinearMap.det (shrink X t) = exp (-(finrank ℝ X * t)) := by
  let e := X.prodEquivOfIsCompl Xᗮ X.isCompl_orthogonal
  let f : X →ₗ[ℝ] X := exp (-t) • LinearMap.id
  have he : shrink X t = e.toLinearMap ∘ₗ (f.prodMap LinearMap.id) ∘ₗ e.symm.toLinearMap := by
    apply LinearMap.ext
    intro v
    obtain ⟨⟨x, y⟩, rfl⟩ := e.surjective v
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    change shrink X t ((x : ℝᵈ) + y) = exp (-t) • (x : ℝᵈ) + (y : ℝᵈ)
    have hp : X.starProjection y = 0 :=
      Submodule.eq_starProjection_of_mem_orthogonal X.zero_mem (by simp)
    rw [shrink_apply, Submodule.starProjection_orthogonal_val, map_add,
      Submodule.starProjection_eq_self_iff.mpr x.property, hp, add_zero, add_sub_cancel_left]
  rw [he, LinearMap.det_conj, LinearMap.det_prodMap, LinearMap.det_id, mul_one,
    LinearMap.det_smul, LinearMap.det_id, mul_one, ← Real.exp_nat_mul, mul_neg]

private lemma shrink_le (X : Submodule ℝ ℝᵈ) {t : ℝ} (ht : 0 ≤ t) (v : ℝᵈ) :
    ‖shrink X t v‖ ≤ ‖v‖ := by
  simpa only [shrink, ContinuousLinearMap.coe_coe, Submodule.orthogonalScaling_one] using
    Xᗮ.norm_orthogonalScaling_mono (exp_pos (-t)).le (exp_le_one_iff.mpr (neg_nonpos.mpr ht)) v

private lemma shrink_bounds (X : Submodule ℝ ℝᵈ) {t : ℝ} (ht : 0 ≤ t) (v : ℝᵈ) :
    ‖Xᗮ.starProjection v‖ ≤ ‖shrink X t v‖ ∧ ‖v‖ ≤ exp t * ‖shrink X t v‖ := by
  constructor
  · simpa only [shrink, ContinuousLinearMap.coe_coe, Submodule.starProjection_orthogonalScaling]
      using Xᗮ.norm_starProjection_apply_le (Xᗮ.orthogonalScaling (exp (-t)) v)
  · have h := Xᗮ.mul_norm_le_norm_orthogonalScaling (exp_pos (-t)).le
      (exp_le_one_iff.mpr (neg_nonpos.mpr ht)) v
    apply le_of_mul_le_mul_left _ (exp_pos (-t))
    rw [← mul_assoc, ← exp_add, neg_add_cancel, exp_zero, one_mul]
    exact h

private structure Profile (T : ℝᵈ →ₗ[ℝ] ℝᵈ) (D : ℝ) where
  v : Fin d → ℝᵈ
  a : Fin d → ℝ
  li : LinearIndependent ℝ v
  integral : ∀ i, v i ∈ ℤᵈ
  ordered : Antitone a
  size : ∀ i, ‖T (v i)‖ = exp (-a i)
  lower : D - (d : ℝ) * log d ≤ ∑ i, a i
  upper : ∑ i, a i ≤ D
  test : ∀ (i : Fin d) (w : Fin d → ℝᵈ), LinearIndependent ℝ w → (∀ j, w j ∈ ℤᵈ) →
    ∀ B : ℝ, (∀ j ≤ i, ‖T (w j)‖ ≤ exp (-B)) → B ≤ a i

private lemma profile_exists (hd : 0 < d) (T : ℝᵈ →ₗ[ℝ] ℝᵈ) (D : ℝ)
    (ht : LinearMap.det T = exp (-D)) : Nonempty (Profile T D) := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  have hinj := (LinearMap.isUnit_iff_ker_eq_bot T).mp
    ((LinearMap.isUnit_iff_isUnit_det T).mpr (by rw [ht]; exact (exp_pos _).ne'.isUnit))
  obtain ⟨v, hli, hz, hm, hp, htest⟩ := frame b.toBasis T (ht ▸ (exp_pos _).ne')
  let a (i : Fin d) := -log ‖T (v i)‖
  have hpos (i) : 0 < ‖T (v i)‖ := norm_pos_iff.mpr ((hli.map' T hinj).ne_zero i)
  have hs (i) : ‖T (v i)‖ = exp (-a i) := by rw [show -a i = _ from neg_neg _, exp_log (hpos i)]
  have hprod : (∏ i, ‖T (v i)‖) = exp (-(∑ i, a i)) := by
    rw [← Finset.sum_neg_distrib, exp_sum]
    exact Finset.prod_congr rfl fun i _ ↦ hs i
  refine ⟨⟨v, a, hli, hz, fun i j hij ↦ neg_le_neg (Real.log_le_log (hpos i) (hm hij)),
    hs, ?_, ?_, ?_⟩⟩
  · rw [hprod, gram_det b, Basis.det_comp, Basis.det_self, mul_one, ht] at hp
    have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have he : (d : ℝ) ^ d = exp ((d : ℝ) * log d) := by
      rw [exp_nat_mul, exp_log (by positivity)]
    rw [he, sq, sq, ← exp_add, ← exp_add, ← exp_add, exp_le_exp] at hp
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (log_nonneg hd')]
  · have h := det_upper b (T ∘ v)
    rw [Basis.det_comp, ht, abs_mul, abs_of_pos (exp_pos _)] at h
    have e := (le_mul_of_one_le_right (exp_pos (-D)).le (det_lower b.toBasis v hli hz)).trans h
    simp only [Function.comp_apply, hprod, exp_le_exp, neg_le_neg_iff] at e
    exact e
  · intro i w hw hwz B hb
    have e := htest i w hw hwz _ hb
    rwa [hs, exp_le_exp, neg_le_neg_iff] at e

private def profile (hd : 0 < d) (T : ℝᵈ →ₗ[ℝ] ℝᵈ) (D : ℝ)
    (ht : LinearMap.det T = exp (-D)) : Profile T D :=
  Classical.choice (profile_exists hd T D ht)

private def atTime (hd : 0 < d) (X : Submodule ℝ ℝᵈ) (t : ℝ) :=
  profile hd (shrink X t) (finrank ℝ X * t) (shrink_det X t)

private lemma int_norm {v : ℝᵈ} (hz : v ∈ ℤᵈ) (hne : v ≠ 0) : 1 ≤ ‖v‖ := by
  by_contra! h
  apply hne
  ext i
  change v i = 0
  by_contra e
  have hi := (Basis.mem_span_iff_repr_mem ℤ (EuclideanSpace.basisFun (Fin d) ℝ).toBasis v).mp hz i
  rw [OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr] at hi
  exact (not_le.mpr h) ((integer_bound e hi).trans (PiLp.norm_apply_le v i))

private lemma score_bounds (hd : 0 < d) (X : Submodule ℝ ℝᵈ) {t : ℝ} (ht : 0 ≤ t)
    (i : Fin d) : 0 ≤ (atTime hd X t).a i ∧ (atTime hd X t).a i ≤ t := by
  let p := atTime hd X t
  constructor
  · let b := EuclideanSpace.basisFun (Fin d) ℝ
    refine p.test i b b.toBasis.linearIndependent
      (fun j ↦ Submodule.subset_span (Set.mem_range_self j)) 0 (fun j _ ↦ ?_)
    simpa [b.orthonormal.1 j] using shrink_le X ht (b j)
  · have e := (int_norm (p.integral i) (p.li.ne_zero i)).trans (shrink_bounds X ht (p.v i)).2
    rw [p.size, ← exp_add, one_le_exp_iff] at e
    exact sub_nonneg.mp (by simpa only [sub_eq_add_neg] using e)

/-! ### Selecting well separated projections

Keep a vector just when its projection escapes the span of the projections kept
so far by more than `exp (t - h)` times its deformed length. The estimate on the
whole selected span, not just the generators, controls the largest angle.
-/

private def hull (v : Fin d → ℝᵈ) (s : Finset (Fin d)) := Submodule.span ℝ (v '' ↑s)

private lemma hull_mono {s r : Finset (Fin d)} (v : Fin d → ℝᵈ) (h : s ⊆ r) :
    hull v s ≤ hull v r := Submodule.span_mono (Set.image_mono h)

private lemma hull_mem {s : Finset (Fin d)} (v : Fin d → ℝᵈ) {i : Fin d} (hi : i ∈ s) :
    v i ∈ hull v s := Submodule.subset_span ⟨i, hi, rfl⟩

private lemma hull_rank (v : Fin d → ℝᵈ) (s : Finset (Fin d)) :
    finrank ℝ (hull v s) ≤ s.card := by
  rw [hull, Set.image_eq_range]
  simpa [Set.finrank] using finrank_range_le_card (R := ℝ) (fun i : s ↦ v i)

private lemma add_separated (X : Submodule ℝ ℝᵈ) (v : Fin d → ℝᵈ) (s : Finset (Fin d))
    (i : Fin d) {t h : ℝ} (ht : 0 ≤ t) (hi : i ∉ s)
    (hsep : exp (t - h) * ‖shrink X t (v i)‖ ≤
      ‖(hull (X.starProjection ∘ v) s)ᗮ.starProjection (X.starProjection (v i))‖)
    (hs : ∀ w ∈ hull v s, ‖Xᗮ.starProjection w‖ ≤
      ((1 + exp h) ^ s.card - 1) * exp (-t) * ‖X.starProjection w‖) :
    ∀ w ∈ hull v (insert i s), ‖Xᗮ.starProjection w‖ ≤
      ((1 + exp h) ^ (insert i s).card - 1) * exp (-t) * ‖X.starProjection w‖ := by
  intro w hw
  rw [hull, Finset.coe_insert, Set.image_insert_eq, Submodule.span_insert,
    Submodule.mem_sup] at hw
  obtain ⟨u, hu, y, hy, rfl⟩ := hw
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
  let S := hull (X.starProjection ∘ v) s
  let N := ‖X.starProjection (c • v i + y)‖
  have hy' : X.starProjection y ∈ S := by
    change X.starProjection.toLinearMap y ∈ _
    have e : X.starProjection.toLinearMap y ∈ Submodule.map X.starProjection.toLinearMap
        (hull v s) := Submodule.mem_map_of_mem hy
    rw [hull, Submodule.map_span, Set.image_image] at e
    exact e
  have hc : ‖c‖ * ‖shrink X t (v i)‖ ≤ exp h * exp (-t) * N := by
    have e : ‖c‖ * ‖Sᗮ.starProjection (X.starProjection (v i))‖ ≤ N := by
      have he := residual_le S (c • X.starProjection (v i)) (S.neg_mem hy')
      rw [map_smul, norm_smul, sub_neg_eq_add] at he
      simpa only [N, map_add, map_smul] using he
    have he := (mul_le_mul_of_nonneg_left hsep (norm_nonneg c)).trans e
    apply le_of_mul_le_mul_left _ (exp_pos (t - h))
    rw [← mul_assoc, ← mul_assoc, ← exp_add, ← exp_add,
      show t - h + (h + -t) = 0 by ring, exp_zero, one_mul]
    linarith only [he]
  obtain ⟨hb, ha⟩ := shrink_bounds X ht (v i)
  have hyN : ‖X.starProjection y‖ ≤ (1 + exp h) * N := by
    have h1 := (X.norm_starProjection_apply_le (v i)).trans ha
    have e := mul_le_mul_of_nonneg_left h1 (norm_nonneg c)
    have e' := mul_le_mul_of_nonneg_left hc (exp_pos t).le
    rw [← mul_assoc, ← mul_assoc, ← exp_add, ← exp_add,
      show t + (h + -t) = h by ring] at e'
    have hn := norm_le_norm_sub_add (X.starProjection y) (-c • X.starProjection (v i))
    rw [neg_smul, sub_neg_eq_add, add_comm (X.starProjection y), norm_neg, norm_smul,
      ← map_smul, ← map_add] at hn
    change ‖X.starProjection y‖ ≤ N + _ at hn
    linarith only [e, e', hn]
  have hA : 0 ≤ ((1 + exp h) ^ s.card - 1) * exp (-t) :=
    mul_nonneg (sub_nonneg.mpr (one_le_pow₀ (by linarith [exp_pos h]))) (exp_pos _).le
  have hyb := (hs y hy).trans (mul_le_mul_of_nonneg_left hyN hA)
  rw [Finset.card_insert_of_notMem hi, pow_succ, map_add, map_smul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul]
  change _ ≤ _ * N
  have hc' := (mul_le_mul_of_nonneg_left hb (norm_nonneg c)).trans hc
  linarith only [hc', hyb]

private def initial (s : Finset (Fin d)) (n : ℕ) := s.filter fun i ↦ i.val < n

private lemma select_projections (X : Submodule ℝ ℝᵈ) (v : Fin d → ℝᵈ) {t : ℝ}
    (ht : 0 ≤ t) (h : ℝ) (I : Finset (Fin d)) :
    ∃ s ⊆ I, s.card ≤ finrank ℝ (hull (X.starProjection ∘ v) s) ∧
      (∀ n : ℕ, ∀ i ∈ initial I n,
        ‖(hull (X.starProjection ∘ v) (initial s n))ᗮ.starProjection (X.starProjection (v i))‖ ≤
          exp (t - h) * ‖shrink X t (v i)‖) ∧
      ∀ w ∈ hull v s, ‖Xᗮ.starProjection w‖ ≤
        ((1 + exp h) ^ s.card - 1) * exp (-t) * ‖X.starProjection w‖ := by
  let u := X.starProjection ∘ v
  induction I using Finset.induction_on_max with
  | empty => exact ⟨∅, by simp [initial, hull]⟩
  | insert i I hi ih =>
    obtain ⟨s, hs, hr, he, hb⟩ := ih
    have he' (s' : Finset (Fin d)) (hss : s ⊆ s') (n : ℕ) (j : Fin d) (hj : j ∈ initial I n) :
        ‖(hull u (initial s' n))ᗮ.starProjection (u j)‖ ≤ exp (t - h) * ‖shrink X t (v j)‖ := by
      have hm := hull_mono u (Finset.filter_subset_filter (fun i ↦ i.val < n) hss)
      refine (residual_le _ _ (hm ((hull u (initial s n)).starProjection_apply_mem (u j)))).trans ?_
      rw [← Submodule.starProjection_orthogonal_val]
      exact he n j hj
    by_cases e : ‖(hull u s)ᗮ.starProjection (u i)‖ ≤ exp (t - h) * ‖shrink X t (v i)‖
    · refine ⟨s, hs.trans (Finset.subset_insert _ _), hr, ?_, hb⟩
      intro n j hj
      obtain ⟨hj, hn⟩ := Finset.mem_filter.mp hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · have hs' : initial s n = s := Finset.filter_true_of_mem fun j hj ↦
          lt_trans (hi j (hs hj)) hn
        rw [hs']
        exact e
      · exact he n j (Finset.mem_filter.mpr ⟨hj, hn⟩)
    have hn : i ∉ s := fun h' ↦ (lt_irrefl _) (hi i (hs h'))
    refine ⟨insert i s, Finset.insert_subset_insert i hs, ?_, ?_,
      add_separated X v s i ht hn (le_of_not_ge e) hb⟩
    · have hl : hull u s < hull u (insert i s) := by
        refine lt_of_le_not_ge (hull_mono u (Finset.subset_insert _ _)) fun hle ↦ e ?_
        have hmem := hle (hull_mem u (Finset.mem_insert_self i s))
        rw [Submodule.starProjection_orthogonal_val, Submodule.starProjection_eq_self_iff.mpr hmem,
          sub_self, norm_zero]
        positivity
      rw [Finset.card_insert_of_notMem hn]
      exact Nat.succ_le_of_lt (hr.trans_lt (Submodule.finrank_lt_finrank_of_lt hl))
    · intro n j hj
      obtain ⟨hj, hnj⟩ := Finset.mem_filter.mp hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · have hmem := hull_mem u (s := initial (insert j s) n)
          (Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, hnj⟩)
        change ‖(hull u _)ᗮ.starProjection (u j)‖ ≤ _
        rw [Submodule.starProjection_orthogonal_val, Submodule.starProjection_eq_self_iff.mpr hmem,
          sub_self, norm_zero]
        positivity
      · exact he' _ (Finset.subset_insert _ _) n j (Finset.mem_filter.mpr ⟨hj, hnj⟩)

-- On a good prefix the extra contraction costs only a factor of three.
private lemma hybrid_norm (X S : Submodule ℝ ℝᵈ) {t h : ℝ} (ht : 0 ≤ t) (hh : 0 ≤ h)
    (v : ℝᵈ) (he : ‖Sᗮ.starProjection (X.starProjection v)‖ ≤
      exp (t - h) * ‖shrink X t v‖) :
    ‖shrink S h (shrink X (t - h) v)‖ ≤ 3 * ‖shrink X t v‖ := by
  obtain ⟨hb, ha⟩ := shrink_bounds X ht v
  have e : ‖shrink S h (X.starProjection v)‖ ≤ 2 * exp (t - h) * ‖shrink X t v‖ := by
    have h1 := (S.norm_starProjection_apply_le (X.starProjection v)).trans
      ((X.norm_starProjection_apply_le v).trans ha)
    rw [shrink_apply]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (exp_pos _)]
    have h2 := mul_le_mul_of_nonneg_left h1 (exp_pos (-h)).le
    rw [← mul_assoc, ← exp_add, neg_add_eq_sub] at h2
    linarith only [h2, he]
  rw [shrink_apply X (t - h), map_add, map_smul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (exp_pos _)]
  have e' := mul_le_mul_of_nonneg_left e (exp_pos (-(t - h))).le
  rw [exp_neg] at e'
  have e'' : (exp (t - h))⁻¹ * (2 * exp (t - h) * ‖shrink X t v‖) =
      2 * ‖shrink X t v‖ := by field_simp
  rw [e''] at e'
  rw [exp_neg]
  linarith only [e', (shrink_le S hh (Xᗮ.starProjection v)).trans hb]

private def err (d : ℕ) : ℝ := d * log d + d * log 3

-- Compare with a third profile in the full ambient dimension. On the tail it is
-- enough that shrinking S cannot increase any of the old lengths.
private lemma prefix_bound (hd : 0 < d) (X : Submodule ℝ ℝᵈ) {t h : ℝ}
    (ht : 0 ≤ t) (hh : 0 ≤ h) (s : Finset (Fin d)) (n : ℕ)
    (he : ∀ i ∈ initial Finset.univ n,
      ‖(hull (X.starProjection ∘ (atTime hd X t).v) (initial s n))ᗮ.starProjection
        (X.starProjection ((atTime hd X t).v i))‖ ≤
      exp (t - h) * ‖shrink X t ((atTime hd X t).v i)‖) :
    ∑ i ∈ initial Finset.univ n, ((atTime hd X t).a i - (atTime hd X (t - h)).a i) ≤
      (initial s n).card * h + err d := by
  let p := atTime hd X t
  let b := atTime hd X (t - h)
  let S := hull (X.starProjection ∘ p.v) (initial s n)
  let T := (shrink S h).comp (shrink X (t - h))
  have ht' : LinearMap.det T = exp (-(finrank ℝ S * h + finrank ℝ X * (t - h))) := by
    rw [LinearMap.det_comp, shrink_det, shrink_det, ← exp_add, neg_add]
  let q := profile hd T _ ht'
  have htail (i) : b.a i ≤ q.a i := by
    refine q.test i b.v b.li b.integral _ fun j hj ↦ ?_
    refine (shrink_le S hh (shrink X (t - h) (b.v j))).trans ?_
    rw [b.size, exp_le_exp, neg_le_neg_iff]
    exact b.ordered hj
  let I := initial (Finset.univ : Finset (Fin d)) n
  have hfirst (i) (hi : i ∈ I) : p.a i - log 3 ≤ q.a i := by
    refine q.test i p.v p.li p.integral _ fun j hj ↦ ?_
    have hj' : j ∈ I := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, lt_of_le_of_lt hj (Finset.mem_filter.mp hi).2⟩
    refine (hybrid_norm X S ht hh (p.v j) (he j hj')).trans ?_
    rw [p.size, neg_sub, sub_eq_add_neg, exp_add, exp_log (by norm_num : (0 : ℝ) < 3)]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg (p.ordered hj))) (by norm_num)
  calc
    _ ≤ ∑ i ∈ I, (q.a i - b.a i + log 3) := Finset.sum_le_sum fun i hi ↦ by
      change p.a i - b.a i ≤ _
      linarith only [hfirst i hi]
    _ ≤ ∑ i, (q.a i - b.a i + log 3) := by
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ ↦
        add_nonneg (sub_nonneg.mpr (htail i)) (Real.log_nonneg (by norm_num))
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, err]
      have hr : (finrank ℝ S : ℝ) ≤ (initial s n).card := by exact_mod_cast hull_rank _ _
      linarith only [q.upper, b.lower, mul_le_mul_of_nonneg_right hr hh]

private lemma abel_bound (a z : Fin d → ℝ) {B t : ℝ} (hb : 0 ≤ B) (ht : 0 ≤ t)
    (ha : Antitone a) (ha' : ∀ i, 0 ≤ a i ∧ a i ≤ t)
    (hz : ∀ n, ∑ i ∈ initial Finset.univ n, z i ≤ B) :
    ∑ i, z i * a i ≤ B * t := by
  let f (i : ℕ) := if hi : i < d then z ⟨i, hi⟩ else 0
  let g (i : ℕ) := if hi : i < d then a ⟨i, hi⟩ else 0
  have hfg (n) (hn : n ≤ d) : ∑ i ∈ Finset.range n, f i ≤ B := by
    refine le_trans (le_of_eq ?_) (hz n)
    refine Finset.sum_bij (fun i hi ↦ ⟨i, (Finset.mem_range.mp hi).trans_le hn⟩) ?_ ?_ ?_ ?_
    · exact fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hi⟩
    · exact fun _ _ _ _ e ↦ congrArg Fin.val e
    · exact fun i hi ↦ ⟨i.val, Finset.mem_range.mpr (Finset.mem_filter.mp hi).2, rfl⟩
    · exact fun i hi ↦ dite_eq_left ((Finset.mem_range.mp hi).trans_le hn)
  have hg (i) : 0 ≤ g i ∧ g i ≤ t := by
    unfold g
    split
    · exact ha' _
    · exact ⟨le_rfl, ht⟩
  have hm : AntitoneOn g (Set.Iio d) := by
    intro i hi j hj hij
    simp only [g, dite_eq_left (show i < d from hi), dite_eq_left (show j < d from hj)]
    exact ha hij
  have e := Finset.sum_mul_le_mul_of_sum_range_le hfg (g := g) (fun i ↦ (hg i).1) hm
  rw [← Fin.sum_univ_eq_sum_range] at e
  simpa [f, g] using e.trans (mul_le_mul_of_nonneg_left (hg 0).2 hb)

private lemma selected (hd : 0 < d) (X : Submodule ℝ ℝᵈ) {t h : ℝ} (ht : 0 ≤ t)
    (hh : 0 < h) (hbig : err d + d * log d < h) :
    let p := atTime hd X t
    let b := atTime hd X (t - h)
    ∃ s : Finset (Fin d), s.card = finrank ℝ X ∧
      Near (hull p.v s) X ((1 + exp h) ^ s.card * exp (-t)) ∧
      ∑ i, (p.a i - b.a i) * p.a i ≤ h * ∑ i ∈ s, p.a i + err d * t := by
  intro p b
  obtain ⟨s, -, hr, he, hb⟩ := select_projections X p.v ht h Finset.univ
  have hp (n : ℕ) := prefix_bound hd X ht hh.le s n (he n)
  have heq (r : Finset (Fin d)) : initial r d = r := Finset.filter_true_of_mem fun i _ ↦ i.isLt
  have hcard : s.card = finrank ℝ X := by
    apply le_antisymm
    · refine hr.trans (Submodule.finrank_mono (show hull (X.starProjection ∘ p.v) s ≤ X from ?_))
      rw [hull, Submodule.span_le]
      rintro _ ⟨i, -, rfl⟩
      exact X.starProjection_apply_mem _
    by_contra! hlt
    have hlt' : (s.card : ℝ) + 1 ≤ finrank ℝ X := by exact_mod_cast hlt
    have e := hp d
    rw [heq, heq, Finset.sum_sub_distrib] at e
    change ∑ i, p.a i - ∑ i, b.a i ≤ _ at e
    linarith only [e, p.lower, b.upper, hbig, mul_le_mul_of_nonneg_right hlt' hh.le]
  refine ⟨s, hcard, fun w hw ↦ (hb w hw).trans ?_, ?_⟩
  · refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (sub_le_self _ zero_le_one) (exp_pos _).le) (norm_nonneg _)) ?_
    exact mul_le_mul_of_nonneg_left (X.norm_starProjection_apply_le w) (by positivity)
  let z (i : Fin d) := p.a i - b.a i - if i ∈ s then h else 0
  have hz (n : ℕ) : ∑ i ∈ initial Finset.univ n, z i ≤ err d := by
    have e : initial Finset.univ n ∩ s = initial s n := by ext; simp [initial, and_comm]
    unfold z
    rw [Finset.sum_sub_distrib, Finset.sum_ite_mem, e, Finset.sum_const, nsmul_eq_mul]
    exact sub_le_iff_le_add'.mpr (hp n)
  have hlog := Real.log_nonneg (show (1 : ℝ) ≤ d by exact_mod_cast hd)
  have hB : 0 ≤ err d := add_nonneg (by positivity)
    (mul_nonneg (by positivity) (log_nonneg (by norm_num)))
  have hwt := abel_bound p.a z hB ht p.ordered (score_bounds hd X ht) hz
  simp only [z, sub_mul, ite_mul, zero_mul, Finset.sum_sub_distrib,
    Finset.sum_ite_mem, Finset.univ_inter, ← Finset.mul_sum] at hwt
  simp only [sub_mul, Finset.sum_sub_distrib]
  linarith only [hwt]

/-! ### A time with small total cost

The sum of squares cannot keep dropping relative to its Cauchy lower bound.
Use this at a late time to estimate the weighted sum in `selected` from below.
-/

private lemma slow_drop (F : ℝ → ℝ) (hn : ∀ t ≥ 0, 0 ≤ F t) {h : ℝ} (hh : 0 ≤ h)
    (T : ℝ) (hT : 0 ≤ T) : ∃ t ≥ T, F (t - h) ≤ F t + 1 := by
  by_contra! he
  have H (n : ℕ) : F (T + n * h) + n ≤ F T := by
    induction n with
    | zero => simp
    | succ n ih =>
      push_cast
      have h1 := he (T + (n + 1 : ℝ) * h) (le_add_of_nonneg_right (by positivity))
      rw [show T + (n + 1 : ℝ) * h - h = T + n * h by ring] at h1
      linarith only [ih, h1]
  obtain ⟨n, hn'⟩ := exists_nat_gt (F T)
  linarith [H n, hn (T + n * h) (by positivity)]

private lemma good_time (hd : 0 < d) (X : Submodule ℝ ℝᵈ) {h : ℝ} (hh : 0 < h) (T : ℝ) :
    ∃ t ≥ T, 0 ≤ t ∧ (finrank ℝ X : ℝ) ^ 2 * h * t ≤
      d * (∑ i, ((atTime hd X t).a i - (atTime hd X (t - h)).a i) * (atTime hd X t).a i) + t := by
  let l : ℝ := finrank ℝ X
  let C : ℝ := d * log d
  let a (t : ℝ) := (atTime hd X t).a
  let F (t : ℝ) := d * (∑ i, a t i ^ 2) - (l * t) ^ 2 + 2 * l * t * C
  have hn (t : ℝ) (ht : 0 ≤ t) : 0 ≤ F t := by
    have h1 : (∑ i, a t i) ^ 2 ≤ (d : ℝ) * ∑ i, a t i ^ 2 := by
      simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := a t)
    have h2 : l * t - C ≤ ∑ i, a t i := (atTime hd X t).lower
    have hl : 0 ≤ l := Nat.cast_nonneg _
    unfold F
    linarith only [h1, sq_nonneg ((∑ i, a t i) - l * t),
      mul_le_mul_of_nonneg_left h2 (mul_nonneg hl ht)]
  let L := max (max T 0) ((l * h) ^ 2 + 2 * l * h * C + 1)
  obtain ⟨t, ht, he⟩ := slow_drop F hn hh.le L ((le_max_right _ _).trans (le_max_left _ _))
  obtain ⟨hT, hL⟩ := max_le_iff.mp ht
  obtain ⟨htT, ht0⟩ := max_le_iff.mp hT
  refine ⟨t, htT, ht0, ?_⟩
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i (_ : i ∈ Finset.univ) ↦
    show a t i ^ 2 - a (t - h) i ^ 2 ≤ 2 * ((a t i - a (t - h) i) * a t i) by
      linarith only [sq_nonneg (a t i - a (t - h) i)])
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hs
  unfold F at he
  change l ^ 2 * h * t ≤ d * (∑ i, (a t i - a (t - h) i) * a t i) + t
  linarith only [he, hL, ht0, mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) d)]

private lemma best_subset (a : Fin d → ℝ) (s : Finset (Fin d)) {k : ℕ} (hk : k ≤ s.card) :
    ∃ r ⊆ s, r.card = k ∧ (k : ℝ) * ∑ i ∈ s, a i ≤ (s.card : ℝ) * ∑ i ∈ r, a i := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases he : k = s.card
    · exact ⟨s, Finset.Subset.refl _, he.symm, by rw [he]⟩
    have hs := Finset.card_pos.mp (show 0 < s.card by omega)
    obtain ⟨i, hi, hmin⟩ := s.exists_min_image a hs
    have hc := Finset.card_erase_of_mem hi
    obtain ⟨r, hr, hrk, hsum⟩ := ih _ (Finset.erase_ssubset hi) (by omega)
    refine ⟨r, hr.trans (Finset.erase_subset _ _), hrk, ?_⟩
    have e := Finset.sum_le_sum (s := r) (fun j hj ↦ hmin j (Finset.erase_subset _ _ (hr hj)))
    rw [Finset.sum_const, hrk, nsmul_eq_mul] at e
    have hcast : (s.card : ℝ) = (s.erase i).card + (1 : ℝ) := by exact_mod_cast
      (show s.card = (s.erase i).card + 1 by omega)
    rw [← Finset.sum_erase_add _ _ hi, hcast]
    linarith only [hsum, e]

private lemma from_subset (hd : 0 < d) (X : Submodule ℝ ℝᵈ) {k : ℕ} (hk : 0 < k)
    (hkl : k ≤ finrank ℝ X) {t δ : ℝ} (ht : 0 ≤ t) (hδ : 0 ≤ δ)
    (r : Finset (Fin d)) (hr : r.card = k) (hn : Near (hull (atTime hd X t).v r) X δ) :
    ∃ (V : Submodule ℝ ℝᵈ) (_ : finrank ℝ V = k) (hv : IsRational V),
      distSubspaces V X ≤ 2 * δ ∧ log (height V hv) ≤ k * t - ∑ i ∈ r, (atTime hd X t).a i := by
  let p := atTime hd X t
  let e : Fin k ≃ r := (Fintype.equivFinOfCardEq ((Fintype.card_coe r).trans hr)).symm
  let f (j : Fin k) := (e j).val
  let V := Submodule.span ℝ (Set.range (p.v ∘ f))
  have hl := p.li.comp f (Subtype.val_injective.comp e.injective)
  have hvk : finrank ℝ V = k := by simpa [V] using finrank_span_eq_card hl
  obtain ⟨hv, hH⟩ := plane_height _ hl (fun i ↦ p.integral (f i))
  refine ⟨V, hvk, hv, ?_, ?_⟩
  · apply (dist_bounds (U := V) (V := X) (hvk ▸ hk) (hvk ▸ hkl)).2.2 δ hδ
    have hm : V ≤ hull p.v r := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j, rfl⟩
      exact hull_mem p.v (e j).property
    exact fun w hw ↦ hn w (hm hw)
  · have he : ∑ j, (t - p.a (f j)) = k * t - ∑ i ∈ r, p.a i := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← Finset.sum_finset_coe p.a r]
      exact congrArg (fun x ↦ k * t - x) (Equiv.sum_comp e (fun i ↦ p.a i.val))
    rw [← he, Real.log_le_iff_le_exp (height_pos _ _), exp_sum]
    refine hH.trans (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (fun j _ ↦ ?_))
    rw [sub_eq_add_neg, exp_add, ← p.size]
    exact (shrink_bounds X ht (p.v (f j))).2

private lemma approximation (hd : 0 < d) (X : Submodule ℝ ℝᵈ) {l k : ℕ}
    (hl : finrank ℝ X = l) (hk : 0 < k) (hkl : k ≤ l) {h : ℝ} (hh : 0 < h)
    (hbig : err d + d * log d < h) (T : ℝ) :
    ∃ (t : ℝ) (_ : T ≤ t) (V : Submodule ℝ ℝᵈ) (_ : finrank ℝ V = k) (hv : IsRational V),
      distSubspaces V X ≤ 2 * (1 + exp h) ^ l * exp (-t) ∧
      d * l * h * log (height V hv) ≤
        (k * ((d : ℝ) - l) * l * h + k * (d * err d + 1)) * t := by
  obtain ⟨t, htT, ht, hcost⟩ := good_time hd X hh T
  obtain ⟨s, hs, hn, hw⟩ := selected hd X ht hh hbig
  rw [hl] at hs
  conv_lhs at hcost => rw [hl]
  rw [hs] at hn
  obtain ⟨r, hr, hrk, ha⟩ := best_subset (atTime hd X t).a s (hkl.trans_eq hs.symm)
  rw [hs] at ha
  obtain ⟨V, hvk, hv, he, hb⟩ := from_subset hd X hk (hkl.trans_eq hl.symm) ht
    (by positivity : 0 ≤ (1 + exp h) ^ l * exp (-t)) r hrk
    (fun _ hx ↦ hn _ (hull_mono _ hr hx))
  refine ⟨t, htT, V, hvk, hv, by rwa [mul_assoc], ?_⟩
  have he' := mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg (α := ℝ) d)
  have h1 := mul_le_mul_of_nonneg_left (hcost.trans (add_le_add_left he' t))
    (Nat.cast_nonneg (α := ℝ) k)
  have h2 := mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ (d : ℝ) * h)
  have h3 := mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ (d : ℝ) * l * h)
  linarith only [h1, h2, h3]

private lemma lower_exponent (hd : 0 < d) (X : Submodule ℝ ℝᵈ) {l k : ℕ}
    (hl : finrank ℝ X = l) (hld : l < d) (hk : 0 < k) (hkl : k ≤ l) :
    ENNReal.ofReal ((d : ℝ) / (k * ((d : ℝ) - l))) ≤ diophantineExponent k X := by
  apply le_sInf
  rintro _ ⟨β, ⟨hβ, c, hc, hall⟩, rfl⟩
  apply ENNReal.ofReal_le_ofReal
  have hdl : 0 < (d : ℝ) - l := sub_pos.mpr (by exact_mod_cast hld)
  rw [div_le_iff₀ (by positivity)]
  by_contra! he
  have hl0 := hk.trans_le hkl
  let A := ((d : ℝ) - β * (k * ((d : ℝ) - l))) * l
  let B := β * k * (d * err d + 1)
  have hA : 0 < A := mul_pos (sub_pos.mpr he) (by positivity)
  obtain ⟨h, hh⟩ := exists_gt (max (max 0 (err d + d * log d)) (B / A))
  obtain ⟨hh0, hBA⟩ := max_lt_iff.mp hh
  obtain ⟨h0, hbig⟩ := max_lt_iff.mp hh0
  have hp : 0 < h * A - B := sub_pos.mpr ((div_lt_iff₀ hA).mp hBA)
  let M := 2 * (1 + exp h) ^ l
  let L := (d : ℝ) * l * h
  obtain ⟨T, hT⟩ := exists_gt (L * (log M - log c) / (h * A - B))
  obtain ⟨t, ht, V, hvk, hv, hn, hH⟩ := approximation hd X hl hk hkl h0 hbig T
  have e : c * height V hv ^ (-β) ≤ M * exp (-t) := (hall V hvk hv).trans hn
  rw [Real.rpow_def_of_pos (height_pos _ _), ← exp_log hc, ← exp_log (by positivity : 0 < M),
    ← exp_add, ← exp_add, exp_le_exp] at e
  have h1 := (div_lt_iff₀ hp).mp (hT.trans_le ht)
  have h2 := mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ L)
  unfold A B L at *
  linarith only [h1, h2, mul_le_mul_of_nonneg_left hH hβ.le]

/-! ### A system of real linear forms with an integral product

Perturb the polynomial with roots `4i` by subtracting two. It is Eisenstein,
and the signs at `4i ± 1` still give one root in each of the disjoint intervals.
The product of evaluations of an integral polynomial at these roots is a resultant.
-/

section Forms

open Polynomial

private def poly (d : ℕ) : ℤ[X] := (∏ i : Fin d, (X - C (4 * i.val : ℤ))) - C 2

private lemma poly_properties (hd : 2 ≤ d) :
    (poly d).Monic ∧ (poly d).natDegree = d ∧ Irreducible (poly d) := by
  let p := ∏ i : Fin d, (X - C (4 * i.val : ℤ))
  have hdeg : p.natDegree = d := by
    unfold p
    rw [natDegree_prod_of_monic _ _ (fun i _ ↦ monic_X_sub_C _)]
    simp only [natDegree_X_sub_C, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one]
  have hm : (poly d).Monic := by
    refine (monic_prod_of_monic _ _ (fun i _ ↦ monic_X_sub_C _)).sub_of_left ?_
    have he : (C (2 : ℤ)).degree ≤ 0 := degree_C_le
    apply he.trans_lt
    exact coe_lt_degree.mpr (by change 0 < p.natDegree; omega)
  have he : (poly d).natDegree = d := natDegree_sub_C.trans hdeg
  refine ⟨hm, he, ?_⟩
  let P := Ideal.span {(2 : ℤ)}
  have hprime : P.IsPrime := (Ideal.span_singleton_prime (by norm_num : (2 : ℤ) ≠ 0)).mpr
    Int.prime_two
  apply irreducible_of_eisenstein_criterion hprime _ _ _ _ hm.isPrimitive
  · rw [hm.leadingCoeff, Ideal.mem_span_singleton]
    norm_num
  · intro n hn
    have h2 : (Ideal.Quotient.mk P) 2 = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
    have h4 (i : Fin d) : (Ideal.Quotient.mk P) (4 * i.val : ℤ) = 0 := by
      rw [show (4 : ℤ) = 2 * 2 by norm_num, map_mul, map_mul, h2, zero_mul, zero_mul]
    have hmap : (poly d).map (Ideal.Quotient.mk P) = X ^ d := by
      simp only [poly, Polynomial.map_sub, Polynomial.map_prod, map_X, map_C, h4, h2,
        map_zero, sub_zero, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hnd := coe_lt_degree.mp hn
    rw [he] at hnd
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← coeff_map, hmap, coeff_X_pow, ite_eq_right hnd.ne]
  · exact (coe_lt_degree (n := 0)).mpr ((show 0 < d by omega).trans_eq he.symm)
  · let i : Fin d := ⟨0, by omega⟩
    have h0 : p.eval 0 = 0 := by
      unfold p
      rw [eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [i])
    rw [coeff_zero_eq_eval_zero, poly, eval_sub, eval_C, h0, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton]
    norm_num

private def center (i : Fin d) : ℝ := 4 * i.val

private lemma center_gap {i j : Fin d} (h : i < j) : center i + 4 ≤ center j := by
  have e : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast (show i.val + 1 ≤ j.val from h)
  unfold center
  linarith

private lemma root_interval (hd : 2 ≤ d) (i : Fin d) :
    ∃ x ∈ Set.Icc (center i - 1) (center i + 1),
      ((poly d).map (algebraMap ℤ ℝ)).IsRoot x := by
  let p := (poly d).map (algebraMap ℤ ℝ)
  let a := center i - 1
  let b := center i + 1
  let s := Finset.univ.erase i
  let g (x : ℝ) := ∏ j ∈ s, (x - center j)
  have hg : 0 < g a * g b := by
    unfold g
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_pos
    intro j hj
    unfold a b
    rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hj) with h | h
    · exact mul_pos (by linarith [center_gap h]) (by linarith [center_gap h])
    · exact mul_pos_of_neg_of_neg (by linarith [center_gap h]) (by linarith [center_gap h])
  have hmag (x : ℝ) (hx : x ∈ Set.Icc a b) : 3 ≤ |g x| := by
    obtain ⟨h₁, h₂⟩ := hx
    unfold a at h₁
    unfold b at h₂
    have hs : 1 ≤ s.card := by simp [s]; omega
    unfold g
    rw [Finset.abs_prod]
    calc
      (3 : ℝ) = 3 ^ 1 := by norm_num
      _ ≤ 3 ^ s.card := pow_le_pow_right₀ (by norm_num) hs
      _ = ∏ _j ∈ s, (3 : ℝ) := (Finset.prod_const _).symm
      _ ≤ _ := by
        refine Finset.prod_le_prod₀ (by intros; norm_num) (fun j hj ↦ ?_)
        rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hj) with h | h
        · exact le_trans (by linarith [center_gap h] : 3 ≤ x - center j) (le_abs_self _)
        · exact le_trans (by linarith [center_gap h] : 3 ≤ -(x - center j)) (neg_le_abs _)
  have he (x : ℝ) : p.eval x = (x - center i) * g x - 2 := by
    simp only [p, poly, Polynomial.map_sub, Polynomial.map_prod, map_X, map_C, eval_sub,
      eval_prod, eval_X, eval_C]
    simp only [map_mul, map_ofNat, map_natCast]
    exact congrArg (· - (2 : ℝ)) (Finset.mul_prod_erase Finset.univ
      (fun j ↦ x - center j) (Finset.mem_univ i)).symm
  have ha : p.eval a = -g a - 2 := by rw [he]; dsimp [a]; ring
  have hb : p.eval b = g b - 2 := by rw [he]; dsimp [b]; ring
  have hab : a ≤ b := by unfold a b; linarith
  change 0 ∈ (fun x ↦ p.eval x) '' Set.Icc a b
  rcases mul_pos_iff.mp hg with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · have h3 := hmag b ⟨hab, le_rfl⟩
    rw [abs_of_pos h₂] at h3
    exact intermediate_value_Icc hab p.continuous.continuousOn
      (show 0 ∈ Set.Icc (p.eval a) (p.eval b) from ⟨by linarith, by linarith⟩)
  · have h3 := hmag a ⟨le_rfl, hab⟩
    rw [abs_of_neg h₁] at h3
    exact intermediate_value_Icc' hab p.continuous.continuousOn
      (show 0 ∈ Set.Icc (p.eval b) (p.eval a) from ⟨by linarith, by linarith⟩)

private lemma roots_list (hd : 2 ≤ d) :
    ∃ x : Fin d → ℝ, ((poly d).map (algebraMap ℤ ℝ)).roots = Finset.univ.val.map x := by
  choose x hx he using root_interval hd
  have hi : StrictMono x := fun i j hij ↦ by
    linarith [(hx i).2, (hx j).1, center_gap hij]
  obtain ⟨hm, hdeg, -⟩ := poly_properties hd
  let p := (poly d).map (algebraMap ℤ ℝ)
  have hp : p.natDegree = d := (hm.natDegree_map _).trans hdeg
  refine ⟨x, Eq.symm (Multiset.eq_of_le_of_card_le ?_ ?_)⟩
  · rw [Multiset.le_iff_subset (Multiset.Nodup.map hi.injective Finset.univ.nodup)]
    intro a ha
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.mp ha
    exact (mem_roots (hm.map _).ne_zero).mpr (he i)
  · simpa [hp, p] using (card_roots' p).trans_eq hp

private lemma resultant_bound (hd : 2 ≤ d) (x : Fin d → ℝ)
    (hx : ((poly d).map (algebraMap ℤ ℝ)).roots = Finset.univ.val.map x)
    (q : ℤ[X]) (hq : q ≠ 0) (hdeg : q.natDegree < d) :
    1 ≤ ∏ i, |(q.map (algebraMap ℤ ℝ)).eval (x i)| := by
  obtain ⟨hm, he, hir⟩ := poly_properties hd
  let p := poly d
  let φ := algebraMap ℤ ℚ
  let ψ := algebraMap ℤ ℝ
  have hφ : Function.Injective φ := Int.cast_injective
  have hψ : Function.Injective ψ := Int.cast_injective
  have hcop : IsCoprime (p.map φ) (q.map φ) := by
    have hi : Irreducible (p.map φ) :=
      (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hm.isPrimitive).mp hir
    apply hi.coprime_iff_not_dvd.mpr
    intro h
    have hq' : q.map φ ≠ 0 := fun e ↦ hq (Polynomial.map_injective φ hφ (by simpa using e))
    have hle := natDegree_le_of_dvd h hq'
    rw [natDegree_map_eq_of_injective hφ, natDegree_map_eq_of_injective hφ, he] at hle
    exact hdeg.not_ge hle
  have hne := Polynomial.resultant_ne_zero _ _ hcop
  rw [natDegree_map_eq_of_injective hφ, natDegree_map_eq_of_injective hφ,
    resultant_map_map] at hne
  have hnr : ψ (p.resultant q) ≠ 0 := by
    intro h
    have e := hψ (h.trans (map_zero ψ).symm)
    exact hne (by rw [e, map_zero])
  have hs : (p.map ψ).Splits := by
    rw [splits_iff_card_roots, hx, Multiset.card_map, natDegree_map_eq_of_injective hψ, he]
    simp
  have hr := resultant_eq_prod_eval (p.map ψ) (q.map ψ) q.natDegree
    (natDegree_map_eq_of_injective hψ q).le hs
  rw [natDegree_map_eq_of_injective hψ, resultant_map_map, (hm.map ψ).leadingCoeff,
    one_pow, one_mul, hx, Multiset.map_map] at hr
  rw [← Finset.abs_prod]
  change 1 ≤ |(Finset.univ.val.map ((fun y ↦ (q.map ψ).eval y) ∘ x)).prod|
  rw [← hr]
  exact integer_bound hnr ⟨_, rfl⟩

private lemma forms (hd : 2 ≤ d) :
    ∃ w : Fin d → ℝᵈ, ∀ v ∈ ℤᵈ, v ≠ 0 → 1 ≤ ∏ i, |⟪w i, v⟫| := by
  obtain ⟨x, hx⟩ := roots_list hd
  let w (i : Fin d) : ℝᵈ := WithLp.toLp 2 fun j : Fin d ↦ x i ^ j.val
  refine ⟨w, fun v hv hn ↦ ?_⟩
  have hz := (Basis.mem_span_iff_repr_mem ℤ (EuclideanSpace.basisFun (Fin d) ℝ).toBasis v).mp hv
  simp only [OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr] at hz
  choose z he using hz
  let q := ∑ j : Fin d, C (z j) * X ^ j.val
  have hq : q ≠ 0 := by
    intro h
    apply hn
    ext j
    have hc : q.coeff j.val = z j := by
      unfold q
      rw [finsetSum_coeff, Finset.sum_eq_single j]
      · simp
      · intro i _ hij
        simp only [coeff_C_mul, coeff_X_pow, ite_eq_right (show j.val ≠ i.val from
          fun e ↦ hij (Fin.ext e.symm)), mul_zero]
      · simp
    rw [h, coeff_zero] at hc
    change v j = 0
    rw [← he, ← hc, map_zero]
  have hdeg : q.natDegree < d := by
    refine lt_of_le_of_lt (b := d - 1) (natDegree_sum_le_of_forall_le _ _ ?_) (by omega)
    intro i _
    exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_X_pow]; omega)
  refine (resultant_bound hd x hx q hq hdeg).trans_eq ?_
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp only [q, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow, map_X, map_C,
    eval_finsetSum, eval_mul, eval_pow, eval_X, eval_C, he, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, dotProduct, w]

end Forms

private lemma witness (hd : 2 ≤ d) {l : ℕ} (hl : l < d) :
    ∃ (X : Submodule ℝ ℝᵈ) (_ : finrank ℝ X = l) (M : ℝ), 0 < M ∧
      ∀ v ∈ ℤᵈ, v ≠ 0 → ∀ δ : ℝ, 0 ≤ δ → ‖Xᗮ.starProjection v‖ ≤ δ * ‖v‖ →
        1 ≤ (M * ‖v‖) ^ d * δ ^ (d - l) := by
  obtain ⟨w, hw⟩ := forms hd
  obtain ⟨s, -, hs⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin d)))
    (n := d - l) (by simp)
  let F : ℝᵈ →ₗ[ℝ] (s → ℝ) := LinearMap.pi fun i : s ↦ innerₛₗ ℝ (w i)
  have hdim : l ≤ finrank ℝ (LinearMap.ker F) := by
    have e := F.finrank_range_add_finrank_ker
    have h := (LinearMap.range F).finrank_le
    rw [Module.finrank_pi, Fintype.card_coe, hs] at h
    simp only [finrank_euclideanSpace, Fintype.card_fin] at e
    omega
  obtain ⟨X, hle, hx⟩ :=
    MathlibExt.Analysis.InnerProductSpace.CauchyInterlacing.exists_submodule_le_finrank_eq hdim
  let M := 1 + ∑ i, ‖w i‖
  have hm (i : Fin d) : ‖w i‖ ≤ M :=
    (Finset.single_le_sum (f := fun j ↦ ‖w j‖) (fun _ _ ↦ norm_nonneg _)
      (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)
  have hM : 0 < M := by unfold M; positivity
  refine ⟨X, hx, M, hM, fun v hv hn δ hδ h ↦ (hw v hv hn).trans ?_⟩
  have hb (i : Fin d) (y : ℝᵈ) : |⟪w i, y⟫| ≤ M * ‖y‖ :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hm i) (norm_nonneg _))
  have hb' (i : Fin d) (hi : i ∈ s) : |⟪w i, v⟫| ≤ M * ‖v‖ * δ := by
    have e : ⟪w i, X.starProjection v⟫ = 0 :=
      congrFun (LinearMap.mem_ker.mp (hle (X.starProjection_apply_mem v))) (⟨i, hi⟩ : s)
    have he := (hb i (Xᗮ.starProjection v)).trans (mul_le_mul_of_nonneg_left h hM.le)
    rwa [Submodule.starProjection_orthogonal_val, inner_sub_right, e, sub_zero,
      mul_comm δ, ← mul_assoc] at he
  rw [← Finset.prod_mul_prod_compl s]
  calc
    _ ≤ (∏ _i ∈ s, M * ‖v‖ * δ) * (∏ _i ∈ sᶜ, M * ‖v‖) := by
      refine mul_le_mul (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) hb')
        (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) (fun i _ ↦ hb i v))
        (by positivity) (by positivity)
    _ = _ := by
      rw [Finset.prod_const, Finset.prod_const, mul_pow, mul_right_comm, ← pow_add,
        Finset.card_compl, Fintype.card_fin, hs, Nat.add_sub_of_le (Nat.sub_le d l)]

private lemma sharp_bound {l k : ℕ} (hl : l < d) (hk : 0 < k)
    {M N H δ : ℝ} (hm : 0 < M) (hn : 0 < N) (hh : 0 < H) (hδ : 0 ≤ δ)
    (h1 : (N ^ k) ^ 2 ≤ (k : ℝ) ^ k * H ^ 2)
    (h2 : 1 ≤ (M * N) ^ d * (2 * δ) ^ (d - l)) :
    exp (-(d * (log M + log k / 2) / ((d : ℝ) - l) + log 2)) *
      H ^ (-((d : ℝ) / (k * ((d : ℝ) - l)))) ≤ δ := by
  have hd : 0 < d - l := Nat.sub_pos_of_lt hl
  have hr : 0 < (d : ℝ) - l := sub_pos.mpr (by exact_mod_cast hl)
  have hδ' : 0 < δ := by
    refine hδ.lt_of_ne fun e ↦ ?_
    rw [← e, mul_zero, zero_pow hd.ne', mul_zero] at h2
    exact one_pos.not_ge h2
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have ha := Real.log_le_log (by positivity) h1
  rw [log_pow, log_pow, log_mul (by positivity) (by positivity), log_pow, log_pow] at ha
  push_cast at ha
  have hb := Real.log_nonneg h2
  rw [log_mul (by positivity) (by positivity), log_pow, log_pow, Nat.cast_sub hl.le,
    log_mul hm.ne' hn.ne', log_mul (by norm_num) hδ'.ne'] at hb
  rw [Real.rpow_def_of_pos hh, ← exp_add, ← Real.le_log_iff_exp_le hδ']
  field_simp
  linarith only [mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg (α := ℝ) d),
    mul_le_mul_of_nonneg_left hb hk'.le]

private lemma sharp_exponent (hd : 2 ≤ d) {l k : ℕ} (hl : l < d) (hk : 0 < k) (hkl : k ≤ l) :
    ∃ X : Submodule ℝ ℝᵈ, finrank ℝ X = l ∧
      diophantineExponent k X ≤ ENNReal.ofReal ((d : ℝ) / (k * ((d : ℝ) - l))) := by
  obtain ⟨X, hX, M, hm, hforms⟩ := witness hd hl
  have hr : 0 < (d : ℝ) - l := sub_pos.mpr (by exact_mod_cast hl)
  have hd0 : 0 < d := by omega
  refine ⟨X, hX, sInf_le ⟨_, ⟨by positivity, exp (-(d * (log M + log k / 2) /
    ((d : ℝ) - l) + log 2)), exp_pos _, ?_⟩, rfl⟩⟩
  intro V hvk hv
  have hk' := hk.trans_eq hvk.symm
  obtain ⟨v, hvV, hz, hn, hb⟩ := short_point V hv hk'
  rw [hvk] at hb
  obtain ⟨hδ, hnear, -⟩ := dist_bounds hk' (hvk.le.trans (hkl.trans_eq hX.symm))
  exact sharp_bound hl hk hm (norm_pos_iff.mpr hn) (height_pos V hv) hδ hb
    (hforms v hz hn _ (by positivity) (hnear v hvV))

/--
**Dirichlet's principle in Grassmann varieties.** Let $d$, $l$ and $k$ be natural numbers with
$d \ge 2$, $0 < l < d$ and $1 \le k \le l$, and for a subspace $x$ of $\mathbb{R}^d$ write
$\beta_k(x)$ for the diophantine exponent of $x$ for approximation by $k$-dimensional rational
subspaces. Then every $l$-dimensional subspace $x$ of $\mathbb{R}^d$ satisfies
$\beta_k(x) \ge \frac{d}{k(d - l)}$. Moreover, some $l$-dimensional subspace $x$ of
$\mathbb{R}^d$ satisfies $\beta_k(x) = \frac{d}{k(d - l)}$.

Source: N. de Saxcé, `Rational approximations to linear subspaces`, Annals of Math, 203 (3) 2026. Statement taken from https://github.com/ImperialCollegeLondon/AnnalsChallenge (v1.0.0, e32eb14), AnnalsChallenge/AnnalsOfMathematics/2026-203-3-LinearSubspaces.lean Via leanprover/lean-eval@38361be, problem `annals_linear_subspaces`.
-/
public theorem theorem_1
    (hd : 2 ≤ d) (l : ℕ) (hl0 : 0 < l) (hld : l < d) (k : ℕ) (hk1 : 1 ≤ k) (hkl : k ≤ l) :
    (∀ x : Submodule ℝ ℝᵈ, finrank ℝ x = l → diophantineExponent k x ≥ d / (k * (d - l))) ∧
    (∃ x : Submodule ℝ ℝᵈ, finrank ℝ x = l ∧ diophantineExponent k x = d / (k * (d - l))) := by
  have hr : 0 < (d : ℝ) - l := sub_pos.mpr (by exact_mod_cast hld)
  have he : ENNReal.ofReal ((d : ℝ) / (k * ((d : ℝ) - l))) = d / (k * (d - l)) := by
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast,
      ENNReal.ofReal_natCast]
  rw [← he]
  have hlow := fun (x : Submodule ℝ ℝᵈ) (hx : finrank ℝ x = l) ↦
    lower_exponent (hl0.trans hld) x hx hld hk1 hkl
  obtain ⟨x, hx, hu⟩ := sharp_exponent hd hld hk1 hkl
  exact ⟨hlow, x, hx, hu.antisymm (hlow x hx)⟩

end LinearSubspaces

end

end MathlibExt.NumberTheory.LinearSubspacesWanted
