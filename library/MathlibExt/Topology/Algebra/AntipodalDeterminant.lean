/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Topology.Connected.PathConnected
import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.Algebra.Tower
import Mathlib.Tactic

/-! # The determinant obstruction along an antipodal path

Odd-size determinants change sign when a matrix is negated. Apply the intermediate
value theorem on a path; applying it on a semicircle gives a singular member of
every two-parameter real matrix pencil of odd size. The bilinear consequence needs
neither a topology on the parameter vector space nor algebra laws on the product.
-/

public noncomputable section
open Function Set Module
open scoped unitInterval
namespace AntipodalDeterminant

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem zero_between {K : Type*} [TopologicalSpace K] [PreconnectedSpace K]
    {f : K → ℝ} (hf : Continuous f) (x y : K) (h : f y = -f x) : ∃ z, f z = 0 := by
  rcases le_total (f x) 0 with e | e
  · exact intermediate_value_univ x y hf ⟨e, by linarith⟩
  · exact intermediate_value_univ y x hf ⟨by linarith, e⟩

/-- **An odd-size real matrix path from a matrix to its negative meets the singular locus.**
For any continuous path from $A$ to $-A$ there is a time at which the determinant
vanishes. If $A$ is invertible, such a time must be strictly between the endpoints.
The path need not consist of linear combinations of two fixed matrices.

Source: The determinant path argument is suggested in the problem posed as an exercise in
A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's
online edition, §2.B, Exercise 8, p. 177. This path statement is extracted here. -/
theorem crossing (hn : Odd (Fintype.card ι)) {A : Matrix ι ι ℝ} (p : Path A (-A)) :
    ∃ t : I, (p t).det = 0 ∧ (A.det ≠ 0 → 0 < t ∧ t < 1) := by
  have e : (p 1).det = -(p 0).det := by
    rw [p.source, p.target, Matrix.det_neg, hn.neg_one_pow]; ring
  obtain ⟨t, ht⟩ := zero_between p.continuous.matrix_det 0 1 e
  refine ⟨t, ht, fun h ↦ ⟨bot_lt_iff_ne_bot.mpr ?_, lt_top_iff_ne_top.mpr ?_⟩⟩
  · rintro rfl; exact h (p.source ▸ ht)
  · rintro rfl; change (p 1).det = 0 at ht
    rw [e, p.source] at ht; exact h (neg_eq_zero.mp ht)

omit [DecidableEq ι] in
/-- **A path with opposite odd-size real endpoint matrices has a nontrivial kernel somewhere.**
Suppose $F:X\to M_n(\mathbb R)$ is continuous, $n$ is odd, and $F(y)=-F(x)$. On
every path from $x$ to $y$ there is a point where $F$ has a nonzero kernel vector.
Thus an odd map on a sphere with a path joining antipodes cannot take values only
in the invertible matrices. No sphere assumption is needed for the path assertion.

Source: Derived from the determinant argument in the problem posed as an exercise in
A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's
online edition, §2.B, Exercise 8, p. 177. -/
theorem kernel_on_path {X : Type*} [TopologicalSpace X] (F : C(X, Matrix ι ι ℝ))
    (hn : Odd (Fintype.card ι)) {x y : X} (hy : F y = -F x) (p : Path x y) :
    ∃ (t : I) (v : ι → ℝ), v ≠ 0 ∧ (F (p t)).mulVec v = 0 := by
  classical
  let q : Path (F x) (-F x) := (p.map F.continuous).cast rfl hy.symm
  obtain ⟨t, h, _⟩ := crossing hn q
  exact ⟨t, Matrix.exists_mulVec_eq_zero_iff.mpr h⟩

/-- **Every two-parameter real matrix pencil of odd size has a singular unit direction.**
For odd $n$ and any real $n\times n$ matrices $A,B$, some $(s,t)$ with $s^2+t^2=1$
and $t\ge0$ satisfies $\det(sA+tB)=0$. If $A$ is invertible then $t>0$, so the
degeneracy occurs away from both endpoints of the upper semicircle.

Source: Derived by taking a semicircular path in the problem posed as an exercise in
A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's
online edition, §2.B, Exercise 8, p. 177. -/
theorem pencil (hn : Odd (Fintype.card ι)) (A B : Matrix ι ι ℝ) :
    ∃ s t : ℝ, s ^ 2 + t ^ 2 = 1 ∧ 0 ≤ t ∧ (s • A + t • B).det = 0 ∧ (A.det ≠ 0 → 0 < t) := by
  let p : Path A (-A) := {
    toFun u := Real.cos (u.val * Real.pi) • A + Real.sin (u.val * Real.pi) • B
    continuous_toFun := by fun_prop
    source' := by simp
    target' := by simp }
  obtain ⟨u, hu, hi⟩ := crossing hn p
  refine ⟨_, _, Real.cos_sq_add_sin_sq _, Real.sin_nonneg_of_nonneg_of_le_pi
    (mul_nonneg u.property.1 Real.pi_pos.le) ?_, hu, fun h ↦ Real.sin_pos_of_pos_of_lt_pi ?_ ?_⟩
  · nlinarith [u.property.2, Real.pi_pos]
  · exact mul_pos (hi h).1 Real.pi_pos
  · simpa using (mul_lt_mul_of_pos_right (show u.val < 1 from (hi h).2) Real.pi_pos)

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
  [FiniteDimensional ℝ F]

/-- **Each parameter plane contains a singular direction for an odd-dimensional real target.**
Let $b:E\times F\to F$ be real bilinear, with $F$ finite-dimensional of odd dimension.
In the span of *each* independent pair $x,y\in E$ there is a nonzero $sx+ty$ with
$s^2+t^2=1$ for which $b(sx+ty,v)=0$ for some nonzero $v$. Neither continuity of
$b$ nor finite dimension of $E$ needs to be assumed.

Source: Derived from the problem posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §2.B, Exercise 8, p. 177. -/
theorem plane_kernel (b : E →ₗ[ℝ] F →ₗ[ℝ] F) (hn : Odd (finrank ℝ F)) {x y : E}
    (hxy : LinearIndependent ℝ ![x, y]) : ∃ (s t : ℝ) (v : F),
    s ^ 2 + t ^ 2 = 1 ∧ s • x + t • y ≠ 0 ∧ v ≠ 0 ∧ b (s • x + t • y) v = 0 := by
  let e := Module.finBasis ℝ F
  let M := LinearMap.toMatrix e e
  obtain ⟨s, t, hst, _, hdet, _⟩ := pencil (ι := Fin (finrank ℝ F)) (by simpa using hn)
    (M (b x)) (M (b y))
  have hd : (b (s • x + t • y)).det = 0 := by
    rw [← LinearMap.det_toMatrix e]; simpa only [map_add, map_smul] using hdet
  obtain ⟨v, hv, hv0⟩ := (b (s • x + t • y)).ker.ne_bot_iff.mp
    (LinearMap.det_eq_zero_iff_ker_ne_bot.mp hd)
  refine ⟨s, t, v, hst, fun h ↦ ?_, hv0, hv⟩
  have ⟨hs, ht⟩ := LinearIndependent.pair_iff.mp hxy s t h
  simp [hs, ht] at hst

/-- **Nonsingular real bilinear families have parameter rank at most one for odd target dimension.**
If $b:E\times F\to F$ vanishes on no pair of nonzero vectors and $F$ has finite odd
dimension over $\mathbb R$, then $\operatorname{rank}_{\mathbb R} E\le1$.
Cardinal rank is used, so an infinite-dimensional parameter space is excluded as well.

Source: Derived here from the determinant argument in the problem posed as an exercise in
A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's
online edition, §2.B, Exercise 8, p. 177. -/
theorem rank_le_one (b : E →ₗ[ℝ] F →ₗ[ℝ] F) (hn : Odd (finrank ℝ F))
    (hz : ∀ x y, b x y = 0 → x = 0 ∨ y = 0) : Module.rank ℝ E ≤ 1 := by
  by_contra! h
  obtain ⟨x, hx⟩ := (rank_pos_iff_exists_ne_zero (R := ℝ) (M := E)).mp (lt_trans zero_lt_one h)
  obtain ⟨y, hy⟩ := exists_linearIndependent_pair_of_one_lt_rank h hx
  obtain ⟨s, t, v, _, hst, hv, e⟩ := plane_kernel b hn hy
  exact (hz _ _ e).elim hst hv

/-- **Odd-dimensional real division products do not exist above dimension one.**
For every real bilinear multiplication on an odd-dimensional finite-dimensional real
space of dimension greater than one there are nonzero $x,y$ with $xy=0$. This rules
out a division product without assuming commutativity, associativity or a unit.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §2.B, Exercise 8, p. 177. The discussion of Theorem 2B.5 on p. 173 identifies
finite-dimensional division with absence of nonzero zero divisors. -/
theorem zero_divisors (b : F →ₗ[ℝ] F →ₗ[ℝ] F) (hn : Odd (finrank ℝ F)) (hd : 1 < finrank ℝ F) :
    ∃ x y : F, x ≠ 0 ∧ y ≠ 0 ∧ b x y = 0 := by
  by_contra! h
  have e := rank_le_one b hn fun x y e ↦ by
    by_cases hx : x = 0
    · exact Or.inl hx
    by_cases hy : y = 0
    · exact Or.inr hy
    exact False.elim (h x y hx hy e)
  exact (not_lt_of_ge e) (one_lt_rank_of_one_lt_finrank hd)

private def rotations (he : Even (Fintype.card ι)) : ℂ →ₐ[ℝ] Matrix ι ι ℝ := by
  let k := he.choose
  have hk : Fintype.card ι = k + k := he.choose_spec
  let e : (Fin k → ℂ) ≃ₗ[ℝ] (ι → ℝ) := LinearEquiv.ofFinrankEq _ _ (by
    rw [finrank_real_of_complex, finrank_pi, finrank_pi, Fintype.card_fin, hk]; omega)
  exact LinearMap.toMatrixAlgEquiv'.toAlgHom.comp ((e.conjAlgEquiv ℝ).toAlgHom.comp
    (Algebra.lsmul ℝ ℝ (Fin k → ℂ)))

/-- **A nonsingular real two-parameter pencil exists precisely in even matrix size.**
There exist real $n\times n$ matrices $A,B$ with $sA+tB$ invertible at every nonzero
parameter $(s,t)$ if and only if $n$ is even. In even size one may take $A$ to be the
identity and $B$ to act as multiplication by $i$ in complex coordinates. Size zero
is included: the zero-dimensional identity is invertible.

Source: Derived here as a sharpness statement for the odd-dimensional determinant argument
posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §2.B, Exercise 8, p. 177. -/
theorem pencil_exists_iff : (∃ A B : Matrix ι ι ℝ, ∀ s t : ℝ, (s, t) ≠ (0, 0) →
    IsUnit (s • A + t • B)) ↔ Even (Fintype.card ι) := by
  constructor
  · rintro ⟨A, B, h⟩; by_contra! ho
    obtain ⟨s, t, hst, _, hd, _⟩ := pencil ho A B
    have hu := h s t fun e ↦ by
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e; norm_num at hst
    exact (isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hu)) hd
  · intro he; let r := rotations (ι := ι) he
    refine ⟨1, r Complex.I, fun s t h ↦ ?_⟩
    let z : ℂ := ⟨s, t⟩
    have hz : z ≠ 0 := fun e ↦ h (Prod.ext (congrArg Complex.re e) (congrArg Complex.im e))
    have e : z = s • (1 : ℂ) + t • Complex.I := by apply Complex.ext <;> simp [z]
    have hu := (isUnit_iff_ne_zero.mpr hz).map r
    rwa [e, map_add, map_smul, map_smul, map_one] at hu

/-- **An invertible real matrix can be joined to its negative through units exactly in even size.**
Given any invertible $n\times n$ real matrix $A$, there is a path from $A$ to $-A$
consisting only of invertibles if and only if $n$ is even. In even size simultaneous
half-turns in paired real coordinates give such a path. This criterion is for this
specified pair of endpoints and does not require a classification of all components.

Source: The odd-size obstruction is the determinant argument suggested in the problem
posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §2.B, Exercise 8, p. 177. The sharp converse is derived here. -/
theorem joined_units_iff {A : Matrix ι ι ℝ} (hA : IsUnit A) :
    JoinedIn {T : Matrix ι ι ℝ | IsUnit T} A (-A) ↔ Even (Fintype.card ι) := by
  constructor
  · rintro ⟨p, hp⟩; by_contra! ho
    obtain ⟨t, ht, _⟩ := crossing ho p
    exact (isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp (hp t))) ht
  · intro he
    let r := rotations (ι := ι) he
    let z (u : I) : ℂ := Complex.exp ((u.val * Real.pi : ℝ) * Complex.I)
    let p : Path A (-A) := {
      toFun u := r (z u) * A
      continuous_toFun := (r.toLinearMap.continuous_of_finiteDimensional.comp
        (by dsimp [z]; fun_prop)).mul continuous_const
      source' := by simp [z]
      target' := by simp [z, Complex.exp_pi_mul_I] }
    exact ⟨p, fun u ↦ ((isUnit_iff_ne_zero.mpr (Complex.exp_ne_zero _)).map r).mul hA⟩

end AntipodalDeterminant
