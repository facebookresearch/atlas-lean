/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Algebra.Projectivization
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.FieldTheory.IsRealClosed.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.FieldTheory.IsRealClosed.Real

/-!
# Fixed lines of projective transformations

An eigenvector gives a fixed projective point, not necessarily a fixed vector. In finite even
real vector dimension, a quarter-turn on pairs of coordinates fixes no line. Every linear
automorphism of a nonzero finite-dimensional complex vector space has an eigenline. Applying
coordinatewise complex conjugation after the quarter-turn instead gives a fixed-point-free
projective involution.

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), §2.C,
  discussion following Theorem 2C.3, p. 180. Page numbers here are those of that edition.
-/

public section

open Function Module
open scoped LinearAlgebra.Projectivization ComplexConjugate

namespace Projectivization

section FixedLines

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- **Fixed projective points are invariant lines.** Let $V$ be a vector space over a field $K$,
let $T:V\to V$ be an injective semilinear map for an endomorphism of $K$, and let $v\ne0$.
The projective transformation induced by $T$ fixes the line through $v$ if and only if
$T(v)=a v$ for some $a\in K$.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.C, following Theorem 2C.3, p. 180, for real and complex linear transformations
and the conjugate-linear example. The semilinear criterion is given here in general. -/
theorem map_mk_isFixedPt_iff {σ : K →+* K} (T : V →ₛₗ[σ] V) (hi : Injective T) (v : V)
    (hv : v ≠ 0) : IsFixedPt (map T hi) (mk K v hv) ↔ ∃ a : K, T v = a • v := by
  rw [IsFixedPt, map_mk, mk_eq_mk_iff']
  exact exists_congr fun _ => eq_comm

theorem exists_fixed_map_iff_eigenvalue (T : Module.End K V) (hi : Injective T) :
    (∃ p, IsFixedPt (map T hi) p) ↔ ∃ a : K, T.HasEigenvalue a := by
  constructor
  · rintro ⟨p, hp⟩
    have he := (map_mk_isFixedPt_iff T hi p.rep p.rep_ne_zero).mp (by simpa using hp)
    obtain ⟨a, ha⟩ := he
    exact ⟨a, Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.mpr ha, p.rep_ne_zero⟩⟩
  · rintro ⟨a, ha⟩
    obtain ⟨v, hv⟩ := ha.exists_hasEigenvector
    exact ⟨mk K v hv.2, (map_mk_isFixedPt_iff T hi v hv.2).mpr ⟨a, hv.apply_eq_smul⟩⟩

/-- **Complex projective linear transformations have fixed points.** Let $V$ be a nonzero
finite-dimensional vector space over an algebraically closed field. Every injective linear
endomorphism of $V$ fixes a point of its projective space.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.C, following Theorem 2C.3, p. 180, for complex projective space. The
algebraically closed field formulation is derived here. -/
theorem exists_fixed_map_of_isAlgClosed [IsAlgClosed K] [FiniteDimensional K V] [Nontrivial V]
    (T : Module.End K V) (hi : Injective T) : ∃ p, IsFixedPt (map T hi) p :=
  (exists_fixed_map_iff_eigenvalue T hi).mpr T.exists_eigenvalue

/-- **Odd real vector dimension forces a fixed projective line.** Let $V$ have finite odd
dimension over a real closed field. Every injective linear endomorphism of $V$ fixes a point
in the projective space of lines in $V$.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.C, following Theorem 2C.3, p. 180, for real vector spaces. The real closed
field formulation is derived here. -/
theorem exists_fixed_map_of_odd_finrank [IsRealClosed K] [FiniteDimensional K V]
    (h : Odd (finrank K V)) (T : Module.End K V) (hi : Injective T) :
    ∃ p, IsFixedPt (map T hi) p := by
  obtain ⟨a, ha⟩ := IsRealClosed.exists_isRoot_of_odd_natDegree
    (f := T.charpoly) (T.charpoly_natDegree.symm ▸ h)
  exact (exists_fixed_map_iff_eigenvalue T hi).mpr
    ⟨a, (T.hasEigenvalue_iff_isRoot_charpoly a).mpr ha⟩

end FixedLines

section Conjugation

variable {K V : Type*} [RCLike K] [AddCommGroup V] [Module K V]

theorem injective_of_square_neg (J : V →ₛₗ[starRingEnd K] V) (h : ∀ v, J (J v) = -v) :
    Injective J := fun x y e => neg_injective ((h x).symm.trans ((congrArg J e).trans (h y)))

theorem involutive_map_of_square_neg (J : V →ₛₗ[starRingEnd K] V) (h : ∀ v, J (J v) = -v) :
    Involutive (map J (injective_of_square_neg J h)) := by
  intro p
  induction p using ind with | h v hv =>
  simp only [map_mk]
  exact (mk_eq_mk_iff' K _ _ _ _).mpr ⟨-1, (neg_one_smul K v).trans (h v).symm⟩

/-- **A conjugate-linear map squaring to minus the identity fixes no projective point.**
Let $V$ be a real or complex vector space and $J:V\to V$ conjugate-linear, with conjugation
understood as the identity over the reals. If $J^2=-\mathrm{id}_V$, then $J$ takes every
line to a different line.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.C, following Theorem 2C.3, p. 180, for the paired-coordinate examples.
The criterion for arbitrary such operators is derived here. -/
theorem map_ne_self_of_square_neg (J : V →ₛₗ[starRingEnd K] V) (hi : Injective J)
    (h : ∀ v, J (J v) = -v) (p : ℙ K V) : map J hi p ≠ p := by
  induction p using ind with | h v hv =>
  intro e
  obtain ⟨a, ha⟩ := (map_mk_isFixedPt_iff J hi v hv).mp e
  have hs : (conj a * a) • v = (-1 : K) • v := calc
    _ = conj a • (a • v) := mul_smul _ _ _
    _ = conj a • J v := by rw [ha]
    _ = J (a • v) := (J.map_smulₛₗ _ _).symm
    _ = J (J v) := congrArg J ha.symm
    _ = _ := (h v).trans (neg_one_smul K v).symm
  have bad := smul_left_injective K hv hs
  rw [RCLike.conj_mul, ← RCLike.ofReal_pow] at bad
  have hr : ‖a‖ ^ 2 = -1 := RCLike.ofReal_injective (K := K) (by simpa using bad)
  linarith [sq_nonneg ‖a‖]

variable [TopologicalSpace V]

/-- **A continuous conjugate-linear square root of minus identity induces an involution.**
Let $V$ be a real or complex vector space equipped with a topology. A continuous conjugate-linear
operator $J:V\to V$ with $J^2=-\mathrm{id}_V$ induces a homeomorphism of the projective space
with its quotient topology, sending the line through $v\ne0$ to the line through $Jv$. This
homeomorphism is its own inverse.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.C, following Theorem 2C.3, p. 180, for the paired-coordinate maps. The
homeomorphism for a general operator satisfying this identity is derived here. -/
@[expose] noncomputable def squareNegHomeomorph (J : V →ₛₗ[starRingEnd K] V) (hc : Continuous J)
    (h : ∀ v, J (J v) = -v) : ℙ K V ≃ₜ ℙ K V :=
  let inj := injective_of_square_neg J h
  let e := (involutive_map_of_square_neg J h).toPerm _
  { e with
    continuous_toFun := continuous_map inj hc
    continuous_invFun := continuous_map inj hc }

theorem squareNegHomeomorph_mk (J : V →ₛₗ[starRingEnd K] V) (hc : Continuous J)
    (h : ∀ v, J (J v) = -v) (v : V) (hv : v ≠ 0) :
    squareNegHomeomorph J hc h (mk K v hv) =
      mk K (J v) (fun e => hv ((injective_of_square_neg J h) (e.trans J.map_zero.symm))) := rfl

theorem squareNegHomeomorph_involutive (J : V →ₛₗ[starRingEnd K] V) (hc : Continuous J)
    (h : ∀ v, J (J v) = -v) : Involutive (squareNegHomeomorph J hc h) :=
  involutive_map_of_square_neg J h

theorem squareNegHomeomorph_ne_self (J : V →ₛₗ[starRingEnd K] V) (hc : Continuous J)
    (h : ∀ v, J (J v) = -v) (p : ℙ K V) : squareNegHomeomorph J hc h p ≠ p :=
  map_ne_self_of_square_neg J (injective_of_square_neg J h) h p

end Conjugation

section PairedCoordinates

variable (K ι : Type*) [RCLike K]

/-- **The conjugate quarter-turn on paired coordinates.** For real or complex scalars $K$
and an index set $I$, the conjugate-linear map on $K^I\times K^I$ sends $(v,w)$ to
$(\overline{w},-\overline{v})$, with conjugation applied coordinatewise.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.C, following Theorem 2C.3, p. 180, for finitely many coordinate pairs. -/
@[expose] def conjQuarterTurn : ((ι → K) × (ι → K)) →ₛₗ[starRingEnd K] ((ι → K) × (ι → K)) where
  toFun v := (fun i => conj (v.2 i), fun i => -conj (v.1 i))
  map_add' v w := by ext i <;> simp [add_comm]
  map_smul' a v := by ext i <;> simp [smul_eq_mul, mul_neg]

@[simp] theorem conjQuarterTurn_square (v : (ι → K) × (ι → K)) :
    conjQuarterTurn K ι (conjQuarterTurn K ι v) = -v := by
  ext i <;> simp [conjQuarterTurn]

theorem continuous_conjQuarterTurn : Continuous (conjQuarterTurn K ι) := by
  apply Continuous.prodMk
  · exact continuous_pi fun i => ((continuous_apply i).comp continuous_snd).star
  · exact continuous_pi fun i => ((continuous_apply i).comp continuous_fst).star.neg

end PairedCoordinates

section EvenDimension

variable {K V : Type*} [RCLike K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

private noncomputable def pairCoords {m : ℕ} (d : finrank K V = m + m) :
    V ≃ₗ[K] (Fin m → K) × (Fin m → K) :=
  LinearEquiv.ofFinrankEq _ _ (by simpa [finrank_prod, finrank_pi] using d)

private noncomputable def transportedTurn {m : ℕ} (e : V ≃ₗ[K] (Fin m → K) × (Fin m → K)) :
    V →ₛₗ[starRingEnd K] V :=
  e.symm.toLinearMap.comp ((conjQuarterTurn K (Fin m)).comp e.toLinearMap)

omit [FiniteDimensional K V] in
private theorem transportedTurn_square {m : ℕ} (e : V ≃ₗ[K] (Fin m → K) × (Fin m → K)) (v : V) :
    transportedTurn e (transportedTurn e v) = -v := by
  change e.symm (conjQuarterTurn K _ (e (e.symm (conjQuarterTurn K _ (e v))))) = _
  rw [e.apply_symm_apply, conjQuarterTurn_square, map_neg, e.symm_apply_apply]

/-- **Odd-dimensional real and complex projective spaces admit fixed-point-free involutions.**
Let $K=\mathbb R$ or $\mathbb C$ and let $V$ be a finite-dimensional Hausdorff topological
vector space over $K$ of even vector dimension. Its projective space of lines admits a
homeomorphism $h$ such that $h^2$ is the identity and $h$ has no fixed point.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.C, following Theorem 2C.3, p. 180, for the paired-coordinate examples on
real and complex projective space. The involution statement is derived from those formulas. -/
theorem exists_free_projective_involution_of_even_finrank [TopologicalSpace V]
    [IsTopologicalAddGroup V] [ContinuousSMul K V] [T2Space V] (d : Even (finrank K V)) :
    ∃ h : ℙ K V ≃ₜ ℙ K V, Involutive h ∧ ∀ p, h p ≠ p := by
  obtain ⟨m, hm⟩ := d
  let e := pairCoords hm
  let J := transportedTurn e
  have hc : Continuous J := e.symm.toLinearMap.continuous_of_finiteDimensional.comp
    ((continuous_conjQuarterTurn K (Fin m)).comp e.toLinearMap.continuous_of_finiteDimensional)
  have hJ := transportedTurn_square e
  exact ⟨squareNegHomeomorph J hc hJ, squareNegHomeomorph_involutive J hc hJ,
    squareNegHomeomorph_ne_self J hc hJ⟩

end EvenDimension

/-- **A real linear automorphism can have no fixed projective line exactly in even dimension.**
Let $V$ be a finite-dimensional real vector space. There exists an invertible real linear
map of $V$ that fixes no line in its projective space if and only if $\dim_{\mathbb R}V$ is even.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.C, following Theorem 2C.3, p. 180, for the odd-dimensional eigenvalue
argument and the even-dimensional block rotation. -/
theorem exists_free_real_linear_iff_even_finrank (V : Type*) [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] : (∃ e : V ≃ₗ[ℝ] V, ∀ p : ℙ ℝ V, map e.toLinearMap e.injective p ≠ p) ↔
      Even (finrank ℝ V) := by
  constructor
  · rintro ⟨e, he⟩
    by_contra hd
    obtain ⟨p, hp⟩ := exists_fixed_map_of_odd_finrank (Nat.not_even_iff_odd.mp hd)
      e.toLinearMap e.injective
    exact he p hp
  · rintro ⟨m, hm⟩
    let e := pairCoords hm
    let J := transportedTurn e
    have hJ := transportedTurn_square e
    let L : V →ₗ[ℝ] V :=
      { J.toAddHom with map_smul' := fun r v => by simp }
    have hi : Injective L := injective_of_square_neg J hJ
    let t := L.linearEquivOfInjective hi rfl
    refine ⟨t, fun p => ?_⟩
    induction p using ind with | h v hv =>
    exact map_ne_self_of_square_neg J (injective_of_square_neg J hJ) hJ (mk ℝ v hv)

end Projectivization
