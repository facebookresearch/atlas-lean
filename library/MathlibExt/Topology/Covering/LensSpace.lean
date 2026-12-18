/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Topology.Homotopy.Lifting
import MathlibExt.Topology.Homotopy.SphereSimplyConnected

/-!
# Cyclic coverings of weighted lens spaces

The coordinate weights are units modulo the positive covering degree. This makes the diagonal
rotation action free even at the coordinate axes. A loop in a lens space of dimension at least
three is classified by the rotation relating the endpoints of any of its spherical lifts.

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), §1.3,
  Proposition 1.39 and its proof, p. 71, Proposition 1.40, p. 72, and the discussion following
  Example 1.43, p. 75; §2.2, Example 2.43, pp. 144–145. Page numbers here are those of that
  edition.
-/

open Metric Set Function FundamentalGroup

noncomputable section

namespace WeightedLensSpace

variable {m n : ℕ} [NeZero m] (w : Fin n → (ZMod m)ˣ)

/-- **Weighted cyclic rotation of an odd-dimensional sphere.**
Let $m>0$ and let each $w_j$ be a unit modulo $m$. The rotation indexed by $k\in\mathbb Z/m$
multiplies the $j$th coordinate of a unit vector in $\mathbb C^n$ by $e^{2\pi i w_j k/m}$,
where any integer representative of $w_j k$ gives the same factor.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=153),
online edition, §2.2, Example 2.43, p. 144, for $m>1$ and $n\ge1$; the displayed rotation in
the source is the generator $k=1$. -/
@[expose] public def rotate (k : ZMod m) (v : sphere (0 : EuclideanSpace ℂ (Fin n)) 1) :
    sphere (0 : EuclideanSpace ℂ (Fin n)) 1 :=
  ⟨WithLp.toLp 2 (fun j ↦ ZMod.stdAddChar ((w j : ZMod m) * k) * v.val j), by
    apply mem_sphere_zero_iff_norm.mpr
    calc
      _ = ‖v.val‖ := by
        simp only [EuclideanSpace.norm_eq, norm_mul, ZMod.stdAddChar_apply, Circle.norm_coe,
          one_mul]
      _ = 1 := mem_sphere_zero_iff_norm.mp v.2⟩

private abbrev S (n : ℕ) := sphere (0 : EuclideanSpace ℂ (Fin n)) 1

-- This action depends on the weights: do not install a global sphere action instance.
@[instance_reducible] private def action : MulAction (Multiplicative (ZMod m)) (S n) where
  smul k := rotate w k.toAdd
  one_smul v := by
    apply Subtype.ext
    apply PiLp.ext
    intro j
    change ZMod.stdAddChar ((w j : ZMod m) * 0) * v.val j = _
    simp
  mul_smul k l v := by
    apply Subtype.ext
    apply PiLp.ext
    intro j
    change ZMod.stdAddChar ((w j : ZMod m) * (k.toAdd + l.toAdd)) * v.val j =
      ZMod.stdAddChar ((w j : ZMod m) * k.toAdd) * (ZMod.stdAddChar ((w j : ZMod m) * l.toAdd) * _)
    rw [mul_add, AddChar.map_add_eq_mul, mul_assoc]

private lemma continuous_rotate (k : ZMod m) : Continuous (rotate w k) := by
  apply Continuous.subtype_mk
  apply (PiLp.continuous_toLp 2 _).comp
  exact continuous_pi (fun i ↦ continuous_const.mul
    ((PiLp.continuous_apply 2 _ i).comp continuous_subtype_val))

private lemma eq_zero_of_rotate_eq (k : ZMod m) (v : S n) (h : rotate w k v = v) : k = 0 := by
  obtain ⟨i, hi⟩ : ∃ i, v.val i ≠ 0 := by
    by_contra! hh
    exact ne_zero_of_mem_sphere one_ne_zero v (PiLp.ext hh)
  have he := congrArg (fun z : S n ↦ z.val i) h
  change ZMod.stdAddChar ((w i : ZMod m) * k) * v.val i = v.val i at he
  have h1 : ZMod.stdAddChar ((w i : ZMod m) * k) = ZMod.stdAddChar (0 : ZMod m) := by
    rw [AddChar.map_zero_eq_one]
    exact mul_right_cancel₀ hi (he.trans (one_mul _).symm)
  exact (w i).isUnit.mul_right_inj.mp ((ZMod.injective_stdAddChar h1).trans (mul_zero _).symm)

end WeightedLensSpace

/-- **Weighted lens space.** For a positive integer $m$ and weights $w_j$ invertible modulo $m$,
take the unit sphere in $\mathbb C^n$ modulo the cyclic action whose generator multiplies its
$j$th coordinate by $e^{2\pi i w_j/m}$. The orbit space carries the quotient topology.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=153),
online edition, §2.2, Example 2.43, p. 144, for $m>1$ and $n\ge1$. Here the trivial group
and the empty sphere are permitted as well. -/
@[expose] public def WeightedLensSpace {m n : ℕ} [NeZero m] (w : Fin n → (ZMod m)ˣ) : Type :=
  Quot (fun v u : sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦
    ∃ k : ZMod m, WeightedLensSpace.rotate w k u = v)

namespace WeightedLensSpace

variable {m n : ℕ} [NeZero m] (w : Fin n → (ZMod m)ˣ)

public instance : TopologicalSpace (WeightedLensSpace w) := by
  unfold WeightedLensSpace
  infer_instance

/-- **Projection onto a weighted lens space.** This continuous map sends a unit vector in
$\mathbb C^n$ to its orbit under the cyclic rotation of weights $w_j$ modulo $m$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=153),
online edition, §2.2, Example 2.43, p. 144, for $m>1$ and $n\ge1$. -/
public def projection : C(sphere (0 : EuclideanSpace ℂ (Fin n)) 1, WeightedLensSpace w) :=
  ⟨Quot.mk _, continuous_quot_mk⟩

private lemma quotient_cover : letI := action w;
    IsQuotientCoveringMap (projection w) (Multiplicative (ZMod m)) := by
  let := action w
  have : ContinuousConstSMul (Multiplicative (ZMod m)) (S n) :=
    ⟨fun k ↦ continuous_rotate w k.toAdd⟩
  have : IsCancelSMul (Multiplicative (ZMod m)) (S n) :=
    isCancelSMul_iff_eq_one_of_smul_eq.mpr fun k v h ↦
      Multiplicative.toAdd.injective (eq_zero_of_rotate_eq w k.toAdd v h)
  exact isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul
    (G := Multiplicative (ZMod m)) (E := S n)

/-- **Equality in a weighted lens space is equality up to a cyclic rotation.** Two spherical
vectors $v$ and $u$ project to the same lens-space point exactly when a weighted rotation by
some residue $k$ modulo $m$ carries $u$ to $v$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=153),
online edition, §2.2, Example 2.43, p. 144, for the orbit space when $m>1$ and $n≥1$. -/
public theorem projection_eq_iff (v u : sphere (0 : EuclideanSpace ℂ (Fin n)) 1) :
    projection w v = projection w u ↔ ∃ k : ZMod m, rotate w k u = v := by
  let := action w
  exact (quotient_cover w).apply_eq_iff_mem_orbit

/-- **The sphere covers a weighted lens space with one sheet for each residue.**
The projection from the unit sphere in $\mathbb C^n$ to the weighted lens space of modulus $m$
is a covering map, and every point of its target has exactly $m$ preimages.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=153),
online edition, §2.2, Example 2.43, p. 144, for the free cyclic action and its covering
projection when $m>1$ and $n\ge1$. The fibre count is the order of that acting group. -/
public theorem isCoveringMap_and_natCard_fiber : IsCoveringMap (projection w) ∧
    ∀ x : WeightedLensSpace w, Nat.card (projection w ⁻¹' {x}) = m := by
  let := action w
  let hp := quotient_cover w
  refine ⟨hp.isCoveringMap, fun x ↦ ?_⟩
  obtain ⟨v, hv⟩ := hp.surjective x
  rw [Nat.card_congr (hp.fiberEquivGroup ⟨v, hv⟩)]
  exact Nat.card_zmod _

/-- **The cyclic fundamental group of a weighted lens space is read from lifted endpoints.**
Let $n\ge2$, and let $L$ be the quotient of the unit sphere in $\mathbb C^n$ by the weighted
cyclic action of order $m$ with invertible weights. At any point $x$ there is an isomorphism
$\pi_1(L,x)\cong\mathbb Z/m$. It assigns the value $k$ to a loop exactly when its spherical
lift ends at the $k$th weighted rotation of its starting point. This holds for every lift.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=153),
online edition, §2.2, Example 2.43, pp. 144–145, for the weighted cover and the group in
dimension three; §1.3, Proposition 1.40(c), p. 72, for the fundamental group of an orbit
space, and the proof of Proposition 1.39, p. 71, for its description by lifted endpoints. -/
public theorem exists_fundamentalGroup_equiv (hn : 2 ≤ n) (x : WeightedLensSpace w) :
    ∃ F : FundamentalGroup (WeightedLensSpace w) x ≃* Multiplicative (ZMod m),
      ∀ (c : Path x x) (Γ : C(unitInterval, sphere (0 : EuclideanSpace ℂ (Fin n)) 1)),
        projection w ∘ Γ = c → ∀ k : ZMod m,
          (F (fromPath (.mk c))).toAdd = k ↔ Γ 1 = rotate w k (Γ 0) := by
  have : SimplyConnectedSpace (S n) := simplyConnectedSpace_sphere_of_three_le_finrank (by
    rw [← Module.finrank_mul_finrank ℝ ℂ, Complex.finrank_real_complex, finrank_euclideanSpace_fin]
    omega)
  let := action w
  let hp := quotient_cover w
  obtain ⟨v, hv⟩ := hp.surjective x
  let e : projection w ⁻¹' {x} := ⟨v, hv⟩
  let F := (hp.fundamentalGroupEquiv e).trans MulOpposite.opMulEquiv.symm
  refine ⟨F, fun c Γ hl k ↦ ?_⟩
  let b : projection w ⁻¹' {x} := ⟨Γ 0, (congrFun hl 0).trans c.source⟩
  have hb := hp.fundamentalGroupEquiv_eq (e := e) b
  change (((hp.fundamentalGroupEquiv e) _).unop).toAdd = k ↔ _
  rw [hb]
  have he := hp.isCoveringMap.monodromy_eq_apply_one (e := b) hl rfl
  constructor
  · intro h
    have hg := hp.unop_fundamentalGroupToMulOpposite_smul (e := b) (γ := fromPath (.mk c))
    change rotate w (((hp.fundamentalGroupEquiv b) _).unop.toAdd) (Γ 0) = _ at hg
    rw [h] at hg
    exact he.symm.trans hg.symm
  · intro hk
    have h := hp.fundamentalGroupToMulOpposite_apply_mk_eq
      (e := b) (g := Multiplicative.ofAdd k) hl rfl hk
    exact congrArg (fun z : (Multiplicative (ZMod m))ᵐᵒᵖ ↦ z.unop.toAdd) h

end WeightedLensSpace

end
