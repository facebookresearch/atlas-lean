/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.SingularHomology.Integral
public import Mathlib.Algebra.Category.Grp.Colimits
public import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.Topology.Homotopy.HomotopyGroup
import MathlibExt.AlgebraicTopology.SimplicialSet.Realization.BoundaryEmbedding
import MathlibExt.Topology.Homotopy.CubeSimplex
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance

/-!
# Singular simplices of generalized loops

A generalized loop `(I^n, ∂I^n) ⟶ (Y, y)` gives a singular `n`-simplex of `Y` whose proper faces
are constant at `y`, and every such singular simplex arises from a loop. The singular simplices of
homotopic loops have homologous integral singular chains.
-/

public noncomputable section

open CategoryTheory Limits Simplicial Opposite Convexity Topology Topology.Homotopy
open scoped unitInterval

universe u

namespace SSet

open AlgebraicTopology (singularIntegralCoefficients)

/-- The simplicial chains with integral coefficients. -/
abbrev integralChainComplex (X : SSet.{u}) : ChainComplex AddCommGrpCat.{u} ℕ :=
  X.chainComplex singularIntegralCoefficients.{u}

/-- The map of integral simplicial chains induced by a map of simplicial sets. -/
abbrev integralChainComplexMap {X Y : SSet.{u}} (f : X ⟶ Y) :
    X.integralChainComplex ⟶ Y.integralChainComplex :=
  chainComplexMap f singularIntegralCoefficients.{u}

variable {X Y : SSet.{u}} {n : ℕ}

/-- The integral simplicial chain given by a simplex. -/
def simplexChain (x : X _⦋n⦌) : X.integralChainComplex.X n :=
  X.ιChainComplex (R := singularIntegralCoefficients.{u}) x (ULift.up 1)

theorem hom_simplexChain {M : AddCommGrpCat.{u}} (φ : X.integralChainComplex.X n ⟶ M)
    (x : X _⦋n⦌) : φ (simplexChain x) = (X.ιChainComplex x ≫ φ) (ULift.up 1) := by rfl

/-- Evaluation at a fixed element is additive in the homomorphism. -/
private def evalHom {A B : AddCommGrpCat.{u}} (a : A) : (A ⟶ B) →+ B where
  toFun f := f a
  map_zero' := rfl
  map_add' _ _ := rfl

theorem d_simplexChain (x : X _⦋n + 1⦌) :
    X.integralChainComplex.d (n + 1) n (simplexChain x) =
      ∑ i : Fin (n + 2), (-1) ^ i.val • simplexChain (X.δ i x) := by
  refine (congrArg (evalHom (ULift.up 1))
    (X.ιChainComplex_d singularIntegralCoefficients.{u} x)).trans ?_
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => map_zsmul _ _ _

theorem integralChainComplexMap_simplexChain (f : X ⟶ Y) (x : X _⦋n⦌) :
    (integralChainComplexMap f).f n (simplexChain x) = simplexChain (f.app _ x) :=
  ConcreteCategory.congr_hom (X.ι_chainComplexMap_f Y f singularIntegralCoefficients.{u} x)
    (ULift.up 1)

/-- Two simplices with the same restrictions to all proper faces. -/
@[expose] def SameFaces (x x' : X _⦋n⦌) : Prop :=
  ∀ ⦃m : ℕ⦄ (g : ⦋m⦌ ⟶ ⦋n⦌), m < n → X.map g.op x = X.map g.op x'

theorem SameFaces.map (f : X ⟶ Y) {x x' : X _⦋n⦌} (h : SameFaces x x') :
    SameFaces (f.app _ x) (f.app _ x') := fun m g hm => by
  rw [← NatTrans.naturality_apply, ← NatTrans.naturality_apply, h g hm]

/-- The difference of two simplices with the same proper faces is a cycle. -/
theorem SameFaces.d_sub {x x' : X _⦋n⦌} (h : SameFaces x x') (k : ℕ) :
    X.integralChainComplex.d n k (simplexChain x - simplexChain x') = 0 := by
  by_cases hk : k + 1 = n
  · subst hk
    rw [map_sub, d_simplexChain, d_simplexChain, sub_eq_zero]
    exact Finset.sum_congr rfl fun i _ => by
      rw [show X.δ i x = X.δ i x' from h (SimplexCategory.δ i) (Nat.lt_succ_self k)]
  · rw [X.integralChainComplex.shape n k (by simpa using hk)]
    rfl

end SSet

namespace AlgebraicTopology

open SSet

variable {Y : TopCat.{u}} {y : Y} {n : ℕ}

/-- A homeomorphism from the cube to the simplex which identifies the boundaries. -/
private def cubeHomeo (n : ℕ) : (I^ Fin n) ≃ₜ StdSimplex ℝ (Fin (n + 1)) :=
  (Cube.exists_homeomorph_stdSimplex n).choose

/-- The singular simplex of a generalized loop, for a fixed homeomorphism from the cube to the
simplex which identifies the boundaries. -/
def loopSimplex (p : GenLoop (Fin n) Y y) : (TopCat.toSSet.obj Y) _⦋n⦌ :=
  (Y.toSSetObjEquiv _).symm (p.1.comp (cubeHomeo n).symm)

/-- The constant singular simplex. -/
def constSimplex (y : Y) (n : ℕ) : (TopCat.toSSet.obj Y) _⦋n⦌ :=
  (Y.toSSetObjEquiv _).symm (.const _ y)

theorem map_eq_constSimplex (s : (TopCat.toSSet.obj Y) _⦋0⦌) (g : ⦋n⦌ ⟶ ⦋0⦌) :
    (TopCat.toSSet.obj Y).map g.op s = constSimplex (TopCat.toSSetObj₀Equiv s) n := by
  apply (Y.toSSetObjEquiv _).injective
  ext z
  exact congrArg (Y.toSSetObjEquiv _ s) (Subsingleton.elim (StdSimplex.map g z) default)

theorem toSSet_map_constSimplex {Z : TopCat.{u}} (f : Y ⟶ Z) (y : Y) (n : ℕ) :
    (TopCat.toSSet.map f).app _ (constSimplex y n) = constSimplex (f y) n := by rfl

theorem constSimplex_injective {y y' : Y} (h : constSimplex y n = constSimplex y' n) : y = y' :=
  congrArg (fun s => Y.toSSetObjEquiv _ s (StdSimplex.single 0)) h

theorem loopSimplex_const : loopSimplex (GenLoop.const (x := y)) = constSimplex y n := by rfl

theorem loopSimplex_injective : Function.Injective (loopSimplex (Y := Y) (y := y) (n := n)) := by
  intro p q h
  ext u
  have := congrArg (fun s => Y.toSSetObjEquiv _ s (cubeHomeo n u)) h
  change p ((cubeHomeo n).symm (cubeHomeo n u)) = q ((cubeHomeo n).symm (cubeHomeo n u)) at this
  rwa [Homeomorph.symm_apply_apply] at this

/-- The proper faces of the singular simplex of a loop at `y` are constant at `y`. -/
theorem sameFaces_loopSimplex (p : GenLoop (Fin n) Y y) :
    SameFaces (loopSimplex p) (constSimplex y n) := by
  intro m g hm
  apply (Y.toSSetObjEquiv _).injective
  ext z
  change p.1 ((cubeHomeo n).symm (StdSimplex.map g z)) = y
  apply p.2
  rw [(Cube.exists_homeomorph_stdSimplex n).choose_spec]
  change ∃ i, ((cubeHomeo n) ((cubeHomeo n).symm (StdSimplex.map g z))).weights i = 0
  rw [Homeomorph.apply_symm_apply]
  obtain ⟨j, hj⟩ : ∃ j, j ∉ Set.range g := by
    by_contra! hg
    have := Fintype.card_le_of_surjective g hg
    simp only [Fintype.card_fin, SimplexCategory.len_mk] at this
    omega
  exact ⟨j, by rw [StdSimplex.weights_map]; exact Finsupp.mapDomain_of_notMem_range _ _ hj⟩

/-- Every singular simplex whose proper faces are constant at `y` comes from a loop at `y`. -/
theorem exists_loopSimplex_eq (s : (TopCat.toSSet.obj Y) _⦋n⦌)
    (h : SameFaces s (constSimplex y n)) : ∃ p : GenLoop (Fin n) Y y, loopSimplex p = s := by
  let f := Y.toSSetObjEquiv _ s
  refine ⟨⟨f.comp (cubeHomeo n), fun u hu => ?_⟩, ?_⟩
  · obtain ⟨j, hj⟩ := ((Cube.exists_homeomorph_stdSimplex n).choose_spec u).1 hu
    change f (cubeHomeo n u) = y
    replace hj : (cubeHomeo n u).weights j = 0 := hj
    cases n with
    | zero =>
      have : Subsingleton (Fin (0 + 1)) := inferInstanceAs (Subsingleton (Fin 1))
      have := (cubeHomeo 0 u).weights_apply_eq_one j
      exact (zero_ne_one (hj.symm.trans this)).elim
    | succ n =>
      obtain ⟨z, hz⟩ := StdSimplex.exists_map_succAbove_eq hj
      rw [← hz]
      exact congrArg (fun t => Y.toSSetObjEquiv _ t z)
        (h (SimplexCategory.δ j) (Nat.lt_succ_self n))
  · apply (Y.toSSetObjEquiv _).injective
    ext z
    change f (cubeHomeo n ((cubeHomeo n).symm z)) = f z
    rw [Homeomorph.apply_symm_apply]

theorem toSSet_map_loopSimplex {Z : TopCat.{u}} (f : Y ⟶ Z) (p : GenLoop (Fin n) Y y)
    (q : GenLoop (Fin n) Z (f y)) (h : ∀ u, q u = f (p u)) :
    (TopCat.toSSet.map f).app _ (loopSimplex p) = loopSimplex q := by
  apply (Z.toSSetObjEquiv _).injective
  ext z
  exact (h _).symm

/-- **Homotopic loops give homologous singular simplices.** If two generalized loops are homotopic
relative to the boundary of the cube, then the difference of their singular simplices bounds. -/
theorem exists_d_eq_loopSimplex_sub {p q : GenLoop (Fin n) Y y} (h : GenLoop.Homotopic p q) :
    ∃ c, (TopCat.toSSet.obj Y).integralChainComplex.d (n + 1) n c =
      simplexChain (loopSimplex p) - simplexChain (loopSimplex q) := by
  obtain ⟨H⟩ := h
  -- The homotopy as a loop in the space of paths.
  let P := TopCat.of C(I, Y)
  let r : GenLoop (Fin n) P (.const I y) :=
    ⟨(H.toContinuousMap.comp ContinuousMap.prodSwap).curry, fun u hu => ContinuousMap.ext fun t =>
      (H.eq_fst t hu).trans (p.2 u hu)⟩
  let ev (t : I) : P ⟶ Y := TopCat.ofHom ⟨fun γ => γ t, by fun_prop⟩
  let K : TopCat.Homotopy (ev 0) (ev 1) :=
    { toFun := fun a => a.2 a.1
      continuous_toFun := by fun_prop
      map_zero_left := fun _ => rfl
      map_one_left := fun _ => rfl }
  let k := K.singularChainComplexFunctorObjMap singularIntegralCoefficients.{u}
  let z := simplexChain (loopSimplex r) - simplexChain (constSimplex (Y := P) (.const I y) n)
  have hz (j : ℕ) : (TopCat.toSSet.obj P).integralChainComplex.d n j z = 0 :=
    (sameFaces_loopSimplex r).d_sub j
  have hev (t : I) (p' : GenLoop (Fin n) Y y) (hp : ∀ u, p' u = H (t, u)) :
      (integralChainComplexMap (TopCat.toSSet.map (ev t))).f n z =
        simplexChain (loopSimplex p') - simplexChain (constSimplex y n) := by
    rw [map_sub, integralChainComplexMap_simplexChain, integralChainComplexMap_simplexChain,
      toSSet_map_loopSimplex (ev t) r p' hp]
    rfl
  have h₀ := hev 0 p fun u => (H.map_zero_left u).symm
  have h₁ := hev 1 q fun u => (H.map_one_left u).symm
  refine ⟨k.hom n (n + 1) z, ?_⟩
  have hc := ConcreteCategory.congr_hom (k.comm n) z
  let W := (TopCat.toSSet.obj Y).integralChainComplex.X n
  let a : W := dNext n k.hom z
  let b : W := prevD n k.hom z
  have hd : a = 0 := by
    change dNext n k.hom z = 0
    cases n with
    | zero => rw [Homotopy.dNext_zero_chainComplex]; rfl
    | succ n =>
      rw [Homotopy.dNext_succ_chainComplex]
      exact (congrArg (k.hom n (n + 1)) (hz n)).trans (map_zero _)
  have hp : b =
      (TopCat.toSSet.obj Y).integralChainComplex.d (n + 1) n (k.hom n (n + 1) z) := by
    change prevD n k.hom z = _
    rw [Homotopy.prevD_chainComplex]; rfl
  have he : (integralChainComplexMap (TopCat.toSSet.map (ev 0))).f n z =
      a + b + (integralChainComplexMap (TopCat.toSSet.map (ev 1))).f n z := hc
  rw [h₀, h₁, hd, zero_add, hp] at he
  rw [← sub_eq_iff_eq_add.2 he]
  abel

end AlgebraicTopology
