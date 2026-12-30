/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SingularCohomology.Basic
public import MathlibExt.LinearAlgebra.TensorProduct.FunctionRows
public import Mathlib.Algebra.Module.TransferInstance
import Mathlib.Algebra.Category.Grp.ForgetCorepresentable
import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj

/-!
# The cross product in zeroth singular cohomology of totally disconnected spaces

In degree zero the front and back vertices of a singular zero-simplex are the point
itself. Hence the exterior product of two cocycles evaluates on a point of a product
as the product of the two values on its projections. No finite-support restriction
is imposed on a singular cochain.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's
  online edition, §3.2, Exercise 10, printed p. 229 (integral coefficients and two infinite
  discrete spaces). The exterior product via projection pullbacks is defined on pp. 214–215.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Set TensorProduct
open scoped TensorProduct Simplicial

namespace AlgebraicTopology.ZeroCross

universe u
variable (R X Y : Type u) [CommRing R] [TopologicalSpace X] [TopologicalSpace Y]

abbrev Group := (singularCohomologyFunctor (AddCommGrpCat.of R) 0).obj (op (TopCat.of X))

private abbrev Z := singularIntegralCoefficients.{u}
private abbrev S (X : Type u) [TopologicalSpace X] := TopCat.toSSet.obj (TopCat.of X)
private abbrev K (X : Type u) [TopologicalSpace X] := singularIntegralChainFunctor.obj (TopCat.of X)
private abbrev kerIso := singularCohomologyZeroIsoKernel (AddCommGrpCat.of R) (TopCat.of X)
private abbrev ev := AddCommGrpCat.uliftZMultiplesAddEquiv (AddCommGrpCat.of R)
private abbrev vertex (x : X) : Z ⟶ (K X).X 0 :=
  (S X).ιChainComplex (TopCat.toSSetObj₀Equiv (X := TopCat.of X) |>.symm x)

/- Evaluate the degree-zero cocycle representing a cohomology class on the unit
coefficient at the indicated singular vertex. -/
def atPoint (a : Group R X) (x : X) : R :=
  ev R (vertex X x ≫ ((kerIso R X).hom a).val)

private abbrev L := (singularCochainComplexFunctor (AddCommGrpCat.of R)).obj (op (TopCat.of X))

private lemma rep_eq (a : Group R X) : ((kerIso R X).hom a).val =
    ((L R X).isoHomologyπ₀.inv ≫ (L R X).iCycles 0) a := by
  let K := L R X
  let T := K.sc' 0 0 1
  let e := K.cyclesIsoSc' 0 0 1 (by simp) (by simp)
  let v := K.isoHomologyπ₀.inv a
  have eq := T.abCyclesIso_inv_apply_iCycles (T.abCyclesIso.hom (e.hom v))
  rw [show T.abCyclesIso.inv (T.abCyclesIso.hom (e.hom v)) = e.hom v from
    ConcreteCategory.congr_hom T.abCyclesIso.hom_inv_id _] at eq
  exact eq.symm.trans (ConcreteCategory.congr_hom (K.cyclesIsoSc'_hom_iCycles 0 0 1 _ _) v)

/- Pullback in ordinary singular cohomology evaluates at the image vertex. -/
theorem atPoint_pullback (f : C(X, Y)) (a : Group R Y) (x : X) :
    atPoint R X (((singularCohomologyFunctor (AddCommGrpCat.of R) 0).map (TopCat.ofHom f).op) a) x =
      atPoint R Y a (f x) := by
  let φ := (singularCochainComplexFunctor (AddCommGrpCat.of R)).map (TopCat.ofHom f).op
  have eq : HomologicalComplex.homologyMap φ 0 ≫ (L R X).isoHomologyπ₀.inv ≫ (L R X).iCycles 0 =
      ((L R Y).isoHomologyπ₀.inv ≫ (L R Y).iCycles 0) ≫ φ.f 0 := by
    rw [CochainComplex.isoHomologyπ₀_inv_naturality_assoc, HomologicalComplex.cyclesMap_i,
      Category.assoc]
  unfold atPoint; rw [rep_eq, rep_eq]; apply congrArg (ev R)
  change vertex X x ≫ ((L R X).isoHomologyπ₀.inv ≫ (L R X).iCycles 0)
    (HomologicalComplex.homologyMap φ 0 a) = _
  rw [show ((L R X).isoHomologyπ₀.inv ≫ (L R X).iCycles 0) (HomologicalComplex.homologyMap φ 0 a) =
    φ.f 0 (((L R Y).isoHomologyπ₀.inv ≫ (L R Y).iCycles 0) a) from ConcreteCategory.congr_hom eq a]
  let v : (K Y).X 0 ⟶ AddCommGrpCat.of R := ((L R Y).isoHomologyπ₀.inv ≫ (L R Y).iCycles 0) a
  change vertex X x ≫ (singularIntegralChainFunctor.map (TopCat.ofHom f)).f 0 ≫ v =
    vertex Y (f x) ≫ v
  exact (SSet.ι_chainComplexMap_f_assoc _ _ (TopCat.toSSet.map (TopCat.ofHom f)) Z _ v)

private lemma d_zero [TotallyDisconnectedSpace X] : (K X).d 1 0 = 0 := by
  let e := singularChainComplexFunctorIsoOfTotallyDisconnectedSpace AddCommGrpCat Z (TopCat.of X)
  apply (cancel_mono (e.hom.f 0)).mp
  change (K X).d 1 0 ≫ e.hom.f 0 = _
  rw [← e.hom.comm, zero_comp]
  simp [ChainComplex.alternatingConst, HomologicalComplex.alternatingConst]; rfl

variable [TotallyDisconnectedSpace X] [TotallyDisconnectedSpace Y]

private def assemble (v : X → R) :
    let L := (singularCochainComplexFunctor (AddCommGrpCat.of R)).obj (op (TopCat.of X))
    (L.d 0 1).hom.ker := by
  let a : (K X).X 0 ⟶ AddCommGrpCat.of R := Sigma.desc fun s : (S X) _⦋0⦌ =>
    (ev R).symm (v (TopCat.toSSetObj₀Equiv (X := TopCat.of X) s))
  exact ⟨a, show (K X).d 1 0 ≫ a = 0 by rw [d_zero, zero_comp]⟩

private lemma assemble_apply (v : X → R) (x : X) :
    ev R (vertex X x ≫ (assemble R X v).val) = v x := by
  let legs := fun s : (S X) _⦋0⦌ => (ev R).symm (v (TopCat.toSSetObj₀Equiv (X := TopCat.of X) s))
  have h := Sigma.ι_comp_desc legs ((TopCat.toSSetObj₀Equiv (X := TopCat.of X)).symm x)
  refine (congrArg (ev R) h).trans ?_; simp [legs]

private def values : Group R X ≃+ (X → R) := by
  let e := kerIso R X
  let β : Group R X →+ (X → R) := AddMonoidHom.mk' (atPoint R X) (by
    intro a b; funext x
    change ev R (vertex X x ≫ ((e.hom (a + b)).val)) = _
    rw [map_add]; change ev R (vertex X x ≫ ((e.hom a).val + (e.hom b).val)) = _
    let u : (K X).X 0 ⟶ AddCommGrpCat.of R := (e.hom a).val
    let v : (K X).X 0 ⟶ AddCommGrpCat.of R := (e.hom b).val
    exact (congrArg (ev R) (Preadditive.comp_add _ _ _ (vertex X x) u v)).trans
      ((ev R).map_add _ _))
  refine AddEquiv.ofBijective β ⟨?_, ?_⟩
  · intro a b h; apply e.addCommGroupIsoToAddEquiv.injective; apply Subtype.ext
    apply (S X).chainComplex_hom_ext
    intro s; obtain ⟨x, rfl⟩ := (TopCat.toSSetObj₀Equiv (X := TopCat.of X)).symm.surjective s
    exact (ev R).injective (congrFun h x)
  · intro v; refine ⟨e.inv (assemble R X v), funext fun x => ?_⟩
    change ev R (vertex X x ≫ (e.hom (e.inv _)).val) = _
    rw [show e.hom (e.inv (assemble R X v)) = assemble R X v from
      ConcreteCategory.congr_hom e.inv_hom_id _]; exact assemble_apply R X v x

/- Scalar multiplication on zeroth cohomology, acting on the coefficient at each point. -/
@[instance_reducible] def coefficientModule : Module R (Group R X) := (values R X).module R

/- The usual abelian group of zeroth singular cohomology with coefficient scalar action
on values of its cocycles. Bundling avoids imposing an instance on every homology group. -/
@[expose] def moduleObj : ModuleCat R :=
  let := coefficientModule R X
  ModuleCat.of R (Group R X)

private def coord : moduleObj R X ≃ₗ[R] (X → R) := (values R X).linearEquiv R

/-- **The degree-zero cohomology cross product multiplies the two vertex values.**
For two totally disconnected spaces the cross product is a linear map from the tensor
of their zeroth singular cohomology modules to the zeroth singular cohomology of their
product. A pure tensor takes at a point the product of the two cocycle values on its
projections.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.2, Exercise 10, p. 229, for infinite discrete spaces; the exterior product is described
on pp. 214–215. The totally disconnected version in degree zero is derived here. -/
def cross : (moduleObj R X) ⊗[R] (moduleObj R Y) →ₗ[R] moduleObj R (X × Y) :=
  (coord R (X × Y)).symm.toLinearMap ∘ₗ (LinearEquiv.curry R R X Y).symm.toLinearMap ∘ₗ
    FunctionRows.rows R X Y ∘ₗ (TensorProduct.congr (coord R X) (coord R Y)).toLinearMap

@[simp] theorem cross_tmul_at (a : Group R X) (b : Group R Y) (x : X) (y : Y) :
    atPoint R (X × Y) (cross R X Y (a ⊗ₜ[R] b)) (x, y) = atPoint R X a x * atPoint R Y b y := by
  change coord R (X × Y) ((coord R (X × Y)).symm _) (x, y) = _
  rw [LinearEquiv.apply_symm_apply]; rfl

/-- **An external product on a vertex is the product of the two projection pullbacks.**
For two totally disconnected spaces and a commutative coefficient ring, the value of a pure
cross product at a point is the product of the values there of the two ordinary cohomology
pullbacks along the projections.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.2, pp. 214–215, for the external cup product via the two
projections, specialized here to singular zero-cocycles. -/
theorem cross_tmul_projection_values (a : Group R X) (b : Group R Y) (z : X × Y) :
    atPoint R (X × Y) (cross R X Y (a ⊗ₜ[R] b)) z =
      atPoint R (X × Y) (((singularCohomologyFunctor (AddCommGrpCat.of R) 0).map
        (TopCat.ofHom (ContinuousMap.fst : C(X × Y, X))).op) a) z *
      atPoint R (X × Y) (((singularCohomologyFunctor (AddCommGrpCat.of R) 0).map
        (TopCat.ofHom (ContinuousMap.snd : C(X × Y, Y))).op) b) z :=
  (cross_tmul_at R X Y a b z.1 z.2).trans (congrArg₂ (· * ·)
    (atPoint_pullback R (X × Y) X .fst a z).symm (atPoint_pullback R (X × Y) Y .snd b z).symm)

private lemma cross_range (a : Group R (X × Y)) : a ∈ LinearMap.range (cross R X Y) ↔
    (fun x y => atPoint R (X × Y) a (x, y)) ∈ LinearMap.range (FunctionRows.rows R X Y) := by
  let e := TensorProduct.congr (coord R X) (coord R Y)
  let d := (coord R (X × Y)).trans (LinearEquiv.curry R R X Y)
  change (∃ z, d.symm (FunctionRows.rows R X Y (e z)) = a) ↔ ∃ z, FunctionRows.rows R X Y z = d a
  constructor
  · rintro ⟨z, h⟩; exact ⟨_, d.symm_apply_eq.mp h⟩
  · rintro ⟨z, h⟩; exact ⟨e.symm z, by rw [e.apply_symm_apply]; exact d.symm_apply_eq.mpr h⟩

/-- **Finite row span detects the cross-product image in zeroth cohomology.**
Over a Noetherian coefficient ring, a class on the product of totally disconnected
spaces is in the image of the cohomological cross product exactly if the rows obtained
by evaluating its zero-cocycle span a finitely generated module. Over a field this is
finite-dimensional row span; over the integers it is finite generation as a group.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.2, Exercise 10, p. 229, for failure on infinite discrete spaces. The characterization
of the image for totally disconnected spaces and Noetherian coefficients is derived here. -/
theorem mem_range_iff_span_fg [IsNoetherianRing R] (a : Group R (X × Y)) :
    a ∈ LinearMap.range (cross R X Y) ↔
      (Submodule.span R (range fun x y => atPoint R (X × Y) a (x, y))).FG :=
  (cross_range R X Y a).trans (FunctionRows.mem_range_iff_span_fg ..)

/-- **The zeroth cohomology cross product is surjective exactly with a finite factor.**
For totally disconnected spaces and a nonzero commutative coefficient ring, the cross
product on zeroth singular cohomology is surjective if and only if at least one space
has finitely many points. In particular it is not onto for two infinite discrete spaces,
including with integer coefficients.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.2, Exercise 10, p. 229, for the infinite discrete counterexample. The equivalence for
totally disconnected spaces and a nonzero commutative ring is derived here. -/
theorem surjective_iff [Nontrivial R] :
    Function.Surjective (cross R X Y) ↔ Finite X ∨ Finite Y := by
  let e := TensorProduct.congr (coord R X) (coord R Y)
  let d := (coord R (X × Y)).trans (LinearEquiv.curry R R X Y)
  change Function.Surjective (d.symm ∘ FunctionRows.rows R X Y ∘ e) ↔ _
  rw [EquivLike.comp_surjective _ d.symm, EquivLike.surjective_comp e]
  exact FunctionRows.surjective_iff R X Y

theorem bijective_iff [Nontrivial R] : Function.Bijective (cross R X Y) ↔ Finite X ∨ Finite Y := by
  let e := TensorProduct.congr (coord R X) (coord R Y)
  let d := (coord R (X × Y)).trans (LinearEquiv.curry R R X Y)
  change Function.Bijective (d.symm ∘ FunctionRows.rows R X Y ∘ e) ↔ _
  rw [EquivLike.comp_bijective _ d.symm, EquivLike.bijective_comp e]
  exact FunctionRows.bijective_iff R X Y

/-- **Over the integers or a field the degree-zero cohomology cross product has no kernel.**
For totally disconnected spaces and any principal ideal domain, two tensors of zeroth
singular cohomology classes with the same cross product are equal. The factors may
both be infinite. In that case it is surjectivity, not injectivity, that fails.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.2, Exercise 10, p. 229, for non-isomorphism on infinite discrete spaces. The
injectivity for totally disconnected spaces over principal ideal domains is derived here. -/
theorem injective [IsDomain R] [IsPrincipalIdealRing R] : Function.Injective (cross R X Y) :=
  (coord R (X × Y)).symm.injective.comp ((LinearEquiv.curry R R X Y).symm.injective.comp
    ((FunctionRows.injective R X Y).comp (TensorProduct.congr (coord R X) (coord R Y)).injective))

/- The linear pullback on zeroth cohomology, with its usual coefficient action. -/
def pull (f : C(X, Y)) : moduleObj R Y →ₗ[R] moduleObj R X where
  toFun := ((singularCohomologyFunctor (AddCommGrpCat.of R) 0).map (TopCat.ofHom f).op)
  map_add' := map_add _
  map_smul' r a := by
    apply (coord R X).injective; funext x
    change atPoint R X _ x = coord R X (r • _) x
    refine (atPoint_pullback R X Y f (r • a : moduleObj R Y) x).trans ?_
    change coord R Y (r • a) (f x) = coord R X (r • _) x
    let b : moduleObj R X := ((singularCohomologyFunctor (AddCommGrpCat.of R) 0).map
      (TopCat.ofHom f).op) a
    change coord R Y (r • a) (f x) = coord R X (r • b) x
    rw [(coord R Y).map_smul, (coord R X).map_smul]
    exact congrArg (r * ·) (atPoint_pullback R X Y f a x).symm

@[simp] theorem pull_at (f : C(X, Y)) (a : Group R Y) (x : X) :
    atPoint R X (pull R X Y f a) x = atPoint R Y a (f x) := atPoint_pullback R X Y f a x

/-- **Naturality of the zeroth cohomology cross product on two spaces.**
Let $f:U\to X$ and $g:V\to Y$ be continuous maps of totally disconnected spaces, and use
a commutative coefficient ring. Pullback along $f\times g$ of a zeroth cohomology cross
product agrees, on every tensor, with the cross product of the pullbacks.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.2, pp. 214–215, for the external cup product by projection
pullbacks. The degree-zero identity here is derived from this definition. -/
theorem cross_naturality {U V : Type u} [TopologicalSpace U] [TopologicalSpace V]
    [TotallyDisconnectedSpace U] [TotallyDisconnectedSpace V] (f : C(U, X)) (g : C(V, Y)) :
    (pull R (U × V) (X × Y) (f.prodMap g)).comp (cross R X Y) =
      (cross R U V).comp (TensorProduct.map (pull R U X f) (pull R V Y g)) := by
  apply TensorProduct.ext'; intro a b; apply (coord R (U × V)).injective; funext ⟨x, y⟩
  change atPoint R _ (pull R _ _ _ (cross R X Y (a ⊗ₜ[R] b))) (x, y) =
    atPoint R _ (cross R U V ((pull R U X f a) ⊗ₜ[R] (pull R V Y g b))) (x, y)
  refine (pull_at R (U × V) (X × Y) (f.prodMap g) _ (x, y)).trans ?_
  refine (cross_tmul_at R X Y a b (f x) (g y)).trans ?_
  exact (congrArg₂ (· * ·) (pull_at R U X f a x).symm (pull_at R V Y g b y).symm).trans
    (cross_tmul_at R U V _ _ x y).symm

theorem cross_naturality_apply {U V : Type u} [TopologicalSpace U] [TopologicalSpace V]
    [TotallyDisconnectedSpace U] [TotallyDisconnectedSpace V] (f : C(U, X)) (g : C(V, Y))
    (z : moduleObj R X ⊗[R] moduleObj R Y) :
    pull R (U × V) (X × Y) (f.prodMap g) (cross R X Y z) =
      cross R U V (TensorProduct.map (pull R U X f) (pull R V Y g) z) :=
  LinearMap.congr_fun (cross_naturality R X Y f g) z

/- The class modulo all finite sums of external products. -/
abbrev modProducts := (LinearMap.range (cross R X Y)).mkQ

/- Weight a diagonal by a scalar function, as an ordinary singular cohomology class. -/
def weightedDiagonal : (X → R) →ₗ[R] moduleObj R (X × X) := by
  classical
  exact (coord R (X × X)).symm.toLinearMap.comp (LinearMap.pi fun p =>
    if p.1 = p.2 then LinearMap.proj p.1 else 0)

open Classical in
theorem weightedDiagonal_at (v : X → R) (x y : X) :
    atPoint R (X × X) (weightedDiagonal R X v) (x, y) = if x = y then v x else 0 := by
  change coord R (X × X) ((coord R (X × X)).symm _) (x, y) = _
  rw [LinearEquiv.apply_symm_apply]; by_cases h : x = y <;> simp [h]

/-- **Weighted diagonal classes agree modulo cross products exactly off a finite set.**
Let $X$ be totally disconnected and let the coefficients be an integral domain. Two weighted
diagonal classes on $X\times X$ give the same element of the cross-product cokernel precisely
when their weights agree except at finitely many points of $X$.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.2, Exercise 10, p. 229, for non-isomorphism on infinite discrete sets. The description
of the diagonal classes in the cokernel for totally disconnected spaces is derived here. -/
theorem diagonal_cokernel_eq_iff [IsDomain R] (v w : X → R) :
    (LinearMap.range (cross R X X)).mkQ (weightedDiagonal R X v) =
      (LinearMap.range (cross R X X)).mkQ (weightedDiagonal R X w) ↔ {x | v x ≠ w x}.Finite := by
  classical
  rw [← sub_eq_zero, ← map_sub, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  refine (cross_range R X X (weightedDiagonal R X (v - w))).trans ?_
  have e : (fun x y => atPoint R (X × X) (weightedDiagonal R X (v - w)) (x, y)) =
      fun x => Pi.single x ((v - w) x) := by
    funext x y; rw [weightedDiagonal_at]; simp [Pi.single_apply, eq_comm]
  rw [e, FunctionRows.single_mem_range_iff]
  rw [show Function.support (v - w) = {x | v x ≠ w x} by
    ext x; simp [Function.mem_support, sub_eq_zero]]

/-- **The diagonal indicator as a zeroth singular cohomology class.**
In the square of a totally disconnected space there is a degree-zero singular cohomology
class with value one on the diagonal and zero away from it. Its cocycle need not be a
continuous function to the coefficient ring.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.2, Exercise 10, p. 229, for the discrete counterexample. The diagonal witness for
totally disconnected spaces is constructed here. -/
def diagonal : Group R (X × X) := weightedDiagonal R X (fun _ => 1)

open Classical in
theorem diagonal_at (x y : X) :
    atPoint R (X × X) (diagonal R X) (x, y) = if x = y then 1 else 0 :=
  weightedDiagonal_at R X _ x y

/-- **The diagonal class is in the image of the cross product exactly for a finite space.**
For a nonzero commutative coefficient ring and a totally disconnected space, its
diagonal cohomology class comes from an algebraic tensor precisely if the space is finite.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.2, Exercise 10, p. 229. The sharp criterion for this particular witness is derived here. -/
theorem diagonal_mem_range_iff [Nontrivial R] :
    diagonal R X ∈ LinearMap.range (cross R X X) ↔ Finite X := by
  classical
  refine ⟨fun h => ?_, fun h => (surjective_iff R X X).mpr (Or.inl h) _⟩
  by_contra! hn
  let e := Infinite.natEmbedding X
  apply FunctionRows.not_mem_range_of_identity_minor R X X _ e e _ ((cross_range R X X _).mp h)
  intro i j; simp only [diagonal_at, e.injective.eq_iff]

end AlgebraicTopology.ZeroCross
