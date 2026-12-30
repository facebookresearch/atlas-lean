/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SingularCohomology.DeckDescent.Chains

/-!
# Descent of group-ring Hom to ordinary cochains
-/

public noncomputable section
open CategoryTheory Limits AlgebraicTopology HomologicalComplex Opposite
open scoped Simplicial
universe u
namespace DeckCochains

variable {E X : TopCat.{u}} (p : E ⟶ X) {G : Type u} [Group G] [MulAction G E]
variable (h : IsQuotientCoveringMap p G) (M : AddCommGrpCat.{u})

abbrev ordinary (Y : TopCat.{u}) := (singularCochainComplexFunctor M).obj (op Y)
abbrev gen {Y : TopCat.{u}} {n : ℕ} (t : singular Y n) : singularIntegralCoefficients ⟶ (K Y).X n :=
  (TopCat.toSSet.obj Y).ιChainComplex t

lemma gen_map {Y Z : TopCat.{u}} (f : Y ⟶ Z) {n : ℕ} (t : singular Y n) :
    gen t ≫ (projectChain f).f n = gen (project f t) := SSet.ι_chainComplexMap_f ..

variable {M}

@[expose] def liftCochain {n : ℕ} (φ : (K X).X n ⟶ M) : RingHomAt p h M n :=
  fromInvariant p h ((projectChain p).f n ≫ φ) fun g => by
    have eq := congrArg (fun f : K E ⟶ K X => f.f n) (moveChain_project p h g)
    change (moveChain p h g).f n ≫ (projectChain p).f n = _ at eq
    rw [← Category.assoc, eq]

lemma liftCochain_read {n : ℕ} (φ : (K X).X n ⟶ M) :
    underlying p h (liftCochain p h φ) = (projectChain p).f n ≫ φ := rfl

private abbrev chooseLift {n : ℕ} (s : singular X n) := (project_surjective p h n s).choose
private lemma proj_choose {n : ℕ} (s : singular X n) : project p (chooseLift p h s) = s :=
  (project_surjective p h n s).choose_spec

private lemma orbit_value {n : ℕ} (F : RingHomAt p h M n) {a b : singular E n}
    (eq : project p a = project p b) : gen a ≫ underlying p h F = gen b ≫ underlying p h F := by
  obtain ⟨g, rfl, _⟩ := (same_projection p h a b).mp eq
  have e : gen a ≫ (moveChain p h g).f n = gen (shift p h g a) := gen_map ..
  rw [← e, Category.assoc, underlying_invariant]

private def down {n : ℕ} (F : RingHomAt p h M n) : (K X).X n ⟶ M :=
  Sigma.desc fun s : singular X n => gen (chooseLift p h s) ≫ underlying p h F

/-- **Descent reads an equivariant cochain on any lift of a simplex.** For a quotient covering
and an abelian group with trivial action, a group-ring-linear cochain on the total space has a
unique ordinary cochain on the base whose pullback is its underlying cochain. Its value on a
base simplex is its value on any lifted simplex; no averaging or division is involved.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.H, Example 3H.1, printed p. 329, for trivial targets on the universal
cover. The statement for general quotient covers and the marked uniqueness are derived here. -/
theorem unique_descent {n : ℕ} (F : RingHomAt p h M n) :
    ∃! φ : (K X).X n ⟶ M, ∀ t : singular E n, gen (project p t) ≫ φ = gen t ≫ underlying p h F := by
  have read (s : singular X n) : gen s ≫ down p h F = gen (chooseLift p h s) ≫ underlying p h F :=
    Sigma.ι_comp_desc ..
  have rd (t : singular E n) : gen (project p t) ≫ down p h F = gen t ≫ underlying p h F :=
    (read _).trans (orbit_value p h F (proj_choose p h _))
  refine ⟨down p h F, rd, fun q hq => ?_⟩
  apply SSet.chainComplex_hom_ext; intro s; obtain ⟨t, rfl⟩ := project_surjective p h n s
  exact (hq t).trans (rd t).symm

variable (M) in
/-- **Pullback identifies ordinary cochains with the group-ring dual in each degree.** With
trivial action on the abelian target, pulling a singular cochain back from the base of a quotient
covering is an additive equivalence onto the group-ring-linear cochains on the covering space.
This compares cochains before taking cocycles or cohomology.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.H, Example 3H.1, printed p. 329, for a universal cover. The
additive equivalence for arbitrary quotient covers is derived here. -/
def degreeEquiv (n : ℕ) : ((K X).X n ⟶ M) ≃+ RingHomAt p h M n where
  toFun := liftCochain p h
  invFun F := (unique_descent p h F).choose
  left_inv φ := by
    apply ((unique_descent p h (liftCochain p h φ)).unique ?_ ?_)
    · exact (unique_descent p h _).choose_spec.1
    · intro t; rw [liftCochain_read, ← Category.assoc, gen_map]
  right_inv F := by
    apply underlying_injective p h; rw [liftCochain_read]
    apply SSet.chainComplex_hom_ext; intro t
    erw [← Category.assoc, gen_map]; exact (unique_descent p h F).choose_spec.1 t
  map_add' x y := by
    apply underlying_injective p h; apply AddCommGrpCat.hom_ext; apply AddMonoidHom.ext
    intro z; rfl

lemma degreeEquiv_apply {n : ℕ} (φ : (K X).X n ⟶ M) :
    degreeEquiv p h M n φ = liftCochain p h φ := by rfl

lemma degreeEquiv_read {n : ℕ} (F : RingHomAt p h M n) (t : singular E n) :
    gen (project p t) ≫ (degreeEquiv p h M n).symm F = gen t ≫ underlying p h F :=
  (unique_descent p h F).choose_spec.1 t

variable (M)

/-- **Trivial-target deck cochains compute ordinary singular cohomology at the complex level.**
For a quotient covering and an abelian coefficient group with trivial action, pullback gives an
isomorphism of cochain complexes from the ordinary singular cochains downstairs to group-ring
Hom on the integral singular chains upstairs. The coboundary on both sides is precomposition
with the singular boundary.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.H, Example 3H.1, printed p. 329, for the universal cover. The
complex isomorphism for arbitrary quotient coverings is derived here. -/
def comparison : ordinary M X ≅ equivariant p h M := Hom.isoOfComponents
  (fun n => (degreeEquiv p h M n).toAddCommGrpIso) (by
    intro i j _; apply AddCommGrpCat.hom_ext; apply AddMonoidHom.ext; intro φ
    change (K X).X i ⟶ M at φ
    apply underlying_injective p h
    change underlying p h ((equivariant p h M).d i j (liftCochain p h φ)) =
      underlying p h (liftCochain p h ((K X).d j i ≫ φ))
    erw [equivariant_d p h i j, liftCochain_read, liftCochain_read, ← Category.assoc,
      ← (projectChain p).comm j i, Category.assoc])

lemma comparison_read (n : ℕ) (φ : (ordinary M X).X n) :
    underlying p h ((comparison p h M).hom.f n φ) =
      ((singularCochainComplexFunctor M).map p.op).f n φ := by
  change underlying p h (liftCochain p h φ) = _; exact liftCochain_read p h φ

/-- **Cohomological descent for a trivial deck module.** Let a group act as a quotient
covering on a space, and give an abelian group the trivial action. In every degree ordinary
singular cohomology of the quotient is isomorphic to the cohomology of the group-ring Hom
complex of the cover. No restriction on the group order or the coefficient group is needed.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.H, Example 3H.1, printed p. 329, for universal covers. The
extension to other quotient coverings is derived here. -/
@[expose] def cohomologyIso (n : ℕ) : (singularCohomologyFunctor M n).obj (op X) ≅
    (equivariant p h M).homology n := (homologyFunctor _ _ n).mapIso (comparison p h M)

end DeckCochains
