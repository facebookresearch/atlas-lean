/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.IndSheafDerivedSourceRequestsActualDerivedIndProperImage.Observations
public import MathlibExt.AlgebraicGeometry.IndSheafSourceRequestsActualCompactSheafSource
import Mathlib.Topology.Sheaves.Sheafify
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# Acyclic quotients detected by observations

For an acyclic complex of sheaves of vector spaces, take a family of maps to sheaves
with bounded section cardinalities. Sheafifying the invisible subspaces and taking
cokernels gives a single acyclic quotient through which all these maps factor.
We use surjectivity of quotient maps only on stalks.
-/

noncomputable section

namespace MathlibExt.AlgebraicGeometry.IndSheafObservations

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite TopCat.Presheaf Cardinal
open CompactSupportIndSheaves
open WantedExt.AlgebraicGeometry.IndSheafSourceRequests (stalkAt)

set_option backward.isDefEq.respectTransparency false

variable {k : Type} [Field k] {X : TopCat.{0}}

section

variable {A : X.Presheaf (ModuleCat.{0} k)} (K : ∀ U, Submodule k (A.obj (op U)))
  (hr : ∀ {U V : Opens X} (f : V ⟶ U) {s : A.obj (op U)}, s ∈ K U → A.map f.op s ∈ K V)

private def subpresheaf : X.Presheaf (ModuleCat.{0} k) where
  obj U := ModuleCat.of k (K U.unop)
  map {U V} f := ModuleCat.ofHom (((A.map f).hom.comp (K U.unop).subtype).codRestrict
    (K V.unop) fun s => hr f.unop s.property)
  map_id U := by
    ext s
    exact ConcreteCategory.congr_hom (A.map_id U) s.val
  map_comp f g := by
    ext s
    exact ConcreteCategory.congr_hom (A.map_comp f g) s.val

private def incl : subpresheaf K hr ⟶ A where
  app U := ModuleCat.ofHom (K U.unop).subtype
  naturality _ _ _ := rfl

end

section

variable {A : OrdinarySheaf k X} (K : ∀ U, Submodule k (A.obj.obj (op U)))
  (hr : ∀ {U V : Opens X} (f : V ⟶ U) {s : A.obj.obj (op U)},
    s ∈ K U → A.obj.map f.op s ∈ K V)

private def liftIncl :
    (presheafToSheaf (Opens.grothendieckTopology X) _).obj (subpresheaf K hr) ⟶ A :=
  ⟨sheafifyLift _ (incl K hr) A.property⟩

private lemma liftIncl_comp_zero {B : OrdinarySheaf k X} (f : A ⟶ B)
    (h : ∀ U, ∀ s ∈ K U, f.hom.app (op U) s = 0) : liftIncl K hr ≫ f = 0 := by
  apply Sheaf.hom_ext
  change sheafifyLift _ (incl K hr) A.property ≫ f.hom = 0
  apply sheafify_hom_ext _ _ _ B.property
  rw [← Category.assoc, toSheafify_sheafifyLift, comp_zero]
  ext U s
  exact h U.unop s.val s.property

private lemma stalk_incl (x : X) :
    (stalkFunctor (ModuleCat k) x).map (toSheafify (Opens.grothendieckTopology X)
      (subpresheaf K hr)) ≫ (stalkAt k x).map (liftIncl K hr) =
      (stalkFunctor (ModuleCat k) x).map (incl K hr) := by
  exact ((stalkFunctor (ModuleCat k) x).map_comp _ (sheafifyLift _ (incl K hr)
    A.property)).symm.trans (congrArg _ (toSheafify_sheafifyLift _ _ _))

private lemma quotient_germ (x : X) (U : Opens X) (hx : x ∈ U)
    (s : A.obj.obj (op U)) (hs : s ∈ K U) :
    (stalkAt k x).map (cokernel.π (liftIncl K hr)) (A.presheaf.germ U x hx s) = 0 := by
  have he : (stalkFunctor (ModuleCat k) x).map (incl K hr)
      ((subpresheaf K hr).germ U x hx ⟨s, hs⟩) = A.presheaf.germ U x hx s :=
    stalkFunctor_map_germ_apply U x hx (incl K hr) _
  have h := ConcreteCategory.congr_hom (stalk_incl K hr x)
    ((subpresheaf K hr).germ U x hx ⟨s, hs⟩)
  refine (congrArg (fun a => (stalkAt k x).map (cokernel.π (liftIncl K hr)) a)
    (h.trans he).symm).trans ?_
  have hz : (stalkAt k x).map (liftIncl K hr) ≫
      (stalkAt k x).map (cokernel.π (liftIncl K hr)) = 0 := by
    rw [← Functor.map_comp, cokernel.condition, Functor.map_zero]
  exact ConcreteCategory.congr_hom hz ((stalkFunctor (ModuleCat k) x).map
    (toSheafify (Opens.grothendieckTopology X) (subpresheaf K hr))
    ((subpresheaf K hr).germ U x hx ⟨s, hs⟩))

private lemma exists_germ_of_quotient_zero (x : X) (a : A.presheaf.stalk x)
    (ha : (stalkAt k x).map (cokernel.π (liftIncl K hr)) a = 0) :
    ∃ (U : Opens X) (hx : x ∈ U) (s : A.obj.obj (op U)),
      s ∈ K U ∧ A.presheaf.germ U x hx s = a := by
  have h := (ShortComplex.exact_cokernel (liftIncl K hr)).map (stalkAt k x)
  obtain ⟨b, hb⟩ := (ShortComplex.moduleCat_exact_iff _).mp h a ha
  let e := (stalkFunctor (ModuleCat k) x).map
    (toSheafify (Opens.grothendieckTopology X) (subpresheaf K hr))
  have : IsIso e := stalkFunctor_map_unit_toSheafify_isIso _ _ _
  obtain ⟨c, rfl⟩ := (ModuleCat.epi_iff_surjective e).mp inferInstance b
  obtain ⟨U, hx, s, rfl⟩ := (subpresheaf K hr).exists_germ_eq c
  refine ⟨U, hx, s.val, s.property, ?_⟩
  have he := ConcreteCategory.congr_hom (stalk_incl K hr x)
    ((subpresheaf K hr).germ U x hx s)
  have hg := stalkFunctor_map_germ_apply U x hx (incl K hr) s
  exact (he.trans hg).symm.trans hb

end

section

variable (A : CochainComplex (OrdinarySheaf k X) ℤ)
  {B : ℤ → OrdinarySheaf k X} (φ : ∀ i, A.X i ⟶ B i)

private abbrev δ (i j : ℤ) : (A.X i).presheaf ⟶ (A.X j).presheaf := (A.d i j).hom

private abbrev obs (i : ℤ) : (A.X i).presheaf ⟶ (B i).presheaf := (φ i).hom

private abbrev K (i : ℤ) := invisible (δ A) (obs A φ) i

private abbrev inc (i : ℤ) :=
  liftIncl (A := A.X i) (K A φ i) (fun {_ _} f {_} hs => restrict (δ A) (obs A φ) f hs)

private abbrev q (i : ℤ) := cokernel.π (inc A φ i)

private lemma q_zero (i : ℤ) (U : Opens X) (s : (A.X i).obj.obj (op U))
    (hs : s ∈ K A φ i U) : (q A φ i).hom.app (op U) s = 0 := by
  apply section_ext (cokernel (inc A φ i)) U
  intro x hx
  rw [map_zero]
  exact (stalkFunctor_map_germ_apply U x hx (q A φ i).hom s).symm.trans
    (quotient_germ (A := A.X i) (K A φ i)
      (fun {_ _} f {_} h => restrict (δ A) (obs A φ) f h) x U hx s hs)

private def quotientD (i j : ℤ) : cokernel (inc A φ i) ⟶ cokernel (inc A φ j) :=
  cokernel.desc (inc A φ i) (A.d i j ≫ q A φ j) (by
    apply liftIncl_comp_zero
    intro U s hs
    exact q_zero A φ j U ((A.d i j).hom.app (op U) s) (forward (δ A) (obs A φ) j hs))

private lemma comm (i j : ℤ) : q A φ i ≫ quotientD A φ i j = A.d i j ≫ q A φ j :=
  cokernel.π_desc _ _ _

private def quotientComplex : CochainComplex (OrdinarySheaf k X) ℤ where
  X i := cokernel (inc A φ i)
  d := quotientD A φ
  shape i j hij := by
    apply (cancel_epi (q A φ i)).mp
    rw [comm, A.shape _ _ hij, zero_comp, comp_zero]
  d_comp_d' i j l _ _ := by
    apply (cancel_epi (q A φ i)).mp
    rw [← Category.assoc, comm, Category.assoc, comm, ← Category.assoc,
      A.d_comp_d, zero_comp, comp_zero]

private def projection : A ⟶ quotientComplex A φ where
  f := q A φ
  comm' i j _ := comm A φ i j

private lemma comm_apply (i j : ℤ) (x : X) (a : (stalkAt k x).obj (A.X i)) :
    (stalkAt k x).map (quotientD A φ i j) ((stalkAt k x).map (q A φ i) a) =
      (stalkAt k x).map (q A φ j) ((stalkAt k x).map (A.d i j) a) := by
  rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
    ← Functor.map_comp, ← Functor.map_comp, comm]

private lemma correct (i j : ℤ) (x : X) (a : (stalkAt k x).obj (A.X i))
    (ha : (stalkAt k x).map (q A φ j) ((stalkAt k x).map (A.d i j) a) = 0) :
    ∃ b : (stalkAt k x).obj (A.X i), (stalkAt k x).map (q A φ i) b = 0 ∧
      (stalkAt k x).map (A.d i j) b = (stalkAt k x).map (A.d i j) a := by
  obtain ⟨U, hx, s, hs, he⟩ := exists_germ_of_quotient_zero (A := A.X j) (K A φ j)
    (fun {_ _} f {_} h => restrict (δ A) (obs A φ) f h) x _ ha
  obtain ⟨W, hw, t, ht, h⟩ :=
    stalk_primitive (δ A) (obs A φ) (i := i) (j := j) x hx hs a he.symm
  exact ⟨_, quotient_germ (A := A.X i) (K A φ i)
    (fun {_ _} f {_} h => restrict (δ A) (obs A φ) f h) x W hw t ht, h.trans he⟩

private lemma quotient_acyclic (hA : A.Acyclic) : (quotientComplex A φ).Acyclic := by
  intro i
  apply (TopCat.Sheaf.exact_iff_stalkFunctor_map_exact _).mpr
  intro x
  let F := stalkAt k x
  let l := (ComplexShape.up ℤ).prev i
  let j := (ComplexShape.up ℤ).next i
  apply (ShortComplex.moduleCat_exact_iff _).mpr
  intro z hz
  change F.map (quotientD A φ i j) z = 0 at hz
  obtain ⟨a, ha⟩ := (ModuleCat.epi_iff_surjective (F.map (q A φ i))).mp inferInstance z
  have h := (comm_apply A φ i j x a).symm.trans
    ((congrArg (fun u => F.map (quotientD A φ i j) u) ha).trans hz)
  obtain ⟨b, hb, he⟩ := correct A φ i j x a h
  have hc : F.map (A.d i j) (a - b) = 0 := by
    rw [map_sub, he, sub_self]
  obtain ⟨c, hc'⟩ := (ShortComplex.moduleCat_exact_iff _).mp
    (ShortComplex.Exact.map (hA i) F) (a - b) hc
  change F.map (A.d l i) c = a - b at hc'
  refine ⟨F.map (q A φ l) c, ?_⟩
  refine (comm_apply A φ l i x c).trans ?_
  rw [hc', map_sub, hb, sub_zero, ha]

end

section

variable {μ : Cardinal.{0}} (hμ : ℵ₀ ≤ μ) (ho : #(Opens X) ≤ μ)

/-- A sheaf of vector spaces whose stalks have size at most `2 ^ μ` has at most
`2 ^ μ` sections on each open if `μ` is infinite and bounds the number of points. -/
public lemma mk_sections_le (hμ : ℵ₀ ≤ μ) (hx : #X ≤ μ) (F : OrdinarySheaf k X)
    (h : ∀ x, #((stalkAt k x).obj F) ≤ 2 ^ μ) (U : Opens X) :
    #(F.obj.obj (op U)) ≤ 2 ^ μ := by
  let g : F.obj.obj (op U) → ∀ x : U, F.presheaf.stalk x.val :=
    fun s x => F.presheaf.germ U x.val x.property s
  refine le_trans (mk_le_of_injective (f := g) ?_)
    (mk_pi_le_two_power hμ ((mk_subtype_le _).trans hx) (fun x => h x.val))
  intro s t e
  exact section_ext F U s t fun x h => congrFun e ⟨x, h⟩

include hμ ho in
private lemma mk_stalk_of_epi {F G : OrdinarySheaf k X} (p : F ⟶ G) [Epi p] (x : X)
    (h : ∀ (U : Opens X) (hx : x ∈ U),
      #(Set.range fun s => (stalkAt k x).map p (F.presheaf.germ U x hx s)) ≤ 2 ^ μ) :
    #((stalkAt k x).obj G) ≤ 2 ^ μ := by
  let I := {U : Opens X // x ∈ U}
  let E (i : I) := Set.range fun s =>
    (stalkAt k x).map p (F.presheaf.germ i.val x i.property s)
  let g : (Σ i, ↥(E i)) → (stalkAt k x).obj G := fun z => z.2.val
  have hg : Function.Surjective g := by
    intro y
    obtain ⟨t, rfl⟩ := (ModuleCat.epi_iff_surjective ((stalkAt k x).map p)).mp inferInstance y
    obtain ⟨U, hx, s, rfl⟩ := F.presheaf.exists_germ_eq t
    exact ⟨⟨⟨U, hx⟩, _, s, rfl⟩, rfl⟩
  apply (mk_le_of_surjective hg).trans
  rw [mk_sigma]
  apply (sum_le_sum (fun i : I => #(E i)) (fun _ => 2 ^ μ) (fun i => h i.val i.property)).trans
  rw [sum_const']
  exact mul_le_of_le (hμ.trans (cantor μ).le)
    (((mk_subtype_le _).trans ho).trans (cantor μ).le) le_rfl

include hμ ho in
/-- On a space with at most `μ` opens, for infinite `μ`, at most `2 ^ μ` sections on
each open suffice to bound every stalk by `2 ^ μ`. -/
public lemma mk_stalk_le (F : OrdinarySheaf k X)
    (h : ∀ U, #(F.obj.obj (op U)) ≤ 2 ^ μ) (x : X) : #((stalkAt k x).obj F) ≤ 2 ^ μ :=
  mk_stalk_of_epi hμ ho (𝟙 F) x fun U _ => mk_range_le.trans (h U)

include hμ ho in
/-- For infinite `μ` bounding the opens, any family of observations of an acyclic complex
of sheaves of vector spaces into sheaves with at most `2 ^ μ` sections per open factors
degreewise through one termwise epimorphism to an acyclic complex with all stalks of
size at most `2 ^ μ`. -/
public theorem exists_acyclic_quotient (A : CochainComplex (OrdinarySheaf k X) ℤ)
    (hA : A.Acyclic) {B : ℤ → OrdinarySheaf k X} (φ : ∀ i, A.X i ⟶ B i)
    (hB : ∀ i U, #((B i).obj.obj (op U)) ≤ 2 ^ μ) :
    ∃ (Q : CochainComplex (OrdinarySheaf k X) ℤ) (p : A ⟶ Q),
      Q.Acyclic ∧ (∀ i, Epi (p.f i)) ∧ (∀ i x, #((stalkAt k x).obj (Q.X i)) ≤ 2 ^ μ) ∧
      ∀ i, ∃ f : Q.X i ⟶ B i, p.f i ≫ f = φ i := by
  refine ⟨quotientComplex A φ, projection A φ, quotient_acyclic A φ hA,
    fun i => inferInstanceAs (Epi (q A φ i)), ?_, ?_⟩
  · intro i x
    apply mk_stalk_of_epi hμ ho (q A φ i)
    intro U hx
    apply mk_range_le_two_power (δ A) (obs A φ) (i := i) (U := U) hμ ho hB
    intro s t hst
    have hz := quotient_germ (A := A.X i) (K A φ i)
      (fun {_ _} f {_} h => restrict (δ A) (obs A φ) f h) x U hx (s - t) hst
    rw [map_sub, map_sub, sub_eq_zero] at hz
    exact hz
  · intro i
    have h : inc A φ i ≫ φ i = 0 := by
      apply liftIncl_comp_zero
      exact fun _ _ hs => observed (δ A) (obs A φ) hs
    exact ⟨cokernel.desc _ _ h, cokernel.π_desc _ _ _⟩

end

end MathlibExt.AlgebraicGeometry.IndSheafObservations
