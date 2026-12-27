/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SingularHomology.CapBoundary
public import MathlibExt.AlgebraicTopology.SingularHomology.IntegerGrading
public import MathlibExt.Algebra.Homology.LinearHomCochainComplex
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.CategoryTheory.Monoidal.Closed.Braided
public import MathlibExt.Algebra.Homology.CochainChainGradedPairingHomology
public import Mathlib.Algebra.Category.ModuleCat.Abelian

/-!
# The two relative singular cap products of a pair

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), §3.3, pp. 239–240 for the cap pairings;
  Theorem 3.43, p. 254, for their use in duality. Page numbers here are those of that edition.
-/

public noncomputable section

open CategoryTheory Limits Opposite HomologicalComplex MonoidalCategory
open scoped Simplicial TensorProduct

universe u

namespace AlgebraicTopology.SingularCap.Relative

variable {R : Type u} [CommRing R] (P : TopPair.{u})

local notation "A" => ModuleCat.of R R
private abbrev Ch (R : Type u) [CommRing R] := ChainComplex (ModuleCat.{u} R) ℕ
local notation "K" => Ch R

local notation "C" => SSet.chainComplex (TopCat.toSSet.obj (TopPair.fst (X := P))) A
local notation "L" => Functor.obj (relativeSingularChainFunctor _ A) P
local notation "dual" => linearHomCochainComplexFunctor R _ A
local notation "D(" T ")" => Functor.obj dual (op T)
private abbrev quotientMap : C ⟶ L := relativeSingularChainQuotient (ModuleCat.{u} R) A P
private abbrev inclusionMap := ((singularChainComplexFunctor (ModuleCat.{u} R)).obj A).map P.map
local notation "π" => quotientMap (R := R) P
local notation "ι" => inclusionMap (R := R) P

private abbrev seq (k : ℕ) := ((singularPairShortComplexFunctor (ModuleCat.{u} R) A).obj P).map
  (eval (ModuleCat.{u} R) (.down ℕ) k)
private lemma exactAt (k : ℕ) : (seq (R := R) P k).ShortExact :=
  (singularPairShortComplex_shortExact (ModuleCat.{u} R) A P).map_of_exact _
private lemma epiAt (k : ℕ) : Epi ((π).f k) := (exactAt (R := R) P k).epi_g
private lemma kill (k : ℕ) : (ι).f k ≫ (π).f k = 0 := (seq (R := R) P k).zero

private abbrev capNatAt {X : TopCat.{u}} {p q n : ℕ}
    (a : ((TopCat.toSSet.obj X).chainComplex A).X p ⟶ A) (h : p + q = n) :
    ((TopCat.toSSet.obj X).chainComplex A).X n ⟶ ((TopCat.toSSet.obj X).chainComplex A).X q :=
  cap a n q (by exact_mod_cast h)

private abbrev simplex {X : TopCat.{u}} {k : ℕ} (s : (TopCat.toSSet.obj X) _⦋k⦌) :=
  ((TopCat.toSSet.obj X).ιChainComplex (R := A) s).hom 1

private lemma simplex_map {X Y : TopCat.{u}} (f : X ⟶ Y) {k : ℕ} (s : (TopCat.toSSet.obj X) _⦋k⦌) :
    (((singularChainComplexFunctor (ModuleCat.{u} R)).obj A).map f).f k (simplex (R := R) s) =
      simplex (R := R) ((TopCat.toSSet.map f).app _ s) :=
  ConcreteCategory.congr_hom (SSet.ι_chainComplexMap_f _ _ (TopCat.toSSet.map f) A s) (1 : R)

private lemma subspace_cap {p q n : ℕ} (h : p + q = n) (a : (C).X p ⟶ A) :
    (ι).f n ≫ capNatAt a h = capNatAt ((ι).f p ≫ a) h ≫ (ι).f q := by
  let S := TopCat.toSSet.obj P.snd
  let f := TopCat.toSSet.map P.map
  apply SSet.chainComplex_hom_ext (X := S) (R := A); intro s
  apply ModuleCat.hom_ext; apply LinearMap.ext_ring
  change capNatAt a h ((ι).f n (simplex s)) = (ι).f q (capNatAt ((ι).f p ≫ a) h (simplex s))
  rw [simplex_map P.map]
  have e₁ := cap_apply_simplex a h (f.app _ s)
  have e₂ := cap_apply_simplex ((ι).f p ≫ a) h s
  refine e₁.trans (Eq.trans ?_ (congrArg ((ι).f q) e₂.symm))
  change _ = ((ι).f q).hom (a ((ι).f p (simplex (AlexanderWhitney.frontFace S h s))) •
    simplex (AlexanderWhitney.backFace S h s))
  erw [map_smul, simplex_map, simplex_map]
  have front := ConcreteCategory.congr_hom (AlexanderWhitney.frontFace_naturality f h) s
  have back := ConcreteCategory.congr_hom (AlexanderWhitney.backFace_naturality f h) s
  exact congrArg₂ (fun t u => a (simplex (X := P.fst) t) • simplex (X := P.fst) (R := R) u)
    front.symm back.symm

private lemma capNatAt_zero {X : TopCat.{u}} {p q n : ℕ} (h : p + q = n) :
    capNatAt (X := X) (R := R) (0 : _ ⟶ A) h = 0 := by
  apply SSet.chainComplex_hom_ext; intro s; apply ModuleCat.hom_ext; apply LinearMap.ext_ring
  exact (cap_apply_simplex (X := X) (R := R) 0 h s).trans (zero_smul _ _)

-- A cochain on T pulls back via u. After capping, project via v. The resulting map
-- factors through relative input chains exactly when it annihilates the subspace chains.
private abbrev Annihilates {T O : K} (u : C ⟶ T) (v : C ⟶ O) :=
  ∀ {p q n : ℕ} (h : p + q = n) (a : T.X p ⟶ A),
    (ι).f n ≫ capNatAt (u.f p ≫ a) h ≫ v.f q = 0

set_option backward.isDefEq.respectTransparency false in
private lemma absoluteInput : Annihilates P (R := R) (𝟙 C) π := by
  intro p q n h a
  rw [← Category.assoc, subspace_cap, Category.assoc, kill, comp_zero]

set_option backward.isDefEq.respectTransparency false in
private lemma relativeInput : Annihilates P (R := R) π (𝟙 C) := by
  intro p q n h a
  rw [← Category.assoc, subspace_cap, ← Category.assoc ((ι).f p), kill, zero_comp, capNatAt_zero,
    zero_comp, zero_comp]

private def descend {T O : K} {u : C ⟶ T} {v : C ⟶ O} (huv : Annihilates P u v)
    {p q n : ℕ} (h : p + q = n) (a : T.X p ⟶ A) : (L).X n ⟶ O.X q :=
  let s := exactAt (R := R) P n
  let := s.epi_g
  s.exact.desc (capNatAt (u.f p ≫ a) h ≫ v.f q) (huv h a)

private lemma quotient_descend {T O : K} {u : C ⟶ T} {v : C ⟶ O} (huv : Annihilates P u v)
    {p q n : ℕ} (h : p + q = n) (a : T.X p ⟶ A) :
    (π).f n ≫ descend P huv h a = capNatAt (u.f p ≫ a) h ≫ v.f q := by
  let s := exactAt (R := R) P n; let := s.epi_g
  exact s.exact.g_desc _ _

set_option backward.isDefEq.respectTransparency false in
private def capLinear {T O : K} {u : C ⟶ T} {v : C ⟶ O} (huv : Annihilates P u v)
    (p q : ℕ) : (D(T)).X p →ₗ[R] (L).X (p + q) →ₗ[R] O.X q where
  toFun a := (descend P huv (q := q) rfl a).hom
  map_add' a b := by
    let := epiAt (R := R) P (p + q)
    apply congrArg ModuleCat.Hom.hom
    apply (cancel_epi ((π).f (p + q))).mp
    erw [Preadditive.comp_add, quotient_descend, quotient_descend, quotient_descend,
      Preadditive.comp_add]
    dsimp only [capNatAt]; rw [cap_add, Preadditive.add_comp]
  map_smul' r a := by
    let := epiAt (R := R) P (p + q)
    apply congrArg ModuleCat.Hom.hom
    apply (cancel_epi ((π).f (p + q))).mp
    change (π).f (p + q) ≫ descend P huv (q := q) rfl (r • a) =
      (π).f (p + q) ≫ (r • descend P huv (q := q) rfl a)
    erw [Linear.comp_smul, quotient_descend, quotient_descend, Linear.comp_smul]
    dsimp only [capNatAt]; rw [cap_smul, Linear.smul_comp]

private lemma naturalBoundary {p q : ℕ} (a : (C).X p ⟶ A) :
    capNatAt a (q := q + 1) rfl ≫ (C).d (q + 1) q = (-1 : ℤ) ^ p •
      ((C).d (p + (q + 1)) (p + q) ≫ capNatAt a (q := q) rfl -
        capNatAt ((C).d (p + 1) p ≫ a) (show p + 1 + q = p + (q + 1) by omega)) := by
  let k : ℤ := (p : ℤ) + (q + 1 : ℕ)
  have atIndices (m j : ℤ) (hm : k - 1 = m) (hj : ((q + 1 : ℕ) : ℤ) - 1 = j) :
      cap a k (q + 1 : ℕ) rfl ≫ extend.d C (some (q + 1)) j.toNat? = (-1 : ℤ) ^ p •
        (extend.d C k.toNat? m.toNat? ≫ cap a m j (by dsimp [k] at *; omega) -
          cap ((C).d (p + 1) p ≫ a) k j (by dsimp [k] at *; omega)) := by
    subst m j; exact cap_boundary a (q + 1)
  exact atIndices (p + q : ℕ) q (by dsimp [k]; omega) (by omega)

set_option backward.isDefEq.respectTransparency false in
private lemma descend_boundary {T O : K} {u : C ⟶ T} {v : C ⟶ O} (huv : Annihilates P u v)
    {p q : ℕ} (a : T.X p ⟶ A) :
    descend P huv (q := q + 1) rfl a ≫ O.d (q + 1) q = (-1 : ℤ) ^ p •
      ((L).d (p + (q + 1)) (p + q) ≫ descend P huv (q := q) rfl a -
        descend P huv (show p + 1 + q = p + (q + 1) by omega) (T.d (p + 1) p ≫ a)) := by
  let := epiAt (R := R) P (p + (q + 1))
  apply (cancel_epi ((π).f (p + (q + 1)))).mp
  rw [← Category.assoc, quotient_descend, Category.assoc, v.comm, ← Category.assoc,
    naturalBoundary P, Preadditive.zsmul_comp, Preadditive.sub_comp,
    Preadditive.comp_zsmul, Preadditive.comp_sub, ← Category.assoc ((π).f _) ((L).d _ _),
    (π).comm]
  simp only [Category.assoc, quotient_descend]
  rw [← Category.assoc (u.f _) (T.d _ _) a, u.comm, Category.assoc]

private lemma cast_descend {T O : K} {u : C ⟶ T} {v : C ⟶ O} (huv : Annihilates P u v)
    {p q n : ℕ} (h : p + q = n) (a : T.X p ⟶ A) :
    ((L).XIsoOfEq h).inv ≫ descend P huv (q := q) rfl a = descend P huv h a := by subst n; simp

private def pairing {T O : K} {u : C ⟶ T} {v : C ⟶ O} (huv : Annihilates P u v) :
    CochainChainGradedPairing (D(T)) L O where
  pair p q := ModuleCat.ofHom (TensorProduct.lift (capLinear P huv p q))
  boundary p q := by
    apply ModuleCat.MonoidalCategory.tensor_ext; intro a c
    let h : (p + 1) + q = p + (q + 1) := by omega
    have eq := descend_boundary P huv (q := q) a
    rw [← cast_descend P huv h] at eq
    exact ConcreteCategory.congr_hom eq c

variable (R) in
/-- **Relative chains capped with absolute cochains.**
For a topological pair $(X,B)$ and a commutative ring $R$ with identity, cap product pairs
absolute $p$-cochains with relative $(p+q)$-chains to give relative $q$-chains. Capping a
simplex in $B$ leaves its back face in $B$. The pairing satisfies the signed boundary law.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.3, pp. 239–240, for the simplex formula and the first relative cap
pairing. -/
def absoluteCochainPairing : CochainChainGradedPairing (D(C)) L L :=
  pairing P (absoluteInput P)

variable (R) in
/-- **Relative chains capped with relative cochains.**
For a topological pair $(X,B)$ and a commutative ring $R$ with identity, cap product pairs
relative $p$-cochains with relative $(p+q)$-chains to give absolute $q$-chains. A simplex
in $B$ contributes zero since the cochain vanishes on its front face. The pairing satisfies
the signed boundary law in the absolute target.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.3, pp. 239–240, for the second relative cap pairing and its boundary
law. -/
def relativeCochainPairing : CochainChainGradedPairing (D(L)) L C :=
  pairing P (relativeInput P)

private lemma evalRep {T O : K} {u : C ⟶ T} {v : C ⟶ O} (huv : Annihilates P u v)
    {p q : ℕ} (a : (D(T)).X p) (c : (C).X (p + q)) :
    ((pairing P huv).pair p q).hom (a ⊗ₜ[R] ((π).f _ c)) =
      v.f q (capNatAt (u.f p ≫ a) (q := q) rfl c) :=
  ConcreteCategory.congr_hom (quotient_descend P huv (q := q) rfl a) c

/-- **The two relative cap products on simplex representatives.**
Let $(X,B)$ be a topological pair, $R$ a commutative ring with identity and $s$ a singular
$(p+q)$-simplex of $X$. In the relative target the cap of its quotient chain with an absolute
cochain is the relative back face multiplied by the cochain value on the front face. In the
absolute target it is the absolute back face multiplied by the relative cochain value on
the quotient of the front face. The faces share vertex $p$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.3, pp. 239–240. -/
theorem on_simplex {p q : ℕ} (a : (D(C)).X p) (b : (D(L)).X p)
    (s : (TopCat.toSSet.obj P.fst) _⦋p + q⦌) :
    let S := TopCat.toSSet.obj P.fst
    let proj := relativeSingularChainQuotient (ModuleCat.{u} R) A P
    let gen := fun {k : ℕ} (t : S _⦋k⦌) => (S.ιChainComplex (R := A) t).hom 1
    let z := proj.f (p + q) (gen s)
    let front := gen (AlexanderWhitney.frontFace S (q := q) rfl s)
    let back := gen (AlexanderWhitney.backFace S (p := p) rfl s)
    ((absoluteCochainPairing R P).pair p q).hom (a ⊗ₜ[R] z) = a.hom front • proj.f q back ∧
      ((relativeCochainPairing R P).pair p q).hom (b ⊗ₜ[R] z) = b.hom (proj.f p front) • back := by
  intro S proj gen z front back
  constructor
  · refine (evalRep P (absoluteInput P) a (simplex s)).trans ?_
    exact (congrArg ((π).f q) (cap_apply_simplex a (q := q) rfl s)).trans
      (((π).f q).hom.map_smul _ _)
  · exact (evalRep P (relativeInput P) b (simplex s)).trans
      (cap_apply_simplex ((π).f p ≫ b) (q := q) rfl s)

-- The canonical cycle-to-class comparisons for both pairings. No lift of a relative cycle
-- to an absolute cycle is required.
private lemma representative {T O : K} (F : CochainChainGradedPairing (D(T)) L O)
    {p q : ℕ} (a : (D(T)).cycles p) (z : (L).cycles (p + q)) :
    ∃ w : O.cycles q,
      O.iCycles q w = (F.pair p q).hom ((D(T)).iCycles p a ⊗ₜ[R] (L).iCycles (p + q) z) ∧
      O.homologyπ q w = (F.pairHomology p q).hom
        ((D(T)).homologyπ p a ⊗ₜ[R] (L).homologyπ (p + q) z) := by
  refine ⟨(F.pairCycles p q).hom (a ⊗ₜ[R] z), ?_, ?_⟩
  · exact ConcreteCategory.congr_hom (F.pairCycles_i p q) (a ⊗ₜ[R] z)
  · exact (ConcreteCategory.congr_hom (F.tensor_homologyπ_comp_pairHomology p q) (a ⊗ₜ[R] z)).symm

-- The existing homology descent applied to each chain pairing.
local notation "absMap" => CochainChainGradedPairing.pairHomology (absoluteCochainPairing R P)
local notation "relMap" => CochainChainGradedPairing.pairHomology (relativeCochainPairing R P)

/-- **Cycle representatives of the two relative cap pairings.**
For a pair $(X,B)$ and a commutative ring $R$ with identity, let $z$ be a relative
$(p+q)$-cycle. Capping with an absolute $p$-cocycle represents the relative output class;
capping with a relative $p$-cocycle represents the absolute output class. In both cases the
representative is a cycle in degree $q$, even if no absolute cycle lifts $z$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.3, p. 240, for the relative chain formulas and their descent to
classes. -/
theorem on_cycles {p q : ℕ} (z : (L).cycles (p + q))
    (a : (D(C)).cycles p) (b : (D(L)).cycles p) :
    let c := (L).iCycles (p + q) z
    let h := (L).homologyπ (p + q) z
    (∃ w : (L).cycles q, (L).iCycles q w = ((absoluteCochainPairing R P).pair p q).hom
      ((D(C)).iCycles p a ⊗ₜ[R] c) ∧ (L).homologyπ q w = (absMap p q).hom
        ((D(C)).homologyπ p a ⊗ₜ[R] h)) ∧
    (∃ w : (C).cycles q, (C).iCycles q w = ((relativeCochainPairing R P).pair p q).hom
      ((D(L)).iCycles p b ⊗ₜ[R] c) ∧ (C).homologyπ q w = (relMap p q).hom
        ((D(L)).homologyπ p b ⊗ₜ[R] h)) :=
  ⟨representative P (absoluteCochainPairing R P) a z,
    representative P (relativeCochainPairing R P) b z⟩

-- Use the existing integer-graded homology functors so the negative output is a zero
-- object, not degree zero obtained by truncating natural subtraction.
private abbrev absoluteH (X : TopCat.{u}) (j : ℤ) :=
  (singularHomologyIntFunctor (ModuleCat.{u} R) A j).obj X
private abbrev relativeH (j : ℤ) := (relativeSingularHomologyIntFunctor (ModuleCat.{u} R) A j).obj P

private def pairAt (p m : ℕ) (j : ℤ) (h : (p : ℤ) + j = m) :
    ((D(C)).homology p ⊗ (L).homology m ⟶ relativeH (R := R) P j) ×
      ((D(L)).homology p ⊗ (L).homology m ⟶ absoluteH (R := R) P.fst j) := by
  cases j with
  | negSucc => exact (0, 0)
  | ofNat q =>
    change (p : ℤ) + (q : ℤ) = (m : ℤ) at h
    have he : p + q = m := by exact_mod_cast h
    subst m
    exact ⟨absMap p q ≫ ((relativeSingularHomologyNatToIntIso _ A q).app P).inv,
      relMap p q ≫ ((singularHomologyNatToIntIso _ A q).app P.fst).inv⟩

/-- **Relative cap pairings.**
Let $B$ be a subspace of a topological space $X$ and $R$ a commutative ring with identity.
For nonnegative $p,m$, cap product gives the two $R$-linear maps
$H^p(X;R)\otimes_R H_m(X,B;R)\to H_{m-p}(X,B;R)$ and
$H^p(X,B;R)\otimes_R H_m(X,B;R)\to H_{m-p}(X;R)$. They are induced by evaluating the
cochain on the front face and retaining the back face. For $m<p$ both targets are zero.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.3, pp. 239–240, for the simplex formula and both relative pairings.
The negative-degree cases use the zero extension of ordinary homology. -/
def relativeCapPairings (R : Type u) [CommRing R] (X : TopCat.{u}) (B : Set X) (p m : ℕ) :
    let P := TopPair.ofSubset (X := X) B
    let reg := ModuleCat.of R R
    let abs := (TopCat.toSSet.obj X).chainComplex reg
    let rel := (relativeSingularChainFunctor (ModuleCat.{u} R) reg).obj P
    let dc := linearHomCochainComplexFunctor R (ModuleCat.{u} R) reg
    ((dc.obj (op abs)).homology p ⊗ rel.homology m ⟶
      (relativeSingularHomologyIntFunctor (ModuleCat.{u} R) reg ((m : ℤ) - p)).obj P) ×
    ((dc.obj (op rel)).homology p ⊗ rel.homology m ⟶
      (singularHomologyIntFunctor (ModuleCat.{u} R) reg ((m : ℤ) - p)).obj X) :=
  pairAt (R := R) (TopPair.ofSubset (X := X) B) p m ((m : ℤ) - p) (by omega)

private lemma pairAt_coord (p q : ℕ) (j : ℤ) (he : j = (q : ℤ)) :
    let z := pairAt (R := R) P p (p + q) j (by omega)
    z.1 ≫ eqToHom (congrArg (relativeH (R := R) P) he) ≫
        ((relativeSingularHomologyNatToIntIso _ A q).app P).hom = absMap p q ∧
    z.2 ≫ eqToHom (congrArg (absoluteH (R := R) P.fst) he) ≫
        ((singularHomologyNatToIntIso _ A q).app P.fst).hom = relMap p q := by
  subst j; dsimp only
  let r := (relativeSingularHomologyNatToIntIso (ModuleCat.{u} R) A q).app P
  let a := (singularHomologyNatToIntIso (ModuleCat.{u} R) A q).app P.fst
  change (absMap p q ≫ r.inv) ≫ 𝟙 _ ≫ r.hom = _ ∧
    (relMap p q ≫ a.inv) ≫ 𝟙 _ ≫ a.hom = _
  constructor
  · rw [Category.id_comp]; exact (Category.assoc _ _ _).trans
      ((congrArg (absMap p q ≫ ·) r.inv_hom_id).trans (Category.comp_id _))
  · rw [Category.id_comp]; exact (Category.assoc _ _ _).trans
      ((congrArg (relMap p q ≫ ·) a.inv_hom_id).trans (Category.comp_id _))

/-- **Comparison of relative cap pairings in nonnegative degree.**
For a pair $(X,B)$, a commutative ring $R$ with identity and $p,q\ge 0$, identify the
homology groups in integer degree $(p+q)-p$ with those in ordinary degree $q$. Both cap
pairings then coincide with the maps induced on classes by the corresponding chain pairings.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.3, p. 240, for the maps induced on classes. The comparison with the
zero-extended grading is our indexing convention. -/
theorem relativeCapPairings_ofNat (R : Type u) [CommRing R] (X : TopCat.{u}) (B : Set X) (p q : ℕ) :
    let P := TopPair.ofSubset (X := X) B
    let z := relativeCapPairings R X B p (p + q)
    let e : ((p + q : ℕ) : ℤ) - p = q := by omega
    z.1 ≫ eqToHom (congrArg (fun i => (relativeSingularHomologyIntFunctor (ModuleCat.{u} R)
      (ModuleCat.of R R) i).obj P) e) ≫ ((relativeSingularHomologyNatToIntIso _ (ModuleCat.of R R)
        q).app P).hom = (absoluteCochainPairing R P).pairHomology p q ∧
    z.2 ≫ eqToHom (congrArg (fun i => (singularHomologyIntFunctor (ModuleCat.{u} R)
      (ModuleCat.of R R) i).obj X) e) ≫ ((singularHomologyNatToIntIso _ (ModuleCat.of R R)
        q).app X).hom = (relativeCochainPairing R P).pairHomology p q :=
  pairAt_coord (R := R) (TopPair.ofSubset (X := X) B) p q _ (by omega)

/-- **Relative cap pairings with negative output degree.**
For a pair $(X,B)$ and a commutative ring $R$ with identity, both cap pairings on degree-$m$
relative homology with degree-$p$ cohomology are zero when $m<p$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.3, p. 240, for the relative cap pairings; the vanishing here is
derived by extending ordinary singular homology by zero below degree zero. -/
theorem relativeCapPairings_of_lt (R : Type u) [CommRing R] (X : TopCat.{u}) (B : Set X)
    {m p : ℕ} (h : m < p) : relativeCapPairings R X B p m = (0, 0) := by
  apply Prod.ext
  · exact (isZero_relativeSingularHomologyIntFunctor_of_neg _ (ModuleCat.of R R) _
      (by omega) (TopPair.ofSubset (X := X) B)).eq_of_tgt ..
  · exact (isZero_singularHomologyIntFunctor_of_neg _ (ModuleCat.of R R) _
      (by omega) X).eq_of_tgt ..

end AlgebraicTopology.SingularCap.Relative
