/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Covering.NumberOfSheets
public import Mathlib.GroupTheory.DoubleCoset
import MathlibExt.Topology.Covering.Lemmas
import MathlibExt.Topology.Covering.DeckTransformations
import Mathlib.Tactic.Group

/-! # Path components of the fiber product of two covering spaces

Use the strict fiber product, the subspace of pairs with the same image. Its common projection
has diagonal forward monodromy. With path-connected total spaces and marks above a common
point, path components are indexed by double cosets. All comparisons of components here are
bijections of sets.

## References

* O. Ya. Viro, O. A. Ivanov, N. Yu. Netsvetaev and V. M. Kharlamov, *Elementary Topology*
  ([author's copy](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf)),
  §41x, 41.Lx, printed p. 210, and Theorem 41.Wx, printed p. 211. The double-coset calculation
  for two covers is derived here, not stated in either result.
-/

noncomputable section

open Function Set FundamentalGroup Topology
open scoped unitInterval Pointwise

namespace FiberProductCover

variable {X E F : Type*} [TopologicalSpace X] [TopologicalSpace E] [TopologicalSpace F]
  {p : E → X} {q : F → X} (hp : IsCoveringMap p) (hq : IsCoveringMap q) {x : X}

private abbrev pr (p : E → X) (q : F → X) := p ∘ (Function.Pullback.fst (f := p) (g := q))
private abbrev H (e : p ⁻¹' {x}) := (mapOfEq ⟨p, hp.continuous⟩ e.property).range

private def diag : Set.diagonal X ≃ₜ X where
  toFun z := z.val.1
  invFun x := ⟨(x, x), rfl⟩
  left_inv z := Subtype.ext (Prod.ext rfl z.property)
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := (continuous_id.prodMk continuous_id).subtype_mk _

include hp hq in
/-- **The common projection of a product of covers over the same base is a covering.**

Let $p:E\to X$ and $q:F\to X$ be coverings. Give the pairs $(u,v)$ with $p(u)=q(v)$ their
subspace topology in $E\times F$. Sending each pair to its common base value gives a covering
of $X$, allowing empty fibers and without a connectedness assumption.

Source: O. Ya. Viro, O. A. Ivanov, N. Yu. Netsvetaev and V. M. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§41x, Theorem 41.Wx, printed p. 211, for a surjective covering pulled back along a map. The
common projection of two covers and its empty-fiber case are derived here. -/
public theorem common_covering : IsCoveringMap (p ∘ (Function.Pullback.fst (f := p) (g := q))) :=
  ((hp.prodMap hq).restrictPreimage (Set.diagonal X)).homeomorph_comp diag

/-- **A pair of sheets determines a marked point of the fiber product.**

For maps $p:E\to X$ and $q:F\to X$, a point over $x$ in each domain determines the point
$(u,v)$ in the product over $X$, with these two chosen coordinates.

Source: O. Ya. Viro, O. A. Ivanov, N. Yu. Netsvetaev and V. M. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§41x, Theorem 41.Wx, printed p. 211, for the subspace of pairs in the pullback construction.
The marked-pair notation for arbitrary maps is used here. -/
public abbrev sheetPair (u : p ⁻¹' {x}) (v : q ⁻¹' {x}) : Function.Pullback p q :=
  ⟨(u.val, v.val), u.property.trans v.property.symm⟩

private abbrev pairMark (u : p ⁻¹' {x}) (v : q ⁻¹' {x}) : pr p q ⁻¹' {x} :=
  ⟨sheetPair u v, u.property⟩

/-- **Transport of a pair of sheets lifts the same path in each cover.**

For two coverings of $X$, transport a marked pair of lifts of $x$ along a path class from
$x$ to $y$ using the common projection. Its two endpoint coordinates are precisely the forward
transports of the two original sheets along that same path class.

Source: O. Ya. Viro, O. A. Ivanov, N. Yu. Netsvetaev and V. M. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§41x, Theorem 41.Wx, printed p. 211, for the induced covering. The paired transport identity
is derived here. -/
public theorem monodromy_pair {y : X} (r : Path.Homotopic.Quotient x y)
    (u : p ⁻¹' {x}) (v : q ⁻¹' {x}) :
    ((common_covering hp hq).monodromy r ⟨sheetPair u v, u.property⟩).val =
      sheetPair (hp.monodromy r u) (hq.monodromy r v) := by
  obtain ⟨s⟩ := r
  let l := hp.liftPath s.toContinuousMap u.val (s.source.trans u.property.symm)
  let k := hq.liftPath s.toContinuousMap v.val (s.source.trans v.property.symm)
  let z : C(I, Function.Pullback p q) := ⟨fun t ↦ ⟨(l t, k t),
    (congrFun (hp.liftPath_lifts ..) t).trans (congrFun (hq.liftPath_lifts ..) t).symm⟩,
    (l.continuous.prodMk k.continuous).subtype_mk _⟩
  have hl : pr p q ∘ z = s := hp.liftPath_lifts ..
  have hz : z 0 = sheetPair u v :=
    Subtype.ext (Prod.ext (hp.liftPath_zero ..) (hq.liftPath_zero ..))
  exact ((common_covering hp hq).monodromy_eq_apply_one (γ := s) (e := pairMark u v)
    (Γ := z) hl hz).trans rfl

include hp hq in
private lemma joined (u u' : p ⁻¹' {x}) (v v' : q ⁻¹' {x}) :
    Joined (sheetPair u v) (sheetPair u' v') ↔ ∃ γ : FundamentalGroup X x,
      hp.monodromy γ.asHom u = u' ∧ hq.monodromy γ.asHom v = v' := by
  let h := common_covering hp hq
  constructor
  · rintro ⟨s⟩
    let r := (s.map h.continuous).cast u.property.symm u'.property.symm
    let γ := fromPath (.mk r)
    have hh := h.monodromy_eq_apply_one (γ := r) (e := pairMark u v) (Γ := s.toContinuousMap)
      rfl s.source
    have he := (monodromy_pair hp hq (.mk r) u v).symm.trans (hh.trans s.target)
    exact ⟨γ, Subtype.ext (congrArg (fun z : Function.Pullback p q ↦ z.val.1) he),
      Subtype.ext (congrArg (fun z : Function.Pullback p q ↦ z.val.2) he)⟩
  · rintro ⟨γ, hu, hv⟩
    let w := h.liftPathQuotient γ.asHom (pairMark u v)
    obtain ⟨r, _⟩ := Path.Homotopic.Quotient.mk_surjective w
    have he := monodromy_pair hp hq γ.asHom u v
    rw [hu, hv] at he
    exact ⟨r.cast rfl he.symm⟩

private abbrev rep (e : p ⁻¹' {x}) (f : q ⁻¹' {x}) (g : FundamentalGroup X x) :=
  sheetPair e (hq.monodromy g.asHom f)
private abbrev cl (e : p ⁻¹' {x}) (f : q ⁻¹' {x}) (g : FundamentalGroup X x) :=
  ZerothHomotopy.mk (rep hq e f g)

private lemma same (e : p ⁻¹' {x}) (f : q ⁻¹' {x}) (g k : FundamentalGroup X x) :
    cl hq e f g = cl hq e f k ↔ DoubleCoset.mk (H hp e) (H hq f) g =
      DoubleCoset.mk (H hp e) (H hq f) k := by
  let := hp.fundamentalGroupMulAction x
  let := hq.fundamentalGroupMulAction x
  have hj : cl hq e f g = cl hq e f k ↔ Joined (rep hq e f g) (rep hq e f k) := Quotient.eq
  rw [hj, joined hp hq, DoubleCoset.eq]
  constructor
  · rintro ⟨t, he, hf⟩
    let b := (t * g)⁻¹ * k
    have hb : b • f = f := by
      dsimp only [b]; rw [mul_smul, inv_smul_eq_iff, mul_smul]; exact hf.symm
    exact ⟨t, (hp.mem_range_mapOfEq_iff_monodromy_eq e t).mpr he, b,
      (hq.mem_range_mapOfEq_iff_monodromy_eq f b).mpr hb, by dsimp only [b]; group⟩
  · rintro ⟨t, ht, b, hb, rfl⟩
    have hbf : b • f = f := (hq.mem_range_mapOfEq_iff_monodromy_eq f b).mp hb
    refine ⟨t, (hp.mem_range_mapOfEq_iff_monodromy_eq e t).mp ht, ?_⟩
    change t • (g • f) = (t * g * b) • f
    rw [mul_smul, hbf, mul_smul]

include hp in
private lemma anyLabel [PathConnectedSpace E] [PathConnectedSpace F]
    (e : p ⁻¹' {x}) (f : q ⁻¹' {x}) : Surjective (cl hq e f) := by
  intro c
  obtain ⟨z, rfl⟩ := ZerothHomotopy.mk_surjective c
  let y := p z.val.1
  let u : p ⁻¹' {y} := ⟨z.val.1, rfl⟩
  let v : q ⁻¹' {y} := ⟨z.val.2, z.property.symm⟩
  obtain ⟨r, hu⟩ := hp.exists_monodromy_eq u e
  let v' := hq.monodromy r v
  obtain ⟨k, hk⟩ := hq.exists_monodromy_eq f v'
  let w := (common_covering hp hq).liftPathQuotient r (pairMark u v)
  obtain ⟨s, _⟩ := Path.Homotopic.Quotient.mk_surjective w
  have hpair := monodromy_pair hp hq r u v
  dsimp only [v'] at hk
  rw [hu, ← hk] at hpair
  exact ⟨fromPath k, (ZerothHomotopy.sound (s.cast rfl hpair.symm)).symm⟩

/-- **Path components of a fiber product of two covers are indexed by double cosets.**

Let $p:E\to X$ and $q:F\to X$ be coverings with path-connected total spaces, marked above
$x$. Write $G=\pi_1(X,x)$, and let $H,K$ be their respective based image subgroups. The set
$H\backslash G/K$ bijects with the path components of the strict fiber product. No normality,
finite sheet number or local path-connectedness is required.

Source: O. Ya. Viro, O. A. Ivanov, N. Yu. Netsvetaev and V. M. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§41x, 41.Lx, printed p. 210, poses the coset description of a single fiber; Theorem 41.Wx,
printed p. 211, gives the induced covering. The double-coset classification is derived here. -/
public def componentsEquiv [PathConnectedSpace E] [PathConnectedSpace F]
    (e : p ⁻¹' {x}) (f : q ⁻¹' {x}) :
    DoubleCoset.Quotient
        ((mapOfEq ⟨p, hp.continuous⟩ e.property).range : Set (FundamentalGroup X x))
        ((mapOfEq ⟨q, hq.continuous⟩ f.property).range : Set (FundamentalGroup X x)) ≃
      ZerothHomotopy (Function.Pullback p q) := by
  let phi : DoubleCoset.Quotient (H hp e : Set (FundamentalGroup X x)) (H hq f : Set _) →
      ZerothHomotopy (Function.Pullback p q) := Quotient.lift (cl hq e f) fun a b hab ↦
    (same hp hq e f a b).mpr (Quotient.sound hab)
  refine Equiv.ofBijective phi ⟨?_, ?_⟩
  · rintro ⟨a⟩ ⟨b⟩ h; exact (same hp hq e f a b).mp h
  · intro c
    obtain ⟨a, ha⟩ := anyLabel hp hq e f c
    exact ⟨DoubleCoset.mk _ _ a, ha⟩

/-- **A representative for each path component keeps the first sheet marked.**

For two marked path-connected covering spaces, the double coset $HgK$ corresponds to the
path component containing the first mark paired with the result of transporting the second mark
along $g$. At the identity this is the component containing the original marked pair.

Source: O. Ya. Viro, O. A. Ivanov, N. Yu. Netsvetaev and V. M. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§41x, 41.Lx, printed p. 210, and Theorem 41.Wx, printed p. 211, for single-cover cosets and
induced covers respectively. The double-coset normalization is derived here. -/
public theorem componentsEquiv_mk [PathConnectedSpace E] [PathConnectedSpace F]
    (e : p ⁻¹' {x}) (f : q ⁻¹' {x}) (g : FundamentalGroup X x) :
    componentsEquiv hp hq e f (DoubleCoset.mk _ _ g) =
      ZerothHomotopy.mk (sheetPair e (hq.monodromy g.asHom f)) := by exact Eq.refl _

/-- **The label of a pair of transported sheets.**

Let $H,K$ be the based image subgroups of two marked path-connected covers. Transport the
first mark by $g$ and the second by $k$, using forward monodromy with $gk$ traversing $k$
first. The path component of the resulting pair has label $Hg^{-1}kK$.

Source: O. Ya. Viro, O. A. Ivanov, N. Yu. Netsvetaev and V. M. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§41x, 41.Lx, printed p. 210, and Theorem 41.Wx, printed p. 211, for single-cover cosets and
induced coverings. The ordered relative label is derived here. -/
public theorem componentsEquiv_symm_pair [PathConnectedSpace E] [PathConnectedSpace F]
    (e : p ⁻¹' {x}) (f : q ⁻¹' {x}) (g k : FundamentalGroup X x) :
    (componentsEquiv hp hq e f).symm (ZerothHomotopy.mk
      (sheetPair (hp.monodromy g.asHom e) (hq.monodromy k.asHom f))) =
        DoubleCoset.mk _ _ (g⁻¹ * k) := by
  apply (componentsEquiv hp hq e f).injective
  rw [Equiv.apply_symm_apply, componentsEquiv_mk]
  apply Quotient.sound
  apply (joined hp hq ..).mpr
  refine ⟨g⁻¹, ?_, ?_⟩
  · let := hp.fundamentalGroupMulAction x; exact inv_smul_smul g e
  · let := hq.fundamentalGroupMulAction x; exact (mul_smul g⁻¹ k f).symm

private lemma component_range {D Y : Type*} [TopologicalSpace D] [TopologicalSpace Y]
    (d : C(D, Y)) (z : D) {y : Y} (hz : d z = y) :
    (mapOfEq (d.comp (ContinuousMap.subtypeVal (pathComponent z)))
      (x := (⟨z, mem_pathComponent_self z⟩ : pathComponent z)) hz).range =
        (mapOfEq d hz).range := by
  let a : pathComponent z := ⟨z, mem_pathComponent_self z⟩
  let inc := ContinuousMap.subtypeVal (pathComponent z)
  ext γ
  constructor
  · rintro ⟨v, rfl⟩; refine ⟨map inc a v, ?_⟩
    erw [mapOfEq_apply, mapOfEq_apply, CategoryTheory.End.ext_iff]
    change ((v.asHom.map inc).map d).cast _ _ = (v.asHom.map (d.comp inc)).cast _ _
    rw [← Path.Homotopic.Quotient.map_comp]
  · rintro ⟨v, rfl⟩
    obtain ⟨r, hr⟩ := Path.Homotopic.Quotient.mk_surjective v.asHom
    have hpath (t : I) : r t ∈ pathComponent z :=
      ⟨(r.truncate 0 t).cast (by simp [min_eq_left t.property.1]) (by simp)⟩
    let b : Path a a := ⟨⟨fun t ↦ ⟨r t, hpath t⟩, r.continuous.subtype_mk _⟩,
      Subtype.ext r.source, Subtype.ext r.target⟩
    refine ⟨fromPath (.mk b), ?_⟩
    erw [mapOfEq_apply, mapOfEq_apply, CategoryTheory.End.ext_iff]
    change ((Path.Homotopic.Quotient.mk b).map (d.comp inc)).cast _ _ = (v.asHom.map d).cast _ _
    rw [← hr, ← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_map]
    rfl

/-- **The marked subgroup of a fiber-product component is a conjugate intersection.**

For two marked coverings over $x$ with based image subgroups $H,K$, keep the first mark and
transport the second by $g$. The fundamental group of the path component through this pair has
image $H\cap gKg^{-1}$ under the common projection. In particular the original pair gives
the intersection $H\cap K$. No normality is assumed.

Source: O. Ya. Viro, O. A. Ivanov, N. Yu. Netsvetaev and V. M. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§41x, 41.Lx, printed p. 210, for marked single-cover cosets, and Theorem 41.Wx, printed p. 211,
for the induced cover. The component intersection formula is derived here. -/
public theorem mem_component_range_iff (e : p ⁻¹' {x}) (f : q ⁻¹' {x})
    (g γ : FundamentalGroup X x) :
    let z := sheetPair e (hq.monodromy g.asHom f)
    let d : C(Function.Pullback p q, X) := ⟨p ∘ Pullback.fst, (common_covering hp hq).continuous⟩
    γ ∈ (mapOfEq (d.comp (ContinuousMap.subtypeVal (pathComponent z)))
      (x := (⟨z, mem_pathComponent_self z⟩ : pathComponent z)) (y := x) e.property).range ↔
        γ ∈ (mapOfEq ⟨p, hp.continuous⟩ e.property).range ∧
          g⁻¹ * γ * g ∈ (mapOfEq ⟨q, hq.continuous⟩ f.property).range := by
  let z := rep hq e f g
  let d : C(Function.Pullback p q, X) := ⟨pr p q, (common_covering hp hq).continuous⟩
  let v := hq.monodromy g.asHom f
  let m := pairMark e v
  have hi := component_range d z (y := x) e.property
  refine Iff.trans (Iff.of_eq (congrArg (γ ∈ ·) hi)) ?_
  refine ((common_covering hp hq).mem_range_mapOfEq_iff_monodromy_eq m γ).trans ?_
  have eq := monodromy_pair hp hq γ.asHom e v
  have hfirst := hp.mem_range_mapOfEq_iff_monodromy_eq e γ
  have hsecond := hq.mem_range_mapOfEq_iff_monodromy_eq f (g⁻¹ * γ * g)
  let := hq.fundamentalGroupMulAction x
  have hs : hq.monodromy γ.asHom v = v ↔ g⁻¹ * γ * g ∈ H hq f := by
    rw [hsecond]
    change γ • (g • f) = g • f ↔ (g⁻¹ * γ * g) • f = f
    rw [mul_smul, mul_smul, inv_smul_eq_iff]
  constructor
  · intro h
    have hh := eq.symm.trans (congrArg Subtype.val h)
    exact ⟨hfirst.mpr (Subtype.ext (congrArg (fun w : Function.Pullback p q ↦ w.val.1) hh)),
      hs.mp (Subtype.ext (congrArg (fun w : Function.Pullback p q ↦ w.val.2) hh))⟩
  · rintro ⟨h, k⟩
    apply Subtype.ext
    exact eq.trans (Subtype.ext (Prod.ext (congrArg Subtype.val (hfirst.mp h))
      (congrArg Subtype.val (hs.mpr k))))

/-- **When the fiber product of two connected covers is path-connected.**

Let two covers of the same space have path-connected total spaces and marks above the same
base point. Their fiber product is path-connected precisely when every element of the based
fundamental group is a product $hk$ with $h$ in the first image subgroup and $k$ in the second.
This is the setwise product of subgroups, not the subgroup they generate together.

Source: O. Ya. Viro, O. A. Ivanov, N. Yu. Netsvetaev and V. M. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§41x, 41.Lx, printed p. 210, and Theorem 41.Wx, printed p. 211, for the single-cover and
pullback constructions. The path-connectedness test is derived here. -/
public theorem pathConnected_iff [PathConnectedSpace E] [PathConnectedSpace F]
    (e : p ⁻¹' {x}) (f : q ⁻¹' {x}) : PathConnectedSpace (Function.Pullback p q) ↔
      ((mapOfEq ⟨p, hp.continuous⟩ e.property).range : Set (FundamentalGroup X x)) *
        ((mapOfEq ⟨q, hq.continuous⟩ f.property).range : Set (FundamentalGroup X x)) = univ := by
  constructor
  · intro h; apply Set.eq_univ_of_forall; intro k
    have hh : cl hq e f 1 = cl hq e f k := Quotient.sound (PathConnectedSpace.joined _ _)
    obtain ⟨a, ha, b, hb, eq⟩ := DoubleCoset.eq.mp ((same hp hq e f 1 k).mp hh)
    exact ⟨a, ha, b, hb, by simpa using eq.symm⟩
  · intro h
    apply pathConnectedSpace_iff_eq.mpr
    refine ⟨rep hq e f 1, Set.eq_univ_of_forall fun z ↦ ?_⟩
    obtain ⟨k, hk⟩ := anyLabel hp hq e f (ZerothHomotopy.mk z)
    have hx : k ∈ (H hp e : Set (FundamentalGroup X x)) * (H hq f : Set (FundamentalGroup X x)) :=
      h.symm ▸ mem_univ k
    obtain ⟨a, ha, b, hb, eq⟩ := hx
    have hh := (same hp hq e f 1 k).mpr (DoubleCoset.eq.mpr ⟨a, ha, b, hb, by simpa using eq.symm⟩)
    exact Quotient.exact (hh.trans hk)

private def normalDouble {G : Type*} [Group G] (K : Subgroup G) [K.Normal] :
    DoubleCoset.Quotient (K : Set G) (K : Set G) ≃ G ⧸ K :=
  Quotient.congrRight fun g b ↦ by
    rw [DoubleCoset.rel_iff, QuotientGroup.leftRel_apply]
    constructor
    · rintro ⟨j, hj, k, hk, rfl⟩
      have h := K.mul_mem ((inferInstance : K.Normal).conj_mem j hj g⁻¹) hk
      simpa [mul_assoc] using h
    · intro hh; exact ⟨1, K.one_mem, g⁻¹ * b, hh, by simp⟩

/-- **Path components of a self-product with normal marked subgroup correspond to sheets.**

For a covering with path-connected total space, choose a lift $e$ of a base point. If its
based image subgroup $H$ is normal, the path components of the fiber product of the cover with
itself are in bijection with the fiber over that point. This counts components, not points of
the entire product.

Source: O. Ya. Viro, O. A. Ivanov, N. Yu. Netsvetaev and V. M. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§41x, 41.Lx, printed p. 210, and Theorem 41.Wx, printed p. 211, for single-cover cosets and
induced coverings. The component–sheet comparison for a regular self-product is derived here. -/
public def selfEquivFiber [PathConnectedSpace E] (e : p ⁻¹' {x})
    [(mapOfEq ⟨p, hp.continuous⟩ e.property).range.Normal] :
    ZerothHomotopy (Function.Pullback p p) ≃ p ⁻¹' {x} :=
  ((componentsEquiv hp hp e e).symm.trans (normalDouble (H hp e))).trans
    (hp.quotientRangeEquivFiber e)

/-- **The sheet labeling a path component of a normal self-product is relative transport.**

In the fiber product of a path-connected cover with itself, assume the marked covering subgroup
is normal. If forward transport along $g$ and $k$ gives the two coordinates of a pair, its
path component is labeled by the sheet reached from the mark along $g^{-1}k$.

Source: O. Ya. Viro, O. A. Ivanov, N. Yu. Netsvetaev and V. M. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§41x, 41.Lx, printed p. 210, and Theorem 41.Wx, printed p. 211, for the two constructions.
The relative-transport normalization for the self-product is derived here. -/
public theorem selfEquivFiber_pair [PathConnectedSpace E] (e : p ⁻¹' {x})
    [(mapOfEq ⟨p, hp.continuous⟩ e.property).range.Normal] (g k : FundamentalGroup X x) :
    selfEquivFiber hp e (ZerothHomotopy.mk
      (sheetPair (hp.monodromy g.asHom e) (hp.monodromy k.asHom e))) =
        hp.monodromy (g⁻¹ * k).asHom e := by
  change hp.quotientRangeEquivFiber e (normalDouble _ ((componentsEquiv hp hp e e).symm _)) = _
  rw [componentsEquiv_symm_pair]; exact hp.quotientRangeEquivFiber_mk e _

end FiberProductCover
