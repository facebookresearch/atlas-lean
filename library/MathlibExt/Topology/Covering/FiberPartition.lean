/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Covering.IntermediateFactor
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.GroupTheory.GroupAction.Primitive
import MathlibExt.Topology.Covering.BasedIsomorphism
import MathlibExt.Topology.Covering.DeckTransformations
import Mathlib.Tactic

/-! # Intermediate coverings from invariant partitions of a fiber

Fix a covering over a locally path-connected base and a base point. A partition of the
chosen fiber extends to an intermediate
cover exactly when it is invariant under transport around every based loop. We transport the
relation through the base and quotient the original total space, not a universal cover. An
intermediate space must be reached surjectively from the given total space: extra components
not hit by the comparison could not be detected by its kernel. When the base is also path-connected,
refinement is the order of factorization and equivalence means isomorphism commuting
with *both* maps.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's
  online edition, §1.3, printed pp. 67–69, for the classical subgroup ordering and permutation
  description on semilocally simply connected bases. Here the starting cover may be disconnected
  and the base need not admit a universal cover. The invariant-partition construction is derived.
-/

public section

noncomputable section
open Set Function Topology

namespace CoverPartition

variable {X E : Type*} [TopologicalSpace X] [TopologicalSpace E] {p : E → X}
  (hp : IsCoveringMap p) {x₀ : X}

/-- **Monodromy-invariant partitions of a covering fiber.**

Fix a covering $p:E\to X$ and a point $x_0$ of its base. A partition of $p^{-1}(x_0)$ is
invariant if lifting any loop at $x_0$ sends two points in the same class to points in the same
class. Applying this also to the reverse loop shows that each loop permutes the classes. The
partition need not come from a subgroup acting on the total space.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author’s online edition, §1.3, pp. 67–69, for the classical subgroup ordering and permutation
description of coverings. The invariant fiber relation is used here for quotients of a specified
cover. -/
structure Invariant (p : E → X) (hp : IsCoveringMap p) (x₀ : X) extends Setoid (p ⁻¹' {x₀}) where
  stable : ∀ (g : Path.Homotopic.Quotient x₀ x₀) {a b : (p ⁻¹' {x₀})},
    r a b → r (hp.monodromy g a) (hp.monodromy g b)

variable {hp} (R : Invariant p hp x₀)
/- Record the endpoint and all return-path labels; equality of keys is a vertical setoid. -/

def transportKey (a : E) : Σ y : X, Path.Homotopic.Quotient y x₀ → Quotient R.toSetoid :=
  ⟨p a, fun γ ↦ Quotient.mk _ (hp.monodromy γ ⟨a, rfl⟩)⟩

/-- **A quotient of the total space by transported fiber classes.**

Given a cover and a monodromy-invariant partition at $x_0$, identify $a,b\in E$ only if
$p(a)=p(b)$ and lifting every path from their common image back to $x_0$ starting at $a,b$ ends
in the same class of the given partition. Give the quotient the quotient topology. If no such
return path exists, all points over that one base point are identified; distinct base points
never are.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author’s online edition, §1.3, pp. 67–69, for the classical subgroup ordering and permutation
description of coverings. The construction from an existing cover, with no universal cover
assumed, is derived here. -/
abbrev Space := Quotient (Setoid.ker (transportKey R))

def down : E → Space R := Quotient.mk _

def proj : Space R → X := Quotient.lift p fun _ _ h ↦ congrArg Sigma.fst h

theorem quotientMap : IsQuotientMap (down R) := isQuotientMap_quotient_mk'

theorem continuous_proj : Continuous (proj R) := (quotientMap R).continuous_iff.mpr hp.continuous

private lemma key_fiber {y : X} (a : (p ⁻¹' {y})) :
    transportKey R a.val = ⟨y, fun γ ↦ Quotient.mk _ (hp.monodromy γ a)⟩ := by
  rcases a with ⟨a, ha⟩; change p a = y at ha; subst y; rfl

private lemma eq_at {y : X} (a b : (p ⁻¹' {y})) :
    down R a.val = down R b.val ↔
      ∀ γ : Path.Homotopic.Quotient y x₀,
        R.r (hp.monodromy γ a) (hp.monodromy γ b) := by
  change Quotient.mk _ _ = Quotient.mk _ _ ↔ _
  rw [Quotient.eq]
  change transportKey R a.val = transportKey R b.val ↔ _
  rw [key_fiber, key_fiber]
  constructor
  · intro h γ; exact Quotient.exact (congrFun (eq_of_heq (Sigma.mk.inj h).2) γ)
  · intro h; exact congrArg (Sigma.mk y) (funext fun γ ↦ Quotient.sound (h γ))

theorem fiber_eq (a b : (p ⁻¹' {x₀})) : down R a.val = down R b.val ↔ R.r a b := by
  rw [eq_at]; constructor
  · intro h; simpa only [hp.monodromy_refl, id_eq] using h (.refl _)
  · intro h γ; exact R.stable γ h

private lemma move {y z : X} (δ : Path.Homotopic.Quotient y z) (a b : (p ⁻¹' {y})) :
    down R a.val = down R b.val →
      down R (hp.monodromy δ a).val = down R (hp.monodromy δ b).val := by
  rw [eq_at, eq_at]; intro h γ; simpa only [hp.monodromy_trans_apply] using h (δ.trans γ)

private lemma cancel {y z : X} (δ : Path.Homotopic.Quotient y z) (a : (p ⁻¹' {y})) :
    hp.monodromy δ.symm (hp.monodromy δ a) = a := by
  rw [← hp.monodromy_trans_apply, Path.Homotopic.Quotient.trans_symm, hp.monodromy_refl]; rfl

private lemma moves {y z : X} (δ : Path.Homotopic.Quotient y z) (a b : (p ⁻¹' {y})) :
    down R (hp.monodromy δ a).val = down R (hp.monodromy δ b).val ↔
      down R a.val = down R b.val := by
  refine ⟨fun h ↦ ?_, move R δ a b⟩; simpa only [cancel] using move R δ.symm _ _ h

private lemma local_chart {y : X} {I : Type*} [TopologicalSpace I] [DiscreteTopology I]
    {U V : Set X} (H : p ⁻¹' U ≃ₜ U × I) (hH : ∀ a, ((H a).1 : X) = p a.val)
    (hy : y ∈ V) (hVU : V ⊆ U) (hV : IsOpen V) (hc : IsPathConnected V) :
    IsEvenlyCovered (proj R) y (proj R ⁻¹' {y}) := by
  classical
  let v₀ : V := ⟨y, hy⟩
  let ins : V → U := Set.inclusion hVU
  let σ (i : I) (v : V) : E := H.symm (ins v, i)
  have hσ (i : I) : Continuous (σ i) := continuous_subtype_val.comp
    (H.symm.continuous.comp ((continuous_inclusion hVU).prodMk continuous_const))
  have πσ (i : I) (v : V) : p (σ i v) = v.val := by
    rw [← hH (H.symm (ins v, i)), H.apply_symm_apply]
  -- Quotient the sheet labels at the center. Path-connectedness makes this kernel independent
  -- of the point at which the two local sections are compared.
  let D := Setoid.ker (fun i : I ↦ down R (σ i v₀))
  let J := Quotient D
  let : TopologicalSpace J := ⊥; let : DiscreteTopology J := ⟨rfl⟩
  have comp (i j : I) (v : V) : down R (σ i v) = down R (σ j v) ↔ D.r i j := by
    let : PathConnectedSpace V := isPathConnected_iff_pathConnectedSpace.mp hc
    let l := PathConnectedSpace.somePath v₀ v
    let γ := l.map continuous_subtype_val
    let a (k : I) : (p ⁻¹' {y}) := ⟨σ k v₀, πσ k v₀⟩
    have endpt (k : I) : (hp.monodromy (.mk γ) (a k)).val = σ k v := by
      let g : C(unitInterval, E) := ⟨(σ k) ∘ l, (hσ k).comp l.continuous⟩
      have m := hp.monodromy_eq_apply_one (γ := γ) (e := a k) (Γ := g) (funext fun t ↦ πσ k (l t))
        (congrArg (σ k) l.source)
      exact m.trans (congrArg (σ k) l.target)
    change _ ↔ down R (a i).val = down R (a j).val
    simpa only [endpt] using moves R (.mk γ) (a i) (a j)
  let B := proj R ⁻¹' V
  let enc (v : V × J) : B := ⟨down R (σ v.2.out v.1), show p _ ∈ V by rw [πσ]; exact v.1.2⟩
  have penc (v : V × J) : proj R (enc v).val = v.1.val := πσ ..
  have ce : Continuous enc := continuous_prod_of_discrete_right.mpr fun j ↦
    ((quotientMap R).continuous.comp (hσ j.out)).subtype_mk _
  let idx (z : p ⁻¹' V) := (H ⟨z.val, hVU z.2⟩).2
  let v (z : p ⁻¹' V) : V := ⟨p z.val, z.2⟩
  have recover (z : p ⁻¹' V) : σ (idx z) (v z) = z.val := by
    let z' : p ⁻¹' U := ⟨z.val, hVU z.2⟩
    have eq : H z' = (ins (v z), idx z) := Prod.ext (Subtype.ext (hH _)) rfl
    change (H.symm (ins (v z), idx z)).val = z.val; rw [← eq, H.symm_apply_apply]
  let code (z : p ⁻¹' V) : V × J := (v z, Quotient.mk D (idx z))
  have exact_enc (z : p ⁻¹' V) : (enc (code z)).val = down R z.val := by
    change down R (σ (code z).2.out (v z)) = _
    exact ((comp _ (idx z) _).mpr (Quotient.exact (Quotient.out_eq (code z).2))).trans
      (congrArg (down R) (recover z))
  have hres := (quotientMap R).restrictPreimage_isOpen (hV.preimage (continuous_proj R))
  have hinj : Injective enc := by
    rintro ⟨v, i⟩ ⟨w, j⟩ h
    have same := congrArg (fun z : B ↦ proj R z.val) h
    obtain rfl : v = w := Subtype.ext ((penc _).symm.trans (same.trans (penc _)))
    apply congrArg (Prod.mk v)
    have rel := (comp _ _ v).mp (congrArg Subtype.val h)
    exact (Quotient.out_eq i).symm.trans ((Quotient.sound rel).trans (Quotient.out_eq j))
  have hsur : Surjective enc := by
    intro a; obtain ⟨z, rfl⟩ := hres.surjective a; exact ⟨code z, Subtype.ext (exact_enc z)⟩
  let e := Equiv.ofBijective enc ⟨hinj, hsur⟩
  -- Check continuity of the inverse after pulling it back along the restricted quotient map.
  have ci : Continuous e.symm := by
    apply hres.continuous_iff.mpr
    have ccode : Continuous code := by
      apply Continuous.prodMk ((hp.continuous.comp continuous_subtype_val).subtype_mk _)
      exact (continuous_of_discreteTopology (f := Quotient.mk D)).comp
        ((H.continuous.comp (continuous_subtype_val.subtype_mk _)).snd)
    exact ccode.congr fun z ↦ (e.eq_symm_apply.mpr (Subtype.ext (exact_enc z)))
  let T : V × J ≃ₜ B := { e with continuous_toFun := ce, continuous_invFun := ci }
  exact IsEvenlyCovered.to_isEvenlyCovered_preimage (I := J)
    ⟨inferInstance, V, hy, hV, hV.preimage (continuous_proj R), T.symm, fun z ↦
      (penc (T.symm z)).symm.trans (congrArg (fun z : B ↦ proj R z.val) (T.apply_symm_apply z))⟩

/-- **Even covering of the quotient by transported classes.**

Let $p:E\to X$ be an ordinary covering of a locally path-connected space, and choose a partition
of the fiber over $x_0$ invariant under loop transport. In the quotient of $E$ by the
transported classes, projection to $X$ is an ordinary covering. Over a path-connected open
subset of an evenly covered neighborhood the new sheet labels are the old sheet labels modulo
their equivalence relation at one point. The map from the original space onto the quotient is
also a covering.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author’s online edition, §1.3, pp. 67–69, for the classical subgroup ordering and permutation
description of coverings. The discrete quotient charts are derived here. The first leg being a
covering reuses the continuous-factor theorem, posed as an exercise in §1.3, Exercise 16, p. 80.
-/
theorem covering [LocallyPathConnectedSpace X] : IsCoveringMap (proj R) := by
  intro y; obtain ⟨hd, U, hy, hU, _, H, hH⟩ := hp y
  exact local_chart R H hH (mem_pathComponentIn_self hy) pathComponentIn_subset
    (locallyPathConnectedSpace_iff_isOpen_pathComponentIn.mp inferInstance _ _ hU)
    (isPathConnected_pathComponentIn hy)

theorem down_covering [LocallyPathConnectedSpace X] : IsCoveringMap (down R) :=
  (covering R).of_comp_of_locallyConnectedSpace
    (show IsCoveringMap (proj R ∘ down R) from hp)
    (quotientMap R).continuous

structure Tower (p : E → X) (Y : Type*) [TopologicalSpace Y] where
  upper : C(E, Y)
  onto : Surjective upper
  lower : Y → X
  covering : IsCoveringMap lower
  triangle : lower ∘ upper = p

namespace Tower

variable {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z] (T : Tower p Y) (S : Tower p Z)

protected theorem upper_covering [LocallyPathConnectedSpace X] (hp : IsCoveringMap p) :
    IsCoveringMap T.upper :=
  T.covering.of_comp_of_locallyConnectedSpace (T.triangle.symm ▸ hp) T.upper.continuous

private def sheetMap {x : X} (a : (p ⁻¹' {x})) : (T.lower ⁻¹' {x}) :=
  ⟨T.upper a, (congrFun T.triangle _).trans a.2⟩

private lemma sheet_nat {y z : X} (γ : Path.Homotopic.Quotient y z) (a : (p ⁻¹' {y})) :
    T.sheetMap (hp.monodromy γ a) = T.covering.monodromy γ (T.sheetMap a) := by
  obtain ⟨l⟩ := γ
  let g := hp.liftPath l a (l.source.trans a.2.symm)
  apply Subtype.ext
  apply Eq.symm
  apply T.covering.monodromy_eq_apply_one (γ := l) (e := T.sheetMap a) (Γ := T.upper.comp g)
  · exact funext fun t ↦ (congrFun T.triangle _).trans (congrFun (hp.liftPath_lifts ..) t)
  · exact congrArg T.upper (hp.liftPath_zero l a (l.source.trans a.2.symm))

private lemma eq_transport {y z : X} (γ : Path.Homotopic.Quotient y z) (a b : (p ⁻¹' {y})) :
    T.upper (hp.monodromy γ a).val = T.upper (hp.monodromy γ b).val ↔
      T.upper a.val = T.upper b.val := by
  change (T.sheetMap (hp.monodromy γ a)).val = (T.sheetMap (hp.monodromy γ b)).val ↔
    (T.sheetMap a).val = (T.sheetMap b).val
  rw [Subtype.ext_iff.symm, Subtype.ext_iff.symm, T.sheet_nat, T.sheet_nat]
  exact (T.covering.monodromy_bijective γ).injective.eq_iff

def partition (hp : IsCoveringMap p) (x : X) : Invariant p hp x where
  toSetoid := Setoid.ker (fun a : (p ⁻¹' {x}) ↦ T.upper a.val)
  stable γ {a b} h := (T.eq_transport γ a b).mpr h

private lemma global_refine [PathConnectedSpace X] (hp : IsCoveringMap p) (x : X)
    (h : (T.partition hp x).toSetoid ≤ (S.partition hp x).toSetoid) :
    FactorsThrough S.upper T.upper := by
  intro a b eqn
  have he : p a = p b := (congrFun T.triangle a).symm.trans
    ((congrArg T.lower eqn).trans (congrFun T.triangle b))
  let u : (p ⁻¹' {p b}) := ⟨a, he⟩
  let v : (p ⁻¹' {p b}) := ⟨b, rfl⟩
  let γ : Path.Homotopic.Quotient (p b) x := .mk (PathConnectedSpace.somePath _ _)
  exact (S.eq_transport (hp := hp) γ u v).mp (h ((T.eq_transport (hp := hp) γ u v).mpr eqn))

structure Compares (k : C(Y, Z)) : Prop where
  top_triangle : k ∘ T.upper = S.upper
  base_triangle : S.lower ∘ k = T.lower
  isCovering : IsCoveringMap k
  onto : Surjective k

theorem Compares.refines {k : C(Y, Z)} (h : Compares T S k) (hp : IsCoveringMap p) (x : X) :
    (T.partition hp x).toSetoid ≤ (S.partition hp x).toSetoid := by
  intro a b e
  exact (congrFun h.top_triangle a.val).symm.trans
    ((congrArg k e).trans (congrFun h.top_triangle b.val))

private lemma from_refine [PathConnectedSpace X] [LocallyPathConnectedSpace X]
    (hp : IsCoveringMap p) (x : X)
    (h : (T.partition hp x).toSetoid ≤ (S.partition hp x).toSetoid) :
    ∃! k : C(Y, Z), Compares T S k := by
  have H := (T.upper_covering hp).isOpenMap.isQuotientMap T.upper.continuous T.onto
  let hh := global_refine T S hp x h
  let k := H.lift S.upper hh
  have topEq (a : E) : k (T.upper a) = S.upper a := DFunLike.congr_fun (H.lift_comp S.upper hh) a
  have botEq : S.lower ∘ k = T.lower := by
    funext y; obtain ⟨a, rfl⟩ := T.onto y
    exact (congrArg S.lower (topEq a)).trans
      ((congrFun S.triangle a).trans (congrFun T.triangle a).symm)
  have cov := S.covering.of_comp_of_locallyConnectedSpace (botEq.symm ▸ T.covering) k.continuous
  refine ⟨k, ⟨funext topEq, botEq, cov, ?_⟩, ?_⟩
  · intro z; obtain ⟨a, rfl⟩ := S.onto z; exact ⟨T.upper a, topEq a⟩
  · intro l hl; ext y; obtain ⟨a, rfl⟩ := T.onto y
    exact (congrFun hl.top_triangle a).trans (topEq a).symm

/-- **Refinement of fiber partitions detects factorization of intermediate covers.**

Suppose $p:E\to X$ covers a path-connected, locally path-connected base. Consider two
factorizations through $Y$ and $Z$ with surjective continuous maps from $E$ and covering
projections to $X$. On one chosen fiber each factor determines the partition by equality of its
images. The partition for $Y$ refines the one for $Z$ if and only if there is a unique
comparison $Y\to Z$ commuting with the maps from $E$ and to $X$ and itself a surjective
covering. The upper space $E$ need not be connected.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author’s online edition, §1.3, pp. 67–69, for the classical subgroup ordering and permutation
description of coverings. The criterion in terms of the kernel on one fiber is derived here for
arbitrary given covers. -/
theorem refine_iff [PathConnectedSpace X] [LocallyPathConnectedSpace X]
    (hp : IsCoveringMap p) (x : X) :
    (T.partition hp x).toSetoid ≤ (S.partition hp x).toSetoid ↔ ∃! k : C(Y, Z), Compares T S k := by
  exact ⟨from_refine T S hp x, fun ⟨_, h, _⟩ ↦ h.refines T S hp x⟩

theorem unique_iso [PathConnectedSpace X] [LocallyPathConnectedSpace X]
    (hp : IsCoveringMap p) (x : X)
    (h : (T.partition hp x).toSetoid = (S.partition hp x).toSetoid) :
    ∃! k : Y ≃ₜ Z, k ∘ T.upper = S.upper ∧ S.lower ∘ k = T.lower := by
  obtain ⟨k, hk, _⟩ := (refine_iff T S hp x).mp h.le
  obtain ⟨l, hl, _⟩ := (refine_iff S T hp x).mp h.ge
  let e : Y ≃ₜ Z := {
    toFun := k
    invFun := l
    continuous_toFun := k.continuous
    continuous_invFun := l.continuous
    left_inv := by
      intro y; obtain ⟨a, rfl⟩ := T.onto y
      exact (congrArg l (congrFun hk.top_triangle a)).trans (congrFun hl.top_triangle a)
    right_inv := by
      intro z; obtain ⟨a, rfl⟩ := S.onto z
      exact (congrArg k (congrFun hl.top_triangle a)).trans (congrFun hk.top_triangle a) }
  refine ⟨e, ⟨hk.top_triangle, hk.base_triangle⟩, ?_⟩
  intro f hf; ext y; obtain ⟨a, rfl⟩ := T.onto y
  exact (congrFun hf.1 a).trans (congrFun hk.top_triangle a).symm

end Tower

def model [LocallyPathConnectedSpace X] : Tower p (Space R) :=
  ⟨⟨down R, (quotientMap R).continuous⟩, (quotientMap R).surjective, proj R, covering R, rfl⟩

theorem realizes [LocallyPathConnectedSpace X] :
    ((model R).partition hp x₀).toSetoid = R.toSetoid :=
  Setoid.ext fun a b ↦ fiber_eq R a b

section Primitive
open scoped Pointwise

private lemma primitive_rel {G A : Type*} [Group G] [MulAction G A] [MulAction.IsPretransitive G A]
    (a₀ : A) :
    MulAction.IsPreprimitive G A ↔ ∀ (r : Setoid A),
      (∀ (g : G) {a b}, r.r a b → r.r (g • a) (g • b)) →
        r = ⊥ ∨ r = ⊤ := by
  classical
  constructor
  · intro hp r hr
    let B (a : A) := {b | r.r a b}
    have translates (a : A) (g : G) : g • B a = B (g • a) := by
      ext z; constructor
      · rintro ⟨b, hb, rfl⟩; exact hr g hb
      · intro hz; refine ⟨g⁻¹ • z, ?_, smul_inv_smul ..⟩
        change r.r a (g⁻¹ • z)
        simpa only [inv_smul_smul] using hr g⁻¹ (show r.r (g • a) z from hz)
    have blk (a : A) : MulAction.IsBlock G (B a) := by
      apply MulAction.isBlock_iff_smul_eq_of_mem.mpr; intro g b hb hgb
      rw [translates]; have eq := r.trans (hr g hb) (r.symm hgb)
      exact Set.ext fun z ↦ ⟨r.trans (r.symm eq), r.trans eq⟩
    rcases (blk a₀).subsingleton_or_eq_univ with small | full
    · left; apply Setoid.ext; intro a b; constructor
      · intro h; obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G a a₀
        have hab : r.r a₀ (g • b) := hg ▸ hr g h
        have eq : a₀ = g • b := small (r.refl _) hab
        exact (MulAction.injective g) (hg.trans eq)
      · rintro rfl; exact r.refl _
    · right; apply Setoid.ext; intro a b; refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
      have all (v : A) : v ∈ B a₀ := full ▸ mem_univ _
      exact r.trans (r.symm (all a)) (all b)
  · intro h; apply MulAction.IsPreprimitive.of_isTrivialBlock_base a₀; intro B ha hb
    let r := Setoid.ker (fun a : A ↦ fun g : G ↦ g • a ∈ B)
    have stable (g : G) {a b : A} (hab : r.r a b) : r.r (g • a) (g • b) := by
      apply funext; intro k; simpa only [mul_smul] using congrFun hab (k * g)
    have related {a b : A} (ha' : a ∈ B) (hb' : b ∈ B) : r.r a b := by
      apply funext; intro g; apply propext
      rcases hb.smul_eq_or_disjoint g with eq | disj
      · exact iff_of_true (eq ▸ Set.smul_mem_smul_set ha') (eq ▸ Set.smul_mem_smul_set hb')
      · exact iff_of_false (fun H ↦ Set.disjoint_left.mp disj (Set.smul_mem_smul_set ha') H)
          (fun H ↦ Set.disjoint_left.mp disj (Set.smul_mem_smul_set hb') H)
    rcases h r stable with bot | top
    · left; intro a ha' b hb'; have he := related ha' hb'; rwa [bot] at he
    · right; apply eq_univ_of_forall; intro b; have he : r.r a₀ b := top ▸ trivial
      exact (Iff.of_eq (by simpa only [one_smul] using congrFun he (1 : G))).mp ha

end Primitive

theorem proj_down (a : E) : proj R (down R a) = p a := by rfl

def fiberEquiv : Quotient R.toSetoid ≃ ((proj R) ⁻¹' {x₀}) := by
  let f (a : (p ⁻¹' {x₀})) : ((proj R) ⁻¹' {x₀}) := ⟨down R a.val, a.property⟩
  let g : Quotient R.toSetoid → ((proj R) ⁻¹' {x₀}) :=
    Quotient.lift f (fun a b h ↦ Subtype.ext ((fiber_eq R a b).mpr h))
  apply Equiv.ofBijective g; constructor
  · rintro ⟨a⟩ ⟨b⟩ hab; exact Quotient.sound ((fiber_eq R a b).mp (congrArg Subtype.val hab))
  · rintro ⟨z, hz⟩; obtain ⟨a, rfl⟩ := (quotientMap R).surjective z
    exact ⟨Quotient.mk _ ⟨a, hz⟩, rfl⟩

theorem fiberEquiv_apply (a : (p ⁻¹' {x₀})) :
    (fiberEquiv R (Quotient.mk _ a)).val = down R a.val := by rfl

theorem Tower.partition_rel {Y : Type*} [TopologicalSpace Y] (T : Tower p Y) (hp : IsCoveringMap p)
    (x : X) (a b : (p ⁻¹' {x})) :
    (T.partition hp x).r a b ↔ T.upper a.val = T.upper b.val := by rfl

/-- **An intermediate cover is determined by its partition on one fiber.**

Fix an ordinary cover of a path-connected, locally path-connected base and a monodromy-invariant
partition on a chosen fiber. Every intermediate cover reached surjectively from the original
total space that induces exactly this partition is isomorphic to the quotient by transported
classes. There is exactly one such homeomorphism commuting with the upper and lower maps.
Uniqueness would be false for arbitrary homeomorphisms of the middle spaces without those
equations.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author’s online edition, §1.3, pp. 67–69, for the classical subgroup ordering and permutation
description of coverings. The uniqueness with both triangles fixed is derived here. -/
theorem model_unique [PathConnectedSpace X] [LocallyPathConnectedSpace X]
    {Y : Type*} [TopologicalSpace Y]
    (T : Tower p Y) (h : (T.partition hp x₀).toSetoid = R.toSetoid) :
    ∃! k : Space R ≃ₜ Y, k ∘ down R = T.upper ∧ T.lower ∘ k = proj R :=
  Tower.unique_iso (model R) T hp x₀ ((realizes R).trans h.symm)

private lemma transitive [PathConnectedSpace E] (hp : IsCoveringMap p) (x : X) :
    letI := hp.fundamentalGroupMulAction x
    MulAction.IsPretransitive (FundamentalGroup X x) (p ⁻¹' {x}) := by
  let := hp.fundamentalGroupMulAction x
  exact ⟨fun a b ↦ by
    obtain ⟨γ, h⟩ := hp.exists_monodromy_eq a b
    exact ⟨FundamentalGroup.fromPath γ, h⟩⟩

universe u
variable {D : Type u} [TopologicalSpace D] {P : D → X}

theorem Tower.lower_onto {Y : Type*} [TopologicalSpace Y] (T : Tower P Y)
    (onto : Surjective P) : Surjective T.lower := by
  intro x; obtain ⟨a, rfl⟩ := onto x; exact ⟨T.upper a, congrFun T.triangle a⟩

/-- **Which partitions of a fiber arise from intermediate coverings?**

An equivalence relation on a chosen fiber of an ordinary cover of a locally path-connected base
comes from an intermediate covering space if and only if it is preserved by lifting every loop
based at that fiber. The map to the intermediate space is surjective, and its kernel on the
chosen fiber is precisely the specified equivalence relation. The original cover may be
disconnected or have infinitely many sheets. Surjectivity of the original cover gives
surjectivity of the lower projection as well.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author’s online edition, §1.3, pp. 67–69, for the classical subgroup ordering and permutation
description of coverings. The criterion relative to a given cover, without semilocal simple
connectivity, is derived here. -/
theorem realization_iff [LocallyPathConnectedSpace X] (cov : IsCoveringMap P) (x : X)
    (r : Setoid (P ⁻¹' {x})) :
    (∃ (Y : Type u) (_ : TopologicalSpace Y) (T : Tower P Y),
      (T.partition cov x).toSetoid = r) ↔
    ∀ (γ : Path.Homotopic.Quotient x x) {a b}, r.r a b →
      r.r (cov.monodromy γ a) (cov.monodromy γ b) := by
  constructor
  · rintro ⟨Y, _, T, rfl⟩; exact (T.partition cov x).stable
  · intro stable
    let R : Invariant P cov x := { toSetoid := r, stable := stable }
    exact ⟨Space R, inferInstance, model R, realizes R⟩

abbrev NoProper (P : D → X) :=
  ∀ (Y : Type u) [TopologicalSpace Y] (T : Tower P Y),
    IsHomeomorph T.upper ∨ IsHomeomorph T.lower

private lemma trivial_iff {Y : Type*} [TopologicalSpace Y] [PathConnectedSpace X]
    [LocallyPathConnectedSpace X]
    (cov : IsCoveringMap P) (onto : Surjective P) (x : X) (T : Tower P Y) :
    (IsHomeomorph T.upper ∨ IsHomeomorph T.lower) ↔
      (T.partition cov x).toSetoid = ⊥ ∨ (T.partition cov x).toSetoid = ⊤ := by
  constructor
  · rintro (hf | hr)
    · left
      exact Setoid.ext fun a b ↦ ⟨fun h ↦ Subtype.ext (hf.bijective.injective h),
        by rintro rfl; rfl⟩
    · right; apply Setoid.ext; intro a b
      refine ⟨fun _ ↦ trivial, fun _ ↦ hr.bijective.injective ?_⟩
      exact (congrFun T.triangle _).trans
        (a.property.trans (b.property.symm.trans (congrFun T.triangle _).symm))
  · rintro (hd | hd)
    · left; refine ⟨T.upper.continuous, (T.upper_covering cov).isOpenMap, ?_, T.onto⟩
      let S : Tower P D := ⟨ContinuousMap.id _, surjective_id, P, cov, rfl⟩
      exact T.global_refine S cov x (hd ▸ bot_le)
    · right; refine ⟨T.covering.continuous, T.covering.isOpenMap, ?_, ?_⟩
      · intro y z eq; obtain ⟨a, rfl⟩ := T.onto y; obtain ⟨b, rfl⟩ := T.onto z
        have e : P a = P b := (congrFun T.triangle a).symm.trans (eq.trans (congrFun T.triangle b))
        let u : (P ⁻¹' {P b}) := ⟨a, e⟩
        let v : (P ⁻¹' {P b}) := ⟨b, rfl⟩
        let γ : Path.Homotopic.Quotient (P b) x := .mk (PathConnectedSpace.somePath _ _)
        apply (T.eq_transport (hp := cov) γ u v).mp
        have H : (T.partition cov x).toSetoid.r (cov.monodromy γ u) (cov.monodromy γ v) := by
          rw [hd]; trivial
        exact H
      · intro z; obtain ⟨e, rfl⟩ := onto z; exact ⟨T.upper e, congrFun T.triangle e⟩

/-- **Primitive monodromy characterizes covers with no proper intermediate factor.**

Let a connected space cover a locally path-connected base surjectively. Its monodromy on a fiber
is primitive, meaning transitive with only trivial blocks, if and only if every intermediate
factorization has one leg a homeomorphism. Both maps must respect the fixed base and total
space, and the upper map must be onto. No finite-degree or universal-cover assumption is needed;
a singleton fiber has no nontrivial partition.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author’s online edition, §1.3, pp. 67–69, for the classical subgroup ordering and permutation
description of coverings. The equivalence between topological indecomposability and primitive
monodromy is derived here. -/
theorem primitive_iff [ConnectedSpace D] [LocallyPathConnectedSpace X]
    (cov : IsCoveringMap P) (onto : Surjective P) (x : X) :
    letI := cov.fundamentalGroupMulAction x
    MulAction.IsPreprimitive (FundamentalGroup X x) (P ⁻¹' {x}) ↔ NoProper P := by
  have := cov.locallyPathConnectedSpace
  have : PathConnectedSpace D := PathConnectedSpace.of_locallyPathConnectedSpace
  let := cov.fundamentalGroupMulAction x
  have := transitive cov x
  obtain ⟨a, ha⟩ := onto x
  have : PathConnectedSpace X := onto.pathConnectedSpace cov.continuous
  rw [primitive_rel (G := FundamentalGroup X x) (⟨a, ha⟩ : (P ⁻¹' {x}))]
  constructor
  · intro h Y _ T; let R := T.partition cov x
    exact (trivial_iff cov onto x T).mpr (h R.toSetoid fun g _ _ rel ↦ R.stable g.asHom rel)
  · intro h r hr
    let R : Invariant P cov x := {
      toSetoid := r
      stable := fun γ _ _ rel ↦ hr (FundamentalGroup.fromPath γ) rel }
    have H := (trivial_iff cov onto x (model R)).mp (h _ (model R)); rwa [realizes] at H

/-- **Maximality of a sheet stabilizer detects an indecomposable covering.**

For a surjective connected cover of a locally path-connected base, suppose there is more than
one sheet over the chosen point. The stabilizer of one chosen sheet under loop transport is a
maximal proper subgroup of the fundamental group if and only if every intermediate covering has
one leg a homeomorphism. The nontrivial-fiber assumption excludes the stabilizer equal to the
entire group.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author’s online edition, §1.3, pp. 67–69, for the classical subgroup ordering and permutation
description of coverings. The conclusion uses Mathlib's block–stabilizer correspondence for a
transitive group action together with the intermediate-cover criterion. -/
theorem maximal_iff [ConnectedSpace D] [LocallyPathConnectedSpace X]
    (cov : IsCoveringMap P) (onto : Surjective P) {x : X} (a : (P ⁻¹' {x}))
    [Nontrivial (P ⁻¹' {x})] :
    letI := cov.fundamentalGroupMulAction x
    IsCoatom (MulAction.stabilizer (FundamentalGroup X x) a) ↔ NoProper P := by
  have := cov.locallyPathConnectedSpace
  have : PathConnectedSpace D := PathConnectedSpace.of_locallyPathConnectedSpace
  let := cov.fundamentalGroupMulAction x
  have := transitive cov x
  exact (MulAction.isCoatom_stabilizer_iff_preprimitive (FundamentalGroup X x) a).trans
    (primitive_iff cov onto x)

/-- **A connected covering of prime degree has no proper intermediate cover.**

For a connected surjective covering of a locally path-connected base, if the fiber over one
point has prime cardinality, every surjective intermediate factorization has one leg a
homeomorphism. This does not assert that every indecomposable covering has prime degree.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author’s online edition, §1.3, pp. 67–69, for the classical subgroup ordering and permutation
description of coverings. The topological statement is deduced using the primitivity of a
transitive action on a set of prime size. -/
theorem prime_sheets [ConnectedSpace D] [LocallyPathConnectedSpace X]
    (cov : IsCoveringMap P) (onto : Surjective P) (x : X) (h : (Nat.card (P ⁻¹' {x})).Prime) :
    NoProper P := by
  have := cov.locallyPathConnectedSpace
  have : PathConnectedSpace D := PathConnectedSpace.of_locallyPathConnectedSpace
  let := cov.fundamentalGroupMulAction x
  have := transitive cov x
  exact (primitive_iff cov onto x).mp (MulAction.IsPreprimitive.of_prime_card h)

end CoverPartition
