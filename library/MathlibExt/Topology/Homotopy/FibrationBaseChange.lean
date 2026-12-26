/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Category.TopCat.Limits.Pullbacks
public import Mathlib.Topology.Category.TopCat.Monoidal
public import Mathlib.CategoryTheory.LiftingProperties.Basic
public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.Topology.Homotopy.Path

/-!
# Homotopic base changes of a fibration

Both endpoint pullbacks of a fibration are equivalent over the parameter space. The comparison
runs through the pullback over the whole cylinder. Sliding along the interval need not produce
stationary lifts of constant paths: the inverse identities are homotopies, not equalities.

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), §4.3,
  Propositions 4.61–4.62 and Corollary 4.63, pp. 405–407. Page numbers here are those of
  that edition.
-/

public noncomputable section

open ContinuousMap CategoryTheory Limits Topology Set
open scoped MonoidalCategory

namespace ContinuousMap

variable {A X Y Z : Type*} [TopologicalSpace A] [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z]

/-- **Fiber homotopy equivalence over a common base.** For maps $p:X\to A$ and $q:Y\to A$,
a fiber homotopy equivalence consists of maps in both directions preserving the projection
to $A$. Each composite is homotopic to the identity through maps over $A$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §4.3, p. 406, for fiber homotopy equivalences of fibrations. The data are
defined here for arbitrary maps to the same base. -/
structure FiberHomotopyEquiv (p : C(X, A)) (q : C(Y, A)) where
  forward : C(X, Y)
  backward : C(Y, X)
  forward_over : ∀ x, q (forward x) = p x
  backward_over : ∀ y, p (backward y) = q y
  left : (backward.comp forward).HomotopicWith (.id X) (fun h ↦ ∀ x, p (h x) = p x)
  right : (forward.comp backward).HomotopicWith (.id Y) (fun h ↦ ∀ y, q (h y) = q y)

namespace FiberHomotopyEquiv
variable {p : C(X, A)} {q : C(Y, A)} {r : C(Z, A)}

def symm (e : FiberHomotopyEquiv p q) : FiberHomotopyEquiv q p :=
  ⟨e.backward, e.forward, e.backward_over, e.forward_over, e.right, e.left⟩

def toHomotopyEquiv (e : FiberHomotopyEquiv p q) : HomotopyEquiv X Y :=
  ⟨e.forward, e.backward, e.left.map (·.toHomotopy), e.right.map (·.toHomotopy)⟩

private theorem sandwich {k : C(Y, Y)} (e : FiberHomotopyEquiv p q)
    (H : k.HomotopicWith (.id Y) (fun h ↦ ∀ y, q (h y) = q y)) :
    (e.backward.comp (k.comp e.forward)).HomotopicWith (.id X) (fun h ↦ ∀ x, p (h x) = p x) := by
  obtain ⟨T⟩ := H
  apply HomotopicWith.trans (g := e.backward.comp e.forward) _ e.left
  exact ⟨{ toFun z := e.backward (T (z.1, e.forward z.2))
           continuous_toFun := by fun_prop
           map_zero_left := fun x ↦ congrArg e.backward (T.apply_zero (e.forward x))
           map_one_left := fun x ↦ congrArg e.backward (T.apply_one (e.forward x))
           prop' := fun t x ↦ (e.backward_over _).trans ((T.prop t _).trans (e.forward_over x)) }⟩

def trans (e : FiberHomotopyEquiv p q) (d : FiberHomotopyEquiv q r) : FiberHomotopyEquiv p r :=
  ⟨d.forward.comp e.forward, e.backward.comp d.backward,
    fun x ↦ (d.forward_over _).trans (e.forward_over x),
    fun x ↦ (e.backward_over _).trans (d.backward_over x), sandwich e d.left,
    sandwich d.symm e.right⟩

def ofHomeomorph (h : X ≃ₜ Y) (e : ∀ x, q (h x) = p x) : FiberHomotopyEquiv p q where
  forward := h.toContinuousMap
  backward := h.symm.toContinuousMap
  forward_over := e
  backward_over y := (e (h.symm y)).symm.trans (congrArg q (h.apply_symm_apply y))
  left := by
    rw [h.symm_comp_toContinuousMap]; exact HomotopicWith.refl _ fun _ ↦ rfl
  right := by
    rw [h.toContinuousMap_comp_symm]; exact HomotopicWith.refl _ fun _ ↦ rfl

private theorem restrictH (a : A) {T : Type*} [TopologicalSpace T] (s : C(T, A)) {k : C(T, T)}
    (H : k.HomotopicWith (.id T) (fun h ↦ ∀ t, s (h t) = s t)) :
    ∃ L : C(unitInterval × (s ⁻¹' {a}), s ⁻¹' {a}), (∀ x, (L (0, x)).val = k x) ∧
      ∀ x, L (1, x) = x := by
  obtain ⟨H⟩ := H
  let h := H.toContinuousMap.comp ((ContinuousMap.id _).prodMap (subtypeVal (s ⁻¹' {a})))
  exact ⟨⟨fun z ↦ ⟨h z, (H.prop z.1 z.2.val).trans z.2.2⟩, h.continuous.subtype_mk _⟩,
    fun x ↦ H.apply_zero x.val, fun x ↦ Subtype.ext (H.apply_one x.val)⟩

-- Restrict a fiber homotopy equivalence to any one subspace fiber.
def fiber (e : FiberHomotopyEquiv p q) (a : A) : HomotopyEquiv (p ⁻¹' {a}) (q ⁻¹' {a}) := by
  let F : C(p ⁻¹' {a}, q ⁻¹' {a}) := ⟨fun x ↦ ⟨e.forward x, (e.forward_over _).trans x.2⟩,
    (e.forward.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let G : C(q ⁻¹' {a}, p ⁻¹' {a}) := ⟨fun y ↦ ⟨e.backward y, (e.backward_over _).trans y.2⟩,
    (e.backward.continuous.comp continuous_subtype_val).subtype_mk _⟩
  refine ⟨F, G, ?_, ?_⟩
  · obtain ⟨L, h₀, h₁⟩ := restrictH a p e.left
    exact ⟨⟨L, fun x ↦ Subtype.ext (h₀ x), h₁⟩⟩
  · obtain ⟨R, g₀, g₁⟩ := restrictH a q e.right
    exact ⟨⟨R, fun x ↦ Subtype.ext (g₀ x), g₁⟩⟩

end FiberHomotopyEquiv
end ContinuousMap

namespace TopCat
universe u
variable {A B E : TopCat.{u}} (p : E ⟶ B)

namespace FibrationBaseChange

private abbrev Slice (f : A ⟶ B) := {w : A × E // f w.1 = p w.2}
private abbrev Cyl (H : C(unitInterval × A, B)) := {w : (unitInterval × A) × E // H w.1 = p w.2}
private abbrev over (f : A ⟶ B) : C(Slice p f, A) := (pullbackFst f p).hom
private abbrev cylOver (H : C(unitInterval × A, B)) : C(Cyl p H, A) :=
  ⟨fun w ↦ w.val.1.2, continuous_subtype_val.fst.snd⟩

private theorem endpoint (hf : ∀ W : TopCat.{u}, HasLiftingProperty (ι₀ (X := W)) p)
    (H : C(unitInterval × A, B)) (f : A ⟶ B) (c : unitInterval) (hc : ∀ x, H (c, x) = f x) :
    Nonempty (FiberHomotopyEquiv (over p f) (cylOver p H)) := by
  let W := TopCat.of (Cyl p H)
  let a : W ⟶ E := ofHom ⟨fun w ↦ w.val.2, continuous_subtype_val.snd⟩
  let slide (s t : unitInterval) := Icc.convexComb t c s
  let time : C(W × I, unitInterval) := ⟨fun z ↦ slide (I.homeomorph z.2) z.1.val.1.1,
    Icc.continuous_convexComb_prod.comp ((continuous_subtype_val.comp continuous_fst).fst.fst.prodMk
      (continuous_const.prodMk (I.homeomorph.continuous.comp continuous_snd)))⟩
  let b : W ⊗ I ⟶ B := ofHom (H.comp (time.prodMk ((cylOver p H).comp ContinuousMap.fst)))
  have := hf W
  have sq : CommSq a ι₀ p b := ⟨ConcreteCategory.hom_ext _ _ fun w ↦ by
    change p w.val.2 = H (slide (I.homeomorph.{u} 0) w.val.1.1, w.val.1.2)
    simp only [slide, I.homeomorph_zero, Icc.convexComb_zero]; exact w.2.symm⟩
  let L : C(unitInterval × W, E) := sq.lift.hom.comp
    ⟨fun z ↦ (z.2, I.homeomorph.symm z.1), continuous_snd.prodMk
      (I.homeomorph.symm.continuous.comp continuous_fst)⟩
  have h₀ (w : W) : L (0, w) = w.val.2 := ConcreteCategory.congr_hom sq.fac_left w
  have ht (s : unitInterval) (w : W) : p (L (s, w)) = H (slide s w.val.1.1, w.val.1.2) := by
    have e := ConcreteCategory.congr_hom sq.fac_right (w, I.homeomorph.symm s)
    change p (L (s, w)) =
      H (slide (I.homeomorph.{u} (I.homeomorph.symm s)) w.val.1.1, w.val.1.2) at e
    simpa only [I.homeomorph.apply_symm_apply] using e
  let i : C(Slice p f, Cyl p H) := ⟨fun w ↦ ⟨((c, w.val.1), w.val.2), (hc _).trans w.2⟩,
    ((continuous_const.prodMk continuous_subtype_val.fst).prodMk
      continuous_subtype_val.snd).subtype_mk _⟩
  have hEnd (w : W) : f w.val.1.2 = p (L (1, w)) := by
    simpa only [slide, Icc.convexComb_one, hc] using (ht 1 w).symm
  let r : C(Cyl p H, Slice p f) := ⟨fun w ↦ ⟨(w.val.1.2, L (1, w)), hEnd w⟩, by
    exact (continuous_subtype_val.fst.snd.prodMk
      (L.continuous.comp (continuous_const.prodMk continuous_id))).subtype_mk hEnd⟩
  have hFix (z : unitInterval × Slice p f) : f z.2.val.1 = p (L (z.1, i z.2)) := by
    simpa only [i, coe_mk, slide, Icc.convexComb_eq, hc] using (ht z.1 (i z.2)).symm
  refine ⟨⟨i, r, fun _ ↦ rfl, fun _ ↦ rfl, HomotopicWith.symm ?_, HomotopicWith.symm ?_⟩⟩
  · exact ⟨{ toFun z := ⟨(z.2.val.1, L (z.1, i z.2)), hFix z⟩
             continuous_toFun := (continuous_snd.subtype_val.fst.prodMk (L.continuous.comp
               (continuous_fst.prodMk (i.continuous.comp continuous_snd)))).subtype_mk hFix
             map_zero_left := fun w ↦ Subtype.ext (Prod.ext rfl (h₀ (i w)))
             map_one_left := fun _ ↦ rfl
             prop' := fun _ _ ↦ rfl }⟩
  · refine ⟨{ toFun z := ⟨((slide z.1 z.2.val.1.1, z.2.val.1.2), L z), (ht _ _).symm⟩
              continuous_toFun := ?_
              map_zero_left := ?_
              map_one_left := ?_
              prop' := fun _ _ ↦ rfl }⟩
    · apply Continuous.subtype_mk; apply Continuous.prodMk _ L.continuous
      apply Continuous.prodMk _ continuous_snd.subtype_val.fst.snd
      exact Icc.continuous_convexComb_prod.comp (continuous_snd.subtype_val.fst.fst.prodMk
        (continuous_const.prodMk continuous_fst))
    · intro w; apply Subtype.ext; exact Prod.ext (Prod.ext (Icc.convexComb_zero ..) rfl) (h₀ w)
    · intro w; apply Subtype.ext; exact Prod.ext (Prod.ext (Icc.convexComb_one ..) rfl) rfl

private theorem slice_compare (hp : ∀ W : TopCat.{u}, HasLiftingProperty (ι₀ (X := W)) p)
    {f g : A ⟶ B} (H : f.hom.Homotopic g.hom) :
    Nonempty (FiberHomotopyEquiv (over p f) (over p g)) := by
  obtain ⟨L⟩ := H
  obtain ⟨e⟩ := endpoint p hp L.toContinuousMap f 0 L.apply_zero
  obtain ⟨d⟩ := endpoint p hp L.toContinuousMap g 1 L.apply_one
  exact ⟨e.trans d.symm⟩

private def strictOver (f : A ⟶ B) : FiberHomotopyEquiv (pullback.fst f p).hom (over p f) :=
  FiberHomotopyEquiv.ofHomeomorph (homeoOfIso (pullbackIsoProdSubtype f p)) (fun _ ↦ rfl)

private def constProd (b : B) : Slice p (TopCat.const b : A ⟶ B) ≃ₜ A × (p ⁻¹' {b}) where
  toFun w := (w.val.1, ⟨w.val.2, w.2.symm⟩)
  invFun w := ⟨(w.1, w.2.val), w.2.2.symm⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_subtype_val.fst.prodMk (continuous_subtype_val.snd.subtype_mk _)
  continuous_invFun := (continuous_fst.prodMk continuous_snd.subtype_val).subtype_mk _

end FibrationBaseChange

open FibrationBaseChange

/-- **Pullbacks of a fibration along homotopic maps.** Let $p:E\to B$ have the homotopy lifting
property for all spaces, and let $f,g:A\to B$ be homotopic. The strict pullbacks of $p$
along $f$ and $g$ are fiber homotopy equivalent over $A$. Thus the maps in both directions,
and both homotopies witnessing that they are inverses, preserve the parameter in $A$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §4.3, Proposition 4.62, p. 406. -/
theorem nonempty_fiberHomotopyEquiv_pullback_of_homotopic
    (hp : ∀ W : TopCat.{u}, HasLiftingProperty (ι₀ (X := W)) p) {f g : A ⟶ B}
    (H : f.hom.Homotopic g.hom) :
    Nonempty (FiberHomotopyEquiv (pullback.fst f p).hom (pullback.fst g p).hom) :=
  (slice_compare p hp H).map fun e ↦ ((strictOver p f).trans e).trans (strictOver p g).symm

/-- **Fibers over points joined by a path.** If $p:E\to B$ has the homotopy lifting property
for all spaces and $b,c$ lie in the same path component of $B$, the subspace fibers
$p^{-1}(b)$ and $p^{-1}(c)$ are homotopy equivalent. No connectedness of the total space is
assumed.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §4.3, Proposition 4.61, pp. 405–406. -/
theorem nonempty_homotopyEquiv_fibers_of_joined
    (hp : ∀ W : TopCat.{u}, HasLiftingProperty (ι₀ (X := W)) p) {b c : B} (h : Joined b c) :
    Nonempty (HomotopyEquiv (p ⁻¹' {b}) (p ⁻¹' {c})) := by
  let W := TopCat.of PUnit.{u + 1}
  obtain ⟨γ⟩ := h
  have H : (TopCat.const b : W ⟶ B).hom.Homotopic (TopCat.const c).hom := ⟨γ.toHomotopyConst⟩
  obtain ⟨e⟩ := slice_compare p hp H
  let F (z : B) := ((constProd (A := W) p z).trans (Homeomorph.uniqueProd _ _)).toHomotopyEquiv
  exact ⟨((F b).symm.trans e.toHomotopyEquiv).trans (F c)⟩

/-- **A fibration over a contractible base is fiber homotopy trivial.** Suppose $B$ is
contractible, $p:E\to B$ has the homotopy lifting property for all spaces, and $b\in B$.
There is a fiber homotopy equivalence over $B$ between $E$ and $B\times p^{-1}(b)$ with
its first projection. This is an equivalence over the base, not a product homeomorphism.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §4.3, Corollary 4.63, pp. 406–407. -/
theorem nonempty_fiberHomotopyEquiv_prod_of_contractible [ContractibleSpace B]
    (hp : ∀ W : TopCat.{u}, HasLiftingProperty (ι₀ (X := W)) p) (b : B) :
    Nonempty (FiberHomotopyEquiv p.hom (ContinuousMap.fst : C(B × (p ⁻¹' {b}), B))) := by
  obtain ⟨c, hc⟩ := id_nullhomotopic B
  have H : (ContinuousMap.id B).Homotopic (ContinuousMap.const B b) := hc.trans
    (homotopic_const_iff.mpr (PathConnectedSpace.joined c b))
  obtain ⟨e⟩ := slice_compare p hp H
  let j : E ≃ₜ Slice p (𝟙 B) :=
    { toFun x := ⟨(p x, x), rfl⟩, invFun w := w.val.2
      left_inv _ := rfl, right_inv w := Subtype.ext (Prod.ext w.2.symm rfl)
      continuous_toFun := (p.hom.continuous.prodMk continuous_id).subtype_mk _
      continuous_invFun := continuous_subtype_val.snd }
  exact ⟨((FiberHomotopyEquiv.ofHomeomorph j (fun _ ↦ rfl)).trans e).trans
    (FiberHomotopyEquiv.ofHomeomorph (constProd (A := B) p b) (fun _ ↦ rfl))⟩

end TopCat
