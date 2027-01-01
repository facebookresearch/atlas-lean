/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Category.TopCat.Monoidal
public import Mathlib.CategoryTheory.LiftingProperties.Basic
public import Mathlib.Topology.Homotopy.Equiv
import Mathlib.Topology.Homotopy.Path

/-!
# Rectifying inverses of maps over a base

A lift of a constant base path need not be constant. To compare two lifted families,
slide their starting time to the end of the base homotopy. The two sides at the end
of this slide are themselves vertical homotopies and cannot simply be discarded.

## References

* J. P. May, *A Concise Course in Algebraic Topology*,
  [author's revised edition](https://www.math.uchicago.edu/~may/CONCISE/ConciseRevised.pdf),
  Chapter 7, §5, first proposition, p. 52, and problem (1), p. 55.
-/

public noncomputable section

open CategoryTheory ContinuousMap Set Topology
open scoped MonoidalCategory unitInterval

namespace TopCat.FibrationInverse

universe u
variable {D E B : TopCat.{u}}

private theorem liftFamily (p : E ⟶ B) (hp : ∀ W : TopCat.{u}, HasLiftingProperty (ι₀ (X := W)) p)
    {X : Type u} [TopologicalSpace X] (a : C(X, E)) (H : C(I × X, B))
    (h : ∀ x, p (a x) = H (0, x)) :
    ∃ L : C(I × X, E), (∀ x, L (0, x) = a x) ∧ ∀ t x, p (L (t, x)) = H (t, x) := by
  let W := TopCat.of X
  let start : W ⟶ E := ofHom a
  let base : W ⊗ TopCat.I ⟶ B := ofHom (H.comp
    ⟨fun z => (TopCat.I.homeomorph z.2, z.1),
      (TopCat.I.homeomorph.continuous.comp continuous_snd).prodMk continuous_fst⟩)
  have sq : CommSq start ι₀ p base := ⟨ConcreteCategory.hom_ext _ _ fun x => by
    change p (a x) = H (TopCat.I.homeomorph.{u} 0, x); simpa using h x⟩
  have := hp W
  let L := sq.lift.hom.comp (⟨fun z => (z.2, TopCat.I.homeomorph.symm z.1),
    continuous_snd.prodMk (TopCat.I.homeomorph.symm.continuous.comp continuous_fst)⟩ :
    C(I × X, (W ⊗ TopCat.I : TopCat)))
  exact ⟨L, fun x => ConcreteCategory.congr_hom sq.fac_left x,
    fun t x => ConcreteCategory.congr_hom sq.fac_right (x, TopCat.I.homeomorph.symm t)⟩

/-- **For a projection with the homotopy lifting property for every parameter space, lifted
homotopies with a common starting map and common projection have vertically homotopic endpoints.**
Two lifts of the same family of paths with the same initial values have endpoint maps
homotopic through maps lying over the endpoint of each path. Neither path-lift uniqueness
nor a stationary lifting of constant paths is required.

Source: J. P. May, *A Concise Course in Algebraic Topology*,
[author's revised edition](https://www.math.uchicago.edu/~may/CONCISE/ConciseRevised.pdf),
Chapter 7, §6, pp. 53–54, for independence of transport on fibers. The statement for a
base path varying with the parameter, without a surjectivity assumption, is derived here. -/
theorem endpoints_homotopic_over (p : E ⟶ B)
    (hp : ∀ W : TopCat.{u}, HasLiftingProperty (ι₀ (X := W)) p)
    {X : Type u} [TopologicalSpace X] {a b c : C(X, E)} (F : Homotopy a b) (G : Homotopy a c)
    (same : ∀ t x, p (F (t, x)) = p (G (t, x))) :
    b.HomotopicWith c (fun k => ∀ x, p (k x) = p (b x)) := by
  let H := p.hom.comp F.toContinuousMap
  let W := {z : (I × X) × E // p z.2 = H z.1}
  let π : C(W, I × X) := ⟨fun z => z.val.1, continuous_subtype_val.fst⟩
  let y : C(W, E) := ⟨fun z => z.val.2, continuous_subtype_val.snd⟩
  let T : C(I × W, I) := ⟨fun z => Icc.convexComb (π z.2).1 1 z.1,
    Icc.continuous_convexComb_prod.comp ((π.continuous.comp continuous_snd).fst.prodMk
      (continuous_const.prodMk continuous_fst))⟩
  let slide := H.comp (T.prodMk ((ContinuousMap.snd.comp π).comp ContinuousMap.snd))
  obtain ⟨L, initial, proj⟩ := liftFamily p hp y slide (fun w => by
    change p w.val.2 = H (Icc.convexComb w.val.1.1 1 0, w.val.1.2)
    simpa only [Icc.convexComb_zero] using w.2)
  let z : C(X, E) := ⟨fun x => L (1, ⟨(⟨0, x⟩, a x), by simp [H]⟩), by fun_prop⟩
  have leg {d : C(X, E)} (J : Homotopy a d) (hJ : ∀ t x, p (J (t, x)) = H (t, x)) :
      z.HomotopicWith d (fun k => ∀ x, p (k x) = p (b x)) := by
    let w : C(I × X, W) := ⟨fun s => ⟨(s, J s), hJ s.1 s.2⟩,
      (continuous_id.prodMk J.continuous).subtype_mk _⟩
    let stop : C(X, E) := ⟨fun x => L (1, w (1, x)), by fun_prop⟩
    have endproj (t : I) (v : W) : p (L (t, v)) = H (Icc.convexComb v.val.1.1 1 t, v.val.1.2) :=
      proj t v
    have move : z.HomotopicWith stop (fun k => ∀ x, p (k x) = p (b x)) :=
      ⟨{ toFun s := L (1, w s)
         continuous_toFun := L.continuous.comp (continuous_const.prodMk w.continuous)
         map_zero_left := fun x => congrArg (fun v : W => L (1, v))
           (Subtype.ext (Prod.ext (by rfl) (J.apply_zero x)))
         map_one_left := fun _ => rfl
         prop' := fun t x => by
           change p (L (1, w (t, x))) = p (b x)
           rw [endproj, Icc.convexComb_one]; exact congrArg p (F.apply_one x) }⟩
    refine move.trans (HomotopicWith.symm ⟨{
      toFun s := L (s.1, w (1, s.2))
      continuous_toFun := by fun_prop
      map_zero_left := fun x => (initial _).trans (J.apply_one x)
      map_one_left := fun _ => rfl
      prop' := ?_ }⟩)
    intro t x; change p (L (t, w (1, x))) = p (b x)
    rw [endproj]; change H (Icc.convexComb 1 1 t, x) = _
    rw [Icc.convexComb_eq]; exact congrArg p (F.apply_one x)
  exact (leg F (fun _ _ => rfl)).symm.trans (leg G (fun t x => (same t x).symm))

/-- **A prescribed homotopy right inverse can be moved over the base.**
For a map of fibrations over one base, any ordinary right inverse up to homotopy is
homotopic to a map over the base whose right-inverse homotopy is vertical. The given
forward map is unchanged.

Source: J. P. May, *A Concise Course in Algebraic Topology*,
[author's revised edition](https://www.math.uchicago.edu/~may/CONCISE/ConciseRevised.pdf),
Chapter 7, §5, first proposition, p. 52; its proof is posed as an exercise in problem (1),
p. 55. The one-sided statement for arbitrary spaces and not necessarily surjective fibrations
is derived here. -/
theorem rectify_right_inverse (p : D ⟶ B) (q : E ⟶ B)
    (hp : ∀ W : TopCat.{u}, HasLiftingProperty (ι₀ (X := W)) p)
    (hq : ∀ W : TopCat.{u}, HasLiftingProperty (ι₀ (X := W)) q)
    (f : C(D, E)) (over : ∀ x, q (f x) = p x) (g : C(E, D))
    (right : (f.comp g).Homotopic (.id E)) : ∃ k : C(E, D), g.Homotopic k ∧
      (∀ x, p (k x) = q x) ∧ (f.comp k).HomotopicWith (.id E) (fun a => ∀ x, q (a x) = q x) := by
  obtain ⟨H⟩ := right
  obtain ⟨L, hz, ht⟩ := liftFamily p hp g (q.hom.comp H.toContinuousMap) (fun x =>
    (over _).symm.trans (congrArg q (H.apply_zero x).symm))
  let k : C(E, D) := ⟨fun x => L (1, x), by fun_prop⟩
  let K : Homotopy g k :=
    { toContinuousMap := L, map_zero_left := hz, map_one_left := fun _ => rfl }
  have hk (x : E) : p (k x) = q x := (ht 1 x).trans (congrArg q (H.apply_one x))
  let J := (Homotopy.refl f).comp K
  have V := endpoints_homotopic_over q hq J H (fun t x => (over _).trans (ht t x))
  obtain ⟨V⟩ := V
  exact ⟨k, ⟨K⟩, hk, ⟨{ V with prop' := fun t x => (V.prop t x).trans ((over _).trans (hk x)) }⟩⟩

private theorem cancel_splittings {p : D ⟶ B} {q : E ⟶ B}
    (f : C(D, E)) (g : C(E, D)) (h : C(D, E))
    (hf : ∀ x, q (f x) = p x) (hg : ∀ x, p (g x) = q x) (hh : ∀ x, q (h x) = p x)
    (fg : (f.comp g).HomotopicWith (.id E) (fun k => ∀ y, q (k y) = q y))
    (gh : (g.comp h).HomotopicWith (.id D) (fun k => ∀ x, p (k x) = p x)) :
    (g.comp f).HomotopicWith (.id D) (fun k => ∀ x, p (k x) = p x) := by
  obtain ⟨A⟩ := fg; obtain ⟨K⟩ := gh
  let L := (Homotopy.refl (g.comp f)).comp K.toHomotopy.symm
  let M := (Homotopy.refl g).comp (A.toHomotopy.compContinuousMap h)
  exact ⟨((HomotopyWith.mk L (fun t x => (hg _).trans ((hf _).trans (K.prop _ x)))).trans
    (HomotopyWith.mk M (fun t x => (hg _).trans ((A.prop t _).trans (hh x))))).trans K⟩

/-- **An ordinary homotopy equivalence of fibrations has a homotopy inverse over the base.**
Let two maps to the same base have the homotopy lifting property. If a map between their
sources preserves the base and has an ordinary homotopy inverse, that inverse can be
deformed to a base-preserving inverse. Both inverse homotopies stay over the base at
every time. The original forward map does not change.

Source: J. P. May, *A Concise Course in Algebraic Topology*,
[author's revised edition](https://www.math.uchicago.edu/~may/CONCISE/ConciseRevised.pdf),
Chapter 7, §5, first proposition, p. 52; its proof is posed as an exercise in problem (1),
p. 55. The version for arbitrary topological spaces, without surjectivity of either projection
and retaining the homotopy class of a prescribed inverse, is derived here. -/
theorem rectify_inverse (p : D ⟶ B) (q : E ⟶ B)
    (hp : ∀ W : TopCat.{u}, HasLiftingProperty (ι₀ (X := W)) p)
    (hq : ∀ W : TopCat.{u}, HasLiftingProperty (ι₀ (X := W)) q)
    (f : C(D, E)) (over : ∀ x, q (f x) = p x) (g : C(E, D))
    (left : (g.comp f).Homotopic (.id D)) (right : (f.comp g).Homotopic (.id E)) :
    ∃ k : C(E, D), g.Homotopic k ∧ (∀ y, p (k y) = q y) ∧
      (k.comp f).HomotopicWith (.id D) (fun a => ∀ x, p (a x) = p x) ∧
      (f.comp k).HomotopicWith (.id E) (fun a => ∀ y, q (a y) = q y) := by
  obtain ⟨k, gk, hk, R⟩ := rectify_right_inverse p q hp hq f over g right
  have kf : (k.comp f).Homotopic (.id D) := ((gk.symm).comp (Homotopic.refl f)).trans left
  obtain ⟨h, _, hh, T⟩ := rectify_right_inverse q p hq hp k hk f kf
  exact ⟨k, gk, hk, cancel_splittings f k h over hk hh R T, R⟩

end TopCat.FibrationInverse
