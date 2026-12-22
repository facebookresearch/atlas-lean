/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.BasedCWComplex
public import Mathlib.Topology.Homotopy.HomotopyGroup
import MathlibExt.Topology.Compactness.CompactlyGeneratedProduct
import MathlibExt.Topology.Convenient.ProperQuotientProduct
import MathlibExt.Topology.Homotopy.CubeBoundarySphere

/-!
# The suspension-loop bijection on based homotopy classes

Currying along a cylinder quotient sends based maps to families of loops. To descend to
homotopy classes we apply the same correspondence to each time slice of a homotopy. In the
reverse direction, local compactness of the time interval guarantees joint continuity after
passing to the quotient. For the circle smash product we use the one-dimensional cube
presentation of the sphere.
-/

public noncomputable section

open Topology ContinuousMap
open scoped unitInterval

universe u

namespace ContinuousMap

variable {X S K : Type*} [TopologicalSpace X] [TopologicalSpace S] [TopologicalSpace K]

/-- Based continuous maps from $(X,x)$ to $(K,k)$ modulo homotopies fixed at $x$. -/
abbrev BasedHomotopyClasses (x : X) (k : K) :=
  Quotient (Setoid.comap (fun f : {f : C(X, K) // f x = k} ↦ f.val)
    (Setoid.mk _ (HomotopicRel.equivalence (S := {x}))))

/-- A transformation of based maps that preserves jointly continuous families over the
unit interval carries based homotopic maps to based homotopic maps. -/
theorem homotopicRel_of_map_family {Y : Type*} [TopologicalSpace Y] {x : X} {s : S} {k : K} {y : Y}
    (e : {f : C(X, K) // f x = k} → {g : C(S, Y) // g s = y})
    (he : ∀ F : I → {f : C(X, K) // f x = k}, Continuous (fun p : I × X ↦ (F p.1).val p.2) →
      Continuous (fun p : I × S ↦ (e (F p.1)).val p.2))
    {f g : {f : C(X, K) // f x = k}} (h : f.val.HomotopicRel g.val {x}) :
    (e f).val.HomotopicRel (e g).val {s} := by
  obtain ⟨H⟩ := h
  let F (t : I) : {f : C(X, K) // f x = k} :=
    ⟨H.toHomotopy.curry t, (H.eq_fst t rfl).trans f.2⟩
  have h₀ : F 0 = f := Subtype.ext (ContinuousMap.ext H.apply_zero)
  have h₁ : F 1 = g := Subtype.ext (ContinuousMap.ext H.apply_one)
  refine ⟨{ toFun := fun p ↦ (e (F p.1)).val p.2
            continuous_toFun := he F H.continuous
            map_zero_left := fun z ↦ congrArg (fun a ↦ (e a).val z) h₀
            map_one_left := fun z ↦ congrArg (fun a ↦ (e a).val z) h₁
            prop' := ?_ }⟩
  rintro t _ rfl
  exact (e (F t)).2.trans (e f).2.symm

/-- Let $I=[0,1]$. Suppose $q:I\times X\to S$ is a quotient map collapsing both ends and
$I\times\{x\}$ to $s$, with every other fibre a singleton. For any pointed target $(K,k)$,
currying $f(q(t,z))$ in $t$ gives a bijection from based homotopy classes $(S,s)\to(K,k)$
to based homotopy classes from $(X,x)$ into the compact-open loop space at $k$, pointed at
the constant loop. -/
@[expose] def suspensionLoopEquivOfQuotient (x : X) (s : S) (k : K) (q : C(I × X, S))
    (hq : IsQuotientMap q) (hb : ∀ t z, q (t, z) = s ↔ t = 0 ∨ t = 1 ∨ z = x)
    (hi : ∀ a b, q a = q b → a = b ∨ q a = s) :
    BasedHomotopyClasses s k ≃ BasedHomotopyClasses x (Path.refl k) := by
  let curryMap (f : {f : C(S, K) // f s = k}) : {g : C(X, Path k k) // g x = Path.refl k} :=
    ⟨⟨fun z ↦ {
        toFun := fun t ↦ f.val (q (t, z))
        continuous_toFun := (f.val.continuous.comp q.continuous).comp
          (continuous_id.prodMk continuous_const)
        source' := (congrArg f.val ((hb 0 z).mpr (.inl rfl))).trans f.2
        target' := (congrArg f.val ((hb 1 z).mpr (.inr (.inl rfl)))).trans f.2 },
      Path.continuous_uncurry_iff.mp ((f.val.continuous.comp q.continuous).comp continuous_swap)⟩,
      Path.ext (funext fun t ↦ (congrArg f.val ((hb t x).mpr (.inr (.inr rfl)))).trans f.2)⟩
  have bij : Function.Bijective curryMap := by
    constructor
    · intro f g h
      refine Subtype.ext (ContinuousMap.ext fun w ↦ ?_)
      obtain ⟨⟨t, z⟩, rfl⟩ := hq.surjective w
      exact congrArg (fun a : {g : C(X, Path k k) // g x = Path.refl k} ↦ a.val z t) h
    · intro g
      let v : C(I × X, K) := ⟨fun p ↦ g.val p.2 p.1,
        (Path.continuous_uncurry_iff.mpr g.val.continuous).comp continuous_swap⟩
      have hv (p : I × X) (h : q p = s) : v p = k := by
        change g.val p.2 p.1 = k
        rcases (hb _ _).mp h with h | h | h <;> simp [h, g.2]
      have hl : Function.FactorsThrough v q := by
        intro a b h
        rcases hi a b h with rfl | ha
        · rfl
        · exact (hv a ha).trans (hv b (h.symm.trans ha)).symm
      have eq (p : I × X) : hq.lift v hl (q p) = v p := DFunLike.congr_fun (hq.lift_comp v hl) p
      have hs := (hb 0 x).mpr (.inl rfl)
      refine ⟨⟨hq.lift v hl, ?_⟩, Subtype.ext (ContinuousMap.ext fun z ↦
        Path.ext (funext fun t ↦ eq (t, z)))⟩
      exact (congrArg (hq.lift v hl) hs.symm).trans ((eq _).trans (hv _ hs))
  let e := Equiv.ofBijective curryMap bij
  refine Quotient.congr e fun f g ↦ ?_
  constructor
  · apply homotopicRel_of_map_family e (f := f) (g := g)
    intro F hF
    exact Path.continuous_uncurry_iff.mp (hF.comp (continuous_fst.fst.prodMk
      (q.continuous.comp (continuous_snd.prodMk continuous_fst.snd))))
  · have hc (F : I → {g : C(X, Path k k) // g x = Path.refl k})
        (hF : Continuous (fun p : I × X ↦ (F p.1).val p.2)) :
        Continuous (fun p : I × S ↦ (e.symm (F p.1)).val p.2) := by
      apply hq.continuous_lift_prod_right
      apply ((Path.continuous_uncurry_iff.mpr hF).comp
        ((continuous_fst.prodMk continuous_snd.snd).prodMk continuous_snd.fst)).congr
      intro p
      exact congrArg (fun a : {g : C(X, Path k k) // g x = Path.refl k} ↦ a.val p.2.2 p.2.1)
        (e.apply_symm_apply (F p.1)).symm
    intro h
    change f.val.HomotopicRel g.val {s}
    simpa only [Equiv.symm_apply_apply] using
      homotopicRel_of_map_family e.symm hc (f := e f) (g := e g) h

end ContinuousMap

open MathlibExt.Topology.SmashProductWanted (BasedSpace smashProduct)
open BasedCWComplex (circleBasedSpace)

namespace Topology

-- Use the one-cube with its two endpoints identified at the north pole.
private theorem circleParam :
    ∃ p : I → TopCat.sphere.{u} 1, Continuous p ∧ Function.Surjective p ∧
      (∀ t, p t = circleBasedSpace.val.hom PUnit.unit ↔ t = 0 ∨ t = 1) ∧
      ∀ t r, p t = p r → t = r ∨ p t = circleBasedSpace.val.hom PUnit.unit := by
  obtain ⟨q, hq, hb, hi⟩ := Cube.exists_boundaryQuotientMap_sphere (AlgebraicTopology.northPt 1)
  let e := (Homeomorph.funUnique (Fin 1) I).symm
  have hm (t : I) : e t ∈ Cube.boundary (Fin 1) ↔ t = 0 ∨ t = 1 :=
    ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨0, h⟩⟩
  refine ⟨fun t ↦ ULift.up (q (e t)),
    Homeomorph.ulift.symm.continuous.comp (q.continuous.comp e.continuous),
    fun y ↦ ?_, fun t ↦ ?_, fun t r h ↦ ?_⟩
  · obtain ⟨t, ht⟩ := (hq.surjective.comp e.surjective) y.down
    exact ⟨t, congrArg ULift.up ht⟩
  · exact ULift.up_injective.eq_iff.trans ((hb _).trans (hm t))
  · rcases (hi _ _).mp (congrArg ULift.down h) with h | h
    · exact .inl (e.injective h)
    · exact .inr (congrArg ULift.up ((hb _).mpr h.1))

/-- **Suspension-loop bijection for based spaces.** For based compactly generated weak
Hausdorff spaces $X,K$, the based homotopy classes of maps $S^1\wedge X\to K$ correspond
bijectively to those of maps $X\to\Omega K$. The smash product uses the compactly generated
product and the circle pointed at its north pole. The loop space has the compact-open topology
and the constant loop as basepoint. This generality is derived here. -/
theorem nonempty_suspensionLoopEquiv (X K : BasedSpace.{u}) :
    Nonempty (BasedHomotopyClasses ((smashProduct.obj circleBasedSpace X).hom PUnit.unit)
      (K.val.hom PUnit.unit) ≃
      BasedHomotopyClasses (X.val.hom PUnit.unit) (Path.refl (K.val.hom PUnit.unit))) := by
  obtain ⟨p, hp, hs, hb, hi⟩ := circleParam.{u}
  have hq : IsQuotientMap (smashProduct.quotient circleBasedSpace X) := by
    let _ : CompactlyGeneratedSpace X.val.right := X.2.1
    have : CompactlyGeneratedSpace (TopCat.sphere.{u} 1 × X.val.right) :=
      uCompactlyGeneratedSpace_prod_of_locallyCompact_left
    exact ⟨⟨(smashProduct.quotient_topology _ _).trans (congrArg _
      (eq_compactlyGenerated (X := TopCat.sphere.{u} 1 × X.val.right)).symm)⟩,
      smashProduct.surjective _ _⟩
  have hp' := IsQuotientMap.prodMap_left_of_compact_to_t2 (K := X.val.right) hp hs
  have h := hq.comp hp'
  refine ⟨suspensionLoopEquivOfQuotient _ _ _ ⟨_, h.continuous⟩ h ?_ ?_⟩
  · intro t z
    apply (smashProduct.basepoint_iff circleBasedSpace X (p t, z)).trans
    change z = X.val.hom PUnit.unit ∨ p t = circleBasedSpace.val.hom PUnit.unit ↔ _
    rw [hb]; tauto
  · rintro ⟨t, z⟩ ⟨r, w⟩ he
    rcases (smashProduct.eq_iff circleBasedSpace X (p t, z) (p r, w)).mp he with he | hw
    · rcases hi t r (congrArg Prod.fst he) with htr | ht
      · exact .inl (Prod.ext htr (Prod.mk.inj he).2)
      · exact .inr ((smashProduct.basepoint_iff _ _ _).mpr (.inr ht))
    · exact .inr ((smashProduct.basepoint_iff _ _ _).mpr hw.1)

/-- **The suspension-loop identification on based homotopy classes.** Let $X$ and $K$ be
based compactly generated weak Hausdorff spaces with CW structures. There is a bijection of
sets $\langle S^1\wedge X,K\rangle\simeq\langle X,\Omega K\rangle$, where maps and homotopies
preserve basepoints. Here $S^1\wedge X$ is the reduced suspension, and the compact-open loop
space is pointed at the constant loop. The argument does not use either CW structure.

Source: [A. Hatcher, *Algebraic Topology*
(§4.3, pp. 396–397)][hatcher2022online] (not read; unverified). -/
theorem suspensionLoop_homotopyClasses (X K : BasedSpace.{u}) (_cX : TopCat.CWComplex X.val.right)
    (_cK : TopCat.CWComplex K.val.right) :
    Nonempty (BasedHomotopyClasses ((smashProduct.obj circleBasedSpace X).hom PUnit.unit)
      (K.val.hom PUnit.unit) ≃
      BasedHomotopyClasses (X.val.hom PUnit.unit) (Path.refl (K.val.hom PUnit.unit))) :=
  nonempty_suspensionLoopEquiv X K

end Topology
