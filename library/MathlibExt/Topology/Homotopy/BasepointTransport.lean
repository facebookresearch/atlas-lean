/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Homotopy.Cofibration
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.Topology.Homotopy.HSpaces
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Forgetting the basepoint of a homotopy class

Extend a path of values at the domain basepoint and read the based class at the other end.
Chronological concatenation acts on the right in Hatcher's convention. For the fundamental
group written as an endomorphism group, $h g$ traverses $g$ first, so the same transport is
a left action. Neither currying an arbitrary path in a function space with non-locally
compact domain nor choosing a preferred lift of a homotopy is necessary.

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), §4.A,
  Propositions 4A.1 and 4A.2 and Example 4A.3, pp. 421–422.
  Page numbers here are those of that edition.
-/

public noncomputable section

open Set ContinuousMap Topology
open scoped unitInterval
universe u v
namespace ContinuousMap.BasepointTransport

variable {Z : Type u} {X : Type v} [TopologicalSpace Z] [TopologicalSpace X] {z : Z} {x : X}

local notation "Rep(" z ", " x ")" => {f : C(Z, X) // f z = x}
local notation "Cl(" z ", " x ")" => Quotient (Setoid.comap (fun f : Rep(z, x) ↦ Subtype.val f)
  (Setoid.mk _ (HomotopicRel.equivalence (S := ({z} : Set Z)))))
local notation "Free" => Quotient (Setoid.mk _ (Homotopic.equivalence (X := Z) (Y := X)))

-- The loop traced at the marked point during a homotopy between two based maps.
abbrev basepointLoop {f g : Rep(z, x)} (H : f.val.Homotopy g.val) : Path x x :=
  (H.evalAt z).cast f.2.symm g.2.symm
private def loopClass {f g : Rep(z, x)} (H : f.val.Homotopy g.val) : FundamentalGroup X x :=
  FundamentalGroup.fromPath (.mk (basepointLoop H))
private theorem loop_trans {f g j : Rep(z, x)} (H : f.val.Homotopy g.val)
    (K : g.val.Homotopy j.val) :
    loopClass (f := f) (g := j) (H.trans K) = loopClass K * loopClass H := by
  have e : basepointLoop (f := f) (g := j) (H.trans K) =
      (basepointLoop H).trans (basepointLoop K) := by
    ext t; rw [Path.trans_apply]; change (H.trans K) (t, z) = _; rw [Homotopy.trans_apply]; rfl
  exact congrArg (fun q ↦ FundamentalGroup.fromPath (.mk q)) e
private theorem loop_symm {f g : Rep(z, x)} (H : f.val.Homotopy g.val) :
    loopClass (f := g) (g := f) H.symm = (loopClass H)⁻¹ := rfl
private theorem loop_rel {f g : Rep(z, x)} (H : f.val.HomotopyRel g.val {z}) :
    loopClass (f := f) (g := g) H.toHomotopy = 1 := by
  apply congrArg (fun q ↦ FundamentalGroup.fromPath (.mk q)) (a₂ := Path.refl x)
  exact Path.ext (funext fun t ↦ (H.eq_fst t (mem_singleton _)).trans f.2)

-- A nullhomotopic track can be straightened. Extend its nullhomotopy with target C(I,X);
-- the other three edges of the resulting square are all stationary at z.
private theorem straighten (hz : ({z} : Set Z).HasHomotopyExtensionProperty.{u, v})
    {f g : Rep(z, x)} (H : f.val.Homotopy g.val)
    (hH : loopClass (f := f) (g := g) H = 1) : f.val.HomotopicRel g.val {z} := by
  obtain ⟨N⟩ := Path.Homotopic.Quotient.exact (show Path.Homotopic.Quotient.mk (basepointLoop H) =
    .mk (Path.refl x) from congrArg FundamentalGroup.toPath hH)
  let paths := (H.toContinuousMap.comp prodSwap).curry
  let deform : C(I × ({z} : Set Z), C(I, X)) := N.toHomotopy.curry.comp .fst
  obtain ⟨K, h₀, hK⟩ := hz C(I, X) paths deform (by
    rintro ⟨w, hw⟩; obtain rfl : w = z := hw; exact ContinuousMap.ext (fun t ↦ N.apply_zero t))
  have coer (t s : I) : K (s, z) t = N (s, t) := DFunLike.congr_fun (hK s ⟨z, rfl⟩) t
  let endAt (t : I) : C(Z, X) := ⟨fun w ↦ K (1, w) t, (continuous_eval_const t).comp
    (K.continuous.comp (continuous_const.prodMk continuous_id))⟩
  let edge (t : I) : C(I × Z, X) := ⟨fun a ↦ K a t, (continuous_eval_const t).comp K.continuous⟩
  have left : f.val.HomotopicRel (endAt 0) {z} := ⟨{
    toContinuousMap := edge 0, map_zero_left := fun w ↦ (DFunLike.congr_fun (h₀ w) 0).trans
      (H.apply_zero w), map_one_left := fun _ ↦ rfl,
    prop' := fun s w hw ↦ (show w = z from hw) ▸ ((coer _ _).trans ((N.source s).trans f.2.symm)) }⟩
  have right : g.val.HomotopicRel (endAt 1) {z} := ⟨{
    toContinuousMap := edge 1, map_zero_left := fun w ↦ (DFunLike.congr_fun (h₀ w) 1).trans
      (H.apply_one w), map_one_left := fun _ ↦ rfl,
    prop' := fun s w hw ↦ (show w = z from hw) ▸ ((coer _ _).trans ((N.target s).trans g.2.symm)) }⟩
  apply left.trans <| HomotopicRel.trans _ right.symm
  refine ⟨{ toFun := fun sw ↦ K (1, sw.2) sw.1, continuous_toFun := continuous_eval.comp
              ((K.continuous.comp (continuous_const.prodMk continuous_snd)).prodMk continuous_fst),
            map_zero_left := fun _ ↦ rfl, map_one_left := fun _ ↦ rfl, prop' := ?_ }⟩
  intro s w hw; obtain rfl : w = z := hw
  exact (coer _ _).trans ((N.apply_one s).trans ((N.apply_one 0).symm.trans (coer _ _).symm))

private def Carries (a b : Rep(z, x)) (q : FundamentalGroup X x) : Prop :=
  ∃ H : a.val.Homotopy b.val, loopClass (f := a) (g := b) H = q
private theorem carry_rel {a b : Rep(z, x)} (h : a.val.HomotopicRel b.val {z}) : Carries a b 1 :=
  h.elim fun H ↦ ⟨H.toHomotopy, loop_rel H⟩
private theorem carry_trans {a b c : Rep(z, x)} {r s : FundamentalGroup X x}
    (h : Carries a b r) (k : Carries b c s) : Carries a c (s * r) := by
  obtain ⟨H, rfl⟩ := h; obtain ⟨K, rfl⟩ := k; exact ⟨H.trans K, loop_trans H K⟩
private theorem carry_inv {a b : Rep(z, x)} {q : FundamentalGroup X x} (h : Carries a b q) :
    Carries b a q⁻¹ := by obtain ⟨H, rfl⟩ := h; exact ⟨H.symm, loop_symm H⟩
private theorem exists_carry (hz : ({z} : Set Z).HasHomotopyExtensionProperty.{u, v})
    (a : Rep(z, x)) (q : FundamentalGroup X x) :
    ∃ b, Carries a b q := by
  obtain ⟨γ, hγ⟩ := Path.Homotopic.Quotient.mk_surjective q.toPath
  let h : C(I × ({z} : Set Z), X) := γ.toContinuousMap.comp .fst
  obtain ⟨K, h₀, hK⟩ := hz X a.val h (by
    rintro ⟨w, hw⟩; obtain rfl : w = z := hw; exact γ.source.trans a.2.symm)
  let b : Rep(z, x) := ⟨K.curry 1, (hK 1 ⟨z, rfl⟩).trans γ.target⟩
  let H : a.val.Homotopy b.val := ⟨K, h₀, fun _ ↦ rfl⟩
  refine ⟨b, H, ?_⟩
  have he : basepointLoop H = γ := Path.ext (funext fun t ↦ hK t ⟨z, rfl⟩)
  exact (congrArg (fun γ ↦ FundamentalGroup.fromPath (.mk γ)) he).trans
    (congrArg FundamentalGroup.fromPath hγ)

variable (hz : ({z} : Set Z).HasHomotopyExtensionProperty.{u, v})

-- Two extensions of the same based class along the same path class end in the same class.
include hz in
private theorem unique_end {a a' b b' : Rep(z, x)} {q : FundamentalGroup X x}
    (h : a.val.HomotopicRel a'.val {z}) (l : Carries a b q) (r : Carries a' b' q) :
    b.val.HomotopicRel b'.val {z} := by
  have e : Carries b b' 1 := by simpa using carry_trans (carry_trans (carry_inv l) (carry_rel h)) r
  obtain ⟨K, hK⟩ := e; exact straighten hz K hK

-- The expression for based classes is the quotient by homotopies fixed at z.
def along (q : FundamentalGroup X x) (a : Cl(z, x)) : Cl(z, x) :=
  Quotient.mk _ (exists_carry hz a.out q).choose

private theorem carried {a b : Rep(z, x)} {q : FundamentalGroup X x} (h : Carries a b q) :
    along hz q (Quotient.mk _ a) = Quotient.mk _ b := by
  apply Quotient.sound
  exact unique_end hz (Quotient.exact (Quotient.out_eq (show Cl(z, x) from Quotient.mk _ a)))
    (exists_carry hz _ _).choose_spec h

-- Representatives can be prescribed at both ends, not just chosen after transport.
theorem along_eq_iff (q : FundamentalGroup X x) (f g : Rep(z, x)) :
    along hz q (Quotient.mk _ f) = Quotient.mk _ g ↔
      ∃ H : f.val.Homotopy g.val, FundamentalGroup.fromPath
        (.mk (basepointLoop (f := f) (g := g) H)) = q := by
  change _ ↔ Carries f g q
  refine ⟨fun e ↦ ?_, carried hz⟩
  obtain ⟨j, hj⟩ := exists_carry hz f q
  have rel : j.val.HomotopicRel g.val {z} := Quotient.exact ((carried hz hj).symm.trans e)
  simpa using carry_trans hj (carry_rel rel)

theorem along_one (a : Cl(z, x)) : along hz 1 a = a := by
  induction a using Quotient.inductionOn with
  | h a => exact carried hz (carry_rel (HomotopicRel.refl a.val))

theorem along_mul (r s : FundamentalGroup X x) (a : Cl(z, x)) :
    along hz (r * s) a = along hz r (along hz s a) := by
  induction a using Quotient.inductionOn with | h a => ?_
  obtain ⟨b, hb⟩ := exists_carry hz a s
  obtain ⟨c, hc⟩ := exists_carry hz b r
  exact (carried hz (carry_trans hb hc)).trans
    ((congrArg (along hz r) (carried hz hb)).trans (carried hz hc)).symm

/-- **Basepoint tracks act on based homotopy classes.** Suppose the marked point of $Z$ has
the homotopy extension property. A loop at $x$ acts on based classes of maps $(Z,z)\to(X,x)$:
extend the loop to a homotopy of the given map and take the class at its other end. With
chronological concatenation this is a right action: first traversing $g$, then $h$, acts by
first transporting along $g$, then along $h$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §4.A, Proposition 4A.1, pp. 421–422, for CW complexes marked at a vertex.
Here only homotopy extension at the marked point is needed. -/
@[expose, instance_reducible] def action (x : X) : MulAction (FundamentalGroup X x) (Cl(z, x)) where
  smul := along hz
  one_smul := along_one hz
  mul_smul := along_mul hz

-- Forget the condition at z on maps and on their homotopies.
@[expose] def forget (a : Cl(z, x)) : Free := Quotient.map' Subtype.val (fun _ _ h ↦
  (show HomotopicRel _ _ {z} from h).elim fun K ↦ ⟨K.toHomotopy⟩) a

-- Used for the based and free classifications, including for unbased maps that do not
-- initially send z to x. A chosen path changes their value to x by homotopy extension.
include hz in
theorem forget_surjective [PathConnectedSpace X] (x : X) :
    Function.Surjective (forget (z := z) (x := x)) := by
  intro c; induction c using Quotient.inductionOn with | h f => ?_
  obtain ⟨γ⟩ := PathConnectedSpace.joined (f z) x
  let k : C(I × ({z} : Set Z), X) := γ.toContinuousMap.comp .fst
  obtain ⟨K, h₀, hK⟩ := hz X f k (by rintro ⟨w, hw⟩; obtain rfl : w = z := hw; exact γ.source)
  let g : Rep(z, x) := ⟨K.curry 1, (hK 1 ⟨z, rfl⟩).trans γ.target⟩
  exact ⟨Quotient.mk _ g, Quotient.sound (Homotopic.symm ⟨⟨K, h₀, fun _ ↦ rfl⟩⟩)⟩

theorem forget_eq_iff {a b : Cl(z, x)} : forget a = forget b ↔ ∃ q, along hz q b = a := by
  induction a using Quotient.inductionOn with | h f => ?_
  induction b using Quotient.inductionOn with | h g => ?_
  constructor
  · intro h
    obtain ⟨H⟩ := (show g.val.Homotopic f.val from (Quotient.exact h : f.val.Homotopic g.val).symm)
    exact ⟨_, carried hz (show Carries g f (loopClass H) from ⟨H, rfl⟩)⟩
  · rintro ⟨q, hq⟩; obtain ⟨H, _⟩ := (along_eq_iff hz q g f).mp hq
    exact Quotient.sound (show f.val.Homotopic g.val from ⟨H.symm⟩)

/-- **Free homotopy classes are orbits of based homotopy classes.**
Suppose the inclusion of the marked point $z$ in $Z$ has the homotopy extension property,
and let $(X,x)$ be path-connected. Forgetting basepoints induces a bijection from the
$\pi_1(X,x)$-orbits of based homotopy classes of maps $(Z,z)\to(X,x)$ to the free homotopy
classes of maps $Z\to X$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §4.A, Proposition 4A.2, p. 422, for a CW domain with basepoint a vertex.
Here the homotopy extension hypothesis suffices. -/
@[expose] def orbitEquiv [PathConnectedSpace X] (x : X) :
    letI := action hz x
    MulAction.orbitRel.Quotient (FundamentalGroup X x) (Cl(z, x)) ≃ Free := by
  letI := action hz x
  let φ := Quotient.lift (s := MulAction.orbitRel (FundamentalGroup X x) (Cl(z, x)))
    (forget (z := z) (x := x)) (fun a b h ↦ (forget_eq_iff hz).2 h)
  apply Equiv.ofBijective φ; constructor
  · intro a b; induction a using Quotient.inductionOn with | h a => ?_
    induction b using Quotient.inductionOn with | h b => ?_
    exact fun h ↦ Quotient.sound ((forget_eq_iff hz).1 h)
  · intro c; obtain ⟨a, h⟩ := forget_surjective hz x c; exact ⟨⟦a⟧, h⟩

-- The bijection sends an orbit to the unrestricted class of its representative.
theorem orbitEquiv_mk [PathConnectedSpace X] (f : Rep(z, x)) :
    letI := action hz x
    orbitEquiv hz x (Quotient.mk _ (Quotient.mk _ f)) = Quotient.mk _ f.val := rfl

include hz in
/-- **A simply connected target needs no basepoint condition on homotopies.** For a simply
connected space $X$, forgetting basepoints is a bijection from based homotopy classes to
free homotopy classes of maps $Z\to X$, when the point $z$ has the homotopy extension property.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §4.A, consequence after Proposition 4A.2, p. 422, for a CW domain marked at
a vertex. -/
theorem forget_bijective_of_simplyConnected [SimplyConnectedSpace X] (x : X) :
    Function.Bijective (forget (z := z) (x := x)) := by
  refine ⟨fun a b h ↦ ?_, forget_surjective hz x⟩
  obtain ⟨q, hq⟩ := (forget_eq_iff hz).mp h
  rw [Subsingleton.elim q 1, along_one] at hq; exact hq.symm

open scoped HSpaces in
/-- **Basepoint transport into an H-space is trivial.** Every loop at the unit of an H-space
acts trivially on based homotopy classes of maps into it from a space whose marked point
has the homotopy extension property. The two unit laws need only hold by based homotopies;
no associativity or inverses are required.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §4.A, Example 4A.3, p. 422, for a CW domain marked at a vertex.
Here homotopy extension at the marked point suffices. -/
theorem along_hSpace [HSpace X] (q : FundamentalGroup X (HSpace.e : X))
    (a : Cl(z, (HSpace.e : X))) : along hz q a = a := by
  induction a using Quotient.inductionOn with | h f => ?_
  obtain ⟨γ, hγ⟩ := Path.Homotopic.Quotient.mk_surjective q.toPath
  let b : Rep(z, (HSpace.e : X)) := ⟨HSpace.hmul.comp (f.val.prodMk (.const _ HSpace.e)), by
    change (f.val z ⋀ HSpace.e) = HSpace.e; rw [f.2, HSpace.hmul_e_e]⟩
  have hbf : b.val.HomotopicRel f.val {z} := by
    refine ⟨⟨HSpace.hmulE.toHomotopy.compContinuousMap f.val, ?_⟩⟩
    intro t w hw; obtain rfl : w = z := hw
    change HSpace.hmulE (t, f.val w) = f.val w ⋀ HSpace.e
    rw [f.2]; exact HSpace.hmulE.eq_fst t rfl
  let K : b.val.Homotopy b.val := {
    toFun tx := f.val tx.2 ⋀ γ tx.1
    continuous_toFun := HSpace.hmul.continuous.comp <|
      (f.val.continuous.comp continuous_snd).prodMk (γ.continuous.comp continuous_fst)
    map_zero_left := fun w ↦ congrArg (fun a ↦ f.val w ⋀ a) γ.source
    map_one_left := fun w ↦ congrArg (fun a ↦ f.val w ⋀ a) γ.target }
  have he : (basepointLoop K).Homotopic γ := by
    refine ⟨{ toFun := fun st ↦ HSpace.eHmul (st.1, γ st.2),
              continuous_toFun := HSpace.eHmul.continuous.comp
                (continuous_fst.prodMk (γ.continuous.comp continuous_snd)),
              map_zero_left := ?_, map_one_left := fun t ↦ HSpace.eHmul.apply_one _, prop' := ?_ }⟩
    · intro t; rw [HSpace.eHmul.apply_zero]; change (HSpace.e ⋀ γ t) = (f.val z ⋀ γ t)
      rw [f.2]
    · intro s t ht; change HSpace.eHmul (s, γ t) = f.val z ⋀ γ t
      rw [f.2]; apply HSpace.eHmul.eq_fst
      rcases ht with ht | ht
      · simp [show t = 0 from ht]
      · simp [show t = 1 from ht]
  have e : loopClass K = q := congrArg FundamentalGroup.fromPath ((Quotient.sound he).trans hγ)
  have hb : (Quotient.mk _ b : Cl(z, (HSpace.e : X))) = Quotient.mk _ f := Quotient.sound hbf
  rw [← hb]; exact carried hz (show Carries b b q from ⟨K, e⟩)

end ContinuousMap.BasepointTransport
