/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.Connected.PathConnected
import MathlibExt.Topology.Covering.DeckTransformations

/-!
# Monodromy orbits and components of a cover

Two points in the same fibre are joined upstairs exactly when some based loop transports one
to the other. When the base is path-connected, all path components of the total space occur
this way. Restricting the projection to the connected component of a chosen lift gives the
image subgroup equal to its monodromy stabilizer.

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), §1.3,
  Exercise 26(a)–(b), pp. 81–82; the monodromy action is described on pp. 68–69.
  Page numbers here are those of that edition.
-/

public section

open Set Topology FundamentalGroup

namespace IsCoveringMap

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] {p : E → X}
  (hp : IsCoveringMap p) {x : X}

private lemma joined_monodromy {y : X} (c : Path.Homotopic.Quotient x y) (e : p ⁻¹' {x}) :
    Joined e.val (hp.monodromy c e).val := by
  obtain ⟨γ, _⟩ := Path.Homotopic.Quotient.mk_surjective (hp.liftPathQuotient c e)
  exact ⟨γ⟩

/-- **Monodromy detects paths between points of a fibre.** For a covering map $p:E\to X$,
fix $x\in X$ and $a,b\in p^{-1}(x)$. There is a path in $E$ from $a$ to $b$ if and only if a
loop at $x$ lifts from $a$ to a path ending at $b$. In particular, this tests the orbit of $a$
under the action of $\pi_1(X,x)$ by lifting loops; no connectedness of $X$ or $E$ is assumed.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=90),
online edition, §1.3, Exercise 26(a), p. 81, stated for connected components over a connected,
locally path-connected, semilocally simply connected base. The formulation with path components
here does not require local path-connectedness or semilocal simple connectivity. -/
theorem joined_iff_exists_monodromy (a b : p ⁻¹' {x}) : Joined a.val b.val ↔
    ∃ g : FundamentalGroup X x, hp.monodromy g.asHom a = b := by
  constructor
  · rintro ⟨c⟩
    let d := (c.map hp.continuous).cast a.2.symm b.2.symm
    exact ⟨fromPath (.mk d), hp.monodromy_eq_of_map_eq (.mk c) rfl⟩
  · rintro ⟨g, rfl⟩
    exact joined_monodromy hp g.asHom a

/-- **Monodromy orbits correspond to path components of a cover.** Let $p:E\to X$ be a covering
map with $X$ path-connected and fix $x\in X$. The fundamental group $\pi_1(X,x)$ acts on the
fibre by sending a point to the endpoint of the lift of a loop from that point. The set of
orbits of this action is in bijection with the set of path components of $E$. The fibre and
the total space may both be empty.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=90),
online edition, §1.3, Exercise 26(a), p. 81, stated for connected components over a connected,
locally path-connected, semilocally simply connected base. The formulation with path components
here does not require local path-connectedness or semilocal simple connectivity. -/
noncomputable def orbitEquivZerothHomotopy [PathConnectedSpace X] (x : X) :
    let := hp.fundamentalGroupMulAction x
    MulAction.orbitRel.Quotient (FundamentalGroup X x) (p ⁻¹' {x}) ≃ ZerothHomotopy E := by
  let := hp.fundamentalGroupMulAction x
  let φ (e : p ⁻¹' {x}) := ZerothHomotopy.mk e.val
  have heq (a b : p ⁻¹' {x}) : MulAction.orbitRel (FundamentalGroup X x) _ a b ↔ φ a = φ b := by
    change (∃ g : FundamentalGroup X x, hp.monodromy g.asHom b = a) ↔ _
    rw [← hp.joined_iff_exists_monodromy b a]
    exact ⟨fun h ↦ Quotient.sound h.symm,
      fun h ↦ (show Joined a.val b.val from Quotient.exact h).symm⟩
  let F := Quotient.lift φ (fun a b ↦ (heq a b).mp)
  apply Equiv.ofBijective F
  constructor
  · rintro ⟨a⟩ ⟨b⟩ h
    exact Quotient.sound ((heq a b).mpr h)
  · rintro ⟨b⟩
    let e : p ⁻¹' {p b} := ⟨b, rfl⟩
    let c := Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath (p b) x)
    exact ⟨⟦hp.monodromy c e⟧, Quotient.sound (joined_monodromy hp c e).symm⟩

/-- **The component assigned to a monodromy orbit.** For a covering map $p:E\to X$ with
path-connected base, fix $x\in X$ and $a\in p^{-1}(x)$. Under the correspondence between
monodromy orbits in $p^{-1}(x)$ and path components of $E$, the orbit of $a$ is sent to the
path component containing $a$. Monodromy here takes endpoints of lifts of loops at $x$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=90),
online edition, §1.3, Exercise 26(a), p. 81, stated for connected components over a connected,
locally path-connected, semilocally simply connected base. The formulation with path components
here does not require local path-connectedness or semilocal simple connectivity. -/
theorem orbitEquivZerothHomotopy_mk [PathConnectedSpace X] (a : p ⁻¹' {x}) :
    let := hp.fundamentalGroupMulAction x
    hp.orbitEquivZerothHomotopy x ⟦a⟧ = ZerothHomotopy.mk a.val := by
  change ZerothHomotopy.mk a.val = ZerothHomotopy.mk a.val
  exact Eq.refl _

/-- **Image subgroup of a component of a cover.** Let $p:E\to X$ be a covering map, let $e$ be
a point over $x$, and let $C$ be the connected component of $e$ in $E$. The image of the
homomorphism $\pi_1(C,e)\to\pi_1(X,x)$ induced by the restriction of $p$ to $C$ is the
stabilizer of $e$ for monodromy: it consists of precisely the loop classes whose lifts from
$e$ return to $e$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=91),
online edition, §1.3, Exercise 26(b), pp. 81–82, for a connected, locally path-connected,
semilocally simply connected base. The subgroup equality here does not require those hypotheses. -/
theorem component_range_eq_stabilizer (e : p ⁻¹' {x}) :
    let := hp.fundamentalGroupMulAction x
    let q : C(connectedComponent e.val, X) :=
      ⟨p ∘ Subtype.val, hp.continuous.comp continuous_subtype_val⟩
    let a : connectedComponent e.val := ⟨e.val, mem_connectedComponent⟩
    (mapOfEq q (x := a) (y := x) e.2).range = MulAction.stabilizer (FundamentalGroup X x) e := by
  let := hp.fundamentalGroupMulAction x
  let q : C(connectedComponent e.val, X) :=
      ⟨p ∘ Subtype.val, hp.continuous.comp continuous_subtype_val⟩
  let a : connectedComponent e.val := ⟨e.val, mem_connectedComponent⟩
  ext γ
  change γ ∈ (mapOfEq q (x := a) e.2).range ↔ hp.monodromy γ.asHom e = e
  rw [← hp.mem_range_mapOfEq_iff_monodromy_eq]
  constructor
  · rintro ⟨d, rfl⟩
    let inc : C(connectedComponent e.val, E) := ⟨Subtype.val, continuous_subtype_val⟩
    refine ⟨map inc a d, ?_⟩
    erw [mapOfEq_apply, mapOfEq_apply, CategoryTheory.End.ext_iff]
    change ((d.asHom.map inc).map _).cast _ _ = (d.asHom.map q).cast _ _
    rw [← Path.Homotopic.Quotient.map_comp]
    rfl
  · rintro ⟨d, rfl⟩
    obtain ⟨c, hc⟩ := Path.Homotopic.Quotient.mk_surjective d.asHom
    have hr : ∀ t, c t ∈ connectedComponent e.val := by
      intro t
      exact (isPreconnected_range c.continuous).subset_connectedComponent ⟨0, c.source⟩ ⟨t, rfl⟩
    let d' : Path a a :=
      ⟨⟨fun t ↦ ⟨c t, hr t⟩, c.continuous.subtype_mk _⟩,
        Subtype.ext c.source, Subtype.ext c.target⟩
    refine ⟨fromPath (.mk d'), ?_⟩
    erw [mapOfEq_apply, mapOfEq_apply, CategoryTheory.End.ext_iff]
    change ((Path.Homotopic.Quotient.mk d').map q).cast _ _ = (d.asHom.map _).cast _ _
    rw [← hc, ← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_map]
    rfl

end IsCoveringMap
