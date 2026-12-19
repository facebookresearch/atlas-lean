/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.GroupTheory.GroupAction.Basic
import MathlibExt.Topology.Covering.DeckTransformations

/-!
# Conjugacy of the fundamental groups of a covering at different points of a fibre

Given a loop class at `x`, the image subgroup at the endpoint of its lift is the conjugate of
the image subgroup at the starting point. A path in the total space between two points over `x`
gives the conjugating loop by projection. If the total space is path-connected, the subgroups
obtained by varying the point over `x` are exactly the conjugates of any one of them.

Here a product `g * h` traverses `h` first, so that monodromy acts on the left. The formula for
moving along `g` is thus conjugation by `g`. Hatcher multiplies loops in traversal order and
writes the same transport with `g⁻¹` on the left instead.

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), §1.3, proof of
  Theorem 1.38, pp. 67–68, and proof of Proposition 1.39, p. 71. Page numbers here are those
  of that edition.
-/

public section

open Set Topology FundamentalGroup

namespace IsCoveringMap

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] {p : E → X}
  (hp : IsCoveringMap p) {x : X}

private noncomputable abbrev imageSubgroup (e : p ⁻¹' {x}) :=
  (mapOfEq ⟨p, hp.continuous⟩ e.2).range

/-- **Conjugation at the endpoint of a lifted loop.** Let $p:E\to X$ be a covering map and let
$e\in p^{-1}(x)$. For any $z$ over $x$, put $H_z=p_*\pi_1(E,z)\le\pi_1(X,x)$. For a loop class
$g\in\pi_1(X,x)$, let $e'$ be the endpoint of its lift starting at $e$. Using the convention
that $ab$ traverses $b$ first and then $a$, the subgroup at the endpoint is $H_{e'}=gH_eg^{-1}$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=76),
online edition, §1.3, proof of Theorem 1.38, pp. 67–68; see also the proof of Proposition 1.39,
p. 71, for path-connected total space and path-connected, locally path-connected base. -/
theorem range_mapOfEq_monodromy (e : p ⁻¹' {x}) (g : FundamentalGroup X x) :
    (mapOfEq ⟨p, hp.continuous⟩ (hp.monodromy g.asHom e).2).range =
      (mapOfEq ⟨p, hp.continuous⟩ e.2).range.map (MulAut.conj g).toMonoidHom := by
  let := hp.fundamentalGroupMulAction x
  have stab (z : p ⁻¹' {x}) :
      imageSubgroup hp z = MulAction.stabilizer (FundamentalGroup X x) z := by
    ext a
    exact hp.mem_range_mapOfEq_iff_monodromy_eq z a
  change imageSubgroup hp (g • e) = (imageSubgroup hp e).map _
  rw [stab, stab, MulAction.stabilizer_smul_eq_stabilizer_map_conj]

/-- **The conjugator from a path between two lifts of a basepoint.** Let $p:E\to X$ be a
covering map, $e,f\in p^{-1}(x)$, and $c$ a path in $E$ from $e$ to $f$. Write $g=[p\circ c]$
for the projected loop class at $x$, multiplying based loops so that the right factor is
traversed first. The images of the fundamental groups at the two endpoints satisfy

$$
p_*\pi_1(E,f)=g\,p_*\pi_1(E,e)\,g^{-1}
$$

as subgroups of $\pi_1(X,x)$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=76),
online edition, §1.3, proof of Theorem 1.38, pp. 67–68; see also the proof of Proposition 1.39,
p. 71, for path-connected total space and path-connected, locally path-connected base. -/
theorem range_mapOfEq_of_fiberPath (e f : p ⁻¹' {x}) (c : Path e.val f.val) :
    let g : FundamentalGroup X x := .fromPath (.mk ((c.map hp.continuous).cast e.2.symm f.2.symm))
    (mapOfEq ⟨p, hp.continuous⟩ f.2).range =
      (mapOfEq ⟨p, hp.continuous⟩ e.2).range.map (MulAut.conj g).toMonoidHom := by
  let g : FundamentalGroup X x := .fromPath (.mk ((c.map hp.continuous).cast e.2.symm f.2.symm))
  have he : hp.monodromy g.asHom e = f := by
    apply hp.monodromy_eq_of_map_eq (.mk c)
    change (Path.Homotopic.Quotient.mk c).map ⟨p, hp.continuous⟩ =
      (Path.Homotopic.Quotient.mk _).cast e.2 f.2
    simp only [← Path.Homotopic.Quotient.mk_map]
    congr 1
  change imageSubgroup hp f = (imageSubgroup hp e).map (MulAut.conj g).toMonoidHom
  rw [← he]
  exact hp.range_mapOfEq_monodromy e g

/-- **The image subgroups over a fibre form a conjugacy class.** Let $p:E\to X$ be a covering
map with $E$ path-connected and choose $e$ over $x$. Write $H_z$ for the image of
$p_*:\pi_1(E,z)\to\pi_1(X,x)$ at each point $z$ over $x$. Then the set of all $H_z$ is
exactly the set of conjugates $gH_eg^{-1}$ as $g$ ranges over $\pi_1(X,x)$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=76),
online edition, §1.3, proof of Theorem 1.38, pp. 67–68; see also the proof of Proposition 1.39,
p. 71, for path-connected total space and path-connected, locally path-connected base. -/
theorem fiber_ranges_eq_conjugates [PathConnectedSpace E] (e : p ⁻¹' {x}) :
    Set.range (fun f : p ⁻¹' {x} ↦ (mapOfEq ⟨p, hp.continuous⟩ f.2).range) =
      Set.range (fun g : FundamentalGroup X x ↦
        (mapOfEq ⟨p, hp.continuous⟩ e.2).range.map (MulAut.conj g).toMonoidHom) := by
  ext K
  constructor
  · rintro ⟨f, rfl⟩
    obtain ⟨g, hg⟩ := hp.exists_monodromy_eq e f
    refine ⟨.fromPath g, ?_⟩
    rw [← hg]
    exact (hp.range_mapOfEq_monodromy e (.fromPath g)).symm
  · rintro ⟨g, rfl⟩
    exact ⟨hp.monodromy g.asHom e, hp.range_mapOfEq_monodromy e g⟩

end IsCoveringMap
