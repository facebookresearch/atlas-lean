/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.GroupTheory.QuotientGroup.Basic
import MathlibExt.AlgebraicTopology.FundamentalGroupoid.PathTransportNaturality

/-!
# The fundamental group quotient of an orbit covering

For a covering space action on a path-connected space, the acting group is isomorphic to the
fundamental group of the orbit space modulo the image from the total space. The endpoint of a
lift determines the isomorphism on representatives. Inversion converts the opposite group
appearing in the monodromy calculation into the ordinary acting group.

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), §1.3,
  Propositions 1.39(b) and 1.40(c), pp. 71–72. Page numbers here are those of that edition.
-/

public section

open FundamentalGroup Topology Set MulOpposite

noncomputable section

namespace MulAction

variable {G E : Type*} [Group G] [TopologicalSpace E] [MulAction G E] [ContinuousConstSMul G E]

/-- **The acting group as a quotient of the fundamental group of the orbit space.**
Let $G$ act by homeomorphisms on a path-connected space $E$. Suppose every point has an open
neighbourhood whose translates by distinct elements of $G$ are disjoint. Let $p:E\to E/G$ be
the orbit projection to the quotient space, fix $e\in E$, and set $H=p_*\pi_1(E,e)$ inside
$\pi_1(E/G,p(e))$. Then $H$ is normal and there is a group isomorphism

$$
\varphi:G\;\cong\;\pi_1(E/G,p(e))/H.
$$

Multiply loop classes by traversing the right factor first. For every $g\in G$ and every path
$c$ in $E$ from $e$ to $g\cdot e$, $p\circ c$ is a loop and $\varphi(g)$ is the inverse of the
coset of its class.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=81),
online edition, §1.3, Proposition 1.40(c), p. 72, for path-connected and locally path-connected
$E$; see Proposition 1.39(b) and its proof, p. 71, for the endpoint description with loop
products in traversal order. The formulation here does not require local path-connectedness. -/
theorem exists_orbitProjection_quotientEquiv [PathConnectedSpace E] (e : E)
    (hU : ∀ y : E, ∃ U : Set E, IsOpen U ∧ y ∈ U ∧
      Pairwise (fun g h : G ↦ Disjoint ((g • ·) '' U) ((h • ·) '' U))) :
    let p : C(E, orbitRel.Quotient G E) := ⟨Quotient.mk _, isQuotientMap_quotient_mk'.continuous⟩
    let H := (map p e).range
    ∃ _ : H.Normal, ∃ φ : G ≃* (FundamentalGroup (orbitRel.Quotient G E) (p e) ⧸ H),
      ∀ (g : G) (c : Path e (g • e)),
        φ g = (QuotientGroup.mk (fromPath (.mk ((c.map p.continuous).cast rfl
          (orbitRel.Quotient.quotient_smul_eq (g := g) (a := e)).symm))))⁻¹ := by
  let p : C(E, orbitRel.Quotient G E) := ⟨Quotient.mk _, isQuotientMap_quotient_mk'.continuous⟩
  have hp : IsQuotientCoveringMap p G :=
    { toIsQuotientMap := isQuotientMap_quotient_mk'
      apply_eq_iff_mem_orbit := Quotient.eq''
      disjoint := fun y ↦ by
        obtain ⟨U, ho, hy, hd⟩ := hU y
        refine ⟨U, ho.mem_nhds hy, fun g ⟨z, hz, hz'⟩ ↦ ?_⟩
        by_contra hg
        exact Set.disjoint_left.mp (hd hg) hz ⟨z, hz', one_smul G z⟩ }
  let b : p ⁻¹' {p e} := ⟨e, rfl⟩
  -- Monodromy records the translating group element in the opposite group.
  let θ := hp.fundamentalGroupToMulOpposite b
  have heq : (map p e).range = θ.ker := by
    rw [show θ.ker = (mapOfEq p (x := e) rfl).range from
      (hp.ker_fundamentalGroupToMulOpposite b).trans (hp.ker_monodromyPerm b), mapOfEq_rfl]
  have hN : (map p e).range.Normal := heq ▸ inferInstanceAs θ.ker.Normal
  let quotientIso := (QuotientGroup.quotientMulEquivOfEq heq).trans
    (QuotientGroup.quotientKerEquivOfSurjective θ (hp.fundamentalGroupToMulOpposite_surjective b))
  let F := quotientIso.trans (MulEquiv.inv' G).symm
  refine ⟨hN, F.symm, fun g c ↦ ?_⟩
  let d := (c.map p.continuous).cast rfl
    (orbitRel.Quotient.quotient_smul_eq (g := g) (a := e)).symm
  let γ : FundamentalGroup _ (p e) := fromPath (.mk d)
  change F.symm g = (QuotientGroup.mk γ)⁻¹
  apply F.symm_apply_eq.mpr
  rw [map_inv]
  change g = ((θ γ).unop⁻¹)⁻¹
  rw [inv_inv, show θ γ = op g from
    hp.fundamentalGroupToMulOpposite_apply_mk_eq (γ := d) (Γ := c.toContinuousMap)
      rfl c.source c.target]
  rfl

end MulAction
