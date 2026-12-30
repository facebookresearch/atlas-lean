/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.McKayGraph
public import Mathlib.LinearAlgebra.UnitaryGroup
import MathlibExt.LinearAlgebra.Matrix.SpecialUnitaryFinTwo
import MathlibExt.RepresentationTheory.CharacterInvEqConj
import Mathlib.RepresentationTheory.Character

/-!
# Symmetry of McKay multiplicities for finite subgroups of SU(2)

Let `G` be a finite subgroup of `SU(2)` acting on `V = ℂ²` through the inclusion. For irreducible
complex representations `U` and `W` of `G`, the multiplicity of `W` in `V ⊗ U` equals the
multiplicity of `U` in `V ⊗ W`, so the arrow counts of the McKay graph of `(G, V)` are symmetric.

## Main results

* `MathlibExt.GroupTheory.McKayGraph.multiplicity_tprod_symm`: both symmetries.

## References

* [A. Aizenbud and I. Entova-Aizenbud, *McKay trees*][aizenbudEntovaAizenbud2023mckay]
  (not read; unverified)
* [R. Suter, *Quantum affine Cartan matrices, Poincaré series of binary polyhedral groups, and
  reflection representations*][suter2005quantumv1] (not read; unverified)
-/

public section

namespace MathlibExt.GroupTheory.McKayGraph

open WantedExt.GroupTheory.McKayGraphWanted
open MathlibExt.GroupTheory.UniqueIrreducibleRepresentationsSU2Kourovka16Problem58Wanted
  (IsIrreducibleRep)

-- The action on column vectors of a homomorphism into `GL_m(ℂ)`, as in `mckayGraph`.
local notation "colRep" ρ:max => MonoidHom.comp (Units.coeHom _)
  (MonoidHom.comp (MulEquiv.toMonoidHom Matrix.GeneralLinearGroup.toLin) ρ)

-- The inclusion of a subgroup of `SU(2)` into `GL_2(ℂ)`.
local notation "inclusionHom" G:max => MonoidHom.comp
  (MonoidHom.toHomUnits (Submonoid.subtype (Matrix.specialUnitaryGroup (Fin 2) ℂ)))
  (Subgroup.subtype G)

/-- **Symmetry of McKay multiplicities for $\mathrm{SU}(2)$ subgroups.** Let $G \ne \{1\}$ be a
finite subgroup of $\mathrm{SU}(2)$, and let $V = \mathbb C^2$ carry the action of $G$ given by
the inclusion: $g \in G$ multiplies column vectors by the matrix $g$. Irreducible complex
representations of $G$ are given as irreducible homomorphisms
$\rho \colon G \to \mathrm{GL}_m(\mathbb C)$ acting on column vectors, and the multiplicity of $W$
in $V \otimes U$, with $G$ acting on both tensor factors, is the dimension of the space
$\mathrm{Hom}_G(W, V \otimes U)$ of intertwining maps. For irreducible representations $U$ and
$W$ of $G$, the multiplicity of $W$ in $V \otimes U$ equals the multiplicity of $U$ in
$V \otimes W$. Thus, for all vertices $u$ and $w$ of the McKay graph of $(G, V)$, the number of
arrows from $u$ to $w$ equals the number of arrows from $w$ to $u$: the adjacency matrix of the
McKay graph is symmetric.

The page assumes $G \ne \{1\}$ and that $U$ and $W$ are irreducible; the proof uses neither, since
the character computation behind the first statement holds for every finite subgroup of
$\mathrm{SU}(2)$ and all finite-dimensional representations $U$ and $W$.

Source: as stated on the repository page *Symmetry of McKay multiplicities for SU(2) subgroups*
(`symmetric-mckay-multiplicities.md` in `finite-subgroups-and-mckay-graphs` under
`graph/roadmap/GroupTheory/linear-groups/the-special-unitary-group-su-2`), which credits
[A. Aizenbud and I. Entova-Aizenbud, *McKay trees* (§2.3, Lemma 2.12, p. 520 (reversal of arrows
under duality))][aizenbudEntovaAizenbud2023mckay] (not read; unverified) and [R. Suter, *Quantum
affine Cartan matrices, Poincaré series of binary polyhedral groups, and reflection
representations* (§2, Corollary 2.1, p. 2, formula (2.1) with the multiset of neighbours, and the
self-duality of the standard representation on p. 3)][suter2005quantumv1]
(not read; unverified). -/
theorem multiplicity_tprod_symm (G : Subgroup (Matrix.specialUnitaryGroup (Fin 2) ℂ))
    [Fintype G] (_hG : G ≠ ⊥) :
    (∀ {m n : ℕ} (ρU : G →* Matrix.GeneralLinearGroup (Fin m) ℂ)
        (ρW : G →* Matrix.GeneralLinearGroup (Fin n) ℂ),
        IsIrreducibleRep ρU → IsIrreducibleRep ρW →
        Module.finrank ℂ (Representation.IntertwiningMap (colRep ρW)
            (Representation.tprod (colRep (inclusionHom G)) (colRep ρU))) =
          Module.finrank ℂ (Representation.IntertwiningMap (colRep ρU)
            (Representation.tprod (colRep (inclusionHom G)) (colRep ρW)))) ∧
      ∀ u w, arrowCount (mckayGraph G (Fin 2 → ℂ) (colRep (inclusionHom G))).1 u w =
        arrowCount (mckayGraph G (Fin 2 → ℂ) (colRep (inclusionHom G))).1 w u := by
  -- With a self-dual character, the two multiplicities are the same character sum.
  have key : ∀ (ρV : Representation ℂ G (Fin 2 → ℂ)),
      (∀ g : G, ρV.character g⁻¹ = ρV.character g) →
      ∀ (m n : ℕ) (ρU : Representation ℂ G (Fin m → ℂ)) (ρW : Representation ℂ G (Fin n → ℂ)),
      Module.finrank ℂ (ρW.IntertwiningMap (ρV.tprod ρU)) =
        Module.finrank ℂ (ρU.IntertwiningMap (ρV.tprod ρW)) := by
    intro ρV hV m n ρU ρW
    apply Nat.cast_injective (R := ℂ)
    rw [← Representation.card_inv_mul_sum_char_mul_char_eq_finrank,
      ← Representation.card_inv_mul_sum_char_mul_char_eq_finrank]
    congr 1
    rw [← Equiv.sum_comp (Equiv.inv G)]
    refine Finset.sum_congr rfl fun g _ => ?_
    simp only [Representation.char_tensor, Pi.mul_apply, Equiv.inv_apply, inv_inv, hV]
    ring
  -- The character of `V` is real, hence invariant under inversion.
  have hV : ∀ g : G, Representation.character (colRep (inclusionHom G)) g⁻¹ =
      Representation.character (colRep (inclusionHom G)) g := by
    intro g
    have hreal : (Representation.character (colRep (inclusionHom G)) g).im = 0 := by
      have h : Representation.character (colRep (inclusionHom G)) g =
          Matrix.trace ((g : Matrix.specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) := by
        simp only [Representation.character, MonoidHom.comp_apply, Units.coeHom_apply,
          MulEquiv.coe_toMonoidHom, Matrix.GeneralLinearGroup.coe_toLin]
        exact Matrix.trace_toLin'_eq _
      rw [h]
      exact Matrix.trace_im_eq_zero_of_mem_specialUnitaryGroup_fin_two _ g.1.2
    rw [← Representation.char_dual, CharacterTheory.char_dual_eq_conj]
    exact Complex.conj_eq_iff_im.mpr hreal
  refine ⟨fun ρU ρW _ _ => key _ hV _ _ _ _, fun u w => ?_⟩
  -- The arrow counts are the multiplicities of the vertex representations.
  have hc := (mckayGraph G (Fin 2 → ℂ) (colRep (inclusionHom G))).2.2.2.2.2.1
  exact (hc u w).trans ((key _ hV _ _ _ _).trans (hc w u).symm)

end MathlibExt.GroupTheory.McKayGraph
