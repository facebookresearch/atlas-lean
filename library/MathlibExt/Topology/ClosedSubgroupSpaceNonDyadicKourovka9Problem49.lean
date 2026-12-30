/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Non-dyadic spaces of closed subgroups of compact groups (Kourovka Notebook Problem 9.49)

Kourovka Notebook, Archive of Solved Problems, Problem 9.49 (I. V. Protasov, Yu. V. Tsybenko): let
`G` be a compact group of weight `> ω₂`. Is it true that the space of all closed subgroups of `G`
with respect to `E`-topology is non-dyadic?
-/

module

public import Mathlib.SetTheory.Cardinal.Aleph
public import Mathlib.Topology.Connected.TotallyDisconnected
public import MathlibExt.Topology.VietorisSigmaCompactNoncompactSubgroupsKourovka8Problem63
import MathlibExt.Topology.ClosedSubgroupNonDyadic.CircleQuotients
import MathlibExt.Topology.ClosedSubgroupNonDyadic.CubeObstruction
import MathlibExt.Topology.ClosedSubgroupNonDyadic.FiniteQuotients

@[expose] public section

namespace MathlibExt.Topology.ClosedSubgroupSpaceNonDyadicKourovka9Problem49Wanted

/-!
Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 9.49 (I. V.
Protasov, Yu. V. Tsybenko). UnsolvedMath record UM-00700582 (`KOU-9.49`), dataset
ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

Reading. `G` is a Hausdorff compact group; its weight is the least cardinality of a base, so weight
`> ω₂` means that every base has more than `ℵ₂` members. The `E`-topology is the 8.63 module's
Vietoris topology; on a compact group its subbasic sets `{H | H ⊆ U}` coincide with the Chabauty
sets `{H | H ∩ K = ∅}` (`K = G \ U` compact), so it is the Chabauty topology used by Tsybenko and
the survey. A space is dyadic if it is a continuous image of a Cantor cube `{0, 1}^κ`. The module
covers the groups for which a source states the theorem: profinite (for compact groups, totally
disconnected) or abelian groups (Protasov's survey, Theorem 1.5; Tsybenko's main theorem, for
compact abelian groups, is that the space is dyadic iff the weight is less than `ℵ₂`, zbMATH Zbl
0617.22006). The Archive's "Yes" for every compact group rests on the same paper, whose zbMATH
review notes that the main result extends to all compact groups; that general form is not stated
here.
-/

open MathlibExt.Topology.VietorisSigmaCompactNoncompactSubgroupsKourovka8Problem63Wanted
  (vietorisTopology)

/-- The space `X` is dyadic: a continuous image of a Cantor cube `{0, 1}^κ` (`Bool` discrete, the
product topology on `κ → Bool`). -/
def IsDyadic (X : Type) [TopologicalSpace X] : Prop :=
  ∃ (κ : Type) (f : (κ → Bool) → X), Continuous f ∧ Function.Surjective f

/-- Kourovka 9.49 (I. V. Protasov, Yu. V. Tsybenko) for profinite and for abelian compact groups:
if `G` is a compact group, profinite (totally disconnected) or abelian, of weight greater than
`ℵ₂` (every base of its topology has more than `ℵ₂` members), then the space of closed subgroups
of `G` with the `E`-topology is not dyadic. -/
def closedSubgroupSpaceNotDyadic : Prop :=
  ∀ (G : Type) [TopologicalSpace G] [Group G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G],
    (TotallyDisconnectedSpace G ∨ ∀ a b : G, a * b = b * a) →
    (∀ B : Set (Set G), TopologicalSpace.IsTopologicalBasis B → Cardinal.aleph 2 < Cardinal.mk B) →
      ¬ @IsDyadic _ (vietorisTopology G)

open Cardinal Set TopologicalSpace ClosedSubgroupNonDyadic

section

variable {G F : Type} [Group G] [TopologicalSpace G] [Group F] [TopologicalSpace F] [T2Space F]

/-- Agreement on a closed subgroup is clopen if an open test detects agreement on subgroups. -/
private lemma clopen_agreement (p q : G →ₜ* F)
    (ht : ∃ U : Set G, IsOpen U ∧ ∀ H : Subgroup G, EqOn p q H ↔ (H : Set G) ⊆ U) :
    @IsClopen _ (vietorisTopology G) {H | EqOn p q (H.val : Set G)} := by
  let _ := vietorisTopology G
  constructor
  · apply isOpen_compl_iff.mp
    apply isOpen_generateFrom_of_mem
    right
    refine ⟨{x | p x = q x}ᶜ, (isClosed_eq (map_continuous p)
      (map_continuous q)).isOpen_compl, ?_⟩
    ext H
    exact Set.not_subset (s := (H.val : Set G)) (t := {x | p x = q x})
  · obtain ⟨U, hu, hU⟩ := ht
    apply isOpen_generateFrom_of_mem
    left
    exact ⟨U, hu, Set.ext fun H => hU H.val⟩

private lemma circle_test (p q : G →ₜ* Circle) :
    ∃ U : Set G, IsOpen U ∧ ∀ H : Subgroup G, EqOn p q H ↔ (H : Set G) ⊆ U := by
  let V := Circle.centeredArc (Real.pi / 2)
  have h1 : (1 : Circle) ∈ V := ⟨0, by simpa using half_pos Real.pi_pos, Circle.exp_zero⟩
  refine ⟨{x | p x / q x ∈ V}, (Circle.isOpen_centeredArc _).preimage
    ((map_continuous p).div' (map_continuous q)), fun H => ⟨?_, ?_⟩⟩
  · intro h x hx
    change p x / q x ∈ V
    rwa [h hx, div_self']
  · intro h x hx
    apply div_eq_one.mp
    apply Circle.eq_one_of_forall_pow_mem_centeredArc_pi_div_two
    intro n _
    rw [div_pow, ← map_pow, ← map_pow]
    exact h (H.pow_mem hx n)

private abbrev Positions := (aleph 2 : Cardinal.{0}).ord.ToType

private lemma not_dyadic_of_interpolation (D : Subgroup F) [Nontrivial D]
    (p : Positions → G →ₜ* F) (hp : ∀ d : Positions → D, ∃ x, ∀ i, p i x = (d i).val)
    (ht : ∀ f g : G →ₜ* F, ∃ U : Set G, IsOpen U ∧
      ∀ H : Subgroup G, EqOn f g H ↔ (H : Set G) ⊆ U) :
    ¬ @IsDyadic _ (vietorisTopology G) := by
  classical
  let A := (aleph 1 : Cardinal.{0}).ord.ToType
  have hA : #A = aleph 1 := mk_ord_toType _
  have hJ : #Positions = aleph 2 := mk_ord_toType _
  have hAJ : #A < #Positions := by
    rw [hA, hJ, aleph_lt_aleph]
    exact _root_.one_lt_two
  have : Uncountable A := aleph0_lt_mk_iff.mp (hA.symm ▸ aleph0_lt_aleph_one)
  have he : #(A ⊕ Positions) = #Positions := by
    rw [mk_sum, lift_id, lift_id, add_eq_right ((aleph0_le_mk A).trans hAJ.le) hAJ.le]
  obtain ⟨e⟩ := Cardinal.eq.mp he
  let f (a : A) := p (e (.inl a))
  let g (j : Positions) := p (e (.inr j))
  let _ := vietorisTopology G
  rintro ⟨κ, u, hu, hsurj⟩
  refine no_cube_coloring hAJ
    (fun a b => u ⁻¹' {H | EqOn (f a) (f b) (H.val : Set G)})
    (fun j a => u ⁻¹' {H | EqOn (g j) (f a) (H.val : Set G)})
    (fun a b => (clopen_agreement _ _ (ht (f a) (f b))).preimage hu)
    (fun j a => (clopen_agreement _ _ (ht (g j) (f a))).preimage hu) ?_ ?_
  · intro x j a b ha hb y hy
    exact (ha hy).symm.trans (hb hy)
  · intro c
    let B := ⨅ j, (g j).toMonoidHom.eqLocus (f (c j)).toMonoidHom
    have hB : IsClosed (B : Set G) := by
      unfold B
      rw [Subgroup.coe_iInf]
      exact isClosed_iInter fun j => isClosed_eq (map_continuous (g j)) (map_continuous (f (c j)))
    obtain ⟨x, hx⟩ := hsurj ⟨B, hB⟩
    refine ⟨x, ?_, ?_⟩
    · intro a b hab
      rw [mem_preimage, hx] at hab
      by_contra hne
      obtain ⟨z, hz⟩ := exists_ne (1 : D)
      let color (i : A) : D := if i = a then z else 1
      let d := Sum.elim color (color ∘ c)
      obtain ⟨y, hy⟩ := hp (d ∘ e.symm)
      have hf (i : A) : f i y = (color i).val := by
        simpa [f, d] using hy (e (.inl i))
      have hg (j : Positions) : g j y = (color (c j)).val := by
        simpa [g, d] using hy (e (.inr j))
      have hyB : y ∈ B := Subgroup.mem_iInf.mpr fun j => (hg j).trans (hf _).symm
      have h : color a = color b := Subtype.ext ((hf a).symm.trans ((hab hyB).trans (hf b)))
      exact hz (by simpa [color, Ne.symm hne] using h)
    · intro j
      rw [mem_preimage, hx]
      exact fun _ hy => Subgroup.mem_iInf.mp (show _ ∈ B from hy) j

end

/--
Resolved true for profinite and for abelian compact groups: if such a group has weight greater than
`ℵ₂`, its space of closed subgroups is not dyadic (Tsybenko 1986, as restated in Protasov's survey,
Theorem 1.5; the Kourovka Archive answers 9.49 "Yes" citing Tsybenko). Source: E. I. Khukhro and V.
D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka Notebook, 21st issue,
arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 9.49 (I. V. Protasov, Yu. V.
Tsybenko); resolution: Yu. V. Tsybenko, Dyadic spaces of subgroups of topological groups, Ukr. Math.
J. 38 (1986), 542-545; restated in I. V. Protasov, Selective survey on spaces of closed subgroups of
topological groups, arXiv:1809.00139 (2018), Kourovka Archive, Problem 9.49: Yes, it is true
(Tsybenko); survey, Theorem 1.5: if G is profinite or compact abelian and w(G) > ℵ2 then S(G) is not
dyadic; zbMATH Zbl 0617.22006 (compact abelian G: S(G) dyadic iff w(G) < ℵ2),
https://doi.org/10.1007/BF01060948.
-/
public theorem closedSubgroupSpaceNotDyadic_holds : closedSubgroupSpaceNotDyadic := by
  intro G _ _ _ _ _ h hw
  have hi : #Positions ≤ aleph 2 := (mk_ord_toType _).le
  rcases h with htd | hcomm
  · obtain ⟨F, g, t, -, hd, D, hD, p, hp⟩ := finite_interpolation (aleph0_le_aleph 2) hi hw
    apply not_dyadic_of_interpolation D p hp
    intro f g
    exact ⟨{x | f x = g x}, (isOpen_discrete {z : F × F | z.1 = z.2}).preimage
      ((map_continuous f).prodMk (map_continuous g)), fun _ => Iff.rfl⟩
  · obtain ⟨D, hD, p, hp⟩ := circle_interpolation (aleph0_le_aleph 2) hi hw hcomm
    exact not_dyadic_of_interpolation D p hp circle_test

end MathlibExt.Topology.ClosedSubgroupSpaceNonDyadicKourovka9Problem49Wanted
