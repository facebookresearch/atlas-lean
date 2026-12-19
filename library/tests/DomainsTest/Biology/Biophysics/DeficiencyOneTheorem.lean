/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Biophysics.DeficiencyOneExistence
import Mathlib.Tactic.FinCases

/-!
# Tests for the deficiency-one theorem

* The network `0 ⇌ A ⇌ 2A` has one linkage class, of deficiency exactly one, containing one
  terminal strong linkage class. With arbitrary positive rates it has exactly one positive
  steady state in each positive compatibility class. With unit rates its mass-action field is
  `1 - x²`, and the theorem shows that `x = 1` is its only positive steady state.
* In `A → B`, the complex `B` is terminal and `A` is not, and each linkage class contains one
  terminal strong linkage class.
* In `A → B`, `A → C`, the terminal complexes `B` and `C` lie in one linkage class without a
  directed path between them, so `OneTerminalClassPerLinkageClass` fails.
-/

open MathlibExt.Biology.Dynamics.ComplexBalanced
open MathlibExt.Biology.Dynamics.ComplexBalanced.ReactionNetwork
open WantedExt.Biology.Biophysics.DeficiencyOneTheoremWanted

namespace DomainsTest.Biology.Biophysics.DeficiencyOneTheorem

/-- A complex from which no reaction starts reaches only itself. -/
private theorem eq_of_reflTransGen_of_forall_src_ne {S ρ : Type*} {N : ReactionNetwork S ρ}
    {y y' : S → ℕ} (hy : ∀ r, N.src r ≠ y) (h : Relation.ReflTransGen N.Reacts y y') :
    y' = y := by
  induction h with
  | refl => rfl
  | tail _ hbc ih =>
    obtain ⟨r, hr, -⟩ := hbc
    exact absurd (hr.trans ih) (hy r)

/-! ### `0 ⇌ A ⇌ 2A` -/

/-- The complex `n A` on the single species `A`. -/
private def cplx (n : ℕ) : Unit → ℕ := fun _ => n

/-- The network `0 ⇌ A ⇌ 2A`: reactions `0 → A`, `A → 0`, `A → 2A` and `2A → A`. -/
private def net : ReactionNetwork Unit (Fin 4) where
  src := ![cplx 0, cplx 1, cplx 1, cplx 2]
  prod := ![cplx 1, cplx 0, cplx 2, cplx 1]

private theorem net_complexes : net.complexes = {cplx 0, cplx 1, cplx 2} := by
  ext y
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hy
    obtain ⟨r, hr | hr⟩ := mem_complexes.1 hy <;> fin_cases r <;> simp [net] at hr <;>
      simp [← hr]
  · rintro (rfl | rfl | rfl)
    · exact Or.inl ⟨0, rfl⟩
    · exact Or.inl ⟨1, rfl⟩
    · exact Or.inl ⟨3, rfl⟩

private theorem net_reach {y y' : Unit → ℕ} (hy : y ∈ net.complexes) (hy' : y' ∈ net.complexes) :
    Relation.ReflTransGen net.Reacts y y' := by
  have r01 : net.Reacts (cplx 0) (cplx 1) := ⟨0, rfl, rfl⟩
  have r10 : net.Reacts (cplx 1) (cplx 0) := ⟨1, rfl, rfl⟩
  have r12 : net.Reacts (cplx 1) (cplx 2) := ⟨2, rfl, rfl⟩
  have r21 : net.Reacts (cplx 2) (cplx 1) := ⟨3, rfl, rfl⟩
  have to0 : ∀ z ∈ net.complexes, Relation.ReflTransGen net.Reacts z (cplx 0) := by
    intro z hz
    rw [net_complexes] at hz
    rcases hz with rfl | rfl | rfl
    · exact .refl
    · exact .single r10
    · exact (Relation.ReflTransGen.single r21).tail r10
  have from0 : ∀ z ∈ net.complexes, Relation.ReflTransGen net.Reacts (cplx 0) z := by
    intro z hz
    rw [net_complexes] at hz
    rcases hz with rfl | rfl | rfl
    · exact .refl
    · exact .single r01
    · exact (Relation.ReflTransGen.single r01).tail r12
  exact (to0 y hy).trans (from0 y' hy')

private instance : Subsingleton net.linkageGraph.ConnectedComponent :=
  SimpleGraph.Preconnected.subsingleton_connectedComponent fun c c' =>
    (reachable_of_reflTransGen (net_reach c.2 c'.2) c.2).2

private noncomputable instance : Fintype net.linkageGraph.ConnectedComponent :=
  Fintype.ofFinite _

private theorem net_oneTerminal : OneTerminalClassPerLinkageClass net := by
  have hterm : ∀ c : net.complexes, IsTerminalComplex net c.1 := fun c _ h =>
    net_reach (reachable_of_reflTransGen h c.2).1 c.2
  intro θ
  obtain ⟨c, hc⟩ := θ.nonempty_supp
  exact ⟨⟨c, hc, hterm c⟩, fun c _ c' _ _ _ => net_reach c.2 c'.2⟩

/-- The single reaction vector of `0 ⇌ A ⇌ 2A`, up to sign, spans the species space. -/
private theorem net_linkageClassStoichiometricSubspace (θ : net.linkageGraph.ConnectedComponent) :
    net.linkageClassStoichiometricSubspace θ = ⊤ := by
  refine eq_top_iff.2 fun v _ => ?_
  have hmem := reactionVector_mem_linkageClassStoichiometricSubspace (N := net) (r := 0)
    (Subsingleton.elim _ θ)
  have hv : v = v () • fun s => ((net.prod 0 s : ℕ) : ℝ) - net.src 0 s := by
    funext s
    simp [net, cplx]
  rw [hv]
  exact Submodule.smul_mem _ _ hmem

/-- The linkage class of `0 ⇌ A ⇌ 2A` has deficiency exactly one: three complexes and a
one-dimensional stoichiometric subspace. -/
private theorem net_linkageClassDeficiency (θ : net.linkageGraph.ConnectedComponent) :
    net.linkageClassDeficiency θ = 1 := by
  have hsupp : θ.supp = Set.univ := Set.eq_univ_of_forall fun c => by
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff]
    exact Subsingleton.elim _ _
  have hcard : Nat.card θ.supp = 3 := by
    rw [hsupp, Nat.card_congr (Equiv.Set.univ _), Nat.card_coe_set_eq, net_complexes,
      Set.ncard_eq_three]
    refine ⟨cplx 0, cplx 1, cplx 2, ?_, ?_, ?_, rfl⟩ <;> intro h <;>
      simpa [cplx] using congrFun h ()
  unfold linkageClassDeficiency
  rw [hcard, net_linkageClassStoichiometricSubspace, finrank_top,
    Module.finrank_fintype_fun_eq_card, Fintype.card_unit]
  norm_num

private theorem net_sum :
    ∑ θ, net.linkageClassDeficiency θ = net.deficiency :=
  sum_linkageClassDeficiency_eq_iff.2 (iSupIndep_subsingleton _)

/-- With unit rate constants the mass-action field of `0 ⇌ A ⇌ 2A` is `1 - x²`. -/
private theorem net_massActionField (x : Unit → ℝ) :
    net.massActionField (fun _ => 1) x = fun _ => 1 - x () ^ 2 := by
  funext s
  simp [massActionField, net, cplx, Fin.sum_univ_four]
  ring

private theorem net_massActionField_one :
    net.massActionField (fun _ => 1) (fun _ => 1) = 0 := by
  rw [net_massActionField]
  funext
  norm_num

/-- The theorem applies to `0 ⇌ A ⇌ 2A`, and pins its positive steady state to `x = 1`. -/
example {y : Unit → ℝ} (hy : ∀ s, 0 < y s) (hye : net.massActionField (fun _ => 1) y = 0) :
    y = fun _ => 1 := by
  refine eq_of_pos_steadyState net net_oneTerminal
    (fun θ => (net_linkageClassDeficiency θ).le) net_sum (fun _ => one_pos) hy
    (fun _ => one_pos) ?_ hye net_massActionField_one
  rw [stoichiometricSubspace_eq_iSup]
  exact Submodule.mem_iSup_of_mem (net.linkageGraph.connectedComponentMk ⟨cplx 0, Or.inl ⟨0, rfl⟩⟩)
    (by rw [net_linkageClassStoichiometricSubspace]; trivial)

/-- Even without unit rates, every positive class of the deficiency-one chain has
exactly one positive steady state. -/
example {k : Fin 4 → ℝ} (hk : ∀ r, 0 < k r) {x₀ : Unit → ℝ} (hx₀ : ∀ s, 0 < x₀ s) :
    ∃! x : Unit → ℝ, (∀ s, 0 < x s) ∧ x - x₀ ∈ net.stoichiometricSubspace ∧
      net.massActionField k x = 0 := by
  refine existsUnique_pos_steadyState_of_isWeaklyReversible net net_oneTerminal
    (fun θ => (net_linkageClassDeficiency θ).le) net_sum ?_ hk hx₀
  exact fun r => net_reach (prod_mem_complexes r) (src_mem_complexes r)

/-! ### `A → B` and `A → B`, `A → C` -/

/-- The complex `A`. -/
private def cA : Fin 3 → ℕ := ![1, 0, 0]

/-- The complex `B`. -/
private def cB : Fin 3 → ℕ := ![0, 1, 0]

/-- The complex `C`. -/
private def cC : Fin 3 → ℕ := ![0, 0, 1]

private theorem cA_ne_cB : cA ≠ cB := fun h => by simpa [cA, cB] using congrFun h 0

private theorem cA_ne_cC : cA ≠ cC := fun h => by simpa [cA, cC] using congrFun h 0

private theorem cB_ne_cC : cB ≠ cC := fun h => by simpa [cB, cC] using congrFun h 1

/-- The network `A → B`. -/
private def netAB : ReactionNetwork (Fin 3) Unit where
  src _ := cA
  prod _ := cB

/-- The network `A → B`, `A → C`. -/
private def netABC : ReactionNetwork (Fin 3) (Fin 2) where
  src _ := cA
  prod := ![cB, cC]

private theorem netAB_isTerminalComplex_B : IsTerminalComplex netAB cB := fun _ h =>
  eq_of_reflTransGen_of_forall_src_ne (fun _ => cA_ne_cB) h ▸ .refl

private theorem netAB_not_isTerminalComplex_A : ¬ IsTerminalComplex netAB cA := fun h =>
  cA_ne_cB (eq_of_reflTransGen_of_forall_src_ne (fun _ => cA_ne_cB)
    (h cB (.single ⟨(), rfl, rfl⟩)))

private theorem netAB_oneTerminal : OneTerminalClassPerLinkageClass netAB := by
  have hA : cA ∈ netAB.complexes := Or.inl ⟨(), rfl⟩
  have hB : cB ∈ netAB.complexes := Or.inr ⟨(), rfl⟩
  have hcomplexes : ∀ c : netAB.complexes, c.1 = cA ∨ c.1 = cB := by
    rintro ⟨y, ⟨r, rfl⟩ | ⟨r, rfl⟩⟩
    · exact .inl rfl
    · exact .inr rfl
  have hAB : netAB.linkageGraph.Reachable ⟨cA, hA⟩ ⟨cB, hB⟩ :=
    (reachable_of_reflTransGen (.single ⟨(), rfl, rfl⟩) hA).2
  have hsupp : ∀ θ : netAB.linkageGraph.ConnectedComponent, ⟨cB, hB⟩ ∈ θ.supp := by
    intro θ
    obtain ⟨c, hc⟩ := θ.nonempty_supp
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hc ⊢
    rw [← hc, SimpleGraph.ConnectedComponent.eq]
    rcases hcomplexes c with h | h
    · rw [show c = ⟨cA, hA⟩ from Subtype.ext h]
      exact hAB.symm
    · rw [show c = ⟨cB, hB⟩ from Subtype.ext h]
  have hterm : ∀ c : netAB.complexes, IsTerminalComplex netAB c.1 → c.1 = cB := by
    intro c hc
    rcases hcomplexes c with h | h
    · exact absurd (h ▸ hc) netAB_not_isTerminalComplex_A
    · exact h
  intro θ
  refine ⟨⟨⟨cB, hB⟩, hsupp θ, netAB_isTerminalComplex_B⟩, fun c _ c' _ hc hc' => ?_⟩
  rw [hterm c hc, hterm c' hc']

private theorem netABC_not_oneTerminal : ¬ OneTerminalClassPerLinkageClass netABC := by
  intro h
  have hA : cA ∈ netABC.complexes := Or.inl ⟨0, rfl⟩
  have hB : cB ∈ netABC.complexes := Or.inr ⟨0, rfl⟩
  have hC : cC ∈ netABC.complexes := Or.inr ⟨1, rfl⟩
  have hAB : netABC.linkageGraph.Reachable ⟨cA, hA⟩ ⟨cB, hB⟩ :=
    (reachable_of_reflTransGen (.single ⟨0, rfl, rfl⟩) hA).2
  have hAC : netABC.linkageGraph.Reachable ⟨cA, hA⟩ ⟨cC, hC⟩ :=
    (reachable_of_reflTransGen (.single ⟨1, rfl, rfl⟩) hA).2
  have hterm : ∀ y, y ≠ cA → IsTerminalComplex netABC y := fun y hy _ h' =>
    eq_of_reflTransGen_of_forall_src_ne (fun _ => hy.symm) h' ▸ .refl
  have hBC := (h (netABC.linkageGraph.connectedComponentMk ⟨cB, hB⟩)).2 ⟨cB, hB⟩ rfl ⟨cC, hC⟩
    (SimpleGraph.ConnectedComponent.eq.2 (hAB.symm.trans hAC)).symm
    (hterm cB cA_ne_cB.symm) (hterm cC cA_ne_cC.symm)
  exact cB_ne_cC (eq_of_reflTransGen_of_forall_src_ne (fun _ => cA_ne_cB) hBC).symm

end DomainsTest.Biology.Biophysics.DeficiencyOneTheorem
