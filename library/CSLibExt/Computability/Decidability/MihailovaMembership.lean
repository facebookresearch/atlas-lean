/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Decidability.Basic
public import CSLibExt.Computability.Decidability.GroupSubsetMembership
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.PresentedGroup
public import MathlibExt.GroupTheory.WordProblemSolvableShared
import Mathlib.Basic.Finite.Prod
import Mathlib.Computability.Reduce

/-!
# Membership in a fixed Mihailova subgroup

For a fixed finite presentation, the input to the membership problem is a pair of signed
words, whereas the input to the quotient word problem is a single signed word. When the word
problem is unsolvable, the Mihailova subgroup is finitely generated and membership in it, for
single words in the letters of both factors, is undecidable.

## References

* [O. Bogopolski and E. Ventura, *A recursive presentation for Mihailova's subgroup*
  (§1, p. 1, observation after the definition of the subgroup)][bogopolski2010mihailova]
  (not read; unverified).
-/

namespace Cslib.Decidability

open MathlibExt.GroupTheory.WordProblemSolvableShared (Word WordProblemSolvable)

/-- **Membership in a fixed Mihailova subgroup and the quotient word problem.** Fix `n`
free generators and `m ≥ 0` signed relator words `R`. Let `π` be the quotient of the free group
by the normal closure of these relators. The Mihailova subgroup `M` of the direct square consists
of pairs with equal images under `π`. A multi-stack machine decides membership in `M` on pairs
of signed words if and only if it is computable whether a single signed word maps to the identity
under `π`. Neither input includes the presentation.

Source: [O. Bogopolski and E. Ventura, *A recursive presentation for Mihailova's subgroup*
(§1, p. 1, observation after the definition of the subgroup)][bogopolski2010mihailova]
(not read; unverified). -/
public theorem tm2Decidable_mihailovaMembership_iff_wordProblemSolvable {n m : ℕ}
    (R : Fin m → Word n) :
    let π := PresentedGroup.mk (Set.range fun i ↦ FreeGroup.mk (R i))
    let M := (π.comp (MonoidHom.fst _ _)).eqLocus (π.comp (MonoidHom.snd _ _))
    TM2Decidable (fun p : Word n × Word n ↦ (FreeGroup.mk p.1, FreeGroup.mk p.2) ∈ M) ↔
      WordProblemSolvable π := by
  intro π M
  change TM2Decidable (fun p : Word n × Word n ↦ π (FreeGroup.mk p.1) = π (FreeGroup.mk p.2)) ↔ _
  rw [tm2Decidable_iff_computablePred, WordProblemSolvable]
  constructor
  · intro h
    refine ComputablePred.computable_of_manyOneReducible
      ⟨fun w ↦ (w, []), Computable.id.pair (Computable.const []), ?_⟩ h
    intro w
    simp only [← FreeGroup.one_eq_mk, map_one]
  · intro h
    have hinv : Primrec (FreeGroup.invRev (α := Fin n)) :=
      Primrec.list_reverse.comp (Primrec.list_map Primrec.id
        ((Primrec.dom_finite fun a : Fin n × Bool ↦ (a.1, !a.2)).comp₂ Primrec₂.right))
    refine ComputablePred.computable_of_manyOneReducible
      ⟨fun p ↦ p.1 ++ FreeGroup.invRev p.2,
        (Primrec.list_append.comp Primrec.fst (hinv.comp Primrec.snd)).to_comp, ?_⟩ h
    intro p
    rw [← FreeGroup.mul_mk, ← FreeGroup.inv_mk, map_mul, map_inv, mul_inv_eq_one]

open GroupSubsetMembership (subsetMembership SubsetMembershipSolvable)

/-- **Mihailova's theorem for a fixed subgroup.** Fix a finite presentation `C = ⟨Y | R⟩` on
`n` generators `Y` with `m ≥ 0` signed relator words `R`, and let `π` be the quotient map of the
free group `F(Y)` onto `C`. Suppose that `C` has unsolvable word problem. Let `Y'` be a disjoint
copy of `Y` and `H = F(Y) × F(Y')`, where `F(Y')` is a second copy of `F(Y)` whose generators map
under `π` to the same elements as the originals. The Mihailova subgroup
`A = {(u, v) ∈ H | π u = π v}` is finitely generated, but membership in `A` is undecidable: no
multi-stack machine decides, for every signed word in the `2n` letters of `Y` and `Y'`, whether
its value in `H` belongs to `A`. The letters `0, …, n - 1` are those of `Y` and act in the first
factor; the letters `n, …, 2n - 1` are those of `Y'` and act in the second. The subgroup is
fixed; only the word varies.

Sources: M. R. Bridson and C. F. Miller III, *Structure and finiteness properties of subdirect
products of groups*, Proc. London Math. Soc. 98 (2009), 631–651, §1, Proposition 1.1, for finite
generation; M. R. Bridson, *On the subgroups of right-angled Artin groups and mapping class
groups*, Math. Res. Lett. 20 (2013), 203–212, §3.1, Lemma 3.3, for undecidable membership (both
not read; unverified). -/
public theorem mihailova_fixed_subgroup {n m : ℕ} (R : Fin m → Word n) :
    let π := PresentedGroup.mk (Set.range fun i ↦ FreeGroup.mk (R i))
    let A : Subgroup (FreeGroup (Fin n) × FreeGroup (Fin n)) :=
      (π.comp (MonoidHom.fst _ _)).eqLocus (π.comp (MonoidHom.snd _ _))
    let φ : FreeGroup (Fin (n + n)) →* FreeGroup (Fin n) × FreeGroup (Fin n) :=
      FreeGroup.lift (Fin.append (fun i ↦ (FreeGroup.of i, 1)) fun i ↦ (1, FreeGroup.of i))
    ¬ WordProblemSolvable π → A.FG ∧ ¬ SubsetMembershipSolvable φ (A : Set _) := by
  intro π A φ hR
  classical
  refine ⟨?_, fun hsolv ↦ hR ?_⟩
  · -- Generators: the diagonal pairs of letters and the relators paired with `1`.
    let gens : Set (FreeGroup (Fin n) × FreeGroup (Fin n)) :=
      Set.range (fun i : Fin n ↦ (FreeGroup.of i, FreeGroup.of i)) ∪
        Set.range fun j : Fin m ↦ (FreeGroup.mk (R j), 1)
    refine (Subgroup.fg_iff _).mpr ⟨gens, ?_, (Set.finite_range _).union (Set.finite_range _)⟩
    set S := Subgroup.closure gens with hS
    let Δ : FreeGroup (Fin n) →* FreeGroup (Fin n) × FreeGroup (Fin n) :=
      (MonoidHom.id _).prod (MonoidHom.id _)
    have hdiag (g : FreeGroup (Fin n)) : (g, g) ∈ S := by
      have h : Subgroup.closure (Set.range (FreeGroup.of (α := Fin n))) ≤ S.comap Δ :=
        (Subgroup.closure_le _).mpr (by
          rintro _ ⟨i, rfl⟩
          exact Subgroup.subset_closure (Or.inl ⟨i, rfl⟩))
      rw [FreeGroup.closure_range_of] at h
      exact h (Subgroup.mem_top g)
    -- The first coordinates paired with `1` form a normal subgroup containing the relators.
    let K : Subgroup (FreeGroup (Fin n)) := S.comap (MonoidHom.inl _ _)
    have hK : K.Normal := ⟨fun x hx g ↦ by
      have hx' : (x, 1) ∈ S := hx
      have h := S.mul_mem (S.mul_mem (hdiag g) hx') (S.inv_mem (hdiag g))
      simpa [K] using h⟩
    have hNK : Subgroup.normalClosure (Set.range fun i ↦ FreeGroup.mk (R i)) ≤ K :=
      Subgroup.normalClosure_le_normal (by
        rintro _ ⟨j, rfl⟩
        exact Subgroup.subset_closure (Or.inr ⟨j, rfl⟩))
    apply le_antisymm
    · rw [hS, Subgroup.closure_le]
      rintro _ (⟨i, rfl⟩ | ⟨j, rfl⟩)
      · rfl
      · change π (FreeGroup.mk (R j)) = π 1
        rw [map_one]
        exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure ⟨j, rfl⟩)
    · rintro ⟨u, v⟩ (huv : π u = π v)
      have h1 : π (u * v⁻¹) = 1 := by rw [map_mul, map_inv, huv, mul_inv_cancel]
      have hmem : (u * v⁻¹, 1) ∈ S := hNK ((QuotientGroup.eq_one_iff (u * v⁻¹)).mp h1)
      simpa using S.mul_mem hmem (hdiag v)
  · -- The word problem reduces to membership: read a word in the letters of `Y`.
    have hcomp : φ.comp (FreeGroup.map (Fin.castAdd n)) =
        MonoidHom.inl (FreeGroup (Fin n)) (FreeGroup (Fin n)) :=
      FreeGroup.ext_hom _ _ fun i ↦ by simp [φ]
    have hred : ManyOneReducible (fun w : Word n ↦ π (FreeGroup.mk w) = 1)
        (subsetMembership φ (A : Set _)) := by
      refine ⟨fun w ↦ w.map fun a ↦ (Fin.castAdd n a.1, a.2),
        (Primrec.list_map Primrec.id ((Primrec.dom_finite fun a : Fin n × Bool ↦
          (Fin.castAdd n a.1, a.2)).comp₂ Primrec₂.right)).to_comp, fun w ↦ ?_⟩
      have hval : φ (FreeGroup.mk (w.map fun a ↦ (Fin.castAdd n a.1, a.2))) =
          (FreeGroup.mk w, 1) := by
        rw [← FreeGroup.map.mk]
        exact DFunLike.congr_fun hcomp (FreeGroup.mk w)
      change π (FreeGroup.mk w) = 1 ↔
        φ (FreeGroup.mk (w.map fun a ↦ (Fin.castAdd n a.1, a.2))) ∈ (A : Set _)
      rw [hval]
      change π (FreeGroup.mk w) = 1 ↔ π (FreeGroup.mk w) = π 1
      rw [map_one]
    change ComputablePred fun w : Word n ↦ π (FreeGroup.mk w) = 1
    exact ComputablePred.computable_of_manyOneReducible hred
      (tm2Decidable_iff_computablePred.mp hsolv)

end Cslib.Decidability
