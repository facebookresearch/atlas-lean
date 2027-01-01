/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.PresentedGroup
public import MathlibExt.GroupTheory.WordProblemSolvableShared
import Mathlib.Computability.Primrec.List
import Mathlib.Computability.Reduce
import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.GroupTheory.Complement
import MathlibExt.Computability.RE
import MathlibExt.GroupTheory.NovikovUnsolvable

/-!
# Square relators and an undecidable word problem (Kourovka Notebook Problem 4.4)

We use the Novikov–Boone theorem to construct a finite presentation whose relators are all
squares of words and whose word problem is undecidable.

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 4.4 (S. I.
Adian). UnsolvedMath record UM-00700215 (`KOU-4.4`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

A finite presentation is `⟨x₁, …, xₙ | R⟩ = F_n / ⟨⟨R⟩⟩` with `R` a finite set of words; the word
problem is the shared `WordProblemSolvableShared.WordProblemSolvable` (decidability,
`ComputablePred`, of the set of words representing `1`).
-/

namespace MathlibExt.GroupTheory.SquareRelatorsUnsolvableWordProblemKourovka4Problem4Wanted

open MathlibExt.GroupTheory.WordProblemSolvableShared

/-- Kourovka 4.4 (S. I. Adian): there is a finitely presented group `⟨x₁, …, xₙ | R⟩` with
undecidable word problem all of whose defining relators are squares of words (relations
`A² = 1`). -/
@[expose] public def existsSquareRelatorPresentationUnsolvableWordProblem : Prop :=
  ∃ (n : ℕ) (R : Finset (FreeGroup (Fin n))), (∀ r ∈ R, ∃ w : FreeGroup (Fin n), r = w ^ 2) ∧
    ¬ WordProblemSolvable
        (QuotientGroup.mk' (Subgroup.normalClosure (R : Set (FreeGroup (Fin n)))))

/-
Outline of the proof. Let `G` be presented by `x₁, …, xₙ` and the relators `rels`. Take `n + n` new
generators, rewrite each `xᵢ` as the product of two of them, and impose `s ^ 2`, `r ^ 2` and
`(r * s) ^ 2` for every new generator `s` and every rewritten relator `r`. Let `K` be the group
presented in this way.

* Each `r` commutes with each `s`, since `r`, `s` and `r * s` have trivial square. So the rewritten
  relators generate a central subgroup `N` of `K`, and `N` is finite.
* A word is trivial in `G` exactly when its rewriting lies in `N`. For the harder direction, left
  multiplication by `xᵢ` on `G` is a product of two involutive permutations, so `K` acts on `G`,
  with `N` acting trivially and each rewritten word acting by left multiplication.
* Since `N` is finite, a decision procedure for the word problem of `K` decides membership in `N`,
  and hence the word problem of `G`.
-/

/-- Left multiplication by an element of a group is a product of two permutations with trivial
square. -/
private theorem exists_sq_eq_one_mul_eq_toPermHom {G : Type*} [Group G] (x : G) :
    ∃ a b : Equiv.Perm G, a ^ 2 = 1 ∧ b ^ 2 = 1 ∧ a * b = MulAction.toPermHom G G x := by
  -- Each element is uniquely `h * t` with `h` a power of `x` and `t` in a transversal. Invert `h`.
  obtain ⟨T, hT, -⟩ := (Subgroup.zpowers x).exists_isComplement_right 1
  let i : Equiv.Perm (Subgroup.zpowers x × T) := (Equiv.inv _).prodCongr (Equiv.refl _)
  let m : Equiv.Perm (Subgroup.zpowers x × T) :=
    (Equiv.mulLeft ⟨x, Subgroup.mem_zpowers x⟩).prodCongr (Equiv.refl _)
  have hi : i ^ 2 = 1 := by ext p <;> simp [i, sq]
  have him : (i * m) ^ 2 = 1 := by
    ext p <;> simp [i, m, sq, setLike_mul_comm (Subgroup.mem_zpowers x) p.1.2]
  let c := (hT.equiv.symm : Subgroup.zpowers x × T ≃ G).permCongrHom
  refine ⟨c i, c (i * m), by rw [← map_pow, hi, map_one], by rw [← map_pow, him, map_one], ?_⟩
  rw [← map_mul, ← mul_assoc, ← sq, hi, one_mul]
  ext g
  change x * ((hT.equiv g).1 : G) * (hT.equiv g).2 = x * g
  rw [mul_assoc, hT.equiv_fst_mul_equiv_snd]

/-- If the word problem is solvable, then so is membership of the value of a word in a fixed finite
set of group elements. -/
private theorem computablePred_mem_of_finite {G : Type*} [Group G] {m n : ℕ}
    {ψ : FreeGroup (Fin n) →* G} (hψ : Function.Surjective ψ) (h : WordProblemSolvable ψ)
    (φ : FreeGroup (Fin m) →* G) {S : Set G} (hS : S.Finite) :
    ComputablePred fun w : Word m => φ (FreeGroup.mk w) ∈ S := by
  obtain ⟨f, hf, hfφ⟩ := exists_computable_word_translation φ hψ
  induction S, hS using Set.Finite.induction_on with
  | empty =>
    exact ComputablePred.computable_iff.mpr ⟨fun _ => false, Computable.const false, by simp⟩
  | @insert g S _ _ ih =>
    obtain ⟨u, hu⟩ := hψ g⁻¹
    have hg : ComputablePred fun w : Word m => φ (FreeGroup.mk w) = g :=
      h.computable_of_manyOneReducible ⟨fun w => f w ++ u.toWord,
        Primrec.list_append.to_comp.comp hf (Computable.const _), fun w => by
          rw [← FreeGroup.mul_mk, map_mul, hfφ, FreeGroup.mk_toWord, hu, mul_inv_eq_one]⟩
    exact (MetaMathlibExt.ComputablePred.or hg ih).of_eq fun w => Set.mem_insert_iff.symm

/-- Finitely many central elements with trivial square generate a finite subgroup. -/
private theorem finite_closure_of_subset_center {G : Type*} [Group G] {S : Set G} (hS : S.Finite)
    (hc : S ⊆ Subgroup.center G) (h2 : ∀ g ∈ S, g ^ 2 = 1) :
    (Subgroup.closure S : Set G).Finite := by
  induction S, hS using Set.Finite.induction_on with
  | empty => simp
  | @insert g S _ _ ih =>
    rw [Set.insert_subset_iff] at hc
    have := Subgroup.normal_of_le_center ((Subgroup.closure_le _).mpr hc.2)
    have : Finite (Subgroup.zpowers g) := finite_zpowers.mpr
      (isOfFinOrder_iff_pow_eq_one.mpr ⟨2, two_pos, h2 g (Set.mem_insert g S)⟩)
    rw [Set.insert_eq, Subgroup.closure_union, ← Subgroup.zpowers_eq_closure, Subgroup.mul_normal]
    exact (Set.toFinite _).mul (ih hc.2 fun x hx => h2 x (Set.mem_insert_of_mem g hx))

/-- Two elements commute if they and their product have trivial square. -/
private theorem commute_of_sq_eq_one {G : Type*} [Group G] {a b : G} (ha : a ^ 2 = 1)
    (hb : b ^ 2 = 1) (hab : (a * b) ^ 2 = 1) : Commute a b := by
  rw [sq, ← eq_inv_iff_mul_eq_one] at ha hb hab
  calc a * b = b⁻¹ * a⁻¹ := by rw [hab, mul_inv_rev]
    _ = b * a := by rw [← ha, ← hb]

variable {n : ℕ}

/-- Rewrite a word on `n` generators as a word on `n + n` generators: the `i`-th generator becomes
the product of the `i`-th and the `(n + i)`-th. -/
private def splitWord (n : ℕ) : FreeGroup (Fin n) →* FreeGroup (Fin (n + n)) :=
  FreeGroup.lift fun i => FreeGroup.of (Fin.castAdd n i) * FreeGroup.of (Fin.natAdd n i)

/-- The words whose squares are the new relators: every new generator `s`, every rewritten relator
`r` and every product `r * s`. -/
private def squareRoots (rels : Set (FreeGroup (Fin n))) : Set (FreeGroup (Fin (n + n))) :=
  Set.range FreeGroup.of ∪ splitWord n '' rels ∪
    Set.image2 (fun r s => splitWord n r * FreeGroup.of s) rels Set.univ

/-- The group presented by the new generators and the new relators. -/
private abbrev SquareGroup (rels : Set (FreeGroup (Fin n))) : Type :=
  PresentedGroup ((· ^ 2) '' squareRoots rels)

/-- The value in the new group of the rewriting of a word on the old generators. -/
private def splitValue (rels : Set (FreeGroup (Fin n))) :
    FreeGroup (Fin n) →* SquareGroup rels :=
  (PresentedGroup.mk _).comp (splitWord n)

private theorem mk_sq_eq_one {rels : Set (FreeGroup (Fin n))} {v : FreeGroup (Fin (n + n))}
    (hv : v ∈ squareRoots rels) :
    (PresentedGroup.mk _ v : SquareGroup rels) ^ 2 = 1 := by
  rw [← map_pow]
  exact PresentedGroup.one_of_mem ⟨v, hv, rfl⟩

private theorem image_splitValue_subset_center (rels : Set (FreeGroup (Fin n))) :
    splitValue rels '' rels ⊆ Subgroup.center (SquareGroup rels) := by
  rintro _ ⟨r, hr, rfl⟩
  rw [SetLike.mem_coe, Subgroup.mem_center_iff]
  refine fun g => Subgroup.mem_centralizer_singleton_iff.mp
    (PresentedGroup.generated_by _ (Subgroup.centralizer {_}) (fun s => ?_) g)
  refine Subgroup.mem_centralizer_singleton_iff.mpr (commute_of_sq_eq_one ?_ ?_ ?_).symm
  · exact mk_sq_eq_one (Or.inl (Or.inr ⟨r, hr, rfl⟩))
  · exact mk_sq_eq_one (Or.inl (Or.inl ⟨s, rfl⟩))
  · exact mk_sq_eq_one (Or.inr ⟨r, hr, s, trivial, rfl⟩)

/-- A word on the old generators is trivial in the old group exactly when the value of its rewriting
lies in the subgroup generated by the rewritten relators. -/
private theorem splitValue_mem_closure_iff (rels : Set (FreeGroup (Fin n)))
    (w : FreeGroup (Fin n)) :
    splitValue rels w ∈ Subgroup.closure (splitValue rels '' rels) ↔
      PresentedGroup.mk rels w = 1 := by
  constructor
  · -- The new group acts on the old one: each pair of new generators acts by two involutive
    -- permutations whose product is left multiplication by the corresponding old generator.
    choose a b ha hb hab using fun i : Fin n =>
      exists_sq_eq_one_mul_eq_toPermHom (PresentedGroup.of i : PresentedGroup rels)
    have hsplit : (FreeGroup.lift (Fin.append a b)).comp (splitWord n) =
        (MulAction.toPermHom _ _).comp (PresentedGroup.mk rels) := by
      ext i : 1
      simp only [MonoidHom.comp_apply, splitWord, FreeGroup.lift_apply_of, map_mul,
        Fin.append_left, Fin.append_right, hab]
      rfl
    have hgen (s : Fin (n + n)) : Fin.append a b s ^ 2 = 1 := by
      refine Fin.addCases (fun i => ?_) (fun i => ?_) s
      · rw [Fin.append_left, ha]
      · rw [Fin.append_right, hb]
    have hrel (r : FreeGroup (Fin n)) (hr : r ∈ rels) :
        FreeGroup.lift (Fin.append a b) (splitWord n r) = 1 := by
      rw [← MonoidHom.comp_apply, hsplit, MonoidHom.comp_apply, PresentedGroup.one_of_mem hr,
        map_one]
    have hsq : ∀ v ∈ (· ^ 2) '' squareRoots rels, FreeGroup.lift (Fin.append a b) v = 1 := by
      rintro _ ⟨_, (⟨s, rfl⟩ | ⟨r, hr, rfl⟩) | ⟨r, hr, s, -, rfl⟩, rfl⟩
      · simp only [map_pow, FreeGroup.lift_apply_of, hgen]
      · simp only [map_pow, hrel r hr, one_pow]
      · simp only [map_pow, map_mul, hrel r hr, one_mul, FreeGroup.lift_apply_of, hgen]
    have hker : Subgroup.closure (splitValue rels '' rels) ≤ (PresentedGroup.toGroup hsq).ker := by
      refine (Subgroup.closure_le _).mpr ?_
      rintro _ ⟨r, hr, rfl⟩
      exact hrel r hr
    intro hw
    have hact : ((FreeGroup.lift (Fin.append a b)).comp (splitWord n)) w = 1 := hker hw
    rw [hsplit, MonoidHom.comp_apply] at hact
    exact MulAction.toPerm_injective (hact.trans (map_one (MulAction.toPermHom _ _)).symm)
  · have : (Subgroup.closure (splitValue rels '' rels)).Normal := Subgroup.normal_of_le_center
      ((Subgroup.closure_le _).mpr (image_splitValue_subset_center rels))
    have hle : Subgroup.normalClosure rels ≤
        (Subgroup.closure (splitValue rels '' rels)).comap (splitValue rels) :=
      Subgroup.normalClosure_le_normal fun r hr => Subgroup.subset_closure ⟨r, hr, rfl⟩
    exact fun h => hle (PresentedGroup.mk_eq_one_iff.mp h)

/-- An undecidable word problem for a finite presentation yields one for a finite presentation
with square relators. -/
private theorem existsSquareRelator_of_novikov
    (hN : ∃ (n : ℕ) (rels : Set (FreeGroup (Fin n))),
      rels.Finite ∧ ¬ WordProblemSolvable (PresentedGroup.mk rels)) :
    existsSquareRelatorPresentationUnsolvableWordProblem := by
  obtain ⟨n, rels, hrels, h⟩ := hN
  have hroots : (squareRoots rels).Finite :=
    ((Set.finite_range _).union (hrels.image _)).union (hrels.image2 _ Set.finite_univ)
  obtain ⟨R, hR⟩ := (hroots.image (· ^ 2)).exists_finset_coe
  refine ⟨n + n, R, fun r hr => ?_, fun hw => h ?_⟩
  · obtain ⟨w, -, rfl⟩ := hR.subset (Finset.mem_coe.mpr hr)
    exact ⟨w, rfl⟩
  · replace hw : WordProblemSolvable (PresentedGroup.mk (R : Set (FreeGroup (Fin (n + n))))) := hw
    rw [hR] at hw
    have hfin : (Subgroup.closure (splitValue rels '' rels) : Set (SquareGroup rels)).Finite :=
      finite_closure_of_subset_center (hrels.image _) (image_splitValue_subset_center rels) <| by
        rintro _ ⟨r, hr, rfl⟩
        exact mk_sq_eq_one (Or.inl (Or.inr ⟨r, hr, rfl⟩))
    exact (computablePred_mem_of_finite (PresentedGroup.mk_surjective _) hw (splitValue rels)
      hfin).of_eq fun w => splitValue_mem_closure_iff rels (FreeGroup.mk w)

/--
Resolved true: Sarkisyan constructed a finitely presented group with undecidable word problem whose
defining relations all have the form `A² = 1`; the Kourovka Archive answers 4.4 "It is constructed".
Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 4.4 (S. I.
Adian); resolution: O. A. Sarkisyan, The word problem for some classes of groups and semigroups,
Candidate dissertation, Moscow University, 1983 (Russian), Kourovka Archive of Solved Problems,
Problem 4.4: It is constructed, https://arxiv.org/abs/1401.0300v49.
-/
public theorem existsSquareRelatorPresentationUnsolvableWordProblem_holds :
    existsSquareRelatorPresentationUnsolvableWordProblem :=
  existsSquareRelator_of_novikov
    NovikovUnsolvableWanted.GroupTheory.NovikovUnsolvableProblem.novikov_unsolvable

end MathlibExt.GroupTheory.SquareRelatorsUnsolvableWordProblemKourovka4Problem4Wanted
