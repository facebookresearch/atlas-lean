/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Nondegenerate
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.HomologyZero
public import Mathlib.AlgebraicTopology.SimplicialSet.Skeleton
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Order.Fin.Tuple
import Mathlib.Order.Hom.PowersetCard
public import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic

/-! # Marked cycle bases for skeleta of a standard simplex

A. Hatcher, *Algebraic Topology*, §2.2, Exercise 16, p. 156.
-/

public section
open CategoryTheory CategoryTheory.Limits AlgebraicTopology SSet Finset Function
open scoped Simplicial
noncomputable section

namespace SimplexFaceChains

-- Indices count vertices: the unique zero-vertex face represents the augmentation.

abbrev Face (v k : ℕ) := Fin k ↪o Fin v

abbrev Chains (v k : ℕ) := Face v k →₀ ℤ

abbrev gen {v k : ℕ} (f : Face v k) : Chains v k := Finsupp.single f 1

@[expose] def delete {v k : ℕ} (f : Face v (k + 1)) (i : Fin (k + 1)) : Face v k :=
  i.succAboveOrderEmb.trans f

/-- **The augmented boundary on increasing faces of a simplex.** An oriented face is an
increasing list of vertices. Its boundary deletes each vertex in turn, with alternating
signs beginning with a plus. A vertex maps to the empty face with coefficient one.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §2.1, simplicial boundary, pp. 104–105 and augmentation on p. 110;
§2.2, Exercise 16, p. 156, for the simplex and its skeleta. -/
def boundary (v k : ℕ) : Chains v (k + 1) →ₗ[ℤ] Chains v k :=
  Finsupp.linearCombination ℤ fun f ↦ ∑ j, (-1 : ℤ) ^ j.val • gen (delete f j)

@[simp] theorem boundary_gen {v k : ℕ} (f : Face v (k + 1)) :
    boundary v k (gen f) = ∑ j, (-1 : ℤ) ^ j.val • gen (delete f j) := by simp [boundary, gen]

private abbrev coeff := ModuleCat.of ℤ ℤ

private abbrev N (n : ℕ) := (Δ[n] : SSet.{0}).normalizedChainComplex coeff

private def ndIso (X : SSet.{0}) (k : ℕ) :
    ModuleCat.of ℤ (X.nonDegenerate k →₀ ℤ) ≅ (X.normalizedChainComplex coeff).X k :=
  IsColimit.coconePointUniqueUpToIso (t := X.cofanNormalizedChainComplex coeff k)
    (ModuleCat.finsuppCoconeIsColimit ℤ ℤ (X.nonDegenerate k))
    (X.isColimitCofanNormalizedChainComplex coeff k)

private lemma nd_single (X : SSet.{0}) (k : ℕ) (s : X.nonDegenerate k) :
    (ndIso X k).hom (Finsupp.single s 1) = X.ιNormalizedChainComplex (R := coeff) s.val 1 := by
  let l := ModuleCat.finsuppCoconeIsColimit ℤ ℤ (X.nonDegenerate k)
  let r := X.isColimitCofanNormalizedChainComplex coeff k
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
    (l.comp_coconePointUniqueUpToIso_hom r ⟨s⟩)) (1 : ℤ)

/-- **Increasing faces are normalized simplex chains.** The free integral module on
increasing $(k+1)$-tuples of vertices of the $n$-simplex identifies with degree $k$ of
its normalized simplicial chains. The generator goes to the corresponding nondegenerate
simplex. Repeated vertices do not contribute generators, and the identification intertwines
the alternating boundaries in positive degrees.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §2.1, pp. 104–105, and §2.2, Exercise 16, p. 156, for the ordered
face chains. The comparison with normalized simplicial-set chains is derived here. -/
def normalizedEquiv (n k : ℕ) : Chains (n + 1) (k + 1) ≃ₗ[ℤ]
    (((Δ[n] : SSet.{0}).normalizedChainComplex (ModuleCat.of ℤ ℤ)).X k) :=
  (Finsupp.domLCongr (R := ℤ) (M := ℤ) stdSimplex.nonDegenerateEquiv.symm).trans
    (ndIso (Δ[n] : SSet.{0}) k).toLinearEquiv

private abbrev simplex {n k : ℕ} (f : Face (n + 1) (k + 1)) :=
  (stdSimplex.nonDegenerateEquiv.symm f : (Δ[n] : SSet.{0}).nonDegenerate k).val

private lemma normalized_gen {n k : ℕ} (f : Face (n + 1) (k + 1)) :
    normalizedEquiv n k (gen f) =
      (Δ[n] : SSet.{0}).ιNormalizedChainComplex (R := coeff) (simplex f) 1 := by
  classical
  change (ndIso _ _).hom _ = _
  exact (congrArg (ndIso _ _).hom
    (Finsupp.domLCongr_single (R := ℤ) stdSimplex.nonDegenerateEquiv.symm f (1 : ℤ))).trans
      (nd_single _ _ _)

theorem normalizedEquiv_gen {n k : ℕ} (f : Face (n + 1) (k + 1)) :
    normalizedEquiv n k (gen f) = (Δ[n] : SSet.{0}).ιNormalizedChainComplex
      (R := ModuleCat.of ℤ ℤ) (stdSimplex.nonDegenerateEquiv.symm f).val 1 := normalized_gen f

private lemma delete_simplex {n k : ℕ} (f : Face (n + 1) (k + 2)) (j : Fin (k + 2)) :
    simplex (delete f j) = (Δ[n] : SSet.{0}).δ j (simplex f) := rfl

private lemma gen_ext {v k : ℕ} {M : Type*} [AddCommGroup M] [Module ℤ M]
    {l r : Chains v k →ₗ[ℤ] M} (h : ∀ f, l (gen f) = r (gen f)) : l = r := by
  exact Finsupp.basisSingleOne.ext h

private lemma native_faces (X : SSet.{0}) {k : ℕ} (s : X _⦋k + 1⦌) :
    ∑ j : Fin (k + 2), (-1 : ℤ) ^ j.val • X.ιNormalizedChainComplex (R := coeff) (X.δ j s) 1 =
      (X.normalizedChainComplex coeff).d (k + 1) k
        (X.ιNormalizedChainComplex (R := coeff) s 1) := by
  let ev : (coeff ⟶ (X.normalizedChainComplex coeff).X k) →+ (X.normalizedChainComplex coeff).X k :=
    (LinearMap.evalAddMonoidHom (1 : ℤ)).comp ModuleCat.homAddEquiv.toAddMonoidHom
  have eq := congrArg ev (X.ιNormalizedChainComplex_d (R := coeff) s)
  simp only [map_sum, map_zsmul] at eq
  refine Eq.trans ?_ eq.symm
  apply Finset.sum_congr rfl; intro j _; rfl

theorem normalized_boundary (n k : ℕ) (x : Chains (n + 1) (k + 2)) :
    normalizedEquiv n k (boundary (n + 1) (k + 1) x) =
      (((Δ[n] : SSet.{0}).normalizedChainComplex (ModuleCat.of ℤ ℤ)).d (k + 1) k)
        (normalizedEquiv n (k + 1) x) := by
  classical
  suffices H : (normalizedEquiv n k).toLinearMap.comp (boundary (n + 1) (k + 1)) =
      ((N n).d (k + 1) k).hom.comp (normalizedEquiv n (k + 1)).toLinearMap from
    DFunLike.congr_fun H x
  apply gen_ext; intro f
  change normalizedEquiv n k (boundary _ _ (gen f)) = ((N n).d _ _) (normalizedEquiv _ _ (gen f))
  rw [boundary_gen, map_sum, normalized_gen]
  simp only [map_zsmul, normalized_gen, delete_simplex]
  exact native_faces _ (simplex f)

theorem boundary_boundary (n k : ℕ) (x : Chains (n + 1) (k + 2)) :
    boundary (n + 1) k (boundary (n + 1) (k + 1) x) = 0 := by
  classical
  cases k with
  | zero =>
    suffices e : (boundary (n + 1) 0).comp (boundary (n + 1) 1) = 0 from DFunLike.congr_fun e x
    apply gen_ext; intro f
    change boundary _ 0 (boundary _ 1 (gen f)) = 0
    have eq : delete (delete f 0) 0 = delete (delete f 1) 0 :=
      RelEmbedding.ext (fun i ↦ Fin.elim0 i)
    simp [Fin.sum_univ_two, eq]
  | succ k =>
    apply (normalizedEquiv n k).injective; rw [normalized_boundary, normalized_boundary, map_zero]
    exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom ((N n).d_comp_d (k + 2) (k + 1) k)) _

-- Pointed faces construct cycles without divisions or a Smith normal form.

private abbrev Pos {n k : ℕ} (f : Face (n + 1) k) := ∀ i, (0 : Fin (n + 1)) < f i

private def cap {n k : ℕ} (f : Face (n + 1) k) (h : Pos f) : Face (n + 1) (k + 1) :=
  OrderEmbedding.ofStrictMono (Fin.cons 0 f) (Fin.strictMono_cons.mpr ⟨h, f.strictMono⟩)

private lemma drop_first_cap {n k : ℕ} (f : Face (n + 1) k) (h : Pos f) :
    delete (cap f h) 0 = f := by
  apply RelEmbedding.ext; intro i
  exact Fin.cons_succ (α := fun _ ↦ Fin (n + 1)) 0 (⇑f) i

private lemma pos_delete {n k : ℕ} {f : Face (n + 1) (k + 1)} (h : Pos f) (j : Fin (k + 1)) :
    Pos (delete f j) := fun i ↦ h (j.succAbove i)

private lemma drop_succ_cap {n k : ℕ} (f : Face (n + 1) (k + 1)) (h : Pos f) (j : Fin (k + 1)) :
    delete (cap f h) j.succ = cap (delete f j) (pos_delete h j) := by
  apply RelEmbedding.ext; intro i
  change Fin.cons (α := fun _ ↦ Fin (n + 1)) 0 (⇑f) (j.succ.succAbove i) =
    Fin.cons (α := fun _ ↦ Fin (n + 1)) 0 (⇑(delete f j)) i
  refine Fin.cases ?_ (fun a ↦ ?_) i <;> simp [delete]

private def cone {n k : ℕ} : Chains (n + 1) k →ₗ[ℤ] Chains (n + 1) (k + 1) := by
  classical exact Finsupp.linearCombination ℤ fun f ↦ if h : Pos f then gen (cap f h) else 0

private lemma cone_pos {n k : ℕ} {f : Face (n + 1) k} (h : Pos f) :
    cone (gen f) = gen (cap f h) := by
  classical simp only [cone, gen, Finsupp.linearCombination_single, one_smul]; split_ifs; tauto

private lemma cone_other {n k : ℕ} {f : Face (n + 1) k} (h : ¬Pos f) : cone (gen f) = 0 := by
  classical simp only [cone, gen, Finsupp.linearCombination_single, one_smul]; split_ifs; tauto

private lemma first_eq {n k : ℕ} {f : Face (n + 1) (k + 1)} (h : ¬Pos f) : f 0 = 0 := by
  by_contra he
  exact h fun i ↦ lt_of_lt_of_le (Fin.pos_iff_ne_zero.mpr he) (f.monotone (Fin.zero_le i))

private lemma pos_tail {n k : ℕ} (f : Face (n + 1) (k + 1)) : Pos (delete f 0) :=
  fun i ↦ lt_of_le_of_lt (Fin.zero_le (f 0)) (f.strictMono (Fin.succ_pos i))

private lemma cap_tail {n k : ℕ} {f : Face (n + 1) (k + 1)} (h : ¬Pos f) :
    cap (delete f 0) (pos_tail f) = f := by
  apply RelEmbedding.ext; intro i; refine Fin.cases ?_ (fun j ↦ ?_) i
  · exact (first_eq h).symm
  · exact Fin.cons_succ (α := fun _ ↦ Fin (n + 1)) 0 (⇑(delete f 0)) j

private lemma not_pos_drop {n k : ℕ} {f : Face (n + 1) (k + 1)} (h : ¬Pos f)
    (j : Fin (k + 1)) (hj : j ≠ 0) : ¬Pos (delete f j) := by
  cases k with
  | zero => exact (hj (Fin.ext (by omega))).elim
  | succ k => intro p; have hp := p 0
              change 0 < f (j.succAbove 0) at hp
              rw [Fin.succAbove_ne_zero_zero hj, first_eq h] at hp; exact lt_irrefl _ hp

private lemma contraction (n k : ℕ) (x : Chains (n + 1) (k + 1)) :
    boundary _ _ (cone x) + cone (boundary _ _ x) = x := by
  classical
  suffices e : ((boundary (n + 1) (k + 1)).comp cone) + cone.comp (boundary (n + 1) k) =
      LinearMap.id from
    DFunLike.congr_fun e x
  apply gen_ext; intro f
  change boundary _ _ (cone (gen f)) + cone (boundary _ _ (gen f)) = gen f
  by_cases h : Pos f
  · rw [cone_pos h, boundary_gen, Fin.sum_univ_succ, drop_first_cap, boundary_gen, map_sum]
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_succ, pow_succ, mul_neg, mul_one, neg_smul,
      drop_succ_cap, map_zsmul, cone_pos (pos_delete h _), sum_neg_distrib]; abel
  · rw [cone_other h, map_zero, zero_add, boundary_gen, map_sum, Finset.sum_eq_single 0]
    · simp [cone_pos (pos_tail f), cap_tail h]
    · intro j _ hj; rw [map_zsmul, cone_other (not_pos_drop h j hj), smul_zero]
    · simp

-- Keep just the coefficients on the face opposite vertex zero.

private abbrev Away (n k : ℕ) := {f : Face (n + 1) k // Pos f}

private def restrict (n k : ℕ) : Chains (n + 1) k →ₗ[ℤ] (Away n k →₀ ℤ) :=
  Finsupp.lsubtypeDomain {f | Pos f}

private lemma restrict_pos {n k : ℕ} {f : Face (n + 1) k} (h : Pos f) :
    restrict n k (gen f) = Finsupp.single ⟨f, h⟩ 1 := by
  classical ext q
  change Finsupp.single f (1 : ℤ) q.val = Finsupp.single (⟨f, h⟩ : Away n k) 1 q
  by_cases eq : f = q.val
  · subst f; simp
  · rw [Finsupp.single_eq_of_ne (Ne.symm eq),
      Finsupp.single_eq_of_ne (fun e ↦ eq (congrArg Subtype.val e.symm))]

private lemma restrict_other {n k : ℕ} {f : Face (n + 1) k} (h : ¬Pos f) :
    restrict n k (gen f) = 0 := by
  ext q; exact Finsupp.single_eq_of_ne (fun e ↦ h (e ▸ q.property))

private def extendCone (n k : ℕ) : (Away n k →₀ ℤ) →ₗ[ℤ] Chains (n + 1) (k + 1) :=
  Finsupp.linearCombination ℤ fun f ↦ gen (cap f.val f.property)

private lemma extend_restrict (n k : ℕ) (x : Chains (n + 1) k) :
    extendCone n k (restrict n k x) = cone x := by
  suffices e : (extendCone n k).comp (restrict n k) = cone from DFunLike.congr_fun e x
  apply gen_ext; intro f; change extendCone n k (restrict n k (gen f)) = _
  by_cases h : Pos f
  · simp [restrict_pos h, extendCone, cone_pos h]
  · simp [restrict_other h, cone_other h]

private lemma not_pos_cap {n k : ℕ} (f : Face (n + 1) k) (h : Pos f) : ¬Pos (cap f h) :=
  fun p ↦ (lt_irrefl (0 : Fin (n + 1))) (p 0)

private lemma restrict_boundary_cap {n k : ℕ} (f : Face (n + 1) (k + 1)) (h : Pos f) :
    restrict n (k + 1) (boundary _ _ (gen (cap f h))) = Finsupp.single ⟨f, h⟩ 1 := by
  rw [boundary_gen, Fin.sum_univ_succ, map_add, map_sum, drop_first_cap]
  simp only [Fin.val_zero, pow_zero, one_smul, restrict_pos h, map_zsmul, drop_succ_cap,
    restrict_other (not_pos_cap _ _), smul_zero, sum_const_zero, add_zero]

private def cycleEquivAux (n k : ℕ) :
    LinearMap.ker (boundary (n + 1) k) ≃ₗ[ℤ] (Away n (k + 1) →₀ ℤ) where
  toFun z := restrict n (k + 1) z.val
  invFun x := ⟨boundary _ _ (extendCone n (k + 1) x), boundary_boundary ..⟩
  left_inv z := by
    apply Subtype.ext; change boundary _ _ (extendCone n (k + 1) (restrict n (k + 1) z.val)) = z.val
    rw [extend_restrict]
    simpa only [show boundary _ _ z.val = 0 from z.property, map_zero, add_zero]
      using contraction n k z.val
  right_inv x := by
    suffices e : (restrict n (k + 1)).comp
        ((boundary (n + 1) (k + 1)).comp (extendCone n (k + 1))) =
        LinearMap.id from DFunLike.congr_fun e x
    apply Finsupp.lhom_ext; intro f c
    rw [← Finsupp.smul_single_one f c]; simp only [map_zsmul, LinearMap.id_apply]; congr 1
    change restrict n (k + 1) (boundary _ _ (extendCone n (k + 1) (Finsupp.single f 1))) = _
    simp only [extendCone, Finsupp.linearCombination_single, one_smul]
    exact restrict_boundary_cap f.val f.property
  map_add' _ _ := map_add ..
  map_smul' _ _ := map_smul ..

private def awayEquiv (n k : ℕ) : Face n k ≃ Away n k where
  toFun f := ⟨f.trans (Fin.succOrderEmb n), fun i ↦ Fin.succ_pos (f i)⟩
  invFun f := OrderEmbedding.ofStrictMono (fun i ↦ (f.val i).pred (f.property i).ne')
    (fun _ _ h ↦ Fin.pred_lt_pred_iff.mpr (f.val.strictMono h))
  left_inv f := RelEmbedding.ext fun i ↦ @Fin.pred_succ n (f i) (Fin.succ_ne_zero _)
  right_inv f :=
    Subtype.ext (RelEmbedding.ext fun i ↦ @Fin.succ_pred n (f.val i) (f.property i).ne')

-- Prepend vertex zero after identifying the opposite facet with the ordinal Fin n.

@[expose] def coneFace {n k : ℕ} (f : Face n k) : Face (n + 1) (k + 1) :=
  OrderEmbedding.ofStrictMono (Fin.cons 0 (fun i ↦ (f i).succ))
    (Fin.strictMono_cons.mpr ⟨fun i ↦ Fin.succ_pos (f i), Fin.strictMono_succ.comp f.strictMono⟩)

/-- **Cycle coordinates opposite a marked vertex.** In the augmented integral chains of the
standard $n$-simplex, the $k$-cycles form a free abelian group indexed by the $(k+1)$-element
subsets of the $n$ vertices other than zero. The generator indexed by a face is the
oriented boundary of its cone from zero. Thus reading the coefficients of faces avoiding
zero gives all cycle coordinates; this includes reduced degree zero.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §2.2, Exercise 16, p. 156, poses the ranks calculation. The
marked basis and inverse coefficient formula are derived here. -/
def cycleCoordinates (n k : ℕ) : LinearMap.ker (boundary (n + 1) k) ≃ₗ[ℤ] Chains n (k + 1) :=
  (cycleEquivAux n k).trans (Finsupp.domLCongr (awayEquiv n (k + 1)).symm)

theorem cycleCoordinates_apply {n k : ℕ} (z : LinearMap.ker (boundary (n + 1) k))
    (f : Face n (k + 1)) : cycleCoordinates n k z f = z.val (f.trans (Fin.succOrderEmb n)) := by rfl

theorem cycleCoordinates_symm_gen {n k : ℕ} (f : Face n (k + 1)) :
    ((cycleCoordinates n k).symm (gen f)).val = boundary (n + 1) (k + 1) (gen (coneFace f)) := by
  change boundary _ _ (extendCone _ _ ((Finsupp.domLCongr (R := ℤ) (M := ℤ)
    (awayEquiv n (k + 1)).symm).symm (gen f))) = _
  rw [Finsupp.domLCongr_symm, Equiv.symm_symm, gen, Finsupp.domLCongr_single]
  simp only [extendCone, Finsupp.linearCombination_single, one_smul]; rfl

theorem boundaries_eq_cycles (n k : ℕ) : LinearMap.range (boundary (n + 1) (k + 1)) =
    LinearMap.ker (boundary (n + 1) k) := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩; exact boundary_boundary ..
  · intro x hx; refine ⟨cone x, ?_⟩
    simpa only [show boundary _ _ x = 0 from hx, map_zero, add_zero] using contraction n k x

theorem chainRank (v m : ℕ) : Module.finrank ℤ (Chains v m) = v.choose m := by
  let e : Face v m ≃ Set.powersetCard (Fin v) m := Set.powersetCard.ofFinEmbEquiv
  let _ := Fintype.ofEquiv _ e.symm
  rw [Module.finrank_finsupp_self, ← Nat.card_eq_fintype_card, Nat.card_congr e,
    Set.powersetCard.card, Nat.card_fin]

/-- **Binomial ranks of simplex chains, cycles and boundaries.** For the augmented integral
complex of the standard $n$-simplex, the $k$-chains have rank $\binom{n+1}{k+1}$ and both
$k$-cycles and $k$-boundaries have rank $\binom{n}{k+1}$. At degree zero the cycle condition
is zero augmentation; for ordinary chains every zero-chain is a cycle. Degrees above the
dimension need no special convention beyond the vanishing binomial coefficient.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §2.2, Exercise 16, p. 156, poses the computation. -/
theorem binomial_ranks (n k : ℕ) :
    Module.finrank ℤ (Chains (n + 1) (k + 1)) = (n + 1).choose (k + 1) ∧
    Module.finrank ℤ (LinearMap.ker (boundary (n + 1) k)) = n.choose (k + 1) ∧
    Module.finrank ℤ (LinearMap.range (boundary (n + 1) (k + 1))) = n.choose (k + 1) := by
  rw [boundaries_eq_cycles]
  exact ⟨chainRank .., (cycleCoordinates n k).finrank_eq.trans (chainRank ..),
    (cycleCoordinates n k).finrank_eq.trans (chainRank ..)⟩

section SkeletalComparison

private abbrev sk (n k : ℕ) : SSet.{0} := (Δ[n] : SSet.{0}).skeleton (k + 1)

private abbrev K (n k : ℕ) := (sk n k).normalizedChainComplex coeff

private def skNd (n k i : ℕ) (hi : i ≤ k) : Face (n + 1) (i + 1) ≃ (sk n k).nonDegenerate i :=
  stdSimplex.nonDegenerateEquiv.symm.trans {
    toFun := fun x ↦ ⟨⟨x.val, (Δ[n] : SSet.{0}).mem_skeleton x.val (Nat.lt_succ_of_le hi)⟩,
      (((Δ[n] : SSet.{0}).skeleton (k + 1)).mem_nonDegenerate_iff _).mpr x.property⟩
    invFun := fun x ↦ ⟨x.val.val,
      (((Δ[n] : SSet.{0}).skeleton (k + 1)).mem_nonDegenerate_iff _).mp x.property⟩
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl }

private def skCoord (n k i : ℕ) (hi : i ≤ k) : Chains (n + 1) (i + 1) ≃ₗ[ℤ] (K n k).X i :=
  (Finsupp.domLCongr (R := ℤ) (M := ℤ) (skNd n k i hi)).trans (ndIso (sk n k) i).toLinearEquiv

private lemma sk_gen {n k i : ℕ} (hi : i ≤ k) (f : Face (n + 1) (i + 1)) :
    skCoord n k i hi (gen f) =
      (sk n k).ιNormalizedChainComplex (R := coeff) ((skNd n k i hi f).val) 1 :=
  (congrArg (ndIso _ _).hom (Finsupp.domLCongr_single (R := ℤ) (skNd n k i hi) f (1 : ℤ))).trans
    (nd_single _ _ _)

private lemma sk_boundary {n k i : ℕ} (hi : i + 1 ≤ k) (x : Chains (n + 1) (i + 2)) :
    skCoord n k i (by omega) (boundary (n + 1) (i + 1) x) =
      (K n k).d (i + 1) i (skCoord n k (i + 1) hi x) := by
  suffices H : (skCoord n k i (by omega)).toLinearMap.comp (boundary (n + 1) (i + 1)) =
      ((K n k).d (i + 1) i).hom.comp (skCoord n k (i + 1) hi).toLinearMap from
    DFunLike.congr_fun H x
  apply gen_ext; intro f
  change skCoord n k i _ (boundary _ _ (gen f)) = ((K n k).d _ _) (skCoord n k (i + 1) hi (gen f))
  rw [boundary_gen, map_sum, sk_gen]; simp only [map_zsmul, sk_gen]
  exact native_faces (sk n k) (skNd n k (i + 1) hi f).val

private lemma skDim (n k : ℕ) : (sk n k).HasDimensionLT (k + 1) where
  degenerate_eq_top i hi := by
    apply Set.eq_univ_of_forall; intro x
    apply ((sk n k).mem_degenerate_iff_notMem_nonDegenerate x).mpr; intro hx
    have nd := (((Δ[n] : SSet.{0}).skeleton (k + 1)).mem_nonDegenerate_iff x).mp hx
    exact hi.not_gt
      (((Δ[n] : SSet.{0}).mem_skeleton_obj_iff_of_nonDegenerate ⟨x.val, nd⟩ _).mp x.property)

private def cyclesInSk {n k i : ℕ} (hi : i + 1 ≤ k) :
    LinearMap.ker (boundary (n + 1) (i + 1)) ≃+ LinearMap.ker ((K n k).d (i + 1) i).hom where
  toFun v := ⟨skCoord n k (i + 1) hi v.val, by
    change (K n k).d (i + 1) i (skCoord _ _ _ hi v.val) = 0
    rw [← sk_boundary, show boundary _ _ v.val = 0 from v.property, map_zero]⟩
  invFun x := ⟨(skCoord n k (i + 1) hi).symm x.val, by
    change boundary _ _ _ = 0; apply (skCoord n k i (by omega)).injective
    rw [sk_boundary hi, LinearEquiv.apply_symm_apply, map_zero]; exact x.property⟩
  left_inv v := Subtype.ext (LinearEquiv.symm_apply_apply ..)
  right_inv x := Subtype.ext (LinearEquiv.apply_symm_apply ..)
  map_add' v w := Subtype.ext (map_add ..)

/-- **The unique top cycle representing a simplex-skeleton class.** In positive top
degree there are no incoming normalized boundaries in the skeleton. Consequently each
homology class has a unique representative as an integral cycle in ordered-face chains.
The ambient differential used to recognize these cycles is the usual alternating boundary.

Source: Derived here in computing A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §2.2, Exercise 16, p. 156, for the standard simplex. -/
def topCycle (n i : ℕ) : ↑(((Δ[n] : SSet.{0}).skeleton (i + 2) : SSet).homology
    (C := ModuleCat ℤ) (ModuleCat.of ℤ ℤ) (i + 1)) ≃+ LinearMap.ker (boundary (n + 1) (i + 1)) := by
  let X := sk n (i + 1); let C := K n (i + 1); let S := C.sc' (i + 2) (i + 1) i
  have dim := skDim n (i + 1)
  have zero : C.d (i + 2) (i + 1) = 0 :=
    (X.isZero_normalizedChainComplex_X_of_hasDimensionLT coeff (i + 2) (i + 2)).eq_zero_of_src _
  let e := asIso (HomologicalComplex.homologyMap (X.toNormalizedChainComplex coeff) (i + 1)) ≪≫
    (C.isoHomologyπ (i + 2) (i + 1) (by simp) zero).symm ≪≫
    C.cyclesIsoSc' (i + 2) (i + 1) i (by simp) (by simp) ≪≫ S.moduleCatCyclesIso
  exact e.toLinearEquiv.toAddEquiv.trans (cyclesInSk (n := n) (k := i + 1) (i := i) le_rfl).symm

/-- **Positive top homology of the actual simplicial skeleton.** The integral simplicial
homology of the $k$-skeleton of the standard $n$-simplex in degree $k>0$ is a free
module on the $k$-faces avoiding vertex zero. Here the homology is taken on the skeleton
subcomplex itself, using normalized chains for the calculation. In positive degrees
ordinary and reduced homology agree.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §2.2, Exercise 16, p. 156, poses the reduced rank calculation.
The marked representatives on the simplicial-set skeleton are derived here. -/
def skeletonTop (n i : ℕ) :
    ↑(((Δ[n] : SSet.{0}).skeleton (i + 2) : SSet).homology
      (C := ModuleCat ℤ) (ModuleCat.of ℤ ℤ) (i + 1)) ≃ₗ[ℤ]
      Chains n (i + 2) :=
  ((topCycle n i).trans (cycleCoordinates n (i + 1)).toAddEquiv).toIntLinearEquiv

theorem skeletonTop_rank (n i : ℕ) :
    Module.finrank ℤ ↑(((Δ[n] : SSet.{0}).skeleton (i + 2) : SSet).homology
      (C := ModuleCat ℤ) (ModuleCat.of ℤ ℤ) (i + 1)) = n.choose (i + 2) :=
  (skeletonTop n i).finrank_eq.trans (chainRank ..)

theorem skeletonTop_apply (n i : ℕ) (x) :
    skeletonTop n i x = cycleCoordinates n (i + 1) (topCycle n i x) := by rfl

theorem skeletonTop_symm_gen {n i : ℕ} (f : Face n (i + 2)) :
    (topCycle n i ((skeletonTop n i).symm (gen f))).val = boundary _ _ (gen (coneFace f)) := by
  change (topCycle n i ((topCycle n i).symm ((cycleCoordinates n (i + 1)).symm (gen f)))).val = _
  rw [AddEquiv.apply_symm_apply]; exact cycleCoordinates_symm_gen f

private theorem skBelow (n k i : ℕ) (hi : i + 1 < k) :
    IsZero (((Δ[n] : SSet.{0}).skeleton (k + 1) : SSet).homology (ModuleCat.of ℤ ℤ) (i + 1)) := by
  let X := sk n k; let C := K n k
  apply (HomologicalComplex.exactAt_iff_isZero_homology ..).mp
  rw [exactAt_iff_of_quasiIsoAt (X.toNormalizedChainComplex coeff)]
  apply (HomologicalComplex.exactAt_iff' _ (i + 2) (i + 1) i (by simp) (by simp)).mpr
  apply (ShortComplex.moduleCat_exact_iff_ker_sub_range _).mpr
  intro z hz
  obtain ⟨x, rfl⟩ := (skCoord n k (i + 1) hi.le).surjective z
  have hx : boundary (n + 1) (i + 1) x = 0 := by
    apply (skCoord n k i (by omega)).injective
    rw [sk_boundary, map_zero]; exact hz
  refine ⟨skCoord n k (i + 2) hi (cone x), ?_⟩
  change C.d _ _ (skCoord n k (i + 2) hi (cone x)) = skCoord n k (i + 1) hi.le x
  rw [← sk_boundary]
  exact congrArg _ (by simpa only [hx, map_zero, add_zero] using contraction n (i + 1) x)
/-- **Positive simplex-skeleton homology is concentrated in the top degree.**
Below the dimension bound $k$, a cycle in positive degree admits a cone filling still
inside the skeleton. Above $k$ there are no nondegenerate simplices. Thus the ordinary
integral simplicial homology vanishes in positive degrees other than $k$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §2.2, Exercise 16, p. 156, poses vanishing of reduced homology
below the top degree. The positive-degree statement uses the simplicial-set skeleton. -/
theorem skeletonOffTop (n k i : ℕ) (hi : i + 1 ≠ k) :
    IsZero (((Δ[n] : SSet.{0}).skeleton (k + 1) : SSet).homology (ModuleCat.of ℤ ℤ) (i + 1)) := by
  rcases lt_or_gt_of_ne hi with h | h
  · exact skBelow n k i h
  · have := skDim n k
    exact (sk n k).isZero_homology_of_hasDimensionLT coeff (i + 1) (k + 1) h
end SkeletalComparison

private def vertex (n k : ℕ) (v : Fin (n + 1)) : (sk n k) _⦋0⦌ :=
  ⟨stdSimplex.obj₀Equiv.symm v, (Δ[n] : SSet.{0}).mem_skeleton _ (by omega)⟩

private lemma vertex_eta {n k : ℕ} (x : (sk n k) _⦋0⦌) : vertex n k (x.val 0) = x :=
  Subtype.ext (stdSimplex.obj₀Equiv.symm_apply_apply x.val)

private lemma sk_connected (n k : ℕ) : (sk n (k + 1)).IsConnected := by
  let X := sk n (k + 1)
  have h (v : Fin (n + 1)) : SSet.π₀.mk (vertex n (k + 1) 0) = SSet.π₀.mk (vertex n (k + 1) v) := by
    let e := stdSimplex.edge n 0 v (Fin.zero_le _)
    let a : X _⦋1⦌ := ⟨e, (Δ[n] : SSet.{0}).mem_skeleton _ (by omega)⟩
    apply SSet.π₀.sound
    exact ⟨a, Subtype.ext (stdSimplex.obj₀Equiv.injective rfl),
      Subtype.ext (stdSimplex.obj₀Equiv.injective rfl)⟩
  apply (SSet.isConnected_iff _).mpr
  refine ⟨⟨fun x y ↦ ?_⟩, ⟨vertex n (k + 1) 0⟩⟩
  obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective x; obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective y
  simpa only [vertex_eta] using (h (x.val 0)).symm.trans (h (y.val 0))

private def zeroComponents (n : ℕ) : SSet.π₀ (sk n 0) ≃ Fin (n + 1) := by
  let X := sk n 0
  have dim := skDim n 0
  have well {x y : X _⦋0⦌} (a : X.Edge x y) : x.val 0 = y.val 0 := by
    have bad : a.edge ∈ X.degenerate 1 := by
      rw [X.degenerate_eq_univ_of_hasDimensionLT 1 1 (by decide)]; trivial
    rw [X.degenerate_eq_iUnion_range_σ] at bad
    obtain ⟨j, v, eq⟩ := Set.mem_iUnion.mp bad
    obtain rfl : j = 0 := Fin.ext (by omega)
    have he : X.δ 1 a.edge = X.δ 0 a.edge := by
      rw [← eq]; apply Subtype.ext; apply stdSimplex.obj₀Equiv.injective; rfl
    exact congrArg (fun u : X _⦋0⦌ ↦ u.val 0) (a.src_eq.symm.trans (he.trans a.tgt_eq))
  refine ⟨SSet.π₀.lift (fun x : X _⦋0⦌ ↦ x.val 0) (fun {_ _} e ↦ well e),
    fun v ↦ SSet.π₀.mk (vertex n 0 v), ?_, fun _ ↦ rfl⟩
  intro c; obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective c
  exact congrArg SSet.π₀.mk (vertex_eta x)

private def faceVertex (n : ℕ) : Fin (n + 1) ≃ Face (n + 1) 1 where
  toFun v := OrderEmbedding.ofStrictMono (fun _ ↦ v) (fun i j h ↦ (not_lt_of_ge (by omega) h).elim)
  invFun f := f 0
  left_inv _ := rfl
  right_inv f := RelEmbedding.ext fun i ↦ congrArg f (Fin.ext (by omega))

private def zeroCoord (n : ℕ) :
    Chains (n + 1) 1 ≃ₗ[ℤ] ↑((sk n 0).homology (C := ModuleCat ℤ) coeff 0) :=
  let E := (zeroComponents n).trans (faceVertex n)
  let iso := IsColimit.coconePointUniqueUpToIso
    (t := colimit.cocone (Discrete.functor (fun _ : SSet.π₀ (sk n 0) ↦ coeff)))
    (ModuleCat.finsuppCoconeIsColimit ℤ ℤ (SSet.π₀ (sk n 0))) (colimit.isColimit _)
  (Finsupp.domLCongr E.symm).trans (iso ≪≫ ((sk n 0).homology₀Iso coeff).symm).toLinearEquiv

private lemma zeroCoord_gen (n : ℕ) (f : Face (n + 1) 1) :
    (sk n 0).homology₀ε coeff (zeroCoord n (gen f)) = 1 := by
  let X := sk n 0; let E := (zeroComponents n).trans (faceVertex n)
  let q := ModuleCat.finsuppCoconeIsColimit ℤ ℤ (SSet.π₀ X)
  let r := coproductIsCoproduct (fun _ : SSet.π₀ X ↦ coeff)
  let e := q.coconePointUniqueUpToIso r
  let b := (X.homology₀Iso coeff)
  let tot := Sigma.desc (fun _ : SSet.π₀ X ↦ 𝟙 coeff)
  have hj : e.hom (Finsupp.single (E.symm f) 1) =
      Sigma.ι (fun _ : SSet.π₀ X ↦ coeff) (E.symm f) (1 : ℤ) :=
    DFunLike.congr_fun
      (congrArg ModuleCat.Hom.hom (q.comp_coconePointUniqueUpToIso_hom r ⟨E.symm f⟩)) (1 : ℤ)
  change (b.inv ≫ b.hom ≫ tot) (e.hom ((Finsupp.domLCongr (R := ℤ) (M := ℤ) E.symm) (gen f))) = 1
  rw [Iso.inv_hom_id_assoc, gen, Finsupp.domLCongr_single, hj]
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
    (Sigma.ι_comp_desc (fun _ : SSet.π₀ X ↦ 𝟙 coeff) (E.symm f))) (1 : ℤ)

private def emptyFace (v : ℕ) : Face v 0 :=
  OrderEmbedding.ofStrictMono Fin.elim0 (fun i ↦ Fin.elim0 i)

private def aug (n : ℕ) :=
  (Finsupp.lapply (emptyFace (n + 1)) : Chains (n + 1) 0 →ₗ[ℤ] ℤ).comp (boundary (n + 1) 0)

private lemma aug_gen {n : ℕ} (f : Face (n + 1) 1) : aug n (gen f) = 1 := by
  have e : delete f 0 = emptyFace _ := RelEmbedding.ext fun i ↦ Fin.elim0 i
  simp [aug, gen, boundary, e]

private lemma augmentation (n : ℕ) (x : Chains (n + 1) 1) :
    (sk n 0).homology₀ε coeff (zeroCoord n x) = aug n x := by
  suffices eq : ((sk n 0).homology₀ε coeff).hom.comp (zeroCoord n).toLinearMap = aug n from
    DFunLike.congr_fun eq x
  apply gen_ext; intro f; exact (zeroCoord_gen n f).trans (aug_gen f).symm

/-- **Reduced degree zero of the vertex skeleton.** The kernel of augmentation on the
ordinary simplicial homology of the discrete vertex skeleton is free on the differences
$[j]-[0]$ for $j\ne0$. In particular it has $n$ generators, not $n+1$: retaining all
vertices as independent classes instead computes unreduced homology.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §2.2, Exercise 16, p. 156, poses the reduced rank calculation.
The marked differences in the kernel of the simplicial augmentation are derived here. -/
def vertexReduced (n : ℕ) : LinearMap.ker
    ((((Δ[n] : SSet.{0}).skeleton 1 : SSet).homology₀ε (ModuleCat.of ℤ ℤ)).hom) ≃ₗ[ℤ]
      Chains n 1 := by
  let e := zeroCoord n
  have z (v : Chains (n + 1) 1) : aug n v = 0 ↔ boundary (n + 1) 0 v = 0 := by
    constructor
    · intro h; ext f
      have eq : f = emptyFace _ := RelEmbedding.ext fun j ↦ Fin.elim0 j
      exact eq ▸ h
    · intro h; change boundary _ 0 v _ = 0; rw [h]; rfl
  let t : LinearMap.ker (((sk n 0).homology₀ε coeff).hom) ≃+ LinearMap.ker (boundary (n + 1) 0) := {
    toFun := fun x ↦ ⟨e.symm x.val, (z _).mp (by rw [← augmentation]; simp [e])⟩
    invFun := fun v ↦ ⟨e v.val, (augmentation n v.val).trans ((z _).mpr v.property)⟩
    left_inv := fun _ ↦ Subtype.ext (e.apply_symm_apply _)
    right_inv := fun _ ↦ Subtype.ext (e.symm_apply_apply _)
    map_add' := fun _ _ ↦ Subtype.ext (map_add ..) }
  exact (t.trans (cycleCoordinates n 0).toAddEquiv).toIntLinearEquiv

/-- **Augmentation detects all degree-zero homology once edges are present.** Every
positive skeleton contains an edge from vertex zero to every other vertex. Its ordinary
integral degree-zero homology maps isomorphically to the coefficients under augmentation;
its reduced degree-zero homology therefore vanishes.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §2.2, Exercise 16, p. 156, for the reduced degree-zero result.
The statement for the simplicial augmentation itself is derived here. -/
theorem connected_aug_iso (n k : ℕ) : IsIso ((((Δ[n] : SSet.{0}).skeleton (k + 2) : SSet).homology₀ε
    (ModuleCat.of ℤ ℤ))) := by
  have := sk_connected n k
  exact inferInstanceAs (IsIso ((sk n (k + 1)).homology₀ε coeff))


-- First read the vertex in the coproduct of connected components.
private abbrev vh (n : ℕ) (j : Fin (n + 1)) := ((sk n 0).homology₀Iso coeff).inv
  (Sigma.ι (fun _ : SSet.π₀ (sk n 0) ↦ coeff) (SSet.π₀.mk (vertex n 0 j)) (1 : ℤ))

private lemma coord_v (n : ℕ) (j : Fin (n + 1)) : zeroCoord n (gen (faceVertex n j)) = vh n j := by
  let X := sk n 0; let F := (zeroComponents n).trans (faceVertex n)
  let q := ModuleCat.finsuppCoconeIsColimit ℤ ℤ (SSet.π₀ X)
  let r := coproductIsCoproduct (fun _ : SSet.π₀ X ↦ coeff)
  let e := q.coconePointUniqueUpToIso r
  change (X.homology₀Iso coeff).inv (e.hom ((Finsupp.domLCongr (R := ℤ) (M := ℤ) F.symm) _)) = _
  rw [gen, Finsupp.domLCongr_single]; apply congrArg ((X.homology₀Iso coeff).inv)
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
    (q.comp_coconePointUniqueUpToIso_hom r ⟨SSet.π₀.mk (vertex n 0 j)⟩)) (1 : ℤ)

private lemma vread (n : ℕ) (f : Face n 1) :
    ((vertexReduced n).symm (gen f)).val = vh n ((f 0).succ) - vh n 0 := by
  change zeroCoord n (((cycleCoordinates n 0).symm (gen f)).val) = _
  rw [cycleCoordinates_symm_gen, boundary_gen, Fin.sum_univ_two]
  have h0 : delete (coneFace f) 0 = faceVertex n (f 0).succ := by
    apply RelEmbedding.ext; intro i; have : i = 0 := Subsingleton.elim ..; subst i; rfl
  have h1 : delete (coneFace f) 1 = faceVertex n 0 := by
    apply RelEmbedding.ext; intro i; have : i = 0 := Subsingleton.elim ..; subst i; rfl
  simp [h0, h1, coord_v, sub_eq_add_neg]

-- Class of the specified vertex in the ordinary simplicial chain complex.
def vertexClass (n : ℕ) (j : Fin (n + 1)) :
    ↑(((Δ[n] : SSet.{0}).skeleton 1 : SSet).homology (C := ModuleCat ℤ) (ModuleCat.of ℤ ℤ) 0) :=
  let X := ((Δ[n] : SSet.{0}).skeleton 1 : SSet); let R := ModuleCat.of ℤ ℤ
  let v : X _⦋0⦌ := ⟨stdSimplex.obj₀Equiv.symm j, (Δ[n] : SSet.{0}).mem_skeleton _ (by decide)⟩
  ((X.chainComplex R).liftCycles (X.ιChainComplex v) 0 (by simp) (by simp) ≫
    (X.chainComplex R).homologyπ 0) (1 : ℤ)

private lemma vh_eq (n : ℕ) (j : Fin (n + 1)) : vh n j = vertexClass n j := by
  let X := sk n 0
  apply (X.homology₀Iso coeff).toLinearEquiv.injective
  change (X.homology₀Iso coeff).toLinearEquiv ((X.homology₀Iso coeff).toLinearEquiv.symm _) = _
  rw [LinearEquiv.apply_symm_apply]
  exact (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
    (X.liftCycles_ιChainComplex_homologyπ_homology₀Iso_hom coeff (vertex n 0 j))) (1 : ℤ)).symm

/-- **A marked generator is a difference of two vertex classes.** In the reduced homology
of the vertex skeleton, take the unit coordinate labeled by a nonzero vertex. Its image
in ordinary degree-zero homology is the class of that vertex minus the class of vertex
zero, with this order of subtraction.

Source: Derived here for A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §2.2, Exercise 16, p. 156, which poses the rank calculation, not this marking. -/
theorem vertexReduced_symm_gen (n : ℕ) (f : Face n 1) : ((vertexReduced n).symm (gen f)).val =
    vertexClass n (f 0).succ - vertexClass n 0 := by rw [vread, vh_eq, vh_eq]
end SimplexFaceChains
