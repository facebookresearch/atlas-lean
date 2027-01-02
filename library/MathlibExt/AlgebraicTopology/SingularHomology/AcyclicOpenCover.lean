/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.SingularHomology.Reduced
public import MathlibExt.AlgebraicTopology.SingularHomology.Sphere.Homology
import Mathlib.Analysis.Normed.Module.Normalize
import MathlibExt.AlgebraicTopology.EilenbergSteenrod.MayerVietorisExact
import Mathlib.Tactic

/-! # Sharp homological dimension bounds for finite acyclic open covers

The Mayer–Vietoris induction uses only one homological degree per intersection.
The first connecting map needs special care: a nonempty path-connected intersection has zero
reduced zeroth homology and ordinary zeroth homology isomorphic to the coefficient group.

For sharpness, the coordinate hemispheres and one negative-sum hemisphere give
$d+2$ open sets on the round $d$-sphere.
-/

public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicTopology Set Topology
universe u
namespace AcyclicOpenCover

abbrev Vanishes (R : AddCommGrpCat.{u}) (k : ℕ) (X : Type u) [TopologicalSpace X] : Prop :=
  IsZero (reducedSingularHomology AddCommGrpCat R k (TopCat.of X))

variable {R : AddCommGrpCat.{u}}
private abbrev E (R : AddCommGrpCat.{u}) := (singularHomologyIntTheory.{u} R).obj
private abbrev H (R : AddCommGrpCat.{u}) (k : ℕ) :=
  (singularHomologyFunctor.{u} AddCommGrpCat.{u} k).obj R

private lemma transport {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {k : ℕ}
    (e : X ≃ₜ Y) (h : Vanishes R k Y) : Vanishes R k X :=
  h.of_iso ((reducedSingularHomologyFunctor AddCommGrpCat R k).mapIso (TopCat.isoOfHomeo e))

private lemma empty (X : Type u) [TopologicalSpace X] [IsEmpty X] (k : ℕ) : Vanishes R k X := by
  let Z := TopCat.of X
  have z := (HomologicalComplex.homologyFunctor AddCommGrpCat (.down ℕ) k).map_isZero
    (isZero_singularChainFunctor_of_isEmpty AddCommGrpCat R Z)
  have hz := IsZero.of_mono (kernel.ι ((singularHomologyAugmentation AddCommGrpCat R k).app Z)) z
  exact hz.of_iso (reducedSingularHomologyObjIso AddCommGrpCat R k Z)

private def cmp (k : ℕ) : (E R).H (k : ℤ) ≅ H R k := singularHomologyNatToIntIso _ R k

private lemma positive {X : TopCat.{u}} (k : ℕ) (h : Vanishes R (k + 1) X) :
    IsZero (((E R).H ((k + 1 : ℕ) : ℤ)).obj X) :=
  h.of_iso ((cmp (R := R) (k + 1)).app X ≪≫
    ((reducedSingularHomologyFunctorIso AddCommGrpCat R (k + 1) (by omega)).app X).symm)

private lemma aug_mono {X : TopCat.{u}} {k : ℕ} (h : Vanishes R k X) :
    Mono (((E R).H (k : ℤ)).map (TopCat.isTerminalPUnit.from X)) := by
  let f := TopCat.isTerminalPUnit.from X
  have hk := h.of_iso (reducedSingularHomologyObjIso AddCommGrpCat R k X).symm
  have hm : Mono ((H R k).map f) := Preadditive.mono_of_isZero_kernel _ hk
  let e := cmp (R := R) k
  have he : ((E R).H (k : ℤ)).map f ≫ e.hom.app _ = e.hom.app X ≫ (H R k).map f :=
    e.hom.naturality f
  have : Mono (((E R).H (k : ℤ)).map f ≫ e.hom.app _) := he ▸ (inferInstance : Mono _)
  exact mono_of_mono _ (e.hom.app _)

-- The intersection need not have zero ordinary H₀. Vanishing of its reduced group
-- makes its augmentation mono, hence also its signed inclusion into the two pieces.
private lemma two (U : OrderedTwoSetCover.{u}) (k : ℕ)
    (hl : Vanishes R (k + 1) U.left) (hr : Vanishes R (k + 1) U.right)
    (hi : Vanishes R k (U.left ∩ U.right : Set U.X)) : Vanishes R (k + 1) U.X := by
  let d : ℤ := ((k + 1 : ℕ) : ℤ)
  let S := (E R).mayerVietorisSequence d U
  have ex := TopPair.HomologyTheoryData.IsExact.exact_mayerVietorisSequence (E R) d U
  have zl : IsZero (((E R).H d).obj (TopCat.of U.left)) := positive k hl
  have zr : IsZero (((E R).H d).obj (TopCat.of U.right)) := positive k hr
  have before : S.map' 1 2 = 0 := ((biprod_isZero_iff _ _).mpr ⟨zl, zr⟩).eq_of_src _ _
  have after : Mono (S.map' 3 4) := by
    change Mono (((E R).mayerVietorisToPiecesNatTrans (d - 1)).app U)
    rw [show d-1 = (k : ℤ) by dsimp [d]; omega,
      TopPair.HomologyTheoryData.mayerVietorisToPiecesNatTrans_app]
    let F := (E R).H (k : ℤ)
    let i := OrderedTwoSetCover.interToLeft.app U
    let j := TopCat.isTerminalPUnit.from (OrderedTwoSetCover.leftFunctor.obj U)
    have hm := aug_mono (R := R) (X := TopCat.of (U.left ∩ U.right : Set U.X)) (k := k) hi
    have fac : F.map i ≫ F.map j = F.map (TopCat.isTerminalPUnit.from _) := by
      exact (F.map_comp i j).symm.trans (congrArg F.map (TopCat.isTerminalPUnit.hom_ext _ _))
    have : Mono (F.map i ≫ F.map j) := fac ▸ hm
    have : Mono (F.map i) := mono_of_mono _ (F.map j)
    exact mono_of_mono_fac (biprod.lift_fst (F.map i) _)
  have zd : S.map' 2 3 = 0 := (ex.exact 2).mono_g_iff.mp after
  have zX : IsZero (((E R).H d).obj U.X) := (ex.exact 1).isZero_X₂ before zd
  let e := (reducedSingularHomologyFunctorIso AddCommGrpCat R (k + 1) (by omega)).app U.X
  exact zX.of_iso (e ≪≫ ((cmp (R := R) (k + 1)).app U.X).symm)

variable {X : Type u} [TopologicalSpace X]
private lemma union_step (A B : Set X) (hA : IsOpen A) (hB : IsOpen B) (k : ℕ)
    (la : Vanishes R (k + 1) A) (lb : Vanishes R (k + 1) B) (lc : Vanishes R k (A ∩ B : Set X)) :
    Vanishes R (k + 1) (A ∪ B : Set X) := by
  let Y := ↥(A ∪ B)
  let L := (Subtype.val : Y → X) ⁻¹' A
  let M := (Subtype.val : Y → X) ⁻¹' B
  have cover : (univ : Set Y) ⊆ interior L ∪ interior M := by
    rw [(hA.preimage continuous_subtype_val).interior_eq,
      (hB.preimage continuous_subtype_val).interior_eq]
    intro y _; exact y.property
  let U : OrderedTwoSetCover := ⟨TopCat.of Y, L, M, cover⟩
  have eq (s : Set X) (hs : s ⊆ A ∪ B) : ((Subtype.val : Y → X) ⁻¹' s) ≃ₜ s :=
    Topology.IsEmbedding.subtypeVal.homeomorphOfSubsetRange (by rwa [Subtype.range_coe])
  exact two U k (transport (eq A subset_union_left) la) (transport (eq B subset_union_right) lb)
    (transport (eq (A ∩ B) (inter_subset_left.trans subset_union_left)) lc)

variable {ι : Type*}

-- Retain just the diagonal j + |t| = k + 1. Intersecting the remaining cover with
-- its last member spends one degree and adds that member to every index selection.
private lemma union_bound (s : Finset ι) (U : ι → Set X) (k : ℕ) (size : s.card ≤ k + 1)
    (ho : ∀ i ∈ s, IsOpen (U i))
    (localH : ∀ t ⊆ s, t.Nonempty → ∀ j : ℕ, j + t.card = k + 1 →
      Vanishes R j (⋂ i ∈ t, U i : Set X)) : Vanishes R k (⋃ i ∈ s, U i : Set X) := by
  classical
  induction s using Finset.induction_on generalizing U k with
  | empty =>
    rw [show (⋃ i ∈ (∅ : Finset ι), U i) = ∅ by ext; simp]
    exact empty _ _
  | @insert a s ha ih =>
    have single := localH {a} (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self ..))
      (Finset.singleton_nonempty _) k (by simp)
    have za : Vanishes R k (U a) := by
      rwa [show (⋂ i ∈ ({a} : Finset ι), U i) = U a by ext; simp] at single
    by_cases hs : s = ∅
    · subst s
      rw [show (⋃ i ∈ insert a (∅ : Finset ι), U i) = U a by ext; simp]; exact za
    have hs' := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hs)
    rw [Finset.card_insert_of_notMem ha] at size
    cases k with
    | zero => omega
    | succ k =>
      let A := ⋃ i ∈ s, U i
      let V (i : ι) := U i ∩ U a
      have sub := Finset.subset_insert a s
      have os (i : ι) (hi : i ∈ s) := ho i (sub hi)
      have oa := ho a (Finset.mem_insert_self ..)
      have op : IsOpen A := isOpen_iUnion fun i ↦ isOpen_iUnion fun hi ↦ os i hi
      have zA : Vanishes R (k + 1) A := ih U (k + 1) (by omega) os
        (fun t ht ↦ localH t (ht.trans sub))
      have zI : Vanishes R k (⋃ i ∈ s, V i : Set X) := by
        apply ih V k (by omega) (fun i hi ↦ (os i hi).inter oa)
        intro t ht ne j hj
        have hne : a ∉ t := fun h ↦ ha (ht h)
        have zi := localH (insert a t) (Finset.insert_subset_insert _ ht)
          (Finset.insert_nonempty ..) j (by rw [Finset.card_insert_of_notMem hne]; omega)
        have sets : (⋂ i ∈ t, V i : Set X) = ⋂ i ∈ insert a t, U i := by
          ext x; simp only [mem_iInter, V, mem_inter_iff, Finset.mem_insert]
          obtain ⟨b, hb⟩ := ne
          constructor
          · intro h i hi; rcases hi with rfl | hmem
            · exact (h b hb).2
            · exact (h i hmem).1
          · intro h i hi; exact ⟨h i (.inr hi), h a (.inl rfl)⟩
        rw [sets]; exact zi
      have sets : (⋃ i ∈ s, V i : Set X) = A ∩ U a := by simp [A, V, iUnion_inter]
      rw [sets] at zI
      rw [show (⋃ i ∈ insert a s, U i) = A ∪ U a by ext x; simp [A, or_comm]]
      exact union_step A (U a) op oa k zA za zI

/-- **A degree-by-degree vanishing test for a finite open cover.** Suppose $n$ open sets
cover $X$, and $n\le k+1$. For each nonempty selection of $r$ of the sets, require only
that its intersection have zero reduced singular homology in degree $k+1-r$, with one
fixed abelian coefficient group. Then the reduced homology of $X$ vanishes in degree $k$.
No paracompactness or contractibility is required.

Source: Derived here from the acyclic-intersections question posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §2.2, Exercise 33, p. 158; pp. 149–150 describe the Mayer–Vietoris sequence. -/
theorem degree_bound [Fintype ι] (U : ι → Set X) (ho : ∀ i, IsOpen (U i))
    (covers : (⋃ i, U i) = univ) (k : ℕ) (size : Fintype.card ι ≤ k + 1)
    (localH : ∀ t : Finset ι, t.Nonempty → ∀ j : ℕ, j + t.card = k + 1 →
      Vanishes R j (⋂ i ∈ t, U i : Set X)) : Vanishes R k X := by
  classical
  have h := union_bound (R := R) Finset.univ U k (by simpa using size)
    (fun i _ ↦ ho i) (fun t _ ↦ localH t)
  have hu : Vanishes R k (univ : Set X) := by
    rwa [show (⋃ i ∈ (Finset.univ : Finset ι), U i) = univ by simpa using covers] at h
  exact transport (Homeomorph.Set.univ X).symm hu

/-- **Homology above a finite acyclic cover vanishes.** Let a space be covered by $n$
open sets. If every nonempty finite selection has intersection either empty or acyclic
for reduced singular homology with coefficients in $G$, then $\widetilde H_k(X;G)=0$
whenever $k\ge n-1$ and $k\ge0$. The total intersection may be empty and $X$ need not be connected.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §2.2, Exercise 33, p. 158. The coefficient-group formulation is derived here. -/
theorem acyclic_bound [Fintype ι] (U : ι → Set X) (ho : ∀ i, IsOpen (U i))
    (covers : (⋃ i, U i) = univ)
    (acyclic : ∀ t : Finset ι, t.Nonempty → (⋂ i ∈ t, U i : Set X) = ∅ ∨
      ∀ j, Vanishes R j (⋂ i ∈ t, U i : Set X)) (k : ℕ) (size : Fintype.card ι ≤ k + 1) :
    Vanishes R k X := by
  apply degree_bound U ho covers k size
  intro t ne j _; rcases acyclic t ne with e | h
  · rw [e]; exact empty _ _
  · exact h j

open Metric NormedSpace unitInterval
abbrev Round (d : ℕ) := sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1

private def score (d : ℕ) : Option (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] ℝ
  | some i => EuclideanSpace.proj i
  | none => -(∑ i : Fin (d + 1), EuclideanSpace.proj i)

/-- **Coordinate and negative-sum hemispheres on a round sphere.** On the
unit sphere in $\mathbb R^{d+1}$ take one open hemisphere $x_i>0$ for each coordinate,
and one more defined by $\sum_i x_i<0$.

Source: This explicit family is derived here for the sharpness question posed as an exercise in
A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's
online edition, §2.2, Exercise 33, p. 158; the exercise does not prescribe the cover. -/
def hemisphere (d : ℕ) (i : Option (Fin (d + 1))) : Set (Round d) := {x | 0 < score d i x.val}

theorem hemisphere_some (d : ℕ) (i : Fin (d + 1)) (x : Round d) :
    x ∈ hemisphere d (some i) ↔ 0 < x.val i := Iff.rfl

theorem hemisphere_none (d : ℕ) (x : Round d) : x ∈ hemisphere d none ↔ (∑ i, x.val i) < 0 := by
  change 0 < (-(∑ i : Fin (d + 1), EuclideanSpace.proj i) : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] ℝ)
    x.val ↔ _
  simp [PiLp.proj_apply]

private lemma hemi_cover (d : ℕ) : (⋃ i, hemisphere d i) = univ := by
  apply eq_univ_of_forall; intro x; rw [mem_iUnion]
  by_cases h : ∃ i, 0 < x.val i
  · obtain ⟨i, hi⟩ := h; exact ⟨some i, hi⟩
  · push Not at h; refine ⟨none, (hemisphere_none d x).mpr ?_⟩
    have ne : ∃ i, x.val i < 0 := by
      by_contra! hn; apply ne_zero_of_mem_unit_sphere x
      ext i; exact le_antisymm (h i) (hn i)
    obtain ⟨i, hi⟩ := ne
    exact Finset.sum_neg' (fun j _ ↦ h j) ⟨i, Finset.mem_univ _, hi⟩

private lemma meet_contractible (d : ℕ) (s : Finset (Option (Fin (d + 1)))) (hs : s.Nonempty)
    (b : ↥(⋂ i ∈ s, hemisphere d i)) : ContractibleSpace ↥(⋂ i ∈ s, hemisphere d i) := by
  let Y := ↥(⋂ i ∈ s, hemisphere d i)
  let v (q : I × Y) := (1 - q.1.val) • q.2.val.val + q.1.val • b.val.val
  have cv : Continuous v :=
    ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
    (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))).add
    ((continuous_subtype_val.comp continuous_fst).smul continuous_const)
  have pos (q : I × Y) (i) (hi : i ∈ s) : 0 < score d i (v q) := by
    have h₁ : 0 < score d i q.2.val.val := mem_iInter₂.mp q.2.property i hi
    have h₂ : 0 < score d i b.val.val := mem_iInter₂.mp b.property i hi
    simp only [v, map_add, map_smul, smul_eq_mul]
    by_cases h : q.1.val = 0
    · simpa [h] using h₁
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr q.1.property.2) h₁.le)
        (mul_pos (lt_of_le_of_ne q.1.property.1 (Ne.symm h)) h₂)
  have nz (q : I × Y) : v q ≠ 0 := by
    obtain ⟨i, hi⟩ := hs; intro h; simpa [h] using pos q i hi
  let point (q : I × Y) : Round d :=
    ⟨normalize (v q), mem_sphere_zero_iff_norm.mpr (norm_normalize (nz q))⟩
  have keep (q : I × Y) : point q ∈ ⋂ i ∈ s, hemisphere d i := by
    apply mem_iInter₂.mpr; intro i hi
    change 0 < score d i (‖v q‖⁻¹ • v q)
    rw [map_smul, smul_eq_mul]; exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr (nz q))) (pos q i hi)
  apply (contractible_iff_id_nullhomotopic Y).mpr
  refine ⟨b, ⟨{toFun := fun q ↦ ⟨point q, keep q⟩
               continuous_toFun := (((cv.norm.inv₀ fun q ↦ norm_ne_zero_iff.mpr (nz q)).smul
                 cv).subtype_mk _).subtype_mk _
               map_zero_left := ?_, map_one_left := ?_}⟩⟩
  · intro x; apply Subtype.ext; apply Subtype.ext
    change normalize (v (0, x)) = x.val.val
    simp [v, normalize_eq_self_of_norm_eq_one (norm_eq_of_mem_sphere x.val)]
  · intro x; apply Subtype.ext; apply Subtype.ext
    change normalize (v (1, x)) = b.val.val
    simp [v, normalize_eq_self_of_norm_eq_one (norm_eq_of_mem_sphere b.val)]

/-- **A sharp good cover in every sphere dimension.** The $d+2$ coordinate and negative-sum
hemispheres cover the round $d$-sphere. Every member is open and each intersection of a
nonempty selection is empty or contractible. This includes the two-point sphere $S^0$.

Source: Derived here for the examples requested in the problem posed as an exercise in
A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's
online edition, §2.2, Exercise 33, p. 158. -/
theorem hemisphere_cover (d : ℕ) : (∀ i, IsOpen (hemisphere d i)) ∧ (⋃ i, hemisphere d i) = univ ∧
    ∀ s : Finset (Option (Fin (d + 1))), s.Nonempty → (⋂ i ∈ s, hemisphere d i) = ∅ ∨
      ContractibleSpace ↥(⋂ i ∈ s, hemisphere d i) := by
  refine ⟨fun i ↦ isOpen_lt continuous_const ((score d i).continuous.comp continuous_subtype_val),
    hemi_cover d, ?_⟩
  intro s ne; rcases eq_empty_or_nonempty (⋂ i ∈ s, hemisphere d i) with e | ⟨b, hb⟩
  · exact Or.inl e
  · exact Or.inr (meet_contractible d s ne ⟨b, hb⟩)

private lemma sphere_nonzero (d : ℕ) : ¬ Vanishes (AddCommGrpCat.of ℤ) d (Round d) := by
  intro h
  have hs : Vanishes (AddCommGrpCat.of ℤ) d (TopCat.sphere.{0} d) := transport Homeomorph.ulift h
  have hz := hs.of_iso (reducedSphereHomologyIso (AddCommGrpCat.of ℤ) d).symm
  have eq := hz.eq_of_src (𝟙 (AddCommGrpCat.of ℤ)) 0
  exact one_ne_zero (ConcreteCategory.congr_hom eq (1 : ℤ))

/-- **A lower bound on the size of acyclic open covers of spheres.** If every
intersection of a nonempty selection of a finite open cover is empty or has zero reduced
integral singular homology in all nonnegative degrees, the cover has at least $d+2$
members.

Source: Sharpness is posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §2.2, Exercise 33, p. 158; §2.1, Corollary 2.14, p. 114 gives sphere homology.
The minimum-cover formulation is derived here. -/
theorem sphere_lower_bound (d : ℕ) [Fintype ι] (U : ι → Set (Round d))
    (ho : ∀ i, IsOpen (U i)) (covers : (⋃ i, U i) = univ)
    (acyclic : ∀ t : Finset ι, t.Nonempty → (⋂ i ∈ t, U i) = ∅ ∨
      ∀ j, Vanishes (AddCommGrpCat.of ℤ) j (⋂ i ∈ t, U i : Set (Round d))) :
    d + 2 ≤ Fintype.card ι := by
  by_contra! h
  exact sphere_nonzero d (acyclic_bound U ho covers acyclic d (by omega))

end AcyclicOpenCover
