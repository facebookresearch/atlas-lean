/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.FundamentalGroupoid.VanKampenSurjectivity
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
import Mathlib.Topology.Covering.FundamentalGroupCircle
import Mathlib.Tactic

/-! # Simply connected unions from triple intersections

The union need not have a basepoint common to the cover members. In the finite
induction the basepoint for the two-set van Kampen theorem is chosen anew at each
step. A loop in a union of open cover members has compact image and therefore lies in a
finite subunion.
-/

public noncomputable section
open Set Function Topology TopologicalSpace
namespace TripleIntersectionCover

variable {X ι : Type*} [TopologicalSpace X]

private lemma based_trivial {Y : Type*} [TopologicalSpace Y] [PathConnectedSpace Y] (x : Y)
    (h : ∀ g : FundamentalGroup Y x, g = 1) : SimplyConnectedSpace Y := by
  apply simply_connected_iff_loops_nullhomotopic.mpr
  refine ⟨inferInstance, fun y p ↦ ?_⟩
  let e := FundamentalGroup.fundamentalGroupMulEquivOfPathConnected y x
  have he : FundamentalGroup.fromPath (.mk p) = (1 : FundamentalGroup Y y) :=
    e.injective ((h _).trans e.map_one.symm)
  exact Path.Homotopic.Quotient.eq.mp (congrArg FundamentalGroup.toPath he)

private lemma binary {A B : Set X} (oa : IsOpen A) (ob : IsOpen B)
    (sa : IsSimplyConnected A) (sb : IsSimplyConnected B) (inter : IsPathConnected (A ∩ B)) :
    IsSimplyConnected (A ∪ B) := by
  let Y := ↥(A ∪ B)
  have : PathConnectedSpace Y := isPathConnected_iff_pathConnectedSpace.mp
    (sa.isPathConnected.union sb.isPathConnected inter.nonempty)
  let U : Bool → Opens Y := fun i ↦
    if i then ⟨Subtype.val ⁻¹' A, oa.preimage continuous_subtype_val⟩
    else ⟨Subtype.val ⁻¹' B, ob.preimage continuous_subtype_val⟩
  have eqv (S : Set X) (hs : S ⊆ A ∪ B) : ((Subtype.val : Y → X) ⁻¹' S) ≃ₜ S :=
    IsEmbedding.subtypeVal.homeomorphOfSubsetRange (by rwa [Subtype.range_coe])
  have ss (i : Bool) : SimplyConnectedSpace (U i) := by
    cases i
    · exact (eqv B subset_union_right).toHomotopyEquiv.simplyConnectedSpace_iff.mpr sb
    · exact (eqv A subset_union_left).toHomotopyEquiv.simplyConnectedSpace_iff.mpr sa
  have ov (i j : Bool) : IsPathConnected ((U i : Set Y) ∩ U j) := by
    have hab := inter.preimage_coe (inter_subset_left.trans subset_union_left : A ∩ B ⊆ A ∪ B)
    cases i <;> cases j
    · rw [inter_self]
      exact (show IsSimplyConnected (U false : Set Y) from ss false).isPathConnected
    · rw [inter_comm]; exact hab
    · exact hab
    · rw [inter_self]
      exact (show IsSimplyConnected (U true : Set Y) from ss true).isPathConnected
  have cover : IsOpenCover U := by
    apply IsOpenCover.mk; apply top_unique; intro y _
    rcases y.property with hy | hy
    · exact Opens.mem_iSup.mpr ⟨true, hy⟩
    · exact Opens.mem_iSup.mpr ⟨false, hy⟩
  obtain ⟨z, za, zb⟩ := inter.nonempty
  let x : Y := ⟨z, Or.inl za⟩
  have hx (i : Bool) : x ∈ U i := by cases i <;> assumption
  apply based_trivial x
  intro g
  obtain ⟨w, rfl⟩ := FundamentalGroup.vanKampen_surjective U hx cover (fun i j _ => ov i j) g
  let lift : (Monoid.CoprodI (fun i ↦ FundamentalGroup (U i) ⟨x, hx i⟩)) →* FundamentalGroup Y x :=
    Monoid.CoprodI.lift (fun i ↦ FundamentalGroup.map (ContinuousMap.subtypeVal _) ⟨x, hx i⟩)
  change lift w = 1
  induction w using Monoid.CoprodI.induction_left with
  | one => exact map_one _
  | @mul i c w ih =>
    have := ss i
    rw [Subsingleton.elim c 1, map_one, one_mul]; exact ih

private lemma attached_paths {B : Set X} (hb : IsPathConnected B) (V : ι → Set X)
    (piece : ∀ i, (V i).Nonempty → IsPathConnected (V i) ∧ (B ∩ V i).Nonempty) :
    IsPathConnected (B ∪ ⋃ i, V i) := by
  obtain ⟨b, hb'⟩ := hb.nonempty
  refine ⟨b, Or.inl hb', ?_⟩
  intro x hx
  rcases hx with h | h
  · exact (hb.joinedIn _ hb' _ h).mono subset_union_left
  · obtain ⟨i, hi⟩ := mem_iUnion.mp h
    obtain ⟨hp, hn⟩ := piece i ⟨x, hi⟩
    exact ((hb.union hp hn).joinedIn _ (Or.inl hb') _ (Or.inr hi)).mono
      (union_subset_union_right B (subset_iUnion V i))

/-- **Finite subunions with a distinguished cover member are simply connected.** Let
$B$ and all $U_i$ be simply connected open sets. Each $B\cap U_i$ must be path-connected
and nonempty. For every nonempty $U_i\cap U_j$, assume it is path-connected and meets
$B$. Then $B$ together with any finite selection of the $U_i$ is simply connected.
No common point of all the members is required.

Source: Derived here for the convex union problem posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §1.2, Exercise 2, p. 52, using the surjectivity in Theorem 1.20, p. 43. -/
theorem finite_union (B : Set X) (U : ι → Set X) (ob : IsOpen B) (ou : ∀ i, IsOpen (U i))
    (sb : IsSimplyConnected B) (su : ∀ i, IsSimplyConnected (U i))
    (meet : ∀ i, IsPathConnected (B ∩ U i)) (pairs : ∀ i j, (U i ∩ U j).Nonempty →
      IsPathConnected (U i ∩ U j) ∧ (B ∩ U i ∩ U j).Nonempty) (s : Finset ι) :
    IsSimplyConnected (B ∪ ⋃ i ∈ s, U i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using sb
  | @insert a s _ ih =>
    let V (j : s) := U j.val ∩ U a
    have paths := attached_paths (meet a) V (fun j hn ↦ by
      obtain ⟨hp, x, hx⟩ := pairs j.val a hn
      exact ⟨hp, x, ⟨hx.1.1, hx.2⟩, hx.1.2, hx.2⟩)
    have e : (B ∪ ⋃ i ∈ s, U i) ∩ U a = (B ∩ U a) ∪ ⋃ j, V j := by
      ext x; simp [V]; aesop
    have ans := binary (ob.union (isOpen_biUnion (fun i _ ↦ ou i))) (ou a) ih (su a) (e ▸ paths)
    rw [Finset.set_biUnion_insert, union_comm (U a) _, ← union_assoc]; exact ans

private lemma compact_capture {B : Set X} {U : ι → Set X} (ob : IsOpen B) (ou : ∀ i, IsOpen (U i))
    {K : Set X} (compact : IsCompact K) (inside : K ⊆ B ∪ ⋃ i, U i) :
    ∃ s : Finset ι, K ⊆ B ∪ ⋃ i ∈ s, U i := by
  classical
  let V : Option ι → Set X := Option.elim' B U
  have op (i) : IsOpen (V i) := by cases i <;> first | exact ob | exact ou _
  obtain ⟨s, hs⟩ := compact.elim_finite_subcover V op (fun x hx ↦ by
    rcases inside hx with h | h
    · exact mem_iUnion.mpr ⟨none, h⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.mp h; exact mem_iUnion.mpr ⟨some i, hi⟩)
  refine ⟨s.eraseNone, fun x hx ↦ ?_⟩
  obtain ⟨i, hi, hu⟩ := mem_iUnion₂.mp (hs hx)
  cases i with
  | none => exact Or.inl hu
  | some i => exact Or.inr (mem_iUnion₂.mpr ⟨i, by simpa using hi, hu⟩)

/-- **Finite support for filling a loop in an open union.** Suppose $B$ and the
$U_i$ are simply connected and open. Each $B\cap U_i$ is nonempty and path-connected,
and each nonempty $U_i\cap U_j$ is path-connected and meets $B$. Every loop in the
union, together with any prescribed compact subset of the union, lies in a finite
subunion containing $B$. The loop contracts there with its basepoint fixed.

Source: Derived here for the question posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §1.2, Exercise 2, p. 52. The exercise has a finite convex family. -/
theorem finite_filling (B : Set X) (U : ι → Set X) (ob : IsOpen B) (ou : ∀ i, IsOpen (U i))
    (sb : IsSimplyConnected B) (su : ∀ i, IsSimplyConnected (U i))
    (meet : ∀ i, IsPathConnected (B ∩ U i)) (pairs : ∀ i j, (U i ∩ U j).Nonempty →
      IsPathConnected (U i ∩ U j) ∧ (B ∩ U i ∩ U j).Nonempty)
    {x : X} (p : Path x x) (hp : range p ⊆ B ∪ ⋃ i, U i) (K : Set X) (hK : IsCompact K)
    (hsub : K ⊆ B ∪ ⋃ i, U i) : ∃ s : Finset ι, K ⊆ B ∪ ⋃ i ∈ s, U i ∧
      ∃ F : p.Homotopy (.refl x), ∀ z, F z ∈ B ∪ ⋃ i ∈ s, U i := by
  obtain ⟨s, hs⟩ := compact_capture ob ou ((isCompact_range p.continuous).union hK)
    (union_subset hp hsub)
  exact ⟨s, subset_union_right.trans hs,
    (isSimplyConnected_iff_exists_homotopy_refl_forall_mem.mp
      (finite_union B U ob ou sb su meet pairs s)).2 x p fun t ↦ hs (Or.inl (mem_range_self t))⟩

/-- **Simple connectivity with one distinguished open set.** Suppose $B$ and each
member of a possibly infinite family $U_i$ are simply connected open sets. Assume
$B\cap U_i$ is nonempty and path-connected for every $i$, and each nonempty
$U_i\cap U_j$ is path-connected and meets $B$. Then their union is simply connected.
Triple intersections away from $B$ need not be nonempty.

Source: Derived here for the finite convex problem posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §1.2, Exercise 2, p. 52, using Theorem 1.20, p. 43. -/
theorem anchored_union (B : Set X) (U : ι → Set X) (ob : IsOpen B) (ou : ∀ i, IsOpen (U i))
    (sb : IsSimplyConnected B) (su : ∀ i, IsSimplyConnected (U i))
    (meet : ∀ i, IsPathConnected (B ∩ U i)) (pairs : ∀ i j, (U i ∩ U j).Nonempty →
      IsPathConnected (U i ∩ U j) ∧ (B ∩ U i ∩ U j).Nonempty) :
    IsSimplyConnected (B ∪ ⋃ i, U i) := by
  apply isSimplyConnected_iff_exists_homotopy_refl_forall_mem.mpr
  refine ⟨attached_paths sb.isPathConnected U
    (fun i _ ↦ ⟨(su i).isPathConnected, (meet i).nonempty⟩), ?_⟩
  intro x p hp
  obtain ⟨s, _, F, hF⟩ := finite_filling B U ob ou sb su meet pairs p (range_subset_iff.mpr hp)
    ∅ isCompact_empty (empty_subset _)
  have inc := iUnion₂_subset (fun (i : ι) (_ : i ∈ s) ↦ subset_iUnion U i)
  exact ⟨F, fun z ↦ union_subset_union_right B inc (hF z)⟩

/-- **A nonempty family of simply connected opens with path-connected pairwise intersections and
nonempty triple intersections has simply connected union.**
Let a nonempty family of simply connected open sets have path-connected pairwise
intersections and nonempty triple intersections. Its union is simply connected. There
is no finiteness assumption or choice of a common point in all members.

Source: Derived here from the finite convex case posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §1.2, Exercise 2, p. 52. -/
theorem triple_union [Nonempty ι] (U : ι → Set X) (ou : ∀ i, IsOpen (U i))
    (su : ∀ i, IsSimplyConnected (U i)) (pair : ∀ i j, IsPathConnected (U i ∩ U j))
    (triple : ∀ i j k, (U i ∩ U j ∩ U k).Nonempty) : IsSimplyConnected (⋃ i, U i) := by
  obtain ⟨b⟩ := ‹Nonempty ι›
  have h := anchored_union (U b) U (ou b) ou (su b) su (pair b)
    (fun i j _ ↦ ⟨pair i j, triple b i j⟩)
  rwa [union_eq_right.mpr (subset_iUnion U b)] at h

/-- **Simple connectivity of unions of convex open sets with triple intersections.**
Let a nonempty family of convex open subsets of a real topological vector space have
nonempty intersection for every triple of indices, allowing repetitions. Its union is
simply connected, even if the family is infinite or has no common point.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §1.2, Exercise 2, p. 52, for finitely many convex opens in Euclidean space.
The indexed topological vector space version is derived here. -/
theorem convex_union {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [ContinuousAdd E] [ContinuousSMul ℝ E] [Nonempty ι] (U : ι → Set E)
    (ou : ∀ i, IsOpen (U i)) (cv : ∀ i, Convex ℝ (U i))
    (triple : ∀ i j k, (U i ∩ U j ∩ U k).Nonempty) : IsSimplyConnected (⋃ i, U i) := by
  apply triple_union U ou _ _ triple
  · intro i; have := (cv i).contractibleSpace ((triple i i i).mono inter_subset_right)
    exact inferInstanceAs (SimplyConnectedSpace (U i))
  · intro i j; exact ((cv i).inter (cv j)).isPathConnected ((triple i j j).mono inter_subset_left)

private def form : Fin 3 → ℂ →L[ℝ] ℝ :=
  ![Complex.reCLM, Complex.imCLM, -(Complex.reCLM + Complex.imCLM)]

private def planes (i : Fin 3) : Set ℂ := {z | 0 < form i z}
private lemma plane₀ (z : ℂ) : z ∈ planes 0 ↔ 0 < z.re := Iff.rfl
private lemma plane₁ (z : ℂ) : z ∈ planes 1 ↔ 0 < z.im := Iff.rfl
private lemma plane₂ (z : ℂ) : z ∈ planes 2 ↔ 0 < -(z.re + z.im) := Iff.rfl

private lemma punctured_not_sc : ¬ IsSimplyConnected ({0}ᶜ : Set ℂ) := by
  intro sc
  have rad : ContractibleSpace (Ioi (0 : ℝ)) :=
    (convex_Ioi (0 : ℝ)).contractibleSpace ⟨1, zero_lt_one⟩
  let polar : ({0}ᶜ : Set ℂ) ≃ₜ Circle × Ioi (0 : ℝ) := homeomorphUnitSphereProd ℂ
  let radius := (ContractibleSpace.hequiv_unit (Ioi (0 : ℝ))).some
  let e := polar.toHomotopyEquiv.trans (((ContinuousMap.HomotopyEquiv.refl Circle).prodCongr
    radius).trans (Homeomorph.prodPUnit Circle).toHomotopyEquiv)
  have circle : SimplyConnectedSpace Circle := e.simplyConnectedSpace_iff.mp sc
  have : SimplyConnectedSpace UnitAddCircle :=
    (AddCircle.homeomorphCircle (T := 1) one_ne_zero).toHomotopyEquiv.simplyConnectedSpace
  let w := AddCircle.windingNumberIso (0 : UnitAddCircle)
  have eq := congrArg w (Subsingleton.elim (w.symm (Multiplicative.ofAdd (1 : ℤ)))
    (w.symm (Multiplicative.ofAdd 0)))
  simp only [MulEquiv.apply_symm_apply] at eq
  exact (one_ne_zero : (1 : ℤ) ≠ 0) (congrArg (fun n : Multiplicative ℤ ↦ n.toAdd) eq)

/-- **Pairwise intersections do not suffice for simple connectivity of a convex union.**
There are three open convex sets in the plane whose pairwise intersections are all
nonempty and whose total intersection is empty. Their union is the punctured plane
and is not simply connected.

Source: Derived here to test the triple-intersection hypothesis in the problem posed as an
exercise in A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §1.2, Exercise 2, p. 52. For circle winding see §1.1,
Theorem 1.7, pp. 29–31. -/
theorem pairwise_counterexample : ∃ U : Fin 3 → Set ℂ,
    (∀ i, IsOpen (U i) ∧ Convex ℝ (U i)) ∧ (∀ i j, (U i ∩ U j).Nonempty) ∧
    (⋂ i, U i) = ∅ ∧ (⋃ i, U i) = {0}ᶜ ∧ ¬ IsSimplyConnected (⋃ i, U i) := by
  have cover : (⋃ i, planes i) = {0}ᶜ := by
    ext z; rw [mem_iUnion]
    constructor
    · rintro ⟨i, hi⟩ h; change z = 0 at h; subst z
      change 0 < form i 0 at hi; simp at hi
    · intro h; by_contra! out
      have a := mt (plane₀ z).mpr (out 0)
      have b := mt (plane₁ z).mpr (out 1)
      have c := mt (plane₂ z).mpr (out 2)
      apply h; apply Complex.ext <;> simp <;> linarith
  refine ⟨planes, fun i ↦ ⟨isOpen_lt continuous_const (form i).continuous,
    convex_halfSpace_gt (form i).toLinearMap.isLinear _⟩, ?_, ?_, cover, cover ▸ punctured_not_sc⟩
  · have ab : (planes 0 ∩ planes 1).Nonempty := ⟨⟨1, 1⟩, by norm_num [plane₀], by norm_num [plane₁]⟩
    have ac : (planes 0 ∩ planes 2).Nonempty :=
      ⟨⟨1, -2⟩, by norm_num [plane₀], by norm_num [plane₂]⟩
    have bc : (planes 1 ∩ planes 2).Nonempty :=
      ⟨⟨-2, 1⟩, by norm_num [plane₁], by norm_num [plane₂]⟩
    intro i j; fin_cases i <;> fin_cases j <;> simp only [inter_self] <;>
      first | exact ab | exact ac | exact bc | exact ab.mono inter_subset_left |
        exact ab.mono inter_subset_right | exact ac.mono inter_subset_right |
        exact inter_comm .. ▸ ab | exact inter_comm .. ▸ ac | exact inter_comm .. ▸ bc
  · apply eq_empty_iff_forall_notMem.mpr; intro z hz
    have a := (plane₀ z).mp (mem_iInter.mp hz 0); have b := (plane₁ z).mp (mem_iInter.mp hz 1)
    have c := (plane₂ z).mp (mem_iInter.mp hz 2); linarith

end TripleIntersectionCover
