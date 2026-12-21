/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Topology.Homotopy.WeakProductSupport
public import MathlibExt.Topology.Homotopy.HomotopyGroupPi
import Mathlib.Tactic

/-! # Coordinate homotopy classes in a weak product -/
noncomputable section
open Set Function Filter Topology ContinuousMap HomotopyGroup
open scoped RestrictedProduct unitInterval Topology.Homotopy

namespace WeakProduct
variable {ι : Type*} (X : ι → Type*) [∀ i, TopologicalSpace (X i)] (b : ∀ i, X i)
local notation "W" => RestrictedProduct X (fun i ↦ {b i}) cofinite

/-- **The base tuple as a point of the weak product.** -/
public def origin : W := ⟨b, .of_forall fun _ ↦ rfl⟩
omit [∀ i, TopologicalSpace (X i)] in
public theorem origin_apply (i : ι) : origin X b i = b i := by rfl

/-- **Evaluation at coordinate `i` on the weak product**, as a continuous map. -/
public def projection (i : ι) : C(W, X i) := ⟨fun x ↦ x i, RestrictedProduct.continuous_eval i⟩

public theorem projection_apply (i : ι) (z : W) : projection X b i z = z i := by rfl

public theorem projection_origin (i : ι) : projection X b i (origin X b) = b i := by rfl

private def ambient : C(W, ∀ i, X i) := ⟨(⇑), RestrictedProduct.continuous_coe⟩

private def padded (s : Finset ι) : C((∀ i, X i), W) := by
  classical
  let f (z : ∀ i, X i) : W := ⟨fun i ↦ if i ∈ s then z i else b i,
    s.eventually_cofinite_notMem.mono fun i hi ↦ by simp [hi]⟩
  exact ⟨f, (continuous_bounded X b f s (fun _ i hi ↦ by simp [f, hi])).mpr (fun i ↦ by
    by_cases h : i ∈ s
    · simpa [f, h] using (continuous_apply i : Continuous fun z : ∀ j, X j ↦ z i)
    · simpa [f, h] using (continuous_const : Continuous fun _ : (∀ j, X j) ↦ b i))⟩

private lemma pad_in (s : Finset ι) (i : ι) (hi : i ∈ s) (z :
    ∀ i, X i) : padded X b s z i = z i := by
  classical
  change (if i ∈ s then z i else b i) = _
  simp [hi]

private lemma pad_out (s : Finset ι) (i : ι) (hi : i ∉ s) (z :
    ∀ i, X i) : padded X b s z i = b i := by
  classical
  change (if i ∈ s then z i else b i) = _
  simp [hi]

private lemma pad_mark (s : Finset ι) : padded X b s b = origin X b := by
  classical
  ext i; by_cases h : i ∈ s
  · exact pad_in X b s i h b
  · exact pad_out X b s i h b

private lemma pad_keep (s : Finset ι) (z : W) (h :
    ∀ i, i ∉ s → z i = b i) : padded X b s z = z := by
  ext i; by_cases hi : i ∈ s
  · exact pad_in X b s i hi z
  · exact (pad_out X b s i hi z).trans (h i hi).symm

private lemma loop_bound [∀ i, T1Space (X i)] {N : Type*} (p : GenLoop N W (origin X b)) :
    ∃ s : Finset ι, ∀ t i, i ∉ s → p t i = b i := by
  classical
  let h := compact_support X b (range p) (isCompact_range p.val.continuous)
  refine ⟨h.toFinset, fun t i hi ↦ ?_⟩; by_contra bad
  exact hi (h.mem_toFinset.mpr ⟨p t, mem_range_self t, bad⟩)

private def coord (k : ℕ) :=
  MonoidHom.pi (fun i : ι ↦ mapOfEqMonoidHom (N :=
  Fin (k + 1)) (projection X b i) (projection_origin X b i))

private lemma detected [∀ i, T1Space (X i)] (k : ℕ) : Injective (coord X b k) := by
  classical
  rintro ⟨p⟩ ⟨q⟩ h
  let A := ambient X b
  let P := GenLoop.mapOfEq A (show A (origin X b) = b from rfl) p
  let Q := GenLoop.mapOfEq A (show A (origin X b) = b from rfl) q
  have eq : (⟦P⟧ : π_ (k + 1) (∀ i, X i) b) = ⟦Q⟧ := pi_mapOfEq_eval_bijective.injective h
  obtain ⟨s, hs⟩ := loop_bound X b p; obtain ⟨t, ht⟩ := loop_bound X b q
  -- Clamp the ambient homotopy to the union of the supports of its two endpoints.
  let pad := padded X b (s ∪ t)
  have ep : GenLoop.mapOfEq pad (pad_mark X b _) P = p := GenLoop.ext _ _ fun u ↦
    pad_keep X b _ _ (fun i hi ↦ hs u i (fun h ↦ hi (Finset.mem_union_left _ h)))
  have eq' : GenLoop.mapOfEq pad (pad_mark X b _) Q = q := GenLoop.ext _ _ fun u ↦
    pad_keep X b _ _ (fun i hi ↦ ht u i (fun h ↦ hi (Finset.mem_union_right _ h)))
  have res := congrArg (mapOfEq pad (N := Fin (k + 1)) (pad_mark X b _)) eq
  rw [mapOfEq_mk, mapOfEq_mk, ep, eq'] at res; exact res

private lemma range_coord [∀ i, T1Space (X i)] (k : ℕ) (v : ∀ i, π_ (k + 1) (X i) (b i)) :
    v ∈ range (coord X b k) ↔ {i | v i ≠ 1}.Finite := by
  classical
  constructor
  · rintro ⟨⟨p⟩, rfl⟩; obtain ⟨s, hs⟩ := loop_bound X b p
    apply s.finite_toSet.subset; intro i hi; by_contra no
    apply hi; rw [HomotopyGroup.one_def]; apply congrArg (Quotient.mk _)
    apply GenLoop.ext; intro u; exact hs u i no
  · intro hv; let s := hv.toFinset
    obtain ⟨a, ha⟩ := (pi_mapOfEq_eval_bijective (N := Fin (k + 1)) (x := b)).surjective v
    obtain ⟨p, rfl⟩ := Quotient.exists_rep a
    let q := GenLoop.mapOfEq (padded X b s) (pad_mark X b s) p
    refine ⟨⟦q⟧, funext fun i ↦ ?_⟩; by_cases hi : i ∈ s
    · refine Eq.trans ?_ (congrFun ha i); apply congrArg (Quotient.mk _); apply GenLoop.ext
      intro u; exact pad_in X b s i hi (p u)
    · have one : v i = 1 := not_not.mp (fun hn ↦ hi (hv.mem_toFinset.mpr hn))
      rw [one, HomotopyGroup.one_def]; apply congrArg (Quotient.mk _); apply GenLoop.ext
      intro u; exact pad_out X b s i hi (p u)

/-- **Positive homotopy groups of the finite-subproduct colimit.**
For pointed $T_1$ spaces, the actual coordinate projections identify each positive homotopy
group of the weak product with the group of finitely supported tuples of coordinate classes.
The group operation is coordinatewise, including in degree one when factors can be nonabelian.

Source: J. P. May, *A Concise Course in Algebraic Topology*, University of Chicago Press (1999);
page numbers of the author's undated revised online edition, Ch. 22 §1, Lemma on p. 177, states this
isomorphism for the subspace of the product (`ordinary`). Its one-line proof, that the homotopy
groups are the colimits of those of the finite subproducts, is the argument this theorem proves for
the finite-subproduct topology; for the subspace topology with countably many factors,
`ordinary_coordinates` and `image` show the full product instead
([PDF](https://www.math.uchicago.edu/~may/CONCISE/ConciseRevised.pdf)). -/
public theorem coordinates [∀ i, T1Space (X i)] (k : ℕ) :
    ∃ e : π_ (k + 1) W (origin X b) ≃* RestrictedProduct (fun i ↦ π_ (k + 1) (X i) (b i))
      (fun i ↦ ((⊥ : Subgroup (π_ (k + 1) (X i) (b i))) : Set (π_ (k + 1) (X i) (b i)))) cofinite,
      ∀ a i, e a i = mapOfEq (projection X b i) (projection_origin X b i) a := by
  let G (i : ι) := π_ (k + 1) (X i) (b i)
  have finite (a : π_ (k + 1) W (origin X b)) : {i | coord X b k a i ≠ 1}.Finite :=
    (range_coord X b k _).mp (mem_range_self a)
  let H : π_ (k + 1) W (origin X b) →* RestrictedProduct G (fun i ↦ (⊥ : Subgroup (G i)))
      cofinite := {
    toFun := fun a ↦ ⟨coord X b k a, eventually_cofinite.mpr (by simpa using finite a)⟩
    map_one' := RestrictedProduct.ext G _ (fun i ↦ congrFun (map_one (coord X b k)) i)
    map_mul' :=
      fun a c ↦ RestrictedProduct.ext G _ (fun i ↦ congrFun (map_mul (coord X b k) a c) i) }
  refine ⟨MulEquiv.ofBijective H ⟨?_, ?_⟩, fun _ _ ↦ rfl⟩
  · intro a c eq; apply detected X b k; funext i; exact DFunLike.congr_fun eq i
  · intro v; obtain ⟨a, ha⟩ := (range_coord X b k v).mpr (eventually_cofinite.mp v.2)
    exact ⟨a, RestrictedProduct.ext G _ (congrFun ha)⟩

end WeakProduct
end
