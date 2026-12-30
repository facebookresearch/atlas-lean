/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Independent
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Topology.Bornology.Constructions
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Data.Fin.VecNotation
import Mathlib.Analysis.Normed.Module.FiniteDimension
import MathlibExt.Combinatorics.InfiniteRamsey

/-!
# Extension complexity of convex polygons

For every positive ε, all sufficiently large convex polygons with n vertices have extension
complexity below εn. The proof extracts convex chains by finite Ramsey theory, factors their
slack matrices, and combines the resulting extended formulations.

## References

- Open Problem Garden, *Extension complexity of (convex) polygons* (node 37341).
- Y. Shitov, *Sublinear extensions of polygons*, Proc. Lond. Math. Soc. (3) 132(4) (2026),
  e70137, arXiv:1412.0728, Introduction (citing Yannakakis for the formulation of extension
  complexity) and Theorem 5.

## Attribution
UnsolvedMath record UM-00003100 (`OPG-37341`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.
-/

@[expose] public section

namespace MathlibExt.Geometry.PolygonExtensionComplexityOpenGardenProblem37341Wanted

/-- `P ⊆ ℝ²` has an extended formulation of size `r`: it is the image under a linear map
`π : ℝ^m → ℝ²` of a polytope `Q = {y ∈ ℝ^m | a i ⬝ᵥ y ≤ b i for all i}` given by `r` linear
inequalities (`Q` bounded). -/
def HasExtendedFormulation (P : Set (Fin 2 → ℝ)) (r : ℕ) : Prop :=
  ∃ (m : ℕ) (a : Fin r → Fin m → ℝ) (b : Fin r → ℝ) (π : (Fin m → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)),
    Bornology.IsBounded {y : Fin m → ℝ | ∀ i, a i ⬝ᵥ y ≤ b i} ∧
      π '' {y : Fin m → ℝ | ∀ i, a i ⬝ᵥ y ≤ b i} = P

/-- The extension complexity `xc(P)`: the least number of inequalities describing a polytope that
projects linearly onto `P`, equivalently the least number of facets of such a polytope. -/
noncomputable def extensionComplexity (P : Set (Fin 2 → ℝ)) : ℕ :=
  sInf {r | HasExtendedFormulation P r}

/-- The source's question: for some `ε > 0` there are infinitely many `n` for which some convex
polygon with `n` vertices (`n` points in convex position) has extension complexity at least `ε n`,
i.e. `Ω(n)`. -/
def linearExtensionComplexityPolygons : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ N : ℕ, ∃ n, N ≤ n ∧ ∃ v : Fin n → (Fin 2 → ℝ), ConvexIndependent ℝ v ∧
    ε * n ≤ extensionComplexity (convexHull ℝ (Set.range v))

open scoped BigOperators

private abbrev Plane := Fin 2 → ℝ

private abbrev simplex (ι : Type) [Fintype ι] : Set (ι → ℝ) :=
  {w | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1}

private theorem simplex_compact (ι : Type) [Fintype ι] : IsCompact (simplex ι) := by
  have heq : Set.range (fun t ↦ t.weights : Convexity.StdSimplex ℝ ι → ι → ℝ) =
      simplex ι := by
    rw [Convexity.StdSimplex.range_toFun_comp_weights]
    ext w
    simp [simplex]
  rw [← heq]
  exact isCompact_range (by fun_prop)

private theorem simplex_convex (ι : Type) [Fintype ι] : Convex ℝ (simplex ι) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i)), ?_⟩
  change (∑ i, (a * x i + b * y i)) = 1
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hx.2, hy.2]
  simpa using hab

/-- A linear image of the intersection of a subspace and a coordinate simplex. -/
private structure SimplexLift (ι : Type) [Fintype ι] (P : Set Plane) where
  space : Submodule ℝ (ι → ℝ)
  project : space →ₗ[ℝ] Plane
  image_eq : project '' (Subtype.val ⁻¹' simplex ι) = P

private theorem linearForm_eq_dot {m : ℕ} (f : (Fin m → ℝ) →ₗ[ℝ] ℝ) (y : Fin m → ℝ) :
    (fun i ↦ f (Pi.single i 1)) ⬝ᵥ y = f y := by
  classical
  calc
    _ = f (∑ i, y i • Pi.single i 1) := by
      simp [dotProduct, mul_comm]
    _ = _ := by
      congr 1
      ext i
      simp [Pi.single_apply]

private theorem SimplexLift.formulation {ι : Type} [Fintype ι] {P : Set Plane}
    (L : SimplexLift ι P) : HasExtendedFormulation P (Fintype.card ι + 2) := by
  classical
  let m := Module.finrank ℝ L.space
  let e : (Fin m → ℝ) ≃L[ℝ] L.space := (Module.finBasis ℝ L.space).equivFunL.symm
  let ρ : (Fin m → ℝ) →ₗ[ℝ] (ι → ℝ) := L.space.subtype.comp e.toLinearEquiv.toLinearMap
  let ℓsum : (Fin m → ℝ) →ₗ[ℝ] ℝ := ∑ i, (LinearMap.proj i).comp ρ
  let ℓ : ι ⊕ Bool → (Fin m → ℝ) →ₗ[ℝ] ℝ :=
    Sum.elim (fun i ↦ -((LinearMap.proj i).comp ρ)) (fun t ↦ if t then ℓsum else -ℓsum)
  let b : ι ⊕ Bool → ℝ := Sum.elim (fun _ ↦ 0) (fun t ↦ if t then 1 else -1)
  let idx : Fin (Fintype.card ι + 2) ≃ ι ⊕ Bool :=
    (finCongr (by rw [Fintype.card_sum, Fintype.card_bool])).trans
      (Fintype.equivFin _).symm
  have hset : {y : Fin m → ℝ | ∀ i, (fun j ↦ ℓ (idx i) (Pi.single j 1)) ⬝ᵥ y ≤
      (b ∘ idx) i} = e ⁻¹' (Subtype.val ⁻¹' simplex ι) := by
    ext y
    simp only [Set.mem_ofPred_eq, linearForm_eq_dot, Function.comp_apply, idx.forall_congr_left,
      Equiv.apply_symm_apply, Set.mem_preimage, simplex, Sum.forall]
    have hsum : ℓsum y = ∑ i, (e y).val i := by simp [ℓsum, ρ]
    change (∀ i, -(e y).val i ≤ 0) ∧ (∀ t : Bool, ℓ (.inr t) y ≤ b (.inr t)) ↔ _
    rw [Bool.forall_bool]
    simp only [ℓ, b, Sum.elim_inr, Bool.false_eq_true, ite_false, ite_true,
      LinearMap.neg_apply, hsum, neg_nonpos, neg_le_neg_iff]
    constructor
    · rintro ⟨hn, hlo, hhi⟩
      exact ⟨hn, le_antisymm hhi hlo⟩
    · rintro ⟨hn, he⟩
      exact ⟨hn, he.ge, he.le⟩
  refine ⟨m, fun i j ↦ ℓ (idx i) (Pi.single j 1), b ∘ idx,
    L.project.comp e.toLinearEquiv.toLinearMap, ?_, ?_⟩
  · rw [hset]
    have hs : IsCompact (Subtype.val ⁻¹' simplex ι : Set L.space) :=
      (Topology.IsInducing.subtypeVal.isCompact_preimage
        (by simpa [Subtype.range_coe_subtype] using L.space.isClosed_of_finiteDimensional)
        (simplex_compact ι))
    exact (e.toHomeomorph.isCompact_preimage.mpr hs).isBounded
  · rw [hset]
    change (fun x ↦ L.project (e x)) '' (e ⁻¹' (Subtype.val ⁻¹' simplex ι)) = P
    rw [← Set.image_image L.project e]
    rw [Set.image_preimage_eq _ e.surjective, L.image_eq]

private theorem simplexLift_convexHull {ι : Type} [Fintype ι] (v : ι → Plane) :
    Nonempty (SimplexLift ι (convexHull ℝ (Set.range v))) := by
  classical
  let f : (ι → ℝ) →ₗ[ℝ] Plane :=
    ∑ i, (LinearMap.proj i : (ι → ℝ) →ₗ[ℝ] ℝ).smulRight (v i)
  refine ⟨⟨⊤, f.comp (⊤ : Submodule ℝ (ι → ℝ)).subtype, ?_⟩⟩
  change (fun x : (⊤ : Submodule ℝ (ι → ℝ)) ↦ f x.val) ''
    (Subtype.val ⁻¹' simplex ι) = _
  rw [← Set.image_image f Subtype.val]
  rw [Set.image_preimage_eq _ (fun x ↦ ⟨⟨x, Submodule.mem_top⟩, rfl⟩)]
  have hf (w : ι → ℝ) : f w = ∑ i, w i • v i := by simp [f]
  refine Set.Subset.antisymm ?_ (convexHull_min ?_ ((simplex_convex ι).linear_image f))
  · rintro _ ⟨w, hw, rfl⟩
    rw [hf]
    exact (convex_convexHull ℝ _).sum_mem (fun i _ ↦ hw.1 i) hw.2
      (fun i _ ↦ subset_convexHull ℝ _ (Set.mem_range_self i))
  · rintro _ ⟨i, rfl⟩
    refine ⟨Pi.single i 1, ⟨fun j ↦ by simp [Pi.single_apply, apply_ite], by simp⟩, ?_⟩
    simp [hf, Pi.single_apply]

private theorem SimplexLift.le_of_factorization
    {ι κ J : Type} [Fintype ι] [Finite J] (v : J → Plane)
    (F : Plane →ₗ[ℝ] (κ → ℝ)) (b : κ → ℝ) (hF : Function.Injective F)
    (hP : {x | ∀ j, 0 ≤ F x j + b j} ⊆ convexHull ℝ (Set.range v))
    (B : κ → ι → ℝ) (W : J → ι → ℝ)
    (hB : ∀ j i, 0 ≤ B j i) (hW : ∀ k i, 0 ≤ W k i)
    (heq : ∀ k j, F (v k) j + b j = ∑ i, B j i * W k i) :
    Nonempty (SimplexLift (Option ι) (convexHull ℝ (Set.range v))) := by
  classical
  let instFintypeJ := Fintype.ofFinite J
  let C := 1 + ∑ k, ∑ i, W k i
  have hC : 0 < C :=
    lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_right (Finset.sum_nonneg
      fun k _ ↦ Finset.sum_nonneg fun i _ ↦ hW k i))
  let V : (Option ι → ℝ) →ₗ[ℝ] (κ → ℝ) :=
    LinearMap.pi fun j ↦ ∑ i : ι, (C * B j i) • LinearMap.proj (some i)
  let T : (Option ι → ℝ) →ₗ[ℝ] (κ → ℝ) :=
    V - (∑ i, LinearMap.proj i).smulRight b
  have hV (w : Option ι → ℝ) (j : κ) : V w j = ∑ i, (C * B j i) * w (some i) := by
    simp [V]
  have hT (w : Option ι → ℝ) (j : κ) : T w j = V w j - (∑ i, w i) * b j := by
    simp [T]
  let S := F.range.comap T
  let G := F.leftInverse
  have hG (x : Plane) : G (F x) = x :=
    LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr hF) x
  let p := G.comp (T.comp S.subtype)
  refine ⟨⟨S, p, Set.Subset.antisymm ?_ ?_⟩⟩
  · rintro _ ⟨w, hw, rfl⟩
    have hw' : w.val ∈ simplex (Option ι) := hw
    obtain ⟨x, hx⟩ := LinearMap.mem_range.mp w.property
    have hpx : p w = x := by
      change G (T w.val) = x
      rw [← hx, hG]
    apply hP
    intro j
    rw [hpx]
    have hj : F x j = V w.val j - b j := by
      rw [hx, hT, hw'.2, one_mul]
    rw [hj, sub_add_cancel, hV]
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (mul_nonneg hC.le (hB j i)) (hw'.1 _)
  · refine convexHull_min ?_
      (((simplex_convex (Option ι)).linear_preimage S.subtype).linear_image p)
    rintro _ ⟨k, rfl⟩
    let w : Option ι → ℝ := fun i ↦
      i.elim (1 - ∑ j, W k j / C) (fun j ↦ W k j / C)
    have hw : w ∈ simplex (Option ι) := by
      refine ⟨?_, ?_⟩
      · intro i
        cases i with
        | none =>
          change 0 ≤ 1 - ∑ j, W k j / C
          simp only [div_eq_mul_inv, ← Finset.sum_mul]
          rw [← div_eq_mul_inv, sub_nonneg, div_le_one hC]
          exact (Finset.single_le_sum
            (f := fun k ↦ ∑ i, W k i) (fun t _ ↦ Finset.sum_nonneg fun i _ ↦ hW t i)
              (Finset.mem_univ k)).trans (le_add_of_nonneg_left zero_le_one)
        | some i => exact div_nonneg (hW k i) hC.le
      · rw [Fintype.sum_option]
        change (1 - ∑ j, W k j / C) + ∑ j, W k j / C = 1
        exact sub_add_cancel _ _
    have hTw : F (v k) = T w := by
      ext j
      rw [hT, hw.2, one_mul, hV, eq_sub_iff_add_eq, heq]
      apply Finset.sum_congr rfl
      intro i _
      change B j i * W k i = (C * B j i) * (W k i / C)
      field_simp
    refine ⟨⟨w, LinearMap.mem_range.mpr ⟨v k, hTw⟩⟩, hw, ?_⟩
    change G (T w) = v k
    rw [← hTw, hG]

private theorem finiteRamsey (k m : ℕ) (γ : Type) [Finite γ] [Nonempty γ] :
    ∃ n, ∀ c : (Fin k → Fin n) → γ,
      ∃ f : Fin m → Fin n, StrictMono f ∧
        ∃ v, ∀ t : Fin k → Fin m, StrictMono t → c (f ∘ t) = v := by
  classical
  by_contra! h
  let instTopology : TopologicalSpace γ := ⊥
  let instDiscrete : DiscreteTopology γ := ⟨rfl⟩
  let U (n : ℕ) : Set ((Fin k → ℕ) → γ) :=
    ⋂ f : {f : Fin m → ℕ // StrictMono f ∧ ∀ i, f i < n}, ⋂ v : γ,
      ⋃ t : {t : Fin k → Fin m // StrictMono t}, {c | c (f.val ∘ t.val) ≠ v}
  have hmem (n : ℕ) (c : (Fin k → ℕ) → γ) :
      c ∈ U n ↔ ∀ f : Fin m → ℕ, StrictMono f → (∀ i, f i < n) →
        ∀ v, ∃ t : Fin k → Fin m, StrictMono t ∧ c (f ∘ t) ≠ v := by
    simp only [U, Set.mem_iInter, Set.mem_iUnion, Set.mem_ofPred_eq, Subtype.forall,
      Subtype.exists, exists_prop, and_imp]
  have hcl (n : ℕ) : IsClosed (U n) := by
    apply isClosed_iInter
    intro f
    apply isClosed_iInter
    intro v
    apply isClosed_iUnion_of_finite
    intro t
    let ev : ((Fin k → ℕ) → γ) → γ := fun c ↦ c (f.val ∘ t.val)
    have hev : Continuous ev := continuous_apply _
    exact (isOpen_discrete ({v} : Set γ)).isClosed_compl.preimage hev
  have hne (n : ℕ) : (U n).Nonempty := by
    obtain ⟨c, hc⟩ := h n
    let c' (t : Fin k → ℕ) : γ :=
      if ht : ∀ i, t i < n then c (fun i ↦ ⟨t i, ht i⟩) else Classical.choice ‹Nonempty γ›
    refine ⟨c', (hmem n c').2 ?_⟩
    intro f hf hfn v
    let f' : Fin m → Fin n := fun i ↦ ⟨f i, hfn i⟩
    obtain ⟨t, ht, hn⟩ := hc f' (fun _ _ hij ↦ hf hij) v
    exact ⟨t, ht, by simpa [c', Function.comp_def, f', dite_eq_left (fun i ↦ hfn (t i))] using hn⟩
  obtain ⟨c, hc⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed U
    (fun n c hc ↦ (hmem n c).2 fun f hf hfn ↦
      (hmem (n + 1) c).1 hc f hf fun i ↦ (hfn i).trans (Nat.lt_succ_self n))
    hne (hcl 0).isCompact hcl
  obtain ⟨g, hg, _, hgc⟩ := Set.infinite_univ.exists_strictMono_homogeneous
    (ι := Unit) (fun _ ↦ k) (α := fun _ ↦ γ) (fun _ ↦ c)
  obtain ⟨v, hv⟩ := hgc ()
  let n := g m
  let f : Fin m → ℕ := fun i ↦ g i.val
  obtain ⟨t, ht, ht'⟩ := (hmem n c).1 (Set.mem_iInter.mp hc n) f
    (hg.comp Fin.val_strictMono) (fun i ↦ hg i.isLt) v
  exact ht' (hv (Fin.val ∘ t) (Fin.val_strictMono.comp ht))

private def simplexMass {ι : Type} [Fintype ι] (w : ι → ℝ) : ℝ := ∑ i, w i

private theorem SimplexLift.normalize {ι : Type} [Fintype ι] {P : Set Plane}
    (L : SimplexLift ι P) (w : L.space) (hw : ∀ i, 0 ≤ w.val i) :
    (simplexMass w.val = 0 ∧ L.project w = 0) ∨
      ∃ x ∈ P, L.project w = simplexMass w.val • x := by
  have h : 0 ≤ simplexMass w.val := Finset.sum_nonneg fun i _ ↦ hw i
  rcases eq_or_lt_of_le h with he | ht
  · left
    have hzero : w = 0 := by
      apply Subtype.ext
      funext i
      exact le_antisymm ((Finset.single_le_sum
        (fun j (_ : j ∈ Finset.univ) ↦ hw j) (Finset.mem_univ i)).trans_eq he.symm)
        (hw i)
    simp [hzero, simplexMass]
  · right
    let w' : L.space := (simplexMass w.val)⁻¹ • w
    have hW : w'.val ∈ simplex ι := by
      refine ⟨fun i ↦ mul_nonneg (inv_nonneg.mpr ht.le) (hw i), ?_⟩
      change ∑ i, (simplexMass w.val)⁻¹ * w.val i = 1
      rw [← Finset.mul_sum, ← simplexMass, inv_mul_cancel₀ ht.ne']
    refine ⟨L.project w', ?_, ?_⟩
    · exact L.image_eq.subset ⟨w', hW, rfl⟩
    · change L.project w = simplexMass w.val • L.project ((simplexMass w.val)⁻¹ • w)
      rw [map_smul, smul_smul, mul_inv_cancel₀ ht.ne', one_smul]

private theorem SimplexLift.sup {α β : Type} [Fintype α] [Fintype β] {P Q : Set Plane}
    (L : SimplexLift α P) (M : SimplexLift β Q) :
    Nonempty (SimplexLift (α ⊕ β) (convexHull ℝ (P ∪ Q))) := by
  let l : (α ⊕ β → ℝ) →ₗ[ℝ] α → ℝ := LinearMap.pi fun i ↦ LinearMap.proj (.inl i)
  let r : (α ⊕ β → ℝ) →ₗ[ℝ] β → ℝ := LinearMap.pi fun i ↦ LinearMap.proj (.inr i)
  let T := L.space.comap l ⊓ M.space.comap r
  let pL : T →ₗ[ℝ] L.space := (l.comp T.subtype).codRestrict L.space fun w ↦ w.property.1
  let pM : T →ₗ[ℝ] M.space := (r.comp T.subtype).codRestrict M.space fun w ↦ w.property.2
  let p := L.project.comp pL + M.project.comp pM
  refine ⟨⟨T, p, Set.Subset.antisymm ?_ ?_⟩⟩
  · rintro _ ⟨w, hw, rfl⟩
    have hw' : w.val ∈ simplex (α ⊕ β) := hw
    have hs : simplexMass (pL w).val + simplexMass (pM w).val = 1 := by
      have h := hw'.2
      rw [Fintype.sum_sum_type] at h
      exact h
    change L.project (pL w) + M.project (pM w) ∈ convexHull ℝ (P ∪ Q)
    rcases L.normalize (pL w) (fun i ↦ hw'.1 (.inl i)) with ⟨hz, hL⟩ | ⟨x, hx, hL⟩
    · rcases M.normalize (pM w) (fun i ↦ hw'.1 (.inr i)) with ⟨hu, _⟩ | ⟨y, hy, hM⟩
      · rw [hz, hu, add_zero] at hs
        exact (zero_ne_one hs).elim
      · rw [hz, zero_add] at hs
        rw [hL, zero_add, hM, hs, one_smul]
        exact subset_convexHull ℝ _ (Or.inr hy)
    · rcases M.normalize (pM w) (fun i ↦ hw'.1 (.inr i)) with ⟨hu, hM⟩ | ⟨y, hy, hM⟩
      · rw [hu, add_zero] at hs
        rw [hM, add_zero, hL, hs, one_smul]
        exact subset_convexHull ℝ _ (Or.inl hx)
      · rw [hL, hM]
        exact convex_convexHull ℝ _
          (subset_convexHull ℝ _ (Or.inl hx)) (subset_convexHull ℝ _ (Or.inr hy))
          (Finset.sum_nonneg fun i _ ↦ hw'.1 (.inl i))
          (Finset.sum_nonneg fun i _ ↦ hw'.1 (.inr i)) hs
  · refine convexHull_min ?_ (((simplex_convex _).linear_preimage T.subtype).linear_image p)
    intro x hx
    rcases hx with hx | hx
    · obtain ⟨w, hw, rfl⟩ := L.image_eq ▸ hx
      have hw' : w.val ∈ simplex α := hw
      let z : T := ⟨Sum.elim w.val 0, w.property, M.space.zero_mem⟩
      refine ⟨z, ⟨?_, ?_⟩, ?_⟩
      · rintro (i | j)
        · exact hw'.1 i
        · exact le_rfl
      · change ∑ i, Sum.elim w.val (0 : β → ℝ) i = 1
        simp [Fintype.sum_sum_type, hw'.2]
      · change L.project (pL z) + M.project (pM z) = _
        have hL : pL z = w := Subtype.ext rfl
        have hM : pM z = 0 := Subtype.ext rfl
        rw [hL, hM, map_zero, add_zero]
    · obtain ⟨w, hw, rfl⟩ := M.image_eq ▸ hx
      have hw' : w.val ∈ simplex β := hw
      let z : T := ⟨Sum.elim 0 w.val, L.space.zero_mem, w.property⟩
      refine ⟨z, ⟨?_, ?_⟩, ?_⟩
      · rintro (i | j)
        · exact le_rfl
        · exact hw'.1 j
      · change ∑ i, Sum.elim (0 : α → ℝ) w.val i = 1
        simp [Fintype.sum_sum_type, hw'.2]
      · change L.project (pL z) + M.project (pM z) = _
        have hL : pL z = 0 := Subtype.ext rfl
        have hM : pM z = w := Subtype.ext rfl
        rw [hL, hM, map_zero, zero_add]

private def gap (a b : Plane) : ℝ := b 0 - a 0
private noncomputable def slope (a b : Plane) : ℝ := (b 1 - a 1) / gap a b
private noncomputable def line (a b : Plane) (x : ℝ) : ℝ := a 1 + (x - a 0) * slope a b
private noncomputable def slack (a b z : Plane) : ℝ := z 1 - line a b (z 0)
private noncomputable def turn (a b c : Plane) : ℝ := slope b c - slope a b

private theorem line_left (a b : Plane) : line a b (a 0) = a 1 := by simp [line]

private theorem line_right {a b : Plane} (h : a 0 < b 0) : line a b (b 0) = b 1 := by
  have hg : gap a b ≠ 0 := sub_ne_zero.mpr (ne_of_gt h)
  unfold line slope
  change a 1 + gap a b * ((b 1 - a 1) / gap a b) = b 1
  field_simp
  ring

private theorem slack_left {a b z : Plane} (hz : z 0 < a 0) :
    slack a b z = gap z a * turn z a b := by
  have h := line_right (a := z) (b := a) hz
  unfold slack line turn at *
  change z 1 + gap z a * slope z a = a 1 at h
  unfold gap at *
  linarith [mul_sub (a 0 - z 0) (slope a b) (slope z a)]

private theorem slack_right {a b z : Plane} (hab : a 0 < b 0) (hbz : b 0 < z 0) :
    slack a b z = gap b z * turn a b z := by
  have h₁ := line_right hab
  have h₂ := line_right hbz
  unfold slack line turn at *
  unfold gap
  ring_nf at *
  linarith

private theorem slope_middle {a b c : Plane} (hab : a 0 < b 0) (hbc : b 0 < c 0)
    (h : slope a b < slope b c) :
    slope a b < slope a c ∧ slope a c < slope b c := by
  have h₁ := line_right hab
  have h₂ := line_right hbc
  have h₃ := line_right (hab.trans hbc)
  unfold line at h₁ h₂ h₃
  have hp : 0 < c 0 - a 0 := sub_pos.mpr (hab.trans hbc)
  have ha : 0 < b 0 - a 0 := sub_pos.mpr hab
  have hb : 0 < c 0 - b 0 := sub_pos.mpr hbc
  constructor
  · have he : (c 0 - a 0) * (slope a c - slope a b) =
        (c 0 - b 0) * (slope b c - slope a b) := by
      linear_combination h₃ - h₁ - h₂
    exact sub_pos.mp (pos_of_mul_pos_right (he ▸ mul_pos hb (sub_pos.mpr h)) hp.le)
  · have he : (c 0 - a 0) * (slope b c - slope a c) =
        (b 0 - a 0) * (slope b c - slope a b) := by
      linear_combination h₁ + h₂ - h₃
    exact sub_pos.mp (pos_of_mul_pos_right (he ▸ mul_pos ha (sub_pos.mpr h)) hp.le)

private structure ConvexChain {α : Type} [LinearOrder α] (v : α → Plane) : Prop where
  x_mono : StrictMono (fun i ↦ v i 0)
  turn_pos : ∀ ⦃a b c⦄, a < b → b < c → 0 < turn (v a) (v b) (v c)

private structure AdmissibleChain {α : Type} [LinearOrder α] (v : α → Plane) : Prop
    extends ConvexChain v where
  gap_decr : ∀ ⦃a b c⦄, a < b → b < c → gap (v b) (v c) ≤ gap (v a) (v b)
  turn_mono :
    (∀ ⦃a b c d⦄, a < b → b < c → c < d → turn (v a) (v b) (v c) ≤ turn (v b) (v c) (v d)) ∨
    (∀ ⦃a b c d⦄, a < b → b < c → c < d → turn (v b) (v c) (v d) ≤ turn (v a) (v b) (v c))
  rise_mono :
    (∀ ⦃a b c d⦄, a < b → b < c → c < d → slack (v a) (v b) (v c) ≤ slack (v b) (v c) (v d)) ∨
    (∀ ⦃a b c d⦄, a < b → b < c → c < d → slack (v b) (v c) (v d) ≤ slack (v a) (v b) (v c))

private theorem ConvexChain.left_nonneg {α : Type} [LinearOrder α] {v : α → Plane}
    (C : ConvexChain v) {z a b : α} (hz : z ≤ a) (ha : a < b) :
    0 ≤ slack (v a) (v b) (v z) := by
  rcases hz.lt_or_eq with h | rfl
  · rw [slack_left (C.x_mono h)]
    exact (mul_pos (sub_pos.mpr (C.x_mono h)) (C.turn_pos h ha)).le
  · simp [slack, line_left]

private theorem ConvexChain.right_nonneg {α : Type} [LinearOrder α] {v : α → Plane}
    (C : ConvexChain v) {a b z : α} (ha : a < b) (hb : b ≤ z) :
    0 ≤ slack (v a) (v b) (v z) := by
  rcases hb.lt_or_eq with h | rfl
  · rw [slack_right (C.x_mono ha) (C.x_mono h)]
    exact (mul_pos (sub_pos.mpr (C.x_mono h)) (C.turn_pos ha h)).le
  · simp [slack, line_right (C.x_mono ha)]

private theorem ConvexChain.slope_order {α : Type} [LinearOrder α] {v : α → Plane}
    (C : ConvexChain v) {a b c d : α} (hab : a < b) (hbc : b ≤ c) (hcd : c < d) :
    slope (v a) (v b) < slope (v c) (v d) := by
  rcases hbc.lt_or_eq with h | rfl
  · exact (sub_pos.mp (C.turn_pos hab h)).trans (sub_pos.mp (C.turn_pos h hcd))
  · exact sub_pos.mp (C.turn_pos hab hcd)

private theorem ConvexChain.slack_compare_left {α : Type} [LinearOrder α] {v : α → Plane}
    (C : ConvexChain v) {t a b p d : α} (hta : t ≤ a) (hab : a < b) (hbp : b ≤ p)
    (hpd : p < d) : slack (v a) (v b) (v t) ≤ slack (v p) (v d) (v t) := by
  have h₁ := C.left_nonneg (hab.le.trans hbp) hpd
  have h₂ := C.slope_order hab hbp hpd
  have h₃ := mul_nonneg (sub_nonneg.mpr (C.x_mono.monotone hta)) (sub_nonneg.mpr h₂.le)
  unfold slack line at *
  nlinarith

private theorem ConvexChain.slack_compare_right {α : Type} [LinearOrder α] {v : α → Plane}
    (C : ConvexChain v) {a b p d q : α} (hab : a < b) (hbp : b ≤ p) (hpd : p < d)
    (hdq : d ≤ q) : slack (v p) (v d) (v q) ≤ slack (v a) (v b) (v q) := by
  have h₁ := C.right_nonneg hab (hbp.trans hpd.le)
  have h₂ := C.slope_order hab hbp hpd
  have h₃ := mul_nonneg (sub_nonneg.mpr (C.x_mono.monotone hdq)) (sub_nonneg.mpr h₂.le)
  have h₄ := line_right (C.x_mono hpd)
  unfold slack line at *
  nlinarith

private theorem ConvexChain.slack_right_mono {α : Type} [LinearOrder α] {v : α → Plane}
    (C : ConvexChain v) {a b t q : α} (hab : a < b) (hbt : b < t) (htq : t < q) :
    slack (v a) (v b) (v t) ≤ slack (v a) (v b) (v q) := by
  have h₁ := C.slope_order hab hbt.le htq
  have h₂ := line_right (C.x_mono htq)
  have h₃ := mul_nonneg (sub_nonneg.mpr (C.x_mono htq).le) (sub_nonneg.mpr h₁.le)
  unfold slack line at *
  nlinarith

private theorem AdmissibleChain.cross_left {α : Type} [LinearOrder α] {v : α → Plane}
    (C : AdmissibleChain v) {t a b q p d : α} (hta : t < a) (hab : a < b) (hbq : b < q)
    (hqp : q < p) (hpd : p < d) :
    slack (v p) (v d) (v q) * slack (v a) (v b) (v t) ≤
      slack (v p) (v d) (v t) * slack (v a) (v b) (v q) := by
  have htp := hta.trans (hab.trans (hbq.trans hqp))
  have hp₁ := C.toConvexChain.slack_compare_left hta.le hab (hbq.trans hqp).le hpd
  have ha₁ := slack_left (C.x_mono hta) (b := v b)
  have ha₂ := slack_right (C.x_mono hab) (C.x_mono hbq)
  have hp₃ := slack_left (C.x_mono hqp) (b := v d)
  have hp₄ := slack_left (C.x_mono htp) (b := v d)
  have hgap := C.gap_decr hbq hqp
  have hbg : 0 ≤ gap (v b) (v q) := sub_nonneg.mpr (C.x_mono hbq).le
  have htag : 0 ≤ gap (v t) (v a) := sub_nonneg.mpr (C.x_mono hta).le
  have htpg : 0 ≤ gap (v t) (v p) := sub_nonneg.mpr (C.x_mono htp).le
  rcases C.turn_mono with h | h
  · have hT : turn (v q) (v p) (v d) ≤ turn (v t) (v p) (v d) := by
      have hmid := (slope_middle (C.x_mono (hta.trans (hab.trans hbq))) (C.x_mono hqp)
        (sub_pos.mp (C.turn_pos (hta.trans (hab.trans hbq)) hqp))).2
      unfold turn
      linarith
    have hD : gap (v t) (v a) ≤ gap (v t) (v p) := by
      unfold gap
      exact sub_le_sub_right (C.x_mono (hab.trans (hbq.trans hqp))).le _
    rw [hp₃, ha₁, hp₄, ha₂]
    calc
      _ ≤ (gap (v b) (v q) * turn (v t) (v p) (v d)) *
          (gap (v t) (v p) * turn (v a) (v b) (v q)) := by
        apply mul_le_mul
        · exact mul_le_mul hgap hT (C.turn_pos hqp hpd).le hbg
        · exact mul_le_mul hD (h hta hab hbq) (C.turn_pos hta hab).le htpg
        · exact mul_nonneg htag (C.turn_pos hta hab).le
        · exact mul_nonneg hbg (C.turn_pos htp hpd).le
      _ = _ := by ring
  · have hd := (h hbq hqp hpd).trans (h hab hbq hqp)
    have hle : slack (v p) (v d) (v q) ≤ slack (v a) (v b) (v q) := by
      rw [hp₃, ha₂]
      exact mul_le_mul hgap hd (C.turn_pos hqp hpd).le hbg
    exact (mul_le_mul_of_nonneg_right hle (C.toConvexChain.left_nonneg hta.le hab)).trans
      (by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right hp₁ (C.toConvexChain.right_nonneg hab hbq.le))

private theorem AdmissibleChain.cross_right {α : Type} [LinearOrder α] {v : α → Plane}
    (C : AdmissibleChain v) {a b t p d q : α} (hab : a < b) (hbt : b < t) (htp : t < p)
    (hpd : p < d) (hdq : d < q) :
    slack (v p) (v d) (v q) * slack (v a) (v b) (v t) ≤
      slack (v p) (v d) (v t) * slack (v a) (v b) (v q) := by
  have h₁ : slack (v t) (v p) (v d) ≤ slack (v p) (v d) (v t) := by
    rw [slack_right (C.x_mono htp) (C.x_mono hpd), slack_left (C.x_mono htp)]
    exact mul_le_mul_of_nonneg_right (C.gap_decr htp hpd) (C.turn_pos htp hpd).le
  have h₂ := C.toConvexChain.left_nonneg htp.le hpd
  rcases C.rise_mono with h | h
  · have hl := (h hab hbt htp).trans (h hbt htp hpd)
    exact mul_le_mul (C.toConvexChain.slack_compare_right hab (hbt.trans htp).le hpd hdq.le)
      (hl.trans h₁) (C.toConvexChain.right_nonneg hab hbt.le)
      (C.toConvexChain.right_nonneg hab (hbt.trans (htp.trans (hpd.trans hdq))).le) |>.trans_eq
        (mul_comm _ _)
  · exact mul_le_mul ((h htp hpd hdq).trans h₁)
      (C.toConvexChain.slack_right_mono hab hbt (htp.trans (hpd.trans hdq)))
      (C.toConvexChain.right_nonneg hab hbt.le) h₂

private theorem ConvexChain.edge_nonneg {n : ℕ} {v : Fin (n + 1) → Plane}
    (C : ConvexChain v) (i : Fin n) (j : Fin (n + 1)) :
    0 ≤ slack (v i.castSucc) (v i.succ) (v j) := by
  have hi : i.castSucc < i.succ := by exact Nat.lt_succ_self i.val
  by_cases h : j ≤ i.castSucc
  · exact C.left_nonneg h hi
  · exact C.right_nonneg hi (by
      change i.val + 1 ≤ j.val
      change ¬ j.val ≤ i.val at h
      omega)

private theorem ConvexChain.edge_pos {n : ℕ} {v : Fin (n + 1) → Plane}
    (C : ConvexChain v) (i : Fin n) {j : Fin (n + 1)}
    (h₁ : j ≠ i.castSucc) (h₂ : j ≠ i.succ) :
    0 < slack (v i.castSucc) (v i.succ) (v j) := by
  have hi : i.castSucc < i.succ := by exact Nat.lt_succ_self i.val
  by_cases h : j < i.castSucc
  · rw [slack_left (C.x_mono h)]
    exact mul_pos (sub_pos.mpr (C.x_mono h)) (C.turn_pos h hi)
  · have h' : i.succ < j := by
      have h₁' : j.val ≠ i.val := fun h ↦ h₁ (Fin.ext h)
      have h₂' : j.val ≠ i.val + 1 := fun h ↦ h₂ (Fin.ext h)
      change i.val + 1 < j.val
      change ¬ j.val < i.val at h
      omega
    rw [slack_right (C.x_mono hi) (C.x_mono h')]
    exact mul_pos (sub_pos.mpr (C.x_mono h')) (C.turn_pos hi h')

private theorem ConvexChain.chord_nonpos {α : Type} [LinearOrder α] {v : α → Plane}
    (C : ConvexChain v) {a b i : α} (hab : a < b) (hai : a ≤ i) (hib : i ≤ b) :
    slack (v a) (v b) (v i) ≤ 0 := by
  rcases hai.lt_or_eq with ha | rfl
  · rcases hib.lt_or_eq with hb | rfl
    · have h₁ := (slope_middle (C.x_mono ha) (C.x_mono hb)
        (sub_pos.mp (C.turn_pos ha hb))).1
      have h₂ := line_right (C.x_mono ha)
      have h₃ := mul_nonneg (sub_nonneg.mpr (C.x_mono ha).le) (sub_nonneg.mpr h₁.le)
      unfold slack line at *
      linarith
    · simp [slack, line_right (C.x_mono hab)]
  · simp [slack, line_left]

private theorem line_point_mem {a b : Plane} (hab : a 0 < b 0) {x : ℝ}
    (ha : a 0 ≤ x) (hb : x ≤ b 0) : ![x, line a b x] ∈ segment ℝ a b := by
  let t := (x - a 0) / gap a b
  have hg : 0 < gap a b := sub_pos.mpr hab
  have htm : t * gap a b = x - a 0 := div_mul_cancel₀ _ hg.ne'
  have ht₀ : 0 ≤ t := div_nonneg (sub_nonneg.mpr ha) hg.le
  have ht₁ : t ≤ 1 := (div_le_one hg).2 (sub_le_sub_right hb _)
  refine ⟨1 - t, t, sub_nonneg.mpr ht₁, ht₀, by ring, ?_⟩
  ext i
  fin_cases i
  · change (1 - t) * a 0 + t * b 0 = x
    unfold gap at htm
    nlinarith
  · have hline := line_right hab
    change (1 - t) * a 1 + t * b 1 = line a b x
    have hline' : gap a b * slope a b = b 1 - a 1 := by
      unfold line at hline
      exact eq_sub_of_add_eq' hline
    unfold line
    rw [← htm, mul_assoc, hline']
    ring

private theorem between_line_points {P : Set Plane} (hP : Convex ℝ P) {x : Plane} {l u : ℝ}
    (hl : ![x 0, l] ∈ P) (hu : ![x 0, u] ∈ P) (hxl : l ≤ x 1) (hxu : x 1 ≤ u) :
    x ∈ P := by
  rcases (hxl.trans hxu).lt_or_eq with h | h
  · let t := (x 1 - l) / (u - l)
    have ht₀ : 0 ≤ t := div_nonneg (sub_nonneg.mpr hxl) (sub_nonneg.mpr h.le)
    have ht₁ : t ≤ 1 := (div_le_one (sub_pos.mpr h)).2 (sub_le_sub_right hxu _)
    have htm : t * (u - l) = x 1 - l := div_mul_cancel₀ _ (sub_ne_zero.mpr h.ne')
    have hp := hP hl hu (sub_nonneg.mpr ht₁) ht₀ (sub_add_cancel 1 t)
    convert hp using 1
    ext i
    fin_cases i
    · simp
      ring
    · change x 1 = (1 - t) * l + t * u
      nlinarith
  · convert hl using 1
    ext i
    fin_cases i
    · rfl
    · exact le_antisymm (hxu.trans_eq h.symm) hxl

private theorem exists_adjacent_interval {n : ℕ} (hn : 0 < n) (x : Fin (n + 1) → ℝ)
    (hx : StrictMono x) {z : ℝ} (h₀ : x 0 ≤ z) (h₁ : z ≤ x (Fin.last n)) :
    ∃ i : Fin n, x i.castSucc ≤ z ∧ z ≤ x i.succ := by
  classical
  let A : Finset (Fin (n + 1)) := Finset.univ.filter fun i ↦ z ≤ x i
  have hA : A.Nonempty := ⟨Fin.last n, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h₁⟩⟩
  let i := A.min' hA
  have hi : z ≤ x i := (Finset.mem_filter.mp (A.min'_mem hA)).2
  by_cases h : i.val = 0
  · have h' : i = 0 := Fin.ext h
    refine ⟨⟨0, hn⟩, h₀, ?_⟩
    rw [h'] at hi
    exact hi.trans (hx.monotone (Fin.zero_le _))
  · let j : Fin n := ⟨i.val - 1, by have hi' := i.isLt; omega⟩
    have hj : j.succ = i := Fin.ext (by change i.val - 1 + 1 = i.val; omega)
    refine ⟨j, ?_, hj.symm ▸ hi⟩
    by_contra! hz
    have hmem : j.castSucc ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz.le⟩
    have hn := A.min'_le _ hmem
    change i.val ≤ i.val - 1 at hn
    omega

private theorem ConvexChain.hull_of_slacks {n : ℕ} (hn : 0 < n) {v : Fin (n + 1) → Plane}
    (C : ConvexChain v) {x : Plane} (hl : v 0 0 ≤ x 0) (hu : x 0 ≤ v (Fin.last n) 0)
    (hc : slack (v 0) (v (Fin.last n)) x ≤ 0)
    (he : ∀ i : Fin n, 0 ≤ slack (v i.castSucc) (v i.succ) x) :
    x ∈ convexHull ℝ (Set.range v) := by
  have hts : (0 : Fin (n + 1)) < Fin.last n := hn
  have hin : ∀ i, v i ∈ convexHull ℝ (Set.range v) :=
    fun i ↦ subset_convexHull ℝ _ (Set.mem_range_self i)
  obtain ⟨i, hxi, hix⟩ := exists_adjacent_interval hn (fun i ↦ v i 0) C.x_mono hl hu
  exact between_line_points (convex_convexHull ℝ _)
    ((convex_convexHull ℝ _).segment_subset (hin i.castSucc) (hin i.succ)
      (line_point_mem (C.x_mono (Nat.lt_succ_self i.val)) hxi hix))
    ((convex_convexHull ℝ _).segment_subset (hin 0) (hin (Fin.last n))
      (line_point_mem (C.x_mono hts) hl hu))
    (sub_nonneg.mp (he i)) (sub_nonpos.mp hc)

private theorem ConvexChain.slack_mix {α : Type} [LinearOrder α] {v : α → Plane}
    (C : ConvexChain v) {a b p q c d : α}
    (hab : a < b) (hbp : b ≤ p) (hpq : p < q) (hqc : q ≤ c) (hcd : c < d) :
    ∃ u w : ℝ, 0 ≤ u ∧ 0 ≤ w ∧ 0 ≤ 1 - u - w ∧
      ∀ z, slack (v p) (v q) z = u * slack (v a) (v b) z +
        w * slack (v c) (v d) z + (1 - u - w) * slack (v a) (v d) z := by
  have hac := hab.trans_le (hbp.trans (hpq.le.trans hqc))
  have hbd := (hbp.trans (hpq.le.trans hqc)).trans_lt hcd
  have had := hac.trans hcd
  have hpa := hab.le.trans hbp
  have hqd := hqc.trans hcd.le
  let α₀ := slope (v a) (v b)
  let α₁ := slope (v p) (v q)
  let α₂ := slope (v c) (v d)
  let α₃ := slope (v a) (v d)
  have hα₁ : α₀ < α₁ := C.slope_order hab hbp hpq
  have hα₂ : α₁ < α₂ := C.slope_order hpq hqc hcd
  have hα₃ : α₀ < α₃ :=
    (slope_middle (C.x_mono hab) (C.x_mono hbd) (sub_pos.mp (C.turn_pos hab hbd))).1
  have ha : 0 < slack (v c) (v d) (v a) := by
    rw [slack_left (C.x_mono hac)]
    exact mul_pos (sub_pos.mpr (C.x_mono hac)) (C.turn_pos hac hcd)
  have hd : 0 < slack (v a) (v b) (v d) := by
    rw [slack_right (C.x_mono hab) (C.x_mono hbd)]
    exact mul_pos (sub_pos.mpr (C.x_mono hbd)) (C.turn_pos hab hbd)
  let u := slack (v p) (v q) (v d) / slack (v a) (v b) (v d)
  let w := slack (v p) (v q) (v a) / slack (v c) (v d) (v a)
  have hu := div_nonneg (C.right_nonneg hpq hqd) hd.le
  have hw := div_nonneg (C.left_nonneg hpa hpq) ha.le
  have hume : u * slack (v a) (v b) (v d) = slack (v p) (v q) (v d) :=
    div_mul_cancel₀ _ hd.ne'
  have hwme : w * slack (v c) (v d) (v a) = slack (v p) (v q) (v a) :=
    div_mul_cancel₀ _ ha.ne'
  have hm (x : ℝ) :
      line (v p) (v q) x = u * line (v a) (v b) x +
        w * line (v c) (v d) x + (1 - u - w) * line (v a) (v d) x := by
    have hxa : line (v p) (v q) (v a 0) = u * line (v a) (v b) (v a 0) +
        w * line (v c) (v d) (v a 0) + (1 - u - w) * line (v a) (v d) (v a 0) := by
      rw [line_left, line_left]
      unfold slack at hwme
      linear_combination hwme
    have hxd : line (v p) (v q) (v d 0) = u * line (v a) (v b) (v d 0) +
        w * line (v c) (v d) (v d 0) + (1 - u - w) * line (v a) (v d) (v d 0) := by
      rw [line_right (C.x_mono hcd), line_right (C.x_mono had)]
      unfold slack at hume
      linear_combination hume
    unfold line at hxa hxd ⊢
    have hs : α₁ - (u * α₀ + w * α₂ + (1 - u - w) * α₃) = 0 := by
      refine (mul_eq_zero.mp ?_).resolve_left (sub_ne_zero.mpr (C.x_mono had).ne')
      dsimp [α₀, α₁, α₂, α₃]
      linear_combination hxd - hxa
    dsimp [α₀, α₁, α₂, α₃] at hs
    linear_combination hxa + (x - v a 0) * hs
  let x := v a 0 + slack (v c) (v d) (v a) / (α₂ - α₀)
  have hden : 0 < α₂ - α₀ := sub_pos.mpr (hα₁.trans hα₂)
  have hx₀ : v a 0 < x := lt_add_of_pos_right _ (div_pos ha hden)
  have hxmul : (x - v a 0) * (α₂ - α₀) = slack (v c) (v d) (v a) := by
    dsimp [x]
    rw [add_sub_cancel_left, div_mul_cancel₀ _ hden.ne']
  have hx : line (v a) (v b) x = line (v c) (v d) x := by
    unfold slack line at hxmul
    unfold line
    dsimp [α₀, α₂] at hxmul
    linear_combination -hxmul
  have hmid : line (v a) (v b) x ≤ line (v p) (v q) x := by
    by_cases h : v p 0 ≤ x
    · have h₁ := C.right_nonneg hab hbp
      have h₂ := mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hα₁.le)
      unfold slack line at h₁
      unfold line
      dsimp [α₀, α₁] at h₂
      nlinarith
    · have h₁ := C.left_nonneg hqc hcd
      have h₂ := mul_nonneg (sub_nonneg.mpr
        ((lt_of_not_ge h).trans (C.x_mono hpq)).le) (sub_nonneg.mpr hα₂.le)
      have h₃ := line_right (C.x_mono hpq)
      rw [hx]
      unfold slack line at h₁
      unfold line at h₃ ⊢
      dsimp [α₁, α₂] at h₂
      nlinarith
  have hch : 0 < line (v a) (v d) x - line (v a) (v b) x := by
    have h := mul_pos (sub_pos.mpr hx₀) (sub_pos.mpr hα₃)
    dsimp [α₀, α₃] at h
    unfold line
    linarith only [h, mul_sub (x - v a 0) (slope (v a) (v d)) (slope (v a) (v b))]
  have hcoef : 0 ≤ 1 - u - w := by
    apply nonneg_of_mul_nonneg_left ?_ hch
    have hh : (1 - u - w) * (line (v a) (v d) x - line (v a) (v b) x) =
        line (v p) (v q) x - line (v a) (v b) x := by
      rw [hm x, ← hx]
      ring
    exact hh ▸ sub_nonneg.mpr hmid
  refine ⟨u, w, hu, hw, hcoef, fun z ↦ ?_⟩
  unfold slack
  rw [hm (z 0)]
  ring

private noncomputable def edgeSlack {n : ℕ} (v : Fin (n + 1) → Plane) (p : Fin n)
    (t : Fin (n + 1)) : ℝ := slack (v p.castSucc) (v p.succ) (v t)

private theorem AdmissibleChain.cross_cut {n : ℕ} {v : Fin (n + 1) → Plane}
    (C : AdmissibleChain v) {t q : Fin (n + 1)} {c p : Fin n}
    (ht : t < c.castSucc) (hq : c.succ < q) (hcp : c ≤ p) :
    edgeSlack v p q * edgeSlack v c t ≤ edgeSlack v p t * edgeSlack v c q := by
  rcases hcp.lt_or_eq with hp | rfl
  · have hcp' : c.succ ≤ p.castSucc := hp
    have hc : c.castSucc < c.succ := Nat.lt_succ_self _
    have hp' : p.castSucc < p.succ := Nat.lt_succ_self _
    rcases lt_trichotomy q p.castSucc with h | rfl | h
    · exact C.cross_left ht hc hq h hp'
    · rw [show edgeSlack v p p.castSucc = 0 by simp [edgeSlack, slack, line_left], zero_mul]
      exact mul_nonneg (C.toConvexChain.edge_nonneg _ _) (C.toConvexChain.edge_nonneg _ _)
    · have h' : p.succ ≤ q := h
      exact mul_le_mul
        (C.toConvexChain.slack_compare_right hc hcp' hp' h')
        (C.toConvexChain.slack_compare_left ht.le hc hcp' hp')
        (C.toConvexChain.edge_nonneg c t) (C.toConvexChain.edge_nonneg c q)
        |>.trans_eq (mul_comm _ _)
  · rw [mul_comm]

private theorem AdmissibleChain.cross_cut_rev {n : ℕ} {v : Fin (n + 1) → Plane}
    (C : AdmissibleChain v) {t q : Fin (n + 1)} {c p : Fin n}
    (ht : t < c.castSucc) (hq : c.succ < q) (hpc : p ≤ c) :
    edgeSlack v p t * edgeSlack v c q ≤ edgeSlack v p q * edgeSlack v c t := by
  rcases hpc.lt_or_eq with hp | rfl
  · have hpc' : p.succ ≤ c.castSucc := hp
    have hc : c.castSucc < c.succ := Nat.lt_succ_self _
    have hp' : p.castSucc < p.succ := Nat.lt_succ_self _
    rcases lt_trichotomy p.succ t with h | rfl | h
    · simpa only [edgeSlack, mul_comm] using C.cross_right hp' h ht hc hq
    · rw [show edgeSlack v p p.succ = 0 by
        simp [edgeSlack, slack, line_right (C.x_mono hp')], zero_mul]
      exact mul_nonneg (C.toConvexChain.edge_nonneg _ _) (C.toConvexChain.edge_nonneg _ _)
    · have h' : t ≤ p.castSucc := Nat.le_of_lt_succ h
      exact mul_le_mul
        (C.toConvexChain.slack_compare_left h' hp' hpc' hc)
        (C.toConvexChain.slack_compare_right hp' hpc' hc hq.le)
        (C.toConvexChain.edge_nonneg c q) (C.toConvexChain.edge_nonneg c t)
        |>.trans_eq (mul_comm _ _)
  · rw [mul_comm]

private theorem ordered_edge_mix {n : ℕ} {v : Fin (n + 1) → Plane}
    (C : ConvexChain v) (a b p : Fin n) (hap : a ≤ p) (hpb : p ≤ b) :
    ∃ u w : ℝ, 0 ≤ u ∧ 0 ≤ w ∧ 0 ≤ 1 - u - w ∧
      ∀ z, slack (v p.castSucc) (v p.succ) z =
        u * slack (v a.castSucc) (v a.succ) z +
        w * slack (v b.castSucc) (v b.succ) z +
        (1 - u - w) * slack (v a.castSucc) (v b.succ) z := by
  rcases hap.lt_or_eq with ha | rfl
  · rcases hpb.lt_or_eq with hb | rfl
    · exact C.slack_mix (Nat.lt_succ_self a.val) ha (Nat.lt_succ_self p.val)
        hb (Nat.lt_succ_self b.val)
    · exact ⟨0, 1, le_rfl, zero_le_one, by norm_num, by simp⟩
  · exact ⟨1, 0, zero_le_one, le_rfl, by norm_num, by simp⟩

private theorem adjacent_monotone {f : ℕ → ℝ} {i j : ℕ} (hij : i ≤ j)
    (hf : ∀ k, i ≤ k → k < j → f k ≤ f (k + 1)) : f i ≤ f j := by
  induction j, hij using Nat.le_induction with
  | base => rfl
  | succ k hik ih =>
    exact (ih fun l hil hl ↦ hf l hil (hl.trans (Nat.lt_succ_self k))).trans
      (hf k hik (Nat.lt_succ_self k))

/-- Relative scales of the same offset in different blocks, calibrated at the first edge
of each block. -/
private noncomputable def blockScale {n : ℕ} (v : Fin (n + 1) → Plane)
    (row : ℕ → Fin (n + 1)) (cut : ℕ → Fin n) : ℕ → ℝ
  | 0 => 1
  | j + 1 => blockScale v row cut j *
      (edgeSlack v (cut j) (row (j + 1)) / edgeSlack v (cut j) (row j))

private theorem blockScale_pos {n k : ℕ} {v : Fin (n + 1) → Plane}
    (C : ConvexChain v) (row : ℕ → Fin (n + 1)) (cut : ℕ → Fin n)
    (ht : ∀ j < k, row j < (cut j).castSucc) (hq : ∀ j < k, (cut j).succ < row (j + 1))
    {j : ℕ} (hj : j ≤ k) : 0 < blockScale v row cut j := by
  induction j with
  | zero => exact zero_lt_one
  | succ j ih =>
    have h : j < k := Nat.lt_of_succ_le hj
    have hcast : (cut j).castSucc < (cut j).succ := Nat.lt_succ_self _
    have hl₁ := (ht j h).ne
    have hl₂ := ((ht j h).trans hcast).ne
    have hr₁ := (hcast.trans (hq j h)).ne'
    have hr₂ := (hq j h).ne'
    exact mul_pos (ih h.le) (div_pos (C.edge_pos _ hr₁ hr₂) (C.edge_pos _ hl₁ hl₂))

private theorem scaled_inequality {n : ℕ} {v : Fin (n + 1) → Plane}
    (C : AdmissibleChain v) (row : ℕ → Fin (n + 1)) (cut : ℕ → Fin n)
    (j : ℕ) (ht : row j < (cut j).castSucc) (hq : (cut j).succ < row (j + 1))
    (hpos : 0 < blockScale v row cut j) (p : Fin n) :
    (cut j ≤ p →
      edgeSlack v p (row (j + 1)) / blockScale v row cut (j + 1) ≤
        edgeSlack v p (row j) / blockScale v row cut j) ∧
    (p ≤ cut j →
      edgeSlack v p (row j) / blockScale v row cut j ≤
        edgeSlack v p (row (j + 1)) / blockScale v row cut (j + 1)) := by
  have hcast : (cut j).castSucc < (cut j).succ := Nat.lt_succ_self _
  have hl : 0 < edgeSlack v (cut j) (row j) :=
    C.toConvexChain.edge_pos _ ht.ne (ht.trans hcast).ne
  have hr : 0 < edgeSlack v (cut j) (row (j + 1)) :=
    C.toConvexChain.edge_pos _ (hcast.trans hq).ne' hq.ne'
  have hnext : 0 < blockScale v row cut (j + 1) := mul_pos hpos (div_pos hr hl)
  constructor
  · intro hp
    apply (div_le_div_iff₀ hnext hpos).2
    rw [blockScale, ← mul_div_assoc, ← mul_div_assoc]
    exact (le_div_iff₀ hl).2 (by
      simpa only [mul_assoc, mul_comm, mul_left_comm] using
        mul_le_mul_of_nonneg_right (C.cross_cut ht hq hp) hpos.le)
  · intro hp
    apply (div_le_div_iff₀ hpos hnext).2
    rw [blockScale]
    have h := mul_le_mul_of_nonneg_right (C.cross_cut_rev ht hq hp) hpos.le
    have he := (div_le_iff₀ hl).2 (by simpa only [mul_assoc, mul_comm, mul_left_comm] using h :
      (edgeSlack v p (row j) * (blockScale v row cut j * edgeSlack v (cut j) (row (j + 1)))) ≤
        (edgeSlack v p (row (j + 1)) * blockScale v row cut j) * edgeSlack v (cut j) (row j))
    rwa [mul_div_assoc, mul_div_assoc] at he

private abbrev blockLength (k : ℕ) := k * (k + 2)

private theorem block_index_lt {k : ℕ} (b : Fin k) {i : ℕ} (hi : i < k + 2) :
    b.val * (k + 2) + i < blockLength k := by
  have hb : (b.val + 1) * (k + 2) ≤ k * (k + 2) :=
    Nat.mul_le_mul_right _ (Nat.succ_le_of_lt b.isLt)
  rw [Nat.add_mul, one_mul] at hb
  exact (Nat.add_lt_add_left hi _).trans_le hb

private def blockRow {k : ℕ} (b i : Fin k) : Fin (blockLength k + 1) :=
  ⟨b.val * (k + 2) + (i.val + 2), Nat.lt_succ_of_lt (block_index_lt b (by omega))⟩

private def blockCol {k : ℕ} (b : Fin k) (i : Fin (k + 2)) : Fin (blockLength k) :=
  ⟨b.val * (k + 2) + i.val, block_index_lt b i.isLt⟩

private theorem blockCol_val {k : ℕ} (b : Fin k) (i : Fin (k + 2)) :
    (blockCol b i).val = b.val * (k + 2) + i.val := rfl

private theorem block_end_le_start {k : ℕ} {a b : Fin k} (hab : a < b) :
    a.val * (k + 2) + (k + 2) ≤ b.val * (k + 2) := by
  have h := Nat.mul_le_mul_right (k + 2) (Nat.succ_le_of_lt hab)
  simpa only [Nat.succ_mul] using h

private theorem blockCol_mono {k : ℕ} {a b : Fin k} (hab : a ≤ b)
    {i j : Fin (k + 2)} (hij : i ≤ j) : blockCol a i ≤ blockCol b j := by
  exact Nat.add_le_add (Nat.mul_le_mul_right _ hab) hij

private theorem blockCol_earlier {k : ℕ} {a b : Fin k} (hab : a < b)
    (i j : Fin (k + 2)) : blockCol a i < blockCol b j := by
  change a.val * (k + 2) + i.val < b.val * (k + 2) + j.val
  have := block_end_le_start hab
  omega

private theorem exists_block_scales {k : ℕ} (hk : 0 < k)
    {v : Fin (blockLength k + 1) → Plane} (C : AdmissibleChain v) :
    ∃ s : Fin k → Fin k → ℝ, (∀ b i, 0 < s b i) ∧
      ∀ a b i j, edgeSlack v (blockCol b j) (blockRow b i) / s b i ≤
        edgeSlack v (blockCol b j) (blockRow a i) / s a i := by
  let row (i : Fin k) (a : ℕ) : Fin (blockLength k + 1) :=
    if ha : a < k then blockRow ⟨a, ha⟩ i else Fin.last _
  let cut (a : ℕ) : Fin (blockLength k) :=
    if ha : a + 1 < k then blockCol ⟨a + 1, ha⟩ 0 else blockCol ⟨0, hk⟩ 0
  have ht (i : Fin k) (a : ℕ) (ha : a < k - 1) : row i a < (cut a).castSucc := by
    have ha₁ : a + 1 < k := by omega
    have ha₀ : a < k := by omega
    simp only [row, cut, dite_eq_left ha₀, dite_eq_left ha₁]
    change a * (k + 2) + (i.val + 2) < (a + 1) * (k + 2) + 0
    rw [Nat.add_mul, one_mul]
    omega
  have hq (i : Fin k) (a : ℕ) (ha : a < k - 1) : (cut a).succ < row i (a + 1) := by
    have ha₁ : a + 1 < k := by omega
    simp only [row, cut, dite_eq_left ha₁]
    change (a + 1) * (k + 2) + 0 + 1 < (a + 1) * (k + 2) + (i.val + 2)
    omega
  have hpos (i : Fin k) (a : ℕ) (ha : a < k) : 0 < blockScale v (row i) cut a :=
    blockScale_pos C.toConvexChain _ _ (ht i) (hq i) (by omega)
  let s (b i : Fin k) := blockScale v (row i) cut b.val
  refine ⟨s, fun b i ↦ hpos i b.val b.isLt, ?_⟩
  intro a b i j
  let f (a : ℕ) := edgeSlack v (blockCol b j) (row i a) / blockScale v (row i) cut a
  have hrow (a : Fin k) : row i a.val = blockRow a i := by simp [row, a.isLt]
  rw [← hrow a, ← hrow b]
  change f b.val ≤ f a.val
  rcases le_total a b with h | h
  · have h' : -f a.val ≤ -f b.val := adjacent_monotone (f := fun z ↦ -f z) h fun l _ hl ↦ by
      have hl' : l < k - 1 := by have := b.isLt; omega
      have hl₁ : l + 1 < k := by omega
      have hc : cut l ≤ blockCol b j := by
        rw [show cut l = blockCol ⟨l + 1, hl₁⟩ 0 by simp [cut, hl₁]]
        exact blockCol_mono (Nat.succ_le_of_lt hl) (Fin.zero_le _)
      exact neg_le_neg ((scaled_inequality C _ _ l (ht i l hl') (hq i l hl')
        (hpos i l (by omega)) _).1 hc)
    exact neg_le_neg_iff.mp h'
  · refine adjacent_monotone h fun l hbl hl ↦ ?_
    have hl' : l < k - 1 := by have := a.isLt; omega
    have hl₁ : l + 1 < k := by omega
    have hc : blockCol b j ≤ cut l := by
      rw [show cut l = blockCol ⟨l + 1, hl₁⟩ 0 by simp [cut, hl₁]]
      exact (blockCol_earlier (show b < (⟨l + 1, hl₁⟩ : Fin k) from Nat.lt_succ_of_le hbl) j 0).le
    exact (scaled_inequality C _ _ l (ht i l hl') (hq i l hl')
      (hpos i l (by omega)) _).2 hc

private abbrev InsideCol (k : ℕ) := Fin k × Fin (k + 1)
private abbrev OtherCol (k : ℕ) := Fin k ⊕ Fin 3
private abbrev OtherRow (k : ℕ) := (Fin k × Fin 2) ⊕ Unit

private def insideCol {k : ℕ} (j : InsideCol k) : Fin (blockLength k) :=
  blockCol j.1 j.2.castSucc

private def otherRow {k : ℕ} : OtherRow k → Fin (blockLength k + 1) :=
  Sum.elim (fun a ↦ (blockCol a.1 (Fin.castLE (by omega) a.2)).castSucc) (fun _ ↦ Fin.last _)

private theorem blockCol_surjective {k : ℕ} (p : Fin (blockLength k)) :
    ∃ b i, blockCol b i = p := by
  have hb : p.val / (k + 2) < k := (Nat.div_lt_iff_lt_mul (by omega)).2 p.isLt
  refine ⟨⟨p.val / (k + 2), hb⟩, ⟨p.val % (k + 2), Nat.mod_lt _ (by omega)⟩, ?_⟩
  apply Fin.ext
  change p.val / (k + 2) * (k + 2) + p.val % (k + 2) = p.val
  rw [mul_comm, add_comm, Nat.mod_add_div]

private theorem covered_rows {k : ℕ} :
    Function.Surjective (Sum.elim (fun a : Fin k × Fin k ↦ blockRow a.1 a.2) otherRow :
      (Fin k × Fin k) ⊕ OtherRow k → Fin (blockLength k + 1)) := by
  intro p
  by_cases hp : p.val < blockLength k
  · obtain ⟨b, i, hi⟩ := blockCol_surjective (⟨p.val, hp⟩ : Fin (blockLength k))
    have hvi := congrArg Fin.val hi
    change (blockCol b i).val = p.val at hvi
    rw [blockCol_val] at hvi
    by_cases he : i.val < 2
    · exact ⟨.inr (.inl (b, ⟨i.val, he⟩)), Fin.ext hvi⟩
    · refine ⟨.inl (b, ⟨i.val - 2, by have := i.isLt; omega⟩), Fin.ext ?_⟩
      change b.val * (k + 2) + (i.val - 2 + 2) = p.val
      omega
  · exact ⟨.inr (.inr ()), Fin.ext (by have := p.isLt; change blockLength k = p.val; omega)⟩

private noncomputable def terminalSlack {n : ℕ} (v : Fin (n + 1) → Plane) (i : Fin 3)
    (z : Plane) : ℝ :=
  ![z 0 - v 0 0, v (Fin.last n) 0 - z 0, -slack (v 0) (v (Fin.last n)) z] i

private noncomputable def polygonSlack {k : ℕ} (v : Fin (blockLength k + 1) → Plane)
    (j : InsideCol k ⊕ OtherCol k) (z : Plane) : ℝ :=
  match j with
  | .inl j => slack (v (insideCol j).castSucc) (v (insideCol j).succ) z
  | .inr (.inl a) =>
    slack (v (blockCol a (Fin.last _)).castSucc) (v (blockCol a (Fin.last _)).succ) z
  | .inr (.inr l) => terminalSlack v l z

private theorem polygonSlack_nonneg {k : ℕ} (hk : 0 < k)
    {v : Fin (blockLength k + 1) → Plane} (C : ConvexChain v) (j : InsideCol k ⊕ OtherCol k)
    (i : Fin (blockLength k + 1)) : 0 ≤ polygonSlack v j (v i) := by
  have hp : (0 : Fin (blockLength k + 1)) < Fin.last _ := Nat.mul_pos hk (by omega)
  rcases j with j | (a | l)
  · exact C.edge_nonneg (insideCol j) i
  · exact C.edge_nonneg (blockCol a (Fin.last _)) i
  · change 0 ≤ terminalSlack v l (v i)
    fin_cases l
    · exact sub_nonneg.mpr (C.x_mono.monotone (Fin.zero_le i))
    · exact sub_nonneg.mpr (C.x_mono.monotone (Fin.le_last i))
    · exact neg_nonneg.mpr (C.chord_nonpos hp (Fin.zero_le i) (Fin.le_last i))

private theorem polygonSlack_imp_mem {k : ℕ} (hk : 0 < k)
    {v : Fin (blockLength k + 1) → Plane} (C : ConvexChain v) {z : Plane}
    (h : ∀ j : InsideCol k ⊕ OtherCol k, 0 ≤ polygonSlack v j z) :
    z ∈ convexHull ℝ (Set.range v) := by
  have hn : 0 < blockLength k := Nat.mul_pos hk (by omega)
  apply C.hull_of_slacks hn
    (sub_nonneg.mp (h (.inr (.inr 0)))) (sub_nonneg.mp (h (.inr (.inr 1))))
    (neg_nonneg.mp (h (.inr (.inr 2))))
  intro j
  obtain ⟨b, i, rfl⟩ := blockCol_surjective j
  by_cases hi : i.val < k + 1
  · exact h (.inl ⟨b, ⟨i.val, hi⟩⟩)
  · have he : i = Fin.last _ := Fin.ext (by have := i.isLt; change i.val = k + 1; omega)
    rw [he]
    exact h (.inr (.inl b))

private noncomputable def edgeLinear (a b : Plane) : Plane →ₗ[ℝ] ℝ :=
  LinearMap.proj 1 - slope a b • LinearMap.proj 0

private noncomputable def terminalLinear {n : ℕ} (v : Fin (n + 1) → Plane) (i : Fin 3) :
    Plane →ₗ[ℝ] ℝ :=
  ![LinearMap.proj 0, -LinearMap.proj 0, -edgeLinear (v 0) (v (Fin.last n))] i

private noncomputable def polygonLinear {k : ℕ} (v : Fin (blockLength k + 1) → Plane) :
    Plane →ₗ[ℝ] ((InsideCol k ⊕ OtherCol k) → ℝ) :=
  LinearMap.pi fun j ↦ match j with
    | .inl j => edgeLinear (v (insideCol j).castSucc) (v (insideCol j).succ)
    | .inr (.inl a) =>
      edgeLinear (v (blockCol a (Fin.last _)).castSucc) (v (blockCol a (Fin.last _)).succ)
    | .inr (.inr l) => terminalLinear v l

private theorem polygonLinear_add {k : ℕ} (v : Fin (blockLength k + 1) → Plane)
    (z : Plane) (j : InsideCol k ⊕ OtherCol k) :
    polygonLinear v z j + polygonSlack v j 0 = polygonSlack v j z := by
  rcases j with j | (a | l)
  · simp [polygonLinear, polygonSlack, edgeLinear, slack, line]
    ring
  · simp [polygonLinear, polygonSlack, edgeLinear, slack, line]
    ring
  · fin_cases l <;>
      simp [polygonLinear, polygonSlack, terminalLinear, terminalSlack, edgeLinear, slack, line] <;>
      ring

private theorem polygonLinear_injective {k : ℕ} (v : Fin (blockLength k + 1) → Plane) :
    Function.Injective (polygonLinear v) := by
  intro a b h
  have h₀ : a 0 = b 0 := congrFun h (.inr (.inr 0))
  have h₂ := congrFun h (.inr (.inr 2))
  have h₁ : a 1 = b 1 := by
    change -(a 1 - slope (v 0) (v (Fin.last _)) * a 0) =
      -(b 1 - slope (v 0) (v (Fin.last _)) * b 0) at h₂
    rw [h₀] at h₂
    linarith
  funext i
  fin_cases i
  · exact h₀
  · exact h₁

private def HasSimplexLift (P : Set Plane) (r : ℕ) : Prop :=
  ∃ (ι : Type) (h : Fintype ι), @Fintype.card ι h ≤ r ∧ Nonempty (@SimplexLift ι h P)

private theorem HasSimplexLift.map {P : Set Plane} {r : ℕ} (h : HasSimplexLift P r)
    (f : Plane →ₗ[ℝ] Plane) : HasSimplexLift (f '' P) r := by
  obtain ⟨ι, hι, hcard, ⟨L⟩⟩ := h
  refine ⟨ι, hι, hcard, ⟨L.space, f.comp L.project, ?_⟩⟩
  change (fun w ↦ f (L.project w)) '' _ = _
  rw [← Set.image_image f L.project, L.image_eq]

private theorem HasSimplexLift.sup {P Q : Set Plane} {r s : ℕ} (hP : HasSimplexLift P r)
    (hQ : HasSimplexLift Q s) : HasSimplexLift (convexHull ℝ (P ∪ Q)) (r + s) := by
  obtain ⟨α, hα, ha, ⟨L⟩⟩ := hP
  obtain ⟨β, hβ, hb, ⟨M⟩⟩ := hQ
  let instFintypeLeft := hα
  let instFintypeRight := hβ
  exact ⟨α ⊕ β, inferInstance, by simpa only [Fintype.card_sum] using Nat.add_le_add ha hb,
    L.sup M⟩

private theorem HasSimplexLift.of_range {ι : Type} [Fintype ι] (v : ι → Plane) :
    HasSimplexLift (convexHull ℝ (Set.range v)) (Fintype.card ι) :=
  ⟨ι, inferInstance, le_rfl, simplexLift_convexHull v⟩

private abbrev FactorIndex (k : ℕ) :=
  Fin k ⊕ ((Fin k × Fin 3) ⊕ (OtherRow k ⊕ OtherCol k))

private theorem AdmissibleChain.small_lift {k : ℕ} (hk : 0 < k)
    {v : Fin (blockLength k + 1) → Plane} (C : AdmissibleChain v) :
    HasSimplexLift (convexHull ℝ (Set.range v)) (7 * k + 5) := by
  classical
  let first (b : Fin k) := insideCol (b, 0)
  let last (b : Fin k) := insideCol (b, Fin.last k)
  let S (b : Fin k) (l : Fin 3) (z : Plane) :=
    ![slack (v (first b).castSucc) (v (first b).succ) z,
      slack (v (last b).castSucc) (v (last b).succ) z,
      slack (v (first b).castSucc) (v (last b).succ) z] l
  have hmix (j : InsideCol k) : ∃ L : Fin 3 → ℝ, (∀ l, 0 ≤ L l) ∧
      ∀ z, polygonSlack v (.inl j) z = ∑ l, L l * S j.1 l z := by
    obtain ⟨u, w, hu, hw, he, hw'⟩ := ordered_edge_mix C.toConvexChain
      (first j.1) (last j.1) (insideCol j)
      (blockCol_mono le_rfl (Fin.zero_le _)) (blockCol_mono le_rfl (Fin.le_last j.2))
    refine ⟨![u, w, 1 - u - w], ?_, ?_⟩
    · intro i
      fin_cases i
      · exact hu
      · exact hw
      · exact he
    · intro z
      simpa [Fin.sum_univ_three, S, polygonSlack] using hw' z
  choose L hL hLeq using hmix
  obtain ⟨s, hs, hscale⟩ := exists_block_scales hk C
  let R (a r b : Fin k) (l : Fin 3) :=
    S b l (v (blockRow a r)) - s a r / s b r * S b l (v (blockRow b r))
  have hscaled (a b r : Fin k) (j : Fin (k + 2)) :
      s a r / s b r * edgeSlack v (blockCol b j) (blockRow b r) ≤
        edgeSlack v (blockCol b j) (blockRow a r) := by
    have h := (le_div_iff₀ (hs a r)).mp (hscale a b r j)
    simpa only [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using h
  have hR (a r b : Fin k) (l : Fin 3) : 0 ≤ R a r b l := by
    fin_cases l
    · exact sub_nonneg.mpr (hscaled a b r 0)
    · exact sub_nonneg.mpr (hscaled a b r (Fin.last k).castSucc)
    · rcases lt_trichotomy a b with hab | rfl | hba
      · have ht : blockRow a r ≤ (first b).castSucc := by
          have h := block_end_le_start hab
          change a.val * (k + 2) + (r.val + 2) ≤ b.val * (k + 2) + 0
          omega
        have hbd : (first b).castSucc < (last b).succ := by
          change b.val * (k + 2) + 0 < b.val * (k + 2) + k + 1
          omega
        have ht₁ : (first b).castSucc ≤ blockRow b r := by
          change b.val * (k + 2) + 0 ≤ b.val * (k + 2) + (r.val + 2)
          omega
        have ht₂ : blockRow b r ≤ (last b).succ := by
          change b.val * (k + 2) + (r.val + 2) ≤ b.val * (k + 2) + k + 1
          omega
        exact sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos
          (div_nonneg (hs a r).le (hs b r).le)
          (C.toConvexChain.chord_nonpos hbd ht₁ ht₂)).trans
          (C.toConvexChain.left_nonneg ht hbd))
      · simp [R, div_self (hs a r).ne']
      · have ht : (last b).succ ≤ blockRow a r := by
          have h := block_end_le_start hba
          change b.val * (k + 2) + k + 1 ≤ a.val * (k + 2) + (r.val + 2)
          omega
        have hbd : (first b).castSucc < (last b).succ := by
          change b.val * (k + 2) + 0 < b.val * (k + 2) + k + 1
          omega
        have ht₁ : (first b).castSucc ≤ blockRow b r := by
          change b.val * (k + 2) + 0 ≤ b.val * (k + 2) + (r.val + 2)
          omega
        have ht₂ : blockRow b r ≤ (last b).succ := by
          change b.val * (k + 2) + (r.val + 2) ≤ b.val * (k + 2) + k + 1
          omega
        exact sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos
          (div_nonneg (hs a r).le (hs b r).le)
          (C.toConvexChain.chord_nonpos hbd ht₁ ht₂)).trans
          (C.toConvexChain.right_nonneg hbd ht))
  let u : (Fin k × Fin k) ⊕ OtherRow k → Fin (blockLength k + 1) :=
    Sum.elim (fun a ↦ blockRow a.1 a.2) otherRow
  let B (j : InsideCol k ⊕ OtherCol k) : FactorIndex k → ℝ := fun i ↦
    match i with
    | .inl r => j.elim (fun a ↦ polygonSlack v (.inl a) (v (blockRow a.1 r)) / s a.1 r) (fun _ ↦ 0)
    | .inr (.inl a) => j.elim (fun b ↦ if b.1 = a.1 then L b a.2 else 0) (fun _ ↦ 0)
    | .inr (.inr (.inl a)) => polygonSlack v j (v (otherRow a))
    | .inr (.inr (.inr a)) => if j = .inr a then 1 else 0
  let W (j : (Fin k × Fin k) ⊕ OtherRow k) : FactorIndex k → ℝ := fun i ↦
    match j, i with
    | .inl a, .inl r => if r = a.2 then s a.1 r else 0
    | .inl a, .inr (.inl b) => R a.1 a.2 b.1 b.2
    | .inl a, .inr (.inr (.inr j)) => polygonSlack v (.inr j) (v (blockRow a.1 a.2))
    | .inr a, .inr (.inr (.inl b)) => if b = a then 1 else 0
    | _, _ => 0
  have hB (j : InsideCol k ⊕ OtherCol k) (i : FactorIndex k) : 0 ≤ B j i := by
    rcases i with r | (a | (b | a))
    · rcases j with j | j
      · exact div_nonneg (polygonSlack_nonneg hk C.toConvexChain _ _) (hs j.1 r).le
      · exact le_rfl
    · rcases j with j | j
      · exact ite_nonneg (hL j a.2) le_rfl
      · exact le_rfl
    · exact polygonSlack_nonneg hk C.toConvexChain _ _
    · exact ite_nonneg zero_le_one le_rfl
  have hW (j : (Fin k × Fin k) ⊕ OtherRow k) (i : FactorIndex k) : 0 ≤ W j i := by
    rcases j with a | a <;> rcases i with r | (b | (c | d))
    · exact ite_nonneg (hs a.1 r).le le_rfl
    · exact hR _ _ _ _
    · exact le_rfl
    · exact polygonSlack_nonneg hk C.toConvexChain _ _
    · exact le_rfl
    · exact le_rfl
    · exact ite_nonneg zero_le_one le_rfl
    · exact le_rfl
  have hEq (t : (Fin k × Fin k) ⊕ OtherRow k) (j : InsideCol k ⊕ OtherCol k) :
      polygonSlack v j (v (u t)) = ∑ i, B j i * W t i := by
    rcases t with a | a <;> rcases j with j | j
    · simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, B, W, Sum.elim_inl,
        reduceCtorEq, ite_false, zero_mul, mul_zero, Finset.sum_const_zero,
        add_zero, u]
      simp only [mul_ite, ite_mul, zero_mul, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ite_true, ← Finset.ite_sum_zero, Finset.sum_ite_eq]
      have hr : ∑ l, L j l * R a.1 a.2 j.1 l =
          polygonSlack v (.inl j) (v (blockRow a.1 a.2)) -
            s a.1 a.2 / s j.1 a.2 * polygonSlack v (.inl j) (v (blockRow j.1 a.2)) := by
        simp only [R, mul_sub, ← mul_assoc, Finset.sum_sub_distrib]
        rw [hLeq, hLeq j (v (blockRow j.1 a.2))]
        congr 1
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro _ _
        ring
      rw [hr]
      ring
    · simp [Fintype.sum_sum_type, B, W, u, apply_ite]
    · simp [Fintype.sum_sum_type, B, W, u, apply_ite]
    · simp [Fintype.sum_sum_type, B, W, u, apply_ite]
  have hRange : Set.range (v ∘ u) = Set.range v :=
    by rw [Set.range_comp, Set.range_eq_univ.mpr covered_rows, Set.image_univ]
  have h := SimplexLift.le_of_factorization (v ∘ u) (polygonLinear v)
    (fun j ↦ polygonSlack v j 0) (polygonLinear_injective v) (by
      intro z hz
      rw [hRange]
      apply polygonSlack_imp_mem hk C.toConvexChain
      intro j
      exact polygonLinear_add v z j ▸ hz j) B W hB hW (fun t j ↦
        (polygonLinear_add v _ j).trans (hEq t j))
  rw [hRange] at h
  exact ⟨Option (FactorIndex k), inferInstance, by simp [FactorIndex, OtherRow, OtherCol]; omega, h⟩

private theorem HasSimplexLift.unmap_range {ι : Type} {v : ι → Plane} {r : ℕ}
    (f g : Plane →ₗ[ℝ] Plane) (hf : Function.LeftInverse g f)
    (h : HasSimplexLift (convexHull ℝ (Set.range (f ∘ v))) r) :
    HasSimplexLift (convexHull ℝ (Set.range v)) r := by
  have h' := h.map g
  have hcomp : g ∘ (f ∘ v) = v := funext fun i ↦ hf (v i)
  rwa [LinearMap.image_convexHull, ← Set.range_comp, hcomp] at h'

private theorem independent_map_linear {ι : Type} {v : ι → Plane}
    (hv : ConvexIndependent ℝ v) (f : Plane →ₗ[ℝ] Plane) (hf : Function.Injective f) :
    ConvexIndependent ℝ (f ∘ v) := by
  intro s i hi
  rw [Set.image_comp, ← LinearMap.image_convexHull] at hi
  exact hv s i (hf.mem_set_image.mp hi)

private noncomputable def shear (a : ℝ) : Plane →ₗ[ℝ] Plane :=
  LinearMap.pi ![LinearMap.proj 0 + a • LinearMap.proj 1, LinearMap.proj 1]

private theorem shear_leftInverse (a : ℝ) : Function.LeftInverse (shear (-a)) (shear a) := by
  intro v
  ext j
  fin_cases j
  · change v 0 + a * v 1 + -a * v 1 = v 0
    ring
  · rfl

private theorem exists_sorted_coordinates {n : ℕ} {v : Fin n → Plane} (hv : Function.Injective v) :
    ∃ a : ℝ, ∃ f : Fin n ↪ Fin n, StrictMono (fun i ↦ shear a (v (f i)) 0) := by
  classical
  let bad (p : Fin n × Fin n) :=
    (v p.2 0 - v p.1 0) / (v p.1 1 - v p.2 1)
  obtain ⟨a, ha⟩ := (Set.finite_range bad).exists_notMem
  have hx : Function.Injective (fun i ↦ shear a (v i) 0) := by
    intro i j h
    change v i 0 + a * v i 1 = v j 0 + a * v j 1 at h
    by_cases h1 : v i 1 = v j 1
    · apply hv
      have h0 : v i 0 = v j 0 := by rw [h1] at h; linarith
      ext l
      fin_cases l
      · exact h0
      · exact h1
    · exfalso
      apply ha
      refine ⟨(i,j), ?_⟩
      change (v j 0 - v i 0) / (v i 1 - v j 1) = a
      apply (div_eq_iff (sub_ne_zero.mpr h1)).2
      linarith only [h, mul_sub a (v i 1) (v j 1)]
  let X := Finset.univ.image (fun i ↦ shear a (v i) 0)
  have hX : X.card = n := by simp [X, Finset.card_image_of_injective _ hx]
  let xs := X.orderEmbOfFin hX
  have hl (i : Fin n) : ∃ j, shear a (v j) 0 = xs i := by
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (X.orderEmbOfFin_mem hX i)
    exact ⟨j, hj⟩
  choose f hf using hl
  have hf' : StrictMono (fun i ↦ shear a (v (f i)) 0) := by
    intro i j hij
    change shear a (v (f i)) 0 < shear a (v (f j)) 0
    rw [hf, hf]
    exact xs.strictMono hij
  exact ⟨a, ⟨f, fun i j h ↦ hf'.injective (congrArg (fun i ↦ shear a (v i) 0) h)⟩, hf'⟩

private theorem turn_ne_zero {ι : Type} [LinearOrder ι] {v : ι → Plane}
    (hv : ConvexIndependent ℝ v) (hx : StrictMono (fun i ↦ v i 0))
    {a b c : ι} (hab : a < b) (hbc : b < c) : turn (v a) (v b) (v c) ≠ 0 := by
  intro h
  have h₁ := line_right (hx hab)
  have h₂ := line_right (hx hbc)
  have h₃ := line_right (hx (hab.trans hbc))
  have hs : slope (v b) (v c) = slope (v a) (v b) := sub_eq_zero.mp h
  have he : slope (v a) (v c) = slope (v a) (v b) := by
    apply sub_eq_zero.mp
    refine (mul_eq_zero.mp ?_).resolve_left (sub_ne_zero.mpr (hx (hab.trans hbc)).ne')
    unfold line at h₁ h₂ h₃
    rw [hs] at h₂
    linear_combination h₃ - h₁ - h₂
  have hb : v b = ![v b 0, line (v a) (v c) (v b 0)] := by
    ext l
    fin_cases l
    · rfl
    · change v b 1 = line (v a) (v c) (v b 0)
      rw [show line (v a) (v c) (v b 0) = line (v a) (v b) (v b 0) by simp [line, he]]
      exact h₁.symm
  have hseg : v b ∈ segment ℝ (v a) (v c) := hb ▸
    line_point_mem (hx (hab.trans hbc)) (hx hab).le (hx hbc).le
  have hmem := hv ({a,c} : Set ι) b
    ((convex_convexHull ℝ (v '' ({a,c} : Set ι))).segment_subset
      (subset_convexHull ℝ _ ⟨a, by simp, rfl⟩)
      (subset_convexHull ℝ _ ⟨c, by simp, rfl⟩) hseg)
  simp [hab.ne', hbc.ne] at hmem

private noncomputable def reflectX : Plane →ₗ[ℝ] Plane :=
  LinearMap.pi ![-LinearMap.proj 0, LinearMap.proj 1]

private noncomputable def reflectY : Plane →ₗ[ℝ] Plane :=
  LinearMap.pi ![LinearMap.proj 0, -LinearMap.proj 1]

private theorem reflectX_involutive : Function.Involutive reflectX := by
  intro x
  ext i
  fin_cases i
  · exact neg_neg _
  · rfl

private theorem reflectY_involutive : Function.Involutive reflectY := by
  intro x
  ext i
  fin_cases i
  · rfl
  · exact neg_neg _

private theorem reflectY_turn (a b c : Plane) :
    turn (reflectY a) (reflectY b) (reflectY c) = -turn a b c := by
  have hs (a b : Plane) : slope (reflectY a) (reflectY b) = -slope a b := by
    change (-b 1 - -a 1) / gap a b = -((b 1 - a 1) / gap a b)
    rw [← neg_div]
    congr 1
    ring
  simp only [turn, hs]
  ring

private theorem reflectX_swap_gap (a b : Plane) :
    gap (reflectX b) (reflectX a) = gap a b := by
  change -a 0 - -b 0 = b 0 - a 0
  ring

private theorem reflectX_swap_turn (a b c : Plane) :
    turn (reflectX c) (reflectX b) (reflectX a) = turn a b c := by
  have hs (a b : Plane) : slope (reflectX b) (reflectX a) = -slope a b := by
    rw [slope, reflectX_swap_gap, slope, ← neg_div]
    change (a 1 - b 1) / gap a b = -(b 1 - a 1) / gap a b
    congr 1
    ring
  simp only [turn, hs]
  ring

private def tuple3 {α : Type} (a b c : α) : Fin 3 → α := ![a,b,c]
private def tuple4 {α : Type} (a b c d : α) : Fin 4 → α := ![a,b,c,d]

private theorem tuple3_mono {α : Type} [Preorder α] {a b c : α} (h₁ : a < b) (h₂ : b < c) :
    StrictMono (tuple3 a b c) := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  fin_cases i
  · exact h₁
  · exact h₂

private theorem tuple4_mono {α : Type} [Preorder α] {a b c d : α}
    (h₁ : a < b) (h₂ : b < c) (h₃ : c < d) : StrictMono (tuple4 a b c d) := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  fin_cases i
  · exact h₁
  · exact h₂
  · exact h₃

private theorem orientTurns {M : ℕ} (v : Fin M → Plane) (hx : StrictMono fun i ↦ v i 0)
    (hv : ConvexIndependent ℝ v) (e : Bool)
    (he : ∀ {i j l}, i < j → j < l → decide (0 < turn (v i) (v j) (v l)) = e) :
    ∃ Y : Plane →ₗ[ℝ] Plane, Function.Involutive Y ∧ ConvexChain (Y ∘ v) ∧
      ∀ x, Y x 0 = x 0 := by
  cases e with
  | false =>
    refine ⟨reflectY, reflectY_involutive, ⟨hx, ?_⟩, fun _ ↦ rfl⟩
    intro i j l hij hjl
    change 0 < turn (reflectY (v i)) (reflectY (v j)) (reflectY (v l))
    rw [reflectY_turn, neg_pos]
    exact lt_of_le_of_ne (le_of_not_gt (of_decide_eq_false (he hij hjl)))
      (turn_ne_zero hv hx hij hjl)
  | true =>
    exact ⟨LinearMap.id, fun _ ↦ rfl,
      ⟨hx, fun ⦃_ _ _⦄ hij hjl ↦ of_decide_eq_true (he hij hjl)⟩, fun _ ↦ rfl⟩

private theorem orientGaps {M : ℕ} (v : Fin M → Plane) (C : ConvexChain v) (d : Bool)
    (hd : ∀ {i j l}, i < j → j < l → decide (gap (v j) (v l) ≤ gap (v i) (v j)) = d) :
    ∃ (X : Plane →ₗ[ℝ] Plane) (p : Fin M ≃ Fin M), Function.Involutive X ∧
      ConvexChain (X ∘ v ∘ p) ∧ ∀ {i j l}, i < j → j < l →
        gap (X (v (p j))) (X (v (p l))) ≤ gap (X (v (p i))) (X (v (p j))) := by
  cases d with
  | true =>
    exact ⟨LinearMap.id, Equiv.refl _, fun _ ↦ rfl, C,
      fun hij hjl ↦ of_decide_eq_true (hd hij hjl)⟩
  | false =>
    refine ⟨reflectX, Fin.revPerm, reflectX_involutive, ⟨?_, ?_⟩, ?_⟩
    · intro i j hij
      exact neg_lt_neg (C.x_mono (Fin.rev_lt_rev.mpr hij))
    · intro i j l hij hjl
      change 0 < turn (reflectX (v i.rev)) (reflectX (v j.rev)) (reflectX (v l.rev))
      rw [reflectX_swap_turn]
      exact C.turn_pos (Fin.rev_lt_rev.mpr hjl) (Fin.rev_lt_rev.mpr hij)
    · intro i j l hij hjl
      rw [reflectX_swap_gap, reflectX_swap_gap]
      exact le_of_not_ge (of_decide_eq_false (hd (Fin.rev_lt_rev.mpr hjl) (Fin.rev_lt_rev.mpr hij)))

private theorem homogeneous_quadruples (s : ℕ) :
    ∃ M, ∀ v : Fin M → Plane, ConvexChain v →
      (∀ {i j l}, i < j → j < l → gap (v j) (v l) ≤ gap (v i) (v j)) →
        ∃ g : Fin s ↪ Fin M, AdmissibleChain (v ∘ g) := by
  classical
  obtain ⟨M, hM⟩ := finiteRamsey 4 s (Bool × Bool)
  refine ⟨M, fun v C hgap ↦ ?_⟩
  let χ (t : Fin 4 → Fin M) : Bool × Bool :=
    (decide (turn (v (t 0)) (v (t 1)) (v (t 2)) ≤ turn (v (t 1)) (v (t 2)) (v (t 3))),
     decide (slack (v (t 0)) (v (t 1)) (v (t 2)) ≤ slack (v (t 1)) (v (t 2)) (v (t 3))))
  obtain ⟨g, hg, ⟨d₁, d₂⟩, hχ⟩ := hM χ
  let w := v ∘ g
  have H {i j l z : Fin s} (hij : i < j) (hjl : j < l) (hlz : l < z) :
      (decide (turn (w i) (w j) (w l) ≤ turn (w j) (w l) (w z)),
        decide (slack (w i) (w j) (w l) ≤ slack (w j) (w l) (w z))) = (d₁, d₂) :=
    hχ (tuple4 i j l z) (tuple4_mono hij hjl hlz)
  refine ⟨⟨g, hg.injective⟩,
    ⟨C.x_mono.comp hg, fun ⦃_ _ _⦄ h₁ h₂ ↦ C.turn_pos (hg h₁) (hg h₂)⟩,
    fun ⦃_ _ _⦄ h₁ h₂ ↦ hgap (hg h₁) (hg h₂), ?_, ?_⟩
  · cases d₁
    · exact Or.inr fun ⦃_ _ _ _⦄ h₁ h₂ h₃ ↦ le_of_not_ge
        (of_decide_eq_false (congrArg Prod.fst (H h₁ h₂ h₃)))
    · exact Or.inl fun ⦃_ _ _ _⦄ h₁ h₂ h₃ ↦ of_decide_eq_true (congrArg Prod.fst (H h₁ h₂ h₃))
  · cases d₂
    · exact Or.inr fun ⦃_ _ _ _⦄ h₁ h₂ h₃ ↦ le_of_not_ge
        (of_decide_eq_false (congrArg Prod.snd (H h₁ h₂ h₃)))
    · exact Or.inl fun ⦃_ _ _ _⦄ h₁ h₂ h₃ ↦ of_decide_eq_true (congrArg Prod.snd (H h₁ h₂ h₃))

private theorem exists_admissible_subset (k : ℕ) (hk : 0 < k) :
    ∃ N, ∀ n ≥ N, ∀ v : Fin n → Plane, ConvexIndependent ℝ v →
      ∃ f : Fin (blockLength k + 1) ↪ Fin n,
        HasSimplexLift (convexHull ℝ (Set.range (v ∘ f))) (7 * k + 5) := by
  classical
  obtain ⟨M, hM⟩ := homogeneous_quadruples (blockLength k + 1)
  obtain ⟨N, hN⟩ := finiteRamsey 3 M (Bool × Bool)
  refine ⟨N, fun n hn v hv ↦ ?_⟩
  obtain ⟨a, f, hf⟩ := exists_sorted_coordinates hv.injective
  let v₀ : Fin N → Plane := shear a ∘ v ∘ f ∘ Fin.castLE hn
  have h₀ : StrictMono (fun i ↦ v₀ i 0) := hf.comp (Fin.strictMono_castLE hn)
  have hv₀ : ConvexIndependent ℝ v₀ := independent_map_linear
    (hv.comp_embedding ((Fin.castLEEmb hn).trans f)) _ (shear_leftInverse a).injective
  let χ (t : Fin 3 → Fin N) : Bool × Bool :=
    (decide (0 < turn (v₀ (t 0)) (v₀ (t 1)) (v₀ (t 2))),
     decide (gap (v₀ (t 1)) (v₀ (t 2)) ≤ gap (v₀ (t 0)) (v₀ (t 1))))
  obtain ⟨u, hu, ⟨e, d⟩, hc⟩ := hN χ
  let v₁ := v₀ ∘ u
  have hx₁ : StrictMono (fun i ↦ v₁ i 0) := h₀.comp hu
  have hv₁ : ConvexIndependent ℝ v₁ := hv₀.comp_embedding ⟨u, hu.injective⟩
  have hχ {i j l : Fin M} (hij : i < j) (hjl : j < l) :
      (decide (0 < turn (v₁ i) (v₁ j) (v₁ l)),
        decide (gap (v₁ j) (v₁ l) ≤ gap (v₁ i) (v₁ j))) = (e,d) :=
    hc (tuple3 i j l) (tuple3_mono hij hjl)
  obtain ⟨Y, hY, CY, hYx⟩ := orientTurns v₁ hx₁ hv₁ e
    (fun hij hjl ↦ congrArg Prod.fst (hχ hij hjl))
  let v₂ := Y ∘ v₁
  have hd {i j l : Fin M} (hij : i < j) (hjl : j < l) :
      decide (gap (v₂ j) (v₂ l) ≤ gap (v₂ i) (v₂ j)) = d := by
    calc
      _ = decide (gap (v₁ j) (v₁ l) ≤ gap (v₁ i) (v₁ j)) := by
        apply decide_eq_decide.mpr
        simp only [v₂, Function.comp_apply, gap, hYx]
      _ = d := congrArg Prod.snd (hχ hij hjl)
  obtain ⟨X, p, hX, CX, hgap⟩ := orientGaps v₂ CY d hd
  obtain ⟨g, hg⟩ := hM (X ∘ v₂ ∘ p) CX hgap
  let emb := (((g.trans p.toEmbedding).trans
    (⟨u, hu.injective⟩ : _ ↪ _)).trans (Fin.castLEEmb hn)).trans f
  refine ⟨emb, ?_⟩
  have h := HasSimplexLift.unmap_range (v := v₂ ∘ p ∘ g) X X hX (hg.small_lift hk)
  have h' := HasSimplexLift.unmap_range (v := v₁ ∘ p ∘ g) Y Y hY h
  exact HasSimplexLift.unmap_range (v := v ∘ emb) (shear a) (shear (-a)) (shear_leftInverse a) h'

private theorem HasSimplexLift.complexity_le {P : Set Plane} {r : ℕ} (h : HasSimplexLift P r) :
    extensionComplexity P ≤ r + 2 := by
  obtain ⟨ι, hι, hr, ⟨L⟩⟩ := h
  let instFintypeIndex := hι
  exact (Nat.sInf_le L.formulation).trans (Nat.add_le_add_right hr 2)

private theorem lift_bound_from_subsets {m c N : ℕ} (hm : 0 < m)
    (H : ∀ n ≥ N, ∀ v : Fin n → Plane, ConvexIndependent ℝ v →
      ∃ f : Fin m ↪ Fin n, HasSimplexLift (convexHull ℝ (Set.range (v ∘ f))) c)
    (n : ℕ) (v : Fin n → Plane) (hv : ConvexIndependent ℝ v) :
    ∃ r, HasSimplexLift (convexHull ℝ (Set.range v)) r ∧ (r : ℝ) ≤ (c : ℝ) / m * n + N := by
  classical
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n < N
    · refine ⟨n, by simpa using HasSimplexLift.of_range v, ?_⟩
      have h : (n : ℝ) ≤ N := by exact_mod_cast hn.le
      exact h.trans (le_add_of_nonneg_left (by positivity))
    · obtain ⟨f, hf⟩ := H n (le_of_not_gt hn) v hv
      let S : Set (Fin n) := Set.range f
      let q := Fintype.card (Sᶜ : Set (Fin n))
      let e : Fin q ≃ (Sᶜ : Set (Fin n)) := (Fintype.equivFin _).symm
      let g : Fin q ↪ Fin n := e.toEmbedding.trans (Function.Embedding.subtype _)
      have hcard : Fintype.card S = m := by
        simpa only [S, Fintype.card_fin] using Fintype.card_range f
      have hq : m + q = n := by
        have h := Fintype.card_subtype_compl (p := fun i : Fin n ↦ i ∈ S)
        change q = Fintype.card (Fin n) - Fintype.card S at h
        rw [Fintype.card_fin, hcard] at h
        have hf' : m ≤ n := by simpa using Fintype.card_le_of_injective f f.injective
        omega
      obtain ⟨r, hr, hreal⟩ := ih q (by omega) (v ∘ g) (hv.comp_embedding g)
      have hunion : Set.range (v ∘ f) ∪ Set.range (v ∘ g) = Set.range v := by
        apply Set.Subset.antisymm
        · rintro x (⟨i, rfl⟩ | ⟨i, rfl⟩)
          · exact Set.mem_range_self (f i)
          · exact Set.mem_range_self (g i)
        · rintro _ ⟨i, rfl⟩
          by_cases hi : i ∈ S
          · obtain ⟨j, hj⟩ := hi
            exact Or.inl ⟨j, congrArg v hj⟩
          · let j : (Sᶜ : Set (Fin n)) := ⟨i, hi⟩
            exact Or.inr ⟨e.symm j, congrArg (fun z : (Sᶜ : Set (Fin n)) ↦ v z.val)
              (e.apply_symm_apply j)⟩
      have hsup := hf.sup hr
      rw [convexHull_convexHull_union_left, convexHull_convexHull_union_right, hunion] at hsup
      refine ⟨c + r, hsup, ?_⟩
      have hmq : (m : ℝ) + q = n := by exact_mod_cast hq
      have hmul : (c : ℝ) / m * m = c := div_mul_cancel₀ _ (by exact_mod_cast hm.ne')
      rw [Nat.cast_add, ← hmq, mul_add, hmul]
      linarith

private theorem eventually_complexity_lt (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ v : Fin n → Plane, ConvexIndependent ℝ v →
      (extensionComplexity (convexHull ℝ (Set.range v)) : ℝ) < ε * n := by
  obtain ⟨k, hk⟩ := exists_nat_gt (max 1 (24 / ε))
  have hk₁ : (1 : ℝ) ≤ k := (le_max_left _ _).trans hk.le
  have hk₀ : 0 < k := by exact_mod_cast (zero_lt_one.trans_le hk₁)
  have hεk : 24 < ε * (k : ℝ) := by
    rw [mul_comm]
    exact (div_lt_iff₀ hε).mp ((le_max_right _ _).trans_lt hk)
  let m := blockLength k + 1
  let c := 7 * k + 5
  have hm : 0 < m := Nat.succ_pos _
  have hc : (c : ℝ) / m ≤ ε / 2 := by
    apply (div_le_iff₀ (by exact_mod_cast hm)).2
    have h₁ : (c : ℝ) ≤ 12 * (k : ℝ) := by
      push_cast [c]
      linarith
    have h₂ : 12 * (k : ℝ) ≤ (ε / 2 * k) * k :=
      mul_le_mul_of_nonneg_right (by linarith only [hεk]) (by positivity)
    have h₃ : (k : ℝ) * k ≤ (m : ℝ) := by
      push_cast [m, blockLength]
      nlinarith only [hk₁]
    exact h₁.trans (h₂.trans (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left h₃ (by positivity)))
  obtain ⟨N, hN⟩ := exists_admissible_subset k hk₀
  obtain ⟨T, hT⟩ := exists_nat_gt (((N : ℝ) + 2) / (ε / 2))
  refine ⟨T, fun n hn v hv ↦ ?_⟩
  obtain ⟨r, hr, hbound⟩ := lift_bound_from_subsets hm hN n v hv
  have h₁ : (extensionComplexity (convexHull ℝ (Set.range v)) : ℝ) ≤ (r : ℝ) + 2 := by
    exact_mod_cast hr.complexity_le
  have h₂ : (N : ℝ) + 2 < ε / 2 * n := by
    rw [mul_comm]
    exact (div_lt_iff₀ (by positivity)).mp (hT.trans_le (by exact_mod_cast hn))
  have h₃ := mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg n)
  linarith

/--
Resolved false: Shitov proved that every convex polygon with `n > 3` vertices is a linear projection
of a polytope with at most `147 n^{2/3}` facets, so for every `ε > 0` all large `n`-gons have
extension complexity below `ε n`; Shitov identifies the Open Problem Garden question with his
Question 4. Source: Open Problem Garden, Extension complexity of (convex) polygons (node 37341;
posted by DOT), http://www.openproblemgarden.org/op/extension_complexity_of_convex_polygons;
resolution: Y. Shitov, Sublinear extensions of polygons, Proc. Lond. Math. Soc. (3) 132(4) (2026),
e70137, doi:10.1112/plms.70137; arXiv:1412.0728, Theorem 5: pc(n) ≤ 147 n^{2/3} for all n > 3, where
pc(n) is the smallest number such that every convex polygon with n vertices is a linear projection
of a polytope with at most pc(n) facets (Question 1); Section 2 identifies the Open Problem Garden
question with Question 4 ('Do we have pc(n) > εn for some fixed ε > 0?') and states that Theorem 5
goes against the expected affirmative answer, https://doi.org/10.1112/plms.70137.
-/
public theorem linearExtensionComplexityPolygons_refuted :
    ¬ linearExtensionComplexityPolygons
    := by
  rintro ⟨ε, hε, h⟩
  obtain ⟨N, hN⟩ := eventually_complexity_lt ε hε
  obtain ⟨n, hn, v, hv, hlarge⟩ := h N
  exact (hN n hn v hv).not_ge hlarge

end MathlibExt.Geometry.PolygonExtensionComplexityOpenGardenProblem37341Wanted
