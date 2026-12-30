/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.GeometricVerdierDuality.ConstantCohomology
public import Mathlib.Analysis.Convex.PathConnected

/-!
# Cohomology with compact supports of boxes

Rational cohomology with compact supports of closed and open boxes in the real coordinate space
`ℝ^N`.

## Main results

* `hcOn_Icc_eq_zero`: the sheaf `ℚ_K` of a closed box `K` has no cohomology with compact supports
  in positive degrees.
* `hcOn_openBox_subsingleton` and `hcOn_openBox_equiv`: for a nonempty open box `U` in `ℝ^N`, the
  sheaf `ℚ_U` has cohomology with compact supports only in degree `N`, where it is
  one-dimensional.
* `bijective_openBox_univ`: extension by zero from a nonempty open box to `ℝ^N` is bijective on
  cohomology with compact supports.
* `hcOn_univ_equiv`: `H_c^N(ℝ^N, ℚ)` is one-dimensional.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Topology Set

namespace MathlibExt.AlgebraicGeometry.GeometricVerdierDuality

open MathlibExt.AlgebraicGeometry.PerverseSheaves
open MathlibExt.AlgebraicGeometry.CompactSupportBetti
open MathlibExt.Topology.Sheaves

/-- The real coordinate space `ℝ^N`, as an object of the category of topological spaces. -/
abbrev Coord (N : ℕ) : TopCat.{0} := TopCat.of (Fin N → ℝ)

variable {N : ℕ}

/-! ### A subdivision principle for closed boxes -/

/-- Let `P` be a property of the closed boxes contained in a given box `[a₀, b₀]`. Suppose that
every point has a neighbourhood `V` such that `P` holds for the boxes contained in `V`, and that `P`
holds for a box if it holds for the two boxes into which a coordinate hyperplane cuts it. Then `P`
holds for `[a₀, b₀]`. -/
theorem box_induction (P : (Fin N → ℝ) → (Fin N → ℝ) → Prop) {a₀ b₀ : Fin N → ℝ} (h₀ : a₀ ≤ b₀)
    (hloc : ∀ x, ∃ V : Set (Fin N → ℝ), IsOpen V ∧ x ∈ V ∧
      ∀ a b, a ≤ b → Icc a b ⊆ V → Icc a b ⊆ Icc a₀ b₀ → P a b)
    (hcut : ∀ a b, a ≤ b → Icc a b ⊆ Icc a₀ b₀ → ∀ i, ∀ c ∈ Icc (a i) (b i),
      P a (Function.update b i c) → P (Function.update a i c) b → P a b) : P a₀ b₀ := by
  classical
  choose V hVo hxV hV using hloc
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric (isCompact_Icc (a := a₀) (b := b₀)) hVo
    (fun x _ => mem_iUnion.2 ⟨x, hxV x⟩)
  have hsmall : ∀ a b, a ≤ b → Icc a b ⊆ Icc a₀ b₀ → (∀ i, b i - a i < δ) → P a b := by
    intro a b hab hsub hlt
    obtain ⟨x, hx⟩ := hball a (hsub ⟨le_rfl, hab⟩)
    refine hV x a b hab (fun y hy => hx ?_) hsub
    rw [Metric.mem_ball, dist_pi_lt_iff hδ]
    intro i
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 (hy.1 i))]
    linarith [hy.2 i, hlt i]
  have hmain : ∀ s : Finset (Fin N), ∀ a b, a ≤ b → Icc a b ⊆ Icc a₀ b₀ →
      (∀ i ∉ s, b i - a i < δ) → P a b := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact fun a b hab hsub h => hsmall a b hab hsub fun i => h i (Finset.notMem_empty i)
    | insert i s his ih =>
      have hk : ∀ k : ℕ, ∀ a b, a ≤ b → Icc a b ⊆ Icc a₀ b₀ →
          (∀ j ∉ insert i s, b j - a j < δ) → b i - a i ≤ k * (δ / 2) → P a b := by
        intro k
        induction k with
        | zero =>
          intro a b hab hsub h hi
          refine ih a b hab hsub fun j hj => ?_
          by_cases hji : j = i
          · subst hji
            simp only [Nat.cast_zero, zero_mul] at hi
            linarith
          · exact h j (by simp [hji, hj])
        | succ k ihk =>
          intro a b hab hsub h hi
          by_cases hlt : b i - a i < δ
          · refine ih a b hab hsub fun j hj => ?_
            by_cases hji : j = i
            · exact hji ▸ hlt
            · exact h j (by simp [hji, hj])
          · push Not at hlt
            have hc : b i - δ / 2 ∈ Icc (a i) (b i) := ⟨by linarith, by linarith⟩
            have hb : Function.update b i (b i - δ / 2) ≤ b :=
              update_le_iff.2 ⟨hc.2, fun _ _ => le_rfl⟩
            have ha : a ≤ Function.update a i (b i - δ / 2) :=
              le_update_iff.2 ⟨hc.1, fun _ _ => le_rfl⟩
            have hab' : a ≤ Function.update b i (b i - δ / 2) :=
              le_update_iff.2 ⟨hc.1, fun j _ => hab j⟩
            have hab'' : Function.update a i (b i - δ / 2) ≤ b :=
              update_le_iff.2 ⟨hc.2, fun j _ => hab j⟩
            refine hcut a b hab hsub i _ hc ?_ ?_
            · refine ihk _ _ hab' ((Icc_subset_Icc le_rfl hb).trans hsub) (fun j hj => ?_) ?_
              · have hji : j ≠ i := fun h => hj (by simp [h])
                rw [Function.update_of_ne hji]
                exact h j hj
              · rw [Function.update_self]
                push_cast at hi
                linarith
            · refine ih _ _ hab'' ((Icc_subset_Icc ha le_rfl).trans hsub) fun j hj => ?_
              by_cases hji : j = i
              · subst hji
                rw [Function.update_self]
                linarith
              · rw [Function.update_of_ne hji]
                exact h j (by simp [hji, hj])
      intro a b hab hsub h
      obtain ⟨k, hk'⟩ := exists_nat_ge ((b i - a i) / (δ / 2))
      exact hk k a b hab hsub h ((div_le_iff₀ (by linarith)).1 hk')
  exact hmain Finset.univ a₀ b₀ h₀ Subset.rfl fun i hi => absurd (Finset.mem_univ i) hi

/-! ### Closed boxes are acyclic -/

private theorem Icc_inter_le {a b : Fin N → ℝ} {i : Fin N} {c : ℝ} (hc : c ≤ b i) :
    Icc a b ∩ {x | x i ≤ c} = Icc a (Function.update b i c) := by
  ext x
  simp only [mem_inter_iff, mem_Icc, mem_ofPred_eq, le_update_iff]
  constructor
  · exact fun h => ⟨h.1.1, h.2, fun j _ => h.1.2 j⟩
  · refine fun h => ⟨⟨h.1, fun j => ?_⟩, h.2.1⟩
    by_cases hj : j = i
    · subst hj
      exact h.2.1.trans hc
    · exact h.2.2 j hj

private theorem Icc_inter_ge {a b : Fin N → ℝ} {i : Fin N} {c : ℝ} (hc : a i ≤ c) :
    Icc a b ∩ {x | c ≤ x i} = Icc (Function.update a i c) b := by
  ext x
  simp only [mem_inter_iff, mem_Icc, mem_ofPred_eq, update_le_iff]
  constructor
  · exact fun h => ⟨⟨h.2, fun j _ => h.1.1 j⟩, h.1.2⟩
  · refine fun h => ⟨⟨fun j => ?_, h.2⟩, h.1.1⟩
    by_cases hj : j = i
    · subst hj
      exact hc.trans h.1.1
    · exact h.1.2 j hj

private theorem isClosed_le_coord (i : Fin N) (c : ℝ) : IsClosed {x : Coord N | x i ≤ c} :=
  isClosed_le (continuous_apply i) continuous_const

private theorem isClosed_ge_coord (i : Fin N) (c : ℝ) : IsClosed {x : Coord N | c ≤ x i} :=
  isClosed_le continuous_const (continuous_apply i)

private theorem hcOnMap_zero_surjective {Y : TopCat.{0}} {A C : Set Y} (h : Compat A C)
    (hA : IsClosed A) (hAc : IsCompact A) (hC : IsPreconnected C) (hCA : C ⊆ A) :
    Function.Surjective (hcOnMap 0 h) := by
  intro β
  by_cases hne : C.Nonempty
  · obtain ⟨p, hp⟩ := hne
    obtain ⟨α, hα⟩ := exists_hcOnZeroValue_eq hA hAc (hcOnZeroValue β p)
    refine ⟨α, hcOnZeroValue_ext fun x hx => ?_⟩
    rw [hcOnZeroValue_map h α x hx, hα x (hCA hx)]
    exact hcOnZeroValue_eq hC β hp hx
  · exact ⟨0, hcOnZeroValue_ext fun x hx => absurd ⟨x, hx⟩ hne⟩

/-- For a nonempty closed box `K` in `ℝ^N`, the constant sheaf `ℚ` on `K` extended by zero has no
cohomology with compact supports in positive degrees. -/
theorem hcOn_Icc_eq_zero (n : ℕ) (a b : Fin N → ℝ) (hab : a ≤ b)
    (α : HcOn (Y := Coord N) (n + 1) (Icc a b)) : α = 0 := by
  induction n using Nat.strong_induction_on generalizing a b with
  | _ n ih =>
    have key : ∀ h : Compat (Y := Coord N) (Icc a b) (Icc a b), hcOnMap (n + 1) h α = 0 := by
      refine box_induction (fun a' b' => ∀ h : Compat (Y := Coord N) (Icc a b) (Icc a' b'),
        hcOnMap (n + 1) h α = 0) hab (fun x => ?_) ?_
      · obtain ⟨V, hVo, hxV, hV⟩ := exists_open_forall_constOn n α x
        exact ⟨V, hVo, hxV, fun a' b' _ hsub _ h =>
          hV (Icc a' b') isClosed_Icc isCompact_Icc hsub (constOnMap h)⟩
      · intro a' b' hab' hsub i c hc h₁ h₂ h
        rw [← Icc_inter_le hc.2] at h₁
        rw [← Icc_inter_ge hc.1] at h₂
        have hA : IsLocallyClosed (X := Coord N) (Icc a' b') := isClosed_Icc.isLocallyClosed
        have e : Icc a' b' ∩ {x | c ≤ x i} ∩ {x | x i ≤ c} =
            Icc (Function.update a' i c) (Function.update b' i c) := by
          rw [Icc_inter_ge hc.1, Icc_inter_le hc.2]
        have hle : Function.update a' i c ≤ Function.update b' i c :=
          update_le_update_iff.2 ⟨le_rfl, fun j _ => hab' j⟩
        refine hcOn_eq_zero_of_cover (isClosed_le_coord i c) (isClosed_ge_coord i c) hA
          (fun x _ => le_total (x i) c) n ?_ _ ?_ ?_
        · cases n with
          | zero =>
            refine hcOnMap_zero_surjective _ (isClosed_Icc.inter (isClosed_ge_coord i c))
              (isCompact_Icc.inter_right (isClosed_ge_coord i c)) ?_ inter_subset_left
            rw [e]
            exact (convex_Icc _ _).isPreconnected
          | succ m =>
            intro β
            refine ⟨0, ?_⟩
            rw [map_zero]
            have h' : ∀ C : Set (Coord N), C = Icc (Function.update a' i c)
                (Function.update b' i c) → ∀ β : HcOn (m + 1) C, 0 = β := by
              rintro C rfl β
              exact (ih m (Nat.lt_succ_self m) _ _ hle β).symm
            exact h' _ e β
        · rw [hcOnMap_comp (n + 1) h _ (Compat.of_subset_isClosed
            (isClosed_Icc.inter (isClosed_le_coord i c)) (inter_subset_left.trans hsub))
            (fun x hx => hx.2.1)]
          exact h₁ _
        · rw [hcOnMap_comp (n + 1) h _ (Compat.of_subset_isClosed
            (isClosed_Icc.inter (isClosed_ge_coord i c)) (inter_subset_left.trans hsub))
            (fun x hx => hx.2.1)]
          exact h₂ _
    have hc : Compat (Y := Coord N) (Icc a b) (Icc a b) :=
      Compat.of_subset_isClosed isClosed_Icc Subset.rfl
    rw [← hcOnMap_id (n + 1) hc α]
    exact key hc

/-! ### Products of sides -/

/-- The product of the subsets `J i` of the real line, as a subset of `ℝ^N`. -/
def sideBox (J : Fin N → Set ℝ) : Set (Coord N) := {x | ∀ i, x i ∈ J i}

private theorem sideBox_Icc (a b : Fin N → ℝ) : sideBox (fun i => Icc (a i) (b i)) = Icc a b := by
  ext x
  exact ⟨fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩, fun h i => ⟨h.1 i, h.2 i⟩⟩

private theorem sideBox_update_inter (J : Fin N → Set ℝ) (i : Fin N) (K Z : Set ℝ) :
    sideBox (Function.update J i (K ∩ Z)) =
      sideBox (Function.update J i K) ∩ {x : Coord N | x i ∈ Z} := by
  ext x
  simp only [sideBox, mem_ofPred_eq, mem_inter_iff]
  constructor
  · intro h
    have hi := h i
    rw [Function.update_self] at hi
    refine ⟨fun j => ?_, hi.2⟩
    by_cases hj : j = i
    · subst hj
      rw [Function.update_self]
      exact hi.1
    · have := h j
      rw [Function.update_of_ne hj] at this ⊢
      exact this
  · rintro ⟨h, hZ⟩ j
    have hj' := h j
    by_cases hj : j = i
    · subst hj
      rw [Function.update_self] at hj' ⊢
      exact ⟨hj', hZ⟩
    · rw [Function.update_of_ne hj] at hj' ⊢
      exact hj'

private theorem isClosed_side (i : Fin N) {Z : Set ℝ} (hZ : IsClosed Z) :
    IsClosed {x : Coord N | x i ∈ Z} :=
  hZ.preimage (continuous_apply i)

private theorem isLocallyClosed_sideBox {J : Fin N → Set ℝ} (h : ∀ i, IsLocallyClosed (J i)) :
    IsLocallyClosed (sideBox J) := by
  choose U Z hU hZ hJ using h
  refine ⟨{x | ∀ i, x i ∈ U i}, {x | ∀ i, x i ∈ Z i}, ?_, ?_, ?_⟩
  · simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun i => (hU i).preimage (continuous_apply i)
  · simp only [ofPred_forall]
    exact isClosed_iInter fun i => (hZ i).preimage (continuous_apply i)
  · ext x
    simp only [sideBox, mem_ofPred_eq, mem_inter_iff, hJ]
    exact forall_and

/-- The smallest class of subsets of the real line which contains the nonempty compact intervals and
such that `K \ Z` belongs to it if `Z` is closed and `K` and `K ∩ Z` belong to it. -/
inductive IsSide : Set ℝ → Prop
  | icc (a b : ℝ) (h : a ≤ b) : IsSide (Icc a b)
  | diff {K Z : Set ℝ} (hZ : IsClosed Z) (hK : IsSide K) (hKZ : IsSide (K ∩ Z)) :
      IsSide (K ∩ Zᶜ)

private theorem IsSide.isLocallyClosed {K : Set ℝ} (h : IsSide K) : IsLocallyClosed K := by
  induction h with
  | icc a b h => exact isClosed_Icc.isLocallyClosed
  | diff hZ _ _ ih _ => exact ih.inter hZ.isOpen_compl.isLocallyClosed

private theorem isSide_singleton (a : ℝ) : IsSide {a} := by
  rw [← Icc_self]
  exact .icc a a le_rfl

private theorem isSide_punctured {a b e : ℝ} (h : e ∈ Icc a b) : IsSide (Icc a b ∩ {e}ᶜ) := by
  refine .diff isClosed_singleton (.icc a b (h.1.trans h.2)) ?_
  rw [inter_singleton_of_mem h]
  exact isSide_singleton e

private theorem Ioo_eq_diff (a b : ℝ) : Ioo a b = (Icc a b ∩ {b}ᶜ) ∩ {a}ᶜ := by
  ext x
  simp only [mem_Ioo, mem_inter_iff, mem_Icc, mem_compl_iff, mem_singleton_iff]
  constructor
  · exact fun h => ⟨⟨⟨h.1.le, h.2.le⟩, h.2.ne⟩, h.1.ne'⟩
  · exact fun h => ⟨lt_of_le_of_ne h.1.1.1 (Ne.symm h.2), lt_of_le_of_ne h.1.1.2 h.1.2⟩

private theorem isSide_Ioo {a b : ℝ} (h : a < b) : IsSide (Ioo a b) := by
  rw [Ioo_eq_diff]
  refine .diff isClosed_singleton (isSide_punctured ⟨h.le, le_rfl⟩) ?_
  rw [inter_singleton_of_mem (show a ∈ Icc a b ∩ {b}ᶜ from ⟨⟨le_rfl, h.le⟩, h.ne⟩)]
  exact isSide_singleton a

private theorem Icc_inter_eq {a b : Fin N → ℝ} {i : Fin N} {e : ℝ} (he : e ∈ Icc (a i) (b i)) :
    Icc a b ∩ {x : Coord N | x i ∈ ({e} : Set ℝ)} =
      Icc (Function.update a i e) (Function.update b i e) := by
  ext x
  simp only [mem_inter_iff, mem_Icc, mem_ofPred_eq, mem_singleton_iff, update_le_iff,
    le_update_iff]
  constructor
  · exact fun h => ⟨⟨h.2.ge, fun j _ => h.1.1 j⟩, ⟨h.2.le, fun j _ => h.1.2 j⟩⟩
  · refine fun h => ⟨⟨fun j => ?_, fun j => ?_⟩, le_antisymm h.2.1 h.1.1⟩
    · by_cases hj : j = i
      · subst hj
        exact he.1.trans h.1.1
      · exact h.1.2 j hj
    · by_cases hj : j = i
      · subst hj
        exact h.2.1.trans he.2
      · exact h.2.2 j hj

/-- Restriction from a closed box in `ℝ^N` to a nonempty closed box contained in it is bijective on
the cohomology with compact supports of the constant sheaf `ℚ`. -/
theorem hcOnMap_Icc_bijective (n : ℕ) {a b a' b' : Fin N → ℝ} (hab' : a' ≤ b')
    (hsub : Icc a' b' ⊆ Icc a b) (h : Compat (Y := Coord N) (Icc a b) (Icc a' b')) :
    Function.Bijective (hcOnMap n h) := by
  have hab : a ≤ b := (hsub ⟨le_rfl, hab'⟩).1.trans (hsub ⟨le_rfl, hab'⟩).2
  cases n with
  | zero =>
    refine ⟨fun α β hαβ => hcOnZeroValue_ext fun x hx => ?_,
      hcOnMap_zero_surjective h isClosed_Icc isCompact_Icc (convex_Icc _ _).isPreconnected hsub⟩
    have ha' : a' ∈ Icc a' b' := ⟨le_rfl, hab'⟩
    have hc : _root_.IsPreconnected (α := Coord N) (Icc a b) := (convex_Icc _ _).isPreconnected
    rw [hcOnZeroValue_eq hc α hx (hsub ha'), hcOnZeroValue_eq hc β hx (hsub ha'),
      ← hcOnZeroValue_map h α a' ha', ← hcOnZeroValue_map h β a' ha', hαβ]
  | succ n =>
    exact ⟨fun α β _ => (hcOn_Icc_eq_zero n a b hab α).trans (hcOn_Icc_eq_zero n a b hab β).symm,
      fun β => ⟨0, (map_zero _).trans (hcOn_Icc_eq_zero n a' b' hab' β).symm⟩⟩

/-- If a coordinate hyperplane `H` meets a closed box `K` in `ℝ^N`, then the constant sheaf `ℚ` on
`K \ H` extended by zero has no cohomology with compact supports. -/
theorem isHcTrivial_Icc_diff (a b : Fin N → ℝ) (hab : a ≤ b) (i : Fin N) {e : ℝ}
    (he : e ∈ Icc (a i) (b i)) :
    IsHcTrivial (Y := Coord N) (Icc a b ∩ {x : Coord N | x i ∈ ({e} : Set ℝ)}ᶜ) := by
  refine isHcTrivial_diff (isClosed_side i isClosed_singleton)
    (isClosed_Icc (α := Fin N → ℝ)).isLocallyClosed fun n => ?_
  have hle : Function.update a i e ≤ Function.update b i e :=
    update_le_update_iff.2 ⟨le_rfl, fun j _ => hab j⟩
  have key : ∀ C : Set (Coord N), C = Icc (Function.update a i e) (Function.update b i e) →
      C ⊆ Icc a b → ∀ h : Compat (Y := Coord N) (Icc a b) C,
        Function.Bijective (hcOnMap n h) := by
    rintro C rfl hC h
    exact hcOnMap_Icc_bijective n hle hC h
  exact key _ (Icc_inter_eq he) inter_subset_left _

/-- Let `A` be a product of subsets of the real line of the class `IsSide`, one of which is a
compact interval with a point removed. Then the constant sheaf `ℚ` on `A` extended by zero has no
cohomology with compact supports. -/
theorem isHcTrivial_sideBox (i₀ : Fin N) {a b e : ℝ} (he : e ∈ Icc a b) (J : Fin N → Set ℝ)
    (h₀ : J i₀ = Icc a b ∩ {e}ᶜ) (hJ : ∀ i, i ≠ i₀ → IsSide (J i)) :
    IsHcTrivial (sideBox J) := by
  classical
  have hmain : ∀ s : Finset (Fin N), ∀ J : Fin N → Set ℝ, J i₀ = Icc a b ∩ {e}ᶜ →
      (∀ i ∈ s, i ≠ i₀ → IsSide (J i)) →
      (∀ i ∉ s, i ≠ i₀ → ∃ a' b', a' ≤ b' ∧ J i = Icc a' b') → IsHcTrivial (sideBox J) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro J h₀ _ h
      choose! a' b' hab' hJ' using fun i => h i (Finset.notMem_empty i)
      let A := Function.update a' i₀ a
      let B := Function.update b' i₀ b
      have hAB : A ≤ B := update_le_update_iff.2 ⟨he.1.trans he.2, fun j hj => hab' j hj⟩
      have h₁ := isHcTrivial_Icc_diff A B hAB i₀ (e := e)
        (by simpa only [A, B, Function.update_self] using he)
      have h₂ : sideBox J = Icc A B ∩ {x : Coord N | x i₀ ∈ ({e} : Set ℝ)}ᶜ := by
        have h₃ : J = Function.update (fun i => Icc (A i) (B i)) i₀ (Icc a b ∩ {e}ᶜ) := by
          funext j
          by_cases hj : j = i₀
          · subst hj
            rw [Function.update_self, h₀]
          · rw [Function.update_of_ne hj, hJ' j hj]
            simp only [A, B, Function.update_of_ne hj]
        have h₄ : Function.update (fun i => Icc (A i) (B i)) i₀ (Icc a b) =
            fun i => Icc (A i) (B i) := by
          rw [Function.update_eq_self_iff]
          simp only [A, B, Function.update_self]
        rw [h₃, sideBox_update_inter, h₄, sideBox_Icc]
        rfl
      rw [h₂]
      exact h₁
    | insert i s his ih =>
      intro J h₀ hs hns
      by_cases hi : i = i₀
      · subst hi
        exact ih J h₀ (fun j hj hji => hs j (Finset.mem_insert_of_mem hj) hji)
          (fun j hj hji => hns j (by simp [hj, hji]) hji)
      · have hK : ∀ K : Set ℝ, IsSide K → IsHcTrivial (sideBox (Function.update J i K)) := by
          intro K hK
          induction hK with
          | icc a' b' hab' =>
            refine ih _ (by rw [Function.update_of_ne (Ne.symm hi), h₀]) (fun j hj hji => ?_)
              (fun j hj hji => ?_)
            · have hne : j ≠ i := fun h => his (h ▸ hj)
              rw [Function.update_of_ne hne]
              exact hs j (Finset.mem_insert_of_mem hj) hji
            · by_cases hne : j = i
              · subst hne
                exact ⟨a', b', hab', Function.update_self _ _ _⟩
              · rw [Function.update_of_ne hne]
                exact hns j (by simp [hj, hne]) hji
          | @diff K Z hZ hK hKZ ih₁ ih₂ =>
            rw [sideBox_update_inter]
            rw [sideBox_update_inter] at ih₂
            refine IsHcTrivial.diff (isClosed_side i hZ) (isLocallyClosed_sideBox fun j => ?_)
              ih₁ ih₂
            by_cases hj : j = i
            · subst hj
              rw [Function.update_self]
              exact hK.isLocallyClosed
            · rw [Function.update_of_ne hj]
              by_cases hj₀ : j = i₀
              · subst hj₀
                rw [h₀]
                exact (isSide_punctured he).isLocallyClosed
              · by_cases hjs : j ∈ s
                · exact (hs j (Finset.mem_insert_of_mem hjs) hj₀).isLocallyClosed
                · obtain ⟨a', b', _, h⟩ := hns j (by simp [hjs, hj]) hj₀
                  rw [h]
                  exact isClosed_Icc.isLocallyClosed
        have := hK (J i) (hs i (Finset.mem_insert_self i s) hi)
        rw [Function.update_eq_self] at this
        exact this
  exact hmain Finset.univ J h₀ (fun i _ => hJ i) fun i hi => absurd (Finset.mem_univ i) hi

/-! ### Open boxes -/

/-- Let `A` be a product of nonempty open intervals and points in `ℝ^N`. The cohomology with compact
supports of the constant sheaf `ℚ` on `A` extended by zero is one-dimensional in the degree given by
the number of open intervals, and zero in the other degrees. -/
theorem hcOn_openSides (a b : Fin N → ℝ) (hab : ∀ i, a i < b i) (s : Finset (Fin N)) :
    (∀ m, m ≠ s.card → Subsingleton
      (HcOn m (sideBox fun i => if i ∈ s then Ioo (a i) (b i) else {a i}))) ∧
    Nonempty (HcOn s.card (sideBox fun i => if i ∈ s then Ioo (a i) (b i) else {a i}) ≃ₗ[ℚ] ℚ) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h₁ : (sideBox fun i => if i ∈ (∅ : Finset (Fin N)) then Ioo (a i) (b i) else {a i}) =
        Icc a a := by
      rw [← sideBox_Icc]
      congr 1
      funext i
      simp
    rw [h₁]
    have ha : a ∈ Icc a a := ⟨le_rfl, le_rfl⟩
    refine ⟨fun m hm => ?_, ⟨?_⟩⟩
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
      exact subsingleton_of_forall_eq 0 fun α => hcOn_Icc_eq_zero k a a le_rfl α
    · refine LinearEquiv.ofBijective
        { toFun α := hcOnZeroValue α a
          map_add' α β := ?_
          map_smul' r α := ?_ } ⟨fun α β h => hcOnZeroValue_ext fun x hx => ?_, fun c => ?_⟩
      · exact hcOnZeroValue_add α β a
      · exact hcOnZeroValue_smul r α a
      · obtain rfl : x = a := le_antisymm hx.2 hx.1
        exact h
      · obtain ⟨α, hα⟩ := exists_hcOnZeroValue_eq (Y := Coord N) (C := Icc a a) isClosed_Icc
          isCompact_Icc c
        exact ⟨α, hα a ha⟩
  | insert i s his ih =>
    let J : Fin N → Set ℝ := fun i => if i ∈ s then Ioo (a i) (b i) else {a i}
    have hJ : ∀ j, IsSide (J j) := fun j => by
      by_cases hj : j ∈ s
      · simp only [J, ite_eq_left hj]
        exact isSide_Ioo (hab j)
      · simp only [J, ite_eq_right hj]
        exact isSide_singleton _
    let A := sideBox (Function.update J i (Icc (a i) (b i) ∩ {b i}ᶜ))
    have hb : b i ∈ Icc (a i) (b i) := ⟨(hab i).le, le_rfl⟩
    have hA : IsHcTrivial A := isHcTrivial_sideBox i hb _ (Function.update_self _ _ _)
      fun j hj => by rw [Function.update_of_ne hj]; exact hJ j
    have hZ : IsClosed {x : Coord N | x i ∈ ({a i} : Set ℝ)} := isClosed_side i isClosed_singleton
    have hAl : IsLocallyClosed A := isLocallyClosed_sideBox fun j => by
      by_cases hj : j = i
      · subst hj
        rw [Function.update_self]
        exact (isSide_punctured hb).isLocallyClosed
      · rw [Function.update_of_ne hj]
        exact (hJ j).isLocallyClosed
    have e₁ : A ∩ {x : Coord N | x i ∈ ({a i} : Set ℝ)} = sideBox J := by
      rw [← sideBox_update_inter, inter_singleton_of_mem
        (show a i ∈ Icc (a i) (b i) ∩ {b i}ᶜ from ⟨⟨le_rfl, (hab i).le⟩, (hab i).ne⟩)]
      congr 1
      rw [Function.update_eq_self_iff]
      simp only [J, ite_eq_right his]
    have e₂ : A ∩ {x : Coord N | x i ∈ ({a i} : Set ℝ)}ᶜ =
        sideBox fun j => if j ∈ insert i s then Ioo (a j) (b j) else {a j} := by
      change A ∩ {x : Coord N | x i ∈ ({a i}ᶜ : Set ℝ)} = _
      rw [← sideBox_update_inter, ← Ioo_eq_diff]
      congr 1
      funext j
      by_cases hj : j = i
      · subst hj
        rw [Function.update_self, ite_eq_left (Finset.mem_insert_self j s)]
      · rw [Function.update_of_ne hj]
        simp only [J, Finset.mem_insert, hj, false_or]
    rw [Finset.card_insert_of_notMem his, ← e₂]
    change (∀ m, m ≠ s.card → Subsingleton (HcOn m (sideBox J))) ∧
      Nonempty (HcOn s.card (sideBox J) ≃ₗ[ℚ] ℚ) at ih
    rw [← e₁] at ih
    refine ⟨fun m hm => ?_, ?_⟩
    · cases m with
      | zero => exact hA.zero_diff hZ hAl
      | succ m =>
        have := ih.1 m fun h => hm (by rw [h])
        exact (hA.bijective_δ hZ hAl m).2.subsingleton
    · obtain ⟨e⟩ := ih.2
      exact ⟨(LinearEquiv.ofBijective _ (hA.bijective_δ hZ hAl s.card)).symm.trans e⟩

/-- The open box in `ℝ^N` with corners `a` and `b`. -/
def openBox (a b : Fin N → ℝ) : Set (Coord N) := sideBox fun i => Ioo (a i) (b i)

/-- For a nonempty open box `U` in `ℝ^N`, the constant sheaf `ℚ` on `U` extended by zero has no
cohomology with compact supports in degrees other than `N`. -/
theorem hcOn_openBox_subsingleton {a b : Fin N → ℝ} (hab : ∀ i, a i < b i) {m : ℕ} (hm : m ≠ N) :
    Subsingleton (HcOn m (openBox a b)) := by
  have h := (hcOn_openSides a b hab Finset.univ).1 m (by simpa using hm)
  simpa [openBox] using h

/-- For a nonempty open box `U` in `ℝ^N`, the cohomology with compact supports in degree `N` of the
constant sheaf `ℚ` on `U` extended by zero is one-dimensional. -/
theorem hcOn_openBox_equiv {a b : Fin N → ℝ} (hab : ∀ i, a i < b i) :
    Nonempty (HcOn N (openBox a b) ≃ₗ[ℚ] ℚ) := by
  have h := (hcOn_openSides a b hab Finset.univ).2
  have h₁ : (sideBox fun i => if i ∈ Finset.univ then Ioo (a i) (b i) else {a i}) =
      openBox a b := by simp [openBox]
  have h₂ : (Finset.univ : Finset (Fin N)).card = N := by simp
  rw [h₁, h₂] at h
  exact h

/-- The open box in `ℝ^N` with corners `a` and `b` is open. -/
theorem isOpen_openBox (a b : Fin N → ℝ) : IsOpen (openBox a b) := by
  simp only [openBox, sideBox, ofPred_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (continuous_apply i)

/-- The open box in `ℝ^N` with corners `a` and `b` is contained in the closed box with the same
corners. -/
theorem openBox_subset_Icc (a b : Fin N → ℝ) : openBox a b ⊆ Icc a b :=
  fun _ hx => ⟨fun i => (hx i).1.le, fun i => (hx i).2.le⟩

/-- Let `K` be a subset of the real line of the class `IsSide` and `Z` a closed set such that
`K ∩ Z` is a compact interval with a point removed. Extension by zero from a product of subsets of
this class with `i`-th factor `K \ Z` to the product with `i`-th factor `K` is bijective on the
cohomology with compact supports of the constant sheaf `ℚ`. -/
theorem bijective_enlarge (n : ℕ) (i : Fin N) (J : Fin N → Set ℝ)
    (hJ : ∀ j, j ≠ i → IsSide (J j)) {K Z : Set ℝ} (hK : IsSide K) (hZ : IsClosed Z)
    {a b e : ℝ} (he : e ∈ Icc a b) (hKZ : K ∩ Z = Icc a b ∩ {e}ᶜ)
    (h : Compat (sideBox (Function.update J i (K ∩ Zᶜ))) (sideBox (Function.update J i K))) :
    Function.Bijective (hcOnMap n h) := by
  have hZ' := isClosed_side i hZ
  have hA : IsLocallyClosed (sideBox (Function.update J i K)) := isLocallyClosed_sideBox fun j => by
    by_cases hj : j = i
    · subst hj
      rw [Function.update_self]
      exact hK.isLocallyClosed
    · rw [Function.update_of_ne hj]
      exact (hJ j hj).isLocallyClosed
  have ht : IsHcTrivial (sideBox (Function.update J i K) ∩ {x : Coord N | x i ∈ Z}) := by
    rw [← sideBox_update_inter, hKZ]
    exact isHcTrivial_sideBox i he _ (Function.update_self _ _ _) fun j hj => by
      rw [Function.update_of_ne hj]
      exact hJ j hj
  have key : ∀ C : Set (Coord N),
      C = sideBox (Function.update J i K) ∩ {x : Coord N | x i ∈ Z}ᶜ →
        ∀ h : Compat C (sideBox (Function.update J i K)), Function.Bijective (hcOnMap n h) := by
    rintro C rfl h
    exact ht.bijective_extend hZ' hA n
  exact key _ (sideBox_update_inter J i K Zᶜ) h

private theorem isOpen_sideBox {J : Fin N → Set ℝ} (h : ∀ i, IsOpen (J i)) :
    IsOpen (sideBox J) := by
  simp only [sideBox, ofPred_forall]
  exact isOpen_iInter_of_finite fun i => (h i).preimage (continuous_apply i)

private theorem sideBox_mono {J J' : Fin N → Set ℝ} (h : ∀ i, J i ⊆ J' i) :
    sideBox J ⊆ sideBox J' :=
  fun _ hx i => h i (hx i)

/-- Extension by zero from a nonempty open box in `ℝ^N` to an open box containing it is bijective on
the cohomology with compact supports of the constant sheaves `ℚ` on the boxes extended by zero. -/
theorem bijective_openBox (n : ℕ) {a b a' b' : Fin N → ℝ} (hab : ∀ i, a i < b i)
    (ha : a' ≤ a) (hb : b ≤ b') (h : Compat (openBox a b) (openBox a' b')) :
    Function.Bijective (hcOnMap n h) := by
  classical
  let J : Finset (Fin N) → Fin N → Set ℝ := fun s i =>
    if i ∈ s then Ioo (a' i) (b' i) else Ioo (a i) (b i)
  have hJo : ∀ s i, IsOpen (J s i) := fun s i => by
    by_cases hi : i ∈ s
    · simp only [J, ite_eq_left hi]; exact isOpen_Ioo
    · simp only [J, ite_eq_right hi]; exact isOpen_Ioo
  have hJs : ∀ s i, IsSide (J s i) := fun s i => by
    by_cases hi : i ∈ s
    · simp only [J, ite_eq_left hi]
      exact isSide_Ioo ((ha i).trans_lt ((hab i).trans_le (hb i)))
    · simp only [J, ite_eq_right hi]; exact isSide_Ioo (hab i)
  have hJa : ∀ s i, Ioo (a i) (b i) ⊆ J s i := fun s i => by
    by_cases hi : i ∈ s
    · simp only [J, ite_eq_left hi]; exact Ioo_subset_Ioo (ha i) (hb i)
    · simp only [J, ite_eq_right hi]; exact Subset.rfl
  have hmain : ∀ s : Finset (Fin N), ∀ h : Compat (openBox a b) (sideBox (J s)),
      Function.Bijective (hcOnMap n h) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have h₀ : sideBox (J ∅) = openBox a b := by simp [J, openBox]
      rw [h₀]
      intro h
      have : ⇑(hcOnMap n h) = id := funext fun α => hcOnMap_id n h α
      rw [this]
      exact Function.bijective_id
    | insert i s his ih =>
      intro h
      let U₁ := sideBox (Function.update (J s) i (Ioo (a i) (b' i)))
      have e₀ : Function.update (J s) i (Ioo (a i) (b i)) = J s := by
        rw [Function.update_eq_self_iff]
        simp only [J, ite_eq_right his]
      have e₂ : Function.update (J s) i (Ioo (a' i) (b' i)) = J (insert i s) := by
        funext j
        by_cases hj : j = i
        · subst hj
          rw [Function.update_self]
          simp only [J, ite_eq_left (Finset.mem_insert_self j s)]
        · rw [Function.update_of_ne hj]
          simp only [J, Finset.mem_insert, hj, false_or]
      have hab' : a i < b' i := (hab i).trans_le (hb i)
      have ha'b' : a' i < b' i := (ha i).trans_lt hab'
      have s₁ : Ioo (a i) (b' i) ∩ (Ici (b i))ᶜ = Ioo (a i) (b i) := by
        ext x
        simp only [mem_inter_iff, mem_Ioo, mem_compl_iff, mem_Ici, not_le]
        exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.trans_le (hb i)⟩, h.2⟩⟩
      have t₁ : Ioo (a i) (b' i) ∩ Ici (b i) = Icc (b i) (b' i) ∩ {b' i}ᶜ := by
        ext x
        simp only [mem_inter_iff, mem_Ioo, mem_Ici, mem_Icc, mem_compl_iff, mem_singleton_iff]
        exact ⟨fun h => ⟨⟨h.2, h.1.2.le⟩, h.1.2.ne⟩, fun h =>
          ⟨⟨(hab i).trans_le h.1.1, lt_of_le_of_ne h.1.2 h.2⟩, h.1.1⟩⟩
      have s₂ : Ioo (a' i) (b' i) ∩ (Iic (a i))ᶜ = Ioo (a i) (b' i) := by
        ext x
        simp only [mem_inter_iff, mem_Ioo, mem_compl_iff, mem_Iic, not_le]
        exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨(ha i).trans_lt h.1, h.2⟩, h.1⟩⟩
      have t₂ : Ioo (a' i) (b' i) ∩ Iic (a i) = Icc (a' i) (a i) ∩ {a' i}ᶜ := by
        ext x
        simp only [mem_inter_iff, mem_Ioo, mem_Iic, mem_Icc, mem_compl_iff, mem_singleton_iff]
        exact ⟨fun h => ⟨⟨h.1.1.le, h.2⟩, h.1.1.ne'⟩, fun h =>
          ⟨⟨lt_of_le_of_ne h.1.1 (Ne.symm h.2), h.1.2.trans_lt hab'⟩, h.1.2⟩⟩
      have hU₁ : IsOpen U₁ := isOpen_sideBox fun j => by
        by_cases hj : j = i
        · subst hj; rw [Function.update_self]; exact isOpen_Ioo
        · rw [Function.update_of_ne hj]; exact hJo s j
      have hsub₁ : sideBox (J s) ⊆ U₁ := by
        rw [← e₀]
        refine sideBox_mono fun j => ?_
        by_cases hj : j = i
        · subst hj
          rw [Function.update_self, Function.update_self]
          exact Ioo_subset_Ioo le_rfl (hb j)
        · rw [Function.update_of_ne hj, Function.update_of_ne hj]
      have hsub₂ : U₁ ⊆ sideBox (J (insert i s)) := by
        rw [← e₂]
        refine sideBox_mono fun j => ?_
        by_cases hj : j = i
        · subst hj
          rw [Function.update_self, Function.update_self]
          exact Ioo_subset_Ioo (ha j) le_rfl
        · rw [Function.update_of_ne hj, Function.update_of_ne hj]
      have c₀ : Compat (openBox a b) (sideBox (J s)) :=
        Compat.of_subset_isOpen (isOpen_openBox a b) (sideBox_mono (hJa s))
      have c₁ : Compat (sideBox (J s)) U₁ :=
        Compat.of_subset_isOpen (isOpen_sideBox (hJo s)) hsub₁
      have c₂ : Compat U₁ (sideBox (J (insert i s))) := Compat.of_subset_isOpen hU₁ hsub₂
      have c₀₁ : Compat (openBox a b) U₁ :=
        Compat.of_subset_isOpen (isOpen_openBox a b) ((sideBox_mono (hJa s)).trans hsub₁)
      have b₁ : Function.Bijective (hcOnMap n c₁) := by
        have key : ∀ A : Set (Coord N), A = sideBox (Function.update (J s) i
            (Ioo (a i) (b' i) ∩ (Ici (b i))ᶜ)) → ∀ h : Compat A U₁,
              Function.Bijective (hcOnMap n h) := by
          rintro A rfl h
          exact bijective_enlarge n i (J s) (fun j _ => hJs s j) (isSide_Ioo hab') isClosed_Ici
            ⟨hb i, le_rfl⟩ t₁ h
        exact key _ (by rw [s₁, e₀]) c₁
      have b₂ : Function.Bijective (hcOnMap n c₂) := by
        have key : ∀ A B : Set (Coord N), A = sideBox (Function.update (J s) i
            (Ioo (a' i) (b' i) ∩ (Iic (a i))ᶜ)) →
              B = sideBox (Function.update (J s) i (Ioo (a' i) (b' i))) → ∀ h : Compat A B,
              Function.Bijective (hcOnMap n h) := by
          rintro A B rfl rfl h
          exact bijective_enlarge n i (J s) (fun j _ => hJs s j) (isSide_Ioo ha'b') isClosed_Iic
            ⟨le_rfl, ha i⟩ t₂ h
        exact key _ _ (by rw [s₂]) (by rw [e₂]) c₂
      refine hcOnMap_bijective_comp n c₀₁ c₂ h (fun x hx => ?_)
        (hcOnMap_bijective_comp n c₀ c₁ c₀₁ (fun x hx => ?_) (ih c₀) b₁) b₂
      · exact hsub₁ (sideBox_mono (hJa s) hx.1)
      · exact sideBox_mono (hJa s) hx.1
  have hu : sideBox (J Finset.univ) = openBox a' b' := by simp [J, openBox]
  have := hmain Finset.univ
  rw [hu] at this
  exact this h

private theorem exists_openBox_superset (a b : Fin N → ℝ) {Q : Set (Coord N)} (hQ : IsCompact Q) :
    ∃ a' b' : Fin N → ℝ, a' ≤ a ∧ b ≤ b' ∧ Q ⊆ openBox a' b' := by
  obtain ⟨R, hR⟩ := (IsCompact.isBounded (α := Fin N → ℝ) hQ).subset_closedBall 0
  refine ⟨fun i => min (a i) (-(R + 1)), fun i => max (b i) (R + 1), fun i => min_le_left _ _,
    fun i => le_max_left _ _, fun x hx i => ?_⟩
  have h₁ : ‖x i‖ ≤ ‖(x : Fin N → ℝ)‖ := norm_le_pi_norm (x : Fin N → ℝ) i
  have h₂ : ‖(x : Fin N → ℝ)‖ ≤ R := by simpa using hR hx
  have h₃ := abs_le.1 (h₁.trans h₂)
  exact ⟨(min_le_right _ _).trans_lt (by linarith [h₃.1]),
    lt_of_lt_of_le (by linarith [h₃.2]) (le_max_right _ _)⟩

/-- Extension by zero from a nonempty open box to `ℝ^N` is bijective on the cohomology with compact
supports of the constant sheaf `ℚ`. -/
theorem bijective_openBox_univ (n : ℕ) {a b : Fin N → ℝ} (hab : ∀ i, a i < b i)
    (h : Compat (openBox a b) univ) : Function.Bijective (hcOnMap n h) := by
  have hZ : ∀ a b : Fin N → ℝ, IsClosed (openBox a b)ᶜ := fun a b =>
    (isOpen_openBox a b).isClosed_compl
  have hA : IsLocallyClosed (univ : Set (Coord N)) := isClosed_univ.isLocallyClosed
  have e : ∀ a b : Fin N → ℝ, univ ∩ (openBox a b)ᶜᶜ = openBox a b := fun a b => by simp
  have hB : ∀ a' b' : Fin N → ℝ, a' ≤ a → b ≤ b' →
      ∀ h : Compat (univ ∩ (openBox a b)ᶜᶜ) (univ ∩ (openBox a' b')ᶜᶜ),
        Function.Bijective (hcOnMap n h) := by
    intro a' b' ha hb
    rw [e, e]
    exact bijective_openBox n hab ha hb
  have key : ∀ C : Set (Coord N), C = univ ∩ (openBox a b)ᶜᶜ → ∀ h : Compat C univ,
      Function.Bijective (hcOnMap n h) := by
    rintro C rfl h
    refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun y => ?_⟩
    · cases n with
      | zero => exact hcOnMap_zero_injective (hZ a b) hA (hx.trans (map_zero _).symm)
      | succ n =>
        obtain ⟨z, rfl⟩ := hcOn_exact₁ (hZ a b) hA n x hx
        obtain ⟨Q, hQ, hQc, hQz⟩ := exists_compact_forall_constOn n z
        obtain ⟨a', b', ha, hb, hsub⟩ := exists_openBox_superset a b hQ
        have hle : openBox a b ⊆ openBox a' b' := sideBox_mono fun i =>
          Ioo_subset_Ioo (ha i) (hb i)
        have c₁ : Compat (univ ∩ (openBox a b)ᶜᶜ) (univ ∩ (openBox a' b')ᶜᶜ) := by
          rw [e, e]
          exact Compat.of_subset_isOpen (isOpen_openBox a b) hle
        have c₃ : Compat (univ ∩ (openBox a b)ᶜ) (univ ∩ (openBox a' b')ᶜ) :=
          Compat.of_subset_isClosed (isClosed_univ.inter (hZ a' b'))
            (inter_subset_inter_right _ (compl_subset_compl.2 hle))
        have h₁ := hcOnδ_naturality n (hZ a b) (hZ a' b') hA (compl_subset_compl.2 hle) c₁ c₃ z
        have h₂ : hcOnMap n c₃ z = 0 := hQz _ (isClosed_univ.inter (hZ a' b'))
          (disjoint_left.2 fun x hx hxQ => hx.2 (hsub hxQ)) (constOnMap c₃)
        rw [h₂, map_zero] at h₁
        exact (hB a' b' ha hb c₁).1 (h₁.symm.trans (map_zero _).symm)
    · obtain ⟨Q, hQ, hQc, hQy⟩ := exists_compact_forall_constOn n y
      obtain ⟨a', b', ha, hb, hsub⟩ := exists_openBox_superset a b hQ
      have hle : openBox a b ⊆ openBox a' b' := sideBox_mono fun i =>
        Ioo_subset_Ioo (ha i) (hb i)
      have c₁ : Compat (univ ∩ (openBox a b)ᶜᶜ) (univ ∩ (openBox a' b')ᶜᶜ) := by
        rw [e, e]
        exact Compat.of_subset_isOpen (isOpen_openBox a b) hle
      obtain ⟨x, hx⟩ := hcOn_exact₂ (hZ a' b') hA n y (hQy _ (isClosed_univ.inter (hZ a' b'))
        (disjoint_left.2 fun x hx hxQ => hx.2 (hsub hxQ)) _)
      obtain ⟨w, rfl⟩ := (hB a' b' ha hb c₁).2 x
      exact ⟨w, (hcOnMap_comp n c₁ _ h (fun z hz => by rw [e] at hz ⊢; exact hle hz.1) w).symm.trans
        hx⟩
  exact key _ (e a b).symm h

/-- The rational cohomology with compact supports of `ℝ^N` in degree `N` is one-dimensional. -/
theorem hcOn_univ_equiv (N : ℕ) : Nonempty (HcOn (Y := Coord N) N univ ≃ₗ[ℚ] ℚ) := by
  have hab : ∀ i : Fin N, (0 : Fin N → ℝ) i < (1 : Fin N → ℝ) i := fun _ => zero_lt_one
  obtain ⟨e⟩ := hcOn_openBox_equiv hab
  have h : Compat (openBox (0 : Fin N → ℝ) 1) univ :=
    Compat.of_subset_isOpen (isOpen_openBox _ _) (subset_univ _)
  exact ⟨(LinearEquiv.ofBijective _ (bijective_openBox_univ N hab h)).symm.trans e⟩

end MathlibExt.AlgebraicGeometry.GeometricVerdierDuality
