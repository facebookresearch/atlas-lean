/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.AnalyticBoundedVanishing
public import MathlibExt.Algebra.Category.ModuleCat.Sheaf.FamilyCohomology

/-!
# Families of cohomology classes with values in an analytic line bundle

On a compact Hausdorff space of complex points, every family of cohomology classes with values in
the bounded sequences of sections of an analytic line bundle comes, after scaling by positive
constants, from one class with values in the bounded families of sections. A class with values in
bounded families all of whose components vanish is killed by such a scaling.
-/

public noncomputable section

universe w

namespace MathlibExt.AlgebraicGeometry.AnalyticBoundedFamilies

open CategoryTheory TopologicalSpace Opposite Filter Topology
open MathlibExt.AlgebraicGeometry.AnalyticRealization
open MathlibExt.AlgebraicGeometry.ComplexAnalytification
open MathlibExt.AlgebraicGeometry.AnalyticFunctionSheaf
open MathlibExt.Algebra.Category.ModuleCat.SectionRestriction
open MathlibExt.Algebra.Category.ModuleCat.OpenCohomology
open LocalFunctions

namespace Cocycle

variable {X : ComplexScheme} {d : ℕ} [AnalyticManifold X d] {J : Type} (C : Cocycle X d J)

section Scaling

variable {R : Type}

/-- Sections indexed by `R` that are bounded near every point by a weight from a directed set of
weights are, near a compact set, products of a weight and a bounded family. -/
theorem exists_scaled_section {U : Opens (space X)} (c : R → J → space X → ℂ)
    (hhol : ∀ r j, HolOn X d (U ∩ C.dom j) (c r j))
    (hglue : ∀ r i j p, p ∈ U → p ∈ C.dom i → p ∈ C.dom j → c r i p = C.g i j p * c r j p)
    (W : Set (R → ℝ)) (hne : W.Nonempty) (hpos : ∀ a ∈ W, ∀ r, 0 < a r)
    (hmax : ∀ a ∈ W, ∀ b ∈ W, ∃ e ∈ W, a ≤ e ∧ b ≤ e)
    (hloc : ∀ x ∈ U, ∃ (j : J) (V : Set (space X)), V ∈ 𝓝 x ∧ V ⊆ C.dom j ∧ ∃ a ∈ W,
      ∀ r, ∀ q ∈ V, ‖c r j q‖ ≤ a r) {K : Set (space X)} (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ (V : Opens (space X)) (_ : K ⊆ V) (_ : V ≤ U) (a : R → ℝ) (_ : a ∈ W)
      (T : (C.bounded R ⊤).val.obj (op V)), ∀ r j p, p ∈ V → p ∈ C.dom j →
        c r j p = a r * fam T (r, j) p := by
  classical
  -- A weight that works near `K`.
  obtain ⟨V, hKV, hVU, a, ha, hV⟩ : ∃ (V : Opens (space X)) (_ : K ⊆ V) (_ : V ≤ U) (a : R → ℝ)
      (_ : a ∈ W), ∀ j, LocBdd (V ∩ C.dom j) fun r q ↦ ((a r : ℂ))⁻¹ * c r j q := by
    have hmono {V : Opens (space X)} {a b : R → ℝ} (ha : a ∈ W) (hab : a ≤ b) {j : J}
        (h : LocBdd (V ∩ C.dom j) fun r q ↦ ((a r : ℂ))⁻¹ * c r j q) :
        LocBdd (V ∩ C.dom j) fun r q ↦ ((b r : ℂ))⁻¹ * c r j q := by
      rw [locBdd_iff] at h ⊢
      intro p hp
      obtain ⟨V', hV', B, hB⟩ := h p hp
      refine ⟨V', hV', B, fun r q hq ↦ le_trans ?_ (hB r q hq)⟩
      rw [norm_mul, norm_mul, norm_inv, norm_inv, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (hpos a ha r).le, Real.norm_of_nonneg ((hpos a ha r).le.trans (hab r))]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ (hpos a ha r) (hab r)) (norm_nonneg _)
    refine hK.induction_on (p := fun s ↦ ∃ (V : Opens (space X)) (_ : s ⊆ V) (_ : V ≤ U)
      (a : R → ℝ) (_ : a ∈ W), ∀ j, LocBdd (V ∩ C.dom j) fun r q ↦ ((a r : ℂ))⁻¹ * c r j q)
      ?_ ?_ ?_ ?_
    · obtain ⟨a, ha⟩ := hne
      exact ⟨⊥, Set.empty_subset _, bot_le, a, ha, fun j ↦ locBdd_iff.2 fun p hp ↦ hp.1.elim⟩
    · rintro s t hst ⟨V, htV, h⟩
      exact ⟨V, hst.trans htV, h⟩
    · rintro s t ⟨V₁, hV₁, hU₁, a, ha, h₁⟩ ⟨V₂, hV₂, hU₂, b, hb, h₂⟩
      obtain ⟨e, he, hae, hbe⟩ := hmax a ha b hb
      refine ⟨V₁ ⊔ V₂, Set.union_subset_union hV₁ hV₂, sup_le hU₁ hU₂, e, he, fun j ↦ ?_⟩
      have h₃ := locBdd_iff.1 (hmono ha hae (h₁ j))
      have h₄ := locBdd_iff.1 (hmono hb hbe (h₂ j))
      refine locBdd_iff.2 fun p hp ↦ ?_
      exact hp.1.elim (fun h ↦ h₃ p ⟨h, hp.2⟩) fun h ↦ h₄ p ⟨h, hp.2⟩
    · intro x hx
      obtain ⟨j₀, V, hV, hVj, a, ha, hb⟩ := hloc x (hKU hx)
      let V' : Opens (space X) := ⟨interior V ∩ U, isOpen_interior.inter U.2⟩
      refine ⟨V', mem_nhdsWithin_of_mem_nhds
        (V'.2.mem_nhds ⟨mem_interior_iff_mem_nhds.2 hV, hKU hx⟩), V', subset_rfl,
        fun p hp ↦ hp.2, a, ha, fun j ↦ locBdd_iff.2 fun p hp ↦ ?_⟩
      have hpj₀ : p ∈ C.dom j₀ := hVj (interior_subset hp.1.1)
      have h₁ : ContinuousAt (C.g j j₀) p := (C.hol j j₀).continuousOn.continuousAt
        (((C.dom j).2.inter (C.dom j₀).2).mem_nhds ⟨hp.2, hpj₀⟩)
      have h₂ : ∀ᶠ q in 𝓝 p, ‖C.g j j₀ q‖ < ‖C.g j j₀ p‖ + 1 :=
        h₁.norm.eventually_lt continuousAt_const (lt_add_one _)
      refine ⟨{q | ‖C.g j j₀ q‖ < ‖C.g j j₀ p‖ + 1} ∩ (V' ∩ C.dom j),
        inter_mem h₂ ((V'.2.inter (C.dom j).2).mem_nhds hp), ‖C.g j j₀ p‖ + 1, fun r q hq ↦ ?_⟩
      have hqj₀ : q ∈ C.dom j₀ := hVj (interior_subset hq.2.1.1)
      have hq₁ : ‖C.g j j₀ q‖ < ‖C.g j j₀ p‖ + 1 := hq.1
      have ha₀ := hpos a ha r
      rw [hglue r j j₀ q hq.2.1.2 hq.2.2 hqj₀, norm_mul, norm_mul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg ha₀.le, inv_mul_le_iff₀ ha₀, mul_comm (a r)]
      exact mul_le_mul hq₁.le (hb r q (interior_subset hq.2.1.1)) (norm_nonneg _) (by positivity)
  -- The bounded family.
  let c' (i : R × J) (p : space X) : ℂ :=
    if p ∈ V ∧ p ∈ C.dom i.2 then ((a i.1 : ℂ))⁻¹ * c i.1 i.2 p else 0
  have hc' (r : R) (j : J) (p : space X) (hp : p ∈ V) (hj : p ∈ C.dom j) :
      c' (r, j) p = ((a r : ℂ))⁻¹ * c r j p := ite_eq_left ⟨hp, hj⟩
  have h : C.IsBounded R ⊤ V c' :=
    { support := fun i p hp ↦ ite_eq_right fun h ↦ hp h.1
      support_dom := fun s i p hp ↦ ite_eq_right fun h ↦ hp h.2
      holOn := fun r j ↦ ((holOn_const _ _).mul ((hhol r j).mono
        (Set.inter_subset_inter_left _ hVU))).congr fun p hp ↦ hc' r j p hp.1 hp.2
      locBdd := fun j ↦ by
        rw [locBdd_iff]
        intro p hp
        obtain ⟨V', hV', B, hB⟩ := locBdd_iff.1 (hV j) p hp
        refine ⟨V' ∩ (V ∩ C.dom j), inter_mem hV' ((V.2.inter (C.dom j).2).mem_nhds hp), B,
          fun r q hq ↦ ?_⟩
        rw [hc' r j q hq.2.1 hq.2.2]
        exact hB r q hq.1
      glue := fun r i j p hp hi hj ↦ by
        rw [hc' r i p hp hi, hc' r j p hp hj, hglue r i j p (hVU hp) hi hj]
        ring
      mem := fun _ _ _ _ ↦ trivial }
  refine ⟨V, hKV, hVU, a, ha, ofBounded h, fun r j p hp hj ↦ ?_⟩
  rw [fam_ofBounded, hc' r j p hp hj, mul_inv_cancel_left₀]
  exact_mod_cast (hpos a ha r).ne'

end Scaling

section Diagonal

variable {S S' : Type} {Q : Submodule ℂ (S → ℂ)} {Q' : Submodule ℂ (S' → ℂ)}

open scoped Classical in
/-- The matrix that sends a family indexed by `S` to the multiples by `r` of its terms at the
indices given by a map `S' → S`. -/
def pick (e : S' → S) (r : S' → ℂ) (s' : S') : L1 S := lp.single 1 (e s') (r s')

theorem pair_pick (e : S' → S) (r : S' → ℂ) (x : S → ℂ) (s' : S') :
    pair x (pick e r s') = r s' * x (e s') := by
  classical
  rw [pick]
  convert pair_single x (e s') (r s')

theorem norm_pick (e : S' → S) (r : S' → ℂ) (s' : S') : ‖pick e r s'‖ = ‖r s'‖ := by
  classical
  rw [pick]
  exact lp.norm_single (by simp) _ _

theorem pick_self (e : S' → S) (r : S' → ℂ) (s' : S') : pick e r s' (e s') = r s' := by
  classical
  rw [pick]
  exact lp.single_apply_self _ _ _

theorem pick_of_ne (e : S' → S) (r : S' → ℂ) (s' : S') {s : S} (hs : s ≠ e s') :
    pick e r s' s = 0 := by
  classical
  rw [pick]
  exact lp.single_apply_ne _ _ _ hs

/-- The morphism that sends a bounded family to the multiples by bounded constants of its terms at
the indices given by a map `S' → S`. -/
def reindex (e : S' → S) (r : S' → ℂ) (hr : ∃ B : ℝ, ∀ s', ‖r s'‖ ≤ B)
    (hQ : ∀ x ∈ Q, (∃ B : ℝ, ∀ s, ‖x s‖ ≤ B) → (fun s' ↦ r s' * x (e s')) ∈ Q') :
    C.bounded S Q ⟶ C.bounded S' Q' :=
  C.act (pick e r) (by simpa only [norm_pick] using hr) (by simpa only [pair_pick] using hQ)

theorem reindex_def (e : S' → S) (r : S' → ℂ) (hr hQ hr' hQ') :
    C.reindex (Q := Q) (Q' := Q') e r hr hQ = C.act (pick e r) hr' hQ' := by
  rw [reindex]

theorem fam_reindex (e : S' → S) (r : S' → ℂ) (hr hQ) {U : Opens (space X)}
    (t : (C.bounded S Q).val.obj (op U)) (s' : S') (j : J) (p : space X) :
    fam ((C.reindex (Q := Q) (Q' := Q') e r hr hQ).val.app (op U) t) (s', j) p =
      r s' * fam t (e s', j) p := by
  rw [reindex, fam_act, pair_pick]

end Diagonal

section System

variable {R ι : Type} [Preorder ι] (a : ι → R → ℝ) (ha : ∀ i r, 0 < a i r) (hmono : Monotone a)

/-- Division of the terms of a bounded family by the quotients of two weights. -/
private def weightChange {i j : ι} (h : i ≤ j) : C.bounded R ⊤ ⟶ C.bounded R ⊤ :=
  C.reindex id (fun r ↦ ((a i r / a j r : ℝ) : ℂ))
    ⟨1, fun r ↦ by
      rw [Complex.norm_real, Real.norm_of_nonneg (div_pos (ha i r) (ha j r)).le,
        div_le_one (ha j r)]
      exact hmono h r⟩ fun _ _ _ ↦ trivial

private theorem fam_weightChange {i j : ι} (h : i ≤ j) {U : Opens (space X)}
    (t : (C.bounded R ⊤).val.obj (op U)) (r : R) (l : J) (p : space X) :
    fam ((C.weightChange a ha hmono h).val.app (op U) t) (r, l) p =
      ((a i r / a j r : ℝ) : ℂ) * fam t (r, l) p :=
  C.fam_reindex id _ _ _ t r l p

/-- For a directed set of weights, the directed system of modules whose union consists of the
families that are bounded by a multiple of a weight. -/
private def weightSystem : ι ⥤ AnalyticModules X d where
  obj _ := C.bounded R ⊤
  map h := C.weightChange a ha hmono h.le
  map_id i := C.hom_ext_fam _ _ fun U t k p hp ↦ by
    obtain ⟨s, l⟩ := k
    rw [fam_weightChange, div_self (ha i s).ne', Complex.ofReal_one, one_mul]
    rfl
  map_comp {i j k} h h' := C.hom_ext_fam _ _ fun U t l p hp ↦ by
    obtain ⟨s, l⟩ := l
    change _ = fam ((C.weightChange a ha hmono h'.le).val.app (op U)
      ((C.weightChange a ha hmono h.le).val.app (op U) t)) (s, l) p
    rw [fam_weightChange, fam_weightChange, fam_weightChange, ← mul_assoc, ← Complex.ofReal_mul]
    congr 2
    have h₁ := (ha j s).ne'
    have h₂ := (ha k s).ne'
    field_simp

end System

section Families

variable [T2Space (space X)] [HasExt.{w} (AnalyticModules X d)] (T : Type)

/-- The families of natural numbers indexed by `T`, ordered termwise. -/
private structure FamilyWeight where
  val : T → ℕ

private instance instPreorderFamilyWeight : Preorder (FamilyWeight T) :=
  Preorder.lift FamilyWeight.val

private instance instNonemptyFamilyWeight : Nonempty (FamilyWeight T) := ⟨⟨fun _ ↦ 0⟩⟩

private instance instIsDirectedFamilyWeight : IsDirected (FamilyWeight T) (· ≤ ·) :=
  ⟨fun i j ↦ ⟨⟨i.val ⊔ j.val⟩, (le_sup_left : i.val ≤ i.val ⊔ j.val),
    (le_sup_right : j.val ≤ i.val ⊔ j.val)⟩⟩

variable {T}

/-- The weight on `T × ℕ` attached to a family of natural numbers. -/
private def weight (i : FamilyWeight T) (r : T × ℕ) : ℝ := i.val r.1 + 1

private theorem weight_pos (i : FamilyWeight T) (r : T × ℕ) : 0 < weight i r := by
  unfold weight
  positivity

private theorem monotone_weight : Monotone (weight (T := T)) := fun i j h r ↦ by
  unfold weight
  exact_mod_cast Nat.add_le_add_right (h r.1) 1

variable (T) in
/-- The directed system of modules whose union consists of the families indexed by `T` of bounded
sequences of sections. -/
private abbrev familySystem : FamilyWeight T ⥤ AnalyticModules X d :=
  C.weightSystem weight weight_pos monotone_weight

/-- The component at `t` of the family that a member of the system describes. -/
private def comp (i : FamilyWeight T) (t : T) : (C.familySystem T).obj i ⟶ C.bounded ℕ ⊤ :=
  C.reindex (Q := ⊤) (Q' := ⊤) (fun n ↦ (t, n)) (fun _ ↦ ((i.val t + 1 : ℝ) : ℂ))
    ⟨_, fun _ ↦ le_rfl⟩ fun _ _ _ ↦ trivial

omit [T2Space (space X)] [HasExt.{w} (AnalyticModules X d)] in
private theorem fam_comp (i : FamilyWeight T) (t : T) {U : Opens (space X)}
    (f : (C.bounded (T × ℕ) ⊤).val.obj (op U)) (n : ℕ) (l : J) (p : space X) :
    fam ((C.comp i t).val.app (op U) f) (n, l) p =
      (weight i (t, n) : ℂ) * fam f ((t, n), l) p :=
  C.fam_reindex (fun n ↦ (t, n)) _ _ _ f n l p

omit [T2Space (space X)] [HasExt.{w} (AnalyticModules X d)] in
private theorem map_comp_comp {i j : FamilyWeight T} (h : i ≤ j) (t : T) :
    (C.familySystem T).map (homOfLE h) ≫ C.comp j t = C.comp i t :=
  C.hom_ext_fam _ _ fun U f l p hp ↦ by
    obtain ⟨n, l⟩ := l
    let f' : (C.bounded (T × ℕ) ⊤).val.obj (op U) := f
    refine (C.fam_comp j t ((C.weightChange _ weight_pos monotone_weight h).val.app (op U) f')
      n l p).trans ?_
    refine Eq.trans ?_ (C.fam_comp i t f' n l p).symm
    rw [fam_weightChange, ← mul_assoc, ← Complex.ofReal_mul]
    congr 2
    have h₁ := (weight_pos j (t, n)).ne'
    field_simp

/-- Every family of cohomology classes with values in bounded sequences of sections comes, up to
positive constants, from a class with values in bounded families of sections. A class with values
in bounded families whose components vanish vanishes after multiplication by positive constants. -/
private theorem families_aux [CompactSpace (space X)] (hC : ∀ x, ∃ j, x ∈ C.dom j) (q : ℕ) :
    (∀ (U : Opens (space X)) (_ : Set.univ ⊆ (U : Set (space X)))
      (ξ : T → Coh U (C.bounded ℕ ⊤) q), ∃ (V : Opens (space X))
        (_ : Set.univ ⊆ (V : Set (space X))) (h : V ≤ U) (i : FamilyWeight T)
        (Ξ : Coh V ((C.familySystem T).obj i) q),
          ∀ t, mapCoh (C.comp i t) Ξ = restrict h (ξ t)) ∧
    ∀ (U : Opens (space X)) (_ : Set.univ ⊆ (U : Set (space X))) (i : FamilyWeight T)
      (Ξ : Coh U ((C.familySystem T).obj i) q), (∀ t, mapCoh (C.comp i t) Ξ = 0) →
        ∃ (j : FamilyWeight T) (h : i ≤ j),
          VanishesNear Set.univ (mapCoh ((C.familySystem T).map (homOfLE h)) Ξ) := by
  have : LocallyCompactSpace (space X) := ChartedSpace.locallyCompactSpace (CoordinateSpace d) _
  refine family_cohomology (P := C.familySystem T) (M := fun _ : T ↦ C.bounded ℕ ⊤) (pr := C.comp)
    C.map_comp_comp (fun x U q hx ↦ ?_) (fun K hK U hKU t ↦ ?_) (fun U i f hf ↦ ?_) q Set.univ
    isCompact_univ
  · obtain ⟨j, hj⟩ := hC x
    obtain ⟨L, hL, hL', hLU, h⟩ := C.exists_acyclic_neighbourhood hj hx
    exact ⟨L, hL, hL', hLU, fun _ ↦ h ℕ q⟩
  · have hb (τ : T) := C.isBounded_fam (t τ)
    obtain ⟨V, hKV, hVU, a, ⟨i, rfl⟩, f, hf⟩ := C.exists_scaled_section (R := T × ℕ)
      (fun r j ↦ fam (t r.1) (r.2, j)) (fun r j ↦ (hb r.1).holOn r.2 j)
      (fun r i j p hp hi hj ↦ (hb r.1).glue r.2 i j p hp hi hj)
      (Set.range weight) ⟨_, ⟨⟨fun _ ↦ 0⟩, rfl⟩⟩
      (by rintro _ ⟨i, rfl⟩ r; exact weight_pos i r)
      (by
        rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
        obtain ⟨k, hi, hj⟩ := exists_ge_ge i j
        exact ⟨_, ⟨k, rfl⟩, monotone_weight hi, monotone_weight hj⟩)
      (fun x hx ↦ by
        obtain ⟨j, hj⟩ := hC x
        obtain ⟨L, hL, hxL, hLU⟩ := exists_compact_subset (U.2.inter (C.dom j).2) ⟨hx, hj⟩
        choose V B hV hB hVB using fun τ ↦ ((hb τ).locBdd j).exists_bound hL hLU
        refine ⟨j, L, mem_interior_iff_mem_nhds.1 hxL, fun p hp ↦ (hLU hp).2, _,
          ⟨⟨fun τ ↦ ⌈B τ⌉₊⟩, rfl⟩, fun r p hp ↦ ?_⟩
        exact (hVB r.1 r.2 p (hV r.1 hp)).trans ((Nat.le_ceil _).trans (lt_add_one _).le)) hK hKU
    refine ⟨V, hKV, hVU, i, f, fun τ ↦ fam_injective (funext fun ⟨n, l⟩ ↦ funext fun p ↦ ?_)⟩
    refine (C.fam_comp i τ f n l p).trans ?_
    rw [fam_res]
    by_cases hp : p ∈ V
    · rw [cut_of_mem _ _ hp]
      by_cases hl : p ∈ C.dom l
      · exact (hf (τ, n) l p hp hl).symm
      · rw [(C.isBounded_fam f).support_dom _ _ _ hl, (hb τ).support_dom _ _ _ hl, mul_zero]
    · rw [cut_of_notMem _ _ hp, (C.isBounded_fam f).support _ _ hp, mul_zero]
  · let f' : (C.bounded (T × ℕ) ⊤).val.obj (op U) := f
    change f' = 0
    refine fam_injective (funext fun ⟨⟨τ, n⟩, l⟩ ↦ funext fun p ↦ ?_)
    have h₁ : fam ((C.comp i τ).val.app (op U) f') (n, l) p = 0 :=
      (congrArg (fun s ↦ fam s (n, l) p) (hf τ)).trans (congrFun (congrFun fam_zero (n, l)) p)
    have h₃ : (weight i (τ, n) : ℂ) * fam f' ((τ, n), l) p = 0 :=
      (C.fam_comp i τ f' n l p).symm.trans h₁
    refine ((mul_eq_zero.1 h₃).resolve_left ?_).trans (congrFun (congrFun fam_zero _) p).symm
    exact_mod_cast (weight_pos i (τ, n)).ne'

variable [CompactSpace (space X)] (hC : ∀ x, ∃ j, x ∈ C.dom j) {q : ℕ}

omit [T2Space (space X)] [CompactSpace (space X)] in
private theorem restrict_self {M : AnalyticModules X d} {U : Opens (space X)} (h : U ≤ U)
    (ξ : Coh U M q) : restrict h ξ = ξ := by
  have h₁ : MathlibExt.Algebra.Category.ModuleCat.FlasqueModules.freeOpenMap
      (holomorphicRingSheaf X d) (homOfLE h) = 𝟙 _ := by
    rw [show homOfLE h = 𝟙 U from rfl,
      MathlibExt.Algebra.Category.ModuleCat.FlasqueModules.freeOpenMap_id]
  rw [restrict_def, h₁, Abelian.Ext.mk₀_id_comp]

include hC in
/-- Every family of global cohomology classes with values in bounded sequences of sections is
described by one class with values in bounded families, up to positive constants. -/
theorem exists_family_class (ξ : T → Coh ⊤ (C.bounded ℕ ⊤) q) :
    ∃ (r : T → ℝ) (_ : ∀ t, 0 < r t) (Ξ : Coh ⊤ (C.bounded (T × ℕ) ⊤) q),
      ∀ t, mapCoh (C.reindex (Q' := ⊤) (fun n ↦ (t, n)) (fun _ ↦ (r t : ℂ)) ⟨_, fun _ ↦ le_rfl⟩
        fun _ _ _ ↦ trivial) Ξ = ξ t := by
  obtain ⟨V, hV, h, i, Ξ, hΞ⟩ := (C.families_aux (T := T) hC q).1 ⊤ (Set.subset_univ _) ξ
  obtain rfl : V = ⊤ := top_le_iff.1 hV
  exact ⟨fun t ↦ i.val t + 1, fun t ↦ weight_pos i (t, 0), Ξ, fun t ↦
    (hΞ t).trans (restrict_self _ _)⟩

include hC in
/-- A global class with values in bounded families indexed by `T × ℕ` whose components at all
elements of `T` vanish is killed by multiplication by positive constants. -/
theorem exists_scaling_eq_zero (Ξ : Coh ⊤ (C.bounded (T × ℕ) ⊤) q)
    (h : ∀ t, mapCoh (C.reindex (Q' := ⊤) (fun n ↦ (t, n)) (fun _ ↦ 1) ⟨_, fun _ ↦ le_rfl⟩
      fun _ _ _ ↦ trivial) Ξ = 0) :
    ∃ (r : T → ℝ) (hr : ∀ t, 0 < r t ∧ r t ≤ 1),
      mapCoh (C.reindex (Q' := ⊤) id (fun s ↦ (r s.1 : ℂ))
        ⟨1, fun s ↦ by
          rw [Complex.norm_real, Real.norm_of_nonneg (hr s.1).1.le]
          exact (hr s.1).2⟩ fun _ _ _ ↦ trivial) Ξ = 0 := by
  let i : FamilyWeight T := ⟨fun _ ↦ 0⟩
  obtain ⟨j, hij, hj⟩ := (C.families_aux (T := T) hC q).2 ⊤ (Set.subset_univ _) i Ξ fun t ↦ by
    refine Eq.trans (congrArg (fun φ ↦ mapCoh φ Ξ) ?_) (h t)
    refine C.hom_ext_fam _ _ fun U f l p hp ↦ ?_
    obtain ⟨n, l⟩ := l
    refine (C.fam_comp i t f n l p).trans (Eq.trans ?_ (C.fam_reindex _ _ _ _ f n l p).symm)
    simp [weight, i]
  obtain ⟨V, hV, hV', hz⟩ := vanishesNear_iff.1 hj
  obtain rfl : V = ⊤ := top_le_iff.1 hV
  rw [restrict_self] at hz
  refine ⟨fun t ↦ (j.val t + 1 : ℝ)⁻¹, fun t ↦ ⟨by positivity, inv_le_one_of_one_le₀ (by
    have : (0 : ℝ) ≤ j.val t := Nat.cast_nonneg _
    linarith)⟩, Eq.trans (congrArg (fun φ ↦ mapCoh φ Ξ) ?_) hz⟩
  refine C.hom_ext_fam _ _ fun U f l p hp ↦ ?_
  obtain ⟨⟨t, n⟩, l⟩ := l
  refine (C.fam_reindex _ _ _ _ f (t, n) l p).trans (Eq.trans ?_
    (C.fam_weightChange _ weight_pos monotone_weight hij f (t, n) l p).symm)
  simp [weight, i]

end Families

section Limit

variable (φ : Ultrafilter ℕ)

/-- The sequences of complex numbers that tend to zero along an ultrafilter. -/
def nullSequences : Submodule ℂ (ℕ → ℂ) where
  carrier := {x | Tendsto x φ (𝓝 0)}
  add_mem' {x y} hx hy := by
    have h := Tendsto.add hx hy
    rw [add_zero] at h
    exact h
  zero_mem' := tendsto_const_nhds
  smul_mem' r x hx := by
    have h := Tendsto.const_mul r hx
    rw [mul_zero] at h
    exact h

theorem mem_nullSequences {x : ℕ → ℂ} : x ∈ nullSequences φ ↔ Tendsto x φ (𝓝 0) := by
  exact Iff.rfl

private theorem tendsto_limUnder {x : ℕ → ℂ} (hx : ∃ B : ℝ, ∀ n, ‖x n‖ ≤ B) :
    Tendsto x φ (𝓝 (limUnder (φ : Filter ℕ) x)) := by
  obtain ⟨B, hB⟩ := hx
  obtain ⟨r, -, hr⟩ := (isCompact_closedBall (0 : ℂ) B).ultrafilter_le_nhds (φ.map x) (by
    refine le_principal_iff.2 (Filter.mem_map.2 (Filter.univ_mem' fun n ↦ ?_))
    exact mem_closedBall_zero_iff.2 (hB n))
  have h : Tendsto x φ (𝓝 r) := hr
  rwa [h.limUnder_eq]

variable {φ} in
private theorem limUnder_add {x y : ℕ → ℂ} (hx : ∃ B : ℝ, ∀ n, ‖x n‖ ≤ B)
    (hy : ∃ B : ℝ, ∀ n, ‖y n‖ ≤ B) : limUnder (φ : Filter ℕ) (fun n ↦ x n + y n) =
      limUnder (φ : Filter ℕ) x + limUnder (φ : Filter ℕ) y :=
  ((tendsto_limUnder φ hx).add (tendsto_limUnder φ hy)).limUnder_eq

variable {φ} in
private theorem limUnder_mul {x : ℕ → ℂ} (hx : ∃ B : ℝ, ∀ n, ‖x n‖ ≤ B) (r : ℂ) :
    limUnder (φ : Filter ℕ) (fun n ↦ r * x n) = r * limUnder (φ : Filter ℕ) x :=
  ((tendsto_limUnder φ hx).const_mul r).limUnder_eq

variable {φ} in
private theorem limUnder_zero {x : ℕ → ℂ} (hx : ∀ n, x n = 0) : limUnder (φ : Filter ℕ) x = 0 := by
  have h : Tendsto x φ (𝓝 0) := by
    rw [show x = fun _ ↦ 0 from funext hx]
    exact tendsto_const_nhds
  exact h.limUnder_eq

/-- The limits along an ultrafilter of a bounded sequence of sections form a section. -/
private theorem isBounded_limit {U : Opens (space X)} {c : ℕ × J → space X → ℂ}
    (h : C.IsBounded ℕ ⊤ U c) : C.IsBounded Unit ⊤ U
      fun i p ↦ limUnder (φ : Filter ℕ) fun n ↦ c (n, i.2) p where
  support i p hp := limUnder_zero fun n ↦ h.support _ p hp
  support_dom s j p hp := limUnder_zero fun n ↦ h.support_dom n j p hp
  holOn s j := by
    have hN : IsOpen (U ∩ C.dom j : Set (space X)) := U.2.inter (C.dom j).2
    obtain ⟨f, hf⟩ := exists_tendstoLocallyUniformlyOn φ hN (fun n ↦ h.holOn n j) (h.locBdd j)
    refine (holOn_of_tendstoLocallyUniformlyOn hN (Eventually.of_forall fun n ↦ h.holOn n j)
      hf).congr fun p hp ↦ ?_
    exact (hf.tendsto_at hp).limUnder_eq
  locBdd j := by
    rw [locBdd_iff]
    intro p hp
    obtain ⟨V, hV, B, hB⟩ := locBdd_iff.1 (h.locBdd j) p hp
    refine ⟨V, hV, B, fun _ q hq ↦ ?_⟩
    exact le_of_tendsto (tendsto_limUnder φ ⟨B, fun n ↦ hB n q hq⟩).norm
      (Eventually.of_forall fun n ↦ hB n q hq)
  glue s i j p hp hi hj := by
    rw [← limUnder_mul (C.bounded_at h hp j)]
    congr 1
    exact funext fun n ↦ h.glue n i j p hp hi hj
  mem _ _ _ _ := trivial

/-- The limit of a bounded sequence of sections along an ultrafilter. -/
def limit : C.bounded ℕ ⊤ ⟶ C.bounded Unit ⊤ :=
  C.homMk (fun x i ↦ limUnder (φ : Filter ℕ) fun n ↦ x (n, i.2))
    (funext fun _ ↦ limUnder_zero fun _ ↦ rfl)
    (fun _ _ _ h h' _ hp ↦ funext fun i ↦
      limUnder_add (C.bounded_at h hp i.2) (C.bounded_at h' hp i.2))
    (fun _ _ h _ hp r ↦ funext fun i ↦ limUnder_mul (C.bounded_at h hp i.2) r)
    fun _ _ h ↦ C.isBounded_limit φ h

/-- The differences of the terms of a bounded sequence of sections and of its limit form a sequence
that tends to zero. -/
private theorem isBounded_nullPart {U : Opens (space X)} {c : ℕ × J → space X → ℂ}
    (h : C.IsBounded ℕ ⊤ U c) : C.IsBounded ℕ (nullSequences φ) U
      fun i p ↦ c i p - limUnder (φ : Filter ℕ) fun n ↦ c (n, i.2) p := by
  have h' := C.isBounded_limit φ h
  exact
    { support := fun i p hp ↦ by
        rw [h.support i p hp, limUnder_zero fun n ↦ h.support _ p hp, sub_zero]
      support_dom := fun n j p hp ↦ by
        rw [h.support_dom n j p hp, limUnder_zero fun n ↦ h.support_dom n j p hp, sub_zero]
      holOn := fun n j ↦ (h.holOn n j).sub (h'.holOn () j)
      locBdd := fun j ↦ by
        have h₁ := locBdd_iff.1 (h.locBdd j)
        have h₂ := locBdd_iff.1 (h'.locBdd j)
        rw [locBdd_iff]
        intro p hp
        obtain ⟨V, hV, B, hB⟩ := h₁ p hp
        obtain ⟨V', hV', B', hB'⟩ := h₂ p hp
        exact ⟨V ∩ V', inter_mem hV hV', B + B', fun n q hq ↦
          (norm_sub_le _ _).trans (add_le_add (hB n q hq.1) (hB' () q hq.2))⟩
      glue := fun n i j p hp hi hj ↦ by
        have h₁ := h'.glue () i j p hp hi hj
        rw [h.glue n i j p hp hi hj, h₁, mul_sub]
      mem := fun j p hp hj ↦ by
        have h₁ := (tendsto_limUnder φ (C.bounded_at h hp j)).sub_const
          (limUnder (φ : Filter ℕ) fun n ↦ c (n, j) p)
        rw [sub_self] at h₁
        exact h₁ }

/-- The difference of a bounded sequence of sections and of its limit along an ultrafilter. -/
private def nullPart : C.bounded ℕ ⊤ ⟶ C.bounded ℕ (nullSequences φ) :=
  C.homMk (fun x i ↦ x i - limUnder (φ : Filter ℕ) fun n ↦ x (n, i.2))
    (funext fun i ↦ by
      change (0 : ℂ) - limUnder (φ : Filter ℕ) (fun _ ↦ (0 : ℂ)) = 0
      rw [limUnder_zero fun _ ↦ rfl, sub_zero])
    (fun U c c' h h' p hp ↦ funext fun i ↦ by
      rw [limUnder_add (C.bounded_at h hp i.2) (C.bounded_at h' hp i.2)]
      exact add_sub_add_comm _ _ _ _)
    (fun U c h p hp r ↦ funext fun i ↦ by
      rw [limUnder_mul (C.bounded_at h hp i.2) r]
      exact (mul_sub _ _ _).symm)
    fun U c h ↦ C.isBounded_nullPart φ h

/-- The inclusion of the sequences of sections that tend to zero in the bounded sequences. -/
private def nullIncl : C.bounded ℕ (nullSequences φ) ⟶ C.bounded ℕ ⊤ :=
  C.reindex id (fun _ ↦ 1) ⟨_, fun _ ↦ le_rfl⟩ fun _ _ _ ↦ trivial

/-- The constant sequences of sections. -/
def const : C.bounded Unit ⊤ ⟶ C.bounded ℕ ⊤ :=
  C.reindex (fun _ ↦ ()) (fun _ ↦ 1) ⟨_, fun _ ↦ le_rfl⟩ fun _ _ _ ↦ trivial

theorem fam_const {U : Opens (space X)} (t : (C.bounded Unit ⊤).val.obj (op U)) (n : ℕ) (j : J)
    (p : space X) : fam (C.const.val.app (op U) t) (n, j) p = fam t ((), j) p :=
  (C.fam_reindex _ _ _ _ t n j p).trans (one_mul _)

private theorem nullIncl_nullPart : C.nullIncl φ ≫ C.nullPart φ = 𝟙 _ :=
  C.hom_ext_fam _ _ fun U t i p hp ↦ by
    obtain ⟨n, j⟩ := i
    have h₁ (n : ℕ) : fam ((C.nullIncl φ).val.app (op U) t) (n, j) p = fam t (n, j) p :=
      (C.fam_reindex _ _ _ _ t n j p).trans (one_mul _)
    refine (C.fam_homMk _ _ _ _ _ ((C.nullIncl φ).val.app (op U) t) (n, j) p).trans ?_
    simp only [h₁]
    have h₂ : limUnder (φ : Filter ℕ) (fun n ↦ fam t (n, j) p) = 0 := by
      by_cases hj : p ∈ C.dom j
      · exact ((mem_nullSequences φ).1 ((C.isBounded_fam t).mem j p hp hj)).limUnder_eq
      · exact limUnder_zero fun n ↦ (C.isBounded_fam t).support_dom n j p hj
    rw [h₂, sub_zero]
    rfl

private theorem limit_const_add_nullPart_nullIncl :
    C.limit φ ≫ C.const + C.nullPart φ ≫ C.nullIncl φ = 𝟙 _ :=
  C.hom_ext_fam _ _ fun U t i p hp ↦ by
    obtain ⟨n, j⟩ := i
    have h₁ : fam (C.const.val.app (op U) ((C.limit φ).val.app (op U) t)) (n, j) p =
        limUnder (φ : Filter ℕ) fun n ↦ fam t (n, j) p :=
      (C.fam_const _ n j p).trans (C.fam_homMk _ _ _ _ _ t ((), j) p)
    have h₂ : fam ((C.nullIncl φ).val.app (op U) ((C.nullPart φ).val.app (op U) t)) (n, j) p =
        fam t (n, j) p - limUnder (φ : Filter ℕ) fun n ↦ fam t (n, j) p :=
      ((C.fam_reindex _ _ _ _ _ n j p).trans (one_mul _)).trans
        (C.fam_homMk _ _ _ _ _ t (n, j) p)
    have h₃ : fam ((C.limit φ ≫ C.const + C.nullPart φ ≫ C.nullIncl φ).val.app (op U) t) (n, j) p =
        fam (C.const.val.app (op U) ((C.limit φ).val.app (op U) t)) (n, j) p +
          fam ((C.nullIncl φ).val.app (op U) ((C.nullPart φ).val.app (op U) t)) (n, j) p :=
      congrFun (congrFun (fam_add (D := C.families ℕ ⊤)
        (C.const.val.app (op U) ((C.limit φ).val.app (op U) t))
        ((C.nullIncl φ).val.app (op U) ((C.nullPart φ).val.app (op U) t))) (n, j)) p
    rw [h₃, h₁, h₂, add_sub_cancel]
    rfl

end Limit

section NullWeights

variable (φ : Ultrafilter ℕ)

/-- The bounded sequences of positive numbers that tend to zero along an ultrafilter. -/
private structure NullWeight where
  val : ℕ → ℝ
  pos (n : ℕ) : 0 < val n
  bdd : ∃ B, ∀ n, val n ≤ B
  tendsto : Tendsto val φ (𝓝 0)

private instance instPreorderNullWeight : Preorder (NullWeight φ) := Preorder.lift NullWeight.val

private instance instIsDirectedNullWeight : IsDirected (NullWeight φ) (· ≤ ·) :=
  ⟨fun a b ↦ ⟨⟨a.val ⊔ b.val, fun n ↦ lt_sup_of_lt_left (a.pos n), by
    obtain ⟨A, hA⟩ := a.bdd
    obtain ⟨B, hB⟩ := b.bdd
    exact ⟨max A B, fun n ↦ sup_le_sup (hA n) (hB n)⟩, by
      have h := a.tendsto.sup_nhds b.tendsto
      rwa [sup_idem] at h⟩, (le_sup_left : a.val ≤ a.val ⊔ b.val),
    (le_sup_right : b.val ≤ a.val ⊔ b.val)⟩⟩

variable {φ}

private theorem NullWeight.norm_bdd (a : NullWeight φ) : ∃ B : ℝ, ∀ n, ‖(a.val n : ℂ)‖ ≤ B := by
  obtain ⟨B, hB⟩ := a.bdd
  exact ⟨B, fun n ↦ by
    rw [Complex.norm_real, Real.norm_of_nonneg (a.pos n).le]
    exact hB n⟩

private theorem nonempty_nullWeight (hφ : (φ : Filter ℕ) ≤ atTop) : Nonempty (NullWeight φ) :=
  ⟨{ val := fun n ↦ 1 / ((n : ℝ) + 1)
     pos := fun n ↦ by positivity
     bdd := ⟨1, fun n ↦ by
       rw [div_le_one (by positivity)]
       exact le_add_of_nonneg_left (Nat.cast_nonneg n)⟩
     tendsto := tendsto_one_div_add_atTop_nhds_zero_nat.mono_left hφ }⟩

private theorem monotone_nullWeight : Monotone (NullWeight.val (φ := φ)) := fun _ _ h ↦ h

variable (φ) in
/-- The directed system of modules whose union consists of the sequences of sections that tend to
zero. -/
private abbrev nullSystem : NullWeight φ ⥤ AnalyticModules X d :=
  C.weightSystem NullWeight.val NullWeight.pos monotone_nullWeight

/-- The product of a sequence that tends to zero and of a bounded sequence of sections. -/
private def nullComp (a : NullWeight φ) (_ : Unit) :
    (C.nullSystem φ).obj a ⟶ C.bounded ℕ (nullSequences φ) :=
  C.reindex (Q := ⊤) id (fun n ↦ (a.val n : ℂ)) a.norm_bdd fun x _ hx ↦ by
    obtain ⟨B, hB⟩ := hx
    rw [mem_nullSequences, tendsto_zero_iff_norm_tendsto_zero]
    have h₁ : Tendsto (fun n ↦ a.val n * B) φ (𝓝 0) := by
      have h := a.tendsto.mul_const B
      rwa [zero_mul] at h
    refine squeeze_zero (fun n ↦ norm_nonneg _) (fun n ↦ ?_) h₁
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (a.pos n).le]
    exact mul_le_mul_of_nonneg_left (hB n) (a.pos n).le

private theorem fam_nullComp (a : NullWeight φ) {U : Opens (space X)}
    (f : (C.bounded ℕ ⊤).val.obj (op U)) (n : ℕ) (l : J) (p : space X) :
    fam ((C.nullComp a ()).val.app (op U) f) (n, l) p = (a.val n : ℂ) * fam f (n, l) p :=
  C.fam_reindex id _ _ _ f n l p

private theorem map_comp_nullComp {a b : NullWeight φ} (h : a ≤ b) (u : Unit) :
    (C.nullSystem φ).map (homOfLE h) ≫ C.nullComp b u = C.nullComp a u :=
  C.hom_ext_fam _ _ fun U f l p hp ↦ by
    obtain ⟨n, l⟩ := l
    let f' : (C.bounded ℕ ⊤).val.obj (op U) := f
    refine (C.fam_nullComp b ((C.weightChange _ NullWeight.pos monotone_nullWeight h).val.app (op U)
      f') n l p).trans ?_
    refine Eq.trans ?_ (C.fam_nullComp a f' n l p).symm
    rw [fam_weightChange, ← mul_assoc, ← Complex.ofReal_mul]
    congr 2
    have h₁ := (b.pos n).ne'
    field_simp

variable [T2Space (space X)] [HasExt.{w} (AnalyticModules X d)] [CompactSpace (space X)]

/-- Every global class with values in the sequences of sections that tend to zero is the product of
a sequence of numbers that tends to zero and of a class with values in bounded sequences. -/
private theorem exists_nullComp_eq (hφ : (φ : Filter ℕ) ≤ atTop) (hC : ∀ x, ∃ j, x ∈ C.dom j)
    {q : ℕ} (ν : Coh ⊤ (C.bounded ℕ (nullSequences φ)) q) :
    ∃ (a : NullWeight φ) (τ : Coh ⊤ (C.bounded ℕ ⊤) q), mapCoh (C.nullComp a ()) τ = ν := by
  have : LocallyCompactSpace (space X) := ChartedSpace.locallyCompactSpace (CoordinateSpace d) _
  have := nonempty_nullWeight hφ
  have h := (family_cohomology (P := C.nullSystem φ)
    (M := fun _ : Unit ↦ C.bounded ℕ (nullSequences φ)) (pr := C.nullComp) C.map_comp_nullComp
    (fun x U q hx ↦ ?_) (fun K hK U hKU t ↦ ?_) (fun U a f hf ↦ ?_) q Set.univ
    isCompact_univ).1 ⊤ (Set.subset_univ _) fun _ ↦ ν
  · obtain ⟨V, hV, h, a, τ, hτ⟩ := h
    obtain rfl : V = ⊤ := top_le_iff.1 hV
    exact ⟨a, τ, (hτ ()).trans (restrict_self _ _)⟩
  · obtain ⟨j, hj⟩ := hC x
    obtain ⟨L, hL, hL', hLU, h⟩ := C.exists_acyclic_neighbourhood hj hx
    exact ⟨L, hL, hL', hLU, fun _ ↦
      (h ℕ q).of_retract (C.nullIncl φ) (C.nullPart φ) (C.nullIncl_nullPart φ)⟩
  · have hb := C.isBounded_fam (t ())
    obtain ⟨V, hKV, hVU, b, ⟨a, rfl⟩, f, hf⟩ := C.exists_scaled_section (R := ℕ)
      (fun n j ↦ fam (t ()) (n, j)) (fun n j ↦ hb.holOn n j)
      (fun n i j p hp hi hj ↦ hb.glue n i j p hp hi hj)
      (Set.range (NullWeight.val (φ := φ))) (Set.range_nonempty _)
      (by rintro _ ⟨a, rfl⟩ n; exact a.pos n)
      (by
        rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
        obtain ⟨e, ha, hb⟩ := exists_ge_ge a b
        exact ⟨_, ⟨e, rfl⟩, monotone_nullWeight ha, monotone_nullWeight hb⟩)
      (fun x hx ↦ by
        obtain ⟨j, hj⟩ := hC x
        have hN : IsOpen (U ∩ C.dom j : Set (space X)) := U.2.inter (C.dom j).2
        obtain ⟨L, hL, hxL, hLU⟩ := exists_compact_subset hN ⟨hx, hj⟩
        have hxL' : x ∈ L := interior_subset hxL
        obtain ⟨V, B, hV, hB, hVB⟩ := (hb.locBdd j).exists_bound hL hLU
        -- The sequence converges to zero uniformly on `L`.
        obtain ⟨f, hf⟩ := exists_tendstoLocallyUniformlyOn φ hN (fun n ↦ hb.holOn n j)
          (hb.locBdd j)
        have hf₀ (p : space X) (hp : p ∈ L) : f p = 0 :=
          tendsto_nhds_unique (hf.tendsto_at (hLU hp))
            ((mem_nullSequences φ).1 (hb.mem j p (hLU hp).1 (hLU hp).2))
        have hunif := (tendstoLocallyUniformlyOn_iff_forall_isCompact hN).1 hf L hLU hL
        let m (n : ℕ) : ℝ := sSup ((fun q ↦ ‖fam (t ()) (n, j) q‖) '' L)
        have hm (n : ℕ) (q : space X) (hq : q ∈ L) : ‖fam (t ()) (n, j) q‖ ≤ m n :=
          le_csSup ⟨B, by rintro _ ⟨q, hq, rfl⟩; exact hVB n q (hV hq)⟩ ⟨q, hq, rfl⟩
        have hm₀ (n : ℕ) : 0 ≤ m n := (norm_nonneg _).trans (hm n x hxL')
        have hmB (n : ℕ) : m n ≤ B :=
          csSup_le ⟨_, x, hxL', rfl⟩ (by rintro _ ⟨q, hq, rfl⟩; exact hVB n q (hV hq))
        have hmlim : Tendsto m φ (𝓝 0) := by
          rw [Metric.tendsto_nhds]
          intro ε hε
          filter_upwards [Metric.tendstoUniformlyOn_iff.1 hunif (ε / 2) (half_pos hε)] with n hn
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (hm₀ n)]
          have h₂ : m n ≤ ε / 2 := csSup_le ⟨_, x, hxL', rfl⟩ (by
            rintro _ ⟨q, hq, rfl⟩
            have h₁ := hn q hq
            rw [hf₀ q hq, dist_zero_left] at h₁
            exact h₁.le)
          exact h₂.trans_lt (half_lt_self hε)
        let b : NullWeight φ :=
          { val := fun n ↦ m n + 1 / ((n : ℝ) + 1)
            pos := fun n ↦ add_pos_of_nonneg_of_pos (hm₀ n) (by positivity)
            bdd := ⟨B + 1, fun n ↦ add_le_add (hmB n) (by
              rw [div_le_one (by positivity)]
              exact le_add_of_nonneg_left (Nat.cast_nonneg n))⟩
            tendsto := by
              have h := hmlim.add (tendsto_one_div_add_atTop_nhds_zero_nat.mono_left hφ)
              rwa [add_zero] at h }
        refine ⟨j, L, mem_interior_iff_mem_nhds.1 hxL, fun p hp ↦ (hLU hp).2, b.val,
          Set.mem_range_self b, fun n q hq ↦ ?_⟩
        exact (hm n q hq).trans (le_add_of_nonneg_right (by positivity))) hK hKU
    refine ⟨V, hKV, hVU, a, f, fun _ ↦ fam_injective (funext fun ⟨n, l⟩ ↦ funext fun p ↦ ?_)⟩
    refine (C.fam_nullComp a f n l p).trans ?_
    rw [fam_res]
    by_cases hp : p ∈ V
    · rw [cut_of_mem _ _ hp]
      by_cases hl : p ∈ C.dom l
      · exact (hf n l p hp hl).symm
      · rw [(C.isBounded_fam f).support_dom _ _ _ hl, hb.support_dom _ _ _ hl, mul_zero]
    · rw [cut_of_notMem _ _ hp, (C.isBounded_fam f).support _ _ hp, mul_zero]
  · let f' : (C.bounded ℕ ⊤).val.obj (op U) := f
    change f' = 0
    refine fam_injective (funext fun ⟨n, l⟩ ↦ funext fun p ↦ ?_)
    have h₁ : fam ((C.nullComp a ()).val.app (op U) f') (n, l) p = 0 :=
      (congrArg (fun s ↦ fam s (n, l) p) (hf ())).trans (congrFun (congrFun fam_zero (n, l)) p)
    have h₃ : (a.val n : ℂ) * fam f' (n, l) p = 0 := (C.fam_nullComp a f' n l p).symm.trans h₁
    refine ((mul_eq_zero.1 h₃).resolve_left ?_).trans (congrFun (congrFun fam_zero _) p).symm
    exact_mod_cast (a.pos n).ne'

/-- **Montel's theorem for cohomology.** Along an ultrafilter that contains the complements of all
finite sets, every global class with values in bounded sequences of sections is the sum of a
constant class and of the product of a sequence of numbers that tends to zero and of a class with
values in bounded sequences. -/
theorem exists_limit_decomposition (hφ : (φ : Filter ℕ) ≤ atTop) (hC : ∀ x, ∃ j, x ∈ C.dom j)
    {q : ℕ} (τ : Coh ⊤ (C.bounded ℕ ⊤) q) :
    ∃ (h : Coh ⊤ (C.bounded Unit ⊤) q) (a : ℕ → ℝ) (_ : Tendsto a φ (𝓝 0))
      (ha : ∃ B : ℝ, ∀ n, ‖(a n : ℂ)‖ ≤ B) (τ' : Coh ⊤ (C.bounded ℕ ⊤) q),
      τ = mapCoh C.const h + mapCoh (C.reindex (Q := ⊤) (Q' := ⊤) id (fun n ↦ (a n : ℂ)) ha
        fun _ _ _ ↦ trivial) τ' := by
  obtain ⟨a, τ', hτ'⟩ := C.exists_nullComp_eq hφ hC (mapCoh (C.nullPart φ) τ)
  refine ⟨mapCoh (C.limit φ) τ, a.val, a.tendsto, a.norm_bdd, τ', ?_⟩
  have h₁ : mapCoh (C.reindex (Q := ⊤) (Q' := ⊤) id (fun n ↦ (a.val n : ℂ)) a.norm_bdd
      fun _ _ _ ↦ trivial) τ' = mapCoh (C.nullIncl φ) (mapCoh (C.nullPart φ) τ) := by
    rw [← hτ']
    refine Eq.trans ?_ (mapCoh_mapCoh (C.nullComp a ()) (C.nullIncl φ) τ').symm
    refine congrArg (fun ψ ↦ mapCoh ψ τ') (C.hom_ext_fam _ _ fun U f l p hp ↦ ?_)
    obtain ⟨n, l⟩ := l
    refine (C.fam_reindex id _ _ _ f n l p).trans (Eq.symm ?_)
    refine ((C.fam_reindex id _ _ _ ((C.nullComp a ()).val.app (op U) f) n l p).trans
      (one_mul _)).trans (C.fam_nullComp a f n l p)
  rw [h₁, mapCoh_mapCoh, mapCoh_mapCoh, ← mapCoh_add_hom, C.limit_const_add_nullPart_nullIncl φ,
    mapCoh_id]

end NullWeights

end Cocycle

end MathlibExt.AlgebraicGeometry.AnalyticBoundedFamilies
