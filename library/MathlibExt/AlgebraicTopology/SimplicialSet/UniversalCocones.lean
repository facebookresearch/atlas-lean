/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.SimplicialSet.CanonicalForms
public import Mathlib.AlgebraicTopology.Quasicategory.InnerFibration
import MathlibExt.AlgebraicTopology.SimplicialObject.LeftDecalage
import MathlibExt.AlgebraicTopology.SimplicialSet.CanonicalFormsPairing
import Mathlib.AlgebraicTopology.SimplexCategory.MorphismProperty

/-!
# Universal cocones and extension from the strict simplices

Let `X` be a simplicial set with a head action. A family of *universal cocones*
(`SSet.UniversalCocones`) consists of a simplex `cocone s` with face `s` opposite to the first
vertex, for every simplex `s`, from which every simplex with the same property is obtained by
composition with a unique edge. No compatibility with the simplicial operators is required.

Universal cocones give a system of canonical forms. As a consequence, maps to a quasicategory
defined on the subcomplex of the simplices obtained from vertices by strict composition extend to
`X`, relatively to an inner fibration, if they send to equivalences the edges which compose
`cocone s` to a degenerate simplex (`SSet.UniversalCocones.exists_lift`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

public section

open CategoryTheory Opposite Simplicial
open CategoryTheory.SimplicialObject.LeftDecalage (shiftMap)

universe u

namespace SSet

variable {X : SSet.{u}}

/- The action of an operator on simplices of positive dimension, fixing the first vertex. -/
private def shift {n m : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) (x : X _⦋n + 1⦌) : X _⦋m + 1⦌ := X.map (shiftMap θ).op x

private lemma shift_id {n : ℕ} (x : X _⦋n + 1⦌) : shift (𝟙 ⦋n⦌) x = x := by
  have : shiftMap (𝟙 ⦋n⦌) = 𝟙 _ := SimplicialObject.LeftDecalage.ordinal.map_id ⦋n⦌
  rw [shift, this, op_id, Functor.map_id_apply]

private lemma shift_comp {n m l : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) (η : ⦋l⦌ ⟶ ⦋m⦌) (x : X _⦋n + 1⦌) :
    shift (η ≫ θ) x = shift η (shift θ x) := by
  have : shiftMap (η ≫ θ) = shiftMap η ≫ shiftMap θ :=
    SimplicialObject.LeftDecalage.ordinal.map_comp η θ
  rw [shift, this, op_comp, Functor.map_comp_apply]
  rfl

private lemma initVertex_shift {n m : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) (x : X _⦋n + 1⦌) :
    initVertex (shift θ x) = initVertex x :=
  initVertex_map _ rfl x

private lemma δ_zero_shift {n m : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) (x : X _⦋n + 1⦌) :
    X.δ 0 (shift θ x) = X.map θ.op (X.δ 0 x) := by
  change X.map _ (X.map _ x) = X.map _ (X.map _ x)
  rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp]
  congr 3

private lemma shiftMap_δ {n : ℕ} (j : Fin (n + 2)) :
    shiftMap (SimplexCategory.δ j) = SimplexCategory.δ j.succ := by
  ext i
  change ((Fin.cases 0 (fun i => (j.succAbove i).succ) i : Fin (n + 3)) : ℕ) =
    (j.succ.succAbove i : ℕ)
  refine Fin.cases ?_ (fun i => ?_) i
  · simp
  · rw [Fin.cases_succ, Fin.succ_succAbove_succ]

private lemma shiftMap_σ {n : ℕ} (j : Fin (n + 1)) :
    shiftMap (SimplexCategory.σ j) = SimplexCategory.σ j.succ := by
  ext i
  change ((Fin.cases 0 (fun i => (j.predAbove i).succ) i : Fin (n + 2)) : ℕ) =
    (j.succ.predAbove i : ℕ)
  refine Fin.cases ?_ (fun i => ?_) i
  · simp
  · rw [Fin.cases_succ, Fin.succ_predAbove_succ]

private lemma shift_δ {n : ℕ} (j : Fin (n + 2)) (x : X _⦋n + 2⦌) :
    shift (SimplexCategory.δ j) x = X.δ j.succ x := by
  rw [shift, shiftMap_δ]; rfl

private lemma shift_σ {n : ℕ} (j : Fin (n + 1)) (x : X _⦋n + 1⦌) :
    shift (SimplexCategory.σ j) x = X.σ j.succ x := by
  rw [shift, shiftMap_σ]; rfl

private lemma shift_σ_zero {n m : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) [Epi θ] (s : X _⦋n⦌) :
    shift θ (X.σ 0 s) = X.σ 0 (X.map θ.op s) := by
  change X.map _ (X.map _ s) = X.map _ (X.map _ s)
  rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp]
  congr 3
  ext i
  have h0 : θ.toOrderHom 0 = 0 := by
    obtain ⟨j, hj⟩ := (SimplexCategory.epi_iff_surjective.mp ‹Epi θ›) 0
    exact le_antisymm ((θ.toOrderHom.monotone (Fin.zero_le j)).trans_eq hj) (Fin.zero_le _)
  change ((Fin.predAbove 0 (Fin.cases 0 (fun i => (θ.toOrderHom i).succ) i) : Fin (n + 1)) : ℕ) =
    (θ.toOrderHom (Fin.predAbove 0 i) : ℕ)
  refine Fin.cases ?_ (fun i => ?_) i
  · simp [h0]
  · simp

private lemma HeadAction.shift_pre (H : HeadAction X) {n m : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) (u : X _⦋1⦌)
    (x : X _⦋n + 1⦌) (h : X.δ 0 u = initVertex x) : shift θ (H.pre u x) = H.pre u (shift θ x) := by
  let W : MorphismProperty SimplexCategory := fun a b θ => ∀ (u : X _⦋1⦌) (x : X _⦋b.len + 1⦌),
    X.δ 0 u = initVertex x → shift (n := b.len) (m := a.len) θ (H.pre u x) =
      H.pre u (shift (n := b.len) (m := a.len) θ x)
  have : W.IsMultiplicative :=
    { id_mem a u x _ := (shift_id _).trans (congrArg _ (shift_id x).symm)
      comp_mem {a b c} η θ h₁ h₂ u x h := by
        refine (shift_comp (n := c.len) (m := b.len) (l := a.len) θ η _).trans ?_
        rw [h₂ u x h, h₁ u _ (h.trans (initVertex_shift _ _).symm)]
        exact congrArg _ (shift_comp (n := c.len) (m := b.len) (l := a.len) θ η _).symm }
  have hW : W = ⊤ := SimplexCategory.morphismProperty_eq_top W
    (fun j u x h => by
      refine (shift_δ j _).trans ((H.δ_succ_pre u x j h).trans (congrArg _ (shift_δ j x).symm)))
    (fun j u x h => by
      refine (shift_σ j _).trans ((H.σ_succ_pre u x j h).trans (congrArg _ (shift_σ j x).symm)))
  have : W θ := by rw [hW]; trivial
  exact this u x h

private lemma HeadAction.strict_pre (H : HeadAction X) {n : ℕ} (u : X _⦋1⦌) (x : X _⦋n + 1⦌)
    (h : X.δ 0 u = initVertex x) (hx : H.Strict x) : H.Strict (H.pre u x) := by
  have e : X.δ 0 u = X.δ 1 (initEdge x) := by
    rw [h, ← initVertex_edge]
    exact (initVertex_map _ rfl x).symm
  rw [hx.2, H.pre_cons _ _ _ hx.1 e]
  exact H.strict_cons _ _ ((H.δ_zero_pre_edge _ _ e).trans hx.1)

private lemma exists_shift_nonDegenerate {n : ℕ} (x : X _⦋n + 1⦌) :
    ∃ (m : ℕ) (f : ⦋n⦌ ⟶ ⦋m⦌) (_ : Epi f) (y : X _⦋m + 1⦌),
      y ∈ SSet.nonDegenerate (SimplicialObject.LeftDecalage.diagram X) m ∧ x = shift f y := by
  obtain ⟨m, f, hf, y, hy⟩ := SSet.exists_nonDegenerate (SimplicialObject.LeftDecalage.diagram X) x
  exact ⟨m, f, hf, y.1, y.2, hy⟩

/- For every simplex `s`, a simplex `cocone s` whose face opposite to the first vertex is `s`, such
that every simplex with face `s` opposite to the first vertex is obtained from `cocone s` by
composition with a unique edge. -/
structure UniversalCocones (H : HeadAction X) where
  /- The universal simplex with a given face opposite to the first vertex. -/
  cocone : ∀ {n : ℕ}, X _⦋n⦌ → X _⦋n + 1⦌
  δ_zero_cocone : ∀ {n : ℕ} (s : X _⦋n⦌), X.δ 0 (cocone s) = s
  exists_pre : ∀ {n : ℕ} (x : X _⦋n + 1⦌), ∃ u, X.δ 0 u = initVertex (cocone (X.δ 0 x)) ∧
    H.pre u (cocone (X.δ 0 x)) = x
  inj : ∀ {n : ℕ} (s : X _⦋n⦌) (u v : X _⦋1⦌), X.δ 0 u = initVertex (cocone s) →
    X.δ 0 v = initVertex (cocone s) → H.pre u (cocone s) = H.pre v (cocone s) → u = v

namespace UniversalCocones
variable {H : HeadAction X} (K : UniversalCocones H) {n : ℕ}

open Classical in
/- The canonical form of a simplex given by universal cocones. -/
private noncomputable def can (x : X _⦋n + 1⦌) : X _⦋n + 1⦌ :=
  if H.Strict x then X.σ 0 (X.δ 0 x) else
    shift (exists_shift_nonDegenerate x).choose_spec.choose
      (K.cocone (X.δ 0 (exists_shift_nonDegenerate x).choose_spec.choose_spec.choose_spec.choose))

private lemma can_of_strict {x : X _⦋n + 1⦌} (h : H.Strict x) : K.can x =
    X.σ 0 (X.δ 0 x) := ite_eq_left h

private lemma shift_cocone_eq {x : X _⦋n + 1⦌} {m m' : ℕ} (f : ⦋n⦌ ⟶ ⦋m⦌) (hf : Epi f)
    (y : X _⦋m + 1⦌)
    (hy : y ∈ SSet.nonDegenerate (SimplicialObject.LeftDecalage.diagram X) m) (h : x = shift f y)
    (f' : ⦋n⦌ ⟶ ⦋m'⦌) (hf' : Epi f') (y' : X _⦋m' + 1⦌)
    (hy' : y' ∈ SSet.nonDegenerate (SimplicialObject.LeftDecalage.diagram X) m')
      (h' : x = shift f' y') : shift f' (K.cocone (X.δ 0 y')) = shift f (K.cocone (X.δ 0 y)) := by
  let D := SimplicialObject.LeftDecalage.diagram X
  obtain rfl : m = m' := SSet.unique_nonDegenerate_dim D x f ⟨y, hy⟩ h f' ⟨y', hy'⟩ h'
  obtain rfl : y = y' :=
    congrArg Subtype.val (SSet.unique_nonDegenerate_simplex D x f ⟨y, hy⟩ h f' ⟨y', hy'⟩ h')
  obtain rfl : f = f' := SSet.unique_nonDegenerate_map D x f ⟨y, hy⟩ h f' ⟨y, hy'⟩ h'
  rfl

private lemma can_eq {x : X _⦋n + 1⦌} (hx : ¬ H.Strict x) {m : ℕ} (f : ⦋n⦌ ⟶ ⦋m⦌) [Epi f]
    (y : X _⦋m + 1⦌)
    (hy : y ∈ SSet.nonDegenerate (SimplicialObject.LeftDecalage.diagram X) m) (h : x = shift f y) :
    K.can x = shift f (K.cocone (X.δ 0 y)) := by
  rw [can, ite_eq_right hx]
  have hs := (exists_shift_nonDegenerate x).choose_spec.choose_spec.choose_spec.choose_spec
  exact K.shift_cocone_eq f inferInstance y hy h _
    (exists_shift_nonDegenerate x).choose_spec.choose_spec.choose _ hs.1 hs.2

private lemma exists_data {x : X _⦋n + 1⦌} (hx : ¬ H.Strict x) :
    ∃ (m : ℕ) (f : ⦋n⦌ ⟶ ⦋m⦌) (_ : Epi f) (y : X _⦋m + 1⦌),
      y ∈ SSet.nonDegenerate (SimplicialObject.LeftDecalage.diagram X) m ∧ x = shift f y ∧
        K.can x = shift f (K.cocone (X.δ 0 y)) := by
  obtain ⟨m, f, hf, y, hy, h⟩ := exists_shift_nonDegenerate x
  exact ⟨m, f, hf, y, hy, h, K.can_eq hx f y hy h⟩

private lemma δ_zero_can (x : X _⦋n + 1⦌) : X.δ 0 (K.can x) = X.δ 0 x := by
  by_cases hx : H.Strict x
  · rw [K.can_of_strict hx]; exact δ_comp_σ_self_apply (S := X) (0 : Fin (n + 1)) _
  · obtain ⟨m, f, hf, y, hy, rfl, h⟩ := K.exists_data hx
    rw [h, δ_zero_shift, δ_zero_shift, K.δ_zero_cocone]

private lemma exists_shift_pre {m : ℕ} (f : ⦋n⦌ ⟶ ⦋m⦌) (y : X _⦋m + 1⦌) :
    ∃ u, X.δ 0 u = initVertex (shift f (K.cocone (X.δ 0 y))) ∧
      H.pre u (shift f (K.cocone (X.δ 0 y))) = shift f y := by
  obtain ⟨u, hu, h⟩ := K.exists_pre y
  exact ⟨u, hu.trans (initVertex_shift _ _).symm, by rw [← H.shift_pre _ _ _ hu, h]⟩

private lemma exists_res (x : X _⦋n + 1⦌) :
    ∃ u, X.δ 0 u = initVertex (K.can x) ∧ H.pre u (K.can x) = x := by
  by_cases hx : H.Strict x
  · rw [K.can_of_strict hx]
    exact ⟨initEdge x, hx.1.trans (initVertex_σ _ _).symm, hx.2.symm⟩
  · obtain ⟨m, f, hf, y, hy, rfl, h⟩ := K.exists_data hx
    rw [h]
    exact K.exists_shift_pre f y

private lemma can_inj (x : X _⦋n + 1⦌) (u v : X _⦋1⦌) (hu : X.δ 0 u = initVertex (K.can x))
    (hv : X.δ 0 v = initVertex (K.can x)) (h : H.pre u (K.can x) = H.pre v (K.can x)) : u = v := by
  by_cases hx : H.Strict x
  · rw [K.can_of_strict hx] at h hu hv
    rw [initVertex_σ] at hu hv
    exact H.cons_injective u v hu hv h
  · obtain ⟨m, f, hf, y, hy, rfl, e⟩ := K.exists_data hx
    rw [e] at h hu hv
    rw [initVertex_shift] at hu hv
    rw [← H.shift_pre _ _ _ hu, ← H.shift_pre _ _ _ hv] at h
    obtain ⟨⟨s⟩⟩ := isSplitEpi_of_epi f
    have := congrArg (shift s.section_) h
    rw [← shift_comp, ← shift_comp, s.id, shift_id, shift_id] at this
    exact K.inj _ _ _ hu hv this

private lemma exists_can_pre (x : X _⦋n + 1⦌) (v : X _⦋1⦌) (hv : X.δ 0 v = initVertex x) :
    ∃ w, X.δ 0 w = initVertex (K.can x) ∧ K.can (H.pre v x) = H.pre w (K.can x) := by
  by_cases hx : H.Strict x
  · refine ⟨X.σ 0 (initVertex (K.can x)), CanSystem.δ_zero_id _, ?_⟩
    rw [H.pre_id, K.can_of_strict hx, K.can_of_strict (H.strict_pre v x hv hx), H.δ_zero_pre _ _ hv]
  · obtain ⟨m, f, hf, y, hy, rfl, h⟩ := K.exists_data hx
    rw [initVertex_shift] at hv
    suffices ∃ c : X _⦋m + 1⦌, X.δ 0 c = X.δ 0 y ∧ K.can (H.pre v (shift f y)) = shift f c by
      obtain ⟨c, hc, hc'⟩ := this
      obtain ⟨w, hw, hw'⟩ := K.exists_shift_pre f c
      rw [hc] at hw hw'
      exact ⟨w, by rw [h, hw], by rw [h, hw', hc']⟩
    rw [← H.shift_pre _ _ _ hv]
    by_cases hx' : H.Strict (shift f (H.pre v y))
    · refine ⟨X.σ 0 (X.δ 0 y), δ_comp_σ_self_apply (S := X) (0 : Fin (m + 1)) _, ?_⟩
      rw [K.can_of_strict hx', δ_zero_shift, H.δ_zero_pre _ _ hv, shift_σ_zero]
    · obtain ⟨l, g, hg, z, hz, e⟩ := exists_shift_nonDegenerate (H.pre v y)
      refine ⟨shift g (K.cocone (X.δ 0 z)), ?_, ?_⟩
      · rw [δ_zero_shift, K.δ_zero_cocone, ← δ_zero_shift, ← e, H.δ_zero_pre _ _ hv]
      · rw [← shift_comp]
        exact K.can_eq hx' (f ≫ g) z hz (by rw [e, shift_comp])

private lemma not_strict_can {x : X _⦋n + 1⦌} (hx : ¬ H.Strict x) : ¬ H.Strict (K.can x) := by
  intro h
  obtain ⟨u, hu, e⟩ := K.exists_res x
  exact hx (e ▸ H.strict_pre u _ hu h)

private lemma cocone_nonDegenerate {y : X _⦋n + 1⦌}
    (hy : y ∈ SSet.nonDegenerate (SimplicialObject.LeftDecalage.diagram X) n) :
    K.cocone (X.δ 0 y) ∈ SSet.nonDegenerate (SimplicialObject.LeftDecalage.diagram X) n := by
  rintro ⟨m, hm, f, z, hz⟩
  apply hy
  obtain ⟨u, hu, h⟩ := K.exists_pre y
  refine ⟨m, hm, f, H.pre u z, ?_⟩
  change shift f z = _ at hz
  change shift f (H.pre u z) = _
  rw [H.shift_pre, hz, h]
  rw [hu, ← hz, initVertex_shift]

private lemma can_can (x : X _⦋n + 1⦌) : K.can (K.can x) = K.can x := by
  by_cases hx : H.Strict x
  · rw [K.can_of_strict hx, K.can_of_strict (H.strict_σ_zero _)]
    exact congrArg _ (δ_comp_σ_self_apply (S := X) (0 : Fin (n + 1)) _)
  · have hx' := K.not_strict_can hx
    obtain ⟨m, f, hf, y, hy, rfl, h⟩ := K.exists_data hx
    rw [h] at hx' ⊢
    rw [K.can_eq hx' f _ (K.cocone_nonDegenerate hy) rfl, K.δ_zero_cocone]

private lemma exists_path (x : X _⦋n + 1⦌) :
    ∃ w, X.δ 0 w = initVertex (K.can x) ∧ H.pre w (K.can x) = X.σ 0 (X.δ 0 x) := by
  by_cases hx : H.Strict x
  · refine ⟨X.σ 0 (initVertex (K.can x)), CanSystem.δ_zero_id _, ?_⟩
    rw [H.pre_id, K.can_of_strict hx]
  · obtain ⟨m, f, hf, y, hy, rfl, h⟩ := K.exists_data hx
    obtain ⟨w, hw, hw'⟩ := K.exists_shift_pre f (X.σ 0 (X.δ 0 y))
    have e : X.δ 0 (X.σ 0 (X.δ 0 y)) = X.δ 0 y := δ_comp_σ_self_apply (S := X) (0 : Fin (m + 1)) _
    rw [e] at hw hw'
    refine ⟨w, by rw [h, hw], ?_⟩
    rw [h, hw', shift_σ_zero, δ_zero_shift]

private lemma mem_degenerate_of_diagram {x : X _⦋n + 1⦌}
    (h : x ∈ SSet.degenerate (SimplicialObject.LeftDecalage.diagram X) n) : x ∈ X.degenerate _ := by
  obtain _ | n := n
  · simp at h
  · obtain ⟨j, y, hy⟩ := exists_σ_eq_of_mem_degenerate h
    rw [← hy]
    change shift (SimplexCategory.σ j) y ∈ _
    rw [shift_σ]
    exact X.σ_mem_degenerate _ _

private lemma mem_nonDegenerate_diagram {x : X _⦋n + 1⦌} (h : x ∉ X.degenerate _) :
    x ∈ SSet.nonDegenerate (SimplicialObject.LeftDecalage.diagram X) n :=
  fun h' => h (mem_degenerate_of_diagram h')

private lemma can_of_notMem_degenerate {x : X _⦋n + 1⦌} (hx : ¬ H.Strict x)
    (h : x ∉ X.degenerate _) : K.can x = K.cocone (X.δ 0 x) := by
  rw [K.can_eq hx (𝟙 _) x (mem_nonDegenerate_diagram h) (shift_id _).symm, shift_id]

private lemma can_nonstrict {x : X _⦋n + 1⦌} (hx : ¬ H.Strict x) (h : x ∉ X.degenerate _) :
    ¬ H.Strict (K.can x) ∧ K.can x ∉ X.degenerate _ := by
  refine ⟨K.not_strict_can hx, ?_⟩
  have h₁ := K.not_strict_can hx
  rw [K.can_of_notMem_degenerate hx h] at h₁ ⊢
  intro hd
  obtain ⟨j, z, hz⟩ := exists_σ_eq_of_mem_degenerate hd
  obtain rfl | ⟨j, rfl⟩ := j.eq_zero_or_eq_succ
  · exact h₁ (hz ▸ H.strict_σ_zero _)
  · obtain _ | n := n
    · exact j.elim0
    refine K.cocone_nonDegenerate (mem_nonDegenerate_diagram h) ?_
    rw [SSet.degenerate_eq_iUnion_range_σ, Set.mem_iUnion]
    exact ⟨j, z, (shift_σ j z).trans hz⟩

private lemma can_mem_degenerate {x : X _⦋n + 1⦌} (hx : ¬ H.Strict x) (h : x ∈ X.degenerate _) :
    K.can x ∈ X.degenerate _ := by
  obtain ⟨j, z, rfl⟩ := exists_σ_eq_of_mem_degenerate h
  obtain rfl | ⟨j, rfl⟩ := j.eq_zero_or_eq_succ
  · exact absurd (H.strict_σ_zero _) hx
  obtain _ | n := n
  · exact j.elim0
  obtain ⟨m, f, hf, y, hy, rfl⟩ := exists_shift_nonDegenerate z
  rw [K.can_eq hx (SimplexCategory.σ j ≫ f) y hy (by rw [shift_comp, shift_σ]), shift_comp, shift_σ]
  exact X.σ_mem_degenerate _ _

/- The system of canonical forms given by universal cocones. -/
private noncomputable def canSystem : CanSystem H where
  can x := K.can x
  res x := (K.exists_res x).choose
  δ_zero_can := K.δ_zero_can
  δ_zero_res x := (K.exists_res x).choose_spec.1
  pre_res x := (K.exists_res x).choose_spec.2
  pre_inj := K.can_inj
  can_pre := K.exists_can_pre
  can_can := K.can_can
  can_strict _ hx := K.can_of_strict hx
  exists_path := K.exists_path
  can_nonstrict _ hx h := K.can_nonstrict hx h
  can_unique x y h hx hx' hy hy' := by
    rw [K.can_of_notMem_degenerate hx hx', K.can_of_notMem_degenerate hy hy', h]
  can_mem_degenerate _ hx h := K.can_mem_degenerate hx h

private lemma exists_cocone_path {x : X _⦋n + 1⦌} (hx : K.canSystem.IsCan x) (hs : ¬ H.Strict x) :
    ∃ (m : ℕ) (s : X _⦋m⦌), X.δ 0 (K.canSystem.path x) = initVertex (K.cocone s) ∧
      H.pre (K.canSystem.path x) (K.cocone s) = X.σ 0 s := by
  have hp := hx.δ_zero_path
  have hp' := hx.pre_path
  obtain ⟨m, f, hf, y, hy, h, h'⟩ := K.exists_data hs
  have hx' : x = shift f (K.cocone (X.δ 0 y)) := (show K.can x = x from hx).symm.trans h'
  obtain ⟨⟨r⟩⟩ := isSplitEpi_of_epi f
  refine ⟨m, X.δ 0 y, by rw [hp, hx', initVertex_shift], ?_⟩
  have hp₁ : X.δ 0 (K.canSystem.path x) = initVertex (K.cocone (X.δ 0 y)) := by
    rw [hp, hx', initVertex_shift]
  have e : shift f (H.pre (K.canSystem.path x) (K.cocone (X.δ 0 y))) =
      shift f (X.σ 0 (X.δ 0 y)) := by
    rw [H.shift_pre _ _ _ hp₁, ← hx', hp', shift_σ_zero, hx', δ_zero_shift, K.δ_zero_cocone]
  have := congrArg (shift r.section_) e
  rwa [← shift_comp, ← shift_comp, r.id, shift_id, shift_id] at this

open MathlibExt.AlgebraicTopology.QuasicategoricalModels in
/- Let `K` be a family of universal cocones for a head action on `X`. Let `Y` be the subcomplex of
`X` which contains all vertices, and which contains a simplex of positive dimension if and only if
this simplex is strict and its face opposite to the first vertex belongs to `Y`. Let `p : U ⟶ V` be
an inner fibration of quasicategories. A lifting problem of `Y.ι` against `p`, given by `f : Y ⟶ U`
and `g : X ⟶ V`, has a solution if `f` sends to equivalences the edges `w` of `Y` for which
`H.pre w (K.cocone s)` is the degenerate simplex `X.σ 0 s`, for some simplex `s`. -/
theorem exists_lift (Y : X.Subcomplex) (h₀ : ∀ x : X _⦋0⦌, x ∈ Y.obj _)
    (hs : ∀ {n : ℕ} (x : X _⦋n + 1⦌), x ∈ Y.obj _ ↔ H.Strict x ∧ X.δ 0 x ∈ Y.obj (op ⦋n⦌))
    {U V : SSet.{u}} {p : U ⟶ V} [InnerFibration p] [Quasicategory V]
    (f : (Y : SSet.{u}) ⟶ U) (g : X ⟶ V) (hf : f ≫ p = Y.ι ≫ g)
    (he : ∀ {n : ℕ} (s : X _⦋n⦌) (w : X _⦋1⦌), X.δ 0 w = initVertex (K.cocone s) →
      H.pre w (K.cocone s) = X.σ 0 s →
      ∀ hw : w ∈ Y.obj (op ⦋1⦌), IsEquivalenceEdge U (f.app _ ⟨w, hw⟩)) :
    ∃ F : X ⟶ U, Y.ι ≫ F = f ∧ F ≫ p = g := by
  have hY : ∀ {n : ℕ} (z : X _⦋n⦌), z ∈ Y.obj _ ↔ K.canSystem.status n z = .base := by
    intro n
    induction n with
    | zero => intro z; exact iff_of_true (h₀ z) rfl
    | succ n ih =>
      intro z
      rw [hs, ih]
      constructor
      · rintro ⟨h, h'⟩
        rw [CanSystem.status, ite_eq_left h, h']; rfl
      · intro h
        by_cases hz : H.Strict z
        · refine ⟨hz, ?_⟩
          rw [CanSystem.status, ite_eq_left hz] at h
          cases hb : K.canSystem.status n (X.δ 0 z) with
          | base => rfl
          | deg | one i | two k y i | s0 k x =>
            rw [hb] at h; simp only [CanSystem.step] at h
            first | (split_ifs at h) | (cases h)
        · rw [CanSystem.status, ite_eq_right hz] at h
          split_ifs at h
  refine CanSystem.exists_lift Y hY f g hf fun x hx hs' hp => ?_
  obtain ⟨m, s, h₁, h₂⟩ := K.exists_cocone_path hx hs'
  exact he s _ h₁ h₂ hp

end UniversalCocones

end SSet
