/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.AnalyticFunctionLimits
public import Mathlib.Analysis.Normed.Lp.lpSpace

/-!
# Bounded families of sections of an analytic line bundle

A cocycle of holomorphic functions on a family of open sets of complex points describes a line
bundle, whose sections are families of holomorphic functions on these open sets, related by the
cocycle. This file defines, for every index type `S`, the module of families indexed by `S` of
sections that are locally bounded, uniformly in the index. Bounded matrices with summable rows
act on these modules.
-/

public noncomputable section

namespace MathlibExt.AlgebraicGeometry.AnalyticBoundedFamilies

open CategoryTheory TopologicalSpace Opposite Filter Topology
open MathlibExt.AlgebraicGeometry.AnalyticRealization
open MathlibExt.AlgebraicGeometry.ComplexAnalytification
open MathlibExt.AlgebraicGeometry.AnalyticFunctionSheaf
open MathlibExt.Algebra.Category.ModuleCat.SectionRestriction

/-- A cocycle of holomorphic functions on a family of open sets. -/
structure Cocycle (X : ComplexScheme) (d : ℕ) [AnalyticManifold X d] (J : Type) where
  /-- The open sets. -/
  dom : J → Opens (space X)
  /-- The transition functions. -/
  g : J → J → space X → ℂ
  hol (i j : J) : HolOn X d (dom i ∩ dom j) (g i j)
  self (i : J) (p : space X) (h : p ∈ dom i) : g i i p = 1
  mul (i j k : J) (p : space X) (hi : p ∈ dom i) (hj : p ∈ dom j) (hk : p ∈ dom k) :
    g i j p * g j k p = g i k p

variable {X : ComplexScheme} {d : ℕ} [AnalyticManifold X d] {J : Type}

namespace Cocycle

variable (C : Cocycle X d J) (S : Type) (Q : Submodule ℂ (S → ℂ))

/-- The condition for a family of functions to be a bounded family of sections, whose values at
every point belong to a given space of families of complex numbers. -/
structure IsBounded (U : Opens (space X)) (c : S × J → space X → ℂ) : Prop where
  support (i : S × J) (p : space X) (hp : p ∉ U) : c i p = 0
  support_dom (s : S) (j : J) (p : space X) (hp : p ∉ C.dom j) : c (s, j) p = 0
  holOn (s : S) (j : J) : HolOn X d (U ∩ C.dom j) (c (s, j))
  locBdd (j : J) : LocBdd (U ∩ C.dom j) fun s ↦ c (s, j)
  glue (s : S) (i j : J) (p : space X) (hp : p ∈ U) (hi : p ∈ C.dom i) (hj : p ∈ C.dom j) :
    c (s, i) p = C.g i j p * c (s, j) p
  mem (j : J) (p : space X) (hp : p ∈ U) (hj : p ∈ C.dom j) : (fun s ↦ c (s, j) p) ∈ Q

variable {S Q} in
private theorem cut_eventuallyEq {I : Type} {V : Opens (space X)} (c : I → space X → ℂ)
    {p : space X} (hp : p ∈ V) : ∀ᶠ q in 𝓝 p, ∀ i, cut V c i q = c i q :=
  Filter.mem_of_superset (V.2.mem_nhds hp) fun _ hq i ↦ cut_of_mem c i hq

/-- The bounded families of sections, as a local condition on families of functions. -/
def families : LocalFunctions X d (S × J) where
  pred := C.IsBounded S Q
  support h := h.support
  zero U :=
    { support := fun _ _ _ ↦ rfl
      support_dom := fun _ _ _ _ ↦ rfl
      holOn := fun _ _ ↦ holOn_const _ 0
      locBdd := fun j ↦ locBdd_iff.2 fun p _ ↦ ⟨Set.univ, univ_mem, 0, fun _ _ _ ↦ by simp⟩
      glue := fun _ _ _ _ _ _ _ ↦ (mul_zero _).symm
      mem := fun _ _ _ _ ↦ Q.zero_mem }
  add {U c c'} h h' :=
    { support := fun i p hp ↦ by
        change c i p + c' i p = 0
        rw [h.support i p hp, h'.support i p hp, add_zero]
      support_dom := fun s j p hp ↦ by
        change c (s, j) p + c' (s, j) p = 0
        rw [h.support_dom s j p hp, h'.support_dom s j p hp, add_zero]
      holOn := fun s j ↦ (h.holOn s j).add (h'.holOn s j)
      locBdd := fun j ↦ (h.locBdd j).add (h'.locBdd j)
      glue := fun s i j p hp hi hj ↦ by
        change c (s, i) p + c' (s, i) p = _ * (c (s, j) p + c' (s, j) p)
        rw [h.glue s i j p hp hi hj, h'.glue s i j p hp hi hj, mul_add]
      mem := fun j p hp hj ↦ Q.add_mem (h.mem j p hp hj) (h'.mem j p hp hj) }
  smul {U c} h a :=
    { support := fun i p hp ↦ by rw [h.support i p hp, mul_zero]
      support_dom := fun s j p hp ↦ by rw [h.support_dom s j p hp, mul_zero]
      holOn := fun s j ↦ ((holOn_total a).mono Set.inter_subset_left).mul (h.holOn s j)
      locBdd := fun j ↦ (h.locBdd j).mul_continuousOn (U.2.inter (C.dom j).2)
        ((holOn_total a).mono Set.inter_subset_left).continuousOn
      glue := fun s i j p hp hi hj ↦ by
        rw [h.glue s i j p hp hi hj]
        ring
      mem := fun j p hp hj ↦ Q.smul_mem _ (h.mem j p hp hj) }
  restr {U V} hV {c} h :=
    { support := fun i p hp ↦ cut_of_notMem _ _ hp
      support_dom := fun s j p hp ↦ by
        by_cases hpV : p ∈ V
        · rw [cut_of_mem _ _ hpV, h.support_dom s j p hp]
        · rw [cut_of_notMem _ _ hpV]
      holOn := fun s j ↦ ((h.holOn s j).mono (Set.inter_subset_inter_left _ hV)).congr
        fun p hp ↦ cut_of_mem _ _ hp.1
      locBdd := fun j ↦ by
        rw [locBdd_iff]
        intro p hp
        obtain ⟨W, hW, B, hB⟩ := locBdd_iff.1 (h.locBdd j) p ⟨hV hp.1, hp.2⟩
        refine ⟨W ∩ V, inter_mem hW (V.2.mem_nhds hp.1), B, fun s q hq ↦ ?_⟩
        rw [cut_of_mem _ _ hq.2]
        exact hB s q hq.1
      glue := fun s i j p hp hi hj ↦ by
        rw [cut_of_mem _ _ hp, cut_of_mem _ _ hp, h.glue s i j p (hV hp) hi hj]
      mem := fun j p hp hj ↦ by
        simp only [cut_of_mem _ _ hp]
        exact h.mem j p (hV hp) hj }
  glue {U c} h h' :=
    { support := h
      support_dom := fun s j p hp ↦ by
        by_cases hpU : p ∈ U
        · obtain ⟨V, hpV, -, hV⟩ := h' p hpU
          have h₁ := hV.support_dom s j p hp
          rwa [cut_of_mem _ _ hpV] at h₁
        · exact h _ p hpU
      holOn := fun s j ↦ holOn_of_locally fun p hp ↦ by
        obtain ⟨V, hpV, -, hV⟩ := h' p hp.1
        exact ⟨V ∩ C.dom j, inter_mem (V.2.mem_nhds hpV) ((C.dom j).2.mem_nhds hp.2),
          (hV.holOn s j).congr fun q hq ↦ (cut_of_mem _ _ hq.1).symm⟩
      locBdd := fun j ↦ by
        rw [locBdd_iff]
        intro p hp
        obtain ⟨V, hpV, -, hV⟩ := h' p hp.1
        obtain ⟨W, hW, B, hB⟩ := locBdd_iff.1 (hV.locBdd j) p ⟨hpV, hp.2⟩
        refine ⟨W ∩ V, inter_mem hW (V.2.mem_nhds hpV), B, fun s q hq ↦ ?_⟩
        have h₁ := hB s q hq.1
        rwa [cut_of_mem _ _ hq.2] at h₁
      glue := fun s i j p hp hi hj ↦ by
        obtain ⟨V, hpV, -, hV⟩ := h' p hp
        have h₁ := hV.glue s i j p hpV hi hj
        rwa [cut_of_mem _ _ hpV, cut_of_mem _ _ hpV] at h₁
      mem := fun j p hp hj ↦ by
        obtain ⟨V, hpV, -, hV⟩ := h' p hp
        have h₁ := hV.mem j p hpV hj
        simpa only [cut_of_mem _ _ hpV] using h₁ }

/-- The module of bounded families of sections. -/
abbrev bounded : AnalyticModules X d := (C.families S Q).sheaf

variable {S Q}

theorem families_pred_iff {U : Opens (space X)} {c : S × J → space X → ℂ} :
    (C.families S Q).pred U c ↔ C.IsBounded S Q U c := by
  exact Iff.rfl

open LocalFunctions

theorem isBounded_fam {U : Opens (space X)} (s : (C.bounded S Q).val.obj (op U)) :
    C.IsBounded S Q U (fam s) :=
  fam_pred s

variable {C} in
/-- The section attached to a bounded family of sections. -/
def ofBounded {U : Opens (space X)} {c : S × J → space X → ℂ} (h : C.IsBounded S Q U c) :
    (C.bounded S Q).val.obj (op U) :=
  ofFam (D := C.families S Q) c h

theorem fam_ofBounded {U : Opens (space X)} {c : S × J → space X → ℂ}
    (h : C.IsBounded S Q U c) : fam (ofBounded h) = c :=
  fam_ofFam (D := C.families S Q) c h

/-- A bounded family of holomorphic functions on an open subset of `C.dom j` defines a bounded
family of sections. -/
theorem exists_section_of_local (j : J) {U : Opens (space X)} (hU : U ≤ C.dom j)
    (a : S → space X → ℂ) (ha : ∀ s, HolOn X d U (a s)) (hb : LocBdd U a)
    (hQ : ∀ p ∈ U, (fun s ↦ a s p) ∈ Q) :
    ∃ t : (C.bounded S Q).val.obj (op U), ∀ s i p, p ∈ U → p ∈ C.dom i →
      fam t (s, i) p = C.g i j p * a s p := by
  classical
  let c (i : S × J) (p : space X) : ℂ :=
    if p ∈ U ∧ p ∈ C.dom i.2 then C.g i.2 j p * a i.1 p else 0
  have hc (s : S) (i : J) (p : space X) (hp : p ∈ U) (hi : p ∈ C.dom i) :
      c (s, i) p = C.g i j p * a s p := ite_eq_left ⟨hp, hi⟩
  have hbdd (i : J) : LocBdd (U ∩ C.dom i) fun s ↦ c (s, i) := by
    have h₁ : LocBdd (U ∩ C.dom i) fun s p ↦ C.g i j p * a s p :=
      (hb.mono Set.inter_subset_left).mul_continuousOn (U.2.inter (C.dom i).2)
        ((C.hol i j).continuousOn.mono fun p hp ↦ ⟨hp.2, hU hp.1⟩)
    rw [locBdd_iff] at h₁ ⊢
    intro p hp
    obtain ⟨V, hV, B, hB⟩ := h₁ p hp
    refine ⟨V ∩ (U ∩ C.dom i), inter_mem hV ((U.2.inter (C.dom i).2).mem_nhds hp), B,
      fun s q hq ↦ ?_⟩
    rw [hc s i q hq.2.1 hq.2.2]
    exact hB s q hq.1
  have h : C.IsBounded S Q U c :=
    { support := fun i p hp ↦ ite_eq_right fun h ↦ hp h.1
      support_dom := fun s i p hp ↦ ite_eq_right fun h ↦ hp h.2
      holOn := fun s i ↦ (((C.hol i j).mono (N' := U ∩ C.dom i) fun p hp ↦ ⟨hp.2, hU hp.1⟩).mul
        ((ha s).mono Set.inter_subset_left)).congr fun p hp ↦ hc s i p hp.1 hp.2
      locBdd := hbdd
      glue := fun s i k p hp hi hk ↦ by
        rw [hc s i p hp hi, hc s k p hp hk, ← mul_assoc, C.mul i k j p hi hk (hU hp)]
      mem := fun i p hp hi ↦ by
        simp only [hc _ i p hp hi]
        exact Q.smul_mem _ (hQ p hp) }
  exact ⟨ofFam (D := C.families S Q) c h, fun s i p hp hi ↦
    (congrFun (congrFun (fam_ofFam (D := C.families S Q) c h) (s, i)) p).trans (hc s i p hp hi)⟩

/-- Two bounded families of sections over an open subset of `C.dom j` are equal if their components
in the frame `j` agree. -/
theorem eq_of_fam_eq (j : J) {U : Opens (space X)} (hU : U ≤ C.dom j)
    {t t' : (C.bounded S Q).val.obj (op U)}
    (h : ∀ s, ∀ p ∈ U, fam t (s, j) p = fam t' (s, j) p) : t = t' := by
  refine fam_injective (funext fun ⟨s, i⟩ ↦ funext fun p ↦ ?_)
  have h₁ := C.isBounded_fam t
  have h₂ := C.isBounded_fam t'
  by_cases hp : p ∈ U
  · by_cases hi : p ∈ C.dom i
    · rw [h₁.glue s i j p hp hi (hU hp), h₂.glue s i j p hp hi (hU hp), h s p hp]
    · rw [h₁.support_dom s i p hi, h₂.support_dom s i p hi]
  · rw [h₁.support _ p hp, h₂.support _ p hp]

/-! ### Matrices with summable rows -/

/-- The space of absolutely summable families of complex numbers. -/
abbrev L1 (S : Type) : Type := lp (fun _ : S ↦ ℂ) 1

section Pairing

variable {S : Type} {x y : S → ℂ} {B : ℝ}

/-- The sum of the products of the terms of a bounded family and of an absolutely summable
family. -/
def pair (x : S → ℂ) (u : L1 S) : ℂ := ∑' s, u s * x s

theorem pair_apply (x : S → ℂ) (u : L1 S) : pair x u = ∑' s, u s * x s := by
  rw [pair]

theorem hasSum_norm_l1 (u : L1 S) : HasSum (fun s ↦ ‖u s‖) ‖u‖ := by
  have h := lp.hasSum_norm (p := 1) (by simp) u
  simpa using h

theorem norm_mul_le_of_bound (hx : ∀ s, ‖x s‖ ≤ B) (u : L1 S) (s : S) :
    ‖u s * x s‖ ≤ ‖u s‖ * B := by
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hx s) (norm_nonneg _)

theorem summable_pair (hx : ∀ s, ‖x s‖ ≤ B) (u : L1 S) : Summable fun s ↦ u s * x s :=
  Summable.of_norm_bounded ((hasSum_norm_l1 u).summable.mul_right B) (norm_mul_le_of_bound hx u)

theorem norm_pair_le (hx : ∀ s, ‖x s‖ ≤ B) (u : L1 S) : ‖pair x u‖ ≤ ‖u‖ * B := by
  rw [pair]
  exact tsum_of_norm_bounded ((hasSum_norm_l1 u).mul_right B) (norm_mul_le_of_bound hx u)

theorem pair_zero_left (u : L1 S) : pair 0 u = 0 := by
  rw [pair]
  simp

theorem pair_add_left (hx : ∀ s, ‖x s‖ ≤ B) {B' : ℝ} (hy : ∀ s, ‖y s‖ ≤ B') (u : L1 S) :
    pair (fun s ↦ x s + y s) u = pair x u + pair y u := by
  rw [pair, pair, pair, ← (summable_pair hx u).tsum_add (summable_pair hy u)]
  exact tsum_congr fun s ↦ mul_add _ _ _

theorem pair_smul_left (r : ℂ) (x : S → ℂ) (u : L1 S) :
    pair (fun s ↦ r * x s) u = r * pair x u := by
  rw [pair, pair, ← tsum_mul_left]
  exact tsum_congr fun s ↦ by ring

/-- The pairing with a bounded family, as a continuous linear form. -/
def pairCLM (hx : ∀ s, ‖x s‖ ≤ B) : L1 S →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := pair x
      map_add' u v := by
        rw [pair, pair, pair, ← (summable_pair hx u).tsum_add (summable_pair hx v)]
        exact tsum_congr fun s ↦ add_mul _ _ _
      map_smul' r u := by
        rw [pair, pair, RingHom.id_apply, smul_eq_mul, ← tsum_mul_left]
        exact tsum_congr fun s ↦ mul_assoc _ _ _ } B
    fun u ↦ (norm_pair_le hx u).trans_eq (mul_comm _ _)

theorem pairCLM_apply (hx : ∀ s, ‖x s‖ ≤ B) (u : L1 S) : pairCLM hx u = pair x u := by
  exact rfl

variable [DecidableEq S]

theorem pair_single (x : S → ℂ) (s : S) (r : ℂ) : pair x (lp.single 1 s r) = r * x s := by
  rw [pair, tsum_eq_single s fun t ht ↦ by rw [lp.single_apply_ne _ _ _ ht, zero_mul],
    lp.single_apply_self]

end Pairing

section Action

variable {S' S'' : Type} {Q' : Submodule ℂ (S' → ℂ)} {Q'' : Submodule ℂ (S'' → ℂ)}

theorem bounded_at {U : Opens (space X)} {c : S × J → space X → ℂ} (h : C.IsBounded S Q U c)
    {p : space X} (hp : p ∈ U) (j : J) : ∃ B : ℝ, ∀ s, ‖c (s, j) p‖ ≤ B := by
  by_cases hj : p ∈ C.dom j
  · obtain ⟨V, hV, B, hB⟩ := locBdd_iff.1 (h.locBdd j) p ⟨hp, hj⟩
    exact ⟨B, fun s ↦ hB s p (mem_of_mem_nhds hV)⟩
  · exact ⟨0, fun s ↦ by rw [h.support_dom s j p hj, norm_zero]⟩

/-- A morphism between modules of bounded families of sections, given by a map that acts on the
values at every point and is linear on the values of bounded families. -/
def homMk (t : (S × J → ℂ) → S' × J → ℂ) (h₀ : t 0 = 0)
    (hadd : ∀ (U : Opens (space X)) (c c' : S × J → space X → ℂ), C.IsBounded S Q U c →
      C.IsBounded S Q U c' → ∀ p ∈ U, t (fun i ↦ c i p + c' i p) =
        t (fun i ↦ c i p) + t fun i ↦ c' i p)
    (hsmul : ∀ (U : Opens (space X)) (c : S × J → space X → ℂ), C.IsBounded S Q U c → ∀ p ∈ U,
      ∀ r : ℂ, t (fun i ↦ r * c i p) = r • t fun i ↦ c i p)
    (hpred : ∀ (U : Opens (space X)) (c : S × J → space X → ℂ), C.IsBounded S Q U c →
      C.IsBounded S' Q' U fun i' p ↦ t (fun i ↦ c i p) i') : C.bounded S Q ⟶ C.bounded S' Q' :=
  hom (C.families S Q) (C.families S' Q') (fun _ ↦ t) (fun _ ↦ h₀) hadd hsmul hpred

theorem fam_homMk (t : (S × J → ℂ) → S' × J → ℂ) (h₀ hadd hsmul hpred) {U : Opens (space X)}
    (f : (C.bounded S Q).val.obj (op U)) (i : S' × J) (p : space X) :
    fam ((C.homMk (Q := Q) (Q' := Q') t h₀ hadd hsmul hpred).val.app (op U) f) i p =
      t (fun i ↦ fam f i p) i :=
  congrFun (congrFun (fam_hom (D := C.families S Q) (D' := C.families S' Q') _ _ _ _ _ f) i) p

/-- A bounded matrix with absolutely summable rows acts on bounded families of sections. -/
def act (a : S' → L1 S) (ha : ∃ B, ∀ s', ‖a s'‖ ≤ B)
    (hQ : ∀ x ∈ Q, (∃ B : ℝ, ∀ s, ‖x s‖ ≤ B) → (fun s' ↦ pair x (a s')) ∈ Q') :
    C.bounded S Q ⟶ C.bounded S' Q' :=
  C.homMk (fun x i ↦ pair (fun s ↦ x (s, i.2)) (a i.1))
    (funext fun i ↦ pair_zero_left _)
    (fun U c c' h h' p hp ↦ funext fun i ↦ by
      obtain ⟨B, hB⟩ := C.bounded_at h hp i.2
      obtain ⟨B', hB'⟩ := C.bounded_at h' hp i.2
      exact pair_add_left hB hB' _)
    (fun U c h p hp r ↦ funext fun i ↦ pair_smul_left _ _ _)
    fun U c h ↦
      { support := fun i p hp ↦ by
          have h₁ : (fun s ↦ c (s, i.2) p) = 0 := funext fun s ↦ h.support _ p hp
          rw [h₁, pair_zero_left]
        support_dom := fun s j p hp ↦ by
          have h₁ : (fun s ↦ c (s, j) p) = 0 := funext fun s ↦ h.support_dom s j p hp
          rw [h₁, pair_zero_left]
        holOn := fun s j ↦ by
          simp only [pair_apply]
          exact holOn_tsum (U.2.inter (C.dom j).2) (fun s ↦ h.holOn s j) (h.locBdd j)
            (hasSum_norm_l1 (a s)).summable
        locBdd := fun j ↦ by
          obtain ⟨A, hA⟩ := ha
          rw [locBdd_iff]
          intro p hp
          obtain ⟨V, hV, B, hB⟩ := locBdd_iff.1 (h.locBdd j) p hp
          refine ⟨V, hV, A * |B|, fun s q hq ↦ ?_⟩
          refine (norm_pair_le (fun s ↦ (hB s q hq).trans (le_abs_self B)) _).trans ?_
          exact mul_le_mul_of_nonneg_right (hA s) (abs_nonneg _)
        glue := fun s i j p hp hi hj ↦ by
          rw [← pair_smul_left]
          congr 1
          exact funext fun s ↦ h.glue s i j p hp hi hj
        mem := fun j p hp hj ↦ hQ _ (h.mem j p hp hj) (C.bounded_at h hp j) }

theorem fam_act (a : S' → L1 S) (ha hQ) {U : Opens (space X)}
    (t : (C.bounded S Q).val.obj (op U)) (s' : S') (j : J) (p : space X) :
    fam ((C.act (Q := Q) (Q' := Q') a ha hQ).val.app (op U) t) (s', j) p =
      pair (fun s ↦ fam t (s, j) p) (a s') :=
  C.fam_homMk _ _ _ _ _ t (s', j) p

/-- Two morphisms between modules of functions are equal if they agree on the families of all
sections. -/
theorem hom_ext_fam {M : AnalyticModules X d} (φ ψ : M ⟶ C.bounded S' Q')
    (h : ∀ (U : Opens (space X)) (t : M.val.obj (op U)) (i : S' × J) (p : space X), p ∈ U →
      fam (φ.val.app (op U) t) i p = fam (ψ.val.app (op U) t) i p) : φ = ψ := by
  ext U t
  refine fam_injective (funext fun i ↦ funext fun p ↦ ?_)
  by_cases hp : p ∈ U.unop
  · exact h U.unop t i p hp
  · exact ((C.isBounded_fam (φ.val.app U t)).support i p hp).trans
      ((C.isBounded_fam (ψ.val.app U t)).support i p hp).symm

end Action

end Cocycle

end MathlibExt.AlgebraicGeometry.AnalyticBoundedFamilies
