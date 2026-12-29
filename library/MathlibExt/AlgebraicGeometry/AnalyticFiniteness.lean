/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.AnalyticBoundedCohomology

import MathlibExt.Analysis.FunctionalAnalysis.FiniteCodimensionalRange

/-!
# Finiteness of the cohomology of an analytic line bundle

On a compact Hausdorff space of complex points, the cohomology with values in the sections of an
analytic line bundle is finite-dimensional.
-/

public noncomputable section

universe w

namespace MathlibExt.AlgebraicGeometry.AnalyticBoundedFamilies

open CategoryTheory TopologicalSpace Opposite Filter Topology
open MathlibExt.AlgebraicGeometry.AnalyticRealization
open MathlibExt.AlgebraicGeometry.ComplexAnalytification
open MathlibExt.AlgebraicGeometry.AnalyticFunctionSheaf
open MathlibExt.Algebra.Category.ModuleCat.OpenCohomology
open LocalFunctions

namespace Cocycle

variable {X : ComplexScheme} {d : ℕ} [AnalyticManifold X d] {J : Type} (C : Cocycle X d J)

section Matrices

variable {S S' S'' : Type}

/-- The action of a bounded matrix with absolutely summable rows on bounded families. -/
private abbrev mat (a : S' → L1 S) (ha : ∃ B, ∀ s', ‖a s'‖ ≤ B) :
    C.bounded S ⊤ ⟶ C.bounded S' ⊤ :=
  C.act a ha fun _ _ _ ↦ trivial

private theorem mat_congr {a b : S' → L1 S} (h : a = b) (ha hb) : C.mat a ha = C.mat b hb := by
  subst h
  rfl

/-- The matrix given by the action of a matrix on the rows of another one. -/
private def mulRow (b : L1 S') (a : S' → L1 S) : L1 S := ∑' s', b s' • a s'

private theorem summable_mulRow (b : L1 S') {a : S' → L1 S} (ha : ∃ B, ∀ s', ‖a s'‖ ≤ B) :
    Summable fun s' ↦ b s' • a s' := by
  obtain ⟨B, hB⟩ := ha
  refine Summable.of_norm_bounded ((hasSum_norm_l1 b).summable.mul_right B) fun s' ↦ ?_
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (hB s') (norm_nonneg _)

private theorem norm_mulRow_le (b : L1 S') {a : S' → L1 S} {B : ℝ} (ha : ∀ s', ‖a s'‖ ≤ B) :
    ‖mulRow b a‖ ≤ ‖b‖ * B := by
  refine tsum_of_norm_bounded ((hasSum_norm_l1 b).mul_right B) fun s' ↦ ?_
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (ha s') (norm_nonneg _)

private theorem exists_norm_mulRow_le {b : S'' → L1 S'} (hb : ∃ B, ∀ s, ‖b s‖ ≤ B) {a : S' → L1 S}
    (ha : ∃ B, ∀ s', ‖a s'‖ ≤ B) : ∃ B, ∀ s, ‖mulRow (b s) a‖ ≤ B := by
  obtain ⟨B, hB⟩ := hb
  obtain ⟨A, hA⟩ := ha
  exact ⟨B * |A|, fun s ↦ (norm_mulRow_le (b s) fun s' ↦ (hA s').trans (le_abs_self A)).trans
    (mul_le_mul_of_nonneg_right (hB s) (abs_nonneg A))⟩

/-- The action of a product of matrices. -/
private theorem mat_comp_mat (a : S' → L1 S) (ha) (b : S'' → L1 S') (hb) :
    C.mat a ha ≫ C.mat b hb = C.mat (fun s ↦ mulRow (b s) a) (exists_norm_mulRow_le hb ha) :=
  C.hom_ext_fam _ _ fun U t i p hp ↦ by
    obtain ⟨s, j⟩ := i
    obtain ⟨B, hB⟩ := C.bounded_at (C.isBounded_fam t) hp j
    refine (C.fam_act b _ _ ((C.mat a ha).val.app (op U) t) s j p).trans
      (Eq.trans ?_ (C.fam_act _ _ _ t s j p).symm)
    have h₁ (s' : S') : fam ((C.mat a ha).val.app (op U) t) (s', j) p =
        pair (fun s ↦ fam t (s, j) p) (a s') := C.fam_act a _ _ t s' j p
    simp only [h₁]
    rw [← pairCLM_apply hB, mulRow, (pairCLM hB).map_tsum (summable_mulRow (b s) ha), pair_apply]
    refine tsum_congr fun s' ↦ ?_
    rw [map_smul, pairCLM_apply, smul_eq_mul]

private theorem mat_add (a b : S' → L1 S) (ha hb hab) :
    C.mat a ha + C.mat b hb = C.mat (fun s ↦ a s + b s) hab :=
  C.hom_ext_fam _ _ fun U t i p hp ↦ by
    obtain ⟨s, j⟩ := i
    obtain ⟨B, hB⟩ := C.bounded_at (C.isBounded_fam t) hp j
    refine Eq.trans (congrFun (congrFun (fam_add (D := C.families S' ⊤)
      ((C.mat a ha).val.app (op U) t) ((C.mat b hb).val.app (op U) t)) (s, j)) p) ?_
    refine (congrArg₂ (· + ·) (C.fam_act a _ _ t s j p) (C.fam_act b _ _ t s j p)).trans ?_
    refine Eq.trans ?_ (C.fam_act _ _ _ t s j p).symm
    rw [← pairCLM_apply hB, ← pairCLM_apply hB, ← pairCLM_apply hB, map_add]

private theorem mulRow_pick (e : S'' → S') (r : S'' → ℂ) (a : S' → L1 S) (s : S'') :
    mulRow (pick e r s) a = r s • a (e s) := by
  rw [mulRow, tsum_eq_single (e s) fun s' hs' ↦ by rw [pick_of_ne e r s hs', zero_smul], pick_self]

private theorem reindex_eq_mat (e : S' → S) (r : S' → ℂ) (hr hr') :
    C.reindex (Q := ⊤) (Q' := ⊤) e r hr (fun _ _ _ ↦ trivial) = C.mat (pick e r) hr' :=
  C.reindex_def _ _ _ _ _ _

private theorem const_eq_mat (h) :
    C.const = C.mat (pick (fun _ : ℕ ↦ ()) fun _ ↦ 1) h :=
  C.hom_ext_fam _ _ fun U t i p hp ↦ by
    obtain ⟨n, j⟩ := i
    refine (C.fam_const t n j p).trans (Eq.trans ?_ (C.fam_act _ _ _ t n j p).symm)
    rw [pair_pick, one_mul]

end Matrices

section Finiteness

variable [T2Space (space X)] [HasExt.{0} (AnalyticModules X d)] [CompactSpace (space X)]

/-- **Finiteness of the cohomology of an analytic line bundle.** On a compact Hausdorff space of
complex points, finitely many global cohomology classes with values in the sections of an analytic
line bundle span all of them, for the action of complex numbers on the sections. -/
theorem exists_finite_span (hC : ∀ x, ∃ j, x ∈ C.dom j) (q : ℕ) :
    ∃ (n : ℕ) (h : Fin n → Coh ⊤ (C.bounded Unit ⊤) q), ∀ x : Coh ⊤ (C.bounded Unit ⊤) q,
      ∃ r : Fin n → ℂ, x = ∑ i, mapCoh (C.reindex (Q := ⊤) (Q' := ⊤) id (fun _ ↦ r i)
        ⟨_, fun _ ↦ le_rfl⟩ fun _ _ _ ↦ trivial) (h i) := by
  classical
  let T := Coh ⊤ (C.bounded ℕ ⊤) q
  obtain ⟨r, hr, β, hβ⟩ := C.exists_family_class (T := T) hC id
  let P := L1 (T × ℕ)
  -- The class attached to a bounded family of elements of `P`.
  let cl {S : Type} (p : S → P) (hp : ∃ B, ∀ s, ‖p s‖ ≤ B) : Coh ⊤ (C.bounded S ⊤) q :=
    mapCoh (C.mat p hp) β
  have hcl_congr {S : Type} {p p' : S → P} (h : p = p') (hp hp') : cl p hp = cl p' hp' := by
    subst h
    rfl
  have hcl_mat {S S' : Type} (p : S → P) (hp) (b : S' → L1 S) (hb) :
      mapCoh (C.mat b hb) (cl p hp) =
        cl (fun s ↦ mulRow (b s) p) (exists_norm_mulRow_le hb hp) := by
    rw [mapCoh_mapCoh, mat_comp_mat]
  have hcl_add {S : Type} (p p' : S → P) (hp hp' h) :
      cl p hp + cl p' hp' = cl (fun s ↦ p s + p' s) h := by
    rw [← mapCoh_add_hom, C.mat_add p p' hp hp' h]
  -- Every class with values in bounded sequences is attached to a bounded sequence of `P`.
  let e (t : T) (n : ℕ) : P := pick (fun n ↦ (t, n)) (fun _ ↦ (r t : ℂ)) n
  have he (t : T) (n : ℕ) : ‖e t n‖ ≤ r t := by
    rw [norm_pick, Complex.norm_real, Real.norm_of_nonneg (hr t).le]
  have hcl_e (t : T) : cl (e t) ⟨r t, he t⟩ = t := by
    refine Eq.trans ?_ (hβ t)
    exact congrArg (fun ψ ↦ mapCoh ψ β) (C.reindex_eq_mat _ _ _ _).symm
  -- The sequences in the unit ball of `P` with trivial class.
  let T₁ := {k : ℕ → P // ∃ h : ∀ n, ‖k n‖ ≤ 1, cl k ⟨1, h⟩ = 0}
  let κ (s : T₁ × ℕ) : P := s.1.1 s.2
  have hκ (s : T₁ × ℕ) : ‖κ s‖ ≤ 1 := s.1.2.choose s.2
  obtain ⟨ε, hε, hzero⟩ := C.exists_scaling_eq_zero (T := T₁) hC (cl κ ⟨1, hκ⟩) fun k ↦ by
    rw [C.reindex_eq_mat _ _ _ ⟨1, fun n ↦ by rw [norm_pick, norm_one]⟩, hcl_mat]
    refine Eq.trans (hcl_congr (funext fun n ↦ ?_) _ ⟨1, k.2.choose⟩) k.2.choose_spec
    rw [mulRow_pick, one_smul]
  let a (s : T₁ × ℕ) : P := (ε s.1 : ℂ) • κ s
  have ha (s : T₁ × ℕ) : ‖a s‖ ≤ 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (hε s.1).1.le]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hε s.1).2).trans (hκ s)
  have hcl_a : cl a ⟨1, ha⟩ = 0 := by
    refine Eq.trans ?_ hzero
    rw [C.reindex_eq_mat _ _ _ ⟨1, fun s ↦ by
      rw [norm_pick, Complex.norm_real, Real.norm_of_nonneg (hε s.1).1.le]
      exact (hε s.1).2⟩, hcl_mat]
    exact hcl_congr (funext fun s ↦ (mulRow_pick id (fun s ↦ (ε s.1 : ℂ)) κ s).symm) _ _
  -- The operator whose image consists of elements with trivial class.
  let ρ : L1 (T₁ × ℕ) →L[ℂ] P := LinearMap.mkContinuous
    { toFun := fun u ↦ mulRow u a
      map_add' := fun u v ↦ by
        rw [mulRow, mulRow, mulRow, ← (summable_mulRow u ⟨1, ha⟩).tsum_add
          (summable_mulRow v ⟨1, ha⟩)]
        exact tsum_congr fun s ↦ add_smul _ _ _
      map_smul' := fun c u ↦ by
        rw [mulRow, mulRow, RingHom.id_apply, ← (summable_mulRow u ⟨1, ha⟩).tsum_const_smul]
        exact tsum_congr fun s ↦ mul_smul _ _ _ } 1
    fun u ↦ (norm_mulRow_le u ha).trans_eq (mul_comm _ _)
  have hρ (u : L1 (T₁ × ℕ)) : ρ u = mulRow u a := rfl
  have hclρ (u : L1 (T₁ × ℕ)) : cl (fun _ : Unit ↦ ρ u) ⟨_, fun _ ↦ le_rfl⟩ = 0 := by
    have h₁ := hcl_mat a ⟨1, ha⟩ (fun _ : Unit ↦ u) ⟨_, fun _ ↦ le_rfl⟩
    rw [hcl_a, mapCoh_zero] at h₁
    exact h₁.symm
  let φ : Ultrafilter ℕ := Ultrafilter.of atTop
  have hφ : (φ : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  -- The value at `0` of a constant sequence.
  have hconst {S : Type} (x : Coh ⊤ (C.bounded Unit ⊤) q) (hp) (hp') :
      mapCoh (C.mat (pick (fun _ : S ↦ (0 : ℕ)) fun _ ↦ 1) hp) (mapCoh C.const x) =
        mapCoh (C.mat (pick (fun _ : S ↦ ()) fun _ ↦ 1) hp') x := by
    rw [mapCoh_mapCoh]
    refine congrArg (fun ψ ↦ mapCoh ψ x) (C.hom_ext_fam _ _ fun U t i p hp ↦ ?_)
    obtain ⟨s, j⟩ := i
    refine (C.fam_act _ _ _ (C.const.val.app (op U) t) s j p).trans
      (Eq.trans ?_ (C.fam_act _ _ _ t s j p).symm)
    rw [pair_pick, pair_pick, fam_const]
  have hone {S : Type} (s : S) (f : S → ℕ) : ‖pick f (fun _ ↦ 1) s‖ ≤ 1 := by
    rw [norm_pick, norm_one]
  have hone' {S : Type} (s : S) : ‖pick (fun _ : S ↦ ()) (fun _ ↦ 1) s‖ ≤ 1 := by
    rw [norm_pick, norm_one]
  have hfin : FiniteDimensional ℂ (P ⧸ LinearMap.range (ρ : L1 (T₁ × ℕ) →ₗ[ℂ] P)) := by
    refine MathlibExt.Analysis.FunctionalAnalysis.finiteDimensional_quotient_range_of_sequences ρ
      φ hφ fun b hb ↦ ?_
    obtain ⟨h, c, hc, ⟨B, hB⟩, τ, hτ⟩ := C.exists_limit_decomposition hφ hC (cl b ⟨1, hb⟩)
    let t₀ : T := mapCoh C.const h
    let p₀ : P := e t₀ 0
    -- The two summands are attached to sequences in `P`.
    have h₁ : cl (fun _ : ℕ ↦ p₀) ⟨_, fun _ ↦ le_rfl⟩ = t₀ := by
      have h₂ := hcl_mat (e t₀) ⟨r t₀, he t₀⟩ (pick (fun _ : ℕ ↦ 0) fun _ ↦ 1)
        ⟨1, fun n ↦ hone n _⟩
      rw [hcl_e, hconst h _ ⟨1, hone'⟩, ← C.const_eq_mat] at h₂
      refine Eq.trans (hcl_congr (funext fun n ↦ ?_) _ _) h₂.symm
      rw [mulRow_pick, one_smul]
    have hce (n : ℕ) : ‖(c n : ℂ) • e τ n‖ ≤ B * r τ := by
      rw [norm_smul]
      exact mul_le_mul (hB n) (he τ n) (norm_nonneg _) ((norm_nonneg _).trans (hB n))
    have h₂ : cl (fun n ↦ (c n : ℂ) • e τ n) ⟨_, hce⟩ =
        mapCoh (C.reindex (Q := ⊤) (Q' := ⊤) id (fun n ↦ (c n : ℂ)) ⟨B, hB⟩
          fun _ _ _ ↦ trivial) τ := by
      have h₃ := hcl_mat (e τ) ⟨r τ, he τ⟩ (pick id fun n ↦ (c n : ℂ))
        ⟨B, fun n ↦ by rw [norm_pick]; exact hB n⟩
      rw [hcl_e] at h₃
      rw [C.reindex_eq_mat _ _ _ ⟨B, fun n ↦ by rw [norm_pick]; exact hB n⟩, h₃]
      exact hcl_congr (funext fun n ↦ (mulRow_pick id (fun n ↦ (c n : ℂ)) (e τ) n).symm) _ _
    -- The remaining sequence has trivial class.
    let k₀ (n : ℕ) : P := b n - (p₀ + (c n : ℂ) • e τ n)
    let M : ℝ := 1 + (‖p₀‖ + B * r τ)
    have hk₀ (n : ℕ) : ‖k₀ n‖ ≤ M :=
      (norm_sub_le _ _).trans (add_le_add (hb n) ((norm_add_le _ _).trans
        (add_le_add_right (hce n) _)))
    have hM : 0 < M := by
      have : 0 ≤ B * r τ := (norm_nonneg _).trans (hce 0)
      positivity
    have h₃ : cl k₀ ⟨M, hk₀⟩ = 0 := by
      have h₄ := hcl_add (fun _ : ℕ ↦ p₀) (fun n ↦ (c n : ℂ) • e τ n) ⟨_, fun _ ↦ le_rfl⟩ ⟨_, hce⟩
        ⟨‖p₀‖ + B * r τ, fun n ↦ (norm_add_le _ _).trans (add_le_add_right (hce n) _)⟩
      have h₅ := hcl_add k₀ (fun n ↦ p₀ + (c n : ℂ) • e τ n) ⟨M, hk₀⟩
        ⟨‖p₀‖ + B * r τ, fun n ↦ (norm_add_le _ _).trans (add_le_add_right (hce n) _)⟩
        ⟨1, fun n ↦ by
          rw [sub_add_cancel]
          exact hb n⟩
      have h₆ : cl (fun n ↦ k₀ n + (p₀ + (c n : ℂ) • e τ n)) ⟨1, fun n ↦ by
          rw [sub_add_cancel]
          exact hb n⟩ = cl b ⟨1, hb⟩ := hcl_congr (funext fun n ↦ sub_add_cancel _ _) _ _
      rw [h₆, hτ, ← h₄, h₁, h₂] at h₅
      exact add_eq_right.1 h₅
    let k (n : ℕ) : P := ((M⁻¹ : ℝ) : ℂ) • k₀ n
    have hk (n : ℕ) : ‖k n‖ ≤ 1 := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_pos.2 hM).le,
        inv_mul_le_one₀ hM]
      exact hk₀ n
    have h₄ : cl k ⟨1, hk⟩ = 0 := by
      have h₅ := hcl_mat k₀ ⟨M, hk₀⟩ (pick id fun _ ↦ ((M⁻¹ : ℝ) : ℂ))
        ⟨_, fun n ↦ by rw [norm_pick]⟩
      rw [h₃, mapCoh_zero] at h₅
      refine Eq.trans (hcl_congr (funext fun n ↦ ?_) _ _) h₅.symm
      exact (mulRow_pick id (fun _ ↦ ((M⁻¹ : ℝ) : ℂ)) k₀ n).symm
    let kT : T₁ := ⟨k, hk, h₄⟩
    have hεk := (hε kT).1
    refine ⟨p₀, pick (fun n ↦ (kT, n)) fun _ ↦ ((M / ε kT : ℝ) : ℂ), fun n ↦ (c n : ℂ), e τ,
      max (M / ε kT) (r τ), fun n ↦ ?_, fun n ↦ (he τ n).trans (le_max_right _ _), ?_, fun n ↦ ?_⟩
    · rw [norm_pick, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact le_max_left _ _
    · have h₅ := (Complex.continuous_ofReal.tendsto 0).comp hc
      rwa [Complex.ofReal_zero] at h₅
    · have h₅ : ρ (pick (fun n ↦ (kT, n)) (fun _ ↦ ((M / ε kT : ℝ) : ℂ)) n) = k₀ n := by
        rw [hρ, mulRow_pick]
        change ((M / ε kT : ℝ) : ℂ) • (ε kT : ℂ) • ((M⁻¹ : ℝ) : ℂ) • k₀ n = k₀ n
        rw [smul_smul, smul_smul, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
        have h₆ : M / ε kT * ε kT * M⁻¹ = 1 := by
          field_simp
        rw [h₆, Complex.ofReal_one, one_smul]
      rw [h₅]
      change b n = p₀ + (b n - (p₀ + (c n : ℂ) • e τ n)) + (c n : ℂ) • e τ n
      abel
  -- Representatives of generators of the quotient give generators of the cohomology.
  obtain ⟨n, v, hv⟩ := Module.Finite.exists_fin (R := ℂ)
    (M := P ⧸ LinearMap.range (ρ : L1 (T₁ × ℕ) →ₗ[ℂ] P))
  choose p hp using fun i ↦ Submodule.mkQ_surjective _ (v i)
  let Λ : P →+ Coh ⊤ (C.bounded Unit ⊤) q :=
    AddMonoidHom.mk' (fun p ↦ cl (fun _ : Unit ↦ p) ⟨_, fun _ ↦ le_rfl⟩) fun p p' ↦
      (hcl_add _ _ _ _ _).symm
  have hΛsmul (c : ℂ) (p : P) : Λ (c • p) = mapCoh (C.reindex (Q := ⊤) (Q' := ⊤) id (fun _ ↦ c)
      ⟨_, fun _ ↦ le_rfl⟩ fun _ _ _ ↦ trivial) (Λ p) := by
    have h₁ := hcl_mat (fun _ : Unit ↦ p) ⟨_, fun _ ↦ le_rfl⟩ (pick id fun _ ↦ c)
      ⟨_, fun n ↦ by rw [norm_pick]⟩
    rw [C.reindex_eq_mat _ _ _ ⟨_, fun n ↦ by rw [norm_pick]⟩]
    refine Eq.trans (hcl_congr (funext fun n ↦ ?_) _ _) h₁.symm
    exact (mulRow_pick id (fun _ ↦ c) (fun _ : Unit ↦ p) n).symm
  refine ⟨n, fun i ↦ Λ (p i), fun x ↦ ?_⟩
  let t₀ : T := mapCoh C.const x
  have hx : x = Λ (e t₀ 0) := by
    have h₂ := hcl_mat (e t₀) ⟨r t₀, he t₀⟩ (pick (fun _ : Unit ↦ 0) fun _ ↦ 1)
      ⟨1, fun n ↦ hone n _⟩
    rw [hcl_e, hconst x _ ⟨1, hone'⟩] at h₂
    have h₃ : C.mat (pick (fun _ : Unit ↦ ()) fun _ ↦ 1) ⟨1, hone'⟩ = 𝟙 _ :=
      C.hom_ext_fam _ _ fun U t i p hp ↦ by
        obtain ⟨s, j⟩ := i
        refine (C.fam_act _ _ _ t s j p).trans ?_
        rw [pair_pick, one_mul]
        rfl
    rw [h₃, mapCoh_id] at h₂
    refine h₂.trans (hcl_congr (funext fun n ↦ ?_) _ _)
    rw [mulRow_pick, one_smul]
  have hmem : (LinearMap.range (ρ : L1 (T₁ × ℕ) →ₗ[ℂ] P)).mkQ (e t₀ 0) ∈
      Submodule.span ℂ (Set.range v) := by
    rw [hv]
    trivial
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hmem
  obtain ⟨u, hu⟩ : e t₀ 0 - ∑ i, c i • p i ∈ LinearMap.range (ρ : L1 (T₁ × ℕ) →ₗ[ℂ] P) := by
    rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub, map_sum, ← hc, sub_eq_zero]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, hp]
  refine ⟨c, ?_⟩
  have h₁ : e t₀ 0 = ρ u + ∑ i, c i • p i := by
    have h₂ : ρ u = e t₀ 0 - ∑ i, c i • p i := hu
    rw [h₂, sub_add_cancel]
  rw [hx, h₁, map_add, map_sum, show Λ (ρ u) = 0 from hclρ u, zero_add]
  exact Finset.sum_congr rfl fun i _ ↦ hΛsmul _ _

end Finiteness

end Cocycle

end MathlibExt.AlgebraicGeometry.AnalyticBoundedFamilies
