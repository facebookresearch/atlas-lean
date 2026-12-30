/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.CoherentEuler.Cohomology
public import MathlibExt.AlgebraicGeometry.SchemeModuleLinear
public import MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
public import MathlibExt.AlgebraicGeometry.SphericalTwists.FlatBaseChange
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear

/-!
# Euler characteristics of sheaves of modules on schemes over a field

Let `f : X ⟶ Spec K` be a scheme over a field `K` and `F` a sheaf of modules on `X`. The space
`H f F n` is the cohomology of `F` in degree `n`, as a `K`-vector space. The condition `FinCoh f F`
says that all these spaces are finite-dimensional and that almost all of them are zero. In this
case, `chi f F` is the alternating sum of their dimensions.

* `FinCoh.of_X₁_X₃`, `FinCoh.of_X₂_X₃`: finiteness of two terms gives finiteness of the third.
* `chi_add`: the Euler characteristic is additive in short exact sequences.
* `nonempty_pushforward_equiv`: a sheaf without higher cohomology over the preimages of the affine
  open subsets has the same cohomology as its direct image.
-/

set_option autoImplicit false
@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace AlgebraicGeometry
open CategoryTheory.Abelian

namespace MathlibExt.AlgebraicGeometry.ModulesCohomology

open CoherentCurveLinearSeries FlasqueModules SectionExt FlatBaseChange

universe u

variable {X : Scheme.{u}} {K : Type u} [Field K] (f : X ⟶ Spec (.of K))

-- The `K`-linear structure on sheaves of modules given by the structure morphism.
@[instance_reducible]
def linearOf : Linear K X.Modules := SchemeModuleLinear.modulesLinear K (Over.mk f)

/-- **Cohomology of a sheaf of modules on a scheme over a field.** Let `f : X ⟶ Spec K` be a
morphism of schemes with `K` a field, `F` a sheaf of modules on `X` and `n` a natural number. The
cohomology of `F` in degree `n` is the group `Extⁿ(Zf ⊤, F)` in the category of sheaves of modules
on `X`, where `Zf ⊤` is the sheaf of modules that represents the global sections. It is a vector
space over `K` through `f`. -/
def H (_f : X ⟶ Spec (.of K)) (F : X.Modules) (n : ℕ) : Type u := HOn (⊤ : X.Opens) F n

instance instAddCommGroupH (F : X.Modules) (n : ℕ) : AddCommGroup (H f F n) :=
  inferInstanceAs (AddCommGroup (HOn (⊤ : X.Opens) F n))

instance instModuleH (F : X.Modules) (n : ℕ) : Module K (H f F n) :=
  letI := linearOf f
  inferInstanceAs (Module K (Ext (Zf (⊤ : X.Opens)) F n))

variable {f}

/-- **Linear map on cohomology induced by a morphism.** Let `f : X ⟶ Spec K` be a morphism of
schemes with `K` a field, and `φ : F ⟶ G` a morphism of sheaves of modules on `X`. The `K`-linear
map induced by `φ` from the cohomology of `F` in degree `n` (`H`) to that of `G`. -/
def H.map {F G : X.Modules} (φ : F ⟶ G) (n : ℕ) : H f F n →ₗ[K] H f G n where
  toFun x := Ext.comp (X := Zf (⊤ : X.Opens)) x (Ext.mk₀ φ) (add_zero n)
  map_add' x y := Ext.add_comp _ _ _ _
  map_smul' c x := by
    let _ := linearOf f
    exact Ext.smul_comp (R := K) _ _ _ _

-- The connecting map.
private def H.δ {S : ShortComplex X.Modules} (hS : S.ShortExact) (n : ℕ) :
    H f S.X₃ n →ₗ[K] H f S.X₁ (n + 1) where
  toFun x := Ext.comp (X := Zf (⊤ : X.Opens)) x hS.extClass rfl
  map_add' x y := Ext.add_comp _ _ _ _
  map_smul' c x := by
    let _ := linearOf f
    exact Ext.smul_comp (R := K) _ _ _ _

private theorem H.exact₂ {S : ShortComplex X.Modules} (hS : S.ShortExact) (n : ℕ) :
    Function.Exact (H.map (f := f) S.f n) (H.map (f := f) S.g n) := by
  intro x
  constructor
  · exact Ext.covariant_sequence_exact₂ _ hS x
  · have h (y : HOn (⊤ : X.Opens) S.X₁ n) :
        (y.comp (Ext.mk₀ S.f) (add_zero n)).comp (Ext.mk₀ S.g) (add_zero n) = 0 := by
      rw [Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, S.zero, Ext.mk₀_zero,
        Ext.comp_zero]
    rintro ⟨y, rfl⟩
    exact h y

private theorem H.exact₃ {S : ShortComplex X.Modules} (hS : S.ShortExact) (n : ℕ) :
    Function.Exact (H.map (f := f) S.g n) (H.δ (f := f) hS n) := by
  intro x
  constructor
  · exact Ext.covariant_sequence_exact₃ _ hS x rfl
  · have h (y : HOn (⊤ : X.Opens) S.X₂ n) :
        (y.comp (Ext.mk₀ S.g) (add_zero n)).comp hS.extClass rfl = 0 := by
      rw [Ext.comp_assoc_of_second_deg_zero, ShortComplex.ShortExact.comp_extClass,
        Ext.comp_zero]
    rintro ⟨y, rfl⟩
    exact h y

private theorem H.exact₁ {S : ShortComplex X.Modules} (hS : S.ShortExact) (n : ℕ) :
    Function.Exact (H.δ (f := f) hS n) (H.map (f := f) S.f (n + 1)) := by
  intro x
  constructor
  · exact fun h ↦ Ext.covariant_sequence_exact₁ _ hS x h rfl
  · have h (y : HOn (⊤ : X.Opens) S.X₃ n) :
        (y.comp hS.extClass rfl).comp (Ext.mk₀ S.f) (add_zero (n + 1)) = 0 := by
      rw [Ext.comp_assoc_of_third_deg_zero, ShortComplex.ShortExact.extClass_comp,
        Ext.comp_zero]
    rintro ⟨y, rfl⟩
    exact h y

private theorem H.map_zero_injective {S : ShortComplex X.Modules} (hS : S.ShortExact) :
    Function.Injective (H.map (f := f) S.f 0) := by
  have := hS.mono_f
  exact Ext.postcomp_mk₀_injective_of_mono _ S.f

private theorem H.map_id (F : X.Modules) (n : ℕ) : H.map (f := f) (𝟙 F) n = LinearMap.id := by
  ext x
  exact Ext.comp_mk₀_id x

theorem H.subsingleton_of_isZero {F : X.Modules} (hF : IsZero F) (n : ℕ) :
    Subsingleton (H f F n) := by
  refine subsingleton_of_forall_eq 0 fun x ↦ ?_
  have h₁ := LinearMap.congr_fun (H.map_id (f := f) F n) x
  rw [(IsZero.iff_id_eq_zero F).1 hF] at h₁
  refine h₁.symm.trans ?_
  exact (congrArg (fun e ↦ Ext.comp (X := Zf (⊤ : X.Opens)) x e (add_zero n))
    (Ext.mk₀_zero _ _)).trans (Ext.comp_zero _ _ _ _ _)

private theorem H.map_comp {F G E : X.Modules} (φ : F ⟶ G) (ψ : G ⟶ E) (n : ℕ) :
    H.map (f := f) (φ ≫ ψ) n = H.map ψ n ∘ₗ H.map φ n := by
  have h (x : HOn (⊤ : X.Opens) F n) : x.comp (Ext.mk₀ (φ ≫ ψ)) (add_zero n) =
      (x.comp (Ext.mk₀ φ) (add_zero n)).comp (Ext.mk₀ ψ) (add_zero n) := by
    rw [Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀]
  exact LinearMap.ext h

-- Isomorphic sheaves have isomorphic cohomology.
private def H.congr {F G : X.Modules} (e : F ≅ G) (n : ℕ) : H f F n ≃ₗ[K] H f G n :=
  LinearEquiv.ofLinearMap (H.map e.hom n) (H.map e.inv n)
    (by rw [← H.map_comp, e.inv_hom_id, H.map_id]) (by rw [← H.map_comp, e.hom_inv_id, H.map_id])

variable (f)

-- Global sections as a `K`-vector space.
abbrev Sec (F : X.Modules) : ModuleCat.{u} K := (sectionsFunctor f).obj F

theorem app_smul_hom {F G : X.Modules} (c : K) (φ : F ⟶ G) (s : Γ(F, ⊤)) :
    letI := linearOf f
    (c • φ).app ⊤ s = globalScalarMap f c • φ.app ⊤ s := by
  have h₁ : SchemeModuleLinear.baseRingToSections K (Over.mk f) (op ⊤) c =
      globalScalarMap f c := by
    change (X.presheaf.map (⊤ : X.Opens).leTop.op) (globalScalarMap f c) = _
    rw [Subsingleton.elim (⊤ : X.Opens).leTop (𝟙 _), op_id, CategoryTheory.Functor.map_id]
    rfl
  rw [← h₁]
  exact φ.app_smul (SchemeModuleLinear.baseRingToSections K (Over.mk f) (op ⊤) c) s

-- `H⁰` is the space of global sections.
def H.zeroEquiv (F : X.Modules) : H f F 0 ≃ₗ[K] Sec f F where
  toFun := secAdd ⊤ F
  invFun := (secAdd ⊤ F).symm
  left_inv := (secAdd ⊤ F).left_inv
  right_inv := (secAdd ⊤ F).right_inv
  map_add' := (secAdd ⊤ F).map_add
  map_smul' c x := by
    let _ := linearOf f
    have h (c : K) (x : HOn (⊤ : X.Opens) F 0) :
        secAdd ⊤ F (c • x) = globalScalarMap f c • secAdd ⊤ F x := by
      have h₁ : Ext.addEquiv₀ (c • x) = c • Ext.addEquiv₀ x :=
        (Ext.linearEquiv₀ (R := K)).map_smul c x
      change secEquiv ⊤ F (Ext.addEquiv₀ (c • x)) =
        globalScalarMap f c • secEquiv ⊤ F (Ext.addEquiv₀ x)
      rw [h₁, secEquiv_eq, secEquiv_eq]
      exact app_smul_hom f c _ _
    exact h c x

/-! ### Finiteness and Euler characteristics -/

private theorem finite_of_exact {A B C : Type*} [AddCommGroup A] [Module K A] [AddCommGroup B]
    [Module K B] [AddCommGroup C] [Module K C] {a : A →ₗ[K] B} {b : B →ₗ[K] C}
    (h : Function.Exact a b) [Module.Finite K A] [Module.Finite K C] : Module.Finite K B := by
  have h₁ : Module.Finite K (LinearMap.range b) := inferInstance
  have h₂ : Module.Finite K (B ⧸ LinearMap.ker b) :=
    Module.Finite.equiv b.quotKerEquivRange.symm
  have h₃ : Module.Finite K (LinearMap.ker b) := by
    rw [LinearMap.exact_iff.1 h]
    infer_instance
  exact Module.Finite.of_submodule_quotient (LinearMap.ker b)

/-- **Finite-dimensional cohomology.** Let `f : X ⟶ Spec K` be a morphism of schemes with `K` a
field and `F` a sheaf of modules on `X`. The statement that the cohomology spaces of `F` (`H`) are
finite-dimensional over `K` in every degree and zero in all large degrees. -/
def FinCoh (F : X.Modules) : Prop :=
  (∀ n, Module.Finite K (H f F n)) ∧ ∃ N, ∀ n ≥ N, Subsingleton (H f F n)

/-- **Euler characteristic of a sheaf of modules.** Let `f : X ⟶ Spec K` be a morphism of schemes
with `K` a field and `F` a sheaf of modules on `X`. The Euler characteristic of `F` is the sum over
the natural numbers `n` of `(-1) ^ n` times the dimension over `K` of the cohomology of `F` in
degree `n` (`H`). A space of infinite dimension counts as zero in this sum, and the sum is zero by
convention if infinitely many of its terms are nonzero. -/
def chi (F : X.Modules) : ℤ :=
  ∑ᶠ n : ℕ, (-1 : ℤ) ^ n * (Module.finrank K (H f F n) : ℤ)

variable {f}

theorem chi_eq_sum {F : X.Modules} {N : ℕ} (hN : ∀ n ≥ N, Subsingleton (H f F n)) :
    chi f F = ∑ n ∈ Finset.range N, (-1 : ℤ) ^ n * (Module.finrank K (H f F n) : ℤ) := by
  refine finsum_eq_sum_of_support_subset _ fun n hn ↦ ?_
  simp only [Finset.coe_range, Set.mem_Iio]
  by_contra h
  have := hN n (not_lt.1 h)
  exact hn (by simp [Module.finrank_zero_of_subsingleton])

theorem chi_congr {F G : X.Modules} (e : F ≅ G) : chi f F = chi f G :=
  finsum_congr fun n ↦ by rw [(H.congr e n).finrank_eq]

theorem FinCoh.congr {F G : X.Modules} (e : F ≅ G) (h : FinCoh f F) : FinCoh f G := by
  obtain ⟨h₁, N, hN⟩ := h
  refine ⟨fun n ↦ ?_, N, fun n hn ↦ ?_⟩
  · have := h₁ n
    exact Module.Finite.equiv (H.congr e n)
  · have := hN n hn
    exact (H.congr (f := f) e n).symm.toEquiv.subsingleton

theorem FinCoh.of_X₁_X₃ {S : ShortComplex X.Modules} (hS : S.ShortExact)
    (h₁ : FinCoh f S.X₁) (h₃ : FinCoh f S.X₃) : FinCoh f S.X₂ := by
  obtain ⟨h₁, N₁, hN₁⟩ := h₁
  obtain ⟨h₃, N₃, hN₃⟩ := h₃
  refine ⟨fun n ↦ ?_, max N₁ N₃, fun n hn ↦ ?_⟩
  · have := h₁ n
    have := h₃ n
    exact finite_of_exact (H.exact₂ hS n)
  · have := hN₁ n (le_of_max_le_left hn)
    have := hN₃ n (le_of_max_le_right hn)
    refine subsingleton_of_forall_eq 0 fun x ↦ ?_
    obtain ⟨y, rfl⟩ := (H.exact₂ hS n x).1 (Subsingleton.elim _ _)
    rw [Subsingleton.elim y 0, map_zero]

theorem FinCoh.of_X₂_X₃ {S : ShortComplex X.Modules} (hS : S.ShortExact)
    (h₂ : FinCoh f S.X₂) (h₃ : FinCoh f S.X₃) : FinCoh f S.X₁ := by
  obtain ⟨h₂, N₂, hN₂⟩ := h₂
  obtain ⟨h₃, N₃, hN₃⟩ := h₃
  refine ⟨fun n ↦ ?_, max N₂ N₃ + 1, fun n hn ↦ ?_⟩
  · obtain _ | n := n
    · have := h₂ 0
      exact Module.Finite.of_injective _ (H.map_zero_injective hS)
    · have := h₂ (n + 1)
      have := h₃ n
      exact finite_of_exact (H.exact₁ hS n)
  · obtain _ | n := n
    · omega
    have := hN₂ (n + 1) (by omega)
    have := hN₃ n (by omega)
    refine subsingleton_of_forall_eq 0 fun x ↦ ?_
    obtain ⟨y, rfl⟩ := (H.exact₁ hS n x).1 (Subsingleton.elim _ _)
    rw [Subsingleton.elim y 0, map_zero]

private theorem alternating_sum (a b c R : ℕ → ℤ) (h : ∀ n, b n = a n + c n - R n - R (n + 1))
    (N : ℕ) :
    ∑ n ∈ Finset.range N, (-1 : ℤ) ^ n * b n = ∑ n ∈ Finset.range N, (-1 : ℤ) ^ n * a n +
      ∑ n ∈ Finset.range N, (-1 : ℤ) ^ n * c n - (R 0 - (-1 : ℤ) ^ N * R N) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih, h]
    ring

/-- **Additivity of the Euler characteristic.** Let `f : X ⟶ Spec K` be a morphism of schemes with
`K` a field and `0 → F₁ → F₂ → F₃ → 0` a short exact sequence of sheaves of modules on `X`. If the
cohomology of each of the three sheaves is finite-dimensional in every degree and zero in all large
degrees (`FinCoh`), then the Euler characteristic (`chi`) of `F₂` is the sum of those of `F₁` and
`F₃`. -/
theorem chi_add {S : ShortComplex X.Modules} (hS : S.ShortExact)
    (h₁ : FinCoh f S.X₁) (h₂ : FinCoh f S.X₂) (h₃ : FinCoh f S.X₃) :
    chi f S.X₂ = chi f S.X₁ + chi f S.X₃ := by
  obtain ⟨h₁, N₁, hN₁⟩ := h₁
  obtain ⟨h₂, N₂, hN₂⟩ := h₂
  obtain ⟨h₃, N₃, hN₃⟩ := h₃
  let N := max N₁ (max N₂ N₃)
  rw [chi_eq_sum (N := N) fun n hn ↦ hN₁ n (by omega),
    chi_eq_sum (N := N) fun n hn ↦ hN₂ n (by omega),
    chi_eq_sum (N := N) fun n hn ↦ hN₃ n (by omega)]
  let R : ℕ → ℤ := fun n ↦ match n with
    | 0 => 0
    | n + 1 => (Module.finrank K (LinearMap.range (H.δ (f := f) hS n)) : ℤ)
  have hR : R N = 0 := by
    rcases hN : N with _ | m
    · rfl
    · have := hN₁ (m + 1) (by omega)
      have : Subsingleton (LinearMap.range (H.δ (f := f) hS m)) := inferInstance
      simp only [R]
      rw [Module.finrank_zero_of_subsingleton, Nat.cast_zero]
  rw [alternating_sum (fun n ↦ (Module.finrank K (H f S.X₁ n) : ℤ))
    (fun n ↦ (Module.finrank K (H f S.X₂ n) : ℤ)) (fun n ↦ (Module.finrank K (H f S.X₃ n) : ℤ))
    R ?_ N, hR]
  · simp [R]
  · intro n
    have := h₁ n
    have := h₂ n
    have := h₃ n
    have e₁ := (H.map (f := f) S.f n).finrank_range_add_finrank_ker
    have e₂ := (H.map (f := f) S.g n).finrank_range_add_finrank_ker
    have e₃ := (H.δ (f := f) hS n).finrank_range_add_finrank_ker
    rw [LinearMap.exact_iff.1 (H.exact₂ hS n)] at e₂
    rw [LinearMap.exact_iff.1 (H.exact₃ hS n)] at e₃
    have e₄ : (Module.finrank K (LinearMap.ker (H.map (f := f) S.f n)) : ℤ) = R n := by
      obtain _ | n := n
      · rw [LinearMap.ker_eq_bot.2 (H.map_zero_injective hS)]
        simp [R]
      · rw [LinearMap.exact_iff.1 (H.exact₁ hS n)]
    have e₅ : R (n + 1) = (Module.finrank K (LinearMap.range (H.δ (f := f) hS n)) : ℤ) := rfl
    rw [← e₄, e₅, ← e₁, ← e₂, ← e₃]
    push_cast
    ring

/-! ### Acyclic middle terms -/

variable (f) in
-- Dimension shift along a short exact sequence with acyclic middle term.
private def H.shift {S : ShortComplex X.Modules} (hS : S.ShortExact)
    (h : ∀ n, Subsingleton (H f S.X₂ (n + 1))) (n : ℕ) :
    H f S.X₃ (n + 1) ≃ₗ[K] H f S.X₁ (n + 2) :=
  LinearEquiv.ofBijective (H.δ hS (n + 1)) (by
    have := h n
    have := h (n + 1)
    constructor
    · rw [← LinearMap.ker_eq_bot, LinearMap.exact_iff.1 (H.exact₃ hS (n + 1)),
        LinearMap.range_eq_bot]
      exact LinearMap.ext fun x ↦ by rw [Subsingleton.elim x 0, map_zero, map_zero]
    · intro x
      exact (H.exact₁ hS (n + 1) x).1 (Subsingleton.elim _ _))

private theorem H.zeroEquiv_map {F G : X.Modules} (φ : F ⟶ G) (x : H f F 0) :
    H.zeroEquiv f G (H.map φ 0 x) = (sectionsFunctor f).map φ (H.zeroEquiv f F x) := by
  have h (x : HOn (⊤ : X.Opens) F 0) :
      secAdd ⊤ G (x.comp (Ext.mk₀ φ) (add_zero 0)) = φ.app ⊤ (secAdd ⊤ F x) := by
    obtain ⟨α, rfl⟩ := (Ext.mk₀_bijective _ _).2 x
    rw [Ext.mk₀_comp_mk₀, secAdd_mk₀, secAdd_mk₀, secEquiv_comp]
  exact h x

variable (f) in
-- The first cohomology as a cokernel on global sections.
private def H.oneEquiv {S : ShortComplex X.Modules} (hS : S.ShortExact)
    (h : Subsingleton (H f S.X₂ 1)) :
    (Sec f S.X₃ ⧸ LinearMap.range ((sectionsFunctor f).map S.g).hom) ≃ₗ[K] H f S.X₁ 1 :=
  (Submodule.Quotient.equiv _ (LinearMap.ker (H.δ (f := f) hS 0)) (H.zeroEquiv f S.X₃).symm (by
    rw [LinearMap.exact_iff.1 (H.exact₃ hS 0)]
    ext x
    constructor
    · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
      refine ⟨(H.zeroEquiv f S.X₂).symm y, (H.zeroEquiv f S.X₃).injective ?_⟩
      rw [H.zeroEquiv_map]
      erw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    · rintro ⟨y, rfl⟩
      refine ⟨_, ⟨H.zeroEquiv f S.X₂ y, rfl⟩, ?_⟩
      erw [← H.zeroEquiv_map, LinearEquiv.symm_apply_apply])).trans
  ((H.δ (f := f) hS 0).quotKerEquivOfSurjective fun x ↦
    (H.exact₁ hS 0 x).1 (Subsingleton.elim _ _))

/-! ### Cohomology of a direct image -/

section Pushforward

variable {X' : Scheme.{u}} (π : X' ⟶ X)

private theorem flq_pushforward {F : X'.Modules} (hF : flq X' F) :
    flq X ((Scheme.Modules.pushforward π).obj F) := fun _ _ i ↦ hF (π.preimage_mono i)

-- Direct image preserves short exact sequences whose kernel has no first cohomology over the
-- preimages of affine open subsets.
theorem shortExact_pushforward {S : ShortComplex X'.Modules} (hS : S.ShortExact)
    (h : ∀ U : X.Opens, IsAffineOpen U → Van 1 (π ⁻¹ᵁ U) S.X₁) :
    (S.map (Scheme.Modules.pushforward π)).ShortExact := by
  have := hS.mono_f
  have hl : PreservesLimits (Scheme.Modules.pushforward π) :=
    (Scheme.Modules.pullbackPushforwardAdjunction π).rightAdjoint_preservesLimits
  have hl' : PreservesFiniteLimits (Scheme.Modules.pushforward π) :=
    PreservesLimits.preservesFiniteLimits _
  exact
    { exact := hS.exact.map_of_mono_of_preservesKernel _ inferInstance inferInstance
      mono_f := inferInstanceAs (Mono ((Scheme.Modules.pushforward π).map S.f))
      epi_g := by
        refine (Scheme.Modules.Hom.epi_iff_locallySurjective _).2 fun V s x hx ↦ ?_
        obtain ⟨_, ⟨U, hU, rfl⟩, hxU, hUV⟩ :=
          X.isBasis_affineOpens.exists_subset_of_mem_open (a := x) hx V.isOpen
        obtain ⟨t, ht⟩ := surjective_of_van hS (h U hU)
          (((Scheme.Modules.pushforward π).obj S.X₃).presheaf.map (homOfLE hUV).op s)
        exact ⟨U, hUV, hxU, t, ht⟩ }

-- The global sections of a direct image.
private def secPushforwardEquiv (F : X'.Modules) :
    Sec f ((Scheme.Modules.pushforward π).obj F) ≃ₗ[K] Sec (π ≫ f) F where
  toFun s := s
  invFun s := s
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' c s := by
    have h : globalScalarMap (π ≫ f) c = π.appTop (globalScalarMap f c) := by
      simp only [globalScalarMap, Scheme.Hom.comp_appTop]
      rfl
    change π.appTop (globalScalarMap f c) • (show Γ(F, ⊤) from s) =
      globalScalarMap (π ≫ f) c • (show Γ(F, ⊤) from s)
    rw [h]

/-- **Cohomology of a direct image.** Let `π : X' ⟶ X` and `f : X ⟶ Spec K` be morphisms of schemes
with `K` a field, and `F` a sheaf of modules on `X'`. Suppose that, for every affine open subset `U`
of `X` and every `n ≥ 1`, the group `Extⁿ(Zf (π⁻¹ U), F)` is zero, where `Zf (π⁻¹ U)` is the sheaf
of modules that represents the sections over `π⁻¹ U`. Then, in every degree, the cohomology of the
direct image `π_* F` for `f` is isomorphic as a vector space over `K` to the cohomology of `F` for
the composite `X' ⟶ X ⟶ Spec K` (`H`). -/
theorem nonempty_pushforward_equiv (F : X'.Modules)
    (h : ∀ U : X.Opens, IsAffineOpen U → acy (π ⁻¹ᵁ U) F) (n : ℕ) :
    Nonempty (H f ((Scheme.Modules.pushforward π).obj F) n ≃ₗ[K] H (π ≫ f) F n) := by
  induction n generalizing F with
  | zero => exact ⟨(H.zeroEquiv f _).trans
      ((secPushforwardEquiv π F).trans (H.zeroEquiv (π ≫ f) F).symm)⟩
  | succ n ih =>
    let S := injSC F
    have hS : S.ShortExact := injSC_shortExact F
    have hI : flq X' S.X₂ := flq_of_injective (injSC F).X₂
    have hS' := shortExact_pushforward π hS fun U hU ↦ h U hU 1 le_rfl
    have h₂ (n : ℕ) : Subsingleton (H (π ≫ f) S.X₂ (n + 1)) :=
      subsingleton_of_forall_eq 0 (acy_of_flq ⊤ _ hI (n + 1) (by omega))
    have h₂' (n : ℕ) :
        Subsingleton (H f (S.map (Scheme.Modules.pushforward π)).X₂ (n + 1)) :=
      subsingleton_of_forall_eq 0 (acy_of_flq ⊤ _ (flq_pushforward π hI) (n + 1) (by omega))
    have hQ : ∀ U : X.Opens, IsAffineOpen U → acy (π ⁻¹ᵁ U) S.X₃ := fun U hU n hn ↦
      van_quot hS (acy_of_flq _ _ hI n hn) (h U hU (n + 1) (by omega))
    obtain _ | n := n
    · refine ⟨(H.oneEquiv f hS' (h₂' 0)).symm.trans ((Submodule.Quotient.equiv _ _
        (secPushforwardEquiv π S.X₃) ?_).trans (H.oneEquiv (π ≫ f) hS (h₂ 0)))⟩
      ext x
      constructor
      · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
        exact ⟨secPushforwardEquiv π _ y, rfl⟩
      · rintro ⟨y, rfl⟩
        exact ⟨_, ⟨(secPushforwardEquiv π _).symm y, rfl⟩, rfl⟩
    · obtain ⟨e⟩ := ih S.X₃ hQ
      exact ⟨((H.shift f hS' h₂' n).symm.trans e).trans (H.shift (π ≫ f) hS h₂ n)⟩

end Pushforward

end MathlibExt.AlgebraicGeometry.ModulesCohomology
