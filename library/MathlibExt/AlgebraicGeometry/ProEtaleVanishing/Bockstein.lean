/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Instances.ZMod
public import MathlibExt.AlgebraicGeometry.EllAdicCohomology
public import MathlibExt.CategoryTheory.Sites.AbelianExactness
public import Mathlib.CategoryTheory.Sites.SheafCohomology.ExactSequences
public import Mathlib.CategoryTheory.Sites.EpiMono
import Mathlib.NumberTheory.Padics.ProperSpace

/-!
# The Bockstein sequence of `ℓ`-adic cohomology

Short exact sequences of continuous coefficient sheaves on the pro-étale site, and divisibility by
`ℓ` of `H^n(X, ℤ_ℓ)` when `H^n(X, ℤ/ℓ) = 0`.
-/

@[expose] public noncomputable section

universe u

namespace MathlibExt.AlgebraicGeometry.ProEtaleVanishing

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme
open _root_.MathlibExt.AlgebraicGeometry.EllAdicCohomology

section Coefficients

variable (X : Scheme.{u})

-- The sheaf `U ↦ C(U, A)` on the pro-étale site of `X`, valued in `Ab.{u + 1}`.
abbrev contSheaf (A : Type) [TopologicalSpace A] [AddCommGroup A] [IsTopologicalAddGroup A] :
    Sheaf (ProEt.topology X) Ab.{u + 1} :=
  (coefficientLift X).obj (coefficientSheaf X A)

variable {A B D : Type} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace D]
  [AddCommGroup A] [AddCommGroup B] [AddCommGroup D]
  [IsTopologicalAddGroup A] [IsTopologicalAddGroup B] [IsTopologicalAddGroup D]

-- The map `C(-, A) ⟶ C(-, B)` induced by a continuous additive map `A → B`.
abbrev contMap (f : A →ₜ+ B) : contSheaf X A ⟶ contSheaf X B :=
  (coefficientLift X).map (coefficientMap X f)

theorem contMap_comp (f : A →ₜ+ B) (g : B →ₜ+ D) :
    contMap X (g.comp f) = contMap X f ≫ contMap X g := rfl

theorem contMap_id : contMap X (ContinuousAddMonoidHom.id A) = 𝟙 _ := rfl

theorem contMap_add (f g : A →ₜ+ B) : contMap X (f + g) = contMap X f + contMap X g := rfl

theorem contMap_zero : contMap X (0 : A →ₜ+ B) = 0 := rfl

-- The coefficient sequence `C(-, A) ⟶ C(-, B) ⟶ C(-, D)` for `A → B → D` with zero composite.
abbrev contComplex (f : A →ₜ+ B) (g : B →ₜ+ D) (h : g.comp f = 0) :
    ShortComplex (Sheaf (ProEt.topology X) Ab.{u + 1}) :=
  ShortComplex.mk (contMap X f) (contMap X g) (by rw [← contMap_comp, h, contMap_zero])

-- A sequence `0 → A → B → D → 0` of topological groups in which `A → B` is an embedding with image
-- the kernel of `B → D` and `B → D` has a continuous section (as a map of spaces) gives a short
-- exact sequence of sheaves `C(-, A) → C(-, B) → C(-, D)`.
theorem shortExact_contComplex (f : A →ₜ+ B) (g : B →ₜ+ D) (h : g.comp f = 0)
    (hf : Topology.IsEmbedding f) (hfg : ∀ b, g b = 0 → ∃ a, f a = b)
    (s : C(D, B)) (hs : ∀ d, g (s d) = d) : (contComplex X f g h).ShortExact := by
  have key := (ShortComplex.sheaf_exact_mono_iff_components (contComplex X f g h)).2 (by
    constructor
    · intro U a b hab
      apply ULift.ext
      have h1 : (f.toContinuousMap.comp a.down : C(U.left, B)) =
          f.toContinuousMap.comp b.down := congrArg ULift.down hab
      refine ContinuousMap.ext fun x ↦ hf.injective ?_
      exact congrArg (fun t : C(U.left, B) ↦ t x) h1
    · intro U
      ext b
      constructor
      · rintro ⟨a, rfl⟩
        apply ULift.ext
        refine ContinuousMap.ext fun x ↦ ?_
        exact congrArg (fun t : A →ₜ+ D ↦ t ((show C(U.left, A) from a.down) x)) h
      · intro hb
        have hb' : (g.toContinuousMap.comp (show C(U.left, B) from b.down)) = 0 :=
          congrArg ULift.down hb
        have hb'' : ∀ x, ∃ a, f a = (show C(U.left, B) from b.down) x := fun x ↦
          hfg _ (congrArg (fun t : C(U.left, D) ↦ t x) hb')
        choose a ha using hb''
        refine ⟨ULift.up (show C(U.left, A) from ⟨a, ?_⟩), ?_⟩
        · rw [hf.continuous_iff]
          have : (f ∘ a) = (show C(U.left, B) from b.down) := funext ha
          rw [this]
          exact (show C(U.left, B) from b.down).continuous
        · apply ULift.ext
          exact ContinuousMap.ext ha)
  refine { exact := key.1, mono_f := key.2, epi_g := ?_ }
  have : Sheaf.IsLocallySurjective (contComplex X f g h).g := by
    refine Presheaf.isLocallySurjective_of_surjective _ _ fun U d ↦ ?_
    refine ⟨ULift.up (s.comp (show C(U.unop.left, D) from d.down)), ?_⟩
    apply ULift.ext
    exact ContinuousMap.ext fun x ↦ hs _
  exact Sheaf.epi_of_isLocallySurjective _

end Coefficients

variable (ℓ : ℕ) [Fact ℓ.Prime]

-- Pro-étale cohomology with coefficients `ℤ/ℓ`.
abbrev ModCohomology (X : Scheme.{u}) (n : ℕ) : Type (u + 1) :=
  (contSheaf X (ZMod ℓ)).H n

-- Reduction `ℤ_ℓ → ℤ/ℓ` as a continuous additive map.
def reductionMod : ℤ_[ℓ] →ₜ+ ZMod ℓ where
  toAddMonoidHom := (PadicInt.toZMod (p := ℓ)).toAddMonoidHom
  continuous_toFun := by
    refine continuous_of_continuousAt_zero (PadicInt.toZMod (p := ℓ)).toAddMonoidHom ?_
    rw [ContinuousAt, map_zero, nhds_discrete (ZMod ℓ), Filter.tendsto_pure]
    filter_upwards [Metric.ball_mem_nhds (0 : ℤ_[ℓ]) one_pos] with x hx
    have hx' : ‖x‖ < 1 := by simpa using hx
    have : x ∈ RingHom.ker (PadicInt.toZMod (p := ℓ)) := by
      rw [PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits]
      exact hx'
    exact this

theorem reductionMod_apply (x : ℤ_[ℓ]) : reductionMod ℓ x = PadicInt.toZMod x := rfl

-- The sequence `0 → C(-, ℤ_ℓ) → C(-, ℤ_ℓ) → C(-, ℤ/ℓ) → 0` given by multiplication by `ℓ` and
-- reduction is exact on the pro-étale site.
theorem shortExact_bockstein (X : Scheme.{u}) :
    (contComplex X (scalarCoefficient ℓ (ℓ : ℤ_[ℓ])) (reductionMod ℓ) (by
      ext x
      change PadicInt.toZMod ((ℓ : ℤ_[ℓ]) * x) = 0
      simp)).ShortExact := by
  have hℓ : (ℓ : ℤ_[ℓ]) ≠ 0 := by exact_mod_cast (Fact.out : ℓ.Prime).ne_zero
  have hinj : Function.Injective (scalarCoefficient ℓ (ℓ : ℤ_[ℓ])) := fun x y h ↦
    mul_left_cancel₀ hℓ h
  refine shortExact_contComplex X _ _ _ ?_ ?_ ⟨fun d ↦ (d.val : ℤ_[ℓ]),
    continuous_of_discreteTopology⟩ ?_
  · exact ((scalarCoefficient ℓ (ℓ : ℤ_[ℓ])).continuous_toFun.isClosedEmbedding hinj).isEmbedding
  · intro b hb
    have hb' : b ∈ RingHom.ker (PadicInt.toZMod (p := ℓ)) := hb
    rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at hb'
    obtain ⟨a, rfl⟩ := hb'
    exact ⟨a, rfl⟩
  · intro d
    change PadicInt.toZMod ((d.val : ℕ) : ℤ_[ℓ]) = d
    simp

-- On cohomology, multiplication by a natural number `m` on the coefficients is multiplication by
-- `m`.
theorem map_scalar_natCast (X : Scheme.{u}) (n m : ℕ) (x : (contSheaf X ℤ_[ℓ]).H n) :
    Sheaf.H.map (contMap X (scalarCoefficient ℓ (m : ℤ_[ℓ]))) n x = m • x := by
  induction m with
  | zero =>
    have h : scalarCoefficient ℓ ((0 : ℕ) : ℤ_[ℓ]) = 0 := by
      refine DFunLike.ext _ _ fun x ↦ ?_
      change ((0 : ℕ) : ℤ_[ℓ]) * x = 0
      simp
    rw [h, contMap_zero, zero_smul, Sheaf.H.map_apply, Abelian.Ext.mk₀_zero,
      Abelian.Ext.comp_zero]
  | succ m ih =>
    have h : scalarCoefficient ℓ ((m + 1 : ℕ) : ℤ_[ℓ]) =
        scalarCoefficient ℓ (m : ℤ_[ℓ]) + ContinuousAddMonoidHom.id ℤ_[ℓ] := by
      refine DFunLike.ext _ _ fun x ↦ ?_
      change ((m + 1 : ℕ) : ℤ_[ℓ]) * x = (m : ℤ_[ℓ]) * x + x
      push_cast
      ring
    rw [h, contMap_add, Sheaf.H.map_add_apply, ih, contMap_id, Sheaf.H.map_id_apply, succ_nsmul]

theorem exists_nsmul_eq (X : Scheme.{u}) (n : ℕ) [Subsingleton (ModCohomology ℓ X n)]
    (x : X.EllAdicCohomology ℓ n) : ∃ y : X.EllAdicCohomology ℓ n, ℓ • y = x := by
  obtain ⟨y, hy⟩ := Sheaf.H.longSequence_exact₂ (shortExact_bockstein ℓ X) (n := n) x
    (Subsingleton.elim (α := ModCohomology ℓ X n) _ _)
  exact ⟨y, (map_scalar_natCast ℓ X n ℓ y).symm.trans hy⟩

end MathlibExt.AlgebraicGeometry.ProEtaleVanishing
