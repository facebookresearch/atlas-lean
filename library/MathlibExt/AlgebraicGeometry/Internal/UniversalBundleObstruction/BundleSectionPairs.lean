/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.Internal.UniversalBundleObstruction.BundleCopies

@[expose] public noncomputable section

/-!
# The rank of a space of sections of a subbundle
-/

namespace MathlibExt.AlgebraicGeometry.CurveVectorBundles.Internal

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
open MathlibExt.AlgebraicGeometry.UniversalBundleObstruction
open MathlibExt.AlgebraicGeometry.UniversalBundleObstruction.Internal
open MathlibExt.LinearAlgebra.SectionPencil.Internal
open _root_.WantedExt.AlgebraicGeometry.HermitianModels

universe u
variable {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X]
  {U V : X.Opens} {r n : ℕ} {M : Matrix (Fin r) (Fin r) X.functionField}

-- Rational coordinates in two blocks of copies of the same glued bundle.
def pairTuple {O : X.Opens} (ho : Nonempty O)
    (s : Γ(copies (Fin n ⊕ Fin n) (gluedSheaf U V M), O)) (i : Fin n) :=
  (gluedTuple ho ((pr _ (Sum.inl i : Fin n ⊕ Fin n)).app O s),
    gluedTuple ho ((pr _ (Sum.inr i : Fin n ⊕ Fin n)).app O s))

-- Projection to rational coordinates is injective.
private theorem pairTuple_injective {O : X.Opens} (ho : Nonempty O) :
    Function.Injective (pairTuple (U := U) (V := V) (M := M) (n := n) ho) := by
  intro s t he
  apply copies_ext
  rintro (i|i)
  · exact gluedTuple_injective ho (congrArg Prod.fst (congrFun he i))
  · exact gluedTuple_injective ho (congrArg Prod.snd (congrFun he i))

-- Addition of pairs in rational coordinates.
private theorem pairTuple_add {O : X.Opens} (ho : Nonempty O)
    (s t : Γ(copies (Fin n ⊕ Fin n) (gluedSheaf U V M), O)) :
    pairTuple ho (s + t) = pairTuple ho s + pairTuple ho t := by
  funext i
  apply Prod.ext <;> simp only [pairTuple, gluedTuple, map_add, ratTuple_add, Pi.add_apply,
    Prod.fst_add, Prod.snd_add]

-- Scalar multiplication in rational coordinates.
private theorem pairTuple_smul {O : X.Opens} (ho : Nonempty O) (a : Γ(X, O))
    (s : Γ(copies (Fin n ⊕ Fin n) (gluedSheaf U V M), O)) :
    pairTuple ho (a • s) = @Scheme.germToFunctionField _ _ O ho a • pairTuple ho s := by
  funext i
  apply Prod.ext <;> simp only [pairTuple, gluedTuple, Scheme.Modules.Hom.app_smul, map_smul,
    ratTuple_smul, Pi.smul_apply, Prod.smul_fst, Prod.smul_snd]

-- Finite sums in rational coordinates.
private theorem pairTuple_sum {O : X.Opens} (ho : Nonempty O) {m : ℕ}
    (s : Fin m → Γ(copies (Fin n ⊕ Fin n) (gluedSheaf U V M), O)) :
    pairTuple ho (∑ i, s i) = ∑ i, pairTuple ho (s i) := by
  funext i
  apply Prod.ext <;> simp only [pairTuple, gluedTuple, map_sum, ratTuple_sum, Finset.sum_apply,
    Prod.fst_sum, Prod.snd_sum]

-- Rational coordinates are unchanged by restriction.
private theorem pairTuple_res {O W : X.Opens} (ho : Nonempty O) (hw : Nonempty W) (hle : W ≤ O)
    (s : Γ(copies (Fin n ⊕ Fin n) (gluedSheaf U V M), O)) :
    pairTuple hw ((copies (Fin n ⊕ Fin n) (gluedSheaf U V M)).presheaf.map (homOfLE hle).op s) =
      pairTuple ho s := by
  funext i
  simp only [pairTuple, ModulesCohomology.app_rs]
  exact Prod.ext (ratTuple_map ho hw hle (gluedIncl U V M O _))
    (ratTuple_map ho hw hle (gluedIncl U V M O _))

variable (f : X ⟶ Spec (.of k)) [Algebra k X.functionField]
  (hf : algebraMap k X.functionField = kK f) {F : X.Modules}

-- A map to the ambient sum on global sections.
private def sectionPairs (i : F ⟶ copies (Fin n ⊕ Fin n) (gluedSheaf U V M)) :
    (sectionsFunctor f).obj F →ₗ[k] (Fin n → (Fin r → X.functionField) × (Fin r →
      X.functionField)) := by
  let ht : Nonempty (⊤ : X.Opens) := ⟨⟨genericPoint X, trivial⟩⟩
  have hAdd (x y : Γ(F, ⊤)) : pairTuple ht (i.app ⊤ (x + y)) =
      pairTuple ht (i.app ⊤ x) + pairTuple ht (i.app ⊤ y) := by rw [map_add, pairTuple_add]
  have hsmul (a : k) (x : Γ(F, ⊤)) :
      pairTuple ht (i.app ⊤ (globalScalarMap f a • x)) = a • pairTuple ht (i.app ⊤ x) := by
    rw [Scheme.Modules.Hom.app_smul, pairTuple_smul, ← algebraMap_smul X.functionField a, hf]
    rfl
  exact { toFun := fun x ↦ pairTuple ht (i.app ⊤ x)
          map_add' := hAdd
          map_smul' := hsmul }

-- The image of sections of a subsheaf has the full dimension of its section space.
private theorem sectionPairs_dim (i : F ⟶ copies (Fin n ⊕ Fin n) (gluedSheaf U V M)) [Mono i] :
    Module.finrank k (LinearMap.range (sectionPairs f hf i)) =
      Module.finrank k (cohomology f F 0) := by
  have hi : Function.Injective (sectionPairs f hf i) := fun _ _ h ↦
    SectionExt.injective_app_of_mono i ⊤ (pairTuple_injective ⟨⟨genericPoint X, trivial⟩⟩ h)
  rw [LinearMap.finrank_range_of_inj hi]
  exact ((sectionsFunctor f).rightDerivedZeroIsoSelf.app F).toLinearEquiv.finrank_eq.symm

-- Generic rank of the section space of a subsheaf is at most the rank of the subsheaf.
private theorem sectionPairs_rank {m : ℕ} (hF : IsVectorBundle F m)
    (i : F ⟶ copies (Fin n ⊕ Fin n) (gluedSheaf U V M)) :
    Set.finrank X.functionField (SetLike.coe (LinearMap.range (sectionPairs f hf i))) ≤ m := by
  obtain ⟨O, hO, _, he⟩ := hF.exists_basis (genericPoint X)
  obtain ⟨B, -⟩ := he O le_rfl
  let ho : Nonempty O := ⟨⟨_, hO⟩⟩
  let v := fun j ↦ pairTuple ho (i.app O (B j))
  let S := Submodule.span X.functionField (Set.range v)
  have hle : Submodule.span X.functionField ((LinearMap.range (sectionPairs f hf i)) :
      Set (Fin n → (Fin r → X.functionField) × (Fin r → X.functionField))) ≤ S := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x, rfl⟩
    let ht : Nonempty (⊤ : X.Opens) := ⟨⟨genericPoint X, trivial⟩⟩
    change pairTuple ht (i.app ⊤ x) ∈ S
    rw [← pairTuple_res ht ho le_top]
    have hr := ModulesCohomology.app_rs i (le_top : O ≤ ⊤) x
    unfold ModulesCohomology.rs at hr
    rw [← hr]
    let y := F.presheaf.map (homOfLE (le_top : O ≤ ⊤)).op x
    change pairTuple ho (i.app O y) ∈ S
    rw [← B.sum_repr y, map_sum, pairTuple_sum]
    apply S.sum_mem
    intro j _
    rw [Scheme.Modules.Hom.app_smul, pairTuple_smul]
    exact S.smul_mem _ (Submodule.subset_span ⟨j, rfl⟩)
  refine (Submodule.finrank_mono hle).trans ?_
  exact (finrank_range_le_card (R := X.functionField) v).trans_eq (Fintype.card_fin _)

namespace PointCharts.Presentation

open StableBundleModuli

variable [IsAlgClosed k] [IsProperCurve f]
  {f hf} {d : ℤ} {T : PointCharts X} (P : T.Presentation f hf r d)

-- The high twist of the source bundle.
abbrev high := gluedSheaf T.U T.V (T.τ ^ P.q • P.M)

-- The section inequality on the kernel of the fibre matrix.
def Strong (n : ℕ) (ζ u z : k) : Prop :=
  ∀ W : Submodule k (Fin n → (Fin r → X.functionField) × (Fin r → X.functionField)),
    (∀ v ∈ W, ∀ i, (v i).1 ∈ (T.rings f hf).sections (T.τ ^ P.q • P.M) ∧
      (v i).2 ∈ (T.rings f hf).sections (T.τ ^ P.q • P.M)) →
    (∀ v ∈ W, pencilMap ζ u z P.b P.c P.d₁ P.d₂ v = 0) →
    0 < Set.finrank X.functionField (SetLike.coe W) →
      Set.finrank X.functionField (SetLike.coe W) < n * r →
    r * Module.finrank k W < Module.finrank k ((T.rings f hf).sections P.M) *
      Set.finrank X.functionField (SetLike.coe W)

private theorem numerics {a s m r n g : ℕ} {d D : ℤ} (hn : 0 < n) (hr : 0 < r) (hs : 0 < s)
    (ha : (a : ℤ) = d + (m + 1 - (g : ℤ)) * r)
    (hb : (D : ℚ) / s ≥ ((n : ℤ) * (d + m * r) : ℤ) / (↑(n * r) : ℚ)) :
    (a : ℤ) * s ≤ (D + s * (1 - (g : ℤ))) * r := by
  rw [ge_iff_le, div_le_div_iff₀ (by positivity) (by positivity)] at hb
  have he : (n : ℤ) * (d + (m : ℤ) * r) * s ≤ D * (n * r : ℕ) := by exact_mod_cast hb
  rw [ha]
  apply le_of_mul_le_mul_left _ (show (0 : ℤ) < n by exact_mod_cast hn)
  push_cast at he
  linarith

-- At a parameter value satisfying `Strong`, a bundle of the prescribed rank and high-twist
-- degree embedded in the source with sections killed by the pencil is stable.
theorem stable_high {ζ u z : k} (hr : 0 < r) (hn : 0 < n) (h : P.Strong n ζ u z)
    {E : X.Modules} (i : E ⟶ copies (Fin n ⊕ Fin n) P.high) [Mono i]
    (hE : IsVectorBundle E (n * r)) (hd : bundleDegree f _ _ hE = n * (d + P.m * r))
    (he : ∀ x : Γ(E, ⊤), pencilMap ζ u z P.b P.c P.d₁ P.d₂
      (pairTuple ⟨⟨genericPoint X, trivial⟩⟩ (i.app ⊤ x)) = 0) :
    IsStable f E (n * r) hE (Nat.mul_pos hn hr) := by
  intro s hs hsr G j hj hG _
  by_contra! hle
  unfold slope at hle
  rw [hd] at hle
  have hm := numerics hn hr hs P.dim hle
  have hh := le_finrank_cohomology_zero f hG
  let W := LinearMap.range (sectionPairs f hf (j ≫ i))
  have hw : (Module.finrank k ((T.rings f hf).sections P.M) : ℤ) * s ≤
      (Module.finrank k W : ℤ) * r := by
    rw [show Module.finrank k W = _ from sectionPairs_dim f hf (j ≫ i)]
    exact hm.trans (mul_le_mul_of_nonneg_right hh (Int.natCast_nonneg r))
  have hdim : Module.finrank k ((T.rings f hf).sections P.M) * s ≤ Module.finrank k W * r :=
    by exact_mod_cast hw
  have hpos := lt_of_lt_of_le (Nat.mul_pos P.expands.pos hs) hdim
  have hrank : 0 < Set.finrank X.functionField (SetLike.coe W) := by
    by_contra! h0
    have heq := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero h0)
    have hz : W = ⊥ := bot_unique (fun x hx ↦ (Submodule.mem_bot _).mpr (by
      have := Submodule.subset_span (R := X.functionField) (show x ∈ (SetLike.coe W) from hx)
      rw [heq] at this
      exact this))
    rw [hz, finrank_bot, zero_mul] at hpos
    exact hpos.false
  have ht : Set.finrank X.functionField (SetLike.coe W) ≤ s := sectionPairs_rank f hf hG (j ≫ i)
  have hl := h W (by
    rintro _ ⟨x, rfl⟩ l
    have hx (a : Fin n ⊕ Fin n) := ((pr P.high a).app ⊤ ((j ≫ i).app ⊤ x)).2
      (show Nonempty (⊤ : X.Opens) from ⟨⟨genericPoint X, trivial⟩⟩)
    simp only [top_inf_eq] at hx
    rw [Charts.mem_sections, Charts.mem_sections]
    exact ⟨hx (.inl l), hx (.inr l)⟩) (by
    rintro _ ⟨x, rfl⟩
    exact he (j.app ⊤ x)) hrank (ht.trans_lt hsr)
  rw [mul_comm r] at hl
  exact (hl.trans_le (Nat.mul_le_mul_left _ ht)).not_ge hdim

end PointCharts.Presentation

end MathlibExt.AlgebraicGeometry.CurveVectorBundles.Internal
