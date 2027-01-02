/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.Algebra.Homology.Embedding.StupidTrunc
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
meta import Lean.Elab.Tactic.Omega

/-!
# Degreewise-split stupid cuts of cochain complexes

For an integer cutoff `b`, the stupid tail in degrees at least `b` includes
into a cochain complex `K`, and `K` projects onto its stupid prefix in degrees
at most `b-1`. These maps form a degreewise-split short exact sequence.
Its boundary terms are the original terms of `K` or zero objects, rather
than cycles or opcycles of a smart truncation.

The sequence is natural in cochain maps. Every additive functor preserves
its degreewise splittings and hence the short exact sequence, without being
exact on arbitrary short exact sequences.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex ComplexShape

universe u v u' v'

namespace CochainComplex

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- The original cochain terms in degrees at least `b`, extended by zero below `b`. -/
abbrev stupidTail (K : CochainComplex C ℤ) (b : ℤ) : CochainComplex C ℤ :=
  K.stupidTrunc (embeddingUpIntGE b)

/-- The original cochain terms in degrees at most `b`, extended by zero above `b`. -/
abbrev stupidPrefix (K : CochainComplex C ℤ) (b : ℤ) : CochainComplex C ℤ :=
  K.stupidTrunc (embeddingUpIntLE b)

instance stupidTail_isStrictlyGE (K : CochainComplex C ℤ) (b : ℤ) :
    (stupidTail K b).IsStrictlyGE b := inferInstance

instance stupidPrefix_isStrictlyLE (K : CochainComplex C ℤ) (b : ℤ) :
    (stupidPrefix K b).IsStrictlyLE b := inferInstance

instance stupidPrefix_isStrictlyGE (K : CochainComplex C ℤ) (a b : ℤ)
    [K.IsStrictlyGE a] : (stupidPrefix K b).IsStrictlyGE a := inferInstance

/-- The stupid-tail inclusion followed by the complementary prefix projection is zero. -/
theorem stupidCut_zero (K : CochainComplex C ℤ) (b : ℤ) :
    K.ιStupidTrunc (embeddingUpIntGE b) ≫
      K.πStupidTrunc (embeddingUpIntLE (b - 1)) = 0 := by
  apply HomologicalComplex.hom_ext
  intro i
  change (K.ιStupidTrunc (embeddingUpIntGE b)).f i ≫
    (K.πStupidTrunc (embeddingUpIntLE (b - 1))).f i = 0
  by_cases hi : b ≤ i
  · exact (K.isZero_stupidTrunc_X (embeddingUpIntLE (b - 1)) i
      ((notMem_range_embeddingUpIntLE_iff (b - 1) i).2 (by omega))).eq_of_tgt _ _
  · exact (K.isZero_stupidTrunc_X (embeddingUpIntGE b) i
      ((notMem_range_embeddingUpIntGE_iff b i).2 (by omega))).eq_of_src _ _

/-- The literal split sequence from the stupid tail through `K` to the complementary prefix. -/
def stupidCutSequence (K : CochainComplex C ℤ) (b : ℤ) :
    ShortComplex (CochainComplex C ℤ) :=
  ShortComplex.mk (K.ιStupidTrunc (embeddingUpIntGE b))
    (K.πStupidTrunc (embeddingUpIntLE (b - 1))) (stupidCut_zero K b)

/-- In every degree one endpoint is zero and the other endpoint map is an isomorphism. -/
def stupidCutSplitting (K : CochainComplex C ℤ) (b i : ℤ) :
    ((stupidCutSequence K b).map (HomologicalComplex.eval C (.up ℤ) i)).Splitting := by
  let S := (stupidCutSequence K b).map (HomologicalComplex.eval C (.up ℤ) i)
  change S.Splitting
  by_cases hi : b ≤ i
  · have hmem : ∃ j : ℕ, (embeddingUpIntGE b).f j = i := by
      by_contra hn
      exact (not_lt_of_ge hi)
        ((notMem_range_embeddingUpIntGE_iff b i).1 (fun j hj => hn ⟨j, hj⟩))
    letI : IsIso S.f := by
      obtain ⟨j, hj⟩ := hmem
      change IsIso ((K.ιStupidTrunc (embeddingUpIntGE b)).f i)
      exact K.isIso_ιStupidTrunc_f (embeddingUpIntGE b) (i := j) hj
    let e : S.X₁ ≅ S.X₂ := asIso S.f
    have hzero : IsZero S.X₃ := by
      change IsZero ((stupidPrefix K (b - 1)).X i)
      exact K.isZero_stupidTrunc_X (embeddingUpIntLE (b - 1)) i
        ((notMem_range_embeddingUpIntLE_iff (b - 1) i).2 (by omega))
    exact
      { r := e.inv
        s := 0
        f_r := e.hom_inv_id
        s_g := hzero.eq_of_src _ _
        id := by
          change (e.inv ≫ e.hom) + (S.g ≫ (0 : S.X₃ ⟶ S.X₂)) = 𝟙 S.X₂
          simp only [e.inv_hom_id, comp_zero, add_zero] }
  · have hle : i ≤ b - 1 := by omega
    have hmem : ∃ j : ℕ, (embeddingUpIntLE (b - 1)).f j = i := by
      by_contra hn
      exact (not_lt_of_ge hle)
        ((notMem_range_embeddingUpIntLE_iff (b - 1) i).1 (fun j hj => hn ⟨j, hj⟩))
    letI : IsIso S.g := by
      obtain ⟨j, hj⟩ := hmem
      change IsIso ((K.πStupidTrunc (embeddingUpIntLE (b - 1))).f i)
      exact K.isIso_πStupidTrunc_f (embeddingUpIntLE (b - 1)) (i := j) hj
    let e : S.X₂ ≅ S.X₃ := asIso S.g
    have hzero : IsZero S.X₁ := by
      change IsZero ((stupidTail K b).X i)
      exact K.isZero_stupidTrunc_X (embeddingUpIntGE b) i
        ((notMem_range_embeddingUpIntGE_iff b i).2 (by omega))
    exact
      { r := 0
        s := e.inv
        f_r := hzero.eq_of_src _ _
        s_g := e.inv_hom_id
        id := by
          change ((0 : S.X₂ ⟶ S.X₁) ≫ S.f) + (e.hom ≫ e.inv) = 𝟙 S.X₂
          simp only [zero_comp, e.hom_inv_id, zero_add] }

/-- The stupid-cut sequence is short exact, with its splittings proved degreewise. -/
theorem stupidCutSequence_shortExact (K : CochainComplex C ℤ) (b : ℤ) :
    (stupidCutSequence K b).ShortExact :=
  HomologicalComplex.shortExact_of_degreewise_shortExact _ (fun i =>
    { exact := (stupidCutSplitting K b i).exact
      mono_f := (stupidCutSplitting K b i).mono_f
      epi_g := (stupidCutSplitting K b i).epi_g })

/-- A cochain map acts on the two literal stupid truncations and the unchanged middle complex. -/
def stupidCutSequenceMap {K L : CochainComplex C ℤ} (φ : K ⟶ L) (b : ℤ) :
    stupidCutSequence K b ⟶ stupidCutSequence L b where
  τ₁ := HomologicalComplex.stupidTruncMap φ (embeddingUpIntGE b)
  τ₂ := φ
  τ₃ := HomologicalComplex.stupidTruncMap φ (embeddingUpIntLE (b - 1))
  comm₁₂ := HomologicalComplex.ιStupidTrunc_naturality φ (embeddingUpIntGE b)
  comm₂₃ := (HomologicalComplex.πStupidTrunc_naturality φ
    (embeddingUpIntLE (b - 1))).symm

@[simp]
theorem stupidCutSequenceMap_id (K : CochainComplex C ℤ) (b : ℤ) :
    stupidCutSequenceMap (𝟙 K) b = 𝟙 (stupidCutSequence K b) := by
  apply ShortComplex.hom_ext
  · change HomologicalComplex.stupidTruncMap (𝟙 K) (embeddingUpIntGE b) = 𝟙 (stupidTail K b)
    exact HomologicalComplex.stupidTruncMap_id (K := K) (e := embeddingUpIntGE b)
  · rfl
  · change HomologicalComplex.stupidTruncMap (𝟙 K) (embeddingUpIntLE (b - 1)) =
      𝟙 (stupidPrefix K (b - 1))
    exact HomologicalComplex.stupidTruncMap_id (K := K) (e := embeddingUpIntLE (b - 1))

@[simp]
theorem stupidCutSequenceMap_comp {K L M : CochainComplex C ℤ}
    (φ : K ⟶ L) (ψ : L ⟶ M) (b : ℤ) :
    stupidCutSequenceMap (φ ≫ ψ) b =
      stupidCutSequenceMap φ b ≫ stupidCutSequenceMap ψ b := by
  apply ShortComplex.hom_ext
  · change HomologicalComplex.stupidTruncMap (φ ≫ ψ) (embeddingUpIntGE b) =
      HomologicalComplex.stupidTruncMap φ (embeddingUpIntGE b) ≫
        HomologicalComplex.stupidTruncMap ψ (embeddingUpIntGE b)
    exact HomologicalComplex.stupidTruncMap_comp (φ := φ) (φ' := ψ) (e := embeddingUpIntGE b)
  · rfl
  · change HomologicalComplex.stupidTruncMap (φ ≫ ψ) (embeddingUpIntLE (b - 1)) =
      HomologicalComplex.stupidTruncMap φ (embeddingUpIntLE (b - 1)) ≫
        HomologicalComplex.stupidTruncMap ψ (embeddingUpIntLE (b - 1))
    exact HomologicalComplex.stupidTruncMap_comp
      (φ := φ) (φ' := ψ) (e := embeddingUpIntLE (b - 1))

variable {D : Type u'} [Category.{v'} D] [Abelian D] (F : C ⥤ D) [F.Additive]

/-- An additive functor preserves the actual splitting of every stupid-cut degree. -/
def mappedStupidCutSplitting (K : CochainComplex C ℤ) (b i : ℤ) :
    (((stupidCutSequence K b).map (F.mapHomologicalComplex (.up ℤ))).map
      (HomologicalComplex.eval D (.up ℤ) i)).Splitting :=
  (stupidCutSplitting K b i).map F

/-- Additivity suffices to preserve this particular short exact sequence because it is
split in every degree. -/
theorem mappedStupidCutSequence_shortExact (K : CochainComplex C ℤ) (b : ℤ) :
    ((stupidCutSequence K b).map (F.mapHomologicalComplex (.up ℤ))).ShortExact :=
  HomologicalComplex.shortExact_of_degreewise_shortExact _ (fun i =>
    { exact := (mappedStupidCutSplitting F K b i).exact
      mono_f := (mappedStupidCutSplitting F K b i).mono_f
      epi_g := (mappedStupidCutSplitting F K b i).epi_g })

end CochainComplex
