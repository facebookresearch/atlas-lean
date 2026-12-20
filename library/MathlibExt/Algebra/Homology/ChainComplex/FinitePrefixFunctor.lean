/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Meta Platforms, Inc. and affiliates.
-/
module

public import MathlibExt.Algebra.Homology.ChainComplex.FinitePrefix
public import Mathlib.Algebra.Homology.Embedding.StupidTrunc

/-!
# Functorial finite prefixes through native truncation

The existing finite prefix is naturally isomorphic to native stupid truncation. Transporting
the native functor through this isomorphism gives its action on arbitrary chain maps.
The original prefix inclusion is natural for that action, by the native inclusion square.

\(P_N(f)=e_Q\,\operatorname{trunc}_N(f)\,e_R^{-1},
  \qquad P_N(f)\iota_R=\iota_Q f\).

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace ChainComplex

universe u v

variable (D : Type u) [Category.{v} D] [Abelian D]

/-- Finite prefixes act on chain maps through the canonical native truncation comparison.

\(P_N(f)=e_Q\operatorname{trunc}_N(f)e_R^{-1}\).

Source: derived here. -/
def rowPrefixFunctor (N : ℕ) : ChainComplex D ℕ ⥤ ChainComplex D ℕ where
  obj Q := rowPrefix Q N
  map {Q R} f := (rowPrefixNativeIso Q N).hom ≫
    ((ComplexShape.embeddingDownNatInitialSegment N).stupidTruncFunctor D).map f ≫
      (rowPrefixNativeIso R N).inv
  map_id Q := by
    change (rowPrefixNativeIso Q N).hom ≫
      ((ComplexShape.embeddingDownNatInitialSegment N).stupidTruncFunctor D).map (𝟙 Q) ≫
      (rowPrefixNativeIso Q N).inv =
        𝟙 (rowPrefix Q N)
    rw [Functor.map_id, Category.id_comp, Iso.hom_inv_id]
  map_comp f g := by
    simp only [Functor.map_comp, Category.assoc, Iso.inv_hom_id_assoc]

/-- The finite-prefix action has the displayed native conjugation formula.

\(P_N(f)=e_Q\operatorname{trunc}_N(f)e_R^{-1}\).

Source: derived here. -/
theorem rowPrefixFunctor_map (N : ℕ) {Q R : ChainComplex D ℕ} (f : Q ⟶ R) :
    (rowPrefixFunctor D N).map f = (rowPrefixNativeIso Q N).hom ≫
      HomologicalComplex.stupidTruncMap f (ComplexShape.embeddingDownNatInitialSegment N) ≫
        (rowPrefixNativeIso R N).inv := rfl

/-- The original native comparison is a natural isomorphism for all chain maps.

\(P_N\cong\operatorname{trunc}_N\).

Source: derived here. -/
def rowPrefixFunctorNativeIso (N : ℕ) :
    rowPrefixFunctor D N ≅
      (ComplexShape.embeddingDownNatInitialSegment N).stupidTruncFunctor D :=
  NatIso.ofComponents (fun Q => rowPrefixNativeIso Q N) (fun {Q R} f => by
    change ((rowPrefixNativeIso Q N).hom ≫
      ((ComplexShape.embeddingDownNatInitialSegment N).stupidTruncFunctor D).map f ≫
        (rowPrefixNativeIso R N).inv) ≫ (rowPrefixNativeIso R N).hom =
      (rowPrefixNativeIso Q N).hom ≫
      ((ComplexShape.embeddingDownNatInitialSegment N).stupidTruncFunctor D).map f
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id])

/-- The original prefix inclusion commutes with arbitrary chain maps.

\(P_N(f)\iota_R=\iota_Qf\).

Source: derived here. -/
theorem rowPrefixFunctor_map_iota (N : ℕ) {Q R : ChainComplex D ℕ} (f : Q ⟶ R) :
    (rowPrefixFunctor D N).map f ≫ rowPrefixι R N = rowPrefixι Q N ≫ f := by
  let e := ComplexShape.embeddingDownNatInitialSegment N
  have hQ : rowPrefixι Q N = (rowPrefixNativeIso Q N).hom ≫ Q.ιStupidTrunc e :=
    (rowPrefixNativeIso_hom_iota Q N).symm
  have hR : rowPrefixι R N = (rowPrefixNativeIso R N).hom ≫ R.ιStupidTrunc e :=
    (rowPrefixNativeIso_hom_iota R N).symm
  have hn : ((ComplexShape.embeddingDownNatInitialSegment N).stupidTruncFunctor D).map f ≫
      R.ιStupidTrunc e =
      Q.ιStupidTrunc e ≫ f := by
    change HomologicalComplex.stupidTruncMap f e ≫ R.ιStupidTrunc e =
      Q.ιStupidTrunc e ≫ f
    exact HomologicalComplex.ιStupidTrunc_naturality (φ := f) (e := e)
  change ((rowPrefixNativeIso Q N).hom ≫
      ((ComplexShape.embeddingDownNatInitialSegment N).stupidTruncFunctor D).map f ≫
      (rowPrefixNativeIso R N).inv) ≫ rowPrefixι R N = rowPrefixι Q N ≫ f
  rw [hQ, hR]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  exact congrArg (fun g => (rowPrefixNativeIso Q N).hom ≫ g) hn

/-- The existing prefix inclusions form a natural transformation to the identity.

\(\iota:P_N\Rightarrow\mathrm{Id}\).

Source: derived here. -/
def rowPrefixFunctorι (N : ℕ) : rowPrefixFunctor D N ⟶ 𝟭 (ChainComplex D ℕ) where
  app Q := rowPrefixι Q N
  naturality f := rowPrefixFunctor_map_iota D N f

/-- The original prefix step followed by the next inclusion is the original inclusion.

\(s_N\iota_{N+1}=\iota_N\).

Source: derived here. -/
theorem rowPrefixStep_comp_iota (Q : ChainComplex D ℕ) (N : ℕ) :
    rowPrefixStep Q N ≫ rowPrefixι Q (N + 1) = rowPrefixι Q N := by
  apply HomologicalComplex.hom_ext
  intro q
  rw [HomologicalComplex.comp_f]
  by_cases hq : q ≤ N
  · have hq' : q ≤ N + 1 := Nat.le_trans hq (Nat.le_succ N)
    rw [rowPrefixStep_f_of_le Q N q hq, rowPrefixι_f_of_le Q (N + 1) q hq',
      rowPrefixι_f_of_le Q N q hq]
    simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  · rw [rowPrefixStep_f_of_not_le Q N q hq, rowPrefixι_f_of_not_le Q N q hq, zero_comp]

/-- The original prefix steps commute with arbitrary chain maps under the native prefix
functor action.

\(P_N(f)s_R=s_QP_{N+1}(f)\).

Source: derived here. -/
theorem rowPrefixStep_naturality (N : ℕ) {Q R : ChainComplex D ℕ} (f : Q ⟶ R) :
    (rowPrefixFunctor D N).map f ≫ rowPrefixStep R N =
      rowPrefixStep Q N ≫ (rowPrefixFunctor D (N + 1)).map f := by
  letI : Mono (rowPrefixι R (N + 1)) := by
    rw [← rowPrefixNativeIso_hom_iota R (N + 1)]
    infer_instance
  apply (cancel_mono (rowPrefixι R (N + 1))).mp
  rw [Category.assoc, rowPrefixStep_comp_iota, rowPrefixFunctor_map_iota,
    Category.assoc, rowPrefixFunctor_map_iota, ← Category.assoc, rowPrefixStep_comp_iota]

/-- The original prefix steps form the natural transformation between adjacent finite
prefix functors.

\(s_N:P_N\Rightarrow P_{N+1}\).

Source: derived here. -/
def rowPrefixFunctorStep (N : ℕ) : rowPrefixFunctor D N ⟶ rowPrefixFunctor D (N + 1) where
  app Q := rowPrefixStep Q N
  naturality f := rowPrefixStep_naturality D N f

end ChainComplex
