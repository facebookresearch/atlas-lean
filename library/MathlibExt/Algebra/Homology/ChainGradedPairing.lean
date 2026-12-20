/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


module

public import Mathlib.Algebra.Homology.Monoidal
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.CategoryTheory.Monoidal.Preadditive
public import MathlibExt.Algebra.Homology.TensorDifferentialDownNat

/-!
# Pairings of nonnegatively graded chain complexes

In a preadditive monoidal category with tensor product additive in each variable, a pairing of
nonnegative chain complexes K₁,K₂,K₃ is a chain map K₁ ⊗ K₂ → K₃, assuming the tensor complex
exists. Its bidegree-(p,q) component maps K₁,p ⊗ K₂,q to K₃,p+q and satisfies the signed Leibniz
rule dP(x,y) = P(dx,y) + (−1)^p P(x,dy). Pairings can be postcomposed with chain maps.
-/

@[expose] public section

noncomputable section

universe v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace HomologicalComplex

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [(curriedTensor C).Additive]
  [∀ Z : C, ((curriedTensor C).obj Z).Additive]

/-- Let C be a preadditive monoidal category whose tensor product is additive in each variable. For
nonnegative chain complexes K₁,K₂,K₃ with K₁ ⊗ K₂ defined, a ChainGradedPairing is a chain map P
: K₁ ⊗ K₂ → K₃. Its components P_{p,q} : K₁,p ⊗ K₂,q → K₃,p+q satisfy the signed Leibniz rule
dP(x,y) = P(dx,y) + (−1)^p P(x,dy), with outgoing degree-zero differentials interpreted as zero. -/
abbrev ChainGradedPairing
    (K₁ K₂ K₃ : ChainComplex C ℕ) [K₁.HasTensor K₂] :=
  HomologicalComplex.tensorObj K₁ K₂ ⟶ K₃

@[reassoc]
lemma ιTensorObj_comp_XIsoOfEq
    (K₁ K₂ : ChainComplex C ℕ) [K₁.HasTensor K₂]
    (p q n n' : ℕ) (h : p + q = n) (e : n = n') :
    ιTensorObj K₁ K₂ p q n h ≫ ((tensorObj K₁ K₂).XIsoOfEq e).hom =
      ιTensorObj K₁ K₂ p q n' (h.trans e) := by
  subst e
  simp

namespace ChainGradedPairing

variable {K₁ K₂ K₃ : ChainComplex C ℕ} [K₁.HasTensor K₂]

/-- Let C be a preadditive monoidal category whose tensor product is additive in each variable. Let
P : K₁ ⊗ K₂ → K₃ pair nonnegative chain complexes, with the tensor complex defined. For p,q ∈ ℕ,
pair P p q is the composite K₁,p ⊗ K₂,q → (K₁ ⊗ K₂)_{p+q} → K₃,p+q of the tensor summand
inclusion and the degree-(p+q) component of P. -/
noncomputable def pair (P : ChainGradedPairing K₁ K₂ K₃) (p q : ℕ) :
    K₁.X p ⊗ K₂.X q ⟶ K₃.X (p + q) :=
  HomologicalComplex.ιTensorObj K₁ K₂ p q (p + q) rfl ≫ P.f (p + q)

/-- Let C be a preadditive monoidal category whose tensor product is additive in each variable.
Given a pairing P : K₁ ⊗ K₂ → K₃ of nonnegative chain complexes and a chain map f : K₃ → K₄,
with K₁ ⊗ K₂ defined, postcomp P f is the pairing P ≫ f. Its bidegree component is P_{p,q} ≫
f_{p+q}. -/
def postcomp {K₄ : ChainComplex C ℕ}
    (P : ChainGradedPairing K₁ K₂ K₃) (f : K₃ ⟶ K₄) :
    ChainGradedPairing K₁ K₂ K₄ :=
  P ≫ f

@[reassoc (attr := simp)]
theorem pair_postcomp {K₄ : ChainComplex C ℕ}
    (P : ChainGradedPairing K₁ K₂ K₃) (f : K₃ ⟶ K₄) (p q : ℕ) :
    (P.postcomp f).pair p q = P.pair p q ≫ f.f (p + q) := by
  simp [postcomp, pair, HomologicalComplex.comp_f, Category.assoc]

@[reassoc]
theorem pair_naturality
    {L₁ L₂ L₃ : ChainComplex C ℕ}
    [L₁.HasTensor L₂]
    (P : ChainGradedPairing K₁ K₂ K₃)
    (Q : ChainGradedPairing L₁ L₂ L₃)
    (f₁ : K₁ ⟶ L₁) (f₂ : K₂ ⟶ L₂) (f₃ : K₃ ⟶ L₃)
    (hpair : HomologicalComplex.tensorHom f₁ f₂ ≫ Q = P ≫ f₃)
    (p q : ℕ) :
    (f₁.f p ⊗ₘ f₂.f q) ≫ Q.pair p q =
      P.pair p q ≫ f₃.f (p + q) := by
  have hpairComponent := congrArg (fun f => f.f (p + q)) hpair
  have hpairComponent' :
      (HomologicalComplex.tensorHom f₁ f₂).f (p + q) ≫ Q.f (p + q) =
        P.f (p + q) ≫ f₃.f (p + q) := by
    simpa only [HomologicalComplex.comp_f] using hpairComponent
  calc
    (f₁.f p ⊗ₘ f₂.f q) ≫ Q.pair p q =
        HomologicalComplex.ιTensorObj K₁ K₂ p q (p + q) rfl ≫
          (HomologicalComplex.tensorHom f₁ f₂).f (p + q) ≫ Q.f (p + q) := by
            rw [pair, MonoidalCategory.tensorHom_def_assoc]
            exact (HomologicalComplex.ι_mapBifunctorMap_assoc f₁ f₂
              (curriedTensor C) (ComplexShape.down ℕ) p q (p + q) rfl
              (Q.f (p + q))).symm
    _ = HomologicalComplex.ιTensorObj K₁ K₂ p q (p + q) rfl ≫
        P.f (p + q) ≫ f₃.f (p + q) := by rw [hpairComponent']
    _ = P.pair p q ≫ f₃.f (p + q) := by rw [pair, Category.assoc]

/-- Let `P : K₁ ⊗ K₂ → K₃` pair nonnegative chain complexes in a preadditive monoidal
category with tensor additive in each variable. If `p + q = n + 1`, its component satisfies
`P_{p,q} ≫ d₃(p+q,n) = (L_{p,q,n} + R_{p,q,n}) ≫ P_n`, where
`L_{p,q,n} = (d₁(p,p−1) ⊗ 𝟙) ≫ ι_{p−1,q}` for `p > 0` and is zero for `p = 0`, and
`R_{p,q,n} = (-1)^p • ((𝟙 ⊗ d₂(q,q−1)) ≫ ι_{p,q−1})` for `q > 0` and is zero for `q = 0`.
The inclusions `ι` enter the degree-`n` tensor term; both predecessor indices are truncated
natural-number subtraction. -/
lemma pair_comp_d_of_eq
    (P : ChainGradedPairing K₁ K₂ K₃) (p q n : ℕ) (h : p + q = n + 1) :
    P.pair p q ≫ K₃.d (p + q) n =
      ((if hp : p = 0 then
          (0 : K₁.X p ⊗ K₂.X q ⟶ (tensorObj K₁ K₂).X n)
        else
          (K₁.d p (p - 1) ⊗ₘ 𝟙 (K₂.X q)) ≫
            ιTensorObj K₁ K₂ (p - 1) q n (by omega)) +
        (if hq : q = 0 then
          (0 : K₁.X p ⊗ K₂.X q ⟶ (tensorObj K₁ K₂).X n)
        else
          ((-1 : ℤ) ^ p) •
            ((𝟙 (K₁.X p) ⊗ₘ K₂.d q (q - 1)) ≫
              ιTensorObj K₁ K₂ p (q - 1) n (by omega)))) ≫ P.f n := by
  let e : p + q = n + 1 := h
  calc
    P.pair p q ≫ K₃.d (p + q) n =
        ιTensorObj K₁ K₂ p q (p + q) rfl ≫
          P.f (p + q) ≫ K₃.d (p + q) n := by rw [pair, Category.assoc]
    _ = ιTensorObj K₁ K₂ p q (p + q) rfl ≫
        (tensorObj K₁ K₂).d (p + q) n ≫ P.f n := by rw [P.comm]
    _ = ιTensorObj K₁ K₂ p q (p + q) rfl ≫
        ((tensorObj K₁ K₂).XIsoOfEq e).hom ≫
          (tensorObj K₁ K₂).d (n + 1) n ≫ P.f n := by
            simp only [(tensorObj K₁ K₂).XIsoOfEq_hom_comp_d_assoc]
    _ = ιTensorObj K₁ K₂ p q (n + 1) h ≫
        (tensorObj K₁ K₂).d (n + 1) n ≫ P.f n := by
          rw [← Category.assoc, ιTensorObj_comp_XIsoOfEq]
    _ = _ := by rw [← Category.assoc, ιTensorObj_comp_d_down_nat]

private theorem monoidalPreadditiveOfCurriedTensor : MonoidalPreadditive C :=
  {
    whiskerLeft_zero := by
      intro X Y Z
      change ((curriedTensor C).obj X).map (0 : Y ⟶ Z) = 0
      exact CategoryTheory.Functor.map_zero ((curriedTensor C).obj X) Y Z
    zero_whiskerRight := by
      intro X Y Z
      change ((curriedTensor C).map (0 : Y ⟶ Z)).app X = 0
      rw [CategoryTheory.Functor.map_zero, NatTrans.app_zero]
    whiskerLeft_add := by
      intro X Y Z f g
      change ((curriedTensor C).obj X).map (f + g) =
        ((curriedTensor C).obj X).map f + ((curriedTensor C).obj X).map g
      exact CategoryTheory.Functor.map_add ((curriedTensor C).obj X)
    add_whiskerRight := by
      intro X Y Z f g
      change ((curriedTensor C).map (f + g)).app X =
        ((curriedTensor C).map f).app X + ((curriedTensor C).map g).app X
      rw [CategoryTheory.Functor.map_add, NatTrans.app_add] }

/-- Pairs of cycles have zero outgoing target differential, directly from the chain-map law. -/
lemma cycles_d_of_chainMap
    (P : ChainGradedPairing K₁ K₂ K₃) (p q : ℕ)
    [K₁.HasHomology p] [K₂.HasHomology q] :
    ((K₁.iCycles p ⊗ₘ K₂.iCycles q) ≫ P.pair p q) ≫
      K₃.d (p + q) ((ComplexShape.down ℕ).next (p + q)) = 0 := by
  let : MonoidalPreadditive C := monoidalPreadditiveOfCurriedTensor (C := C)
  rcases p with _ | p
  · rcases q with _ | q
    · simp [pair]
    · have hnext : (ComplexShape.down ℕ).next (0 + (q + 1)) = q := by simp
      have h₂ : (K₁.iCycles 0 ⊗ₘ K₂.iCycles (q + 1)) ≫
          (𝟙 (K₁.X 0) ⊗ₘ K₂.d (q + 1) q) = 0 := by
        rw [MonoidalCategory.tensorHom_comp_tensorHom, K₂.iCycles_d]
        simp [MonoidalCategory.tensorHom_def]
      rw [hnext, Category.assoc, pair_comp_d_of_eq P 0 (q + 1) q (by omega)]
      rw [← Category.assoc, Preadditive.comp_add]
      simp only [dite_eq_left True.intro, dite_eq_right (Nat.succ_ne_zero q),
        Nat.succ_sub_one, pow_zero, one_smul, comp_zero, zero_add,
        ← Category.assoc, h₂, zero_comp]
  · have hnext : (ComplexShape.down ℕ).next ((p + 1) + q) = p + q := by
      rw [show p + 1 + q = (p + q) + 1 by omega, ChainComplex.next_nat_succ]
    have h₁ : (K₁.iCycles (p + 1) ⊗ₘ K₂.iCycles q) ≫
        (K₁.d (p + 1) p ⊗ₘ 𝟙 (K₂.X q)) = 0 := by
      rw [MonoidalCategory.tensorHom_comp_tensorHom, K₁.iCycles_d]
      simp [MonoidalCategory.tensorHom_def]
    have h₂ : (K₁.iCycles (p + 1) ⊗ₘ K₂.iCycles q) ≫
        (𝟙 (K₁.X (p + 1)) ⊗ₘ K₂.d q (q - 1)) = 0 := by
      rw [MonoidalCategory.tensorHom_comp_tensorHom, K₂.iCycles_d]
      simp [MonoidalCategory.tensorHom_def]
    rw [hnext, Category.assoc, pair_comp_d_of_eq P (p + 1) q (p + q) (by omega)]
    rw [← Category.assoc, Preadditive.comp_add]
    simp only [dite_eq_right (Nat.succ_ne_zero p), Nat.succ_sub_one]
    by_cases hq : q = 0
    · simp only [dite_eq_left hq, comp_zero, add_zero, ← Category.assoc, h₁, zero_comp]
    · rw [dite_eq_right hq, Preadditive.comp_zsmul]
      simp only [← Category.assoc, h₁, h₂, zero_comp, smul_zero, add_zero]

/-- A left boundary paired with a right cycle factors through an incoming target differential. -/
lemma left_factor_of_chainMap
    (P : ChainGradedPairing K₁ K₂ K₃) (p q : ℕ) [K₂.HasHomology q] :
    ∃ (i' : ℕ) (x : K₁.X (p + 1) ⊗ K₂.cycles q ⟶ K₃.X i'),
      (K₁.d (p + 1) p ⊗ₘ K₂.iCycles q) ≫ P.pair p q =
        x ≫ K₃.d i' (p + q) := by
  let : MonoidalPreadditive C := monoidalPreadditiveOfCurriedTensor (C := C)
  refine ⟨(p + 1) + q,
    (𝟙 (K₁.X (p + 1)) ⊗ₘ K₂.iCycles q) ≫ P.pair (p + 1) q, ?_⟩
  have h₁ : (𝟙 (K₁.X (p + 1)) ⊗ₘ K₂.iCycles q) ≫
      (K₁.d (p + 1) p ⊗ₘ 𝟙 (K₂.X q)) =
      K₁.d (p + 1) p ⊗ₘ K₂.iCycles q := by
    rw [MonoidalCategory.tensorHom_comp_tensorHom]
    simp
  have h₂ : (𝟙 (K₁.X (p + 1)) ⊗ₘ K₂.iCycles q) ≫
      (𝟙 (K₁.X (p + 1)) ⊗ₘ K₂.d q (q - 1)) = 0 := by
    rw [MonoidalCategory.tensorHom_comp_tensorHom, K₂.iCycles_d]
    simp
  symm
  rw [Category.assoc, pair_comp_d_of_eq P (p + 1) q (p + q) (by omega)]
  rw [← Category.assoc, Preadditive.comp_add]
  simp only [dite_eq_right (Nat.succ_ne_zero p), Nat.succ_sub_one]
  by_cases hq : q = 0
  · simp only [dite_eq_left hq, comp_zero, add_zero, ← Category.assoc, h₁]
    simp [pair]
  · rw [dite_eq_right hq, Preadditive.comp_zsmul]
    simp only [← Category.assoc, h₁, h₂, zero_comp, smul_zero, add_zero]
    simp [pair]

/-- Let `P : K₁ ⊗ K₂ → K₃` pair nonnegative chain complexes in a preadditive monoidal
category with tensor additive in each variable. A left cycle paired with a right boundary,
`(i_Z,p ⊗ d₂(q+1,q)) ≫ P_{p,q}`, factors through an incoming differential of `K₃`:
there are a degree `i'` and a map `x : Z_p(K₁) ⊗ K₂,q+1 → K₃,i'` whose composite with
`d₃(i',p+q)` is the paired boundary. -/
lemma right_factor_of_chainMap
    (P : ChainGradedPairing K₁ K₂ K₃) (p q : ℕ) [K₁.HasHomology p] :
    ∃ (i' : ℕ) (x : K₁.cycles p ⊗ K₂.X (q + 1) ⟶ K₃.X i'),
      (K₁.iCycles p ⊗ₘ K₂.d (q + 1) q) ≫ P.pair p q =
        x ≫ K₃.d i' (p + q) := by
  let : MonoidalPreadditive C := monoidalPreadditiveOfCurriedTensor (C := C)
  refine ⟨p + (q + 1),
    ((-1 : ℤ) ^ p) •
      ((K₁.iCycles p ⊗ₘ 𝟙 (K₂.X (q + 1))) ≫ P.pair p (q + 1)), ?_⟩
  have h₁ : (K₁.iCycles p ⊗ₘ 𝟙 (K₂.X (q + 1))) ≫
      (K₁.d p (p - 1) ⊗ₘ 𝟙 (K₂.X (q + 1))) = 0 := by
    rw [MonoidalCategory.tensorHom_comp_tensorHom, K₁.iCycles_d]
    simp
  have h₂ : (K₁.iCycles p ⊗ₘ 𝟙 (K₂.X (q + 1))) ≫
      (𝟙 (K₁.X p) ⊗ₘ K₂.d (q + 1) q) =
      K₁.iCycles p ⊗ₘ K₂.d (q + 1) q := by
    rw [MonoidalCategory.tensorHom_comp_tensorHom]
    simp
  have hs : ((-1 : ℤ) ^ p) * ((-1 : ℤ) ^ p) = 1 := by
    rw [← pow_add, ← two_mul]
    simp
  rw [Preadditive.zsmul_comp, Category.assoc,
    pair_comp_d_of_eq P p (q + 1) (p + q) (by omega)]
  rw [← Category.assoc, Preadditive.comp_add]
  simp only [dite_eq_right (Nat.succ_ne_zero q), Nat.succ_sub_one]
  by_cases hp : p = 0
  · rw [dite_eq_left hp]
    simp only [comp_zero, zero_add, Preadditive.comp_zsmul,
      ← Category.assoc, h₂]
    rw [Preadditive.zsmul_comp, smul_smul, hs, one_smul]
    simp [pair]
  · rw [dite_eq_right hp, Preadditive.comp_zsmul]
    simp only [← Category.assoc, h₁, h₂, zero_comp, zero_add]
    rw [Preadditive.zsmul_comp, smul_smul, hs, one_smul]
    simp [pair]

end ChainGradedPairing

end HomologicalComplex
