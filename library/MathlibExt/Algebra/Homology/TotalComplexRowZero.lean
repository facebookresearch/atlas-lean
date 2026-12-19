/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.TotalComplex
public import Mathlib.Algebra.Homology.Additive
public import MathlibExt.Algebra.Homology.TensorSignsDownInt
public import Lean.Elab.Tactic.Omega

public section

universe u v

open CategoryTheory

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- The total-component map induced by a chain map from `B.flip.X 0`, using
the canonical integer tensor signs and the zero second-degree summands. -/
noncomputable def totalDescOfRowZeroComponent
    (B : HomologicalComplex₂ C (ComplexShape.down ℤ) (ComplexShape.down ℤ))
    (K : ChainComplex C ℤ) (a : B.flip.X 0 ⟶ K)
    [B.HasTotal (ComplexShape.down ℤ)] (n : ℤ) :
    (B.total (ComplexShape.down ℤ)).X n ⟶ K.X n := by
  classical
  exact B.totalDesc (c₁₂ := ComplexShape.down ℤ)
    (fun p q h => if hq : q = 0 then
      eqToHom (congrArg (fun t : ℤ => (B.X p).X t) hq) ≫ a.f p ≫
        eqToHom (congrArg K.X (by change p + q = n at h; omega))
      else 0)

/-- The zero second-degree inclusion reads the given row chain map. -/
theorem ι_totalDescOfRowZeroComponent_zero
    (B : HomologicalComplex₂ C (ComplexShape.down ℤ) (ComplexShape.down ℤ))
    (K : ChainComplex C ℤ) (a : B.flip.X 0 ⟶ K)
    [B.HasTotal (ComplexShape.down ℤ)] (p : ℤ) :
    B.ιTotal (ComplexShape.down ℤ) p 0 p (by simp) ≫
      totalDescOfRowZeroComponent B K a p = a.f p := by
  simp [totalDescOfRowZeroComponent, HomologicalComplex₂.ι_totalDesc]

/-- Every inclusion with nonzero second degree is killed by the component map. -/
theorem ι_totalDescOfRowZeroComponent_ne_zero
    (B : HomologicalComplex₂ C (ComplexShape.down ℤ) (ComplexShape.down ℤ))
    (K : ChainComplex C ℤ) (a : B.flip.X 0 ⟶ K)
    [B.HasTotal (ComplexShape.down ℤ)] (p q j : ℤ)
    (hpq : p + q = j) (hq : q ≠ 0) :
    B.ιTotal (ComplexShape.down ℤ) p q j hpq ≫
      totalDescOfRowZeroComponent B K a j = 0 := by
  simp [totalDescOfRowZeroComponent, HomologicalComplex₂.ι_totalDesc, hq]

/-- The primitive boundary condition makes the row-zero component maps commute
with the total differential. The canonical horizontal sign is one and the
vertical sign multiplies a zero boundary composite. -/
theorem totalDescOfRowZeroComponent_comm
    (B : HomologicalComplex₂ C (ComplexShape.down ℤ) (ComplexShape.down ℤ))
    (K : ChainComplex C ℤ) (a : B.flip.X 0 ⟶ K)
    (ha : B.flip.d 1 0 ≫ a = 0) [B.HasTotal (ComplexShape.down ℤ)] (n : ℤ) :
    totalDescOfRowZeroComponent B K a (n + 1) ≫ K.d (n + 1) n =
      (B.total (ComplexShape.down ℤ)).d (n + 1) n ≫
        totalDescOfRowZeroComponent B K a n := by
  classical
  have h0 := ι_totalDescOfRowZeroComponent_zero B K a
  have hne := ι_totalDescOfRowZeroComponent_ne_zero B K a
  have ha0 (p : ℤ) : (B.X p).d 1 0 ≫ a.f p = 0 :=
    congrArg (fun f : B.flip.X 1 ⟶ K => f.f p) ha
  have hε₁ (p q : ℤ) :
      ComplexShape.ε₁ (ComplexShape.down ℤ) (ComplexShape.down ℤ)
        (ComplexShape.down ℤ) ⟨p, q⟩ = 1 := rfl
  have hD (p q p' q' : ℤ) (hpq : p + q = n + 1)
      (hp : (ComplexShape.down ℤ).Rel p p')
      (hq : (ComplexShape.down ℤ).Rel q q')
      (hh : p' + q = n) (hv : p + q' = n) :
      B.ιTotal (ComplexShape.down ℤ) p q (n + 1) hpq ≫
          (B.total (ComplexShape.down ℤ)).d (n + 1) n ≫
            totalDescOfRowZeroComponent B K a n =
        (B.d p p').f q ≫
            (B.ιTotal (ComplexShape.down ℤ) p' q n hh ≫
              totalDescOfRowZeroComponent B K a n) +
          ComplexShape.ε₂ (ComplexShape.down ℤ) (ComplexShape.down ℤ)
              (ComplexShape.down ℤ) ⟨p, q⟩ •
            ((B.X p).d q q' ≫
              (B.ιTotal (ComplexShape.down ℤ) p q' n hv ≫
                totalDescOfRowZeroComponent B K a n)) := by
    change B.ιTotal (ComplexShape.down ℤ) p q (n + 1) hpq ≫
      ((B.D₁ (ComplexShape.down ℤ) (n + 1) n +
        B.D₂ (ComplexShape.down ℤ) (n + 1) n) ≫
          totalDescOfRowZeroComponent B K a n) = _
    rw [← Category.assoc, Preadditive.comp_add, Preadditive.add_comp,
      HomologicalComplex₂.ι_D₁ (K := B) (c₁₂ := ComplexShape.down ℤ)
        (n + 1) n p q hpq,
      HomologicalComplex₂.ι_D₂ (K := B) (c₁₂ := ComplexShape.down ℤ)
        (n + 1) n p q hpq,
      HomologicalComplex₂.d₁_eq (K := B) (c₁₂ := ComplexShape.down ℤ)
        hp q n hh,
      HomologicalComplex₂.d₂_eq (K := B) (c₁₂ := ComplexShape.down ℤ)
        p hq n hv]
    simp only [hε₁, one_smul, CategoryTheory.Linear.units_smul_comp, Category.assoc]
  apply HomologicalComplex₂.total.hom_ext (K := B) (c₁₂ := ComplexShape.down ℤ)
  intro p q hpq
  change p + q = n + 1 at hpq
  by_cases hq0 : q = 0
  · subst q
    have hp : p = n + 1 := by omega
    subst p
    have hL :
        B.ιTotal (ComplexShape.down ℤ) (n + 1) 0 (n + 1) hpq ≫
            (totalDescOfRowZeroComponent B K a (n + 1) ≫ K.d (n + 1) n) =
          a.f (n + 1) ≫ K.d (n + 1) n := by
      rw [← Category.assoc, h0]
    rw [hL, hD (n + 1) 0 n (-1) hpq
      (ComplexShape.down_mk (n + 1) n (by omega))
      (ComplexShape.down_mk 0 (-1) (by omega)) (by omega) (by omega),
      h0 n, hne (n + 1) (-1) n (by omega) (by omega)]
    simp only [comp_zero, smul_zero, add_zero]
    change a.f (n + 1) ≫ K.d (n + 1) n =
      (B.flip.X 0).d (n + 1) n ≫ a.f n
    exact a.comm (n + 1) n
  · by_cases hq1 : q = 1
    · subst q
      have hp : p = n := by omega
      subst p
      have hL :
          B.ιTotal (ComplexShape.down ℤ) n 1 (n + 1) hpq ≫
              (totalDescOfRowZeroComponent B K a (n + 1) ≫ K.d (n + 1) n) = 0 := by
        rw [← Category.assoc, hne n 1 (n + 1) hpq (by omega), zero_comp]
      rw [hL, hD n 1 (n - 1) 0 hpq
        (ComplexShape.down_mk n (n - 1) (by omega))
        (ComplexShape.down_mk 1 0 (by omega)) (by omega) (by omega),
        hne (n - 1) 1 n (by omega) (by omega), h0 n]
      simp only [comp_zero, zero_add, ha0 n, smul_zero]
    · have hL :
          B.ιTotal (ComplexShape.down ℤ) p q (n + 1) hpq ≫
              (totalDescOfRowZeroComponent B K a (n + 1) ≫ K.d (n + 1) n) = 0 := by
        rw [← Category.assoc, hne p q (n + 1) hpq hq0, zero_comp]
      rw [hL, hD p q (p - 1) (q - 1) hpq
        (ComplexShape.down_mk p (p - 1) (by omega))
        (ComplexShape.down_mk q (q - 1) (by omega)) (by omega) (by omega),
        hne (p - 1) q n (by omega) hq0,
        hne p (q - 1) n (by omega) (by omega)]
      simp only [comp_zero, smul_zero, zero_add]

/-- The total chain map induced by the row-zero chain map and its
primitive boundary condition, for the canonical integer tensor signs. -/
noncomputable def totalDescOfRowZero
    (B : HomologicalComplex₂ C (ComplexShape.down ℤ) (ComplexShape.down ℤ))
    (K : ChainComplex C ℤ) (a : B.flip.X 0 ⟶ K)
    (ha : B.flip.d 1 0 ≫ a = 0) [B.HasTotal (ComplexShape.down ℤ)] :
    B.total (ComplexShape.down ℤ) ⟶ K where
  f := fun n => totalDescOfRowZeroComponent B K a n
  comm' := by
    intro i j hij
    change j + 1 = i at hij
    subst i
    exact totalDescOfRowZeroComponent_comm B K a ha j

/-- The total chain map has the stated component construction. -/
@[simp]
theorem totalDescOfRowZero_f
    (B : HomologicalComplex₂ C (ComplexShape.down ℤ) (ComplexShape.down ℤ))
    (K : ChainComplex C ℤ) (a : B.flip.X 0 ⟶ K)
    (ha : B.flip.d 1 0 ≫ a = 0) [B.HasTotal (ComplexShape.down ℤ)] (n : ℤ) :
    (totalDescOfRowZero B K a ha).f n = totalDescOfRowZeroComponent B K a n := rfl

/-- The total chain map reads the given row map on the zero second-degree inclusion. -/
theorem ι_totalDescOfRowZero_zero
    (B : HomologicalComplex₂ C (ComplexShape.down ℤ) (ComplexShape.down ℤ))
    (K : ChainComplex C ℤ) (a : B.flip.X 0 ⟶ K)
    (ha : B.flip.d 1 0 ≫ a = 0) [B.HasTotal (ComplexShape.down ℤ)] (p : ℤ) :
    B.ιTotal (ComplexShape.down ℤ) p 0 p (by simp) ≫
      (totalDescOfRowZero B K a ha).f p = a.f p := by
  exact ι_totalDescOfRowZeroComponent_zero B K a p

/-- The total chain map kills every total inclusion with nonzero second degree. -/
theorem ι_totalDescOfRowZero_ne_zero
    (B : HomologicalComplex₂ C (ComplexShape.down ℤ) (ComplexShape.down ℤ))
    (K : ChainComplex C ℤ) (a : B.flip.X 0 ⟶ K)
    (ha : B.flip.d 1 0 ≫ a = 0) [B.HasTotal (ComplexShape.down ℤ)]
    (p q : ℤ) (hq : q ≠ 0) :
    B.ιTotal (ComplexShape.down ℤ) p q (p + q) rfl ≫
      (totalDescOfRowZero B K a ha).f (p + q) = 0 := by
  exact ι_totalDescOfRowZeroComponent_ne_zero B K a p q (p + q) rfl hq

/-- The row-zero total chain map is uniquely determined by its canonical
zero and nonzero second-degree inclusion coordinates. -/
theorem totalDescOfRowZero_unique
    (B : HomologicalComplex₂ C (ComplexShape.down ℤ) (ComplexShape.down ℤ))
    (K : ChainComplex C ℤ) (a : B.flip.X 0 ⟶ K)
    (ha : B.flip.d 1 0 ≫ a = 0) [B.HasTotal (ComplexShape.down ℤ)]
    (g : B.total (ComplexShape.down ℤ) ⟶ K)
    (h0 : ∀ p : ℤ, B.ιTotal (ComplexShape.down ℤ) p 0 p (by simp) ≫ g.f p = a.f p)
    (hne : ∀ p q : ℤ, q ≠ 0 →
      B.ιTotal (ComplexShape.down ℤ) p q (p + q) rfl ≫ g.f (p + q) = 0) :
    g = totalDescOfRowZero B K a ha := by
  apply HomologicalComplex.hom_ext
  intro n
  apply HomologicalComplex₂.total.hom_ext (K := B) (c₁₂ := ComplexShape.down ℤ)
  intro p q hpq
  change p + q = n at hpq
  subst n
  by_cases hq : q = 0
  · subst q
    simpa only [add_zero] using
      (h0 p).trans (ι_totalDescOfRowZero_zero B K a ha p).symm
  · exact (hne p q hq).trans
      (ι_totalDescOfRowZero_ne_zero B K a ha p q hq).symm

/-- Postcomposing the row map postcomposes its induced total chain map. -/
theorem totalDescOfRowZero_comp
    (B : HomologicalComplex₂ C (ComplexShape.down ℤ) (ComplexShape.down ℤ))
    (K L : ChainComplex C ℤ) (a : B.flip.X 0 ⟶ K)
    (ha : B.flip.d 1 0 ≫ a = 0) (f : K ⟶ L)
    [B.HasTotal (ComplexShape.down ℤ)] :
    totalDescOfRowZero B K a ha ≫ f =
      totalDescOfRowZero B L (a ≫ f) (by rw [← Category.assoc, ha, zero_comp]) := by
  apply totalDescOfRowZero_unique B L (a ≫ f)
    (by rw [← Category.assoc, ha, zero_comp]) (totalDescOfRowZero B K a ha ≫ f)
  · intro p
    change B.ιTotal (ComplexShape.down ℤ) p 0 p (by simp) ≫
      ((totalDescOfRowZero B K a ha).f p ≫ f.f p) = a.f p ≫ f.f p
    rw [← Category.assoc, ι_totalDescOfRowZero_zero B K a ha p]
  · intro p q hq
    change B.ιTotal (ComplexShape.down ℤ) p q (p + q) rfl ≫
      ((totalDescOfRowZero B K a ha).f (p + q) ≫ f.f (p + q)) = 0
    rw [← Category.assoc, ι_totalDescOfRowZero_ne_zero B K a ha p q hq, zero_comp]

/-- The zero row map induces the zero total chain map. -/
theorem totalDescOfRowZero_zero
    (B : HomologicalComplex₂ C (ComplexShape.down ℤ) (ComplexShape.down ℤ))
    (K : ChainComplex C ℤ) [B.HasTotal (ComplexShape.down ℤ)] :
    totalDescOfRowZero B K 0 (by simp) = 0 := by
  symm
  apply totalDescOfRowZero_unique B K 0 (by simp) 0
  · intro p
    simp
  · intro p q hq
    simp

/-- Adding the row maps adds their induced total chain maps. -/
theorem totalDescOfRowZero_add
    (B : HomologicalComplex₂ C (ComplexShape.down ℤ) (ComplexShape.down ℤ))
    (K : ChainComplex C ℤ) (a b : B.flip.X 0 ⟶ K)
    (ha : B.flip.d 1 0 ≫ a = 0) (hb : B.flip.d 1 0 ≫ b = 0)
    [B.HasTotal (ComplexShape.down ℤ)] :
    totalDescOfRowZero B K (a + b)
        (by rw [Preadditive.comp_add, ha, hb, add_zero]) =
      totalDescOfRowZero B K a ha + totalDescOfRowZero B K b hb := by
  symm
  apply totalDescOfRowZero_unique B K (a + b)
    (by rw [Preadditive.comp_add, ha, hb, add_zero])
    (totalDescOfRowZero B K a ha + totalDescOfRowZero B K b hb)
  · intro p
    change B.ιTotal (ComplexShape.down ℤ) p 0 p (by simp) ≫
      ((totalDescOfRowZero B K a ha).f p + (totalDescOfRowZero B K b hb).f p) =
        a.f p + b.f p
    rw [Preadditive.comp_add, ι_totalDescOfRowZero_zero B K a ha p,
      ι_totalDescOfRowZero_zero B K b hb p]
  · intro p q hq
    change B.ιTotal (ComplexShape.down ℤ) p q (p + q) rfl ≫
      ((totalDescOfRowZero B K a ha).f (p + q) +
        (totalDescOfRowZero B K b hb).f (p + q)) = 0
    rw [Preadditive.comp_add, ι_totalDescOfRowZero_ne_zero B K a ha p q hq,
      ι_totalDescOfRowZero_ne_zero B K b hb p q hq, add_zero]

end HomologicalComplex₂
