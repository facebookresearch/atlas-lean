/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.ShortComplex.SnakeLemma
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic

/-!
# An integral split-row boundary with nonzero two-torsion

Consider the split row `ℤ → ℤ ⊞ ℤ → ℤ`. Its endomorphism has first
component multiplication by two, last component zero and middle matrix
`[[2, 1], [0, 0]]`. The snake boundary sends the generator of the last
kernel to the first cokernel projection. Reduction modulo two detects
this class, while multiplication by two annihilates the entire boundary.

The kernel point and cokernel readout are built from the categorical
kernel and cokernel of this row endomorphism. No kernel or quotient
identification is assumed.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace MathlibExtTest.SnakeIntegerBoundary

open CategoryTheory CategoryTheory.Limits

/-- The coefficient module is the additive group of integers.

\(Z=\mathbb Z\).

Source: derived here. -/
abbrev Z : ModuleCat ℤ := ModuleCat.of ℤ ℤ

/-- The split row has the inclusion into the first summand and projection from the second.

\(\mathbb Z\hookrightarrow\mathbb Z\oplus\mathbb Z\twoheadrightarrow\mathbb Z\).

Source: derived here. -/
def row : ShortComplex (ModuleCat ℤ) :=
  ShortComplex.mk (biprod.inl : Z ⟶ Z ⊞ Z) (biprod.snd : Z ⊞ Z ⟶ Z) (by simp)

/-- The biproduct retraction and section split the row.

\(r=\pi_1,\ s=\iota_2\).

Source: derived here. -/
def splitting : row.Splitting := ShortComplex.Splitting.ofHasBinaryBiproduct Z Z

/-- The first endpoint map is multiplication by two.

\(a=2\,1_Z\).

Source: derived here. -/
def two : Z ⟶ Z := (2 : ℤ) • 𝟙 Z

/-- The middle map doubles the first summand and adds the second into the first.

\(M(x,y)=(2x+y,0)\).

Source: derived here. -/
def middle : Z ⊞ Z ⟶ Z ⊞ Z :=
  biprod.desc (two ≫ biprod.inl) (biprod.inl : Z ⟶ Z ⊞ Z)

/-- The three maps form an endomorphism of the split row.

\((2\,1_Z,M,0):\operatorname{row}\to\operatorname{row}\).

Source: derived here. -/
def arrow : row ⟶ row where
  τ₁ := two
  τ₂ := middle
  τ₃ := 0
  comm₁₂ := by
    change two ≫ biprod.inl = biprod.inl ≫ middle
    simp [middle]
  comm₂₃ := by
    change middle ≫ biprod.snd = biprod.snd ≫ (0 : Z ⟶ Z)
    simp [middle, Category.assoc]

/-- The categorical kernel and cokernel of the endomorphism give a snake diagram.

\(\ker M\to\operatorname{row}\to\operatorname{row}\to\operatorname{coker}M\).

Source: derived here. -/
def snake : ShortComplex.SnakeInput (ModuleCat ℤ) where
  L₀ := kernel arrow
  L₁ := row
  L₂ := row
  L₃ := cokernel arrow
  v₀₁ := kernel.ι arrow
  v₁₂ := arrow
  v₂₃ := cokernel.π arrow
  w₀₂ := kernel.condition arrow
  w₁₃ := cokernel.condition arrow
  h₀ := kernelIsKernel arrow
  h₃ := cokernelIsCokernel arrow
  L₁_exact := by exact splitting.exact
  epi_L₁_g := by exact splitting.epi_g
  L₂_exact := by exact splitting.exact
  mono_L₂_f := by exact splitting.mono_f

/-- The auxiliary row has both differentials zero.

\(Z\xrightarrow{0}Z\xrightarrow{0}Z\).

Source: derived here. -/
def zeroRow : ShortComplex (ModuleCat ℤ) := ShortComplex.mk (0 : Z ⟶ Z) 0 (by simp)

/-- The identity last component and two zero components map into the split row.

\((0,0,1_Z):\operatorname{zeroRow}\to\operatorname{row}\).

Source: derived here. -/
def kernelPointRow : zeroRow ⟶ row :=
  ShortComplex.homMk 0 0 (𝟙 Z) (by dsimp [zeroRow, row]; simp)
    (by dsimp [zeroRow, row]; simp)

/-- This row morphism is annihilated by the endomorphism.

\((0,0,1_Z)\star(2\,1_Z,M,0)=0\).

Source: derived here. -/
theorem kernelPointRow_comp_arrow : kernelPointRow ≫ arrow = 0 := by
  apply ShortComplex.hom_ext
  · change (0 : Z ⟶ Z) ≫ two = 0
    simp
  · change (0 : Z ⟶ Z ⊞ Z) ≫ middle = 0
    simp
  · change (𝟙 Z) ≫ (0 : Z ⟶ Z) = 0
    simp

/-- The last component of the kernel lift is a point of the last kernel.

\(\gamma:Z\to(\ker M)_3\).

Source: derived here. -/
def kernelPoint : Z ⟶ snake.L₀.X₃ :=
  (kernel.lift arrow kernelPointRow (by exact kernelPointRow_comp_arrow)).τ₃

/-- The last kernel inclusion carries the point to the identity.

\(\gamma\star(v_{01})_3=1_Z\).

Source: derived here. -/
theorem kernelPoint_inc : kernelPoint ≫ snake.v₀₁.τ₃ = 𝟙 Z := by
  have h := congrArg ShortComplex.Hom.τ₃
    (kernel.lift_ι arrow kernelPointRow (by exact kernelPointRow_comp_arrow))
  change kernelPoint ≫ snake.v₀₁.τ₃ = 𝟙 Z at h
  exact h

/-- The point is an isomorphism because the last kernel inclusion is monic.

\(Z\simeq(\ker M)_3\).

Source: derived here. -/
def kernelPointIso : Z ≅ snake.L₀.X₃ where
  hom := kernelPoint
  inv := snake.v₀₁.τ₃
  hom_inv_id := by exact kernelPoint_inc
  inv_hom_id := by
    apply (cancel_mono snake.v₀₁.τ₃).1
    rw [Category.assoc, kernelPoint_inc, Category.comp_id, Category.id_comp]

/-- The connecting map carries this kernel point to the first cokernel projection.

\(\gamma\star\delta=(v_{23})_1\).

Source: derived here. -/
theorem kernelPoint_delta : kernelPoint ≫ snake.δ = snake.v₂₃.τ₁ := by
  have h₂ : (biprod.inr : Z ⟶ Z ⊞ Z) ≫ snake.L₁.g =
      kernelPoint ≫ snake.v₀₁.τ₃ := by
    rw [kernelPoint_inc]
    change biprod.inr ≫ biprod.snd = 𝟙 Z
    simp
  have h₁ : (𝟙 Z) ≫ snake.L₂.f =
      (biprod.inr : Z ⟶ Z ⊞ Z) ≫ snake.v₁₂.τ₂ := by
    change (𝟙 Z) ≫ biprod.inl = biprod.inr ≫ middle
    simp [middle]
  simpa only [Category.id_comp] using
    (snake.δ_eq kernelPoint (biprod.inr : Z ⟶ Z ⊞ Z) (𝟙 Z) h₂ h₁)

/-- The inverse kernel coordinate gives a formula for the entire connecting map.

\(\delta=(v_{01})_3\star(v_{23})_1\).

Source: derived here. -/
theorem delta_formula : snake.δ = snake.v₀₁.τ₃ ≫ snake.v₂₃.τ₁ := by
  apply (cancel_epi kernelPointIso.hom).1
  change kernelPoint ≫ snake.δ = kernelPoint ≫ snake.v₀₁.τ₃ ≫ snake.v₂₃.τ₁
  rw [kernelPoint_delta, ← Category.assoc, kernelPoint_inc, Category.id_comp]

/-- The first cokernel projection is annihilated by multiplication by two.

\(2\,(v_{23})_1=0\).

Source: derived here. -/
theorem two_cokernelProjection : (2 : ℤ) • snake.v₂₃.τ₁ = 0 := by
  have h := congrArg ShortComplex.Hom.τ₁ (cokernel.condition arrow)
  change two ≫ snake.v₂₃.τ₁ = 0 at h
  simpa only [two, Preadditive.zsmul_comp, Category.id_comp] using h

/-- Multiplication by two annihilates the connecting map.

\(2\,\delta=0\).

Source: derived here. -/
theorem two_delta : (2 : ℤ) • snake.δ = 0 := by
  rw [delta_formula, ← Preadditive.comp_zsmul, two_cokernelProjection, comp_zero]

/-- The target for the readout is the integer module on the residues modulo two.

\(V=\mathbb Z/2\mathbb Z\).

Source: derived here. -/
abbrev V : ModuleCat ℤ := ModuleCat.of ℤ (ZMod 2)

/-- Reduction sends an integer to its residue times the identity residue.

\(\rho(n)=n\,1_V\).

Source: derived here. -/
def reduction : Z ⟶ V := ModuleCat.ofHom
  { toFun := fun n => n • (1 : ZMod 2)
    map_add' := by intro m n; exact add_smul m n (1 : ZMod 2)
    map_smul' := by
      intro r n
      simpa only [smul_eq_mul] using (smul_smul r n (1 : ZMod 2)).symm }

/-- Doubling followed by reduction is zero.

\(2\,1_Z\star\rho=0\).

Source: derived here. -/
theorem two_reduction : two ≫ reduction = 0 := by
  ext n
  change ((2 : ℤ) • n) • (1 : ZMod 2) = 0
  norm_num [smul_eq_mul, zsmul_eq_mul]

/-- The residue-valued auxiliary row has zero differentials.

\(V\xrightarrow{0}V\xrightarrow{0}V\).

Source: derived here. -/
def quotientRow : ShortComplex (ModuleCat ℤ) := ShortComplex.mk (0 : V ⟶ V) 0 (by simp)

/-- Reduction on the first endpoint and zero on the other endpoints form a row morphism.

\((\rho,0,0):\operatorname{row}\to\operatorname{quotientRow}\).

Source: derived here. -/
def quotientRowMap : row ⟶ quotientRow :=
  ShortComplex.homMk reduction 0 0 (by dsimp [row, quotientRow]; simp)
    (by dsimp [row, quotientRow]; simp)

/-- The endomorphism followed by this residue row map is zero.

\((2\,1_Z,M,0)\star(\rho,0,0)=0\).

Source: derived here. -/
theorem arrow_comp_quotientRowMap : arrow ≫ quotientRowMap = 0 := by
  apply ShortComplex.hom_ext
  · change two ≫ reduction = 0
    exact two_reduction
  · change middle ≫ (0 : Z ⊞ Z ⟶ V) = 0
    simp
  · change (0 : Z ⟶ Z) ≫ (0 : Z ⟶ V) = 0
    simp

/-- The first component of the categorical cokernel descent reads the residue class.

\(q:(\operatorname{coker}M)_1\to V\).

Source: derived here. -/
def cokernelReadout : snake.L₃.X₁ ⟶ V :=
  (cokernel.desc arrow quotientRowMap (by exact arrow_comp_quotientRowMap)).τ₁

/-- The first cokernel projection followed by the readout is reduction.

\((v_{23})_1\star q=\rho\).

Source: derived here. -/
theorem cokernelProjection_readout : snake.v₂₃.τ₁ ≫ cokernelReadout = reduction := by
  have h := congrArg ShortComplex.Hom.τ₁
    (cokernel.π_desc arrow quotientRowMap (by exact arrow_comp_quotientRowMap))
  change snake.v₂₃.τ₁ ≫ cokernelReadout = reduction at h
  exact h

/-- The connecting point has residue one under the readout.

\(\gamma\star\delta\star q=\rho\).

Source: derived here. -/
theorem kernelPoint_delta_readout : kernelPoint ≫ snake.δ ≫ cokernelReadout = reduction := by
  rw [← Category.assoc, kernelPoint_delta, cokernelProjection_readout]

/-- The residue-one evaluation proves that the connecting map is nonzero.

\(\delta\ne0\).

Source: derived here. -/
theorem delta_ne_zero : snake.δ ≠ 0 := by
  intro h
  have e := kernelPoint_delta_readout
  simp only [h, zero_comp, comp_zero] at e
  have v := congrArg (fun f : Z ⟶ V => f (1 : ℤ)) e
  norm_num [reduction] at v

/-- The nonzero doubled kernel point shows that the connecting map is not monic.

\(\neg\operatorname{Mono}(\delta)\).

Source: derived here. -/
theorem delta_not_mono : ¬ Mono snake.δ := by
  intro h
  letI := h
  have e : (two ≫ kernelPoint) ≫ snake.δ = (0 : Z ⟶ snake.L₀.X₃) ≫ snake.δ := by
    rw [Category.assoc, kernelPoint_delta, zero_comp]
    simpa only [two, Preadditive.zsmul_comp, Category.id_comp] using two_cokernelProjection
  have f := (cancel_mono snake.δ).1 e
  have g := congrArg (fun k : Z ⟶ snake.L₀.X₃ => k ≫ snake.v₀₁.τ₃) f
  rw [Category.assoc, kernelPoint_inc, Category.comp_id, zero_comp] at g
  have v := congrArg (fun k : Z ⟶ Z => k (1 : ℤ)) g
  norm_num [two] at v

end MathlibExtTest.SnakeIntegerBoundary
