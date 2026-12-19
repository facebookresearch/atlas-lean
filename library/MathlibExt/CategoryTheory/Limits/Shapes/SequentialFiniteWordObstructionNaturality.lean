/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialFiniteWordLimitExactSequence

/-!
# Naturality of the finite-word coefficient obstruction

A morphism of actual coefficient short exact sequences consists of the two
original row maps, intertwining the row endomorphisms and every finite word
letter. It supplies a genuine morphism of native snake inputs. Hence the
positive finite-word obstruction is natural under these actual coefficient
maps, including noninvertible maps.

The naturality square uses the native last relation-kernel map and first
relation-quotient map. Its proof is the native snake naturality theorem,
transported through the actual projection charts. No equality with a native
right-derived connecting map or a result-isomorphism hypothesis is used.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe uR vM

namespace CategoryTheory.Limits.PeriodicGeneral.FiniteExact

variable {R : Type uR} [Ring R] {d : ℕ}

/-- **A genuine coefficient morphism of finite-word short exact data.**
For two actual coefficient sequences \(D,E\) over \(R\) with the same length
\(d\), retain row maps \(a:M_D\to M_E\), \(b:N_D\to N_E\) satisfying
\[
t_Da=at_E,\qquad w_{D,i}a=bw_{E,i}.
\]
The maps need not be mono, epi, invertible, or induced by a flat functor.

Source: derived here. -/
structure CoefficientHom (D E : CoefficientSequence.{uR, vM} R d) where
  M : D.M ⟶ E.M
  N : D.N ⟶ E.N
  comm_t : D.t ≫ M = M ≫ E.t
  comm_w : ∀ i, D.w i ≫ M = N ≫ E.w i

variable {D E F : CoefficientSequence.{uR, vM} R d}
  (μ : CoefficientHom D E) (hd : 0 < d)

/-- **The actual pair-row coefficient morphism.** For \(\mu=(a,b):D\to E\),
use the original componentwise maps:
\[
P(\mu)_j=(a_j,b_j):M_{D,j}\times N_{D,j}\to M_{E,j}\times N_{E,j}.
\]
The row squares follow from the original two coefficient row morphisms.

Source: derived here. -/
def CoefficientHom.pairMap : D.pairRow ⟶ E.pairRow where
  τ₁ := PeriodTwo.pairMap μ.M.τ₁ μ.N.τ₁
  τ₂ := PeriodTwo.pairMap μ.M.τ₂ μ.N.τ₂
  τ₃ := PeriodTwo.pairMap μ.M.τ₃ μ.N.τ₃
  comm₁₂ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact Prod.ext (congrArg (fun f => f.hom x.1) μ.M.comm₁₂)
      (congrArg (fun f => f.hom x.2) μ.N.comm₁₂)
  comm₂₃ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact Prod.ext (congrArg (fun f => f.hom x.1) μ.M.comm₂₃)
      (congrArg (fun f => f.hom x.2) μ.N.comm₂₃)

/-- **The original finite relation is natural as a row morphism.**
For \(\mu=(a,b):D\to E\) and \(d>0\),
\[
P(\mu)\rho_E=\rho_Da.
\]
The proof uses only the given endomorphism and word intertwining squares.

Source: derived here. -/
theorem CoefficientHom.relation_naturality :
    μ.pairMap ≫ E.relationMap hd = D.relationMap hd ≫ μ.M := by
  apply ShortComplex.Hom.ext
  · exact finiteRelation_naturality _ _ d hd _ _ μ.M.τ₁ μ.N.τ₁
      (congrArg (fun f => f.τ₁) μ.comm_t)
      (fun i => congrArg (fun f => f.τ₁) (μ.comm_w i))
  · exact finiteRelation_naturality _ _ d hd _ _ μ.M.τ₂ μ.N.τ₂
      (congrArg (fun f => f.τ₂) μ.comm_t)
      (fun i => congrArg (fun f => f.τ₂) (μ.comm_w i))
  · exact finiteRelation_naturality _ _ d hd _ _ μ.M.τ₃ μ.N.τ₃
      (congrArg (fun f => f.τ₃) μ.comm_t)
      (fun i => congrArg (fun f => f.τ₃) (μ.comm_w i))

/-- **The actual coefficient morphism induces a native snake morphism.**
For \(\mu:D\to E\) and \(d>0\), use the native row kernel and cokernel maps
of the original relation square:
\[
\operatorname{Snake}(\mu):\operatorname{Snake}(D)\to\operatorname{Snake}(E).
\]
The two middle row maps are exactly \(P(\mu)\) and \(a\).

Source: derived here. -/
def CoefficientHom.snakeMap : D.coefficientSnake hd ⟶ E.coefficientSnake hd where
  f₀ := kernel.map (D.relationMap hd) (E.relationMap hd) μ.pairMap μ.M
    (μ.relation_naturality hd).symm
  f₁ := μ.pairMap
  f₂ := μ.M
  f₃ := cokernel.map (D.relationMap hd) (E.relationMap hd) μ.pairMap μ.M
    (μ.relation_naturality hd).symm
  comm₀₁ := by simp [kernel.map]
  comm₁₂ := μ.relation_naturality hd
  comm₂₃ := by simp [cokernel.map]

/-- **The actual last-kernel coefficient map.** For \(\mu:D\to E\),
the last component of its original relation square induces
\[
K_3(\mu):\ker\rho_{D,3}\to\ker\rho_{E,3}.
\]

Source: derived here. -/
abbrev CoefficientHom.lastKernelMap := kernel.map D.relation₃ E.relation₃
  μ.pairMap.τ₃ μ.M.τ₃
    (congrArg (fun f => f.τ₃) (μ.relation_naturality hd).symm)

/-- **The actual first-quotient coefficient map.** For \(\mu:D\to E\),
\[
C_1(\mu):\operatorname{coker}\rho_{D,1}\to\operatorname{coker}\rho_{E,1}
\]
is the native quotient map induced by its first original relation square.

Source: derived here. -/
abbrev CoefficientHom.firstCokernelMap := cokernel.map D.relation₁ E.relation₁
  μ.pairMap.τ₁ μ.M.τ₁
    (congrArg (fun f => f.τ₁) (μ.relation_naturality hd).symm)

/-- **The actual middle-quotient coefficient map.** For \(\mu:D\to E\),
\[
C_2(\mu):\operatorname{coker}\rho_{D,2}\to\operatorname{coker}\rho_{E,2}
\]
is induced by the middle original relation square.

Source: derived here. -/
abbrev CoefficientHom.middleCokernelMap := cokernel.map D.relation₂ E.relation₂
  μ.pairMap.τ₂ μ.M.τ₂
    (congrArg (fun f => f.τ₂) (μ.relation_naturality hd).symm)

/-- **The last native kernel chart is natural.** For \(\mu:D\to E\),
\[
H_{D,3}K_3(\mu)=\operatorname{Snake}(\mu)_0.\tau_3H_{E,3}.
\]
The square is native kernel-comparison naturality at the actual row morphisms.

Source: derived here. -/
theorem CoefficientHom.lastKernelChart_naturality :
    (D.kernelChart₃ hd).hom ≫ μ.lastKernelMap hd =
      (μ.snakeMap hd).f₀.τ₃ ≫ (E.kernelChart₃ hd).hom := by
  simpa only [PreservesKernel.iso_hom] using
    (kernelComparison_comp_kernel_map (D.relationMap hd) ShortComplex.π₃
      (E.relationMap hd) μ.pairMap μ.M (μ.relation_naturality hd).symm)

/-- **The first native quotient chart is natural.** For \(\mu:D\to E\),
\[
Q_{D,1}C_1(\mu)=\operatorname{Snake}(\mu)_3.\tau_1Q_{E,1}.
\]
The proof retains the actual original quotient projections.

Source: derived here. -/
theorem CoefficientHom.firstCokernelChart_naturality :
    (D.cokernelChart₁ hd).hom ≫ μ.firstCokernelMap hd =
      (μ.snakeMap hd).f₃.τ₁ ≫ (E.cokernelChart₁ hd).hom := by
  apply (cancel_epi (D.coefficientSnake hd).v₂₃.τ₁).1
  calc
    (D.coefficientSnake hd).v₂₃.τ₁ ≫
        ((D.cokernelChart₁ hd).hom ≫ μ.firstCokernelMap hd) =
      μ.M.τ₁ ≫ cokernel.π E.relation₁ := by
        rw [← Category.assoc, D.cokernelChart₁_π_hom hd]
        exact cokernel.π_desc _ _ _
    _ = (D.coefficientSnake hd).v₂₃.τ₁ ≫
        ((μ.snakeMap hd).f₃.τ₁ ≫ (E.cokernelChart₁ hd).hom) := by
      rw [← Category.assoc,
        ← congrArg (fun f => f.τ₁) (μ.snakeMap hd).comm₂₃,
        Category.assoc, E.cokernelChart₁_π_hom hd]

/-- **Naturality of the actual positive coefficient obstruction.** For
\(\mu=(a,b):D\to E\) and the original length \(d>0\),
\[
\partial_D C_1(\mu)=K_3(\mu)\partial_E.
\]
The square follows from native snake naturality under the actual coefficient
row maps; no invertibility, flatness or expected boundary square is assumed.

Source: derived here. -/
theorem CoefficientHom.boundary_naturality :
    D.boundary hd ≫ μ.firstCokernelMap hd =
      μ.lastKernelMap hd ≫ E.boundary hd := by
  apply (cancel_epi (D.kernelChart₃ hd).hom).1
  calc
    (D.kernelChart₃ hd).hom ≫ (D.boundary hd ≫ μ.firstCokernelMap hd) =
        (D.coefficientSnake hd).δ ≫
          ((D.cokernelChart₁ hd).hom ≫ μ.firstCokernelMap hd) := by
      simp [boundary, Category.assoc]
    _ = ((D.coefficientSnake hd).δ ≫ (μ.snakeMap hd).f₃.τ₁) ≫
        (E.cokernelChart₁ hd).hom := by
      rw [μ.firstCokernelChart_naturality hd, ← Category.assoc]
    _ = ((μ.snakeMap hd).f₀.τ₃ ≫ (E.coefficientSnake hd).δ) ≫
        (E.cokernelChart₁ hd).hom := by
      rw [ShortComplex.SnakeInput.naturality_δ (μ.snakeMap hd)]
    _ = (D.kernelChart₃ hd).hom ≫ (μ.lastKernelMap hd ≫ E.boundary hd) := by
      rw [boundary, ← Category.assoc, μ.lastKernelChart_naturality hd]
      simp [Category.assoc]

/-- **The first quotient coefficient square is natural.** For \(\mu:D\to E\),
\[
q_{D,12}C_2(\mu)=C_1(\mu)q_{E,12}.
\]

Source: derived here. -/
theorem CoefficientHom.cokernelMap_naturality :
    D.cokernelMap₁₂ hd ≫ μ.middleCokernelMap hd =
      μ.firstCokernelMap hd ≫ E.cokernelMap₁₂ hd := by
  apply (cancel_epi (cokernel.π D.relation₁)).1
  simp only [← Category.assoc, π_cokernelMap₁₂, cokernel.map, cokernel.π_desc]
  simp only [Category.assoc, cokernel.π_desc]
  simpa only [Category.assoc] using
    congrArg (fun f => f ≫ cokernel.π E.relation₂) μ.M.comm₁₂.symm

end CategoryTheory.Limits.PeriodicGeneral.FiniteExact
