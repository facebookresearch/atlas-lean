/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialCoefficientPeriodNormRefinement

/-!
# Native kernel, quotient and snake maps for actual norm refinement

The proved finite-word relation factorization induces the original native
kernel and quotient maps with identity source-pair action and geometric-norm
coefficient action. For actual short exact coefficient rows, it also constructs
a genuine morphism of native snake inputs.

The resulting positive connecting law compares the original boundary and its
actual repeated-period boundary. It follows from native snake naturality and
the original projection charts; no connecting-square premise is introduced.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe uR vM

namespace CategoryTheory.Limits.PeriodicGeneral.NormRefinement

variable {R : Type uR} [Ring R]

/-- **The actual native period-refinement kernel map.** For \(M,N,t,d,w\)
with \(d>0\) and any \(k\), the proved relation factorization gives
\[
K_{d,k}:\ker\rho_d\to\ker\rho_{dk}.
\]
Its pair action is the identity and its coefficient action is the actual norm.
No kernel-isomorphism premise is required for this map.

Source: derived here. -/
def refinementKernelMap (M N : ModuleCat.{vM} R) (t : M ⟶ M) (d : ℕ)
    (hd : 0 < d) (w : Fin d → (N ⟶ M)) (k : ℕ) :
    kernel (finiteRelation M N t d w) ⟶
      kernel (finiteRelation M N t (d * k) (repeatedWord hd w k)) :=
  kernel.map _ _ (𝟙 _) (normMap t d k)
    (by simpa using (finiteRelation_repeatedWord M N t d hd w k).symm)

/-- **The actual refinement kernel map retains the original pair inclusion.**
For \(M,N,t,d,w,k\),
\[
K_{d,k}\iota_{dk}=\iota_d.
\]

Source: derived here. -/
@[reassoc]
theorem refinementKernelMap_ι (M N : ModuleCat.{vM} R) (t : M ⟶ M) (d : ℕ)
    (hd : 0 < d) (w : Fin d → (N ⟶ M)) (k : ℕ) :
    refinementKernelMap M N t d hd w k ≫
      kernel.ι (finiteRelation M N t (d * k) (repeatedWord hd w k)) =
    kernel.ι (finiteRelation M N t d w) := by
  simp [refinementKernelMap, kernel.map]

/-- **The actual native period-refinement quotient map.** For
\(M,N,t,d,w\), \(d>0\), and any \(k\), use the proved relation square to get
\[
Q_{d,k}:\operatorname{coker}\rho_d\to\operatorname{coker}\rho_{dk}.
\]
Its action on coefficient representatives is the actual geometric norm.

Source: derived here. -/
def refinementQuotientMap (M N : ModuleCat.{vM} R) (t : M ⟶ M) (d : ℕ)
    (hd : 0 < d) (w : Fin d → (N ⟶ M)) (k : ℕ) :
    cokernel (finiteRelation M N t d w) ⟶
      cokernel (finiteRelation M N t (d * k) (repeatedWord hd w k)) :=
  cokernel.map _ _ (𝟙 _) (normMap t d k)
    (by simpa using (finiteRelation_repeatedWord M N t d hd w k).symm)

/-- **The actual refinement quotient map applies the norm to representatives.**
For \(M,N,t,d,w,k\),
\[
\pi_dQ_{d,k}=N_{d,k}(t)\pi_{dk}.
\]

Source: derived here. -/
@[reassoc]
theorem π_refinementQuotientMap (M N : ModuleCat.{vM} R) (t : M ⟶ M) (d : ℕ)
    (hd : 0 < d) (w : Fin d → (N ⟶ M)) (k : ℕ) :
    cokernel.π (finiteRelation M N t d w) ≫ refinementQuotientMap M N t d hd w k =
      normMap t d k ≫ cokernel.π (finiteRelation M N t (d * k) (repeatedWord hd w k)) :=
  cokernel.π_desc _ _ _

end CategoryTheory.Limits.PeriodicGeneral.NormRefinement

namespace CategoryTheory.Limits.PeriodicGeneral.FiniteExact

open NormRefinement

variable {R : Type uR} [Ring R] {d : ℕ}
  (D : CoefficientSequence.{uR, vM} R d) (hd : 0 < d) (k : ℕ) (hk : 0 < k)

/-- **The actual native snake morphism for coefficient period refinement.**
For \(D\), \(d>0\), and \(k>0\), the repeated coefficient word and the proved
row factorization give
\[
\operatorname{Snake}(D)\to\operatorname{Snake}(D^{[k]}).
\]
The pair row map is the identity, the coefficient row map is the actual norm,
and the two outer row maps are native kernel/cokernel maps of that square.

Source: derived here. -/
def refinementSnakeMap : D.coefficientSnake hd ⟶
    (D.refined hd k).coefficientSnake (Nat.mul_pos hd hk) where
  f₀ := kernel.map (D.relationMap hd)
    ((D.refined hd k).relationMap (Nat.mul_pos hd hk)) (𝟙 _) (D.normRow k)
      (by simpa using (D.refined_relationMap hd k hk).symm)
  f₁ := 𝟙 _
  f₂ := D.normRow k
  f₃ := cokernel.map (D.relationMap hd)
    ((D.refined hd k).relationMap (Nat.mul_pos hd hk)) (𝟙 _) (D.normRow k)
      (by simpa using (D.refined_relationMap hd k hk).symm)
  comm₀₁ := by simp [kernel.map]
  comm₁₂ := by simpa using D.refined_relationMap hd k hk
  comm₂₃ := by simp [cokernel.map]

/-- **The actual last coefficient kernel refinement map.** For \(D,d,k\),
\[
K_3:\ker\rho_{D,3}\to\ker\rho_{D^{[k]},3}
\]
uses the original last pair and last norm component.

Source: derived here. -/
abbrev lastRefinementKernelMap :=
  refinementKernelMap D.M.X₃ D.N.X₃ D.t.τ₃ d hd (fun i => (D.w i).τ₃) k

/-- **The actual first coefficient quotient refinement map.** For \(D,d,k\),
\[
Q_1:\operatorname{coker}\rho_{D,1}\to\operatorname{coker}\rho_{D^{[k]},1}
\]
is the native map applying the original first geometric norm.

Source: derived here. -/
abbrev firstRefinementQuotientMap :=
  refinementQuotientMap D.M.X₁ D.N.X₁ D.t.τ₁ d hd (fun i => (D.w i).τ₁) k

/-- **The original last kernel chart is natural under actual refinement.**
For \(D,d,k\),
\[
H_{D,3}K_3=\operatorname{refineSnake}_0.\tau_3H_{D^{[k]},3}.
\]
This is native kernel-comparison naturality at the proved refinement square.

Source: derived here. -/
theorem refinementKernelChart_naturality :
    (D.kernelChart₃ hd).hom ≫ D.lastRefinementKernelMap hd k =
      (D.refinementSnakeMap hd k hk).f₀.τ₃ ≫
        ((D.refined hd k).kernelChart₃ (Nat.mul_pos hd hk)).hom := by
  simpa only [PreservesKernel.iso_hom, normRow_τ₃, Functor.map_id] using
    (kernelComparison_comp_kernel_map (D.relationMap hd) ShortComplex.π₃
      ((D.refined hd k).relationMap (Nat.mul_pos hd hk)) (𝟙 _) (D.normRow k)
      (by simpa using (D.refined_relationMap hd k hk).symm))

/-- **The original first quotient chart is natural under actual refinement.**
For \(D,d,k\),
\[
C_{D,1}Q_1=\operatorname{refineSnake}_3.\tau_1C_{D^{[k]},1}.
\]
The square retains the original coefficient quotient projections.

Source: derived here. -/
theorem refinementQuotientChart_naturality :
    (D.cokernelChart₁ hd).hom ≫ D.firstRefinementQuotientMap hd k =
      (D.refinementSnakeMap hd k hk).f₃.τ₁ ≫
        ((D.refined hd k).cokernelChart₁ (Nat.mul_pos hd hk)).hom := by
  apply (cancel_epi (D.coefficientSnake hd).v₂₃.τ₁).1
  calc
    (D.coefficientSnake hd).v₂₃.τ₁ ≫
        ((D.cokernelChart₁ hd).hom ≫ D.firstRefinementQuotientMap hd k) =
      normMap D.t.τ₁ d k ≫ cokernel.π (D.refined hd k).relation₁ := by
        rw [← Category.assoc, D.cokernelChart₁_π_hom hd]
        exact π_refinementQuotientMap _ _ _ _ hd _ k
    _ = (D.coefficientSnake hd).v₂₃.τ₁ ≫
        ((D.refinementSnakeMap hd k hk).f₃.τ₁ ≫
          ((D.refined hd k).cokernelChart₁ (Nat.mul_pos hd hk)).hom) := by
      rw [← Category.assoc,
        ← congrArg (fun f => f.τ₁) (D.refinementSnakeMap hd k hk).comm₂₃,
        Category.assoc, (D.refined hd k).cokernelChart₁_π_hom (Nat.mul_pos hd hk),
        D.normRow_τ₁ k]

/-- **The actual positive coefficient boundary is natural under norm refinement.**
For actual short exact coefficient data \(D\), \(d>0\), and \(k>0\),
\[
\partial_DQ_1=K_3\partial_{D^{[k]}}.
\]
This is proved from the actual native snake morphism and original projection
charts; no boundary or refinement square is assumed as an outcome hypothesis.

Source: derived here. -/
theorem refinement_boundary_naturality :
    D.boundary hd ≫ D.firstRefinementQuotientMap hd k =
      D.lastRefinementKernelMap hd k ≫
        (D.refined hd k).boundary (Nat.mul_pos hd hk) := by
  apply (cancel_epi (D.kernelChart₃ hd).hom).1
  calc
    (D.kernelChart₃ hd).hom ≫ (D.boundary hd ≫ D.firstRefinementQuotientMap hd k) =
        (D.coefficientSnake hd).δ ≫
          ((D.cokernelChart₁ hd).hom ≫ D.firstRefinementQuotientMap hd k) := by
      simp [boundary, Category.assoc]
    _ = ((D.coefficientSnake hd).δ ≫ (D.refinementSnakeMap hd k hk).f₃.τ₁) ≫
        ((D.refined hd k).cokernelChart₁ (Nat.mul_pos hd hk)).hom := by
      rw [D.refinementQuotientChart_naturality hd k hk, ← Category.assoc]
    _ = ((D.refinementSnakeMap hd k hk).f₀.τ₃ ≫
        ((D.refined hd k).coefficientSnake (Nat.mul_pos hd hk)).δ) ≫
          ((D.refined hd k).cokernelChart₁ (Nat.mul_pos hd hk)).hom := by
      rw [ShortComplex.SnakeInput.naturality_δ (D.refinementSnakeMap hd k hk)]
    _ = (D.kernelChart₃ hd).hom ≫
        (D.lastRefinementKernelMap hd k ≫
          (D.refined hd k).boundary (Nat.mul_pos hd hk)) := by
      rw [boundary, ← Category.assoc, D.refinementKernelChart_naturality hd k hk]
      simp [Category.assoc]

end CategoryTheory.Limits.PeriodicGeneral.FiniteExact
