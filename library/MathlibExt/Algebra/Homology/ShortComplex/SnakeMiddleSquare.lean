import Mathlib.Algebra.Homology.ShortComplex.SnakeLemma

/-!
# The native snake map earned from an original middle square

Let `C` be an abelian category and `S`, `S'` actual native snake inputs. An original
middle square consists of `f₁ : S.L₁ ⟶ S'.L₁`, `f₂ : S.L₂ ⟶ S'.L₂`, and
\(f_1v'_{12}=v_{12}f_2\). The original kernel-row and cokernel-row universal properties
give the other two maps. No outer-row maps or connecting-map naturality are assumed.

The resulting map is uniquely determined by its actual middle square, preserves identity
and composition, and has the native connecting-map naturality equation. This supplies
the categorical map on obstructions for original coefficient quotient diagrams.

Source: native `SnakeInput.Hom`, kernel-fork/cokernel-cofork universality and
`SnakeInput.naturality_δ` in `Mathlib/Algebra/Homology/ShortComplex/SnakeLemma.lean`.
-/

noncomputable section

namespace CategoryTheory.ShortComplex.SnakeInput

open CategoryTheory CategoryTheory.Limits

universe uC vC

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  (S S' S'' : SnakeInput C)

/-- The original middle square earns the two outer-row maps by the actual kernel and
cokernel universal properties. -/
def mapOfMiddleSquare (f₁ : S.L₁ ⟶ S'.L₁) (f₂ : S.L₂ ⟶ S'.L₂)
    (w : f₁ ≫ S'.v₁₂ = S.v₁₂ ≫ f₂) : S ⟶ S' where
  f₀ := S'.h₀.lift (KernelFork.ofι (S.v₀₁ ≫ f₁) (by
    rw [Category.assoc, w, ← Category.assoc, S.w₀₂, zero_comp]))
  f₁ := f₁
  f₂ := f₂
  f₃ := S.h₃.desc (CokernelCofork.ofπ (f₂ ≫ S'.v₂₃) (by
    rw [← Category.assoc, ← w, Category.assoc, S'.w₁₃, comp_zero]))
  comm₀₁ := S'.h₀.fac _ WalkingParallelPair.zero
  comm₁₂ := w
  comm₂₃ := (S.h₃.fac _ WalkingParallelPair.one).symm

/-- A map of actual snake inputs is determined by the original two middle-row maps. -/
theorem hom_ext_of_middle {F G : S ⟶ S'} (h₁ : F.f₁ = G.f₁) (h₂ : F.f₂ = G.f₂) : F = G := by
  letI : Mono S'.v₀₁ := mono_of_isLimit_fork S'.h₀
  letI : Epi S.v₂₃ := epi_of_isColimit_cofork S.h₃
  apply Hom.ext
  · apply (cancel_mono S'.v₀₁).1
    rw [F.comm₀₁, G.comm₀₁, h₁]
  · exact h₁
  · exact h₂
  · apply (cancel_epi S.v₂₃).1
    rw [← F.comm₂₃, ← G.comm₂₃, h₂]

/-- The earned extension of the original identity middle square is the native identity map. -/
theorem mapOfMiddleSquare_id :
    mapOfMiddleSquare S S (𝟙 S.L₁) (𝟙 S.L₂) (by simp) = 𝟙 S := by
  apply hom_ext_of_middle
  · rfl
  · rfl

/-- Original middle squares compose in their actual order. Their outer-row extensions
therefore compose without an additional kernel/cokernel naturality premise. -/
theorem mapOfMiddleSquare_comp
    (f₁ : S.L₁ ⟶ S'.L₁) (f₂ : S.L₂ ⟶ S'.L₂)
    (w : f₁ ≫ S'.v₁₂ = S.v₁₂ ≫ f₂)
    (g₁ : S'.L₁ ⟶ S''.L₁) (g₂ : S'.L₂ ⟶ S''.L₂)
    (w' : g₁ ≫ S''.v₁₂ = S'.v₁₂ ≫ g₂) :
    mapOfMiddleSquare S S'' (f₁ ≫ g₁) (f₂ ≫ g₂)
        (by rw [Category.assoc, w', ← Category.assoc, w, Category.assoc]) =
      mapOfMiddleSquare S S' f₁ f₂ w ≫ mapOfMiddleSquare S' S'' g₁ g₂ w' := by
  apply hom_ext_of_middle
  · rfl
  · rfl

/-- The actual native connecting maps satisfy the original middle-square naturality
equation with the two outer maps earned by universality. -/
theorem mapOfMiddleSquare_naturality_δ
    (f₁ : S.L₁ ⟶ S'.L₁) (f₂ : S.L₂ ⟶ S'.L₂)
    (w : f₁ ≫ S'.v₁₂ = S.v₁₂ ≫ f₂) :
    S.δ ≫ (mapOfMiddleSquare S S' f₁ f₂ w).f₃.τ₁ =
      (mapOfMiddleSquare S S' f₁ f₂ w).f₀.τ₃ ≫ S'.δ :=
  naturality_δ (mapOfMiddleSquare S S' f₁ f₂ w)

/-- Any actual native snake map realizing the original middle square equals the
universal extension, so its connecting-map behavior is independent of a presentation. -/
theorem mapOfMiddleSquare_eq (F : S ⟶ S') :
    mapOfMiddleSquare S S' F.f₁ F.f₂ F.comm₁₂ = F := by
  apply hom_ext_of_middle
  · rfl
  · rfl

/-- An actual isomorphism of the middle coefficient objects forces the native middle
kernel and cokernel objects to vanish. The native connecting map is therefore an
isomorphism, without an expected connecting-isomorphism premise. -/
theorem isIso_δ_of_middle_isIso [IsIso S.v₁₂.τ₂] : IsIso S.δ := by
  have hk : S.v₀₁.τ₂ = 0 := (cancel_mono S.v₁₂.τ₂).1 (by
    rw [S.w₀₂_τ₂, zero_comp])
  have hc : S.v₂₃.τ₂ = 0 := (cancel_epi S.v₁₂.τ₂).1 (by
    rw [S.w₁₃_τ₂, comp_zero])
  have h₀ : IsZero S.L₀.X₂ := (IsZero.iff_id_eq_zero _).2 (by
    apply (cancel_mono S.v₀₁.τ₂).1
    rw [Category.id_comp, zero_comp, hk])
  have h₃ : IsZero S.L₃.X₂ := (IsZero.iff_id_eq_zero _).2 (by
    apply (cancel_epi S.v₂₃.τ₂).1
    rw [Category.comp_id, comp_zero, hc])
  exact S.isIso_δ h₀ h₃

end CategoryTheory.ShortComplex.SnakeInput
