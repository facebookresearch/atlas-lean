/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.CStarAlgebra.SpecifiedJiangSuModels.Defs
import Mathlib.Algebra.Star.UnitaryStarAlgAut

/-! # Connecting maps for the prime dimension-drop system -/

noncomputable section

open scoped ComplexOrder Kronecker

namespace SpecifiedJiangSuModelsWanted.OriginalJiangSu

variable {p q : ℕ} (m : Multiplicities p q)

-- Conjugating the zero-end reindexing by the endpoint permutation gives the new reindexing.
private lemma permute {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (e d : ι ≃ κ) (M : CStarMatrix ι ι ℂ) :
    let u := (permutationUnitary (e.symm.trans d) : CStarMatrix κ κ ℂ)
    u * CStarMatrix.reindexₐ ℂ ℂ e M * star u = CStarMatrix.reindexₐ ℂ ℂ d M := by
  let σ : Equiv.Perm κ := e.symm.trans d
  change (σ⁻¹).permMatrix ℂ * Matrix.reindex e e (CStarMatrix.ofMatrix.symm M) *
      ((σ⁻¹).permMatrix ℂ).conjTranspose = Matrix.reindex d d (CStarMatrix.ofMatrix.symm M)
  rw [Matrix.conjTranspose_permMatrix, inv_inv]
  unfold Equiv.Perm.permMatrix
  rw [PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
  ext i j
  simp [σ, Matrix.reindex_apply]

private def blockMap {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] :
    (κ → CStarMatrix ι ι ℂ) →⋆ₐ[ℂ] CStarMatrix (ι × κ) (ι × κ) ℂ where
  toFun F := CStarMatrix.ofMatrix (Matrix.blockDiagonal fun i => CStarMatrix.ofMatrix.symm (F i))
  map_zero' := Matrix.blockDiagonal_zero
  map_one' := Matrix.blockDiagonal_one
  map_add' F G := Matrix.blockDiagonal_add (fun i => CStarMatrix.ofMatrix.symm (F i))
    (fun i => CStarMatrix.ofMatrix.symm (G i))
  map_mul' F G := Matrix.blockDiagonal_mul (fun i => CStarMatrix.ofMatrix.symm (F i))
    (fun i => CStarMatrix.ofMatrix.symm (G i))
  map_star' F := (Matrix.blockDiagonal_conjTranspose
    (fun i => CStarMatrix.ofMatrix.symm (F i))).symm
  commutes' z := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    change Matrix.blockDiagonal (z • (1 : κ → Matrix ι ι ℂ)) = z • 1
    rw [Matrix.blockDiagonal_smul, Matrix.blockDiagonal_one]

private def midpoint : Interval := ⟨1 / 2, by norm_num⟩

private lemma zero_eval (f : C(Interval, TensorMat p q)) (i : Index m) :
    f (eigenvalue m i leftEndpoint) =
      Sum.elim (fun _ => f leftEndpoint) (fun _ => f midpoint) (zeroBlockEquiv m i) := by
  rcases i with i | i | i <;> apply congrArg f <;> apply Subtype.ext <;>
    norm_num [eigenvalue, leftEndpoint, midpoint, zeroBlockEquiv]

private lemma one_eval (f : C(Interval, TensorMat p q)) (i : Index m) :
    f (eigenvalue m i rightEndpoint) =
      Sum.elim (fun _ => f rightEndpoint) (fun _ => f midpoint) (oneBlockEquiv m i) := by
  rcases i with i | i | i <;> apply congrArg f <;> apply Subtype.ext <;>
    norm_num [eigenvalue, rightEndpoint, midpoint, oneBlockEquiv, sumSwapFirst]

-- The small endpoint matrix is a direct sum: copies of the corresponding endpoint factor,
-- and copies of the full value at the midpoint.
private def reduced {ι κ α β : Type} [DecidableEq α] [DecidableEq β]
    (A : CStarMatrix ι ι ℂ) (B : CStarMatrix κ κ ℂ) :
    Matrix ((ι × α) ⊕ (κ × β)) ((ι × α) ⊕ (κ × β)) ℂ :=
  Matrix.fromBlocks (CStarMatrix.ofMatrix.symm A ⊗ₖ (1 : Matrix α α ℂ)) 0 0
    (CStarMatrix.ofMatrix.symm B ⊗ₖ (1 : Matrix β β ℂ))

private lemma left_entry (x : Mat p) (i j : Fin p × Fin q) :
    leftAmplification p q x i j = x i.1 j.1 * (1 : Matrix (Fin q) (Fin q) ℂ) i.2 j.2 := rfl

private lemma right_entry (x : Mat q) (i j : Fin p × Fin q) :
    rightAmplification p q x i j = (1 : Matrix (Fin p) (Fin p) ℂ) i.1 j.1 * x i.2 j.2 := rfl

private lemma zero_amplification (f : C(Interval, TensorMat p q)) (a : Mat p)
    (ha : leftAmplification p q a = f leftEndpoint)
    (L : ((Fin p × Fin m.r) ⊕ ((Fin p × Fin q) × Fin m.delta)) ≃ Fin (p * m.k))
    (R : (Fin q × Fin m.l) ≃ Fin (q * m.l)) :
    let e := (Equiv.prodCongr (Equiv.refl (Fin p × Fin q)) (zeroBlockEquiv m)).trans
      ((endpointLeftEquiv _ _ _ _ _).trans (Equiv.prodCongr L R))
    CStarMatrix.reindexₐ ℂ ℂ e (blockMap fun i => f (eigenvalue m i leftEndpoint)) ∈
      (leftAmplification (p * m.k) (q * m.l)).range := by
  intro e
  refine ⟨CStarMatrix.ofMatrix (Matrix.reindex L L (reduced a (f midpoint))), ?_⟩
  ext x y
  obtain ⟨⟨⟨i, j⟩, u⟩, rfl⟩ := e.surjective x
  obtain ⟨⟨⟨i', j'⟩, v⟩, rfl⟩ := e.surjective y
  change _ = (blockMap fun k => f (eigenvalue m k leftEndpoint))
    (e.symm (e ((i, j), u))) (e.symm (e ((i', j'), v)))
  rw [e.symm_apply_apply, e.symm_apply_apply]
  change (reduced a (f midpoint)) (L.symm (e ((i, j), u)).1) (L.symm (e ((i', j'), v)).1) *
      (1 : Matrix (Fin (q * m.l)) (Fin (q * m.l)) ℂ) (e ((i, j), u)).2 (e ((i', j'), v)).2 =
    if u = v then f (eigenvalue m u leftEndpoint) (i, j) (i', j') else 0
  rw [zero_eval, ← ha]
  have huv : u = v ↔ zeroBlockEquiv m u = zeroBlockEquiv m v :=
    (zeroBlockEquiv m).apply_eq_iff_eq.symm
  simp only [huv]
  unfold e
  simp only [Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply]
  rcases hu : zeroBlockEquiv m u with ⟨a₁, l⟩ | ⟨b₁, z⟩ <;>
    rcases hv : zeroBlockEquiv m v with ⟨a₂, l'⟩ | ⟨b₂, z'⟩ <;>
    simp [hu, hv, left_entry, endpointLeftEquiv, reduced,
      Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite] <;> grind only

private lemma one_amplification (f : C(Interval, TensorMat p q)) (a : Mat q)
    (ha : rightAmplification p q a = f rightEndpoint)
    (L : (Fin p × Fin m.k) ≃ Fin (p * m.k))
    (R : ((Fin q × Fin m.s) ⊕ ((Fin p × Fin q) × Fin m.gamma)) ≃ Fin (q * m.l)) :
    let e := (Equiv.prodCongr (Equiv.refl (Fin p × Fin q)) (oneBlockEquiv m)).trans
      ((endpointRightEquiv _ _ _ _ _).trans (Equiv.prodCongr L R))
    CStarMatrix.reindexₐ ℂ ℂ e (blockMap fun i => f (eigenvalue m i rightEndpoint)) ∈
      (rightAmplification (p * m.k) (q * m.l)).range := by
  intro e
  refine ⟨CStarMatrix.ofMatrix (Matrix.reindex R R (reduced a (f midpoint))), ?_⟩
  ext x y
  obtain ⟨⟨⟨i, j⟩, u⟩, rfl⟩ := e.surjective x
  obtain ⟨⟨⟨i', j'⟩, v⟩, rfl⟩ := e.surjective y
  change _ = (blockMap fun k => f (eigenvalue m k rightEndpoint))
    (e.symm (e ((i, j), u))) (e.symm (e ((i', j'), v)))
  rw [e.symm_apply_apply, e.symm_apply_apply]
  change (1 : Matrix (Fin (p * m.k)) (Fin (p * m.k)) ℂ) (e ((i, j), u)).1 (e ((i', j'), v)).1 *
      (reduced a (f midpoint)) (R.symm (e ((i, j), u)).2) (R.symm (e ((i', j'), v)).2) =
    if u = v then f (eigenvalue m u rightEndpoint) (i, j) (i', j') else 0
  rw [one_eval, ← ha]
  have huv : u = v ↔ oneBlockEquiv m u = oneBlockEquiv m v :=
    (oneBlockEquiv m).apply_eq_iff_eq.symm
  simp only [huv]
  unfold e
  simp only [Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply]
  rcases hu : oneBlockEquiv m u with ⟨a₁, l⟩ | ⟨b₁, z⟩ <;>
    rcases hv : oneBlockEquiv m v with ⟨a₂, l'⟩ | ⟨b₂, z'⟩ <;>
    simp [hu, hv, right_entry, endpointRightEquiv, reduced,
      Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul, mul_ite] <;> grind only

variable (c : SourceChoices)

private def conjugator :=
  (c.unitaries_joined _ _
    (permutationUnitary ((zeroIndexEquiv m).symm.trans (zeroIndexEquiv m)))
    (permutationUnitary ((zeroIndexEquiv m).symm.trans (oneIndexEquiv m)))).somePath

private lemma endpoints (f : dimensionDrop p q) :
    stepValue c m f leftEndpoint ∈ (leftAmplification (p * m.k) (q * m.l)).range ∧
    stepValue c m f rightEndpoint ∈ (rightAmplification (p * m.k) (q * m.l)).range := by
  have hs (t : Interval) : stepValue c m f t =
      (conjugator m c t : TensorMat _ _) * CStarMatrix.reindexₐ ℂ ℂ (zeroIndexEquiv m)
        (blockMap fun i => f.val (eigenvalue m i t)) * star (conjugator m c t : TensorMat _ _) :=
    rfl
  constructor
  · obtain ⟨a, ha⟩ := f.property.1
    rw [hs, show conjugator m c leftEndpoint = _ from (conjugator m c).source, permute]
    exact zero_amplification m f a ha _ _
  · obtain ⟨b, hb⟩ := f.property.2
    rw [hs, show conjugator m c rightEndpoint = _ from (conjugator m c).target, permute]
    exact one_amplification m f b hb _ _

private lemma continuous_eigen (i : Index m) : Continuous (eigenvalue m i) := by
  rcases i with i | i | i <;> unfold eigenvalue <;> fun_prop

private def sampled (t : Interval) :
    C(Interval, TensorMat p q) →⋆ₐ[ℂ] (Index m → TensorMat p q) where
  toFun f i := f (eigenvalue m i t)
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_star' _ := rfl
  commutes' _ := rfl

private def pointwise (t : Interval) :
    C(Interval, TensorMat p q) →⋆ₐ[ℂ] TensorMat (p * m.k) (q * m.l) :=
  (Unitary.conjStarAlgAut ℂ _ (conjugator m c t)).toStarAlgHom.comp
    ((CStarMatrix.reindexₐ ℂ ℂ (zeroIndexEquiv m)).toStarAlgHom.comp
      (blockMap.comp (sampled m t)))

private lemma continuous_step (f : C(Interval, TensorMat p q)) :
    Continuous (stepValue c m f) := by
  have hu := (conjugator m c).continuous.subtype_val
  have hf : Continuous (fun t i => f (eigenvalue m i t)) :=
    continuous_pi fun i => f.continuous.comp (continuous_eigen m i)
  have hb := ((CStarMatrix.reindexₐ ℂ ℂ (zeroIndexEquiv m)).toStarAlgHom.comp
    blockMap).toLinearMap.continuous_of_finiteDimensional
  exact (hu.mul (hb.comp hf)).mul hu.star

private def embedding : dimensionDrop p q →⋆ₐ[ℂ] dimensionDrop (p * m.k) (q * m.l) where
  toFun f := ⟨⟨stepValue c m f, continuous_step m c f⟩, endpoints m c f⟩
  map_zero' := Subtype.ext <| ContinuousMap.ext fun t => map_zero (pointwise m c t)
  map_one' := Subtype.ext <| ContinuousMap.ext fun t => (pointwise m c t).map_one'
  map_add' x y := Subtype.ext <| ContinuousMap.ext fun t => map_add (pointwise m c t) x.val y.val
  map_mul' x y := Subtype.ext <| ContinuousMap.ext fun t => map_mul (pointwise m c t) x.val y.val
  map_star' x := Subtype.ext <| ContinuousMap.ext fun t => map_star (pointwise m c t) x.val
  commutes' z := Subtype.ext <| ContinuousMap.ext fun t => (pointwise m c t).commutes z

private lemma paths_cover (t : Interval) :
    ∃ (s : Interval) (i : Index m), eigenvalue m i s = t := by
  obtain ⟨t, ht, ht'⟩ := t
  by_cases h : t ≤ 1 / 2
  · refine ⟨⟨2 * t, by constructor <;> linarith⟩, .inl ⟨0, m.lower_pos⟩, ?_⟩
    apply Subtype.ext
    change 2 * t / 2 = t
    ring
  · refine ⟨⟨2 * t - 1, by constructor <;> linarith⟩, .inr (.inl ⟨0, m.upper_pos⟩), ?_⟩
    apply Subtype.ext
    change (2 * t - 1 + 1) / 2 = t
    ring

private lemma block_inj {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] :
    Function.Injective (blockMap (ι := ι) (κ := κ)) := by
  intro F G h
  have h' : Matrix.blockDiagonal (fun i => CStarMatrix.ofMatrix.symm (F i)) =
      Matrix.blockDiagonal (fun i => CStarMatrix.ofMatrix.symm (G i)) :=
    CStarMatrix.ofMatrix.injective h
  funext i
  exact CStarMatrix.ofMatrix.symm.injective (congrFun (Matrix.blockDiagonal_injective h') i)

private lemma at_sample (s : Interval) (f g : C(Interval, TensorMat p q))
    (h : pointwise m c s f = pointwise m c s g) : sampled m s f = sampled m s g := by
  apply block_inj
  apply (CStarMatrix.reindexₐ ℂ ℂ (zeroIndexEquiv m)).injective
  exact (Unitary.conjStarAlgAut ℂ _ (conjugator m c s)).injective h

private lemma embedding_apply (f : dimensionDrop p q) (s : Interval) :
    (embedding m c f).val s = stepValue c m f s := rfl

private lemma embedding_injective : Function.Injective (embedding m c) := by
  intro f g h
  apply Subtype.ext
  apply ContinuousMap.ext
  intro t
  obtain ⟨s, i, rfl⟩ := paths_cover m t
  have he : stepValue c m f s = stepValue c m g s := by rw [← embedding_apply, h, embedding_apply]
  exact congrFun (at_sample m c s f g he) i

/-- The connecting star homomorphism from the `n`-th stage to its successor. -/
public def step (n : ℕ) : Stage c n →⋆ₐ[ℂ] Stage c (n + 1) :=
  embedding (multiplicities c (pair c n)) c

/-- Evaluation of the connecting map is conjugation of the prescribed sampled blocks. -/
public lemma step_apply (n : ℕ) (a : Stage c n) (t : Interval) :
    (step c n a).val t = stepValue c (multiplicities c (pair c n)) a t :=
  embedding_apply (multiplicities c (pair c n)) c a t

/-- Each connecting map is injective. -/
public lemma step_injective (n : ℕ) : Function.Injective (step c n) :=
  embedding_injective (multiplicities c (pair c n)) c

end SpecifiedJiangSuModelsWanted.OriginalJiangSu
