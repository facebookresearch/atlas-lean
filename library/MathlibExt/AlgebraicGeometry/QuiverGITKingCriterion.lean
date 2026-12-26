/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import MathlibExt.AlgebraicGeometry.QuiverGIT
import Mathlib.Algebra.MonoidAlgebra.Grading
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Projection
import MathlibExt.LinearAlgebra.Matrix.ColumnRowFactorization
import MathlibExt.LinearAlgebra.Matrix.RankMinors
import MathlibExt.LinearAlgebra.MatrixSpace.RankIncrement

/-!
# King’s numerical criterion for quiver representations

For a finite quiver over an algebraically closed field of characteristic zero, and an integer weight
zero on the total dimension vector, character semistability is equivalent to nonnegative weight on
every subrepresentation.

## References

- [A. D. King, *Moduli of representations of finite-dimensional algebras*
  (§3)][king1994moduli] (not read; unverified).
- [M. Reineke, *Moduli of Representations of Quivers* (Theorem 3.8)][reineke2008moduli].
- [A. Schofield and M. Van den Bergh, *Semi-invariants of quivers for arbitrary dimension vectors*
  (§3)][schofield1999semiinvariants].
- [G. Ivanyos, Y. Qiao and K. V. Subrahmanyam, *Non-commutative Edmonds’ problem and matrix
  semi-invariants* (§1.2)][ivanyos2015edmonds].
-/

noncomputable section

namespace WantedExt.AlgebraicGeometry.QuiverGITWanted

open MathlibExt.AlgebraicGeometry.QuiverGIT
open Matrix

/-! ### Scaling a subrepresentation -/

section

open scoped Polynomial

variable {k : Type} [Field k] {n : ℕ}

private def scaling {W U : Submodule k (Fin n → k)} (h : IsCompl W U) (t : k) :=
  let e := W.prodEquivOfIsCompl U h
  e.toLinearMap ∘ₗ
    ((t • LinearMap.id (R := k) (M := W)).prodMap (LinearMap.id (R := k) (M := U))) ∘ₗ
    e.symm.toLinearMap

private lemma scaling_det {W U : Submodule k (Fin n → k)} (h : IsCompl W U) (t : k) :
    (LinearMap.toMatrix' (scaling h t)).det = t ^ Module.finrank k W := by
  rw [LinearMap.det_toMatrix', scaling, LinearMap.det_conj, LinearMap.det_prodMap,
    LinearMap.det_smul]
  simp

private lemma scaling_eq {W U : Submodule k (Fin n → k)} (h : IsCompl W U) (t : k) :
    scaling h t = LinearMap.id + (t - 1) • W.projection U h := by
  apply LinearMap.ext
  intro x
  obtain ⟨⟨w, u⟩, rfl⟩ := (W.prodEquivOfIsCompl U h).surjective x
  simp only [scaling, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  simp [Submodule.projection_apply_of_mem_right h u.property, sub_smul]
  abel

private def vertexScaling {W U : Submodule k (Fin n → k)} (h : IsCompl W U) (t : kˣ) :
    Matrix.GeneralLinearGroup (Fin n) k :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (LinearMap.toMatrix' (scaling h (t : k)))
    (by rw [scaling_det]; exact pow_ne_zero _ t.ne_zero)

private lemma vertexScaling_det {W U : Submodule k (Fin n → k)} (h : IsCompl W U) (t : kˣ) :
    Matrix.GeneralLinearGroup.det (vertexScaling h t) = t ^ Module.finrank k W :=
  Units.ext (scaling_det h (t : k))

private def crossTerm {s d : ℕ} {W U : Submodule k (Fin s → k)} {W' U' : Submodule k (Fin d → k)}
    (h : IsCompl W U) (h' : IsCompl W' U') (A : (Fin s → k) →ₗ[k] Fin d → k) :=
  W'.projection U' h' ∘ₗ A - A ∘ₗ W.projection U h

private lemma scaling_comp {s d : ℕ} {W U : Submodule k (Fin s → k)}
    {W' U' : Submodule k (Fin d → k)} (h : IsCompl W U) (h' : IsCompl W' U')
    (A : (Fin s → k) →ₗ[k] Fin d → k) (hA : W.map A ≤ W') (t : k) :
    scaling h' t ∘ₗ A = (A + (t - 1) • crossTerm h h' A) ∘ₗ scaling h t := by
  apply LinearMap.ext
  intro x
  have hp := W.projection_apply_mem h x
  have hAx := hA (Submodule.mem_map_of_mem hp)
  simp [scaling_eq, crossTerm, Submodule.projection_apply_of_mem_left h hp,
    Submodule.projection_apply_of_mem_left h' hAx, smul_sub]

private lemma vertexScaling_arrow {s d : ℕ} {W U : Submodule k (Fin s → k)}
    {W' U' : Submodule k (Fin d → k)} (h : IsCompl W U) (h' : IsCompl W' U')
    (A : Matrix (Fin d) (Fin s) k) (hA : W.map A.mulVecLin ≤ W') (t : kˣ) :
    (vertexScaling h' t).val * A * ((vertexScaling h t)⁻¹).val =
      A + ((t : k) - 1) • LinearMap.toMatrix' (crossTerm h h' A.mulVecLin) := by
  have eqn := congrArg LinearMap.toMatrix' (scaling_comp h h' A.mulVecLin hA (t : k))
  simp only [LinearMap.toMatrix'_comp, map_add, map_smul] at eqn
  rw [show LinearMap.toMatrix' A.mulVecLin = A from LinearMap.toMatrix'_toLin' A] at eqn
  change (vertexScaling h' t).val * A =
    (A + ((t : k) - 1) • LinearMap.toMatrix' (crossTerm h h' A.mulVecLin)) *
      (vertexScaling h t).val at eqn
  rw [eqn, Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one]

private lemma nonneg_of_polynomial_weight [Infinite k] (p : k[X]) (z : ℤ) (c : k) (hc : c ≠ 0)
    (heval : ∀ t : kˣ, p.eval (t : k) = (t ^ z : kˣ).val * c) : 0 ≤ z := by
  cases z with
  | ofNat n => exact Int.natCast_nonneg _
  | negSucc n =>
    have eqn : Polynomial.X ^ (n + 1) * p = Polynomial.C c := by
      apply Polynomial.eq_of_infinite_eval_eq
      have hinf : Set.Infinite ({0}ᶜ : Set k) := Set.infinite_of_finite_compl (by simp)
      apply hinf.mono
      intro x hx
      have hx' : x ≠ 0 := hx
      have h := heval (Units.mk0 x hx')
      simp only [Units.val_mk0, zpow_negSucc, Units.val_inv_eq_inv_val,
        Units.val_pow_eq_pow_val] at h
      simp [Polynomial.eval_mul, Polynomial.eval_pow, h, hx']
    have := congrArg (Polynomial.eval 0) eqn
    simp [Polynomial.eval_mul, Polynomial.eval_pow, hc.symm] at this

variable {Q : FiniteQuiver} {d : Q.Vertex → ℕ} {θ : Q.Vertex → ℤ}

private lemma scaling_character (W U : (v : Q.Vertex) → Submodule k (Fin (d v) → k))
    (h : ∀ v, IsCompl (W v) (U v)) (t : kˣ) :
    determinantCharacter Q d k θ (fun v ↦ vertexScaling (h v) t) =
      t ^ subrepresentationWeight Q d k θ W := by
  change (∏ v, Matrix.GeneralLinearGroup.det (vertexScaling (h v) t) ^ θ v) = _
  suffices H : ∀ s : Finset Q.Vertex, ∏ v ∈ s, (t ^ Module.finrank k (W v)) ^ θ v =
      t ^ (∑ v ∈ s, θ v * (Module.finrank k (W v) : ℤ)) by
    simpa only [vertexScaling_det, subrepresentationWeight] using H Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert v s hvs ih =>
    rw [Finset.prod_insert hvs, Finset.sum_insert hvs, _root_.zpow_add, ih,
      ← zpow_natCast, ← _root_.zpow_mul, mul_comm (θ v)]

private lemma line_polynomial (M B : Representation Q d k) (f : CoordinateRing Q d k) :
    ∃ p : k[X], ∀ t : k, p.eval t = evaluate Q d k (fun a ↦ M a + (t - 1) • B a) f := by
  let line (x : Coordinate Q d) := Polynomial.C (M x.1 x.2.1 x.2.2) +
    (Polynomial.X - 1) * Polynomial.C (B x.1 x.2.1 x.2.2)
  refine ⟨MvPolynomial.eval₂Hom Polynomial.C line f, fun t ↦ ?_⟩
  change Polynomial.evalRingHom t _ = _
  rw [MvPolynomial.map_eval₂Hom]
  have he : (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id k := by ext; simp
  rw [he]
  apply congrArg (fun point : Coordinate Q d → k ↦ MvPolynomial.eval point f)
  funext x
  simp [line, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]

private lemma numerical_of_character [Infinite k] {M : Representation Q d k}
    (hM : CharacterSemistable Q d k θ M) : NumericallySemistable Q d k θ M := by
  obtain ⟨m, hm, f, hf, hc⟩ := hM
  intro W hW
  choose U hU using fun v ↦ Submodule.exists_isCompl (W v)
  let B : Representation Q d k := fun a ↦ LinearMap.toMatrix'
    (crossTerm (hU (Q.source a)) (hU (Q.target a)) (M a).mulVecLin)
  obtain ⟨p, hp⟩ := line_polynomial M B f
  have H := nonneg_of_polynomial_weight p (subrepresentationWeight Q d k θ W * (m : ℤ))
    (evaluate Q d k M f) hc (fun t ↦ by
      let g : BaseChangeGroup Q d k := fun v ↦ vertexScaling (hU v) t
      have horbit : baseChange Q d k g M = fun a ↦ M a + ((t : k) - 1) • B a :=
        funext fun a ↦ vertexScaling_arrow _ _ _ (hW a) t
      rw [hp, ← horbit, hf, show determinantCharacter Q d k θ g = _ from
        scaling_character W U hU t, _root_.zpow_mul, zpow_natCast, Units.val_pow_eq_pow_val])
  exact nonneg_of_mul_nonneg_left H (by exact_mod_cast hm : 0 < (m : ℤ))

end

/-! ### Cyclic grading of maximal minors -/

section

open Polynomial
open scoped Polynomial

variable {R : Type} [CommRing R] {m : ℕ}

private abbrev grade (a : ZMod m) : AddSubgroup R[X] :=
  (AddMonoidAlgebra.gradeBy R (Nat.castAddMonoidHom (ZMod m)) a).toAddSubgroup

private lemma det_mem_grade {J : Type} [Fintype J] [DecidableEq J] (r c : J → ZMod m)
    (A : Matrix J J R[X]) (hA : ∀ i j, A i j ∈ grade (r i - c j)) :
    A.det ∈ grade ((∑ i, r i) - ∑ j, c j) := by
  rw [Matrix.det_apply]
  apply AddSubgroup.sum_mem
  intro σ _
  apply AddSubgroup.zsmul_mem
  have hp := SetLike.prod_mem_graded (AddMonoidAlgebra.gradeBy R (Nat.castAddMonoidHom (ZMod m)))
    (fun i ↦ r (σ i) - c i) (fun i ↦ A (σ i) i) (F := Finset.univ) (fun i _ ↦ hA (σ i) i)
  simpa [Finset.sum_sub_distrib, Equiv.sum_comp] using hp

private lemma grade_natDegree {a : ZMod m} {p : R[X]} (h : p ∈ grade a) (hp : p ≠ 0) :
    (p.natDegree : ZMod m) = a :=
  h _ (Polynomial.natDegree_mem_support_of_ne_zero hp)

private lemma cross_minor {K I : Type} [Field K] [Fintype I] (A : Matrix I I K)
    (u v s t : Fin A.rank → I) :
    (A.submatrix u v).det * (A.submatrix s t).det =
      (A.submatrix s v).det * (A.submatrix u t).det := by
  obtain ⟨C, D, h⟩ := Matrix.exists_eq_mul_of_rank A
  have H (i j : Fin A.rank → I) : (A.submatrix i j).det =
      (C.submatrix i id).det * (D.submatrix id j).det := by
    calc
      _ = (((C * D).submatrix i j)).det := congrArg (fun G ↦ (G.submatrix i j).det) h
      _ = _ := by rw [Matrix.submatrix_mul _ _ _ id _ Function.bijective_id, Matrix.det_mul]
  rw [H, H, H, H]
  ring

private lemma exists_max_minor_degree {S I : Type} [CommRing S] [IsDomain S] [Fintype I]
    (A : Matrix I I S[X]) (r : ℕ) (hr : (A.map (algebraMap S[X] (FractionRing S[X]))).rank = r) :
    ∃ u v : Fin r → I, (A.submatrix u v).det ≠ 0 ∧
      ∀ s t : Fin r → I, (A.submatrix s t).det.natDegree ≤ (A.submatrix u v).det.natDegree := by
  classical
  let φ := algebraMap S[X] (FractionRing S[X])
  obtain ⟨i, j, hij⟩ := Matrix.exists_isUnit_det_submatrix_of_rank_eq (A.map φ) hr
  have hn : (A.submatrix i j).det ≠ 0 := fun h ↦ hij.ne_zero (by
    rw [← φ.map_det_submatrix, h, map_zero])
  let candidates := Finset.univ.filter (fun p : (Fin r → I) × (Fin r → I) ↦
    (A.submatrix p.1 p.2).det ≠ 0)
  have hne : candidates.Nonempty := ⟨(i, j), by simpa [candidates]⟩
  obtain ⟨⟨u, v⟩, huv, hmax⟩ := Finset.exists_max_image candidates
    (fun p ↦ (A.submatrix p.1 p.2).det.natDegree) hne
  refine ⟨u, v, (Finset.mem_filter.mp huv).2, fun s t ↦ ?_⟩
  by_cases st : (A.submatrix s t).det = 0
  · simp [st]
  · exact hmax (s, t) (by simpa [candidates])

-- At maximal rank the minors factor into row and column factors. Simultaneous cyclic shift
-- preserves degree, so shifting just the rows of a maximal-degree minor preserves degree too.
private lemma divides_graded_rank {S I : Type} [CommRing S] [IsDomain S] [Fintype I]
    (A : Matrix I I S[X]) (idx : I → ZMod m) (shift : I → I)
    (shift_idx : ∀ i, idx (shift i) = idx i + 1)
    (τ : S ≃+* S) (hcov : ∀ i j, A (shift i) (shift j) = (A i j).map τ.toRingHom)
    (hgrade : ∀ i j, A i j ∈ grade (idx i - idx j)) :
    m ∣ (A.map (algebraMap S[X] (FractionRing S[X]))).rank := by
  classical
  let φ := algebraMap S[X] (FractionRing S[X])
  let r := (A.map φ).rank
  let D (u v : Fin r → I) := (A.submatrix u v).det
  obtain ⟨u, v, huv, H⟩ := exists_max_minor_degree A r rfl
  let s := shift ∘ u
  let t := shift ∘ v
  have hst : D s t = (D u v).map τ.toRingHom := by
    change _ = Polynomial.mapRingHom τ.toRingHom _
    rw [RingHom.map_det_submatrix]
    exact congrArg Matrix.det (Matrix.ext fun i j ↦ hcov _ _)
  change D u v ≠ 0 at huv
  have hst0 : D s t ≠ 0 := by
    rw [hst]
    exact fun hh ↦ huv (Polynomial.map_injective τ.toRingHom τ.injective
      (hh.trans (Polynomial.map_zero _).symm))
  have hstd : (D s t).natDegree = (D u v).natDegree := by
    rw [hst, Polynomial.natDegree_map_eq_of_injective τ.injective]
  have cross : D u v * D s t = D s v * D u t := by
    apply IsFractionRing.injective S[X] (FractionRing S[X])
    change φ (_ * _) = φ (_ * _)
    simpa only [map_mul, D, RingHom.map_det_submatrix] using cross_minor (A.map φ) u v s t
  have H0 : D s v * D u t ≠ 0 := cross ▸ mul_ne_zero huv hst0
  obtain ⟨hsv, hut⟩ := mul_ne_zero_iff.mp H0
  have HD := congrArg Polynomial.natDegree cross
  rw [natDegree_mul huv hst0, natDegree_mul hsv hut, hstd] at HD
  have hav : (D s v).natDegree = (D u v).natDegree := by
    have he : (D u t).natDegree ≤ (D u v).natDegree := H u t
    have hs : (D s v).natDegree ≤ (D u v).natDegree := H s v
    omega
  have hh (a b : Fin r → I) (hn : D a b ≠ 0) := grade_natDegree
    (det_mem_grade (idx ∘ a) (idx ∘ b) _ (fun i j ↦ hgrade (a i) (b j))) hn
  have eqn := (hh s v hsv).symm.trans ((congrArg (Nat.cast : ℕ → ZMod m) hav).trans (hh u v huv))
  simp only [Function.comp_apply, s, shift_idx, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_one, sub_left_inj, add_eq_left] at eqn
  exact (ZMod.natCast_eq_zero_iff r m).mp eqn

private lemma rank_specialize_le {S I k : Type} [CommRing S] [IsDomain S] [Fintype I] [Field k]
    (A : Matrix I I S) (φ : S →+* k) :
    (A.map φ).rank ≤ (A.map (algebraMap S (FractionRing S))).rank := by
  let ψ := algebraMap S (FractionRing S)
  obtain ⟨u, v, h⟩ := Matrix.exists_isUnit_det_submatrix_of_rank_eq (A.map φ) rfl
  apply Matrix.le_rank_of_det_submatrix_ne_zero _ u v
  rw [← ψ.map_det_submatrix, ne_eq, map_eq_zero_iff ψ (IsFractionRing.injective S _)]
  exact fun e ↦ h.ne_zero (by rw [← φ.map_det_submatrix, e, map_zero])

private def specialize {V k : Type} [Field k] (y : V → k) (z : k) : (MvPolynomial V k)[X] →+* k :=
  Polynomial.eval₂RingHom (MvPolynomial.eval y) z

private lemma nonzero_spec {V k : Type} [Field k] [Infinite k] (p : (MvPolynomial V k)[X])
    (h : p ≠ 0) : ∃ y z, specialize y z p ≠ 0 := by
  by_contra! he
  apply h
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro i
  apply MvPolynomial.funext
  intro y
  have H (z : k) : Polynomial.eval₂ (MvPolynomial.eval y) z p = 0 := he y z
  have hp : p.map (MvPolynomial.eval y) = 0 := Polynomial.funext (fun z ↦ by
    simpa only [Polynomial.eval_map, Polynomial.eval_zero] using H z)
  simpa using congrArg (fun q : k[X] ↦ q.coeff i) hp

private lemma exists_spec_generic_rank {V I k : Type} [Fintype I] [Field k] [Infinite k]
    (A : Matrix I I (MvPolynomial V k)[X]) :
    ∃ y z, (A.map (specialize y z)).rank =
      (A.map (algebraMap _ (FractionRing (MvPolynomial V k)[X]))).rank := by
  let φ := algebraMap (MvPolynomial V k)[X] (FractionRing (MvPolynomial V k)[X])
  obtain ⟨u, v, h⟩ := Matrix.exists_isUnit_det_submatrix_of_rank_eq (A.map φ) rfl
  obtain ⟨y, z, hy⟩ := nonzero_spec (A.submatrix u v).det
    (fun e ↦ h.ne_zero (by rw [← φ.map_det_submatrix, e, map_zero]))
  exact ⟨y, z, le_antisymm (rank_specialize_le A _) (Matrix.le_rank_of_det_submatrix_ne_zero _ u v
    (by rwa [← RingHom.map_det_submatrix]))⟩

private abbrev Vars (D : Type) := (D × D) × (D × D)

-- Put a block of cyclic displacement a in degree a, with independent coefficients for each block.
private def pencil {D I k : Type} [Fintype D] [Field k] {m : ℕ} (e : D ≃ ZMod m)
    (B : Matrix (I × D) (I × D) k) : Matrix (I × D) (I × D) (MvPolynomial (Vars D) k)[X] :=
  fun i j ↦ Polynomial.monomial (e i.2 - e j.2).val (∑ h : D × D,
    MvPolynomial.C (B (i.1, h.1) (j.1, h.2)) * MvPolynomial.X ((i.2, j.2), h))

private lemma pencil_rank_dvd {D I k : Type} [Fintype D] [Fintype I] [Field k] {m : ℕ} [NeZero m]
    (e : D ≃ ZMod m) (B : Matrix (I × D) (I × D) k) :
    m ∣ ((pencil e B).map (algebraMap _ (FractionRing (MvPolynomial (Vars D) k)[X]))).rank := by
  let s : D ≃ D := e.trans ((Equiv.addRight (1 : ZMod m)).trans e.symm)
  have hs (i : D) : e (s i) = e i + 1 := by simp [s]
  let v : Vars D ≃ Vars D := (s.prodCongr s).prodCongr (Equiv.refl _)
  let τ := (MvPolynomial.renameEquiv k v).toRingEquiv
  apply divides_graded_rank _ (fun i ↦ e i.2) (fun i ↦ (i.1, s i.2)) (fun i ↦ hs _) τ
  · intro i j
    simp only [pencil, hs, add_sub_add_right_eq_sub, Polynomial.map_monomial]
    congr 1
    change _ = MvPolynomial.rename v _
    simp [v]
  · intro i j
    unfold pencil
    generalize (∑ h : D × D, _ : MvPolynomial (Vars D) k) = coeff
    have hm : monomial (e i.2 - e j.2).val coeff ∈ grade ((e i.2 - e j.2).val : ZMod m) :=
      AddMonoidAlgebra.single_mem_gradeBy (Nat.castAddMonoidHom (ZMod m)) _ _
    simpa only [ZMod.natCast_zmod_val] using hm

private lemma pencil_apply_spec {D I k : Type} [Fintype D] [Field k] {m : ℕ} (e : D ≃ ZMod m)
    (X : Matrix (I × D) (I × D) k) (y : Vars D → k) (z : k) (i j : I × D) :
    specialize y z (pencil e X i j) =
      (∑ h : D × D, X (i.1, h.1) (j.1, h.2) * y ((i.2, j.2), h)) * z ^ (e i.2 - e j.2).val := by
  simp only [specialize, pencil, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial,
    map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, Finset.sum_mul]

private lemma round_rank {D I k : Type} [Fintype D] [Nonempty D] [Fintype I] [Field k] [Infinite k]
    (B : Submodule k (Matrix I I k)) (X : Matrix (I × D) (I × D) k) (hX : X ∈ kroneckerBlowup B D) :
    ∃ r A, A ∈ kroneckerBlowup B D ∧ X.rank ≤ A.rank ∧ A.rank = r * Fintype.card D := by
  classical
  let m := Fintype.card D
  have hm : NeZero m := ⟨Fintype.card_ne_zero⟩
  let e : D ≃ ZMod m := Fintype.equivOfCardEq (ZMod.card m).symm
  let G := pencil e X
  let φ := algebraMap (MvPolynomial (Vars D) k)[X] (FractionRing (MvPolynomial (Vars D) k)[X])
  obtain ⟨r, hr⟩ := pencil_rank_dvd e X
  obtain ⟨y, z, hy⟩ := exists_spec_generic_rank G
  let δ (a : Vars D) : k := if a.2 = a.1 then 1 else 0
  have hδ : G.map (specialize δ 1) = X := by
    ext i j
    simp [Matrix.map_apply, G, pencil_apply_spec, δ, mul_ite]
  refine ⟨r, _, ?_, hδ ▸ (rank_specialize_le G (specialize δ 1)).trans_eq hy.symm,
    hy.trans (hr.trans (Nat.mul_comm ..))⟩
  apply Matrix.mem_kroneckerBlowup_iff.mpr
  intro a b
  let c := z ^ (e a - e b).val
  have H : (G.map (specialize y z)).submatrix (fun i ↦ (i, a)) (fun j ↦ (j, b)) =
      c • ∑ h : D × D, y ((a, b), h) • X.submatrix (fun i ↦ (i, h.1)) (fun j ↦ (j, h.2)) := by
    ext i j
    simp [G, pencil_apply_spec, Matrix.submatrix_apply, Matrix.map_apply, Matrix.smul_apply,
      Matrix.sum_apply, smul_eq_mul, c, mul_comm]
  rw [H]
  exact B.smul_mem _ (B.sum_mem fun h _ ↦
    B.smul_mem _ (Matrix.mem_kroneckerBlowup_iff.mp hX h.1 h.2))

end

/-! ### Full rank in a blow-up -/

section

variable {k I : Type} [Field k] [Fintype I] (B : Submodule k (Matrix I I k))

private def Nonshrinking := ∀ S : Submodule k (I → k),
  Module.finrank k S ≤ Module.finrank k (Submodule.map₂ (Matrix.mulVecBilin k k) B S)

private lemma blowup_nonshrinking {D : Type} [Fintype D] [Nonempty D] (hn : Nonshrinking B) :
    Nonshrinking (Matrix.kroneckerBlowup B D) := by
  intro S
  by_contra! h
  have H := (Matrix.kroneckerBlowup_shrunkSpace_descent B S (s := 1) h).2
  have hP := hn S.projectedColumnSpace
  rw [Nat.sub_eq_zero_of_le hP, zero_mul] at H
  omega

private lemma wong_escape {D : Type} [Fintype D] [Nonempty D] (hn : Nonshrinking B)
    (A : Matrix (I × D) (I × D) k) (hA : A.rank < Fintype.card (I × D)) :
    ¬LinearMap.secondWongLimit A.mulVecLin
      ((Matrix.kroneckerBlowup B D).map (Matrix.mulVecBilin k k)) ≤ A.mulVecLin.range := by
  intro h
  have he := LinearMap.secondWongLimit_deficiency _ _ h
  rw [Submodule.map₂_map_left, LinearMap.id_comp] at he
  have hn' := blowup_nonshrinking B hn ((LinearMap.secondWongLimit A.mulVecLin
    ((Matrix.kroneckerBlowup B D).map (Matrix.mulVecBilin k k))).comap A.mulVecLin)
  have hker := A.mulVecLin.finrank_range_add_finrank_ker
  rw [Matrix.finrank_range_mulVecLin] at hker
  rw [Module.finrank_fintype_fun_eq_card] at hker
  omega

private def Attains (r : ℕ) : Prop := ∃ (D : Type) (_ : Fintype D) (_ : Nonempty D),
  ∃ A : Matrix (I × D) (I × D) k, A ∈ Matrix.kroneckerBlowup B D ∧ A.rank = r * Fintype.card D

private def CanRound : Prop := ∀ (D : Type) [Fintype D] [Nonempty D] (X : Matrix (I × D) (I × D) k),
  X ∈ Matrix.kroneckerBlowup B D → ∃ r A, A ∈ Matrix.kroneckerBlowup B D ∧
    X.rank ≤ A.rank ∧ A.rank = r * Fintype.card D

-- Maximize normalized integral rank over all positive blow-up sizes.
private lemma full_from_rounding [CharZero k] (hn : Nonshrinking B) (hr : CanRound B) :
    Attains B (Fintype.card I) := by
  classical
  let R : Set ℕ := {r | Attains B r}
  have hzero : 0 ∈ R := ⟨Unit, inferInstance, inferInstance, 0, Submodule.zero_mem _, by simp⟩
  have bound : ∀ r ∈ R, r ≤ Fintype.card I := by
    rintro r ⟨D, instF, instN, A, _, he⟩
    have h := Matrix.rank_le_card_width A
    rw [he, Fintype.card_prod] at h
    exact Nat.le_of_mul_le_mul_right h Fintype.card_pos
  have hb : BddAbove R := ⟨_, fun x hx ↦ bound x hx⟩
  let r := sSup R
  have hmem : r ∈ R := Nat.sSup_mem ⟨0, hzero⟩ hb
  suffices r = Fintype.card I by rwa [← this]
  apply le_antisymm (bound r hmem)
  by_contra! hlt
  obtain ⟨D, instF, instN, A, hA, he⟩ := hmem
  have hltA : A.rank < Fintype.card (I × D) := by
    rw [he, Fintype.card_prod]
    exact Nat.mul_lt_mul_of_pos_right hlt Fintype.card_pos
  let size := Fintype.card I * Fintype.card D * (r + 1)
  let S := (Finset.range (size + 1)).map (⟨Nat.cast, Nat.cast_injective⟩ : ℕ ↪ k)
  have hS : size < S.card := by simp [S]
  obtain ⟨_, _, _, _, X, hX, hinc, _⟩ := Matrix.exists_wongShift_rank_increment A B r (r + 1)
    hA he (wong_escape B hn A hltA) (Nat.lt_succ_self _) S hS
  obtain ⟨r', A', hA', hh, he'⟩ := hr _ X hX
  have hmem' : r' ∈ R := ⟨_, inferInstance, inferInstance, A', hA', he'⟩
  have hmax : r' ≤ r := le_csSup hb hmem'
  have H := (hinc.trans_le hh).trans_le (he'.le.trans (Nat.mul_le_mul_right _ hmax))
  simp [Fintype.card_prod, Nat.mul_assoc] at H

end

/-! ### The weighted path-operator space -/

section

private lemma det_blocks {k I : Type} [Field k] [Fintype I] [DecidableEq I]
    {n : I → ℕ} (A : (i : I) → Matrix (Fin (n i)) (Fin (n i)) k) :
    (Matrix.blockDiagonal' A).det = ∏ i, (A i).det := by
  let orderI : LinearOrder I :=
    LinearOrder.lift' (Fintype.equivFin I) (Fintype.equivFin I).injective
  have htri : (Matrix.blockDiagonal' A).BlockTriangular Sigma.fst := by
    intro x y h
    exact Matrix.blockDiagonal'_apply_ne _ _ _ (ne_of_gt h)
  rw [htri.det_fintype]
  apply Finset.prod_congr rfl
  intro i _
  let emb (a : Fin (n i)) : {x : Σ j, Fin (n j) // x.1 = i} := ⟨⟨i, a⟩, rfl⟩
  let e := Equiv.ofBijective emb (show Function.Bijective emb from ⟨fun _ _ h ↦ by
    simpa [emb] using h, by rintro ⟨⟨j, a⟩, rfl⟩; exact ⟨a, rfl⟩⟩)
  rw [← Matrix.det_submatrix_equiv_self e]
  congr 1
  ext a b
  exact Matrix.blockDiagonal'_apply_eq A i a b

variable {Q : FiniteQuiver} {d : Q.Vertex → ℕ} {k : Type} [Field k]

private abbrev Copies (w : Q.Vertex → ℕ) := Σ v, Fin (w v)

private abbrev Slots (d w : Q.Vertex → ℕ) := Σ a : Copies w, Fin (d a.1)

private def transport (w : Q.Vertex → ℕ) (g : BaseChangeGroup Q d k) :
    Matrix (Slots d w) (Slots d w) k := Matrix.blockDiagonal' fun a : Copies w ↦ (g a.1).val

private lemma transport_det (w : Q.Vertex → ℕ) (g : BaseChangeGroup Q d k) :
    (transport w g).det = ((∏ v, Matrix.GeneralLinearGroup.det (g v) ^ w v : kˣ) : k) := by
  rw [transport, det_blocks, Fintype.prod_sigma]
  simp only [Units.coe_prod, Units.val_pow_eq_pow_val, GeneralLinearGroup.val_det_apply]
  apply Finset.prod_congr rfl
  intro v _
  change (∏ _ : Fin (w v), (g v).val.det) = _
  simp

private lemma balance_det {θ : Q.Vertex → ℤ} {p n : Q.Vertex → ℕ} {m : ℕ}
    (h : ∀ v, (p v : ℤ) = θ v * m + n v) (g : BaseChangeGroup Q d k) :
    (transport p g).det = (determinantCharacter Q d k θ g : k) ^ m * (transport n g).det := by
  rw [transport_det, transport_det, ← Units.val_pow_eq_pow_val, ← Units.val_mul]
  apply congrArg Units.val
  change _ = (∏ v, Matrix.GeneralLinearGroup.det (g v) ^ θ v) ^ m * _
  rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro v _
  rw [← zpow_natCast _ (p v), h, _root_.zpow_add, _root_.zpow_mul, zpow_natCast, zpow_natCast]

private inductive Walk (Q : FiniteQuiver) (s : Q.Vertex) : Q.Vertex → Type where
  | nil : Walk Q s s
  | snoc (a : Q.Arrow) : Walk Q s (Q.source a) → Walk Q s (Q.target a)

private def walkMap {R : Type} [CommSemiring R] (M : Representation Q d R) {s : Q.Vertex} :
    {v : Q.Vertex} → Walk Q s v → (Fin (d s) → R) →ₗ[R] (Fin (d v) → R)
  | _, .nil => LinearMap.id
  | _, .snoc a p => (M a).mulVecLin ∘ₗ walkMap M p

private abbrev Vectors (d w : Q.Vertex → ℕ) (k : Type) := (a : Copies w) → Fin (d a.1) → k

-- Close all source projections of S under paths, including paths of length zero.
private def generated (M : Representation Q d k) {n : Q.Vertex → ℕ}
    (S : Submodule k (Vectors d n k)) (v : Q.Vertex) : Submodule k (Fin (d v) → k) :=
  ⨆ (a : Copies n) (p : Walk Q a.1 v), S.map (walkMap M p ∘ₗ LinearMap.proj a)

private lemma generated_sub (M : Representation Q d k) {n : Q.Vertex → ℕ}
    (S : Submodule k (Vectors d n k)) : IsSubrepresentation Q d k M (generated M S) := by
  intro b
  simp only [generated, Submodule.map_iSup, iSup_le_iff, ← Submodule.map_comp]
  intro a p
  exact le_iSup_of_le a <| le_iSup_of_le (Walk.snoc b p) le_rfl

private lemma le_copies_generated (M : Representation Q d k) {n : Q.Vertex → ℕ}
    (S : Submodule k (Vectors d n k)) :
    S ≤ Submodule.pi Set.univ (fun a : Copies n ↦ generated M S a.1) := by
  intro x hx a _
  exact (le_iSup_of_le a <| le_iSup_of_le Walk.nil le_rfl :
    S.map (walkMap M (.nil (s := a.1)) ∘ₗ LinearMap.proj a) ≤ generated M S a.1)
    (Submodule.mem_map_of_mem hx)

private def blockPath {R : Type} [CommSemiring R] {p n : Q.Vertex → ℕ} (M : Representation Q d R)
    (a : Copies n) (b : Copies p) (w : Walk Q a.1 b.1) : Vectors d n R →ₗ[R] Vectors d p R :=
  LinearMap.single R (fun i : Copies p ↦ Fin (d i.1) → R) b ∘ₗ walkMap M w ∘ₗ LinearMap.proj a

private def pathSpace (p n : Q.Vertex → ℕ) (M : Representation Q d k) :
    Submodule k (Vectors d n k →ₗ[k] Vectors d p k) :=
  Submodule.span k {f | ∃ a b w, f = blockPath M a b w}

private lemma copies_le_image (p n : Q.Vertex → ℕ) (M : Representation Q d k)
    (S : Submodule k (Vectors d n k)) :
    Submodule.pi Set.univ (fun b : Copies p ↦ generated M S b.1) ≤
      Submodule.map₂ LinearMap.id (pathSpace p n M) S := by
  rw [← Submodule.iSup_map_single]
  simp only [generated, Submodule.map_iSup, iSup_le_iff, ← Submodule.map_comp]
  intro b a w y hy
  obtain ⟨x, hx, rfl⟩ := hy
  exact Submodule.apply_mem_map₂ LinearMap.id
    (Submodule.subset_span (show blockPath M a b w ∈ _ from ⟨a, b, w, rfl⟩) :
      blockPath M a b w ∈ pathSpace p n M) hx

private lemma finrank_copies (w : Q.Vertex → ℕ) (W : (v : Q.Vertex) → Submodule k (Fin (d v) → k)) :
    Module.finrank k (Submodule.pi Set.univ fun a : Copies w ↦ W a.1) =
      ∑ v, w v * Module.finrank k (W v) := by
  let e : (Submodule.pi Set.univ fun a : Copies w ↦ W a.1) ≃ₗ[k] ((a : Copies w) → W a.1) :=
    { toFun := fun x a ↦ ⟨x.val a, x.property a trivial⟩
      invFun := fun y ↦ ⟨fun a ↦ (y a).val, fun a _ ↦ (y a).property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  rw [e.finrank_eq, Module.finrank_pi_fintype, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro v _
  change (∑ _ : Fin (w v), Module.finrank k (W v)) = _
  simp

private lemma noShrunk_of_numerical {p n : Q.Vertex → ℕ} {θ : Q.Vertex → ℤ}
    (hw : ∀ v, θ v = (p v : ℤ) - n v) {M : Representation Q d k}
    (hM : NumericallySemistable Q d k θ M) (S : Submodule k (Vectors d n k)) :
    Module.finrank k S ≤ Module.finrank k (Submodule.map₂ LinearMap.id (pathSpace p n M) S) := by
  let W := generated M S
  have H := hM W (generated_sub M S)
  simp only [subrepresentationWeight, hw, sub_mul, Finset.sum_sub_distrib, sub_nonneg] at H
  apply (Submodule.finrank_mono (le_copies_generated M S)).trans
  apply le_trans _ (Submodule.finrank_mono (copies_le_image p n M S))
  rw [finrank_copies, finrank_copies]
  exact_mod_cast H


private def coords {I : Type} (R : Type) [CommSemiring R] {w : Q.Vertex → ℕ} (e : I ≃ Slots d w) :
    (I → R) ≃ₗ[R] Vectors d w R :=
  (LinearEquiv.funCongrLeft R R e.symm).trans (LinearEquiv.piCurry R (fun _ _ ↦ R))

private def asMatrix {I R : Type} [CommSemiring R] [DecidableEq I] [Fintype I]
    {p n : Q.Vertex → ℕ} (ep : I ≃ Slots d p) (en : I ≃ Slots d n) :
    (Vectors d n R →ₗ[R] Vectors d p R) ≃ₗ[R] Matrix I I R :=
  ((coords R en).symm.arrowCongr (coords R ep).symm).trans LinearMap.toMatrix'

private lemma asMatrix_apply {I R : Type} [CommSemiring R] [DecidableEq I] [Fintype I]
    {p n : Q.Vertex → ℕ} (ep : I ≃ Slots d p) (en : I ≃ Slots d n)
    (f : Vectors d n R →ₗ[R] Vectors d p R) (x : I → R) :
    asMatrix ep en f *ᵥ x = (coords R ep).symm (f (coords R en x)) :=
  LinearMap.toMatrix'_mulVec _ _

private def genericArrows : Representation Q d (CoordinateRing Q d k) :=
  fun a i j ↦ MvPolynomial.X ⟨a, i, j⟩

private lemma eval_walk (M : Representation Q d k) {u v : Q.Vertex} (w : Walk Q u v)
    (x : Fin (d u) → CoordinateRing Q d k) :
    (fun i ↦ evaluate Q d k M (walkMap genericArrows w x i)) =
      walkMap M w (fun j ↦ evaluate Q d k M (x j)) := by
  let φ := MvPolynomial.eval (fun x : Coordinate Q d ↦ M x.1 x.2.1 x.2.2)
  induction w with
  | nil => rfl
  | snoc a w ih =>
    funext i
    change φ ((_ *ᵥ _) i) = (M a *ᵥ _) i
    rw [RingHom.map_mulVec]
    have he : (genericArrows (k := k) a).map φ = M a := by ext; simp [genericArrows, φ]
    rw [he]
    exact congrArg (fun y ↦ (M a *ᵥ y) i) ih

private lemma eval_block {I : Type} [Fintype I] [DecidableEq I] {p n : Q.Vertex → ℕ}
    (ep : I ≃ Slots d p) (en : I ≃ Slots d n) (a : Copies n) (b : Copies p) (w : Walk Q a.1 b.1)
    (M : Representation Q d k) :
    (asMatrix ep en (blockPath genericArrows a b w)).map (evaluate Q d k M) =
      asMatrix ep en (blockPath M a b w) := by
  ext i j
  change evaluate Q d k M ((Pi.single b (walkMap genericArrows w _) :
    Vectors d p (CoordinateRing Q d k))
    (ep i).1 (ep i).2) = (Pi.single b (walkMap M w _) : Vectors d p k) (ep i).1 (ep i).2
  generalize ep i = q
  obtain ⟨c, l⟩ := q
  by_cases h : c = b
  · subst c
    simp only [Pi.single_eq_same]
    rw [congrFun (eval_walk M w _) l]
    apply congrArg (fun x ↦ walkMap M w x l)
    funext q
    change evaluate Q d k M ((Pi.single j 1 : I → CoordinateRing Q d k) (en.symm ⟨a, q⟩)) =
      (Pi.single j 1 : I → k) (en.symm ⟨a, q⟩)
    by_cases hq : en.symm ⟨a, q⟩ = j <;> simp [hq, evaluate]
  · simp [Pi.single_eq_of_ne h, evaluate]

private def coordAction {I : Type} {n : Q.Vertex → ℕ} (e : I ≃ Slots d n)
    (g : BaseChangeGroup Q d k) :=
  (transport n g).submatrix e e

private lemma action_apply {I : Type} [Fintype I] {n : Q.Vertex → ℕ} (e : I ≃ Slots d n)
    (g : BaseChangeGroup Q d k) (x : I → k) (a : Copies n) :
    coords k e (coordAction e g *ᵥ x) a = (g a.1).val *ᵥ coords k e x a := by
  funext l
  change ((transport n g).submatrix e e *ᵥ x) (e.symm ⟨a, l⟩) = _
  rw [Matrix.submatrix_mulVec_equiv, Function.comp_apply, Equiv.apply_symm_apply]
  simp only [transport, Matrix.mulVec, dotProduct]
  rw [Fintype.sum_sigma, Finset.sum_eq_single a]
  · apply Finset.sum_congr rfl
    intro j _
    rw [Matrix.blockDiagonal'_apply_eq]
    rfl
  · intro b _ hba
    apply Finset.sum_eq_zero
    intro j _
    rw [Matrix.blockDiagonal'_apply_ne _ _ _ hba.symm, zero_mul]
  · simp

private lemma walk_covariant (M : Representation Q d k) (g : BaseChangeGroup Q d k)
    {u v : Q.Vertex} (w : Walk Q u v) (x : Fin (d u) → k) :
    (g v).val *ᵥ walkMap M w x = walkMap (baseChange Q d k g M) w ((g u).val *ᵥ x) := by
  induction w with
  | nil => rfl
  | snoc a w ih =>
    change (g (Q.target a)).val *ᵥ (M a *ᵥ _) = baseChange Q d k g M a *ᵥ _
    rw [← ih]
    simp only [baseChange, Matrix.mulVec_mulVec, Matrix.mul_assoc, ← Units.val_mul,
      inv_mul_cancel, Units.val_one, Matrix.mul_one]

private lemma block_covariant {I : Type} [Fintype I] [DecidableEq I] {p n : Q.Vertex → ℕ}
    (ep : I ≃ Slots d p) (en : I ≃ Slots d n) (a : Copies n) (b : Copies p) (w : Walk Q a.1 b.1)
    (M : Representation Q d k) (g : BaseChangeGroup Q d k) :
    coordAction ep g * asMatrix ep en (blockPath M a b w) =
      asMatrix ep en (blockPath (baseChange Q d k g M) a b w) * coordAction en g := by
  apply Matrix.ext_iff_mulVec.mpr
  intro x
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, asMatrix_apply, asMatrix_apply]
  apply (coords k ep).injective
  funext c
  rw [action_apply, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  by_cases hc : c = b
  · subst c
    simpa only [blockPath, LinearMap.comp_apply, LinearMap.single_apply, Pi.single_eq_same,
      LinearMap.proj_apply, action_apply] using walk_covariant M g w ((coords k en x) a)
  · simp [blockPath, hc]

private abbrev ev {Q : FiniteQuiver} {d : Q.Vertex → ℕ} {k : Type} [Field k]
    (M : Representation Q d k) := MvPolynomial.eval (fun x : Coordinate Q d ↦ M x.1 x.2.1 x.2.2)

private def matrixSpace {I : Type} [Fintype I] [DecidableEq I] {p n : Q.Vertex → ℕ}
    (ep : I ≃ Slots d p) (en : I ≃ Slots d n) (M : Representation Q d k) :=
  (pathSpace p n M).map (asMatrix ep en).toLinearMap

private lemma lift_polynomial {I : Type} [Fintype I] [DecidableEq I] {p n : Q.Vertex → ℕ}
    (ep : I ≃ Slots d p) (en : I ≃ Slots d n) (M : Representation Q d k)
    {A : Matrix I I k} (hA : A ∈ matrixSpace ep en M) :
    ∃ P : Matrix I I (CoordinateRing Q d k), P.map (ev M) = A ∧
      ∀ g N, coordAction ep g * P.map (ev N) =
        P.map (ev (baseChange Q d k g N)) * coordAction en g := by
  obtain ⟨f, hf, rfl⟩ := hA
  change ∃ P : Matrix I I (CoordinateRing Q d k), P.map (ev M) = asMatrix ep en f ∧ _
  induction hf using Submodule.span_induction with
  | mem f h =>
    obtain ⟨a, b, w, rfl⟩ := h
    exact ⟨asMatrix ep en (blockPath genericArrows a b w), eval_block ep en a b w M,
      fun g N ↦ by
        change coordAction ep g * Matrix.map _ (evaluate Q d k N) =
          Matrix.map _ (evaluate Q d k (baseChange Q d k g N)) * coordAction en g
        simpa only [eval_block] using block_covariant ep en a b w N g⟩
  | zero => exact ⟨0, by simp, by simp⟩
  | add f f' _ _ h h' =>
    obtain ⟨P, hP, h⟩ := h
    obtain ⟨T, hT, h'⟩ := h'
    exact ⟨P+T, by simp [Matrix.map_add, hP, hT], fun g N ↦ by
      simp [Matrix.map_add, mul_add, add_mul, h, h']⟩
  | smul c f _ h =>
    obtain ⟨P, hP, h⟩ := h
    have hs (N : Representation Q d k) : (c • P).map (ev N) = c • P.map (ev N) := by
      ext i j
      simp [Matrix.map_apply, Matrix.smul_apply, MvPolynomial.smul_eq_C_mul, smul_eq_mul, ev]
    exact ⟨c • P, by rw [hs, hP, map_smul], fun g N ↦ by
      rw [hs, hs, Matrix.mul_smul, Matrix.smul_mul, h]⟩

private lemma matrixSpace_nonshrinking {I : Type} [Fintype I] [DecidableEq I] {p n : Q.Vertex → ℕ}
    (ep : I ≃ Slots d p) (en : I ≃ Slots d n) {M : Representation Q d k} {θ : Q.Vertex → ℤ}
    (hw : ∀ v, θ v = (p v : ℤ) - n v) (hM : NumericallySemistable Q d k θ M)
    (S : Submodule k (I → k)) : Module.finrank k S ≤
      Module.finrank k (Submodule.map₂ (Matrix.mulVecBilin k k) (matrixSpace ep en M) S) := by
  let U := S.map (coords k en).toLinearMap
  let Y := Submodule.map₂ (Matrix.mulVecBilin k k) (matrixSpace ep en M) S
  have hY : Submodule.map₂ LinearMap.id (pathSpace p n M) U ≤ Y.map (coords k ep).toLinearMap := by
    apply Submodule.map₂_le.mpr
    rintro f hf _ ⟨x, hx, rfl⟩
    refine ⟨asMatrix ep en f *ᵥ x, Submodule.apply_mem_map₂ (Matrix.mulVecBilin k k)
      (Submodule.mem_map_of_mem hf : asMatrix ep en f ∈ matrixSpace ep en M) hx, ?_⟩
    simp [asMatrix_apply]
  have H := (noShrunk_of_numerical hw hM U).trans (Submodule.finrank_mono hY)
  simpa only [U, LinearEquiv.finrank_map_eq] using H

private lemma assemble_blocks {I D : Type} [Fintype I] [Fintype D] [DecidableEq D]
    (G H : Matrix I I k) (L T : D → D → Matrix I I k) (h : ∀ a b, G * L a b = T a b * H) :
    Matrix.blockDiagonal (fun _ : D ↦ G) * Matrix.of (fun i j : I × D ↦ L i.2 j.2 i.1 j.1) =
      Matrix.of (fun i j : I × D ↦ T i.2 j.2 i.1 j.1) * Matrix.blockDiagonal (fun _ : D ↦ H) := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simpa [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.blockDiagonal_apply,
    ite_mul, mul_ite] using congrFun (congrFun (h a b) i) j

private lemma character_of_full_blowup {I D : Type} [Fintype I] [DecidableEq I] [Fintype D]
    [Nonempty D] [Infinite k] {p n : Q.Vertex → ℕ} (ep : I ≃ Slots d p) (en : I ≃ Slots d n)
    {θ : Q.Vertex → ℤ} (hw : ∀ v, θ v = (p v : ℤ) - n v) {M : Representation Q d k}
    (A : Matrix (I × D) (I × D) k) (hA : A ∈ Matrix.kroneckerBlowup (matrixSpace ep en M) D)
    (hr : A.rank = Fintype.card I * Fintype.card D) : CharacterSemistable Q d k θ M := by
  classical
  have hdet := (A.isUnit_iff_isUnit_det.mp (Matrix.mulVec_surjective_iff_isUnit.mp
    (Matrix.mulVec_surjective_iff_rank_eq_card.mpr (by simpa using hr)))).ne_zero
  choose P hP hlaw using fun a b ↦
    lift_polynomial ep en M (Matrix.mem_kroneckerBlowup_iff.mp hA a b)
  let T : Matrix (I × D) (I × D) (CoordinateRing Q d k) := fun i j ↦ P i.2 j.2 i.1 j.1
  have heval (N : Representation Q d k) : evaluate Q d k N T.det = (T.map (ev N)).det :=
    (ev N).map_det T
  refine ⟨Fintype.card D, Fintype.card_pos, T.det, fun g N ↦ ?_, ?_⟩
  · let G := coordAction ep g
    let H := coordAction en g
    have hGH : G.det = (determinantCharacter Q d k θ g : k) * H.det := by
      simpa only [G, H, coordAction, Matrix.det_submatrix_equiv_self, pow_one] using
        balance_det (m := 1) (p := p) (n := n) (θ := θ) (fun v ↦ by rw [hw]; simp) g
    have hn : H.det ≠ 0 := by
      rw [show H.det = (transport n g).det from Matrix.det_submatrix_equiv_self .., transport_det]
      exact Units.ne_zero _
    have hh : (Matrix.blockDiagonal (fun _ : D ↦ G)) * T.map (ev N) =
        T.map (ev (baseChange Q d k g N)) * (Matrix.blockDiagonal (fun _ : D ↦ H)) :=
      assemble_blocks G H _ _ (fun a b ↦ hlaw a b g N)
    have hd := congrArg Matrix.det hh
    simp only [Matrix.det_mul, Matrix.det_blockDiagonal, Finset.prod_const, Finset.card_univ] at hd
    rw [heval, heval]
    apply mul_right_cancel₀ (pow_ne_zero (Fintype.card D) hn)
    rw [← hd, hGH, mul_pow]
    ring
  · rw [heval]
    have he : T.map (ev M) = A := Matrix.ext fun i j ↦ congrFun (congrFun (hP i.2 j.2) i.1) j.1
    rwa [he]

private lemma slots_card (w : Q.Vertex → ℕ) : Fintype.card (Slots d w) = ∑ v, w v * d v := by
  rw [Fintype.card_sigma, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro v _
  change (∑ _ : Fin (w v), Fintype.card (Fin (d v))) = _
  simp

private lemma slots_equiv {p n : Q.Vertex → ℕ} {θ : Q.Vertex → ℤ}
    (hw : ∀ v, θ v = (p v : ℤ) - n v) (h : dimensionWeight Q d θ = 0) :
    Nonempty (Slots d n ≃ Slots d p) := by
  refine ⟨Fintype.equivOfCardEq ?_⟩
  rw [slots_card, slots_card]
  simp only [dimensionWeight, hw, sub_mul, Finset.sum_sub_distrib, sub_eq_zero] at h
  exact_mod_cast h.symm

end

/-- King's criterion: let $Q$ be a finite quiver, $d$ a dimension vector, $k$ an algebraically
closed field of characteristic zero and $\theta$ an integer weight with $\sum_v \theta_v d_v = 0$. A
representation $M$ of $Q$ of dimension $d$ over $k$ has a semi-invariant polynomial $f$ of some
weight $\chi_\theta^m$ with $m > 0$ (that is, $f(g \cdot M') = \chi_\theta(g)^m f(M')$ for all $g$
and $M'$, where $\chi_\theta(g) = \prod_v \det(g_v)^{\theta_v}$) with $f(M) \neq 0$ if and only if
$\sum_v \theta_v \dim W_v \ge 0$ for every subrepresentation $W$ of $M$. -/
public theorem king_numerical_criterion (Q : FiniteQuiver)
    (d : Q.Vertex → ℕ) (k : Type) [Field k] [IsAlgClosed k] [CharZero k]
    (θ : Q.Vertex → ℤ) (hθ : dimensionWeight Q d θ = 0)
    (M : Representation Q d k) :
    CharacterSemistable Q d k θ M ↔ NumericallySemistable Q d k θ M := by
  classical
  refine ⟨numerical_of_character, fun hM ↦ ?_⟩
  let p (v : Q.Vertex) := (θ v).toNat
  let n (v : Q.Vertex) := (-θ v).toNat
  have hw (v : Q.Vertex) : θ v = (p v : ℤ) - n v := by dsimp [p, n]; omega
  obtain ⟨ep⟩ := slots_equiv hw hθ
  let en := Equiv.refl (Slots d n)
  let B := matrixSpace ep en M
  obtain ⟨D, instF, instN, A, hA, hr⟩ := full_from_rounding B
    (matrixSpace_nonshrinking ep en hw hM) (fun _ _ _ X hX ↦ round_rank B X hX)
  exact character_of_full_blowup ep en hw A hA hr

end WantedExt.AlgebraicGeometry.QuiverGITWanted
