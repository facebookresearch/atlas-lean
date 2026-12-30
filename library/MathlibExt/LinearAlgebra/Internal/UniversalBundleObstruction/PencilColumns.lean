/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Internal.UniversalBundleObstruction.PencilBrackets

@[expose] public noncomputable section

/-!
# The cyclic pencil and its approximate columns
-/

namespace MathlibExt.LinearAlgebra.SectionPencil.Internal

open Module MathlibExt.RingTheory.Specialisation.Internal
open MathlibExt.LinearAlgebra.CyclicShiftMatrix.Internal

universe u
variable {k K V ι : Type u} [Field k] [Field K] [Algebra k K]
  [AddCommGroup V] [Module k V] [Module K V] [IsScalarTower k K V] {n : ℕ}

private theorem mix_weighted (M : Matrix (Fin n) (Fin n) k) (w : Fin n → k) (x : V) (j : Fin n) :
    mix M (fun i ↦ w i • x) j = M.mulVec w j • x := by
  simp only [mix, Matrix.mulVec, dotProduct, Finset.sum_smul, smul_smul]

private theorem mix_add (M : Matrix (Fin n) (Fin n) k) (x y : Fin n → V) (j : Fin n) :
    mix M (fun i ↦ x i + y i) j = mix M x j + mix M y j := by
  simp only [mix, smul_add, Finset.sum_add_distrib]

private theorem mix_neg (M : Matrix (Fin n) (Fin n) k) (x : Fin n → V) (j : Fin n) :
    mix M (fun i ↦ -x i) j = -mix M x j := by
  simp only [mix, smul_neg, Finset.sum_neg_distrib]

private theorem mix_smul (M : Matrix (Fin n) (Fin n) k) (x : Fin n → V) (a : k) (j : Fin n) :
    mix M (fun i ↦ a • x i) j = a • mix M x j := by
  simp only [mix, Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ smul_comm _ _ _

-- The approximate columns of a sum of two weighted maps.
private def columns (S D : Matrix (Fin n) (Fin n) k) (a : k) (b c d e : K) :
    (Fin n → k) →ₗ[k] V →ₗ[K] (Fin n → V × V) where
  toFun w :=
    { toFun := fun x i ↦ (-(w i • b • x + a • (D.mulVec w i • d • x +
          (S * D).mulVec w i • e • x)), w i • x + a • S.mulVec w i • c • x)
      map_add' := by
        intro x y
        ext i <;> simp [smul_add] <;> abel
      map_smul' := by
        intro p x
        ext i <;> simp only [Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, smul_neg,
          smul_add, smul_comm p, RingHom.id_apply] }
  map_add' := by
    intro w z
    ext x i <;> simp [Matrix.mulVec_add, add_smul, smul_add] <;> abel
  map_smul' := by
    intro p w
    ext x i <;> simp [Matrix.mulVec_smul, mul_smul, smul_add, smul_comm p a]

private theorem columns_bracket (S D : Matrix (Fin n) (Fin n) k) (a : k) (b c d e : K)
    (w : Fin n → k) (x : V) (j : Fin n) :
    let X := fun i ↦ (columns S D a b c d e w x i).1
    let Y := fun i ↦ (columns S D a b c d e w x i).2
    X j + b • Y j + a • (c • mix S X j + d • mix D Y j + e • mix (S * D) Y j) =
      -((bracket S D (a ^ 2 • w) j • (c * d) + bracket S (S * D) (a ^ 2 • w) j • (c * e)) • x) := by
  dsimp only [columns, LinearMap.coe_mk, AddHom.coe_mk]
  simp only [mix_neg, mix_add, mix_smul, mix_weighted, map_smul, Pi.smul_apply, smul_eq_mul,
    bracket, Matrix.mulVecLin_apply, Matrix.sub_mulVec, Pi.sub_apply, Matrix.mulVec_mulVec]
  have hV (s : k) (v : V) : s • v = algebraMap k K s • v := (algebraMap_smul K s v).symm
  have hK (s : k) (v : K) : s • v = algebraMap k K s * v := Algebra.smul_def s v
  simp only [hV, hK, map_sub, map_mul, map_pow]
  module

variable {L : ScalarLimit k ι}

private theorem tends_pi {f : ι → Fin n → V} {x : Fin n → V}
    (h : ∀ i, L.Tends (fun t ↦ f t i) (x i)) : L.Tends f x := by
  have ht := ScalarLimit.tends_sum (L := L) Finset.univ
    (v := fun i t ↦ (LinearMap.single k (fun _ : Fin n ↦ V) i) (f t i))
    (w := fun i ↦ (LinearMap.single k (fun _ : Fin n ↦ V) i) (x i))
    (fun i _ ↦ (h i).map (LinearMap.single k (fun _ : Fin n ↦ V) i))
  have he (z : Fin n → V) : (∑ i, (LinearMap.single k (fun _ : Fin n ↦ V) i) (z i)) = z := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  simp only [he] at ht
  exact ht

private theorem tends_pair {f g : ι → V} {x y : V} (hf : L.Tends f x) (hg : L.Tends g y) :
    L.Tends (fun t ↦ (f t, g t)) (x, y) := by
  simpa using (hf.map (LinearMap.inl k V V)).add (hg.map (LinearMap.inr k V V))

private theorem tends_neg {f : ι → V} {x : V} (h : L.Tends f x) : L.Tends (fun i ↦ -f i) (-x) := by
  simpa using h.map (-LinearMap.id : V →ₗ[k] V)

private theorem lim_sum {f : ι → Fin n → k} {x : Fin n → k}
    (h : ∀ i, L.lim (fun t ↦ f t i) (x i)) : L.lim (fun t ↦ ∑ i, f t i) (∑ i, x i) := by
  have hs (s : Finset (Fin n)) : L.lim (fun t ↦ ∑ i ∈ s, f t i) (∑ i ∈ s, x i) := by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact L.const _
    | @insert a s hsa ih => simp only [Finset.sum_insert hsa]; exact L.add (h a) ih
  exact hs _

private theorem lim_sub {u z : ι → k} {x y : k} (hu : L.lim u x) (hz : L.lim z y) :
    L.lim (fun t ↦ u t - z t) (x - y) := by
  simpa only [neg_one_mul, sub_eq_add_neg] using L.add hu (L.mul (L.const (-1)) hz)

private theorem lim_small {z : ι → k} (hz : L.lim z 1) (n : ℕ) :
    L.lim (fun t ↦ z t ^ n - 1) 0 := by
  have hp : L.lim (fun t ↦ z t ^ n) 1 := by
    induction n with
    | zero => simp only [pow_zero]; exact L.const _
    | succ n ih => simpa only [pow_succ, one_mul] using L.mul ih hz
  simpa only [sub_self] using lim_sub hp (L.const 1)

private def MatLim (L : ScalarLimit k ι) (M : ι → Matrix (Fin n) (Fin n) k)
    (A : Matrix (Fin n) (Fin n) k) : Prop := ∀ i j, L.lim (fun t ↦ M t i j) (A i j)

variable {S D : ι → Matrix (Fin n) (Fin n) k} {S₀ D₀ : Matrix (Fin n) (Fin n) k}

private theorem MatLim.mul (hs : MatLim L S S₀) (hd : MatLim L D D₀) :
    MatLim L (fun t ↦ S t * D t) (S₀ * D₀) := by
  intro i j
  simp only [Matrix.mul_apply]
  exact lim_sum (f := fun t m ↦ S t i m * D t m j) (fun m ↦ L.mul (hs i m) (hd m j))

private theorem MatLim.vec (hs : MatLim L S S₀) {v : ι → Fin n → k} {w : Fin n → k}
    (hv : L.Tends v w) (j : Fin n) : L.lim (fun t ↦ (S t).mulVec (v t) j) (S₀.mulVec w j) := by
  simp only [Matrix.mulVec, dotProduct]
  exact lim_sum (f := fun t i ↦ S t j i * v t i) (fun i ↦ L.mul (hs j i)
    (hv.map (LinearMap.proj i)).scalar)

private theorem MatLim.mix (hs : MatLim L S S₀) {v : ι → Fin n → V} {w : Fin n → V}
    (hv : ∀ i, L.Tends (fun t ↦ v t i) (w i)) (j : Fin n) :
    L.Tends (fun t ↦ mix (S t) (v t) j) (mix S₀ w j) := by
  exact ScalarLimit.tends_sum _ (v := fun i t ↦ S t j i • v t i)
    (w := fun i ↦ S₀ j i • w i) (fun i _ ↦ .smul (hs j i) (hv i))

private theorem MatLim.commLimit (hs : MatLim L S S₀) (hd : MatLim L D D₀)
    {v : ι → Fin n → k} {w : Fin n → k} (hv : L.Tends v w) (j : Fin n) :
    L.lim (fun t ↦ bracket (S t) (D t) (v t) j) (bracket S₀ D₀ w j) := by
  simp only [bracket, Matrix.mulVecLin_apply, Matrix.sub_mulVec, Pi.sub_apply]
  exact lim_sub ((hs.mul hd).vec hv j) ((hd.mul hs).vec hv j)

private theorem lim_shift {u : ι → k} (hu : L.lim u 1) :
    MatLim L (fun t ↦ shift (n := n) (u t)) (shift 1) := by
  intro i j
  simp only [shift, Matrix.of_apply]
  split_ifs <;> first | exact hu | exact L.const _

private theorem lim_twist {z : ι → k} (hz : L.lim z 1) (ζ : k) :
    MatLim L (fun t ↦ twistDiag (n := n) ζ (z t)) (twistDiag ζ 1) := by
  intro i j
  by_cases hij : i = j
  · subst j
    simp only [twistDiag, Matrix.diagonal_apply_eq]
    exact L.mul (L.const _) hz
  · simp only [twistDiag, Matrix.diagonal_apply_ne _ hij]
    exact L.const _

variable {b c d e : K} {u z : ι → k} {ζ : k}

private theorem tends_columns (hs : MatLim L S S₀) (hd : MatLim L D D₀)
    {a : ι → k} (ha : L.lim a 0) {v : ι → Fin n → k} {w : Fin n → k}
    (hv : L.Tends v w) (x : V) :
    L.Tends (fun t ↦ columns (S t) (D t) (a t) b c d e (v t) x) (special b w x) := by
  refine tends_pi (fun j ↦ ?_)
  have hj := (hv.map (LinearMap.proj j)).scalar
  have h1 := tends_neg (((ScalarLimit.Tends.const (L := L) (b • x)).smul hj).add
    (((ScalarLimit.Tends.const (L := L) (d • x)).smul (hd.vec hv j) |>.add
      ((ScalarLimit.Tends.const (L := L) (e • x)).smul ((hs.mul hd).vec hv j))).smul ha))
  have h2 := ((ScalarLimit.Tends.const (L := L) x).smul hj).add
    (((ScalarLimit.Tends.const (L := L) (c • x)).smul (hs.vec hv j)).smul ha)
  simp only [zero_smul, add_zero, LinearMap.proj_apply] at h1 h2
  rw [special_apply', smul_comm b (w j)]
  exact tends_pair h1 h2

private theorem tends_pencil (hu : L.lim u 1) (hz : L.lim z 1)
    {f : ι → Fin n → V × V} {x : Fin n → V × V} (hf : L.Tends f x) (j : Fin n) :
    L.Tends (fun t ↦ pencilMap ζ (u t) (z t) b c d e (f t) j) ((x j).1 + b • (x j).2) := by
  have hx (i : Fin n) := (hf.map (LinearMap.proj i)).map (LinearMap.fst k V V)
  have hy (i : Fin n) := (hf.map (LinearMap.proj i)).map (LinearMap.snd k V V)
  have hs := lim_shift (n := n) hu
  have hd := lim_twist (n := n) hz ζ
  have h1 := (hs.mix (v := fun t i ↦ (f t i).1) (w := fun i ↦ (x i).1) hx j).smulK c
  have h2 := (hd.mix (v := fun t i ↦ (f t i).2) (w := fun i ↦ (x i).2) hy j).smulK d
  have h3 := ((hs.mul hd).mix (v := fun t i ↦ (f t i).2) (w := fun i ↦ (x i).2) hy j).smulK e
  have h := ((hx j).add ((hy j).smulK b)).add (((h1.add h2).add h3).smul (lim_small hz n))
  rw [zero_smul, add_zero] at h
  exact h

omit [Algebra k K] [IsScalarTower k K V] in
private theorem pencil_add (x y : Fin n → V × V) (u z ζ : k) (b c d e : K) (j : Fin n) :
    pencilMap ζ u z b c d e (x + y) j = pencilMap ζ u z b c d e x j +
      pencilMap ζ u z b c d e y j := by
  simp only [pencilMap, Pi.add_apply, Prod.fst_add, Prod.snd_add, mix_add, smul_add]
  abel

private theorem columns_mem {P H : Submodule k V} (h : Pencil P H b c d e)
    (A B : Matrix (Fin n) (Fin n) k) (a : k) (w : Fin n → k) (x : P) :
    columns A B a b c d e w x.val ∈ ambient H n := by
  intro i _
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h.mul _ x.property
  exact ⟨H.neg_mem (H.add_mem (H.smul_mem _ h₁) (H.smul_mem _
      (H.add_mem (H.smul_mem _ h₃) (H.smul_mem _ h₄)))),
    H.add_mem (H.smul_mem _ (h.le x.property)) (H.smul_mem _ (H.smul_mem _ h₂))⟩

private theorem equation (hu : L.lim u 1) (hz : L.lim z 1)
    (v : ι → Fin n → k) (w : Fin n → k)
    (hv : L.Tends (fun i ↦ (z i ^ n - 1) ^ 2 • v i) w) (x : V)
    (f : ι → Fin n → V × V) (y : Fin n → V × V) (hf : L.Tends f y)
    (he : ∀ t, pencilMap ζ (u t) (z t) b c d e
      (f t + columns (shift (u t)) (twistDiag ζ (z t)) (z t ^ n - 1) b c d e (v t) x) = 0)
    (j : Fin n) : (y j).1 + b • (y j).2 =
      (bracket (shift 1) (twistDiag ζ 1) w j • (c * d) +
        bracket (shift 1) (shift 1 * twistDiag ζ 1) w j • (c * e)) • x := by
  let S := fun i ↦ shift (n := n) (u i)
  let D := fun i ↦ twistDiag (n := n) ζ (z i)
  let scaled := fun i ↦ (z i ^ n - 1) ^ 2 • v i
  have h1 (t) : pencilMap ζ (u t) (z t) b c d e (f t) j =
      (bracket (S t) (D t) (scaled t) j • (c * d) +
        bracket (S t) (S t * D t) (scaled t) j • (c * e)) • x := by
    have hh := congrFun (he t) j
    rw [pencil_add, Pi.zero_apply] at hh
    have hc : pencilMap ζ (u t) (z t) b c d e
        (columns (S t) (D t) (z t ^ n - 1) b c d e (v t) x) j =
        -((bracket (S t) (D t) (scaled t) j • (c * d) +
          bracket (S t) (S t * D t) (scaled t) j • (c * e)) • x) :=
      columns_bracket _ _ _ _ _ _ _ _ _ _
    rw [eq_neg_of_add_eq_zero_left hh, hc, neg_neg]
  have hs := lim_shift (n := n) hu
  have hd := lim_twist (n := n) hz ζ
  have h2 := ScalarLimit.Tends.smul (hs.commLimit hd hv j)
    (ScalarLimit.Tends.const (L := L) ((c * d) • x))
  have h3 := ScalarLimit.Tends.smul (hs.commLimit (hs.mul hd) hv j)
    (ScalarLimit.Tends.const (L := L) ((c * e) • x))
  have ht := tends_pencil (ζ := ζ) (b := b) (c := c) (d := d) (e := e) hu hz hf j
  simp_rw [h1, add_smul, smul_assoc] at ht ⊢
  exact ht.unique (h2.add h3)

-- Let `k` be algebraically closed, `V`, `P`, `H` finite-dimensional, `n > 1` and `ζ` a primitive
-- `n`-th root of unity. The cyclic pencil has no family of subspaces of fixed intermediate rank and
-- excessive dimension along a specialisation to `(1, 1)` with `zⁿ ≠ 1`.
theorem no_bad_pencil [IsAlgClosed k] [FiniteDimensional K V] {P H : Submodule k V}
    [FiniteDimensional k P] [FiniteDimensional k H] (h : Pencil P H b c d e)
    (hn : 1 < n) (hζ : IsPrimitiveRoot ζ n) (hu : L.lim u 1) (hz : L.lim z 1)
    (hne : ∀ i, z i ^ n - 1 ≠ 0) (W : ι → Submodule k (Fin n → V × V))
    (hw : ∀ i, W i ≤ ambient H n)
    (he : ∀ i, ∀ v ∈ W i, pencilMap ζ (u i) (z i) b c d e v = 0)
    {s m : ℕ} (hs : 0 < s) (hs' : s < n * finrank K V)
    (hr : ∀ i, Set.finrank K (SetLike.coe (W i)) = s) (hm : ∀ i, finrank k (W i) = m)
    (hbad : finrank k P * s ≤ finrank K V * m) : False := by
  have ha := lim_small hz n
  have hg : Degeneration L P H b c d e
      (bracket (shift 1) (twistDiag ζ 1)) (bracket (shift 1) (shift 1 * twistDiag ζ 1))
      (fun t ↦ (z t ^ n - 1) ^ 2) (fun t ↦ columns (shift (u t)) (twistDiag ζ (z t))
        (z t ^ n - 1) b c d e) W := by
    refine ⟨by simpa only [pow_two, zero_mul] using L.mul ha ha, fun t ↦ pow_ne_zero 2 (hne t),
      hw, fun t ↦ columns_mem h _ _ _, fun v w hv x ↦
        tends_columns (lim_shift hu) (lim_twist hz ζ) ha hv x.val, ?_, ?_⟩
    · rintro y ⟨f, hf, ht⟩ j
      have h1 := tends_pencil (ζ := ζ) (b := b) (c := c) (d := d) (e := e) hu hz ht j
      simp_rw [fun i ↦ he i _ (hf i), Pi.zero_apply] at h1
      exact h1.unique (.const _)
    · intro v w hv x f y hf hy
      exact equation hu hz v w hv x.val f y hf (fun t ↦ he t _ (hy t))
  obtain ⟨X, h0, h1, hX⟩ := hg.invariant h hs hs' hr hm hbad
  exact (bracket_irreducible hn hζ X hX).elim h0 h1

end MathlibExt.LinearAlgebra.SectionPencil.Internal
