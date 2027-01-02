/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.NonAveragingSetSizeQuarterExponent.IntegralLift

/-!
# Affine coordinates and restriction to a lower dimension

In coordinates relative to a frame, a change of scale by the absolute determinant preserves
absolute scaled minors. If a subset contains no frame, some frame column cannot be replaced by
any of its points. In that chart the subset lies in a coordinate hyperplane; deleting just this
coordinate lets us argue by induction without choosing a basis of a lattice.
-/

noncomputable section

open Finset Matrix

namespace NonAveraging

variable {d : ℕ} {A B : Finset ℕ} {x : ℕ → Fin d → ℝ} {s D : ℝ}
  {t : Fin (d + 1) → ℕ}

/-- The indexed points contain a nonsingular homogeneous frame. -/
@[expose] public def Spans (A : Finset ℕ) (x : ℕ → Fin d → ℝ) : Prop :=
  ∃ t, (∀ i, t i ∈ A) ∧ (frame x t).det ≠ 0

/-- The frame consists of the standard unit vectors followed by the origin. -/
@[expose] public def Standard (x : ℕ → Fin d → ℝ) (t : Fin (d + 1) → ℕ) : Prop :=
  ∀ i j, x (t i) j = if j.castSucc = i then 1 else 0

/-- The denominator `r` is positive, the points of `A` lie on its grid in the box `[-K,K]`
in each coordinate, and `B` contains a standard frame. -/
public structure Chart (A B : Finset ℕ) (x : ℕ → Fin d → ℝ) (r : ℕ) (K : ℝ) : Prop where
  positive : 0 < r
  grid : ∀ a ∈ A, ∀ i, ∃ z : ℤ, (r : ℝ) * x a i = z
  box : ∀ a ∈ A, ∀ i, |x a i| ≤ K
  standard : ∃ t, (∀ i, t i ∈ B) ∧ Standard x t

private def bary (x : ℕ → Fin d → ℝ) (t : Fin (d + 1) → ℕ) :
    (Fin (d + 1) → ℝ) →ₗ[ℝ] (Fin (d + 1) → ℝ) :=
  (frame x t).det⁻¹ • (frame x t).cramer

private def coords (x : ℕ → Fin d → ℝ) (t : Fin (d + 1) → ℕ) (a : ℕ) (i : Fin d) : ℝ :=
  bary x t (hom (x a)) i.castSucc

private lemma recover (ht : (frame x t).det ≠ 0) (a : ℕ) :
    frame x t *ᵥ bary x t (hom (x a)) = hom (x a) := by
  rw [bary, LinearMap.smul_apply, Matrix.mulVec_smul, Matrix.mulVec_cramer, inv_smul_smul₀ ht]

private lemma bary_sum (ht : (frame x t).det ≠ 0) (a : ℕ) :
    ∑ i, bary x t (hom (x a)) i = 1 := by
  have he := congrFun (recover ht a) (Fin.last d)
  simpa only [mulVec, dotProduct, frame, of_apply, hom, Fin.snoc_last, one_mul] using he

private lemma coord_standard (ht : (frame x t).det ≠ 0) : Standard (coords x t) t := by
  intro i j
  rw [coords, bary, LinearMap.smul_apply,
    Matrix.cramer_row_self (frame x t) (hom (x (t i))) i (fun _ ↦ rfl),
    Pi.smul_apply, Pi.single_apply, smul_eq_mul]
  split <;> simp [ht]

private lemma coord_replace (ht : (frame x t).det ≠ 0) (a : ℕ) (i : Fin d) :
    (frame x t).det * coords x t a i = (frame x (Function.update t i.castSucc a)).det := by
  rw [coords, bary, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ ht,
    Matrix.cramer_apply]
  congr 1
  ext j k
  by_cases hk : k = i.castSucc <;> simp [frame, Function.update_apply, hk]

private lemma coord_det (ht : (frame x t).det ≠ 0) (f : Fin (d + 1) → ℕ) :
    (frame x t).det * (frame (coords x t) f).det = (frame x f).det := by
  let U : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := of fun i j ↦ bary x t (hom (x (f j))) i
  have hU : frame x t * U = frame x f := by
    ext i j
    exact congrFun (recover ht (f j)) i
  have hF : frame (coords x t) f = U.updateRow (Fin.last d) (∑ k, (1 : ℝ) • U k) := by
    ext i j
    cases i using Fin.lastCases with
    | last =>
      simp only [frame, of_apply, hom, Fin.snoc_last, updateRow_apply, ite_true, one_smul]
      exact (bary_sum ht (f j)).symm.trans (Finset.sum_apply j univ
        (fun k l : Fin (d + 1) ↦ bary x t (hom (x (f l))) k)).symm
    | cast i =>
      rw [updateRow_apply, ite_eq_right i.castSucc_ne_last]
      exact Fin.snoc_castSucc (α := fun _ ↦ ℝ) 1 (coords x t (f j)) i
  rw [hF, Matrix.det_updateRow_sum U _ (fun _ ↦ 1), one_smul, ← Matrix.det_mul, hU]

private lemma coord_free (ht : (frame x t).det ≠ 0) (h : Free A x) : Free A (coords x t) := by
  intro a ha S hS hn hz
  let v (b : ℕ) := bary x t (hom (x b))
  let w := ∑ b ∈ S, (v b - v a)
  have hi (i : Fin d) : w i.castSucc = 0 := by
    simpa only [w, v, Finset.sum_apply, Pi.sub_apply, Pi.zero_apply, coords] using congrFun hz i
  have hw : ∑ i, w i = 0 := by
    simp only [w, Finset.sum_apply, Pi.sub_apply]
    rw [sum_comm]
    exact sum_eq_zero fun b _ ↦ by rw [sum_sub_distrib, show ∑ i, v b i = 1 from bary_sum ht b,
      show ∑ i, v a i = 1 from bary_sum ht a, sub_self]
  have hw' : w = 0 := by
    rw [Fin.sum_univ_castSucc, sum_eq_zero fun i _ ↦ hi i, zero_add] at hw
    funext i
    exact Fin.lastCases hw hi i
  have he := congrArg (frame x t *ᵥ ·) hw'
  simp only [w, Matrix.mulVec_sum, Matrix.mulVec_sub, v, recover ht, Matrix.mulVec_zero] at he
  apply h a ha S hS hn
  funext i
  simpa only [Finset.sum_apply, Pi.sub_apply, Pi.zero_apply, hom, Fin.snoc_castSucc] using
    congrFun he i.castSucc

private lemma coord_map (x : ℕ → Fin d → ℝ) (t : Fin (d + 1) → ℕ) :
    ∃ L : (Fin (d + 1) → ℝ) →+ (Fin (d + 1) → ℝ),
      ∀ a, L (hom (x a)) = hom (coords x t a) := by
  refine ⟨{ toFun := fun v ↦ Fin.snoc (fun i : Fin d ↦ bary x t v i.castSucc) (v (Fin.last d))
            map_zero' := ?_
            map_add' := ?_ }, ?_⟩
  · funext i
    cases i using Fin.lastCases <;> simp
  · intro v w
    funext i
    cases i using Fin.lastCases <;> simp
  · intro a
    change Fin.snoc (coords x t a) (hom (x a) (Fin.last d)) = hom (coords x t a)
    simp [hom]

private lemma scale_integer {u v w : ℝ} (he : u * v = w) (hz : ∃ z : ℤ, w = z) :
    ∃ z : ℤ, |u| * v = z := by
  obtain ⟨z, hz⟩ := hz
  rcases le_total 0 u with hu | hu
  · exact ⟨z, by rw [abs_of_nonneg hu, he, hz]⟩
  · exact ⟨-z, by rw [abs_of_nonpos hu, neg_mul, he, hz, Int.cast_neg]⟩

private lemma coord_regular (h : Regular A x s D) (ht : ∀ i, t i ∈ A)
    (hd : (frame x t).det ≠ 0) : Regular A (coords x t) |s * (frame x t).det| D := by
  refine ⟨coord_free hd h.free, abs_pos.mpr (mul_ne_zero h.pos.ne' hd), ⟨t, ht, ?_⟩, ?_, ?_⟩
  · exact right_ne_zero_of_mul (by rw [coord_det hd]; exact hd)
  · intro f hf
    exact scale_integer (by rw [mul_assoc, coord_det hd]) (h.integral f hf)
  · intro f hf
    rw [abs_mul, abs_abs, ← abs_mul, mul_assoc, coord_det hd]
    exact h.bound f hf

private lemma max_frame (h : Spans B x) (hs : 0 < s) :
    ∃ t, (∀ i, t i ∈ B) ∧ (frame x t).det ≠ 0 ∧
      ∀ f, (∀ i, f i ∈ B) → |s * (frame x f).det| ≤ |s * (frame x t).det| := by
  obtain ⟨t, ht, hd⟩ := h
  let F := Fintype.piFinset (fun _ : Fin (d + 1) ↦ B)
  have ht' : t ∈ F := Fintype.mem_piFinset.mpr ht
  obtain ⟨f, hf, hm⟩ := exists_max_image F (fun f ↦ |s * (frame x f).det|) ⟨t, ht'⟩
  refine ⟨f, Fintype.mem_piFinset.mp hf, ?_, fun g hg ↦ hm g (Fintype.mem_piFinset.mpr hg)⟩
  have : 0 < |s * (frame x f).det| := (abs_pos.mpr (mul_ne_zero hs.ne' hd)).trans_le (hm t ht')
  exact right_ne_zero_of_mul (abs_pos.mp this)

private lemma normalize_at (h : Regular A x s D) (hB : B ⊆ A) (ht : ∀ i, t i ∈ B)
    (hd : (frame x t).det ≠ 0) (hmax : ∀ f, (∀ i, f i ∈ A) →
      |s * (frame x f).det| ≤ 2 * |s * (frame x t).det|) :
    ∃ (y : ℕ → Fin d → ℝ) (r : ℕ) (L : (Fin (d + 1) → ℝ) →+ (Fin (d + 1) → ℝ)),
      Regular A y r D ∧ (r : ℝ) ≤ D ∧ Chart A B y r 2 ∧ ∀ a, L (hom (x a)) = hom (y a) := by
  have ht' : ∀ i, t i ∈ A := fun i ↦ hB (ht i)
  obtain ⟨z, hz⟩ := h.integral t ht'
  have he : (z.natAbs : ℝ) = |s * (frame x t).det| := by
    rw [hz, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  obtain ⟨L, hL⟩ := coord_map x t
  have hr := coord_regular h ht' hd
  have hmem (a : ℕ) (ha : a ∈ A) (i : Fin d) (j : Fin (d + 1)) :
      Function.update t i.castSucc a j ∈ A := by
    rw [Function.update_apply]
    split <;> first | exact ha | exact ht' j
  refine ⟨coords x t, z.natAbs, L, by rw [he]; exact hr, he.trans_le (h.bound t ht'),
    ⟨?_, ?_, ?_, t, ht, coord_standard hd⟩, hL⟩
  · exact_mod_cast (hr.pos.trans_eq he.symm)
  · intro a ha i
    rw [he]
    exact scale_integer (by rw [mul_assoc, coord_replace hd]) (h.integral _ (hmem a ha i))
  · intro a ha i
    apply le_of_mul_le_mul_left _ hr.pos
    rw [← abs_mul, mul_assoc, coord_replace hd, mul_comm _ (2 : ℝ)]
    exact hmax _ (hmem a ha i)

/-- For a regular configuration indexed by `A` with bound `D`, there are regular coordinates
on `A` at a positive integral scale at most `D`, with the same bound, a standard frame, and
all points in the box of radius two on the grid given by that scale. -/
public theorem initial_chart (h : Regular A x s D) :
    ∃ (y : ℕ → Fin d → ℝ) (r : ℕ), Regular A y r D ∧ (r : ℝ) ≤ D ∧ Chart A A y r 2 := by
  obtain ⟨t, ht, hd, hm⟩ := max_frame h.full h.pos
  obtain ⟨y, r, _, hy, hr, hc, -⟩ := normalize_at h (Subset.refl A) ht hd
    fun f hf ↦ (hm f hf).trans (by linarith [abs_nonneg (s * (frame x t).det)])
  exact ⟨y, r, hy, hr, hc⟩

/-- A spanning subset of a regular configuration is either regular at half the bound or
contains a standard frame after a homogeneous additive change of coordinates. In the second
case the entire configuration is regular at a positive integral scale at most `D`, in a grid
of that denominator inside the box of radius two. -/
public theorem normalize (h : Regular A x s D) (hB : B ⊆ A) (hf : Spans B x) :
    Regular B x s (D / 2) ∨
    ∃ (y : ℕ → Fin d → ℝ) (r : ℕ) (L : (Fin (d + 1) → ℝ) →+ (Fin (d + 1) → ℝ)),
      Regular A y r D ∧ (r : ℝ) ≤ D ∧ Chart A B y r 2 ∧ ∀ a, L (hom (x a)) = hom (y a) := by
  obtain ⟨t, ht, hd, hm⟩ := max_frame hf h.pos
  by_cases hc : |s * (frame x t).det| ≤ D / 2
  · exact .inl ⟨fun a ha S hS ↦ h.free a (hB ha) S (hS.trans (erase_subset_erase _ hB)),
      h.pos, hf, fun f h' ↦ h.integral f fun i ↦ hB (h' i), fun f h' ↦ (hm f h').trans hc⟩
  exact .inr (normalize_at h hB ht hd fun f hf' ↦ (h.bound f hf').trans (by linarith))

private lemma permute_abs (x : ℕ → Fin d → ℝ) (t : Fin (d + 1) → ℕ)
    (e : Equiv.Perm (Fin (d + 1))) : |(frame x (t ∘ e)).det| = |(frame x t).det| := by
  exact Matrix.abs_det_submatrix_equiv_equiv (Equiv.refl _) e (frame x t)

private lemma stuck_column (h : Spans A x) (hB : B ⊆ A) (hf : ¬Spans B x) :
    ∃ t, (∀ i, t i ∈ A) ∧ (frame x t).det ≠ 0 ∧
      ∀ b ∈ B, (frame x (Function.update t 0 b)).det = 0 := by
  by_contra! hn
  have aux (S : Finset (Fin (d + 1))) : ∃ t, (∀ i, t i ∈ A) ∧ (frame x t).det ≠ 0 ∧
      ∀ i ∈ S, t i ∈ B := by
    induction S using Finset.induction_on with
    | empty =>
      obtain ⟨t, ht, hd⟩ := h
      exact ⟨t, ht, hd, by simp⟩
    | @insert i S hi ih =>
      obtain ⟨t, ht, hd, hs⟩ := ih
      let e := Equiv.swap (0 : Fin (d + 1)) i
      have he : (frame x (t ∘ e)).det ≠ 0 := by
        rw [← abs_ne_zero, permute_abs]
        exact abs_ne_zero.mpr hd
      obtain ⟨b, hb, hb'⟩ := hn (t ∘ e) (fun _ ↦ ht _) he
      refine ⟨Function.update t i b, ?_, ?_, ?_⟩
      · intro j
        rw [Function.update_apply]
        split <;> first | exact hB hb | exact ht j
      · have heq : Function.update (t ∘ e) 0 b = Function.update t i b ∘ e := by
          funext j
          have hj : e j = i ↔ j = 0 := by
            rw [← e.injective.eq_iff (a := j) (b := 0)]
            simp [e]
          simp [Function.update_apply, hj]
        rw [heq, ← abs_ne_zero, permute_abs, abs_ne_zero] at hb'
        exact hb'
      · intro j hj
        rcases mem_insert.mp hj with rfl | hj
        · simpa using hb
        · simpa [Function.update_of_ne (show j ≠ i by rintro rfl; contradiction)] using hs j hj
  obtain ⟨t, -, hd, hs⟩ := aux univ
  exact hf ⟨t, fun i ↦ hs i (mem_univ _), hd⟩

private lemma tail_det {y : ℕ → Fin (d + 1) → ℝ} {a : ℕ} (ha : y a 0 = 1)
    (f : Fin (d + 1) → ℕ) (hf : ∀ i, y (f i) 0 = 0) :
    (frame y (Fin.cons a f)).det = (frame (fun b i ↦ y b i.succ) f).det := by
  have he (b : ℕ) : hom (y b) = Fin.cons (y b 0) (hom (fun i : Fin d ↦ y b i.succ)) := by
    rw [hom, hom, Fin.cons_snoc_eq_snoc_cons]
    exact congrArg (fun u : Fin (d + 1) → ℝ ↦ (Fin.snoc u (1 : ℝ) : Fin (d + 2) → ℝ))
      (Fin.cons_self_tail (y b)).symm
  have hr (i : Fin (d + 2)) : frame y (Fin.cons a f) 0 i =
      y ((Fin.cons a f : Fin (d + 2) → ℕ) i) 0 := by
    simp only [frame, of_apply, he, Fin.cons_zero]
  have hm : (frame y (Fin.cons a f)).submatrix Fin.succ Fin.succ =
      frame (fun b (i : Fin d) ↦ y b i.succ) f := by
    ext i j
    simp only [frame, submatrix_apply, of_apply, Fin.cons_succ, he]
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  simp only [hr, Fin.cons_succ, Fin.cons_zero, hf, ha, Fin.succAbove_zero, hm, Fin.val_zero,
    pow_zero, mul_zero, zero_mul, one_mul, sum_const_zero, add_zero]

private lemma restrict_zero {y : ℕ → Fin (d + 1) → ℝ} {f : Fin (d + 2) → ℕ}
    (h : Regular A y s D) (ht : ∀ i, f i ∈ A) (hd : (frame y f).det ≠ 0)
    (hf : Standard y f) :
    Regular (A.filter fun a ↦ y a 0 = 0) (fun b (i : Fin d) ↦ y b i.succ) s D := by
  let C := A.filter fun a ↦ y a 0 = 0
  have h0 : y (f 0) 0 = 1 := by rw [hf]; simp
  have hu (i : Fin (d + 1)) : y (f i.succ) 0 = 0 := by
    rw [hf, Fin.castSucc_zero, ite_eq_right (Fin.succ_ne_zero i).symm]
  have hm (t : Fin (d + 1) → ℕ) (ht' : ∀ i, t i ∈ C) :
      ∀ i, (Fin.cons (f 0) t : Fin (d + 2) → ℕ) i ∈ A := by
    intro i
    cases i using Fin.cases with
    | zero => simpa using ht 0
    | succ j => simpa using (mem_filter.mp (ht' j)).1
  refine ⟨?_, h.pos, ⟨fun i ↦ f i.succ, fun i ↦ mem_filter.mpr ⟨ht _, hu i⟩, ?_⟩, ?_, ?_⟩
  · intro a ha S hS hn he
    apply h.free a (mem_filter.mp ha).1 S (hS.trans (erase_subset_erase _ (filter_subset _ _))) hn
    funext i
    cases i using Fin.cases with
    | zero =>
      rw [Finset.sum_apply, Pi.zero_apply]
      exact sum_eq_zero fun b hb ↦ by
        rw [Pi.sub_apply, (mem_filter.mp (mem_erase.mp (hS hb)).2).2,
          (mem_filter.mp ha).2, sub_self]
    | succ j => simpa only [Finset.sum_apply, Pi.sub_apply, Pi.zero_apply] using congrFun he j
  · rw [← tail_det h0 _ hu]
    exact (by simpa only [Fin.cons_self_tail] using hd :
      (frame y (Fin.cons (f 0) (Fin.tail f))).det ≠ 0)
  · intro t ht'
    rw [← tail_det h0 t (fun i ↦ (mem_filter.mp (ht' i)).2)]
    exact h.integral _ (hm t ht')
  · intro t ht'
    rw [← tail_det h0 t (fun i ↦ (mem_filter.mp (ht' i)).2)]
    exact h.bound _ (hm t ht')

/-- A subset with at least two indices in a regular configuration either spans or admits
regular coordinates in a strictly smaller positive dimension, at the same determinant bound. -/
public theorem restrict_rank (h : Regular A x s D) (hB : B ⊆ A) (hn : 1 < B.card) :
    Spans B x ∨ ∃ (e : ℕ) (y : ℕ → Fin e → ℝ) (r : ℝ), 1 ≤ e ∧ e < d ∧ Regular B y r D := by
  induction d generalizing A s with
  | zero =>
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hn
    exact (h.free a (hB ha) {b} (singleton_subset_iff.mpr (mem_erase.mpr ⟨hab.symm, hB hb⟩))
      (singleton_nonempty _) (Subsingleton.elim _ _)).elim
  | succ d ih =>
    by_cases hf : Spans B x
    · exact .inl hf
    obtain ⟨f, ht, hd, hz⟩ := stuck_column h.full hB hf
    have hy := coord_regular h ht hd
    have hd' : (frame (coords x f) f).det ≠ 0 :=
      right_ne_zero_of_mul (by rw [coord_det hd]; exact hd)
    have hr := restrict_zero hy ht hd' (coord_standard hd)
    have hB' : B ⊆ A.filter fun a ↦ coords x f a 0 = 0 := by
      intro b hb
      refine mem_filter.mpr ⟨hB hb, ?_⟩
      exact (mul_eq_zero.mp ((coord_replace hd b 0).trans (hz b hb))).resolve_left hd
    rcases ih hr hB' with hfull | ⟨e, y, r, he, he', hreg⟩
    · have hpos : 1 ≤ d := by
        by_contra! hh
        obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hn
        apply hr.free a (hB' ha) {b} (singleton_subset_iff.mpr
          (mem_erase.mpr ⟨hab.symm, hB' hb⟩)) (singleton_nonempty _)
        funext i
        have := i.isLt
        omega
      exact .inr ⟨d, _, _, hpos, Nat.lt_succ_self d, fun a ha S hS ↦ hr.free a (hB' ha) S
        (hS.trans (erase_subset_erase _ hB')), hr.pos, hfull,
        fun t ht ↦ hr.integral t fun i ↦ hB' (ht i), fun t ht ↦ hr.bound t fun i ↦ hB' (ht i)⟩
    · exact .inr ⟨e, y, r, he, by omega, hreg⟩

end NonAveraging
