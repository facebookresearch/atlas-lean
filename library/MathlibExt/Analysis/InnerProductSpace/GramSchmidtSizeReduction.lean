/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Mathlib.Analysis.InnerProductSpace.PiL2
import MathlibExt.LinearAlgebra.Matrix.QR

/-!
# Gram–Schmidt vectors under size reduction and adjacent swaps

How the Gram–Schmidt vectors of a family change under the two operations of lattice basis
reduction, and their relation to norms and determinants.

## Main results

* `eq_gramSchmidt_of_sub_mem_span`: the Gram–Schmidt vector of `f` at `n` is the only `x`
  orthogonal to the earlier vectors with `x - f n` in their span.
* `gramSchmidt_eq_of_sub_mem_span`: adding combinations of earlier vectors to each vector leaves
  the Gram–Schmidt vectors unchanged.
* `gramSchmidt_swap_of_lt`, `gramSchmidt_swap_of_succ_lt`, `gramSchmidt_swap_castSucc`: swapping
  two adjacent vectors changes the Gram–Schmidt vectors at those two positions only.
* `norm_sq_eq_sum_gramSchmidt`: Parseval's identity for the Gram–Schmidt vectors of a basis.
* `norm_sq_le_sum_of_sizeReduced`: the norm bound for a size-reduced vector.
* `prod_norm_gramSchmidt_eq_abs_det`: the product of the Gram–Schmidt norms of a basis of `ℝᴺ` is
  the absolute value of its determinant.
-/

public section

namespace InnerProductSpace

open Submodule

local notation "⟪" x ", " y "⟫" => inner ℝ x y

section General

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} [LinearOrder ι] [LocallyFiniteOrderBot ι]

private theorem inner_eq_zero_of_mem_span {x : E} {s : Set E} (h : ∀ y ∈ s, ⟪x, y⟫ = 0) {y : E}
    (hy : y ∈ span ℝ s) : ⟪x, y⟫ = 0 :=
  isOrtho_iff_inner_eq.1 (isOrtho_span.2 (by simpa using h)) x (mem_span_singleton_self x) y hy

private theorem gramSchmidt_sub_mem_span (f : ι → E) (n : ι) :
    gramSchmidt ℝ f n - f n ∈ span ℝ (f '' Set.Iio n) := by
  have h := sub_eq_iff_eq_add'.mpr (gramSchmidt_def'' ℝ f n)
  have hmem : f n - gramSchmidt ℝ f n ∈ span ℝ (gramSchmidt ℝ f '' Set.Iio n) := by
    rw [h]
    exact sum_mem fun i hi => smul_mem _ _ (subset_span ⟨i, by simpa using hi, rfl⟩)
  rw [← span_gramSchmidt_Iio ℝ f n, ← neg_sub]
  exact neg_mem hmem

/-- **Characterization of a Gram–Schmidt vector.** Let $f$ be a family of vectors of a real inner
product space, indexed by a linear order in which every element has finitely many smaller ones, and
let $n$ be an index. If $x - f_n$ lies in the span of the $f_i$, $i < n$, and
$\langle x, f_i \rangle = 0$ for every $i < n$, then $x$ is the Gram–Schmidt vector of $f$ at
$n$. -/
theorem eq_gramSchmidt_of_sub_mem_span {f : ι → E} {n : ι} {x : E}
    (h1 : x - f n ∈ span ℝ (f '' Set.Iio n)) (h2 : ∀ i < n, ⟪x, f i⟫ = 0) :
    x = gramSchmidt ℝ f n := by
  have hd : x - gramSchmidt ℝ f n ∈ span ℝ (f '' Set.Iio n) := by
    have := sub_mem h1 (gramSchmidt_sub_mem_span f n)
    rwa [sub_sub_sub_cancel_right] at this
  have hperp : ∀ y ∈ f '' Set.Iio n, ⟪x - gramSchmidt ℝ f n, y⟫ = 0 := by
    rintro _ ⟨i, hi, rfl⟩
    rw [inner_sub_left, h2 i hi, gramSchmidt_inv_triangular ℝ f hi, sub_zero]
  have h0 := inner_eq_zero_of_mem_span hperp hd
  exact sub_eq_zero.mp (inner_self_eq_zero.mp h0)

/-- **Adding earlier vectors does not change the Gram–Schmidt vectors.** Let $f$ and $g$ be families
of vectors of a real inner product space, indexed by a linear order in which every element has
finitely many smaller ones. If $g_k - f_k$ lies in the span of the $f_i$, $i < k$, for every index
$k$, then $f$ and $g$ have the same Gram–Schmidt vectors. -/
theorem gramSchmidt_eq_of_sub_mem_span {f g : ι → E}
    (h : ∀ k, g k - f k ∈ span ℝ (f '' Set.Iio k)) : gramSchmidt ℝ g = gramSchmidt ℝ f := by
  funext n
  refine eq_gramSchmidt_of_sub_mem_span ?_ ?_
  · have h1 : gramSchmidt ℝ g n - g n ∈ span ℝ (f '' Set.Iio n) := by
      refine span_le.mpr ?_ (gramSchmidt_sub_mem_span g n)
      rintro _ ⟨i, hi, rfl⟩
      have hfi : f i ∈ span ℝ (f '' Set.Iio n) := subset_span ⟨i, hi, rfl⟩
      have hgi : g i - f i ∈ span ℝ (f '' Set.Iio n) :=
        span_mono (Set.image_mono (Set.Iio_subset_Iio (le_of_lt hi))) (h i)
      have := add_mem hgi hfi
      rwa [sub_add_cancel] at this
    have := add_mem h1 (h n)
    rwa [sub_add_sub_cancel] at this
  · intro i
    refine WellFoundedLT.induction (motive := fun i => i < n → ⟪gramSchmidt ℝ g n, f i⟫ = 0) i ?_
    intro i ih hi
    have hg : ⟪gramSchmidt ℝ g n, g i⟫ = 0 := gramSchmidt_inv_triangular ℝ g hi
    have hs : ⟪gramSchmidt ℝ g n, g i - f i⟫ = 0 := by
      refine inner_eq_zero_of_mem_span ?_ (h i)
      rintro _ ⟨j, hj, rfl⟩
      exact ih j hj (lt_trans hj hi)
    rw [inner_sub_right, hg, zero_sub, neg_eq_zero] at hs
    exact hs

/-- **Equal earlier sets give equal Gram–Schmidt vectors.** Let $f$ and $g$ be families of vectors
of a real inner product space, indexed by a linear order in which every element has finitely many
smaller ones, and let $l$ be an index. If $g_l = f_l$ and the sets $\{g_i : i < l\}$ and
$\{f_i : i < l\}$ are equal, then $f$ and $g$ have the same Gram–Schmidt vector at $l$. -/
theorem gramSchmidt_eq_of_image_eq {f g : ι → E} {l : ι} (hl : g l = f l)
    (hs : g '' Set.Iio l = f '' Set.Iio l) : gramSchmidt ℝ g l = gramSchmidt ℝ f l := by
  refine eq_gramSchmidt_of_sub_mem_span ?_ ?_
  · rw [← hl, ← hs]
    exact gramSchmidt_sub_mem_span g l
  · intro i hi
    have hmem : f i ∈ g '' Set.Iio l := hs ▸ ⟨i, hi, rfl⟩
    obtain ⟨i', hi', he⟩ := hmem
    rw [← he]
    exact gramSchmidt_inv_triangular ℝ g hi'

end General

section Fin

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Gram–Schmidt vectors of a prefix.** Let $b_0, \dots, b_{N-1}$ be vectors of a real inner
product space and $k \le N$. For every $j < k$, the Gram–Schmidt vector at $j$ of the family
$b_0, \dots, b_{k-1}$ equals that of the family $b_0, \dots, b_{N-1}$. -/
theorem gramSchmidt_castLE {N k : ℕ} (hk : k ≤ N) (b : Fin N → E) (j : Fin k) :
    gramSchmidt ℝ (fun i : Fin k => b (Fin.castLE hk i)) j = gramSchmidt ℝ b (Fin.castLE hk j) := by
  symm
  refine eq_gramSchmidt_of_sub_mem_span ?_ ?_
  · have hset : (fun i : Fin k => b (Fin.castLE hk i)) '' Set.Iio j =
        b '' Set.Iio (Fin.castLE hk j) := by
      ext y
      simp only [Set.mem_image, Set.mem_Iio]
      constructor
      · rintro ⟨i, hi, rfl⟩
        refine ⟨Fin.castLE hk i, ?_, rfl⟩
        change (Fin.castLE hk i).val < (Fin.castLE hk j).val
        simp only [Fin.val_castLE]
        exact hi
      · rintro ⟨l, hl, rfl⟩
        have hl' : l.val < j.val := by
          have : l.val < (Fin.castLE hk j).val := hl
          simpa only [Fin.val_castLE] using this
        refine ⟨⟨l.val, by omega⟩, hl', ?_⟩
        congr 1
    rw [hset]
    exact gramSchmidt_sub_mem_span b (Fin.castLE hk j)
  · intro i hi
    refine gramSchmidt_inv_triangular ℝ b ?_
    change (Fin.castLE hk i).val < (Fin.castLE hk j).val
    simp only [Fin.val_castLE]
    exact hi

variable {n : ℕ}

private theorem swap_apply_of_lt_castSucc (j : Fin n) {l : Fin (n + 1)} (hl : l < j.castSucc) :
    Equiv.swap j.castSucc j.succ l = l := by
  have h1 : l ≠ j.castSucc := ne_of_lt hl
  have h2 : l ≠ j.succ := by
    intro h
    rw [h] at hl
    exact absurd hl (not_lt.mpr (le_of_lt (Fin.castSucc_lt_succ)))
  exact Equiv.swap_apply_of_ne_of_ne h1 h2

private theorem swap_apply_of_succ_lt (j : Fin n) {l : Fin (n + 1)} (hl : j.succ < l) :
    Equiv.swap j.castSucc j.succ l = l := by
  have h1 : l ≠ j.castSucc := by
    intro h
    rw [h] at hl
    exact absurd hl (not_lt.mpr (le_of_lt (Fin.castSucc_lt_succ)))
  have h2 : l ≠ j.succ := ne_of_gt hl
  exact Equiv.swap_apply_of_ne_of_ne h1 h2

/-- **An adjacent swap keeps the earlier Gram–Schmidt vectors.** Let $b_0, \dots, b_n$ be vectors of
a real inner product space and $j < n$. For every $l < j$, swapping $b_j$ and $b_{j+1}$ does not
change the Gram–Schmidt vector of the family at $l$. -/
theorem gramSchmidt_swap_of_lt (b : Fin (n + 1) → E) (j : Fin n) {l : Fin (n + 1)}
    (hl : l < j.castSucc) :
    gramSchmidt ℝ (b ∘ Equiv.swap j.castSucc j.succ) l = gramSchmidt ℝ b l := by
  refine gramSchmidt_eq_of_image_eq ?_ ?_
  · simp [swap_apply_of_lt_castSucc j hl]
  · ext y
    simp only [Set.mem_image, Set.mem_Iio, Function.comp_apply]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨i, hi, by rw [swap_apply_of_lt_castSucc j (lt_trans hi hl)]⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨i, hi, by rw [swap_apply_of_lt_castSucc j (lt_trans hi hl)]⟩

/-- **An adjacent swap keeps the later Gram–Schmidt vectors.** Let $b_0, \dots, b_n$ be vectors of a
real inner product space and $j < n$. For every $l$ with $j + 1 < l \le n$, swapping $b_j$ and
$b_{j+1}$ does not change the Gram–Schmidt vector of the family at $l$. -/
theorem gramSchmidt_swap_of_succ_lt (b : Fin (n + 1) → E) (j : Fin n) {l : Fin (n + 1)}
    (hl : j.succ < l) :
    gramSchmidt ℝ (b ∘ Equiv.swap j.castSucc j.succ) l = gramSchmidt ℝ b l := by
  have hcl : j.castSucc < l := lt_trans Fin.castSucc_lt_succ hl
  refine gramSchmidt_eq_of_image_eq ?_ ?_
  · simp [swap_apply_of_succ_lt j hl]
  · ext y
    simp only [Set.mem_image, Set.mem_Iio, Function.comp_apply]
    have hmaps : ∀ i : Fin (n + 1), i < l → Equiv.swap j.castSucc j.succ i < l := by
      intro i hi
      by_cases h1 : i = j.castSucc
      · rw [h1, Equiv.swap_apply_left]
        exact hl
      · by_cases h2 : i = j.succ
        · rw [h2, Equiv.swap_apply_right]
          exact hcl
        · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
          exact hi
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨_, hmaps i hi, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      refine ⟨Equiv.swap j.castSucc j.succ i, hmaps i hi, ?_⟩
      rw [Equiv.swap_apply_self]

private theorem Iio_succ_eq_insert (j : Fin n) :
    Finset.Iio j.succ = insert j.castSucc (Finset.Iio j.castSucc) := by
  ext i
  simp only [Finset.mem_Iio, Finset.mem_insert, Fin.lt_def, Fin.ext_iff,
    Fin.val_succ, Fin.val_castSucc]
  omega

/-- **The first Gram–Schmidt vector after an adjacent swap.** Let $b_0, \dots, b_n$ be vectors of a
real inner product space with Gram–Schmidt vectors $v_0, \dots, v_n$, and let $j < n$. After
swapping $b_j$ and $b_{j+1}$, the Gram–Schmidt vector of the family at $j$ is $v_{j+1} + \mu v_j$
with $\mu = \langle v_j, b_{j+1} \rangle / \|v_j\|^2$, where $\mu = 0$ if $v_j = 0$. -/
theorem gramSchmidt_swap_castSucc (b : Fin (n + 1) → E) (j : Fin n) :
    gramSchmidt ℝ (b ∘ Equiv.swap j.castSucc j.succ) j.castSucc =
      gramSchmidt ℝ b j.succ + (⟪gramSchmidt ℝ b j.castSucc, b j.succ⟫ /
        ‖gramSchmidt ℝ b j.castSucc‖ ^ 2) • gramSchmidt ℝ b j.castSucc := by
  symm
  refine eq_gramSchmidt_of_sub_mem_span ?_ ?_
  · have hb : (b ∘ Equiv.swap j.castSucc j.succ) j.castSucc = b j.succ := by simp
    have hset : (b ∘ Equiv.swap j.castSucc j.succ) '' Set.Iio j.castSucc =
        b '' Set.Iio j.castSucc := by
      ext y
      simp only [Set.mem_image, Set.mem_Iio, Function.comp_apply]
      constructor
      · rintro ⟨i, hi, rfl⟩
        exact ⟨i, hi, by rw [swap_apply_of_lt_castSucc j hi]⟩
      · rintro ⟨i, hi, rfl⟩
        exact ⟨i, hi, by rw [swap_apply_of_lt_castSucc j hi]⟩
    rw [hb, hset, ← span_gramSchmidt_Iio ℝ b j.castSucc]
    have h := gramSchmidt_def'' ℝ b j.succ
    rw [Iio_succ_eq_insert j, Finset.sum_insert (by simp)] at h
    simp only [RCLike.ofReal_real_eq_id, id_eq] at h
    have e : gramSchmidt ℝ b j.succ + (⟪gramSchmidt ℝ b j.castSucc, b j.succ⟫ /
        ‖gramSchmidt ℝ b j.castSucc‖ ^ 2) • gramSchmidt ℝ b j.castSucc - b j.succ =
        -∑ i ∈ Finset.Iio j.castSucc, (⟪gramSchmidt ℝ b i, b j.succ⟫ /
          ‖gramSchmidt ℝ b i‖ ^ 2) • gramSchmidt ℝ b i := by
      have h2 := congrArg (fun y => gramSchmidt ℝ b j.succ + (⟪gramSchmidt ℝ b j.castSucc,
        b j.succ⟫ / ‖gramSchmidt ℝ b j.castSucc‖ ^ 2) • gramSchmidt ℝ b j.castSucc - y) h
      rw [h2]
      abel
    rw [e]
    exact neg_mem (sum_mem fun i hi => smul_mem _ _ (subset_span ⟨i, by simpa using hi, rfl⟩))
  · intro i hi
    have hb : (b ∘ Equiv.swap j.castSucc j.succ) i = b i := by
      simp [swap_apply_of_lt_castSucc j hi]
    rw [hb, inner_add_left, real_inner_smul_left,
      gramSchmidt_inv_triangular ℝ b (lt_trans hi Fin.castSucc_lt_succ),
      gramSchmidt_inv_triangular ℝ b hi, mul_zero, add_zero]

/-- **The first Gram–Schmidt norm after an adjacent swap.** Let $b_0, \dots, b_n$ be vectors of a
real inner product space with Gram–Schmidt vectors $v_0, \dots, v_n$, and let $j < n$. After
swapping $b_j$ and $b_{j+1}$, the squared norm of the Gram–Schmidt vector of the family at $j$ is
$\|v_{j+1}\|^2 + \langle v_j, b_{j+1} \rangle^2 / \|v_j\|^2$, where the quotient is $0$ if
$v_j = 0$. -/
theorem norm_sq_gramSchmidt_swap_castSucc (b : Fin (n + 1) → E) (j : Fin n) :
    ‖gramSchmidt ℝ (b ∘ Equiv.swap j.castSucc j.succ) j.castSucc‖ ^ 2 =
      ‖gramSchmidt ℝ b j.succ‖ ^ 2 + ⟪gramSchmidt ℝ b j.castSucc, b j.succ⟫ ^ 2 /
        ‖gramSchmidt ℝ b j.castSucc‖ ^ 2 := by
  rw [gramSchmidt_swap_castSucc]
  set v := gramSchmidt ℝ b j.castSucc
  set w := gramSchmidt ℝ b j.succ
  have horth : ⟪w, v⟫ = 0 := gramSchmidt_orthogonal ℝ b (ne_of_gt Fin.castSucc_lt_succ)
  rw [norm_add_sq_real, real_inner_smul_right, horth, mul_zero, mul_zero, add_zero, norm_smul,
    mul_pow, Real.norm_eq_abs, sq_abs]
  by_cases hv : ‖v‖ = 0
  · rw [hv]
    simp
  · field_simp

/-! ### Norms and determinants -/

/-- **Gram–Schmidt vectors are no longer than the vectors.** For vectors $b_0, \dots, b_{N-1}$ of a
real inner product space with Gram–Schmidt vectors $v_0, \dots, v_{N-1}$, $\|v_l\| \le \|b_l\|$ for
every $l < N$. -/
theorem norm_gramSchmidt_le_norm {N : ℕ} (b : Fin N → E) (l : Fin N) :
    ‖gramSchmidt ℝ b l‖ ≤ ‖b l‖ := by
  by_cases h : gramSchmidt ℝ b l = 0
  · rw [h, norm_zero]
    exact norm_nonneg _
  · have h2 := real_inner_le_norm (gramSchmidt ℝ b l) (b l)
    rw [MathlibExt.LinearAlgebra.Matrix.QR.inner_gramSchmidt_eq_norm_sq b l, sq] at h2
    exact le_of_mul_le_mul_left h2 (norm_pos_iff.mpr h)

/-- **Parseval's identity for Gram–Schmidt vectors.** Let $E$ be a real inner product space of
finite dimension $N$ and $b_0, \dots, b_{N-1}$ linearly independent vectors of $E$ with Gram–Schmidt
vectors $v_0, \dots, v_{N-1}$. For every $x \in E$,
$\|x\|^2 = \sum_{j < N} \langle v_j, x \rangle^2 / \|v_j\|^2$. -/
theorem norm_sq_eq_sum_gramSchmidt [FiniteDimensional ℝ E] {N : ℕ} (b : Fin N → E)
    (hb : LinearIndependent ℝ b) (hdim : Module.finrank ℝ E = N) (x : E) :
    ‖x‖ ^ 2 = ∑ j, ⟪gramSchmidt ℝ b j, x⟫ ^ 2 / ‖gramSchmidt ℝ b j‖ ^ 2 := by
  let e := gramSchmidtOrthonormalBasis (𝕜 := ℝ) (by simpa using hdim) b
  rw [← e.sum_sq_inner_right x]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hne : gramSchmidt ℝ b j ≠ 0 := gramSchmidt_ne_zero j hb
  have hnormed : gramSchmidtNormed ℝ b j ≠ 0 := by
    intro h
    have := gramSchmidtNormed_unit_length (𝕜 := ℝ) j hb
    rw [h, norm_zero] at this
    exact zero_ne_one this
  have hn : ‖gramSchmidt ℝ b j‖ ≠ 0 := norm_ne_zero_iff.mpr hne
  rw [gramSchmidtOrthonormalBasis_apply _ hnormed, gramSchmidtNormed, real_inner_smul_left]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  field_simp

end Fin

section Euclid

variable {N : ℕ}

/-- **The product of the Gram–Schmidt norms is the volume.** For linearly independent vectors
$b_0, \dots, b_{N-1}$ of $\mathbb{R}^N$, the product of the norms of their $N$ Gram–Schmidt vectors
is the absolute value of the determinant of the $N \times N$ matrix with columns
$b_0, \dots, b_{N-1}$. -/
theorem prod_norm_gramSchmidt_eq_abs_det (b : Fin N → EuclideanSpace ℝ (Fin N))
    (hb : LinearIndependent ℝ b) :
    ∏ l, ‖gramSchmidt ℝ b l‖ = |(Matrix.of fun i j => b j i).det| := by
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) = Fintype.card (Fin N) := by simp
  let e := gramSchmidtOrthonormalBasis hdim b
  let s := EuclideanSpace.basisFun (Fin N) ℝ
  have h1 : s.toBasis.det b = s.toBasis.det e.toBasis * e.toBasis.det b := by
    rw [Module.Basis.det_apply, Module.Basis.det_apply, Module.Basis.det_apply, ← Matrix.det_mul,
      Module.Basis.toMatrix_mul_toMatrix]
  have h2 : |s.toBasis.det e.toBasis| = 1 := by
    rw [OrthonormalBasis.coe_toBasis]
    rcases OrthonormalBasis.det_to_matrix_orthonormalBasis_real s e with h | h
    · rw [h, abs_one]
    · rw [h, abs_neg, abs_one]
  have h3 : e.toBasis.det b = ∏ l, ⟪e l, b l⟫ := gramSchmidtOrthonormalBasis_det hdim b
  have h4 : ∀ l, ⟪e l, b l⟫ = ‖gramSchmidt ℝ b l‖ := by
    intro l
    have hne : gramSchmidt ℝ b l ≠ 0 := gramSchmidt_ne_zero l hb
    have hnn : gramSchmidtNormed ℝ b l ≠ 0 := by
      intro h0
      have := gramSchmidtNormed_unit_length (𝕜 := ℝ) l hb
      rw [h0, norm_zero] at this
      exact zero_ne_one this
    have hpos : 0 < ‖gramSchmidt ℝ b l‖ := norm_pos_iff.mpr hne
    rw [gramSchmidtOrthonormalBasis_apply hdim hnn, gramSchmidtNormed, real_inner_smul_left,
      MathlibExt.LinearAlgebra.Matrix.QR.inner_gramSchmidt_eq_norm_sq]
    simp only [RCLike.ofReal_real_eq_id, id_eq]
    field_simp
  have h5 : s.toBasis.det b = (Matrix.of fun i j => b j i).det := by
    rw [Module.Basis.det_apply]
    congr 1
  rw [← h5, h1, abs_mul, h2, one_mul, h3, Finset.abs_prod]
  refine Finset.prod_congr rfl fun l _ => ?_
  rw [h4, abs_norm]

/-- **Norm of a size-reduced vector.** Let $b_0, \dots, b_{N-1}$ be linearly independent vectors of
$\mathbb{R}^N$ with Gram–Schmidt vectors $v_0, \dots, v_{N-1}$, and let $k < N$. If
$|\langle v_j, b_k \rangle| \le \|v_j\|^2 / 2$ for every $j < k$, then
$\|b_k\|^2 \le \sum_{j < N} \|v_j\|^2$. -/
theorem norm_sq_le_sum_of_sizeReduced (b : Fin N → EuclideanSpace ℝ (Fin N))
    (hb : LinearIndependent ℝ b) (k : Fin N)
    (hsr : ∀ j < k, |⟪gramSchmidt ℝ b j, b k⟫| ≤ ‖gramSchmidt ℝ b j‖ ^ 2 / 2) :
    ‖b k‖ ^ 2 ≤ ∑ j, ‖gramSchmidt ℝ b j‖ ^ 2 := by
  rw [norm_sq_eq_sum_gramSchmidt b hb (by simp) (b k)]
  refine Finset.sum_le_sum fun j _ => ?_
  have hpos : 0 < ‖gramSchmidt ℝ b j‖ ^ 2 := by
    have := gramSchmidt_ne_zero j hb
    positivity
  have hle : |⟪gramSchmidt ℝ b j, b k⟫| ≤ ‖gramSchmidt ℝ b j‖ ^ 2 := by
    rcases lt_trichotomy j k with h | h | h
    · exact (hsr j h).trans (by linarith)
    · rw [h, MathlibExt.LinearAlgebra.Matrix.QR.inner_gramSchmidt_eq_norm_sq, abs_of_nonneg
        (by positivity)]
    · rw [gramSchmidt_inv_triangular ℝ b h, abs_zero]
      exact le_of_lt hpos
  rw [div_le_iff₀ hpos, ← sq_abs]
  have := pow_le_pow_left₀ (abs_nonneg _) hle 2
  nlinarith

end Euclid

end InnerProductSpace
