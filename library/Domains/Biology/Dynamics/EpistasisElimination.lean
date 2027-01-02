/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.EpistasisPropagation

/-!
# Quasi-steady elimination in first-order reaction networks

Eliminating a set of internal metabolites at quasi-steady state: the elimination identities, the
locality of a module's effective rate, detailed balance and nonnegativity of the reduced rates,
elimination in two steps, and replacing a module by a single reaction.
-/

@[expose] public section

namespace WantedExt.Biology.EpistasisPropagationWanted

open Finset Matrix

/-- Quasi-steady concentrations for the internal set `I` given the concentrations `s`: outside `I`
they are `s`; on `I` they are `-(internalMatrix k I)⁻¹` applied to the inflows
`u ↦ ∑ j ∉ I, k j u * s j`, so that the internal rates of change vanish. Here `internalMatrix k I`
is `generator k` restricted to `I × I`, and the definition is meant for it nonsingular. -/
noncomputable def quasiSteady {V : Type*} [Fintype V] [DecidableEq V]
    (k : V → V → ℝ) (I : Finset V) (s : V → ℝ) : V → ℝ :=
  fun i => if h : i ∈ I then
    -(∑ u : I, (internalMatrix k I)⁻¹ ⟨i, h⟩ u * ∑ j ∈ Iᶜ, k j u * s j)
  else s i

/-- In the network reduced by `I`, assign the rate `z` to `a → b` and the rate `z * w a / w b` to
`b → a`, for distinct ports `a`, `b`, and keep the other reduced rates. For positive `z` and
positive weights the new pair is balanced with respect to `w`. Its equilibrium ratio is the old one
if the old reduced rates are positive and balanced with respect to the same weights. Without that
the ratio can change: for `I = ∅`, old rates `2` and `1`, weights `1, 1` and `z = 1` the new rates
are `1` and `1`. -/
noncomputable def replaceModule {V : Type*} [Fintype V] [DecidableEq V]
    (k : V → V → ℝ) (w : V → ℝ) (I : Finset V) (a b : V) (z : ℝ) : V → V → ℝ :=
  fun i j => if i = a ∧ j = b then z else
    if i = b ∧ j = a then z * w a / w b else reducedRate k I i j

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- An injective square real matrix has nonzero determinant. -/
private lemma det_ne_zero_of_mulVec_injective {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (h : ∀ x : n → ℝ, A *ᵥ x = 0 → x = 0) : A.det ≠ 0 := by
  have hinj : Function.Injective (Matrix.mulVecLin A) :=
    (injective_iff_map_eq_zero _).mpr fun x hx => h x (by simpa using hx)
  have hsurj := LinearMap.injective_iff_surjective.mp hinj
  choose B hB using fun c : n => hsurj (Pi.single c 1)
  have hAB : A * (Matrix.of fun i c => B c i) = 1 := by
    ext i c
    have := congrFun (hB c) i
    simp only [Matrix.mulVecLin_apply, mulVec, dotProduct] at this
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.of_apply]
    rw [this]
    simp [Pi.single_apply]
  exact (Matrix.isUnit_det_of_right_inverse hAB).ne_zero

/-- A vector killed by a matrix with nonzero determinant is zero. -/
private lemma eq_zero_of_mulVec_eq_zero {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.det ≠ 0) {x : n → ℝ} (hx : A *ᵥ x = 0) : x = 0 := by
  have hU : IsUnit A.det := isUnit_iff_ne_zero.mpr hA
  rw [← Matrix.one_mulVec x, ← Matrix.nonsing_inv_mul A hU, ← Matrix.mulVec_mulVec, hx,
    Matrix.mulVec_zero]

/-- With zero self-rates, the generator is `k j i` minus the total outflow on the diagonal. -/
private lemma generator_apply_eq (k : V → V → ℝ) (hdiag : ∀ i, k i i = 0) (i j : V) :
    generator k i j = k j i - if i = j then ∑ l, k i l else 0 := by
  unfold generator
  split_ifs with h
  · subst h; simp [hdiag]
  · simp

private lemma internalMatrix_apply_of_ne (k : V → V → ℝ) (K : Finset V) {u v : K} (h : u ≠ v) :
    internalMatrix k K u v = k v u := by
  have h' : (u : V) ≠ v := fun e => h (Subtype.ext e)
  simp [internalMatrix, generator, h']

/-- With zero self-rates, the sum of the column of `v` in the internal matrix is minus the outflow
from `v` to the complement of `K`. -/
private lemma sum_internalMatrix_col (k : V → V → ℝ) (hdiag : ∀ i, k i i = 0) (K : Finset V)
    (v : K) : ∑ u : K, internalMatrix k K u v = -∑ l ∈ Kᶜ, k v l := by
  simp only [internalMatrix, submatrix_apply, generator_apply_eq k hdiag, Finset.sum_sub_distrib]
  rw [Finset.sum_coe_sort K (fun u => k v u)]
  have : ∑ u : K, (if (u : V) = v then ∑ l, k u l else 0) = ∑ l, k v l := by
    simp
  rw [this, ← Finset.sum_add_sum_compl K (fun l => k v l)]
  ring

/-- With zero self-rates and a nonsingular internal block, the row of outflows from `K` times its
inverse is the constant row `-1`. -/
private lemma sum_outflow_mul_inv (k : V → V → ℝ) (hdiag : ∀ i, k i i = 0) (K : Finset V)
    (hK : (internalMatrix k K).det ≠ 0) (v : K) :
    ∑ u : K, (∑ l ∈ Kᶜ, k u l) * (internalMatrix k K)⁻¹ u v = -1 := by
  have hM : internalMatrix k K * (internalMatrix k K)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hK)
  have h1 : ∀ u : K, ∑ l ∈ Kᶜ, k u l = -∑ w : K, internalMatrix k K w u := fun u => by
    rw [sum_internalMatrix_col k hdiag K u, neg_neg]
  simp_rw [h1, neg_mul, Finset.sum_neg_distrib, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [← Matrix.mul_apply, hM, Matrix.one_apply]
  simp

/-- A row of `generator k *ᵥ Y` inside `K`, split into its internal and external parts. -/
private lemma generator_mulVec_of_mem (k : V → V → ℝ) (K : Finset V) (Y : V → ℝ) (u : K) :
    (generator k *ᵥ Y) u =
      ∑ v : K, internalMatrix k K u v * Y v + ∑ j ∈ Kᶜ, k j u * Y j := by
  simp only [mulVec, dotProduct]
  rw [← Finset.sum_add_sum_compl K (fun j => generator k u j * Y j)]
  congr 1
  · rw [← Finset.sum_coe_sort K]; rfl
  · refine Finset.sum_congr rfl fun j hj => ?_
    have : (u : V) ≠ j := fun h => (Finset.mem_compl.mp hj) (h ▸ u.2)
    simp [generator, this]

omit [DecidableEq V] in
/-- For a vector vanishing outside `K`, a row of `A *ᵥ Y` inside `K` only sees `K`. -/
private lemma mulVec_eq_submatrix_mulVec (A : Matrix V V ℝ) (K : Finset V) (Y : V → ℝ)
    (hY : ∀ j ∉ K, Y j = 0) (i : K) :
    (A *ᵥ Y) i = (A.submatrix Subtype.val Subtype.val *ᵥ fun u : K => Y u) i := by
  simp only [mulVec, dotProduct, submatrix_apply]
  rw [Finset.sum_coe_sort K (fun j => A i j * Y j)]
  refine (Finset.sum_subset (Finset.subset_univ K) fun j _ hj => ?_).symm
  simp [hY j hj]

private lemma quasiSteady_of_mem (k : V → V → ℝ) (K : Finset V) (s : V → ℝ) (u : K) :
    quasiSteady k K s u =
      -((internalMatrix k K)⁻¹ *ᵥ fun v : K => ∑ j ∈ Kᶜ, k j v * s j) u := by
  simp [quasiSteady, mulVec, dotProduct]

private lemma quasiSteady_of_not_mem (k : V → V → ℝ) (K : Finset V) (s : V → ℝ) {i : V}
    (hi : i ∉ K) : quasiSteady k K s i = s i := by
  simp [quasiSteady, hi]

private lemma quasiSteady_congr (k : V → V → ℝ) (K : Finset V) {s s' : V → ℝ}
    (h : ∀ j ∉ K, s j = s' j) : quasiSteady k K s = quasiSteady k K s' := by
  funext i
  unfold quasiSteady
  split_ifs with hi
  · congr 1
    refine Finset.sum_congr rfl fun u _ => ?_
    congr 1
    exact Finset.sum_congr rfl fun j hj => by rw [h j (Finset.mem_compl.mp hj)]
  · exact h i hi

private lemma reducedRate_of_not_mem (k : V → V → ℝ) (K : Finset V) {i j : V} (hi : i ∉ K)
    (hj : j ∉ K) (hij : i ≠ j) :
    reducedRate k K i j =
      k i j - ∑ u : K, ∑ v : K, k u j * (internalMatrix k K)⁻¹ u v * k i v := by
  simp [reducedRate, hi, hj, hij]

/-- With zero self-rates and a nonsingular internal block, the total outflow of the reduced rates
from a vertex outside `K`. -/
private lemma sum_reducedRate (k : V → V → ℝ) (hdiag : ∀ i, k i i = 0) (K : Finset V)
    (hK : (internalMatrix k K).det ≠ 0) {i : V} (hi : i ∉ K) :
    ∑ l, reducedRate k K i l =
      ∑ l, k i l + ∑ u : K, ∑ v : K, k u i * (internalMatrix k K)⁻¹ u v * k i v := by
  have hpt : ∀ l, reducedRate k K i l =
      (if l ∈ K then 0 else
        k i l - ∑ u : K, ∑ v : K, k u l * (internalMatrix k K)⁻¹ u v * k i v) -
      (if l = i then
        k i i - ∑ u : K, ∑ v : K, k u i * (internalMatrix k K)⁻¹ u v * k i v else 0) := by
    intro l
    by_cases hl : l ∈ K
    · have : l ≠ i := fun h => hi (h ▸ hl)
      simp [reducedRate, hl, this]
    · by_cases hli : l = i
      · subst hli; simp [reducedRate, hl]
      · simp [reducedRate, hi, hl, hli, Ne.symm hli]
  simp_rw [hpt]
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ite_true]
  rw [← Finset.sum_add_sum_compl K, Finset.sum_eq_zero (fun l hl => by simp [hl]), zero_add,
    Finset.sum_congr rfl (fun l hl => ite_eq_right (Finset.mem_compl.mp hl)),
    Finset.sum_sub_distrib]
  have hD : ∑ l ∈ Kᶜ, ∑ u : K, ∑ v : K, k u l * (internalMatrix k K)⁻¹ u v * k i v =
      -∑ v : K, k i v := by
    rw [Finset.sum_comm]
    have : ∀ u : K, ∑ l ∈ Kᶜ, ∑ v : K, k u l * (internalMatrix k K)⁻¹ u v * k i v =
        ∑ v : K, (∑ l ∈ Kᶜ, k u l) * (internalMatrix k K)⁻¹ u v * k i v := by
      intro u
      rw [Finset.sum_comm]
      simp_rw [Finset.sum_mul]
    simp_rw [this]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, sum_outflow_mul_inv k hdiag K hK]
    simp
  rw [hD, Finset.sum_coe_sort K (fun v => k i v), hdiag i,
    ← Finset.sum_add_sum_compl K (fun l => k i l)]
  ring

/-- If the internal block is nonsingular, a vector with zero internal derivative on `K` is its own
quasi-steady state. -/
private lemma quasiSteady_eq_self (k : V → V → ℝ) (K : Finset V)
    (hK : (internalMatrix k K).det ≠ 0) (Y : V → ℝ)
    (hY : ∀ i ∈ K, (generator k *ᵥ Y) i = 0) : quasiSteady k K Y = Y := by
  have hU : IsUnit (internalMatrix k K).det := isUnit_iff_ne_zero.mpr hK
  have h1 : internalMatrix k K *ᵥ (fun u : K => Y u) =
      -(fun u : K => ∑ j ∈ Kᶜ, k j u * Y j) := by
    funext u
    have := hY u u.2
    rw [generator_mulVec_of_mem k K Y u] at this
    simp only [mulVec, dotProduct, Pi.neg_apply]
    linarith
  have h2 : (fun u : K => Y u) =
      -((internalMatrix k K)⁻¹ *ᵥ fun u : K => ∑ j ∈ Kᶜ, k j u * Y j) := by
    rw [← Matrix.mulVec_neg, ← h1, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hU,
      Matrix.one_mulVec]
  funext i
  by_cases hi : i ∈ K
  · obtain ⟨u, rfl⟩ : ∃ u : K, (u : V) = i := ⟨⟨i, hi⟩, rfl⟩
    rw [quasiSteady_of_mem]
    exact (congrFun h2 u).symm
  · exact quasiSteady_of_not_mem k K Y hi

theorem quasiSteady_spec (k : V → V → ℝ) (hdiag : ∀ i, k i i = 0) (K : Finset V)
    (hK : (internalMatrix k K).det ≠ 0) (s : V → ℝ) :
    (∀ i ∈ K, (generator k).mulVec (quasiSteady k K s) i = 0) ∧
    (∀ i ∉ K, (generator k).mulVec (quasiSteady k K s) i =
      (generator (reducedRate k K)).mulVec s i) := by
  have hU : IsUnit (internalMatrix k K).det := isUnit_iff_ne_zero.mpr hK
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · obtain ⟨u, rfl⟩ : ∃ u : K, (u : V) = i := ⟨⟨i, hi⟩, rfl⟩
    rw [generator_mulVec_of_mem k K _ u]
    have hout : ∑ j ∈ Kᶜ, k j u * quasiSteady k K s j = ∑ j ∈ Kᶜ, k j u * s j :=
      Finset.sum_congr rfl fun j hj => by
        rw [quasiSteady_of_not_mem k K s (Finset.mem_compl.mp hj)]
    have hMN : ∑ v : K, internalMatrix k K u v *
        ((internalMatrix k K)⁻¹ *ᵥ fun v : K => ∑ j ∈ Kᶜ, k j v * s j) v =
        ∑ j ∈ Kᶜ, k j u * s j := by
      have := congrFun (Matrix.mulVec_mulVec (fun v : K => ∑ j ∈ Kᶜ, k j v * s j)
        (internalMatrix k K) (internalMatrix k K)⁻¹) u
      rw [Matrix.mul_nonsing_inv _ hU, Matrix.one_mulVec] at this
      exact this
    simp_rw [quasiSteady_of_mem]
    rw [hout]
    simp only [mul_neg, Finset.sum_neg_distrib, hMN]
    ring
  · have hL : (generator k *ᵥ quasiSteady k K s) i =
        ∑ j ∈ K, generator k i j * quasiSteady k K s j + ∑ j ∈ Kᶜ, generator k i j * s j := by
      simp only [mulVec, dotProduct]
      rw [← Finset.sum_add_sum_compl K (fun j => generator k i j * quasiSteady k K s j)]
      congr 1
      exact Finset.sum_congr rfl fun j hj => by
        rw [quasiSteady_of_not_mem k K s (Finset.mem_compl.mp hj)]
    have hK1 : ∑ j ∈ K, generator k i j * quasiSteady k K s j =
        -∑ j ∈ Kᶜ, (∑ u : K, ∑ v : K, k u i * (internalMatrix k K)⁻¹ u v * k j v) * s j := by
      rw [← Finset.sum_coe_sort K (fun j => generator k i j * quasiSteady k K s j)]
      have hrow : ∀ u : K, generator k i u * quasiSteady k K s u =
          -∑ v : K, ∑ j ∈ Kᶜ, k u i * (internalMatrix k K)⁻¹ u v * k j v * s j := by
        intro u
        have hiu : i ≠ u := fun h => hi (h ▸ u.2)
        rw [quasiSteady_of_mem]
        simp only [generator, hiu, ite_false, mulVec, dotProduct, Finset.mul_sum, mul_neg]
        refine congrArg _ (Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun j _ => ?_)
        ring
      simp_rw [hrow, Finset.sum_neg_distrib, Finset.sum_mul]
      congr 1
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_comm]
    have hR : (generator (reducedRate k K) *ᵥ s) i =
        ∑ j ∈ Kᶜ, generator (reducedRate k K) i j * s j := by
      simp only [mulVec, dotProduct]
      rw [← Finset.sum_add_sum_compl K, Finset.sum_eq_zero (fun j hj => ?_), zero_add]
      have hij : i ≠ j := fun h => hi (h ▸ hj)
      simp [generator, hij, reducedRate, hj]
    have hcoef : ∀ j ∈ Kᶜ, generator (reducedRate k K) i j =
        generator k i j - ∑ u : K, ∑ v : K, k u i * (internalMatrix k K)⁻¹ u v * k j v := by
      intro j hj
      have hj' := Finset.mem_compl.mp hj
      by_cases hij : i = j
      · subst hij
        simp only [generator, ite_true]
        rw [sum_reducedRate k hdiag K hK hi]
        ring
      · simp only [generator, hij, ite_false]
        exact reducedRate_of_not_mem k K hj' hi (Ne.symm hij)
    have hsum : ∑ j ∈ Kᶜ, generator (reducedRate k K) i j * s j = ∑ j ∈ Kᶜ,
        (generator k i j - ∑ u : K, ∑ v : K, k u i * (internalMatrix k K)⁻¹ u v * k j v) * s j :=
      Finset.sum_congr rfl fun j hj => by rw [hcoef j hj]
    rw [hL, hK1, hR, hsum]
    simp only [sub_mul, Finset.sum_sub_distrib]
    ring

theorem reducedRate_eq_of_agree (k k' : V → V → ℝ) (I : Finset V) (a b : V)
    (hμ : IsTwoPortModule k I a b) (hμ' : IsTwoPortModule k' I a b)
    (h : ∀ i ∈ insert a (insert b I), ∀ j ∈ insert a (insert b I), k' i j = k i j) :
    reducedRate k' I a b = reducedRate k I a b := by
  obtain ⟨hab, haI, hbI, h4⟩ := hμ
  obtain ⟨-, -, -, h4'⟩ := hμ'
  have ha : a ∈ insert a (insert b I) := Finset.mem_insert_self _ _
  have hb : b ∈ insert a (insert b I) := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hI : ∀ u : I, (u : V) ∈ insert a (insert b I) := fun u =>
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem u.2)
  have hM : internalMatrix k' I = internalMatrix k I := by
    ext u v
    simp only [internalMatrix, submatrix_apply, generator]
    split_ifs with huv
    · congr 1
      refine Finset.sum_congr rfl fun l _ => ?_
      by_cases hl : l ∈ insert a (insert b I)
      · exact h u (hI u) l hl
      · simp only [Finset.mem_insert, not_or] at hl
        obtain ⟨hla, hlb, hlI⟩ := hl
        rw [(h4' u u.2 l hlI hla hlb).1, (h4 u u.2 l hlI hla hlb).1]
    · exact h v (hI v) u (hI u)
  rw [reducedRate_of_not_mem k' I haI hbI hab, reducedRate_of_not_mem k I haI hbI hab, hM,
    h a ha b hb]
  congr 1
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  rw [h u (hI u) b hb, h a ha v (hI v)]

/-- Under detailed balance, `(internalMatrix k K)⁻¹ * diagonal w` is symmetric. -/
private lemma inv_internalMatrix_mul_weight (k : V → V → ℝ) (w : V → ℝ) (K : Finset V)
    (hbalance : ∀ i j, k i j * w i = k j i * w j) (hK : (internalMatrix k K).det ≠ 0)
    (u v : K) :
    (internalMatrix k K)⁻¹ u v * w v = w u * (internalMatrix k K)⁻¹ v u := by
  have hU : IsUnit (internalMatrix k K).det := isUnit_iff_ne_zero.mpr hK
  have hMW : Matrix.diagonal (fun c : K => w c) * (internalMatrix k K)ᵀ =
      internalMatrix k K * Matrix.diagonal (fun c : K => w c) := by
    ext a b
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.transpose_apply]
    by_cases hab : a = b
    · subst hab; ring
    · rw [internalMatrix_apply_of_ne k K hab, internalMatrix_apply_of_ne k K (Ne.symm hab)]
      linarith [hbalance a b]
  have h1 : (internalMatrix k K)ᵀ * (internalMatrix k K)⁻¹ᵀ = 1 := by
    rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul _ hU, Matrix.transpose_one]
  have hNW : (internalMatrix k K)⁻¹ * Matrix.diagonal (fun c : K => w c) =
      Matrix.diagonal (fun c : K => w c) * (internalMatrix k K)⁻¹ᵀ := by
    calc (internalMatrix k K)⁻¹ * Matrix.diagonal (fun c : K => w c)
        = (internalMatrix k K)⁻¹ * Matrix.diagonal (fun c : K => w c) *
            ((internalMatrix k K)ᵀ * (internalMatrix k K)⁻¹ᵀ) := by rw [h1, Matrix.mul_one]
      _ = (internalMatrix k K)⁻¹ * (Matrix.diagonal (fun c : K => w c) *
            (internalMatrix k K)ᵀ) * (internalMatrix k K)⁻¹ᵀ := by
          simp only [Matrix.mul_assoc]
      _ = (internalMatrix k K)⁻¹ * (internalMatrix k K * Matrix.diagonal (fun c : K => w c)) *
            (internalMatrix k K)⁻¹ᵀ := by rw [hMW]
      _ = (internalMatrix k K)⁻¹ * internalMatrix k K * Matrix.diagonal (fun c : K => w c) *
            (internalMatrix k K)⁻¹ᵀ := by simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun c : K => w c) * (internalMatrix k K)⁻¹ᵀ := by
          rw [Matrix.nonsing_inv_mul _ hU, Matrix.one_mul]
  have := congrFun (congrFun hNW u) v
  simpa [Matrix.mul_diagonal, Matrix.diagonal_mul] using this

theorem reducedRate_balance (k : V → V → ℝ) (w : V → ℝ) (K : Finset V)
    (hbalance : ∀ i j, k i j * w i = k j i * w j)
    (hK : (internalMatrix k K).det ≠ 0) (i j : V) :
    reducedRate k K i j * w i = reducedRate k K j i * w j := by
  by_cases h : i ∈ K ∨ j ∈ K ∨ i = j
  · have h' : j ∈ K ∨ i ∈ K ∨ j = i := by
      rcases h with h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr h.symm)
    simp [reducedRate, h, h']
  · simp only [not_or] at h
    obtain ⟨hi, hj, hij⟩ := h
    rw [reducedRate_of_not_mem k K hi hj hij, reducedRate_of_not_mem k K hj hi (Ne.symm hij),
      sub_mul, sub_mul, hbalance i j]
    congr 1
    simp only [Finset.sum_mul]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    have h1 := hbalance i b
    have h2 := inv_internalMatrix_mul_weight k w K hbalance hK a b
    have h3 := hbalance a j
    set N := (internalMatrix k K)⁻¹
    calc k a j * N a b * k i b * w i = k a j * N a b * (k i b * w i) := by ring
      _ = k a j * k b i * (N a b * w b) := by rw [h1]; ring
      _ = (k a j * w a) * N b a * k b i := by rw [h2]; ring
      _ = k b i * N b a * k j a * w j := by rw [h3]; ring

/-- Minimum principle: assume nonnegative rates, zero self-rates, positive equilibrium weights,
detailed balance and a nonsingular internal matrix. A row vector `y` satisfying
`y ᵥ* internalMatrix k K ≤ 0` is then nonnegative. -/
private lemma nonneg_of_vecMul_nonpos (k : V → V → ℝ) (w : V → ℝ) (K : Finset V)
    (hk : ∀ i j, 0 ≤ k i j) (hdiag : ∀ i, k i i = 0) (hw : ∀ i, 0 < w i)
    (hbalance : ∀ i j, k i j * w i = k j i * w j) (hK : (internalMatrix k K).det ≠ 0)
    (y : K → ℝ) (hy : ∀ c, (y ᵥ* internalMatrix k K) c ≤ 0) (c : K) : 0 ≤ y c := by
  by_contra hneg'
  have hneg : y c < 0 := not_le.mp hneg'
  have : Nonempty K := ⟨c⟩
  obtain ⟨m, hm⟩ := Finite.exists_min y
  have hm0 : y m < 0 := lt_of_le_of_lt (hm c) hneg
  have hmin : ∀ a : K, y a = y m →
      (∑ l ∈ Kᶜ, k a l = 0) ∧ ∀ b : K, y b ≠ y m → k a b = 0 := by
    intro a ha
    have hdecomp : (y ᵥ* internalMatrix k K) a =
        ∑ b, (y b - y a) * internalMatrix k K b a + y a * ∑ b, internalMatrix k K b a := by
      simp only [vecMul, dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun b _ => by ring
    rw [sum_internalMatrix_col k hdiag K a] at hdecomp
    have hterm : ∀ b, 0 ≤ (y b - y a) * internalMatrix k K b a := by
      intro b
      by_cases hb : b = a
      · simp [hb]
      · rw [internalMatrix_apply_of_ne k K hb]
        exact mul_nonneg (by linarith [hm b]) (hk _ _)
    have ho : 0 ≤ ∑ l ∈ Kᶜ, k a l := Finset.sum_nonneg fun l _ => hk _ _
    have hsum0 : 0 ≤ ∑ b, (y b - y a) * internalMatrix k K b a :=
      Finset.sum_nonneg fun b _ => hterm b
    have hya : y a < 0 := ha ▸ hm0
    have hlast : 0 ≤ y a * -∑ l ∈ Kᶜ, k a l := by nlinarith
    have hle := hy a
    rw [hdecomp] at hle
    have hS : ∑ b, (y b - y a) * internalMatrix k K b a = 0 := by linarith
    have hO : y a * -∑ l ∈ Kᶜ, k a l = 0 := by linarith
    refine ⟨?_, fun b hb => ?_⟩
    · rcases mul_eq_zero.mp hO with h | h
      · linarith
      · linarith
    · have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun b _ => hterm b).mp hS b
        (Finset.mem_univ _)
      have hba : b ≠ a := fun h => hb (h ▸ ha)
      rw [internalMatrix_apply_of_ne k K hba] at h0
      rcases mul_eq_zero.mp h0 with h | h
      · exact absurd (by linarith : y b = y m) hb
      · exact h
  have hz : (fun b : K => if y b = y m then (1 : ℝ) else 0) ᵥ* internalMatrix k K = 0 := by
    funext a
    simp only [vecMul, dotProduct, Pi.zero_apply]
    by_cases ha : y a = y m
    · have hterm : ∀ b : K, (if y b = y m then (1 : ℝ) else 0) * internalMatrix k K b a =
          internalMatrix k K b a := by
        intro b
        by_cases hb : y b = y m
        · simp [hb]
        · have hba : b ≠ a := fun h => hb (h ▸ ha)
          rw [internalMatrix_apply_of_ne k K hba, (hmin a ha).2 b hb]
          simp
      rw [Finset.sum_congr rfl fun b _ => hterm b, sum_internalMatrix_col k hdiag K a,
        (hmin a ha).1, neg_zero]
    · refine Finset.sum_eq_zero fun b _ => ?_
      by_cases hb : y b = y m
      · have hba : b ≠ a := fun h => ha (h ▸ hb)
        have hkba : k b a = 0 := (hmin b hb).2 a ha
        have hkab : k a b = 0 := by
          have := hbalance a b
          rw [hkba, zero_mul] at this
          exact (mul_eq_zero.mp this).resolve_right (hw a).ne'
        rw [internalMatrix_apply_of_ne k K hba, hkab, mul_zero]
      · simp [hb]
  have hz0 : (fun b : K => if y b = y m then (1 : ℝ) else 0) ≠ 0 := fun h => by
    have := congrFun h m
    simp at this
  have hU : IsUnit (internalMatrix k K).det := isUnit_iff_ne_zero.mpr hK
  apply hz0
  rw [← Matrix.vecMul_one (fun b : K => if y b = y m then (1 : ℝ) else 0),
    ← Matrix.mul_nonsing_inv _ hU, ← Matrix.vecMul_vecMul, hz, Matrix.zero_vecMul]

/-- For nonnegative rates with zero diagonal and detailed balance with positive weights,
a nonsingular internal matrix has entrywise nonpositive inverse. -/
private lemma inv_internalMatrix_nonpos (k : V → V → ℝ) (w : V → ℝ) (K : Finset V)
    (hk : ∀ i j, 0 ≤ k i j) (hdiag : ∀ i, k i i = 0) (hw : ∀ i, 0 < w i)
    (hbalance : ∀ i j, k i j * w i = k j i * w j) (hK : (internalMatrix k K).det ≠ 0)
    (u v : K) : (internalMatrix k K)⁻¹ u v ≤ 0 := by
  have hU : IsUnit (internalMatrix k K).det := isUnit_iff_ne_zero.mpr hK
  have hy : ∀ c, ((fun d : K => -(internalMatrix k K)⁻¹ u d) ᵥ* internalMatrix k K) c ≤ 0 := by
    intro c
    have : ((fun d : K => -(internalMatrix k K)⁻¹ u d) ᵥ* internalMatrix k K) c =
        -((internalMatrix k K)⁻¹ * internalMatrix k K) u c := by
      simp only [vecMul, dotProduct, Matrix.mul_apply, neg_mul, Finset.sum_neg_distrib]
    rw [this, Matrix.nonsing_inv_mul _ hU, Matrix.one_apply]
    split_ifs <;> norm_num
  have := nonneg_of_vecMul_nonpos k w K hk hdiag hw hbalance hK _ hy v
  linarith

theorem reducedRate_nonneg (k : V → V → ℝ) (w : V → ℝ) (K : Finset V)
    (hk : ∀ i j, 0 ≤ k i j) (hdiag : ∀ i, k i i = 0) (hw : ∀ i, 0 < w i)
    (hbalance : ∀ i j, k i j * w i = k j i * w j)
    (hK : (internalMatrix k K).det ≠ 0) (i j : V) : 0 ≤ reducedRate k K i j := by
  unfold reducedRate
  split_ifs with h
  · exact le_rfl
  · have : ∑ u : K, ∑ v : K, k u j * (internalMatrix k K)⁻¹ u v * k i v ≤ 0 :=
      Finset.sum_nonpos fun u _ => Finset.sum_nonpos fun v _ =>
        mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (hk _ _)
            (inv_internalMatrix_nonpos k w K hk hdiag hw hbalance hK u v)) (hk _ _)
    linarith [hk i j]

theorem det_internalMatrix_ne_zero_of_reduced (k : V → V → ℝ) (hdiag : ∀ i, k i i = 0)
    (I J : Finset V) (hIJ : I ⊆ J) (hI : (internalMatrix k I).det ≠ 0)
    (hJI : (internalMatrix (reducedRate k I) (J \ I)).det ≠ 0) :
    (internalMatrix k J).det ≠ 0 := by
  refine det_ne_zero_of_mulVec_injective _ fun x hx => ?_
  set X : V → ℝ := fun i => if h : i ∈ J then x ⟨i, h⟩ else 0
  have hXout : ∀ i ∉ J, X i = 0 := fun i hi => by simp [X, hi]
  have hXx : (fun u : J => X u) = x := by
    funext u
    simp [X, u.2]
  have hXJ : ∀ i ∈ J, (generator k *ᵥ X) i = 0 := by
    intro i hi
    obtain ⟨u, rfl⟩ : ∃ u : J, (u : V) = i := ⟨⟨i, hi⟩, rfl⟩
    rw [mulVec_eq_submatrix_mulVec (generator k) J X hXout u, hXx]
    exact congrFun hx u
  set s : V → ℝ := fun i => if i ∈ I then 0 else X i
  have hqs : quasiSteady k I s = X := by
    rw [quasiSteady_congr k I (s' := X) fun j hj => by simp [s, hj]]
    exact quasiSteady_eq_self k I hI X fun i hi => hXJ i (hIJ hi)
  have hsout : ∀ j ∉ J \ I, s j = 0 := by
    intro j hj
    by_cases hjI : j ∈ I
    · simp [s, hjI]
    · have hjJ : j ∉ J := fun h => hj (Finset.mem_sdiff.mpr ⟨h, hjI⟩)
      simp [s, hjI, hXout j hjJ]
  have hN : internalMatrix (reducedRate k I) (J \ I) *ᵥ (fun u : (J \ I : Finset V) => s u) =
      0 := by
    funext u
    obtain ⟨huJ, huI⟩ := Finset.mem_sdiff.mp u.2
    have := (quasiSteady_spec k hdiag I hI s).2 u huI
    rw [hqs, hXJ u huJ, mulVec_eq_submatrix_mulVec _ (J \ I) s hsout u] at this
    exact this.symm
  have hs0 : s = 0 := by
    funext j
    by_cases hj : j ∈ J \ I
    · obtain ⟨u, rfl⟩ : ∃ u : (J \ I : Finset V), (u : V) = j := ⟨⟨j, hj⟩, rfl⟩
      exact congrFun (eq_zero_of_mulVec_eq_zero hJI hN) u
    · exact hsout j hj
  have hX0 : X = 0 := by
    rw [← hqs, hs0]
    funext i
    simp [quasiSteady]
  rw [← hXx, hX0]
  rfl

theorem det_internalMatrix_reduced_ne_zero (k : V → V → ℝ) (hdiag : ∀ i, k i i = 0)
    (I J : Finset V) (hIJ : I ⊆ J) (hI : (internalMatrix k I).det ≠ 0)
    (hJ : (internalMatrix k J).det ≠ 0) :
    (internalMatrix (reducedRate k I) (J \ I)).det ≠ 0 := by
  refine det_ne_zero_of_mulVec_injective _ fun x hx => ?_
  set s : V → ℝ := fun i => if h : i ∈ J \ I then x ⟨i, h⟩ else 0
  have hsout : ∀ j ∉ J \ I, s j = 0 := fun j hj => by simp [s, -Finset.mem_sdiff, hj]
  have hsx : (fun u : (J \ I : Finset V) => s u) = x := by
    funext u
    simp [s, -Finset.mem_sdiff, u.2]
  have hXout : ∀ i ∉ J, quasiSteady k I s i = 0 := by
    intro i hi
    rw [quasiSteady_of_not_mem k I s fun h => hi (hIJ h)]
    exact hsout i fun h => hi (Finset.mem_sdiff.mp h).1
  have hXJ : ∀ i ∈ J, (generator k *ᵥ quasiSteady k I s) i = 0 := by
    intro i hi
    by_cases hiI : i ∈ I
    · exact (quasiSteady_spec k hdiag I hI s).1 i hiI
    · rw [(quasiSteady_spec k hdiag I hI s).2 i hiI]
      obtain ⟨u, rfl⟩ : ∃ u : (J \ I : Finset V), (u : V) = i :=
        ⟨⟨i, Finset.mem_sdiff.mpr ⟨hi, hiI⟩⟩, rfl⟩
      rw [mulVec_eq_submatrix_mulVec _ (J \ I) s hsout u, hsx]
      exact congrFun hx u
  have hMJ : internalMatrix k J *ᵥ (fun u : J => quasiSteady k I s u) = 0 := by
    funext u
    have := mulVec_eq_submatrix_mulVec (generator k) J _ hXout u
    rw [hXJ u u.2] at this
    exact this.symm
  have h0 := eq_zero_of_mulVec_eq_zero hJ hMJ
  rw [← hsx]
  funext u
  obtain ⟨huJ, huI⟩ := Finset.mem_sdiff.mp u.2
  have := congrFun h0 ⟨u, huJ⟩
  simp only [Pi.zero_apply] at this
  rw [quasiSteady_of_not_mem k I s huI] at this
  exact this

theorem reducedRate_reducedRate (k : V → V → ℝ) (hdiag : ∀ i, k i i = 0)
    (I J : Finset V) (hIJ : I ⊆ J) (hI : (internalMatrix k I).det ≠ 0)
    (hJI : (internalMatrix (reducedRate k I) (J \ I)).det ≠ 0) (i j : V) (hj : j ∉ J) :
    reducedRate (reducedRate k I) (J \ I) i j = reducedRate k J i j := by
  have hJ := det_internalMatrix_ne_zero_of_reduced k hdiag I J hIJ hI hJI
  by_cases hij : i = j
  · subst hij
    simp [reducedRate]
  have hdiag1 : ∀ l, reducedRate k I l l = 0 := fun l => by simp [reducedRate]
  set s : V → ℝ := fun l => if l = i then 1 else 0
  have hjI : j ∉ I := fun h => hj (hIJ h)
  have hjJI : j ∉ J \ I := fun h => hj (Finset.mem_sdiff.mp h).1
  have hYJ : ∀ l ∈ J,
      (generator k *ᵥ quasiSteady k I (quasiSteady (reducedRate k I) (J \ I) s)) l = 0 := by
    intro l hl
    by_cases hlI : l ∈ I
    · exact (quasiSteady_spec k hdiag I hI _).1 l hlI
    · rw [(quasiSteady_spec k hdiag I hI _).2 l hlI]
      exact (quasiSteady_spec _ hdiag1 (J \ I) hJI s).1 l (Finset.mem_sdiff.mpr ⟨hl, hlI⟩)
  have hYout : ∀ l ∉ J,
      quasiSteady k I (quasiSteady (reducedRate k I) (J \ I) s) l = s l := by
    intro l hl
    rw [quasiSteady_of_not_mem k I _ fun h => hl (hIJ h),
      quasiSteady_of_not_mem _ (J \ I) s fun h => hl (Finset.mem_sdiff.mp h).1]
  have hY : quasiSteady k I (quasiSteady (reducedRate k I) (J \ I) s) = quasiSteady k J s := by
    rw [← quasiSteady_eq_self k J hJ _ hYJ]
    exact quasiSteady_congr k J hYout
  have key : ∀ R : V → V → ℝ, (generator R *ᵥ s) j = R i j := by
    intro R
    simp [s, mulVec, dotProduct, generator, Ne.symm hij]
  have h1 := (quasiSteady_spec k hdiag J hJ s).2 j hj
  rw [← hY, (quasiSteady_spec k hdiag I hI _).2 j hjI,
    (quasiSteady_spec _ hdiag1 (J \ I) hJI s).2 j hjJI, key, key] at h1
  exact h1

theorem replaceModule_reducedRate_self (k : V → V → ℝ) (w : V → ℝ) (I : Finset V) (a b : V)
    (hw : ∀ i, 0 < w i) (hbalance : ∀ i j, k i j * w i = k j i * w j)
    (hI : (internalMatrix k I).det ≠ 0) :
    replaceModule k w I a b (reducedRate k I a b) = reducedRate k I := by
  funext i j
  unfold replaceModule
  split_ifs with h1 h2
  · rw [h1.1, h1.2]
  · rw [h2.1, h2.2, div_eq_iff (hw b).ne']
    exact reducedRate_balance k w I hbalance hI a b
  · rfl

theorem reducedRate_eq_replaceModule (k k' : V → V → ℝ) (w : V → ℝ) (I : Finset V) (a b : V)
    (hμ : IsTwoPortModule k I a b) (hw : ∀ i, 0 < w i)
    (hbalance' : ∀ i j, k' i j * w i = k' j i * w j)
    (hout : ∀ i j, ¬ (i ∈ insert a (insert b I) ∧ j ∈ insert a (insert b I)) → k' i j = k i j)
    (hI' : (internalMatrix k' I).det ≠ 0) :
    reducedRate k' I = replaceModule k w I a b (reducedRate k' I a b) := by
  obtain ⟨hab, haI, hbI, h4⟩ := hμ
  funext i j
  unfold replaceModule
  split_ifs with h1 h2
  · rw [h1.1, h1.2]
  · rw [h2.1, h2.2, eq_div_iff (hw b).ne']
    exact (reducedRate_balance k' w I hbalance' hI' a b).symm
  · by_cases hc : i ∈ I ∨ j ∈ I ∨ i = j
    · simp [reducedRate, hc]
    · simp only [not_or] at hc
      obtain ⟨hiI, hjI, hij⟩ := hc
      have hS : ¬ (i ∈ insert a (insert b I) ∧ j ∈ insert a (insert b I)) := by
        rintro ⟨hi, hj⟩
        simp only [Finset.mem_insert] at hi hj
        rcases hi with rfl | rfl | hi <;> rcases hj with rfl | rfl | hj <;> tauto
      rw [reducedRate_of_not_mem k' I hiI hjI hij, reducedRate_of_not_mem k I hiI hjI hij,
        hout i j hS]
      congr 1
      by_cases hjS : j ∈ insert a (insert b I)
      · have hiS : i ∉ insert a (insert b I) := fun hi => hS ⟨hi, hjS⟩
        simp only [Finset.mem_insert, not_or] at hiS
        obtain ⟨hia, hib, -⟩ := hiS
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
        have hk : k i v = 0 := (h4 v v.2 i hiI hia hib).2
        have hk' : k' i v = 0 := by
          rw [hout i v fun h => hS ⟨h.1, hjS⟩]
          exact hk
        simp [hk, hk']
      · have hjS' := hjS
        simp only [Finset.mem_insert, not_or] at hjS'
        obtain ⟨hja, hjb, -⟩ := hjS'
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
        have hk : k u j = 0 := (h4 u u.2 j hjI hja hjb).1
        have hk' : k' u j = 0 := by
          rw [hout u j fun h => hjS h.2]
          exact hk
        simp [hk, hk']

-- After eliminating a module `I` with ports `a`, `b` lying in `J` or among the ports `p`, `q` of
-- a module `J`, the set `J \ I` is a module of the reduced network with ports `p`, `q`.
theorem isTwoPortModule_reducedRate_sdiff (k : V → V → ℝ) (I J : Finset V) (a b p q : V)
    (hμ : IsTwoPortModule k I a b) (hν : IsTwoPortModule k J p q)
    (ha : a ∈ insert p (insert q J)) (hb : b ∈ insert p (insert q J)) :
    IsTwoPortModule (reducedRate k I) (J \ I) p q := by
  obtain ⟨-, -, -, h4⟩ := hμ
  obtain ⟨hpq, hpJ, hqJ, h4J⟩ := hν
  refine ⟨hpq, fun h => hpJ (Finset.mem_sdiff.mp h).1, fun h => hqJ (Finset.mem_sdiff.mp h).1,
    fun i hi j hj hjp hjq => ?_⟩
  obtain ⟨hiJ, hiI⟩ := Finset.mem_sdiff.mp hi
  by_cases hjI : j ∈ I
  · simp [reducedRate, hjI]
  · have hjJ : j ∉ J := fun h => hj (Finset.mem_sdiff.mpr ⟨h, hjI⟩)
    have hja : j ≠ a := by
      rintro rfl
      simp only [Finset.mem_insert] at ha
      tauto
    have hjb : j ≠ b := by
      rintro rfl
      simp only [Finset.mem_insert] at hb
      tauto
    have hij : i ≠ j := fun h => hjJ (h ▸ hiJ)
    obtain ⟨hk1, hk2⟩ := h4J i hiJ j hjJ hjp hjq
    have hu : ∀ u : I, k u j = 0 := fun u => (h4 u u.2 j hjI hja hjb).1
    have hv : ∀ v : I, k j v = 0 := fun v => (h4 v v.2 j hjI hja hjb).2
    constructor
    · rw [reducedRate_of_not_mem k I hiI hjI hij, hk1]
      simp [hu]
    · rw [reducedRate_of_not_mem k I hjI hiI (Ne.symm hij), hk2]
      simp [hv]

end WantedExt.Biology.EpistasisPropagationWanted
