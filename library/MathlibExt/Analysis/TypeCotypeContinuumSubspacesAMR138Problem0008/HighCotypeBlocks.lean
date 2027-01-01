/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.TypeCotypeContinuumSubspacesAMR138Problem0008.Defects
import Mathlib.Tactic

/-!
# Thinning a minimal obstruction to weak cotype

At the first length where the weak estimate fails, a fixed fraction of the vectors have
norm comparable from below to the average norm. Thin them into disjoint groups with small
cross evaluations. The estimate at shorter lengths applies to the random group sums.
-/

@[expose] public section

namespace MathlibExt.Analysis.TypeCotypeContinuumSubspacesAMR138Problem0008Wanted.SignBlocks

open Finset
open scoped BigOperators
noncomputable section

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {b : ℝ} {n m k : ℕ}

/-- Every coefficient in a linear combination of this `m`-tuple is bounded in absolute
value by twice its norm. The first sign moment of the tuple is at most `128 m^b`. -/
def HighBlock (b : ℝ) (v : Fin m → X) : Prop :=
  (∀ (a : Fin m → ℝ) (i : Fin m), |a i| ≤ 2 * ‖∑ j, a j • v j‖) ∧
    rademacherAverage v ≤ 128 * (m : ℝ) ^ b

private def Short (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] (b C : ℝ) (n : ℕ) : Prop :=
  ∀ k < n, ∀ y : Fin k → X, (∑ i, ‖y i‖) ≤ C * (k : ℝ) ^ (1 - b) * rademacherAverage y

private lemma many_large (hb : 0 < b) (hb' : b < 1 / 2) (C : ℝ) (hC : 1 ≤ C)
    (x : Fin n → X) (hs : Short X b C n)
    (hx : C * (n : ℝ) ^ (1 - b) * rademacherAverage x < ∑ i, ‖x i‖) :
    n ≤ 4 * #{i | (∑ j, ‖x j‖) ≤ 4 * n * ‖x i‖} := by
  classical
  let S := ∑ j, ‖x j‖
  let s := univ.filter fun i => S ≤ 4 * n * ‖x i‖
  have hR := rad_nonneg x
  have hC' : 0 ≤ C := by linarith
  have hS : 0 < S := lt_of_le_of_lt (by positivity) hx
  change n ≤ 4 * #s
  by_contra! h
  have hn : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  let e : Fin #s ↪ Fin n := s.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)
  have hsum : ∑ i ∈ s, ‖x i‖ = ∑ i, ‖(x ∘ e) i‖ := by
    rw [← s.sum_attach (fun i => ‖x i‖)]
    exact Fintype.sum_equiv s.equivFin _ _ fun i => by simp [e]
  have hpow : 2 * (#s : ℝ) ^ (1 - b) ≤ (n : ℝ) ^ (1 - b) := by
    have ha : (1 : ℝ) / 2 ≤ 1 - b := by linarith only [hb']
    have h₄ : (2 : ℝ) ≤ (4 : ℝ) ^ (1 - b) := by
      apply le_trans _ (Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 4 by norm_num) ha)
      rw [← Real.sqrt_eq_rpow]; norm_num
    have hs' : (4 : ℝ) * #s ≤ n := by exact_mod_cast h.le
    calc
      _ ≤ (4 : ℝ) ^ (1 - b) * (#s : ℝ) ^ (1 - b) :=
        mul_le_mul_of_nonneg_right h₄ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      _ ≤ _ := by
        rw [← Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)]
        exact Real.rpow_le_rpow (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hs'
          (by linarith only [ha])
  have hs₁ : 2 * (∑ i ∈ s, ‖x i‖) < S := by
    rw [hsum]
    refine lt_of_le_of_lt ?_ hx
    calc
      _ ≤ 2 * (C * (#s : ℝ) ^ (1 - b) * rademacherAverage x) := by
        gcongr
        exact (hs _ (by omega) (x ∘ e)).trans
          (mul_le_mul_of_nonneg_left (rad_restrict x e) (by positivity))
      _ = C * (2 * (#s : ℝ) ^ (1 - b)) * rademacherAverage x := by ring
      _ ≤ _ := by gcongr
  have hs₂ : 4 * (∑ i ∈ sᶜ, ‖x i‖) ≤ S := by
    apply le_of_mul_le_mul_left _ hn
    rw [← mul_assoc, mul_comm (n : ℝ) 4, mul_sum]
    calc
      _ ≤ ∑ _i ∈ sᶜ, S := by
        refine sum_le_sum fun i hi => le_of_lt (lt_of_not_ge ?_)
        exact fun h' => mem_compl.mp hi (mem_filter.mpr ⟨mem_univ i, h'⟩)
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        have hcard : #sᶜ ≤ n := (card_le_univ sᶜ).trans_eq (Fintype.card_fin n)
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hS.le
  have ht : (∑ i ∈ s, ‖x i‖) + ∑ i ∈ sᶜ, ‖x i‖ = S := sum_add_sum_compl s _
  linarith

private lemma thin_one (r : Fin n → Fin n → Prop) [DecidableRel r] (s : Finset (Fin n))
    (d : ℕ) (hd : ∀ i, #{j | r i j} ≤ d) (h : m * (2 * d + 1) ≤ #s) :
    ∃ t ⊆ s, #t = m ∧ ∀ i ∈ t, ∀ j ∈ t, i ≠ j → ¬ r i j := by
  induction m generalizing s with
  | zero => exact ⟨∅, by simp⟩
  | succ m ih =>
    rw [Nat.succ_mul] at h
    have hs : s.Nonempty := card_pos.mp (by omega)
    have hv : (∑ i ∈ s, #{j ∈ s | r j i}) ≤ ∑ _i ∈ s, d := by
      simp_rw [card_filter]
      rw [sum_comm]
      apply sum_le_sum
      intro j _
      rw [← card_filter]
      exact (card_le_card (filter_subset_filter _ (subset_univ s))).trans (hd j)
    obtain ⟨i, hi, hi'⟩ := exists_le_of_sum_le hs hv
    let t := insert i ((univ.filter (r i)) ∪ (s.filter fun j => r j i))
    have ht : #t ≤ 2 * d + 1 := by
      refine (card_insert_le _ _).trans ?_
      have hh := card_union_le (univ.filter (r i)) (s.filter fun j => r j i)
      have hdi : #(univ.filter (r i)) ≤ d := hd i
      omega
    have hs' : m * (2 * d + 1) ≤ #(s \ t) := by
      have := card_sdiff_add_card_inter s t
      have := card_le_card (inter_subset_right (s₁ := s) (s₂ := t))
      omega
    obtain ⟨u, hu, hcard, hu'⟩ := ih (s \ t) hs'
    have ha : u ⊆ s := hu.trans sdiff_subset
    have hb : ∀ j ∈ u, j ≠ i ∧ ¬r i j ∧ ¬r j i := by
      intro j hj
      have := (mem_sdiff.mp (hu hj)).2
      simpa [t, ha hj] using this
    have hiu : i ∉ u := fun hiu => (hb i hiu).1 rfl
    refine ⟨insert i u, insert_subset hi ha, by rw [card_insert_of_notMem hiu, hcard], ?_⟩
    intro a ha' b hb' hab
    rcases mem_insert.mp ha' with rfl | hau <;> rcases mem_insert.mp hb' with rfl | hbu
    · exact (hab rfl).elim
    · exact (hb _ hbu).2.1
    · exact (hb _ hau).2.2
    · exact hu' _ hau _ hbu hab

private lemma thin (r : Fin n → Fin n → Prop) [DecidableRel r] (s : Finset (Fin n))
    (d : ℕ) (hd : ∀ i, #{j | r i j} ≤ d) (h : k * m + m * (2 * d + 1) ≤ #s) :
    ∃ e : Fin k × Fin m ↪ Fin n, (∀ i, e i ∈ s) ∧
      ∀ i j j', j ≠ j' → ¬ r (e (i, j)) (e (i, j')) := by
  induction k generalizing s with
  | zero => exact ⟨Function.Embedding.ofIsEmpty, fun i => isEmptyElim i, fun i => Fin.elim0 i⟩
  | succ k ih =>
    rw [Nat.succ_mul] at h
    obtain ⟨t, ht, hcard, ht'⟩ := thin_one (m := m) r s d hd (by omega)
    have hrest : k * m + m * (2 * d + 1) ≤ #(s \ t) := by rw [card_sdiff_of_subset ht]; omega
    obtain ⟨f, hf, hf'⟩ := ih (s \ t) hrest
    let g := (equivFinOfCardEq hcard).symm
    let e : Fin (k + 1) → Fin m → Fin n := Fin.cons (fun j => (g j).val) (fun i j => f (i, j))
    have inj : Function.Injective (Function.uncurry e) := by
      rintro ⟨i, j⟩ ⟨i', j'⟩ he
      cases i using Fin.cases <;> cases i' using Fin.cases <;>
        simp only [Function.uncurry_apply_pair, e, Fin.cons_zero, Fin.cons_succ] at he
      · exact Prod.ext rfl (g.injective (Subtype.ext he))
      · exact ((mem_sdiff.mp (hf _)).2 (he ▸ (g j).property)).elim
      · exact ((mem_sdiff.mp (hf _)).2 (he.symm ▸ (g j').property)).elim
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (f.injective he)
        rfl
    refine ⟨⟨_, inj⟩, ?_, ?_⟩
    · rintro ⟨i, j⟩
      change e i j ∈ s
      cases i using Fin.cases with
      | zero => simpa [e] using ht (g j).property
      | succ i => simpa [e] using (mem_sdiff.mp (hf (i, j))).1
    · intro i j j' hj
      change ¬r (e i j) (e i j')
      cases i using Fin.cases with
      | zero =>
        simp only [e, Fin.cons_zero]
        exact ht' _ (g j).property _ (g j').property fun h' => hj (g.injective (Subtype.ext h'))
      | succ i => simpa [e] using hf' i j j' hj

private lemma group_bound {C : ℝ} (hC : 0 ≤ C) (x : Fin n → X) (hs : Short X b C n)
    (hk : k < n) (e : Fin k × Fin m ↪ Fin n) :
    ∑ i, rademacherAverage (fun j => x (e (i, j))) ≤
      C * (k : ℝ) ^ (1 - b) * rademacherAverage x := by
  let y (ε : Fin k × Fin m → Bool) (i : Fin k) := ∑ j, BooleanCube.cubeVal (ε (i, j)) • x (e (i, j))
  have hr (i : Fin k) :
      rademacherAverage (fun j => x (e (i, j))) = 𝔼 ε, ‖y ε i‖ := by
    rw [rad_eq]
    let f : Fin m ↪ Fin k × Fin m := ⟨fun j => (i, j), fun _ _ h => (Prod.mk.inj h).2⟩
    exact (expect_restrict f (fun δ => ‖∑ j, BooleanCube.cubeVal (δ j) • x (e (i,j))‖)).symm
  have hε (δ : Fin k → Bool) :
      𝔼 ε, ‖∑ i, BooleanCube.cubeVal (δ i) • y ε i‖ ≤ rademacherAverage x := by
    let u (ij : Fin k × Fin m) := !(δ ij.1)
    refine le_trans (le_of_eq ?_) (rad_subsum x e)
    refine Eq.trans ?_ (expect_flip u (fun ε => ‖∑ i, BooleanCube.cubeVal (ε i) • x (e i)‖))
    apply expect_congr rfl
    intro ε _
    rw [Fintype.sum_prod_type]
    congr 1
    apply sum_congr rfl
    intro i _
    unfold y
    rw [smul_sum]
    apply sum_congr rfl
    intro j _
    rw [smul_smul]
    congr 1
    dsimp [u]
    cases δ i <;> cases ε (i, j) <;> norm_num [BooleanCube.cubeVal]
  have he : (𝔼 ε, rademacherAverage (y ε)) ≤ rademacherAverage x := by
    simp_rw [rad_eq (y _)]
    rw [expect_comm]
    exact expect_le univ_nonempty fun δ _ => hε δ
  simp_rw [hr]
  rw [← expect_sum_comm]
  refine (expect_le_expect fun ε _ => hs _ hk (y ε)).trans ?_
  rw [← mul_expect]
  exact mul_le_mul_of_nonneg_left he (by positivity)

private lemma coordinates [NeZero m] (v : Fin m → X) (φ : Fin m → X →L[ℝ] ℝ)
    (hφ : ∀ i, ‖φ i‖ ≤ 1) (hv : ∀ i, 1 ≤ φ i (v i))
    (hcross : ∀ i j, i ≠ j → 2 * m * |φ i (v j)| ≤ 1) (a : Fin m → ℝ) (i : Fin m) :
    |a i| ≤ 2 * ‖∑ j, a j • v j‖ := by
  obtain ⟨k, -, hk⟩ := exists_max_image univ (fun j => |a j|) univ_nonempty
  let u := ∑ j, a j • v j
  let f (j : Fin m) := a j * φ k (v j)
  have hu : |∑ j, f j| ≤ ‖u‖ := by
    have h := (φ k).le_opNorm u
    rw [Real.norm_eq_abs] at h
    have he : (φ k) u = ∑ j, f j := by simp [u, f, map_sum, map_smul]
    rw [he] at h
    exact h.trans (mul_le_of_le_one_left (norm_nonneg _) (hφ k))
  have hm : 0 < (m : ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
  have hoff : 2 * |∑ j ∈ univ.erase k, f j| ≤ |a k| := by
    apply le_of_mul_le_mul_left _ hm
    calc
      _ ≤ m * (2 * ∑ j ∈ univ.erase k, |f j|) := by gcongr; exact abs_sum_le_sum_abs _ _
      _ = ∑ j ∈ univ.erase k, (2 * m) * |f j| := by rw [← mul_sum]; ring
      _ ≤ ∑ _j ∈ univ.erase k, |a k| := by
        apply sum_le_sum
        intro j hj
        rw [show f j = _ from rfl, abs_mul, mul_left_comm]
        exact (mul_le_of_le_one_right (abs_nonneg _) (hcross k j (ne_of_mem_erase hj).symm)).trans
          (hk j (mem_univ _))
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        have hcard : #(univ.erase k) ≤ m := (card_le_univ _).trans_eq (Fintype.card_fin _)
        gcongr
  have hd : |a k| ≤ |f k| := by
    unfold f
    rw [abs_mul]
    exact le_mul_of_one_le_right (abs_nonneg _) ((hv k).trans (le_abs_self _))
  have h := abs_sub (∑ j, f j) (∑ j ∈ univ.erase k, f j)
  rw [← sum_erase_add _ f (mem_univ k), add_sub_cancel_left] at h
  rw [sum_erase_add _ f (mem_univ k)] at h
  change |a i| ≤ 2 * ‖u‖
  linarith [hk i (mem_univ _)]

private lemma minimal (h : WeakFailure X b) (C : ℝ) (hC : 1 ≤ C) :
    ∃ (n : ℕ) (x : Fin n → X), Short X b C n ∧ (∑ j, ‖x j‖) = 4 * n ∧
      C * (n : ℝ) ^ (1 - b) * rademacherAverage x < ∑ j, ‖x j‖ := by
  classical
  have hh := h C
  let n := Nat.find hh
  obtain ⟨x, hx⟩ := Nat.find_spec hh
  change Fin n → X at x
  have hshort : Short X b C n := by
    intro k hk y
    exact le_of_not_gt fun hy => Nat.find_min hh hk ⟨y, hy⟩
  let S := ∑ i, ‖x i‖
  have hr := rad_nonneg x
  have hC' : 0 ≤ C := by linarith
  have hs : 0 < S := lt_of_le_of_lt (by positivity) hx
  have hn : 0 < n := by
    by_contra! h₀
    have : IsEmpty (Fin n) := Fin.isEmpty_iff.mpr (by omega)
    simp [S] at hs
  let t := 4 * (n : ℝ) / S
  have ht : 0 < t := by unfold t; positivity
  have he : (∑ j, ‖t • x j‖) = t * S := by simp [norm_smul, Real.norm_of_nonneg ht.le, S, mul_sum]
  refine ⟨n, fun i => t • x i, hshort, he.trans (div_mul_cancel₀ _ hs.ne'), ?_⟩
  rw [he, rad_scale, abs_of_pos ht, mul_left_comm]
  exact mul_lt_mul_of_pos_left hx ht

private lemma size_bounds (hb : 0 < b) (hb' : b < 1 / 2) (C : ℝ) (hC : 1 ≤ C)
    (x : Fin n → X) (hs : (∑ i, ‖x i‖) = 4 * n)
    (hx : C * (n : ℝ) ^ (1 - b) * rademacherAverage x < ∑ i, ‖x i‖) :
    C < n ∧ C * rademacherAverage x < 4 * (n : ℝ) ^ b ∧
      (C * rademacherAverage x) ^ 2 ≤ 16 * n := by
  have hR := rad_nonneg x
  have hC' : 0 ≤ C := by linarith
  rw [hs] at hx
  have hn : 0 < (n : ℝ) := by
    have h₀ : (0 : ℝ) < 4 * n := lt_of_le_of_lt (by positivity) hx
    linarith only [h₀]
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (Nat.cast_pos.mp hn)
  have hRn : (4 : ℝ) ≤ rademacherAverage x := by
    apply le_of_mul_le_mul_right _ hn
    rw [← hs, mul_comm]
    simpa using sum_le_card_nsmul univ (fun i => ‖x i‖) _ (fun i _ => le_rad x i)
  have h₁ : C * rademacherAverage x < 4 * (n : ℝ) ^ b := by
    apply lt_of_mul_lt_mul_left _ (Real.rpow_nonneg hn.le (1 - b))
    calc
      _ = C * (n : ℝ) ^ (1 - b) * rademacherAverage x := by ring
      _ < 4 * n := hx
      _ = _ := by rw [mul_left_comm, ← Real.rpow_add hn, sub_add_cancel, Real.rpow_one]
  have h₂ : C < (n : ℝ) ^ b := by nlinarith only [h₁, mul_le_mul_of_nonneg_left hRn hC']
  refine ⟨h₂.trans_le ?_, h₁, ?_⟩
  · exact (Real.rpow_le_rpow_of_exponent_le hn' (show b ≤ 1 by linarith)).trans_eq
      (Real.rpow_one _)
  · calc
      _ ≤ (4 * Real.sqrt n) ^ 2 := by
        apply pow_le_pow_left₀ (by positivity) _ 2
        rw [Real.sqrt_eq_rpow]
        exact h₁.le.trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hn' hb'.le) (by norm_num))
      _ = _ := by rw [mul_pow, Real.sq_sqrt hn.le]; ring

private lemma sparse [NeZero m] (x : Fin n → X) (φ : X →L[ℝ] ℝ) (hφ : ‖φ‖ ≤ 1)
    (h : (256 * (m : ℝ) ^ 2 * rademacherAverage x) ^ 2 ≤ 16 * n) :
    #{j | 1 < 2 * (m : ℝ) * |φ (x j)|} ≤ n / (16 * m) := by
  let s := univ.filter fun j => 1 < 2 * (m : ℝ) * |φ (x j)|
  have h₁ : (#s : ℝ) ≤ (2 * (m : ℝ)) ^ 2 * (2 * rademacherAverage x ^ 2) := by
    calc
      _ = ∑ _j ∈ s, (1 : ℝ) := by simp
      _ ≤ ∑ j ∈ s, (2 * (m : ℝ)) ^ 2 * (φ (x j)) ^ 2 := by
        refine sum_le_sum fun j hj => ?_
        have hh := (mem_filter.mp hj).2
        simpa only [mul_pow, sq_abs, one_pow] using pow_le_pow_left₀ zero_le_one hh.le 2
      _ ≤ _ := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left ((sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _).trans
          (dual_sq x φ hφ)) (sq_nonneg _)
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast (NeZero.pos m)
  have h₂ : (#s : ℝ) * (16 * m) ≤ n := by
    have hp : 0 ≤ (m : ℝ) ^ 3 * rademacherAverage x ^ 2 := by positivity
    have h₃ := mul_le_mul_of_nonneg_left hm hp
    have h₄ := mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg m)
    linarith only [h₄, h₃, hp, h]
  change #s ≤ n / (16 * m)
  exact (Nat.le_div_iff_mul_le (by have := NeZero.pos m; omega)).mpr (by exact_mod_cast h₂)

/-- Failure of weak cotype at growth `0 < b < 1/2` gives a high-cotype block of any
positive length. -/
theorem high_block [NeZero m] (hb : 0 < b) (hb' : b < 1 / 2) (h : WeakFailure X b) :
    ∃ v : Fin m → X, HighBlock b v := by
  classical
  have hm := NeZero.pos m
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  let C := 256 * (m : ℝ) ^ 2
  have hC : 1 ≤ C := by unfold C; nlinarith
  obtain ⟨n, x, hs, hsum, hx⟩ := minimal h C hC
  obtain ⟨hn, hR, h2⟩ := size_bounds hb hb' C hC x hsum hx
  have hn' : 16 * m < n := by
    have hh : 16 * (m : ℝ) < n := by
      apply lt_of_le_of_lt _ hn
      unfold C
      nlinarith only [hm', mul_le_mul_of_nonneg_left hm' (Nat.cast_nonneg m)]
    exact_mod_cast hh
  let k := n / (16 * m)
  have hk : 0 < k := Nat.div_pos (by omega) (by omega)
  have hkm : k * (16 * m) ≤ n := Nat.div_mul_le_self _ _
  have hkn : k < n := Nat.div_lt_self (by omega) (by omega)
  have hn₀ : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk₀ : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  let s := univ.filter fun i => (∑ j, ‖x j‖) ≤ 4 * n * ‖x i‖
  have hs' : n ≤ 4 * #s := many_large hb hb' C hC x hs hx
  choose φ hφ hφx using fun i => exists_dual_vector'' ℝ (x i)
  let r (i j : Fin n) := 1 < 2 * (m : ℝ) * |φ i (x j)|
  have hd (i) : #{j | r i j} ≤ k := sparse x (φ i) (hφ i) h2
  have hbig : k * m + m * (2 * k + 1) ≤ #s := by
    have hmk : m ≤ k * m := Nat.le_mul_of_pos_left _ hk
    nlinarith only [hmk, hs', hkm]
  obtain ⟨e, he, he'⟩ := thin r s k hd hbig
  have hG := group_bound (zero_le_one.trans hC) x hs hkn e
  have hG' : C * (k : ℝ) ^ (1 - b) * rademacherAverage x ≤
      k * (128 * (m : ℝ) ^ b) := by
    have hn₂ : n ≤ k * (32 * m) := by
      have hrem : n < (k + 1) * (16 * m) := (Nat.div_lt_iff_lt_mul (by omega)).mp (by omega)
      nlinarith only [hrem, Nat.le_mul_of_pos_left m hk]
    have hn₃ : (n : ℝ) ^ b ≤ (k : ℝ) ^ b * (32 * (m : ℝ) ^ b) := by
      have heq : (n : ℝ) ≤ k * (32 * (m : ℝ)) := by exact_mod_cast hn₂
      refine (Real.rpow_le_rpow hn₀.le heq hb.le).trans ?_
      rw [Real.mul_rpow hk₀.le (by positivity), Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)]
      gcongr
      exact Real.rpow_le_self_of_one_le (by norm_num) (by linarith)
    calc
      _ = (k : ℝ) ^ (1 - b) * (C * rademacherAverage x) := by ring
      _ ≤ (k : ℝ) ^ (1 - b) * (4 * ((k : ℝ) ^ b * (32 * (m : ℝ) ^ b))) := by
        exact mul_le_mul_of_nonneg_left (hR.le.trans (by gcongr)) (by positivity)
      _ = _ := by
        rw [Real.rpow_sub hk₀, Real.rpow_one]
        have : 0 < (k : ℝ) ^ b := by positivity
        field_simp
        ring
  have : NeZero k := ⟨hk.ne'⟩
  obtain ⟨i, -, hi⟩ := exists_le_of_sum_le (univ_nonempty (α := Fin k))
    (g := fun _ => 128 * (m : ℝ) ^ b) (by simpa using hG.trans hG')
  refine ⟨fun j => x (e (i, j)), ?_, hi⟩
  apply coordinates _ (fun j => φ (e (i, j))) (fun j => hφ _)
  · intro j
    rw [hφx]
    change (1 : ℝ) ≤ ‖x (e (i, j))‖
    have ht := (mem_filter.mp (he (i, j))).2
    rw [hsum] at ht
    exact le_of_mul_le_mul_left (by simpa using ht) (show 0 < 4 * (n : ℝ) by positivity)
  · exact fun j j' hj => le_of_not_gt (he' i j j' hj)

end
end MathlibExt.Analysis.TypeCotypeContinuumSubspacesAMR138Problem0008Wanted.SignBlocks
