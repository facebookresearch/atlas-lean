/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.IntermediateGrowthPcBelowOneAIMGeometricGroupTheoryProblem107.Bonds
import MathlibExt.Probability.IntermediateGrowthPcBelowOneAIMGeometricGroupTheoryProblem107.Harmonic
import MathlibExt.GroupTheory.VirtuallyNilpotentGrowth
import Mathlib.GroupTheory.SpecificGroups.VirtuallyCyclic
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.GroupTheory.Schreier
import Mathlib.Tactic.Group
import Mathlib.Data.Nat.Log

/-! # A cyclic quotient at sparse radii -/

open Subgroup Multiplicative Filter Finset

noncomputable section

namespace MathlibExt.Probability.CayleyBonds

variable {G ι : Type} [Group G] [Finite ι] (P : Group.Generators G ι)

-- Uniformly many words on geometric scales would also give too many at the sparse radii.
private lemma packing (h : sparse P) (L : ℕ) : ∃ n : ℕ, P.growth (L * 4 ^ n) < (4 ^ 17) ^ n := by
  let K := L + 1
  let m := (4 * K) ^ 16
  have hk : 0 < K := Nat.succ_pos _
  obtain ⟨r, hg, hr⟩ := (h.and_eventually (eventually_ge_atTop (4 ^ m * K))).exists
  have hp := (Nat.le_div_iff_mul_le hk).mpr hr
  have hn : r / K ≠ 0 := ne_of_gt (lt_of_lt_of_le (by positivity) hp)
  let n := Nat.log 4 (r / K)
  have hmn : m ≤ n := Nat.le_log_of_pow_le (by decide) hp
  have hlo : L * 4 ^ n ≤ r := by
    rw [mul_comm]
    exact (Nat.mul_le_mul (Nat.pow_log_le_self _ hn) (Nat.le_succ L)).trans
      (Nat.div_mul_le_self r K)
  have hhi : r < 4 ^ (n + 1) * K :=
    (Nat.div_lt_iff_lt_mul hk).mp (Nat.lt_pow_succ_log_self (by decide) _)
  have hcard : P.growth (L * 4 ^ n) ≤ P.growth r := by
    rw [← card_ball, ← card_ball]
    exact card_le_card fun _ hx => (mem_ball P).mpr (((mem_ball P).mp hx).trans hlo)
  refine ⟨n, (hcard.trans hg).trans_lt ?_⟩
  calc
    _ ≤ (4 ^ (n + 1) * K) ^ 16 := Nat.pow_le_pow_left hhi.le _
    _ = (4 ^ n) ^ 16 * m := by unfold m; rw [pow_succ 4 n, mul_assoc, mul_pow]
    _ < (4 ^ n) ^ 16 * 4 ^ n := Nat.mul_lt_mul_of_pos_left
      (hmn.trans_lt (Nat.lt_pow_self (by decide))) (by positivity)
    _ = _ := by rw [← pow_succ, ← pow_mul, ← pow_mul, Nat.mul_comm]

omit [Finite ι] in
private lemma length_pow (x : G) (n : ℕ) : P.wordLength (x ^ n) ≤ n * P.wordLength x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact (P.wordLength_mul_le _ _).trans (Nat.add_le_add_right ih _)

section Rotations

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (A : G →* (E ≃ₗᵢ[ℝ] E))

private def size (x : G) := ‖(A x : E →L[ℝ] E) - 1‖

private lemma sub_size (x y : G) : size A (x⁻¹ * y) = ‖(A y : E →L[ℝ] E) - (A x : E →L[ℝ] E)‖ := by
  rw [size, map_mul, map_inv, LinearIsometryEquiv.norm_inv_mul_sub_one]

private lemma size_mul (x y : G) : size A (x * y) ≤ size A x + size A y := by
  have ht := norm_sub_le ((A x : E →L[ℝ] E) - 1)
    ((A x : E →L[ℝ] E) - (A (x * y) : E →L[ℝ] E))
  rw [sub_sub_sub_cancel_left, norm_sub_rev _ (A (x * y) : E →L[ℝ] E), ← sub_size,
    inv_mul_cancel_left] at ht
  exact ht

private lemma size_inv (x : G) : size A x⁻¹ = size A x := by
  have h := sub_size A x 1
  rw [mul_one, map_one, norm_sub_rev] at h
  exact h

private lemma size_pow (x : G) (n : ℕ) : size A (x ^ n) ≤ n * size A x := by
  induction n with
  | zero => simp [size]
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact (size_mul A _ _).trans (add_le_add ih le_rfl)

private lemma digit (x : G) (n : ℕ) (hn : 0 < n) (h : n * size A x ≤ 1 / 2) :
    size A x / 2 ≤ size A (x ^ n) := by
  let d := size A x
  let X := (A x : E →L[ℝ] E) - 1
  let Y := fun k : ℕ => (A (x ^ k) : E →L[ℝ] E) - 1
  have hd : 0 ≤ d := norm_nonneg _
  have he (k : ℕ) : ‖(k : ℝ) • X - Y k‖ ≤ (k : ℝ)^2 * d^2 := by
    induction k with
    | zero =>
      have hy : Y 0 = 0 := by simp only [Y, pow_zero, map_one]; exact sub_self _
      simp [hy]
    | succ k ih =>
      have hy : Y (k+1) = Y k + X + Y k * X := by
        dsimp only [Y, X]
        rw [pow_succ, map_mul]
        change (A (x ^ k) : E →L[ℝ] E) * (A x : E →L[ℝ] E) - 1 = _
        noncomm_ring
      rw [hy, Nat.cast_succ, add_smul, one_smul, ← sub_sub, add_sub_add_right_eq_sub]
      have hyk : ‖Y k‖ ≤ k * d := size_pow A x k
      apply (norm_sub_le _ _).trans
      apply (add_le_add ih ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hyk hd))).trans
      change _ + _ * d ≤ _
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (sq_nonneg d)]
  have hl := (norm_sub_norm_le _ _).trans (he n)
  rw [norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg _)] at hl
  change n * d - size A (x ^ n) ≤ _ at hl
  have hm : (1 : ℝ) ≤ n := by exact_mod_cast hn
  change d / 2 ≤ _
  nlinarith [mul_le_mul_of_nonneg_left h (mul_nonneg (Nat.cast_nonneg n) hd),
    mul_le_mul_of_nonneg_right hm hd]

-- At a geometric sequence of scales, distinct initial digits cannot be cancelled by a tail.
omit [Finite ι] in
private lemma separated (B : ℕ) (hb : 1 ≤ B) (u : ℕ → G) (K : ℕ)
    (hl : ∀ i, P.wordLength (u i) ≤ K * 4 ^ i) (hd : ∀ i, 0 < size A (u i))
    (hs : ∀ i, B * size A (u i) ≤ 1 / 2)
    (hc : ∀ i, 16 * B * size A (u (i + 1)) ≤ size A (u i)) (n i : ℕ) :
    ∃ S : Finset G, S.card = B ^ n ∧ ∀ x ∈ S,
      P.wordLength x + B * (K * 4 ^ i) ≤ B * (K * 4 ^ (i + n)) ∧
      size A x ≤ 2 * B * size A (u i) := by
  classical
  have hb' : (1 : ℝ) ≤ B := by exact_mod_cast hb
  induction n generalizing i with
  | zero =>
    have h1 : size A 1 = 0 := by
      rw [size, map_one]; change ‖(1 : E →L[ℝ] E) - 1‖ = 0; simp
    exact ⟨{1}, by simp, fun x hx => by
      obtain rfl := mem_singleton.mp hx
      exact ⟨by simp, h1.trans_le (mul_nonneg (by positivity) (hd i).le)⟩⟩
  | succ n ih =>
    obtain ⟨S, hS, hmem⟩ := ih (i+1)
    let F : ℕ × G → G := fun a => u i ^ a.1 * a.2
    have diff {j k : ℕ} {x y : G} (hj : j < B) (hx : x ∈ S) (hy : y ∈ S)
        (he : u i ^ j * x = u i ^ k * y) (hjk : k < j) : False := by
      have hp : u i ^ (j - k) = y * x⁻¹ := by
        apply mul_left_cancel (a := u i ^ k)
        rw [← pow_add, Nat.add_sub_of_le hjk.le, ← mul_assoc, ← he, mul_inv_cancel_right]
      have ht : ((j-k : ℕ) : ℝ) * size A (u i) ≤ 1 / 2 :=
        (mul_le_mul_of_nonneg_right (by exact_mod_cast (show j-k ≤ B by omega))
          (hd i).le).trans (hs i)
      have hh := digit A (u i) (j-k) (by omega) ht
      rw [hp] at hh
      have ha := size_mul A y x⁻¹
      rw [size_inv] at ha
      linarith [(hmem x hx).2, (hmem y hy).2, hc i, hd i]
    have hinj : Set.InjOn F (↑(range B ×ˢ S) : Set (ℕ × G)) := by
      rintro ⟨j, x⟩ hm ⟨k, y⟩ hn he
      obtain ⟨hj, hx⟩ := mem_product.mp hm
      obtain ⟨hk, hy⟩ := mem_product.mp hn
      rcases lt_trichotomy j k with h | rfl | h
      · exact (diff (mem_range.mp hk) hy hx he.symm h).elim
      · exact Prod.ext rfl (mul_left_cancel (show u i ^ j * x = u i ^ j * y from he))
      · exact (diff (mem_range.mp hj) hx hy he h).elim
    refine ⟨(range B ×ˢ S).image F, ?_, ?_⟩
    · rw [card_image_of_injOn hinj, card_product, card_range, hS, pow_succ']
    · intro z hz
      obtain ⟨⟨j, x⟩, hm, rfl⟩ := mem_image.mp hz
      obtain ⟨hj, hx⟩ := mem_product.mp hm
      have hj' := (mem_range.mp hj).le
      change P.wordLength (u i ^ j * x) + _ ≤ _ ∧ size A (u i ^ j * x) ≤ _
      constructor
      · have hl' := (length_pow P (u i) j).trans (Nat.mul_le_mul hj' (hl i))
        have hh := (hmem x hx).1
        rw [show i+1+n = i+(n+1) by omega, pow_succ 4 i] at hh
        nlinarith [P.wordLength_mul_le (u i ^ j) x]
      · have hp := (size_pow A (u i) j).trans
          (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj') (hd i).le)
        apply (size_mul A _ _).trans
        nlinarith [hc i, hd i, (hmem x hx).2, mul_le_mul_of_nonneg_right hb' (hd i).le]

variable [FiniteDimensional ℝ E]

private theorem small_commute (h : sparse P) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x y, size A x < ε → size A y < ε → Commute (A x) (A y) := by
  let B : ℕ := 4 ^ 17
  have hb : 1 ≤ B := by unfold B; decide
  have hb' : (1 : ℝ) ≤ B := by exact_mod_cast hb
  let ε : ℝ := 1 / (64 * (B : ℝ))
  have he : 0 < ε := by unfold ε; positivity
  have he' : 64 * B * ε = 1 := by unfold ε; field_simp
  have he1 : ε < 1 := by nlinarith
  refine ⟨ε, he, ?_⟩
  intro x y hx hy
  by_contra hn
  let b : ℕ → G := fun n => Nat.rec y (fun _ v => v * x * v⁻¹) n
  have bs (n) : b (n+1) = b n * x * (b n)⁻¹ := rfl
  have hbnd (n) : size A (b n) < 1 := by
    cases n with
    | zero => exact hy.trans he1
    | succ n =>
      rw [bs, size, map_mul, map_mul, map_inv, LinearIsometryEquiv.norm_conj_sub_one]
      exact hx.trans he1
  have nc (n) : ¬ Commute (A x) (A (b n)) := by
    induction n with
    | zero => exact hn
    | succ n ih =>
      rw [bs, map_mul, map_mul, map_inv]
      exact fun hc => ih (LinearIsometryEquiv.commute_of_commute_conj _ _
        (fun _ hv => (A (b n)).inner_apply_self_pos (hbnd n) hv) hc)
  let u := fun n => x⁻¹ * b n
  have hd (i : ℕ) : 0 < size A (u i) := by
    dsimp only [u]
    rw [sub_size, norm_pos_iff, sub_ne_zero]
    intro hh
    have heq : A (b i) = A x := LinearIsometryEquiv.ext fun v =>
      congrArg (fun f : E →L[ℝ] E => f v) hh
    exact nc i (by rw [heq])
  have hc (i : ℕ) : 16 * B * size A (u (i + 1)) ≤ size A (u i) := by
    have hs : size A (u (i + 1)) ≤ 2 * size A x * size A (u i) := by
      dsimp only [u]
      rw [sub_size, bs, map_mul, map_mul, map_inv, norm_sub_rev, sub_size, norm_sub_rev
        (A (b i) : E →L[ℝ] E) (A x : E →L[ℝ] E)]
      exact LinearIsometryEquiv.norm_sub_conj_le _ _
    apply (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 16 * (B : ℝ))).trans
    rw [← mul_assoc]
    exact mul_le_of_le_one_left (hd i).le (by nlinarith)
  have hs (i : ℕ) : B * size A (u i) ≤ 1 / 2 := by
    cases i with
    | zero =>
      have hxy := size_mul A x⁻¹ y
      rw [size_inv] at hxy
      change (B : ℝ) * size A (x⁻¹ * y) ≤ _
      refine (mul_le_mul_of_nonneg_left (hxy.trans (add_le_add hx.le hy.le))
        (Nat.cast_nonneg B)).trans ?_
      linarith only [he']
    | succ i =>
      have hu : size A (u i) ≤ size A x + size A (b i) := by
        simpa only [size_inv] using size_mul A x⁻¹ (b i)
      have huv := (hc i).trans (hu.trans (add_le_add (hx.trans he1).le (hbnd i).le))
      rw [mul_assoc] at huv
      change (B : ℝ) * size A (u (i + 1)) ≤ 1 / 2
      exact le_of_mul_le_mul_left (huv.trans (by norm_num : (1:ℝ) + 1 ≤ 16 * (1 / 2)))
        (by norm_num : (0:ℝ) < 16)
  let K := P.wordLength x + P.wordLength y
  have hl (i : ℕ) : P.wordLength (u i) ≤ K * 4 ^ i := by
    have hl' : P.wordLength x + P.wordLength (b i) ≤ K * 4 ^ i := by
      induction i with
      | zero => simp [K, show b 0 = y from rfl]
      | succ i ih =>
        rw [bs, pow_succ, ← mul_assoc]
        have h1 := P.wordLength_mul_le (b i * x) (b i)⁻¹
        rw [P.wordLength_inv] at h1
        have h2 := P.wordLength_mul_le (b i) x
        omega
    exact (P.wordLength_mul_le _ _).trans (by rw [P.wordLength_inv]; exact hl')
  obtain ⟨n, hn'⟩ := packing P h (B * K)
  obtain ⟨S, hS, hm⟩ := separated P A B hb u K hl hd hs hc n 0
  have hsub : S ⊆ ball P (B * K * 4 ^ n) := by
    intro z hz
    rw [mem_ball, mul_assoc]
    simpa only [zero_add] using (Nat.le_add_right _ _).trans (hm z hz).1
  have hh := card_le_card hsub
  rw [hS, card_ball] at hh
  exact hn'.not_ge hh

private theorem virtually_commuting (h : sparse P) :
    ∃ H : Subgroup G, H.FiniteIndex ∧ ∀ x y : H, Commute (A x) (A y) := by
  classical
  obtain ⟨ε, he, hc⟩ := small_commute P A h
  let S := {x : G | size A x < ε}
  let K := Subgroup.closure (A '' S)
  have hK : IsMulCommutative K := by
    apply isMulCommutative_closure
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ _
    exact hc x y hx hy
  let H := K.comap A
  refine ⟨H, finiteIndex_iff_finite_quotient.mpr ?_, fun x y => congrArg K.subtype
    (isMulCommutative_iff.mp hK ⟨A x, x.property⟩ ⟨A y, y.property⟩)⟩
  obtain ⟨T, _, ht, cover⟩ := (isCompact_closedBall (0 : E →L[ℝ] E) 1).finite_cover_balls
    (half_pos he)
  have hball (q : G ⧸ H) : ∃ t : T, dist (A q.out : E →L[ℝ] E) t.val < ε / 2 := by
    have hm : (A q.out : E →L[ℝ] E) ∈ Metric.closedBall (0 : E →L[ℝ] E) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
        change ‖A _ v‖ ≤ _
        rw [LinearIsometryEquiv.norm_map, one_mul]
    obtain ⟨c, hc', ht'⟩ := Set.mem_iUnion₂.mp (cover hm)
    exact ⟨⟨c, hc'⟩, ht'⟩
  choose t ht' using hball
  have := ht.fintype
  apply Finite.of_injective t
  intro a b hab
  have ha := ht' a
  rw [hab] at ha
  have hd := dist_triangle_right (A b.out : E →L[ℝ] E) (A a.out : E →L[ℝ] E) (t b).val
  rw [← a.out_eq, ← b.out_eq, QuotientGroup.eq]
  refine subset_closure (show A (a.out⁻¹ * b.out) ∈ A '' S from ⟨_, ?_, rfl⟩)
  change size A _ < _
  rw [sub_size, ← dist_eq_norm]
  linarith [ht' b]

end Rotations

-- An infinite finitely generated abelian image has a free factor of positive rank.
private lemma onto_int {H K : Type} [Group H] [Group K] [Group.FG H]
    (f : H →* K) (hi : Infinite f.range) (hc : ∀ x y, Commute (f x) (f y)) :
    ∃ g : H →* Multiplicative ℤ, Function.Surjective g := by
  classical
  have : Group.FG f.range := Group.fg_of_surjective f.rangeRestrict_surjective
  have comm : ∀ x y : f.range, x * y = y * x := by
    rintro ⟨_, x, rfl⟩ ⟨_, y, rfl⟩
    exact Subtype.ext (hc x y)
  let : CommGroup f.range := { (inferInstance : Group f.range) with mul_comm := comm }
  obtain ⟨I, J, _, _, p, hp, e, ⟨b⟩⟩ := CommGroup.equiv_free_prod_prod_multiplicative_zmod f.range
  have hJ : Nonempty J := by
    by_contra! hn
    have hp' (i : I) : NeZero (p i ^ e i) := ⟨pow_ne_zero _ (hp i).ne_zero⟩
    have := Finite.of_injective b b.injective
    exact not_finite f.range
  obtain ⟨j⟩ := hJ
  let g := (Pi.evalMonoidHom (fun _ : J => Multiplicative ℤ) j).comp
    ((MonoidHom.fst _ _).comp b.toMonoidHom)
  have hg : Function.Surjective g := by
    intro z
    obtain ⟨x, hx⟩ := b.surjective (fun _ => z, 1)
    exact ⟨x, by change (b x).1 j = z; rw [hx]⟩
  exact ⟨g.comp f.rangeRestrict, hg.comp f.rangeRestrict_surjective⟩

private lemma infinite_restriction {K : Type} [Group K] (f : G →* K) [Infinite f.range]
    (H : Subgroup G) [H.FiniteIndex] : Infinite (f.comp H.subtype).range := by
  refine ⟨fun hfin => ?_⟩
  let J := (f.comp H.subtype).ker
  have hJ : J.FiniteIndex := ⟨by rw [index_ker]; exact Nat.card_pos.ne'⟩
  have hm : (J.map H.subtype).FiniteIndex :=
    ⟨by rw [index_map_subtype]; exact mul_ne_zero hJ.1 H.index_ne_zero⟩
  have hker : f.ker.FiniteIndex := finiteIndex_of_le (H := J.map H.subtype) (by
    rintro _ ⟨u, hu, rfl⟩; exact hu)
  have hz := hker.1
  rw [index_ker, Nat.card_eq_zero_of_infinite] at hz
  exact hz rfl

private theorem virtualZ [Infinite G] (h : sparse P) :
    ∃ H : Subgroup G, H.FiniteIndex ∧ ∃ f : H →* Multiplicative ℤ, Function.Surjective f := by
  classical
  have : Group.FG G := P.fg
  obtain ⟨E, _, _, _, ρ, hi⟩ := evaluation_action P h
  let A := (AffineIsometryEquiv.linearIsometryEquivHom E).comp ρ
  rcases finite_or_infinite A.range with hf | hinf
  · have hK : A.ker.FiniteIndex := ⟨by rw [index_ker]; exact Nat.card_pos.ne'⟩
    have hk := infinite_restriction ρ A.ker
    refine ⟨A.ker, hK, onto_int (ρ.comp A.ker.subtype) hk ?_⟩
    intro x y
    have he (z : A.ker) := (AffineIsometryEquiv.linearIsometryEquiv_eq_refl_iff
      (ρ z.val)).mp z.property
    change ρ x.val * ρ y.val = ρ y.val * ρ x.val
    rw [he x, he y]
    ext v
    simp [add_left_comm]
  · obtain ⟨H, hH, hc⟩ := virtually_commuting P A h
    exact ⟨H, hH, onto_int (A.comp H.subtype) (infinite_restriction A H) hc⟩

section Kernel

variable (f : G →* Multiplicative ℤ)

private def shortKernel (r : ℕ) : Set G := {g : G | g ∈ f.ker ∧ P.wordLength g ≤ r}

-- Failure of stabilization at every radius gives a binary cube of short words.
private lemma stable_radius (h : ∀ L : ℕ, ∃ n : ℕ, P.growth (L * 4 ^ n) < (4 ^ 17) ^ n)
    (b : ℕ) : ∃ r ≥ b,
    closure (shortKernel P f (r+2)) ≤ closure (shortKernel P f r) := by
  classical
  by_contra! hn
  let H := fun r => closure (shortKernel P f r)
  have next (r : ℕ) (hr : b ≤ r) : ∃ x ∈ shortKernel P f (r+2), x ∉ H r := by
    by_contra! hx
    exact hn r hr ((closure_le _).mpr fun x hx' => hx x hx')
  have grow (n : ℕ) : ∃ S : Finset G, S.card = 2^n ∧ ∀ x ∈ S,
      x ∈ H (b + 2*n) ∧ P.wordLength x ≤ n * (b + 2*n) := by
    induction n with
    | zero => exact ⟨{1}, by simp, by simp⟩
    | succ n ih =>
      obtain ⟨S, hS, hmem⟩ := ih
      let r := b + 2*n
      obtain ⟨a, ha, ha'⟩ := next r (by unfold r; omega)
      have hsub : H r ≤ H (r+2) := closure_mono (fun _ hx =>
        ⟨hx.1, hx.2.trans (Nat.le_add_right _ _)⟩)
      have hd : Disjoint S (S.image (a * ·)) := by
        rw [disjoint_left]
        intro x hx hx'
        obtain ⟨y, hy, rfl⟩ := mem_image.mp hx'
        exact ha' (by simpa using (H r).mul_mem (hmem _ hx).1 ((H r).inv_mem (hmem y hy).1))
      refine ⟨S ∪ S.image (a * ·), ?_, ?_⟩
      · rw [card_union_of_disjoint hd, card_image_of_injective _ (mul_right_injective a), hS,
          pow_succ, mul_two]
      · rw [show b + 2*(n + 1) = r+2 by unfold r; omega]
        intro x hx
        rcases mem_union.mp hx with hx | hx
        · exact ⟨hsub (hmem x hx).1, (hmem x hx).2.trans (by unfold r; nlinarith)⟩
        · obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
          exact ⟨(H (r+2)).mul_mem (subset_closure ha) (hsub (hmem y hy).1),
            (P.wordLength_mul_le a y).trans ((Nat.add_le_add ha.2 (hmem y hy).2).trans
              (by unfold r; nlinarith))⟩
  obtain ⟨m, hm⟩ := h (34 * (b + 68))
  obtain ⟨S, hs, hx⟩ := grow (34 * m)
  have hq : 34 * m * (b + 2 * (34 * m)) ≤ 34 * (b + 68) * 4 ^ m := by
    have he : m ≤ 2 ^ m := Nat.lt_two_pow_self.le
    calc
      _ ≤ 34 * 2 ^ m * ((b + 68) * 2 ^ m) := Nat.mul_le_mul (Nat.mul_le_mul_left _ he)
        (by nlinarith [Nat.mul_le_mul_left b (show 1 ≤ 2 ^ m from Nat.one_le_pow _ _ (by decide))])
      _ = _ := by rw [show (4:ℕ) = 2 * 2 by norm_num, mul_pow]; ring
  have hsub : S ⊆ ball P (34 * (b + 68) * 4 ^ m) :=
    fun x hx' => (mem_ball P).mpr ((hx x hx').2.trans hq)
  have hh := card_le_card hsub
  rw [hs, card_ball, pow_mul, show (2:ℕ)^34 = 4^17 by decide] at hh
  exact hm.not_ge hh

private lemma kernel_fg (h : ∀ L : ℕ, ∃ n : ℕ, P.growth (L * 4 ^ n) < (4 ^ 17) ^ n)
    (hs : Function.Surjective f) : Group.FG f.ker := by
  classical
  obtain ⟨t, ht⟩ := hs (ofAdd 1)
  let k := fun x => x * (t ^ (f x).toAdd)⁻¹
  have hk (x : G) : k x ∈ f.ker := by
    rw [MonoidHom.mem_ker, show k x = _ from rfl, map_mul, map_inv, map_zpow, ht,
      ← ofAdd_zsmul, zsmul_eq_mul, mul_one, Int.cast_id, ofAdd_toAdd, mul_inv_cancel]
  obtain ⟨r, hr, hstab⟩ := stable_radius P f h ((ball P 1).sup (fun s => P.wordLength (k s)))
  let H := closure (shortKernel P f r)
  have conj (s : G) (hs : s ∈ ball P 1) (x : G) (hx : x ∈ H) : s * x * s⁻¹ ∈ H := by
    have hmap : H.map (MulAut.conj s).toMonoidHom ≤ H := by
      unfold H
      rw [MonoidHom.map_closure]
      apply le_trans _ hstab
      apply Subgroup.closure_mono
      rintro _ ⟨y, hy, rfl⟩
      change s * y * s⁻¹ ∈ shortKernel P f (r+2)
      refine ⟨Subgroup.Normal.conj_mem (H := f.ker) y hy.1 s, ?_⟩
      have h1 := (mem_ball P).mp hs
      have h2 := hy.2
      have h3 := P.wordLength_mul_le s y
      have h4 := P.wordLength_mul_le (s*y) s⁻¹
      rw [P.wordLength_inv] at h4
      omega
    exact hmap ⟨x, hx, rfl⟩
  have hmem (x : G) : k x ∈ H := by
    obtain ⟨l, rfl⟩ := P.wordProd_surjective x
    induction l with
    | nil => simp [k]
    | cons a l ih =>
      let s := P.wordProd [a]
      have ha : s ∈ ball P 1 := (mem_ball P).mpr (P.wordLength_wordProd_le [a])
      have ha' : k s ∈ H := subset_closure (show k s ∈ shortKernel P f r from
        ⟨hk s, (le_sup (f := fun z => P.wordLength (k z)) ha).trans hr⟩)
      have he (y : G) : k (s * y) = s * k y * s⁻¹ * k s := by
        unfold k
        rw [map_mul, toAdd_mul, zpow_add, mul_inv_rev]
        group
      rw [show a :: l = [a] ++ l from rfl, P.wordProd_append, he]
      exact H.mul_mem (conj s ha _ ih) ha'
  rw [Group.fg_iff_subgroup_fg, Subgroup.fg_iff]
  refine ⟨shortKernel P f r, le_antisymm ((closure_le _).mpr (fun _ hx => hx.1)) ?_, ?_⟩
  · intro x hx
    have he : f x = 1 := hx
    simpa [k, he] using hmem x
  · exact (ball P r).finite_toSet.subset (fun x hx => (mem_ball P).mpr hx.2)

end Kernel

public theorem cyclic_quotient (h : sparse P) (hn : ¬ P.HasPolynomialGrowth) :
    ∃ H : Subgroup G, H.FiniteIndex ∧ ∃ f : H →* Multiplicative ℤ,
      Function.Surjective f ∧ Group.FG f.ker ∧ Infinite f.ker := by
  classical
  have : Infinite G := ⟨fun _ => hn P.hasPolynomialGrowth_of_finite⟩
  have : Group.FG G := P.fg
  obtain ⟨H, hi, f, hf⟩ := virtualZ P h
  obtain ⟨n, ⟨Q⟩⟩ := Group.fg_iff_nonempty_finite_generators.mp (inferInstance : Group.FG H)
  obtain ⟨C, hc⟩ := P.exists_wordLength_le_mul_of_monoidHom Q H.subtype
  have hp (L : ℕ) : ∃ m : ℕ, Q.growth (L * 4 ^ m) < (4 ^ 17) ^ m := by
    obtain ⟨m, hm⟩ := packing P h (C * L)
    refine ⟨m, lt_of_le_of_lt ?_ hm⟩
    rw [← card_ball, ← card_ball, ← card_image_of_injective _ H.subtype_injective, mul_assoc]
    apply card_le_card
    intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    exact (mem_ball P).mpr ((hc y).trans (Nat.mul_le_mul_left _ ((mem_ball Q).mp hy)))
  refine ⟨H, hi, f, hf, kernel_fg Q f hp hf, ⟨fun hfin => ?_⟩⟩
  obtain ⟨t, ht⟩ := hf (ofAdd 1)
  have hz : (zpowers t).FiniteIndex := by
    apply finiteIndex_iff_finite_quotient.mpr
    apply Finite.of_surjective (fun k : f.ker => (k.val : H ⧸ zpowers t))
    intro q
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    have hk : x * (t ^ (f x).toAdd)⁻¹ ∈ f.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, map_zpow, ht, ← ofAdd_zsmul, zsmul_eq_mul,
        mul_one, Int.cast_id, ofAdd_toAdd, mul_inv_cancel]
    exact ⟨⟨_, hk⟩, QuotientGroup.mk_mul_of_mem _ ((zpowers t).inv_mem
      (mem_zpowers_iff.mpr ⟨_, rfl⟩))⟩
  let J := (zpowers t).map H.subtype
  have hJ : J.FiniteIndex := ⟨by rw [index_map_subtype]; exact mul_ne_zero hz.1 hi.1⟩
  have : IsCyclic J := isCyclic_of_surjective _ (H.subtype.subgroupMap_surjective (zpowers t))
  exact hn (MathlibExt.GroupTheory.PolynomialGrowthWanted.hasPolynomialGrowth_of_virtuallyNilpotent
    P J hJ inferInstance)

end MathlibExt.Probability.CayleyBonds
