/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import MathlibExt.Combinatorics.VanDerWaerdenThreeKErdosProblem721Defs
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Combinatorics.Additive.AP.Three.Behrend
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-!
# A lower bound for the van der Waerden numbers `W(3, k)` (Erdős Problem 721)

The van der Waerden number `W(3, k)` is the least `n` such that every red/blue colouring of
`{1, …, n}` has a red `3`-term or a blue `k`-term arithmetic progression. Bounds on it are stated
through `ForcesThreeK`.

## Main results

* `exists_eventually_not_forcesThreeK_of_lt_exp_log_sq`: for some constant `c > 0` and all large
  `k`, no `N < exp (c * (log k) ^ 2)` forces `W(3, k)`.
* `vanDerWaerdenThreeSuperpolynomial_holds`: the same for
  `N < exp (c * (log k) ^ (4 / 3) / (log (log k)) ^ (1 / 3))`.

Source: T. F. Bloom, Erdős Problems, Problem #721, https://www.erdosproblems.com/721 (status
SOLVED). UnsolvedMath record UM-30006993 (`EP-721`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.VanDerWaerdenThreeKErdosProblem721Wanted

open Finset

variable {q D : ℕ}

/-! ### Boxes of residues -/

/-- The residues modulo `q` whose representative closest to `0` has absolute value at most `r`. -/
private def nearZero (q r : ℕ) [NeZero q] : Finset (ZMod q) := {x | x.valMinAbs.natAbs ≤ r}

/-- The vectors of residues modulo `q` all of whose coordinates lie in `nearZero q r`. -/
private def box (D q r : ℕ) [NeZero q] : Finset (Fin D → ZMod q) :=
  Fintype.piFinset fun _ => nearZero q r

private lemma mem_nearZero [NeZero q] {r : ℕ} {x : ZMod q} :
    x ∈ nearZero q r ↔ x.valMinAbs.natAbs ≤ r := by
  simp [nearZero]

private lemma mem_box [NeZero q] {r : ℕ} {x : Fin D → ZMod q} :
    x ∈ box D q r ↔ ∀ i, x i ∈ nearZero q r := Fintype.mem_piFinset

private lemma add_mem_box [NeZero q] {r s : ℕ} {x y : Fin D → ZMod q} (hx : x ∈ box D q r)
    (hy : y ∈ box D q s) : x + y ∈ box D q (r + s) := by
  refine mem_box.2 fun i => mem_nearZero.2 ?_
  have h₁ := mem_nearZero.1 (mem_box.1 hx i)
  have h₂ := mem_nearZero.1 (mem_box.1 hy i)
  exact (ZMod.natAbs_valMinAbs_add_le _ _).trans ((Int.natAbs_add_le _ _).trans (by omega))

private lemma sub_mem_box [NeZero q] {r s : ℕ} {x y : Fin D → ZMod q} (hx : x ∈ box D q r)
    (hy : y ∈ box D q s) : x - y ∈ box D q (r + s) := by
  rw [sub_eq_add_neg]
  refine add_mem_box hx (mem_box.2 fun i => mem_nearZero.2 ?_)
  rw [Pi.neg_apply, ZMod.natAbs_valMinAbs_neg]
  exact mem_nearZero.1 (mem_box.1 hy i)

private lemma card_box [NeZero q] {r : ℕ} (hr : 2 * r + 1 ≤ q) :
    #(box D q r) = (2 * r + 1) ^ D := by
  have hval : ∀ a : ℤ, -(r : ℤ) ≤ a → a ≤ r → (a : ZMod q).valMinAbs = a := fun a h₁ h₂ =>
    (ZMod.valMinAbs_spec _ _).2 ⟨rfl, Set.mem_Ioc.2 (by omega)⟩
  have h : nearZero q r = (Icc (-(r : ℤ)) r).image fun a : ℤ => (a : ZMod q) := by
    ext x
    rw [mem_nearZero, mem_image]
    constructor
    · exact fun hx => ⟨x.valMinAbs, mem_Icc.2 (by omega), ZMod.coe_valMinAbs x⟩
    · rintro ⟨a, ha, rfl⟩
      rw [mem_Icc] at ha
      rw [hval a ha.1 ha.2]
      omega
  rw [box, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin, h, card_image_of_injOn,
    Int.card_Icc, show ((r : ℤ) + 1 - -r).toNat = 2 * r + 1 by omega]
  intro a ha b hb hab
  rw [coe_Icc, Set.mem_Icc] at ha hb
  rw [← hval a ha.1 ha.2, ← hval b hb.1 hb.2]
  exact congrArg _ hab

/-! ### Multiples of a vector that fall in a small box -/

/-- An exponential sum over an initial interval is large at a frequency close to `0`. -/
private lemma half_le_norm_sum [NeZero q] {H r : ℕ} (hr : 6 * H * r ≤ q) {x : ZMod q}
    (hx : x ∈ nearZero q r) :
    (H : ℝ) / 2 ≤ ‖∑ a : Fin H, ZMod.stdAddChar (((a : ℕ) : ZMod q) * x)‖ := by
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have key : ∀ a : Fin H, (1 : ℝ) / 2 ≤ (ZMod.stdAddChar (((a : ℕ) : ZMod q) * x)).re := by
    intro a
    have h₁ : ((a : ℕ) : ZMod q) * x = (((a : ℕ) * x.valMinAbs : ℤ) : ZMod q) := by
      rw [Int.cast_mul, ZMod.coe_valMinAbs, Int.cast_natCast]
    have h₂ : 2 * (Real.pi : ℂ) * Complex.I * (((a : ℕ) * x.valMinAbs : ℤ) : ℂ) / (q : ℂ)
        = ((2 * Real.pi * (((a : ℕ) * x.valMinAbs : ℤ) : ℝ) / q : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    have h₃ : |(((a : ℕ) * x.valMinAbs : ℤ) : ℝ)| * 6 ≤ q := by
      have h₄ : |((a : ℕ) * x.valMinAbs : ℤ)| * 6 ≤ q := by
        rw [abs_mul, Int.abs_eq_natAbs x.valMinAbs, Nat.abs_cast]
        exact_mod_cast (by nlinarith [Nat.mul_le_mul a.2.le (mem_nearZero.1 hx)] :
          (a : ℕ) * x.valMinAbs.natAbs * 6 ≤ q)
      exact_mod_cast h₄
    rw [h₁, ZMod.stdAddChar_coe, h₂, Complex.exp_ofReal_mul_I_re, ← Real.cos_abs,
      ← Real.cos_pi_div_three]
    apply Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos])
    rw [abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi), abs_of_pos hq,
      div_le_iff₀ hq]
    nlinarith [Real.pi_pos]
  calc (H : ℝ) / 2 = ∑ _a : Fin H, (1 : ℝ) / 2 := by simp [div_eq_mul_inv]
    _ ≤ ∑ a : Fin H, (ZMod.stdAddChar (((a : ℕ) : ZMod q) * x)).re := sum_le_sum fun a _ => key a
    _ = (∑ a : Fin H, ZMod.stdAddChar (((a : ℕ) : ZMod q) * x)).re := (Complex.re_sum _ _).symm
    _ ≤ _ := Complex.re_le_norm _

/-- Parseval's identity for an exponential sum with distinct frequencies. -/
private lemma sum_norm_sq_eq [NeZero q] {ι : Type*} [Fintype ι] (v : ι → ZMod q)
    (hv : Function.Injective v) :
    ∑ t : ZMod q, ‖∑ h, ZMod.stdAddChar (t * v h)‖ ^ 2 = q * Fintype.card ι := by
  classical
  have h₁ : ∀ t : ZMod q, ((‖∑ h, ZMod.stdAddChar (t * v h)‖ ^ 2 : ℝ) : ℂ)
      = ∑ h, ∑ h', ZMod.stdAddChar (t * (v h - v h')) := fun t => by
    rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, sum_mul_sum]
    refine sum_congr rfl fun h _ => sum_congr rfl fun h' _ => ?_
    rw [mul_sub, sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_neg_eq_conj]
  have h₂ : ∀ h, ∑ t : ZMod q, ∑ h', ZMod.stdAddChar (t * (v h - v h')) = (q : ℂ) := fun h => by
    rw [sum_comm]
    simp_rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar q), sub_eq_zero, hv.eq_iff]
    simp [ZMod.card]
  have h₃ : ((∑ t : ZMod q, ‖∑ h, ZMod.stdAddChar (t * v h)‖ ^ 2 : ℝ) : ℂ)
      = ((q * Fintype.card ι : ℝ) : ℂ) := by
    simp_rw [Complex.ofReal_sum, h₁]
    rw [sum_comm]
    simp [h₂, mul_comm]
  exact_mod_cast h₃

/-- The combinations `∑ l, h l * j l` with coefficients `0 ≤ h l < H` are pairwise distinct. -/
private def DistinctSums (H : ℕ) {m : ℕ} (j : Fin m → ZMod q) : Prop :=
  Function.Injective fun h : Fin m → Fin H => ∑ l, ((h l : ℕ) : ZMod q) * j l

/-- If a tuple `j` has distinct sums, then few residues `t` have all products `j l * t` close
to `0`. -/
private lemma card_mul_pow_le [NeZero q] {m H r : ℕ} (hr : 6 * H * r ≤ q) {j : Fin m → ZMod q}
    (hj : DistinctSums H j) :
    #{t : ZMod q | ∀ l, j l * t ∈ nearZero q r} * H ^ m ≤ 4 ^ m * q := by
  set T : Finset (ZMod q) := {t | ∀ l, j l * t ∈ nearZero q r} with hT
  set F : ZMod q → ℂ := fun t => ∑ h : Fin m → Fin H,
    ZMod.stdAddChar (t * ∑ l, ((h l : ℕ) : ZMod q) * j l) with hF
  have hprod : ∀ t, F t = ∏ l, ∑ a : Fin H, ZMod.stdAddChar (((a : ℕ) : ZMod q) * (j l * t)) := by
    intro t
    rw [prod_univ_sum, Fintype.piFinset_univ]
    refine sum_congr rfl fun h _ => ?_
    rw [mul_sum]
    refine (map_prod (ZMod.stdAddChar (N := q)).toMonoidHom
      (fun l => Multiplicative.ofAdd (t * (((h l : ℕ) : ZMod q) * j l))) univ).trans
      (prod_congr rfl fun l _ => ?_)
    simp only [AddChar.toMonoidHom_apply, toAdd_ofAdd]
    congr 1
    ring
  have hlow : ∀ t ∈ T, ((H : ℝ) * H / 4) ^ m ≤ ‖F t‖ ^ 2 := by
    intro t ht
    calc ((H : ℝ) * H / 4) ^ m = ∏ _l : Fin m, ((H : ℝ) / 2) ^ 2 := by
          rw [prod_const, card_univ, Fintype.card_fin]
          ring
      _ ≤ _ := by
          rw [hprod t, norm_prod, ← prod_pow]
          gcongr with l
          exact half_le_norm_sum hr ((mem_filter.1 ht).2 l)
  have h₁ : (#T : ℝ) * ((H : ℝ) * H / 4) ^ m ≤ q * H ^ m := by
    calc (#T : ℝ) * ((H : ℝ) * H / 4) ^ m = ∑ t ∈ T, ((H : ℝ) * H / 4) ^ m := by simp
      _ ≤ ∑ t ∈ T, ‖F t‖ ^ 2 := sum_le_sum hlow
      _ ≤ ∑ t, ‖F t‖ ^ 2 :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by positivity
      _ = q * H ^ m := by
          rw [sum_norm_sq_eq _ hj]
          simp
  rcases Nat.eq_zero_or_pos (H ^ m) with h₀ | h₀
  · simp [h₀]
  · rw [div_pow, mul_pow, mul_div_assoc', div_le_iff₀ (by positivity)] at h₁
    have h₂ : #T * H ^ m * H ^ m ≤ 4 ^ m * q * H ^ m := by
      exact_mod_cast (by linarith : (#T : ℝ) * H ^ m * H ^ m ≤ 4 ^ m * q * H ^ m)
    exact Nat.le_of_mul_le_mul_right h₂ h₀

open scoped Classical in
/-- A tuple with distinct sums loses this property on adding one more entry only for few choices of
that entry. -/
private lemma card_not_distinctSums_cons_le [Fact q.Prime] {H m : ℕ} (hH : H ≤ q)
    {j : Fin m → ZMod q} (hj : DistinctSums H j) :
    #{x | ¬ DistinctSums H (Fin.cons x j : Fin (m + 1) → ZMod q)} ≤ H ^ (2 * (m + 1)) := by
  set s : (Fin (m + 1) → Fin H) → ZMod q := fun h => ∑ l : Fin m, ((h l.succ : ℕ) : ZMod q) * j l
    with hs
  have hsub : ({x | ¬ DistinctSums H (Fin.cons x j : Fin (m + 1) → ZMod q)} : Finset (ZMod q))
      ⊆ (univ : Finset ((Fin (m + 1) → Fin H) × (Fin (m + 1) → Fin H))).image fun p =>
        (s p.2 - s p.1) / (((p.1 0 : ℕ) : ZMod q) - ((p.2 0 : ℕ) : ZMod q)) := by
    intro x hx
    obtain ⟨h, h', heq, hne⟩ := Function.not_injective_iff.1 (mem_filter.1 hx).2
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ] at heq
    have h₀ : ((h 0 : ℕ) : ZMod q) - ((h' 0 : ℕ) : ZMod q) ≠ 0 := by
      refine sub_ne_zero.2 fun h₀ => hne ?_
      rw [h₀] at heq
      rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt ((h 0).2.trans_le hH),
        Nat.mod_eq_of_lt ((h' 0).2.trans_le hH)] at h₀
      have h₁ : (fun l : Fin m => h l.succ) = fun l => h' l.succ := hj (add_left_cancel heq)
      exact funext (Fin.cases (Fin.ext h₀) fun l => congrFun h₁ l)
    refine mem_image.2 ⟨(h, h'), mem_univ _, (div_eq_iff h₀).2 ?_⟩
    simp only [hs]
    linear_combination -heq
  refine (card_le_card hsub).trans (card_image_le.trans (le_of_eq ?_))
  rw [card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  ring

open scoped Classical in
/-- A set of residues of size much larger than `H ^ (2 * M)` contains many tuples with distinct
sums. -/
private lemma pow_le_card_tuples [Fact q.Prime] {H M : ℕ} (hH : H ≤ q) (J : Finset (ZMod q)) :
    ∀ m ≤ M, (#J - H ^ (2 * M)) ^ m ≤
      #{j ∈ Fintype.piFinset fun _ : Fin m => J | DistinctSums H j} := by
  intro m
  induction m with
  | zero =>
    intro _
    rw [pow_zero, Nat.one_le_iff_ne_zero, Finset.card_ne_zero]
    exact ⟨default, mem_filter.2 ⟨Fintype.mem_piFinset.2 fun l => l.elim0,
      Function.injective_of_subsingleton _⟩⟩
  | succ m ih =>
    intro hm
    set A := ({j ∈ Fintype.piFinset fun _ : Fin m => J | DistinctSums H j} :
      Finset (Fin m → ZMod q)) with hA
    set B : (Fin m → ZMod q) → Finset (ZMod q) := fun j =>
      {x ∈ J | DistinctSums H (Fin.cons x j : Fin (m + 1) → ZMod q)} with hB
    have hBcard : ∀ j ∈ A, #J - H ^ (2 * M) ≤ #(B j) := by
      intro j hj
      have h₁ : #{x ∈ J | ¬ DistinctSums H (Fin.cons x j : Fin (m + 1) → ZMod q)}
          ≤ H ^ (2 * M) := by
        refine (card_le_card (filter_subset_filter _ (subset_univ J))).trans
          ((card_not_distinctSums_cons_le hH (mem_filter.1 hj).2).trans ?_)
        rcases Nat.eq_zero_or_pos H with rfl | h₀
        · simp
        · exact Nat.pow_le_pow_right h₀ (by omega)
      have h₂ := card_filter_add_card_filter_not (s := J)
        (fun x => DistinctSums H (Fin.cons x j : Fin (m + 1) → ZMod q))
      simp only [hB]
      omega
    calc (#J - H ^ (2 * M)) ^ (m + 1) = (#J - H ^ (2 * M)) ^ m * (#J - H ^ (2 * M)) := pow_succ _ _
      _ ≤ #A * (#J - H ^ (2 * M)) := by
          gcongr
          exact ih (by omega)
      _ ≤ ∑ j ∈ A, #(B j) := by
          rw [← smul_eq_mul]
          exact card_nsmul_le_sum _ _ _ hBcard
      _ = #(A.sigma B) := (card_sigma _ _).symm
      _ ≤ _ := by
          refine card_le_card_of_injOn (fun p => Fin.cons p.2 p.1) (fun p hp => ?_) ?_
          · obtain ⟨hp₁, hp₂⟩ := mem_sigma.1 hp
            have hp₁ := Fintype.mem_piFinset.1 (mem_filter.1 hp₁).1
            have hp₂ := mem_filter.1 hp₂
            exact mem_filter.2 ⟨Fintype.mem_piFinset.2 (Fin.cases hp₂.1 hp₁), hp₂.2⟩
          · rintro ⟨j, x⟩ _ ⟨j', x'⟩ _ h
            obtain ⟨rfl, rfl⟩ := Fin.cons_injective2 h
            rfl

/-- Few vectors `α` have many multiples `i • α` with `i < k` in a small box. -/
private lemma card_mul_le_of_multiples [Fact q.Prime] {m H r k : ℕ} (hH : H ≤ q)
    (hr : 6 * H * r ≤ q) (hk : k ≤ q) (L : ℕ) :
    #{α : Fin D → ZMod q | L ≤ #{i ∈ range k | i • α ∈ box D q r}}
      * ((L - H ^ (2 * m)) ^ m * (H ^ m) ^ D) ≤ k ^ m * (4 ^ m * q) ^ D := by
  classical
  set K : Finset (ZMod q) := (range k).image fun i : ℕ => (i : ZMod q) with hK
  set J : (Fin D → ZMod q) → Finset (ZMod q) := fun α => {x ∈ K | x • α ∈ box D q r} with hJ
  have hJcard : ∀ α, #{i ∈ range k | i • α ∈ box D q r} = #(J α) := by
    intro α
    simp only [hJ, hK]
    rw [filter_image, card_image_of_injOn]
    · simp only [Nat.cast_smul_eq_nsmul]
    · intro a ha b hb hab
      have ha := (mem_range.1 (mem_filter.1 ha).1).trans_le hk
      have hb := (mem_range.1 (mem_filter.1 hb).1).trans_le hk
      have hab := (ZMod.natCast_eq_natCast_iff' _ _ _).1 hab
      rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hab
  set W : Finset (Fin m → ZMod q) :=
    {j ∈ Fintype.piFinset fun _ : Fin m => K | DistinctSums H j} with hW
  have hWcard : #W ≤ k ^ m := by
    refine (card_filter_le _ _).trans ?_
    rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin]
    exact Nat.pow_le_pow_left (card_image_le.trans (card_range k).le) m
  have hlow : #{α : Fin D → ZMod q | L ≤ #(J α)} * (L - H ^ (2 * m)) ^ m
      ≤ ∑ α : Fin D → ZMod q, #{j ∈ W | ∀ l, j l ∈ J α} := by
    refine le_trans ?_ (sum_le_sum_of_subset (subset_univ {α : Fin D → ZMod q | L ≤ #(J α)}))
    rw [← smul_eq_mul]
    refine card_nsmul_le_sum _ _ _ fun α hα => ?_
    calc (L - H ^ (2 * m)) ^ m ≤ (#(J α) - H ^ (2 * m)) ^ m :=
          Nat.pow_le_pow_left (Nat.sub_le_sub_right (mem_filter.1 hα).2 _) m
      _ ≤ _ := pow_le_card_tuples hH (J α) m le_rfl
      _ ≤ _ := by
          refine card_le_card fun j hj => ?_
          obtain ⟨hj₁, hj₂⟩ := mem_filter.1 hj
          have hj₁ := Fintype.mem_piFinset.1 hj₁
          exact mem_filter.2 ⟨mem_filter.2
            ⟨Fintype.mem_piFinset.2 fun l => (mem_filter.1 (hj₁ l)).1, hj₂⟩, hj₁⟩
  have hup : ∀ j ∈ W, #{α : Fin D → ZMod q | ∀ l, j l ∈ J α} * (H ^ m) ^ D
      ≤ (4 ^ m * q) ^ D := by
    intro j hj
    have h₁ : #{α : Fin D → ZMod q | ∀ l, j l ∈ J α}
        ≤ #(Fintype.piFinset fun _ : Fin D => {t : ZMod q | ∀ l, j l * t ∈ nearZero q r}) :=
      card_le_card fun α hα => Fintype.mem_piFinset.2 fun i => mem_filter.2 ⟨mem_univ _, fun l =>
        mem_box.1 (mem_filter.1 ((mem_filter.1 hα).2 l)).2 i⟩
    rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin] at h₁
    refine (Nat.mul_le_mul_right _ h₁).trans ?_
    rw [← mul_pow]
    exact Nat.pow_le_pow_left (card_mul_pow_le hr (mem_filter.1 hj).2) D
  simp_rw [hJcard]
  calc #{α : Fin D → ZMod q | L ≤ #(J α)} * ((L - H ^ (2 * m)) ^ m * (H ^ m) ^ D)
      = #{α : Fin D → ZMod q | L ≤ #(J α)} * (L - H ^ (2 * m)) ^ m * (H ^ m) ^ D := by ring
    _ ≤ (∑ α : Fin D → ZMod q, #{j ∈ W | ∀ l, j l ∈ J α}) * (H ^ m) ^ D :=
        Nat.mul_le_mul_right _ hlow
    _ = ∑ j ∈ W, #{α : Fin D → ZMod q | ∀ l, j l ∈ J α} * (H ^ m) ^ D := by
        rw [← sum_mul]
        exact congrArg (· * _) (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
          (fun (α : Fin D → ZMod q) (j : Fin m → ZMod q) => ∀ l, j l ∈ J α))
    _ ≤ #W * (4 ^ m * q) ^ D := by
        rw [← smul_eq_mul]
        exact sum_le_card_nsmul _ _ _ hup
    _ ≤ _ := Nat.mul_le_mul_right _ hWcard

/-- Some vector `θ` has the property that, for every `0 < d ≤ N`, few of the multiples
`i • (d • θ)` with `i < k` lie in a small box. -/
private lemma exists_frequency [Fact q.Prime] {m H r k N L : ℕ} (hH : H ≤ q) (hr : 6 * H * r ≤ q)
    (hk : k ≤ q) (hN : N < q)
    (h : N * (k ^ m * (4 ^ m) ^ D) < (L - H ^ (2 * m)) ^ m * (H ^ m) ^ D) :
    ∃ θ : Fin D → ZMod q, ∀ d, 0 < d → d ≤ N → #{i ∈ range k | i • d • θ ∈ box D q r} < L := by
  classical
  by_contra! hcon
  set bad : Finset (Fin D → ZMod q) := {α | L ≤ #{i ∈ range k | i • α ∈ box D q r}} with hbad
  have hq : 0 < q ^ D := pow_pos (Fact.out : q.Prime).pos D
  have h₁ : q ^ D ≤ N * #bad := by
    calc q ^ D = #(univ : Finset (Fin D → ZMod q)) := by simp [ZMod.card]
      _ ≤ #((Icc 1 N).biUnion fun d => {θ : Fin D → ZMod q | d • θ ∈ bad}) := by
          refine card_le_card fun θ _ => ?_
          obtain ⟨d, hd, hdN, hle⟩ := hcon θ
          exact mem_biUnion.2 ⟨d, mem_Icc.2 ⟨hd, hdN⟩, by simpa [hbad] using hle⟩
      _ ≤ #(Icc 1 N) * #bad := card_biUnion_le_card_mul _ _ _ fun d hd => by
          rw [mem_Icc] at hd
          have hd₀ : (d : ZMod q) ≠ 0 := by
            rw [Ne, ZMod.natCast_eq_zero_iff]
            exact Nat.not_dvd_of_pos_of_lt hd.1 (hd.2.trans_lt hN)
          refine card_le_card_of_injOn (d • ·) (fun θ hθ => (mem_filter.1 hθ).2) ?_
          intro θ _ θ' _ hθ
          refine funext fun i => mul_left_cancel₀ hd₀ ?_
          simpa [nsmul_eq_mul] using congrFun hθ i
      _ = N * #bad := by simp
  have h₂ : q ^ D * ((L - H ^ (2 * m)) ^ m * (H ^ m) ^ D)
      ≤ q ^ D * (N * (k ^ m * (4 ^ m) ^ D)) := by
    calc q ^ D * ((L - H ^ (2 * m)) ^ m * (H ^ m) ^ D)
        ≤ N * #bad * ((L - H ^ (2 * m)) ^ m * (H ^ m) ^ D) := Nat.mul_le_mul_right _ h₁
      _ = N * (#bad * ((L - H ^ (2 * m)) ^ m * (H ^ m) ^ D)) := by ring
      _ ≤ N * (k ^ m * (4 ^ m * q) ^ D) :=
          Nat.mul_le_mul_left _ (card_mul_le_of_multiples hH hr hk L)
      _ = _ := by rw [mul_pow (4 ^ m) q D]; ring
  exact (Nat.le_of_mul_le_mul_left h₂ hq).not_gt h

/-! ### Boxes around the points of a progression -/

/-- If few multiples `i • δ` with `i < k` lie in a box, then many centres `x` have a point of the
progression `y + i • δ`, `i < k`, in the box around them. -/
private lemma mul_pow_le_card_centres [NeZero q] {r k L : ℕ} (hr : 2 * r + 1 ≤ q)
    (y δ : Fin D → ZMod q) (h : #{i ∈ range k | i • δ ∈ box D q (2 * r)} ≤ L) :
    k * (2 * r + 1) ^ D ≤ L * #{x | ∃ i < k, y + i • δ - x ∈ box D q r} := by
  classical
  have hbox : ∀ i ∈ range k, (2 * r + 1) ^ D ≤ #{x | y + i • δ - x ∈ box D q r} := fun i _ =>
    (card_box hr).ge.trans (card_le_card_of_injOn (fun x => y + i • δ - x) (by
      intro x hx
      simpa using hx) sub_right_injective.injOn)
  have hmult : ∀ x, #{i ∈ range k | y + i • δ - x ∈ box D q r} ≤ L := by
    intro x
    rcases ({i ∈ range k | y + i • δ - x ∈ box D q r} : Finset ℕ).eq_empty_or_nonempty with h₀ | h₀
    · exact h₀ ▸ Nat.zero_le L
    · refine le_trans ?_ h
      have hmin := mem_filter.1 (min'_mem _ h₀)
      set i₀ := min' _ h₀ with hi₀
      have hle : ∀ i ∈ ({i ∈ range k | y + i • δ - x ∈ box D q r} : Finset ℕ), i₀ ≤ i :=
        fun i hi => min'_le _ _ hi
      refine card_le_card_of_injOn (· - i₀) (fun i hi => ?_) fun i hi i' hi' hii => ?_
      · have hi' := mem_filter.1 hi
        refine mem_filter.2 ⟨mem_range.2 ((Nat.sub_le _ _).trans_lt (mem_range.1 hi'.1)), ?_⟩
        have h₁ : (i - i₀) • δ = y + i • δ - x - (y + i₀ • δ - x) := by
          obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le (hle i hi)
          rw [Nat.add_sub_cancel_left, add_smul]
          abel
        rw [h₁, two_mul]
        exact sub_mem_box hi'.2 hmin.2
      · have := hle i hi
        have := hle i' hi'
        simp only at hii
        omega
  calc k * (2 * r + 1) ^ D = #(range k) • (2 * r + 1) ^ D := by simp
    _ ≤ ∑ i ∈ range k, #{x | y + i • δ - x ∈ box D q r} := card_nsmul_le_sum _ _ _ hbox
    _ = ∑ x, #{i ∈ range k | y + i • δ - x ∈ box D q r} :=
        (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
          fun (x : Fin D → ZMod q) (i : ℕ) => y + i • δ - x ∈ box D q r).symm
    _ = ∑ x ∈ {x | ∃ i < k, y + i • δ - x ∈ box D q r},
          #{i ∈ range k | y + i • δ - x ∈ box D q r} := by
        refine (sum_subset (subset_univ _) fun x _ hx => card_eq_zero.2 ?_).symm
        exact filter_eq_empty_iff.2 fun i hi hcon =>
          hx (mem_filter.2 ⟨mem_univ _, i, mem_range.1 hi, hcon⟩)
    _ ≤ #{x | ∃ i < k, y + i • δ - x ∈ box D q r} • L :=
        sum_le_card_nsmul _ _ _ fun x _ => hmult x
    _ = _ := mul_comm _ _

/-! ### Choice of the centres -/

/-- Among all choices of `M` centres (with labels in `Ω`), few satisfy a given second-order
relation `x₁ - 2 x₂ + x₃ ≈ 0` between three centres that do not all have the same index. -/
private lemma card_relation_mul_le [Fact q.Prime] (hq : q ≠ 2) {r M : ℕ} (hr : 2 * r + 1 ≤ q)
    {Ω : Type*} [Fintype Ω] {j₁ j₂ j₃ : Fin M} (h : ¬ (j₁ = j₂ ∧ j₂ = j₃)) :
    #{ω : Fin M → (Fin D → ZMod q) × Ω | (ω j₁).1 + (ω j₃).1 - 2 • (ω j₂).1 ∈ box D q r} * q ^ D
      ≤ (2 * r + 1) ^ D * Fintype.card (Fin M → (Fin D → ZMod q) × Ω) := by
  classical
  set f : (Fin M → (Fin D → ZMod q) × Ω) → Fin D → ZMod q :=
    fun ω => (ω j₁).1 + (ω j₃).1 - 2 • (ω j₂).1 with hf
  -- `T j g` translates the centre with index `j` by `g`.
  let T : Fin M → (Fin D → ZMod q) → (Fin M → (Fin D → ZMod q) × Ω) →
      Fin M → (Fin D → ZMod q) × Ω := fun j g ω => Function.update ω j ((ω j).1 + g, (ω j).2)
  have hT : ∀ j g, Function.LeftInverse (T j g) (T j (-g)) := fun j g ω => by simp [T]
  obtain ⟨j, φ, hφ, hTf⟩ : ∃ (j : Fin M) (φ : (Fin D → ZMod q) → Fin D → ZMod q),
      φ.Injective ∧ ∀ g ω, f (T j g ω) = f ω + φ g := by
    by_cases h₁₂ : j₁ = j₂
    · subst h₁₂
      refine ⟨j₃, id, Function.injective_id, fun g ω => ?_⟩
      have h₁₃ : j₁ ≠ j₃ := fun h₁₃ => h ⟨rfl, h₁₃⟩
      simp only [hf, T, Function.update_self, Function.update_of_ne h₁₃, id]
      abel
    · by_cases h₂₃ : j₂ = j₃
      · subst h₂₃
        refine ⟨j₁, id, Function.injective_id, fun g ω => ?_⟩
        simp only [hf, T, Function.update_self, Function.update_of_ne (Ne.symm h₁₂), id]
        abel
      · refine ⟨j₂, fun g => -(2 • g), fun g g' hg => funext fun i => ?_, fun g ω => ?_⟩
        · have h₂ : (2 : ZMod q) ≠ 0 := by
            rw [← Nat.cast_two, Ne, ZMod.natCast_eq_zero_iff]
            exact fun h₀ => hq ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1 h₀)
          refine mul_left_cancel₀ h₂ ?_
          simpa [nsmul_eq_mul] using congrFun hg i
        · simp only [hf, T, Function.update_self, Function.update_of_ne h₁₂,
            Function.update_of_ne (Ne.symm h₂₃), smul_add]
          abel
  have h₁ : ∀ g, #{ω | f ω ∈ box D q r} ≤ #{ω | f ω + φ g ∈ box D q r} := fun g => by
    refine card_le_card_of_injOn (T j (-g)) (fun ω hω => ?_) (hT j g).injective.injOn
    refine mem_filter.2 ⟨mem_univ _, ?_⟩
    rw [← hTf, hT j g ω]
    exact (mem_filter.1 hω).2
  have h₂ : ∀ ω, #{g | f ω + φ g ∈ box D q r} ≤ (2 * r + 1) ^ D := fun ω =>
    (card_le_card_of_injOn (fun g => f ω + φ g) (fun g hg => (mem_filter.1 hg).2)
      ((add_right_injective _).comp hφ).injOn).trans (card_box hr).le
  calc #{ω | f ω ∈ box D q r} * q ^ D = ∑ _g : Fin D → ZMod q, #{ω | f ω ∈ box D q r} := by
        simp [ZMod.card, mul_comm]
    _ ≤ ∑ g : Fin D → ZMod q, #{ω | f ω + φ g ∈ box D q r} := sum_le_sum fun g _ => h₁ g
    _ = ∑ ω, #{g | f ω + φ g ∈ box D q r} :=
        sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
          fun (g : Fin D → ZMod q) (ω : Fin M → (Fin D → ZMod q) × Ω) => f ω + φ g ∈ box D q r
    _ ≤ ∑ _ω : Fin M → (Fin D → ZMod q) × Ω, (2 * r + 1) ^ D := sum_le_sum fun ω _ => h₂ ω
    _ = _ := by rw [sum_const, card_univ, smul_eq_mul, mul_comm]

/-- Union bound: some choice of `M` elements of `Ω` meets every large set `Hit p` and avoids every
rare event `Rel i`. -/
private lemma exists_selection {Ω ι κ : Type*} [Fintype Ω] {M h B Q : ℕ}
    {P : Finset ι} {Hit : ι → Finset Ω} {I : Finset κ} {Rel : κ → Finset (Fin M → Ω)}
    (hHit : ∀ p ∈ P, h ≤ #(Hit p)) (hRel : ∀ i ∈ I, #(Rel i) * Q ≤ B)
    (hlt : #P * (Fintype.card Ω - h) ^ M * Q + #I * B < Fintype.card Ω ^ M * Q) :
    ∃ ω : Fin M → Ω, (∀ p ∈ P, ∃ j, ω j ∈ Hit p) ∧ ∀ i ∈ I, ω ∉ Rel i := by
  classical
  by_contra! hcon
  set Miss : ι → Finset (Fin M → Ω) := fun p => Fintype.piFinset fun _ => (Hit p)ᶜ with hMiss
  have h₁ : Fintype.card Ω ^ M ≤ #(P.biUnion Miss) + #(I.biUnion Rel) := by
    calc Fintype.card Ω ^ M = #(univ : Finset (Fin M → Ω)) := by simp
      _ ≤ #(P.biUnion Miss ∪ I.biUnion Rel) := card_le_card fun ω _ => by
          by_cases hω : ∀ p ∈ P, ∃ j, ω j ∈ Hit p
          · obtain ⟨i, hi, hωi⟩ := hcon ω hω
            exact mem_union_right _ (mem_biUnion.2 ⟨i, hi, hωi⟩)
          · push Not at hω
            obtain ⟨p, hp, hωp⟩ := hω
            exact mem_union_left _ (mem_biUnion.2
              ⟨p, hp, Fintype.mem_piFinset.2 fun j => mem_compl.2 (hωp j)⟩)
      _ ≤ _ := card_union_le _ _
  have h₂ : #(P.biUnion Miss) ≤ #P * (Fintype.card Ω - h) ^ M :=
    card_biUnion_le_card_mul _ _ _ fun p hp => by
      rw [hMiss, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin, card_compl]
      exact Nat.pow_le_pow_left (Nat.sub_le_sub_left (hHit p hp) _) M
  have h₃ : #(I.biUnion Rel) * Q ≤ #I * B := by
    calc #(I.biUnion Rel) * Q ≤ (∑ i ∈ I, #(Rel i)) * Q := Nat.mul_le_mul_right _ card_biUnion_le
      _ = ∑ i ∈ I, #(Rel i) * Q := sum_mul _ _ _
      _ ≤ _ := by
          rw [← smul_eq_mul]
          exact sum_le_card_nsmul _ _ _ hRel
  refine hlt.not_ge ?_
  calc Fintype.card Ω ^ M * Q ≤ (#(P.biUnion Miss) + #(I.biUnion Rel)) * Q :=
        Nat.mul_le_mul_right _ h₁
    _ = #(P.biUnion Miss) * Q + #(I.biUnion Rel) * Q := add_mul _ _ _
    _ ≤ _ := Nat.add_le_add (Nat.mul_le_mul_right _ h₂) h₃

/-! ### The colouring -/

/-- The integer `n` is red for the pair `p` of a centre and a shift if `n • θ` lies in the box
around the centre and `n + N` lies in the translate of `S` by the shift. -/
private def IsRed [NeZero q] (r N : ℕ) (θ : Fin D → ZMod q) (S : Finset ℕ)
    (p : (Fin D → ZMod q) × Fin (2 * N + 1)) (n : ℕ) : Prop :=
  n • θ - p.1 ∈ box D q r ∧ ∃ σ ∈ S, n + N = p.2 + σ

open scoped Classical in
/-- A progression whose points have many centres nearby has a red point for many pairs of a centre
and a shift. -/
private lemma card_mul_card_le_card_hits [NeZero q] {r k N a d : ℕ} {θ : Fin D → ZMod q}
    {S : Finset ℕ} (hS : S ⊆ range N) (hAP : ∀ i < k, 1 ≤ a + i * d ∧ a + i * d ≤ N) :
    #{x | ∃ i < k, a • θ + i • d • θ - x ∈ box D q r} * #S
      ≤ #{p | ∃ i < k, IsRed r N θ S p (a + i * d)} := by
  have hch : ∀ x : Fin D → ZMod q, ∃ i, (∃ i < k, a • θ + i • d • θ - x ∈ box D q r) →
      i < k ∧ (a + i * d) • θ - x ∈ box D q r := by
    intro x
    by_cases hx : ∃ i < k, a • θ + i • d • θ - x ∈ box D q r
    · obtain ⟨i, hi, hix⟩ := hx
      exact ⟨i, fun _ => ⟨hi, by rwa [add_smul, mul_smul]⟩⟩
    · exact ⟨0, fun h => absurd h hx⟩
  choose i hi using hch
  rw [← card_product]
  -- the shift `a + i x * d + N - σ` is positive and at most `2 * N`
  have hlt : ∀ p ∈ ({x | ∃ i < k, a • θ + i • d • θ - x ∈ box D q r} :
      Finset (Fin D → ZMod q)) ×ˢ S,
      p.2 < N ∧ a + i p.1 * d ≤ N := fun p hp => by
    rw [mem_product, mem_filter] at hp
    exact ⟨mem_range.1 (hS hp.2), (hAP _ (hi _ hp.1.2).1).2⟩
  refine card_le_card_of_injOn
    (fun p => (p.1, Fin.ofNat (2 * N + 1) (a + i p.1 * d + N - p.2))) (fun p hp => ?_) ?_
  · have h₁ := hlt p hp
    rw [mem_coe, mem_product, mem_filter] at hp
    obtain ⟨hi₁, hi₂⟩ := hi p.1 hp.1.2
    refine mem_filter.2 ⟨mem_univ _, i p.1, hi₁, hi₂, p.2, hp.2, ?_⟩
    simp only [Fin.val_ofNat]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · rintro ⟨x, σ⟩ hp ⟨x', σ'⟩ hp' hpp
    have h₁ := hlt _ hp
    have h₂ := hlt _ hp'
    obtain ⟨rfl, hs⟩ := Prod.mk.inj hpp
    have h₃ := congrArg Fin.val hs
    simp only [Fin.val_ofNat] at h₁ h₂ h₃
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h₃
    exact Prod.ext rfl (by omega)

/-- If the parameters satisfy the following inequalities, then the interval `{1, …, N}` does not
force `W(3, k)`. -/
private theorem not_forcesThreeK_of_parameters [Fact q.Prime] {m H r k N L M h : ℕ} {S : Finset ℕ}
    (hS : S ⊆ range N) (hS₃ : ThreeAPFree (S : Set ℕ)) (hq : q ≠ 2) (hH : H ≤ q)
    (hr : 6 * H * (2 * r) ≤ q) (hr' : 8 * r + 1 ≤ q) (hk : k ≤ q) (hk₂ : 2 ≤ k) (hN : N < q)
    (hfreq : N * (k ^ m * (4 ^ m) ^ D) < (L - H ^ (2 * m)) ^ m * (H ^ m) ^ D)
    (hh : L * h ≤ k * (2 * r + 1) ^ D * #S)
    (hsel : (N + 1) ^ 2 * (q ^ D * (2 * N + 1) - h) ^ M * q ^ D
        + M ^ 3 * ((8 * r + 1) ^ D * (q ^ D * (2 * N + 1)) ^ M)
      < (q ^ D * (2 * N + 1)) ^ M * q ^ D) :
    ¬ ForcesThreeK N k := by
  classical
  obtain ⟨θ, hθ⟩ := exists_frequency (D := D) (m := m) hH hr hk hN hfreq
  -- progressions `p.1 + i * p.2` with `i < k` in `{1, …, N}`
  set P : Finset (ℕ × ℕ) := {p ∈ range (N + 1) ×ˢ range (N + 1) |
    0 < p.2 ∧ ∀ i < k, 1 ≤ p.1 + i * p.2 ∧ p.1 + i * p.2 ≤ N} with hP
  set I : Finset (Fin M × Fin M × Fin M) := {p | ¬ (p.1 = p.2.1 ∧ p.2.1 = p.2.2)} with hI
  have hcard : Fintype.card ((Fin D → ZMod q) × Fin (2 * N + 1)) = q ^ D * (2 * N + 1) := by
    simp [ZMod.card]
  have hHit : ∀ p ∈ P, h ≤ #{x : (Fin D → ZMod q) × Fin (2 * N + 1) |
      ∃ i < k, IsRed r N θ S x (p.1 + i * p.2)} := by
    intro p hp
    obtain ⟨hd, hAP⟩ := (mem_filter.1 hp).2
    have hdN : p.2 ≤ N := by
      have := (hAP 1 (by omega)).2
      omega
    refine le_trans ?_ (card_mul_card_le_card_hits hS hAP)
    have hlt := hθ p.2 hd hdN
    refine Nat.le_of_mul_le_mul_left ?_ ((Nat.zero_le _).trans_lt hlt)
    rw [← mul_assoc]
    exact hh.trans (Nat.mul_le_mul_right _
      (mul_pow_le_card_centres (by omega) (p.1 • θ) (p.2 • θ) hlt.le))
  have hRel : ∀ p ∈ I, #{ω : Fin M → (Fin D → ZMod q) × Fin (2 * N + 1) |
      (ω p.1).1 + (ω p.2.2).1 - 2 • (ω p.2.1).1 ∈ box D q (4 * r)} * q ^ D
        ≤ (8 * r + 1) ^ D * (q ^ D * (2 * N + 1)) ^ M := by
    intro p hp
    have h₁ := card_relation_mul_le (D := D) (r := 4 * r) hq (by omega) (Ω := Fin (2 * N + 1))
      (mem_filter.1 hp).2
    rwa [Fintype.card_fun, hcard, Fintype.card_fin, ← mul_assoc 2 4 r] at h₁
  obtain ⟨ω, hω₁, hω₂⟩ := exists_selection hHit hRel (by
    rw [hcard]
    refine lt_of_le_of_lt ?_ hsel
    gcongr
    · refine (card_filter_le _ _).trans ?_
      rw [card_product, card_range, sq]
    · refine (card_le_univ _).trans (le_of_eq ?_)
      simp only [Fintype.card_prod, Fintype.card_fin]
      ring)
  intro hforce
  rcases hforce (fun n => decide (∃ j, IsRed r N θ S (ω j) n)) with
    ⟨a, d, hd, hAP⟩ | ⟨a, d, hd, hAP⟩
  · -- no red progression of length three
    obtain ⟨j₀, h₀, σ₀, hσ₀, hs₀⟩ := of_decide_eq_true (hAP 0 (by omega)).2.2
    obtain ⟨j₁, h₁, σ₁, hσ₁, hs₁⟩ := of_decide_eq_true (hAP 1 (by omega)).2.2
    obtain ⟨j₂, h₂, σ₂, hσ₂, hs₂⟩ := of_decide_eq_true (hAP 2 (by omega)).2.2
    by_cases hj : j₀ = j₁ ∧ j₁ = j₂
    · obtain ⟨rfl, rfl⟩ := hj
      have := hS₃ hσ₀ hσ₁ hσ₂ (by omega)
      omega
    · refine hω₂ (j₀, j₁, j₂) (mem_filter.2 ⟨mem_univ _, hj⟩) (mem_filter.2 ⟨mem_univ _, ?_⟩)
      have h₃ := sub_mem_box (add_mem_box h₁ h₁) (add_mem_box h₀ h₂)
      rw [show r + r + (r + r) = 4 * r by ring] at h₃
      convert h₃ using 1
      simp only [add_smul, zero_mul, one_mul, two_mul, zero_smul, two_nsmul]
      abel
  · -- no blue progression of length `k`
    have hval : ∀ i < k, 1 ≤ a + i * d ∧ a + i * d ≤ N := fun i hi =>
      ⟨(hAP i hi).1, (hAP i hi).2.1⟩
    have haN : a + 1 * d ≤ N := (hval 1 (by omega)).2
    obtain ⟨j, hj⟩ := hω₁ (a, d) (mem_filter.2 ⟨mem_product.2
      ⟨mem_range.2 (by omega), mem_range.2 (by omega)⟩, hd, hval⟩)
    obtain ⟨i, hi, hred⟩ := (mem_filter.1 hj).2
    exact of_decide_eq_false (hAP i hi).2.2 ⟨j, hred⟩

/-! ### Choice of the parameters -/

/-- Forcing is monotone in both parameters. -/
private lemma ForcesThreeK.mono {N N' k k' : ℕ} (h : ForcesThreeK N k) (hN : N ≤ N')
    (hk : k' ≤ k) : ForcesThreeK N' k' := fun c => by
  rcases h c with ⟨a, d, hd, h⟩ | ⟨a, d, hd, h⟩
  · exact Or.inl ⟨a, d, hd, fun i hi => ⟨(h i hi).1, (h i hi).2.1.trans hN, (h i hi).2.2⟩⟩
  · exact Or.inr ⟨a, d, hd, fun i hi =>
      have := h i (hi.trans_le hk)
      ⟨this.1, this.2.1.trans hN, this.2.2⟩⟩

/-- Behrend's bound for the Roth number of `2 ^ t ^ 2`. -/
private lemma two_pow_sq_le_rothNumberNat_mul (t : ℕ) :
    2 ^ t ^ 2 ≤ rothNumberNat (2 ^ t ^ 2) * 2 ^ (5 * t) := by
  have hlog₂ : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  set n : ℕ := 2 ^ t ^ 2 with hn
  have hsqrt : √(Real.log n) ≤ 5 / 4 * Real.log 2 * t := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have h₁ : Real.log 2 ≤ (5 / 4 * Real.log 2) ^ 2 := by nlinarith [Real.log_two_gt_d9]
    calc Real.log n = Real.log 2 * (t : ℝ) ^ 2 := by
          rw [hn, Nat.cast_pow, Real.log_pow, Nat.cast_two, Nat.cast_pow, mul_comm]
      _ ≤ (5 / 4 * Real.log 2) ^ 2 * (t : ℝ) ^ 2 := by gcongr
      _ = _ := by ring
  have hexp : (1 : ℝ) ≤ Real.exp (-4 * √(Real.log n)) * 2 ^ (5 * t) := by
    have h₁ : (2 : ℝ) ^ (5 * t) = Real.exp (4 * (5 / 4 * Real.log 2 * t)) := by
      rw [show 4 * (5 / 4 * Real.log 2 * t) = Real.log 2 * ((5 * t : ℕ) : ℝ) by push_cast; ring,
        Real.exp_mul, Real.exp_log (by norm_num), Real.rpow_natCast]
    rw [h₁, ← Real.exp_add]
    exact Real.one_le_exp (by linarith)
  have h : (n : ℝ) ≤ rothNumberNat n * 2 ^ (5 * t) := by
    calc (n : ℝ) ≤ n * (Real.exp (-4 * √(Real.log n)) * 2 ^ (5 * t)) :=
          le_mul_of_one_le_right (by positivity) hexp
      _ = n * Real.exp (-4 * √(Real.log n)) * 2 ^ (5 * t) := by ring
      _ ≤ _ := by
          gcongr
          exact Behrend.roth_lower_bound
  exact_mod_cast h

/-- If `M` independent trials each succeed with probability at least `h / W` and `M * h / W` is
large, then they rarely all fail. -/
private lemma two_mul_sq_mul_pow_le {W h M N T : ℕ} (hW : 0 < W) (h₁ : W * T ≤ M * h)
    (h₂ : 2 * (N + 1) ^ 2 ≤ 2 ^ T) : 2 * (N + 1) ^ 2 * (W - h) ^ M ≤ W ^ M := by
  have hW' : (0 : ℝ) < W := by exact_mod_cast hW
  have h₃ : ((W - h : ℕ) : ℝ) ≤ W * Real.exp (-(h / W)) := by
    rcases le_total h W with hle | hle
    · calc ((W - h : ℕ) : ℝ) = W * (-(h / W) + 1) := by
            rw [Nat.cast_sub hle]
            field_simp
            ring
        _ ≤ _ := by
            gcongr
            exact Real.add_one_le_exp _
    · rw [Nat.sub_eq_zero_of_le hle, Nat.cast_zero]
      positivity
  have h₄ : (T : ℝ) ≤ M * (h / W) := by
    rw [mul_div_assoc', le_div_iff₀ hW', mul_comm]
    exact_mod_cast h₁
  have h₅ : ((2 * (N + 1) ^ 2 : ℕ) : ℝ) ≤ Real.exp T := by
    calc ((2 * (N + 1) ^ 2 : ℕ) : ℝ) ≤ 2 ^ T := by exact_mod_cast h₂
      _ ≤ Real.exp 1 ^ T := by
          gcongr
          linarith [Real.exp_one_gt_d9]
      _ = _ := Real.exp_one_pow T
  have h₆ : ((2 * (N + 1) ^ 2 : ℕ) : ℝ) * ((W - h : ℕ) : ℝ) ^ M ≤ (W : ℝ) ^ M := by
    calc ((2 * (N + 1) ^ 2 : ℕ) : ℝ) * ((W - h : ℕ) : ℝ) ^ M
        ≤ Real.exp T * (W * Real.exp (-(h / W))) ^ M := by gcongr
      _ = W ^ M * Real.exp (T - M * (h / W)) := by
          rw [mul_pow, ← Real.exp_nat_mul, sub_eq_add_neg, Real.exp_add]
          ring_nf
      _ ≤ W ^ M * 1 := by
          gcongr
          exact Real.exp_le_one_iff.2 (by linarith)
      _ = _ := mul_one _
  exact_mod_cast h₆

private lemma two_mul_sq_add_three_le {t : ℕ} (ht : 12 ≤ t) : 2 * t ^ 2 + 3 ≤ 2 ^ (t - 2) := by
  induction t, ht using Nat.le_induction with
  | base => norm_num
  | succ t ht ih =>
    rw [show t + 1 - 2 = t - 2 + 1 by omega, pow_succ 2 (t - 2)]
    nlinarith

/-- For `t ≥ 12`, the interval `{1, …, 2 ^ t ^ 2}` does not force `W(3, 2 ^ (126 * t))`. -/
private theorem not_forcesThreeK_two_pow {t : ℕ} (ht : 12 ≤ t) :
    ¬ ForcesThreeK (2 ^ t ^ 2) (2 ^ (126 * t)) := by
  obtain ⟨S, hS, hScard, hS₃⟩ := rothNumberNat_spec (2 ^ t ^ 2)
  obtain ⟨q, hqge, hq⟩ := Nat.exists_infinite_primes
    (2 ^ t ^ 2 + 1 + 2 ^ (126 * t) + 12 * 2 ^ 43)
  have : Fact q.Prime := ⟨hq⟩
  have hNpos : 0 < 2 ^ t ^ 2 := by positivity
  have hkpos : 0 < 2 ^ (126 * t) := by positivity
  have hqpos : 0 < q ^ t := pow_pos hq.pos t
  -- the box has side about `q / (12 * 2 ^ 43)`
  set r := q / (12 * 2 ^ 43) with hr
  have hr₁ : 12 * 2 ^ 43 * r ≤ q := Nat.mul_div_le _ _
  have hr₂ : q < 12 * 2 ^ 43 * (r + 1) := Nat.lt_mul_div_succ _ (by norm_num)
  have hr₃ : 1 ≤ r := (Nat.one_le_div_iff (by norm_num)).2 (by omega)
  have hbox : q ^ t ≤ (2 * r + 1) ^ t * 2 ^ (47 * t) := by
    rw [pow_mul, ← mul_pow]
    exact Nat.pow_le_pow_left (by omega) t
  have hbox' : (8 * r + 1) ^ t * 2 ^ (43 * t) ≤ q ^ t := by
    rw [pow_mul, ← mul_pow]
    exact Nat.pow_le_pow_left (by omega) t
  have hSd := two_pow_sq_le_rothNumberNat_mul t
  rw [← hScard] at hSd
  -- vectors of length `t`, tuples of length `t`, and `2 ^ (14 * t)` centres
  refine not_forcesThreeK_of_parameters (q := q) (D := t) (m := t) (H := 2 ^ 43) (r := r)
    (L := 2 ^ (87 * t)) (M := 2 ^ (14 * t)) (h := 2 ^ (39 * t) * (2 * r + 1) ^ t * #S)
    hS hS₃ (by omega) (by omega) (by omega) (by omega) (by omega)
    (Nat.le_self_pow (by omega) 2) (by omega) ?_ ?_ ?_
  · -- the multiples of `d • θ` are well spread
    have h₁ : 2 ^ (87 * t - 1) ≤ 2 ^ (87 * t) - (2 ^ 43) ^ (2 * t) := by
      have h₂ : (2 ^ 43) ^ (2 * t) ≤ 2 ^ (87 * t - 1) := by
        rw [← pow_mul]
        exact Nat.pow_le_pow_right (by norm_num) (by omega)
      have h₃ : 2 ^ (87 * t) = 2 ^ (87 * t - 1) + 2 ^ (87 * t - 1) := by
        rw [← two_mul, ← pow_succ', show 87 * t - 1 + 1 = 87 * t by omega]
      omega
    calc 2 ^ t ^ 2 * ((2 ^ (126 * t)) ^ t * (4 ^ t) ^ t) = 2 ^ (129 * t ^ 2) := by
          rw [show 4 = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
          congr 1
          ring
      _ < 2 ^ ((87 * t - 1) * t + 43 * t ^ 2) := by
          refine Nat.pow_lt_pow_right (by norm_num) ?_
          obtain ⟨s, rfl⟩ : ∃ s, t = s + 2 := ⟨t - 2, by omega⟩
          rw [show 87 * (s + 2) - 1 = 87 * s + 173 by omega]
          nlinarith
      _ = (2 ^ (87 * t - 1)) ^ t * ((2 ^ 43) ^ t) ^ t := by
          rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add]
          congr 1
          ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h₁ t)
  · -- a progression has many nearby centres
    refine le_of_eq ?_
    rw [show 126 * t = 87 * t + 39 * t by ring, pow_add]
    ring
  · -- some choice of `2 ^ (14 * t)` centres works
    set W := q ^ t * (2 * 2 ^ t ^ 2 + 1) with hW
    set h := 2 ^ (39 * t) * (2 * r + 1) ^ t * #S with hh
    set M := 2 ^ (14 * t) with hM
    have h₁ : W * 2 ^ (t - 2) ≤ M * h := by
      calc W * 2 ^ (t - 2)
          ≤ (2 * r + 1) ^ t * 2 ^ (47 * t) * (4 * (#S * 2 ^ (5 * t))) * 2 ^ (t - 2) := by
            rw [hW]
            gcongr
            omega
        _ = 2 ^ (47 * t + 2 + 5 * t + (t - 2)) * ((2 * r + 1) ^ t * #S) := by
            rw [pow_add _ _ (t - 2), pow_add, pow_add]
            ring
        _ = 2 ^ (14 * t + 39 * t) * ((2 * r + 1) ^ t * #S) := by
            congr 2
            omega
        _ = M * h := by
            rw [pow_add, hM, hh]
            ring
    have h₂ : 2 * (2 ^ t ^ 2 + 1) ^ 2 ≤ 2 ^ 2 ^ (t - 2) := by
      calc 2 * (2 ^ t ^ 2 + 1) ^ 2 ≤ 2 * (2 ^ t ^ 2 + 2 ^ t ^ 2) ^ 2 := by
            gcongr
            omega
        _ = 2 ^ (2 * t ^ 2 + 3) := by
            rw [← two_mul, pow_add, mul_comm 2 (t ^ 2), pow_mul]
            ring
        _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (two_mul_sq_add_three_le ht)
    have h₃ : 4 * (M ^ 3 * (8 * r + 1) ^ t) ≤ q ^ t := by
      calc 4 * (M ^ 3 * (8 * r + 1) ^ t) = (8 * r + 1) ^ t * 2 ^ (14 * t * 3 + 2) := by
            rw [hM, ← pow_mul, pow_add]
            ring
        _ ≤ (8 * r + 1) ^ t * 2 ^ (43 * t) :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))
        _ ≤ _ := hbox'
    have h₄ : 0 < W ^ M * q ^ t := by positivity
    have h₅ : 2 * ((2 ^ t ^ 2 + 1) ^ 2 * (W - h) ^ M * q ^ t) ≤ W ^ M * q ^ t := by
      rw [← mul_assoc, ← mul_assoc]
      exact Nat.mul_le_mul_right _ (two_mul_sq_mul_pow_le (by positivity) h₁ h₂)
    have h₆ : 4 * (M ^ 3 * ((8 * r + 1) ^ t * W ^ M)) ≤ W ^ M * q ^ t := by
      calc 4 * (M ^ 3 * ((8 * r + 1) ^ t * W ^ M)) = W ^ M * (4 * (M ^ 3 * (8 * r + 1) ^ t)) := by
            ring
        _ ≤ _ := Nat.mul_le_mul_left _ h₃
    omega

/-- **Lower bound $W(3, k) \ge \exp(c (\log k)^2)$.** Write $W(3, k)$ for the van der Waerden
number: the least $n$ such that every red/blue colouring of $\{1, \dots, n\}$ has a red $3$-term
or a blue $k$-term arithmetic progression (progressions have common difference $d > 0$). Say that
$N$ forces $W(3, k)$ if every red/blue colouring of $\{1, \dots, N\}$ has a red $3$-term or a
blue $k$-term arithmetic progression. There is a real constant $c > 0$ such that for all
sufficiently large natural numbers $k$, no natural number $N < \exp(c (\log k)^2)$ forces
$W(3, k)$. Equivalently, $W(3, k) \ge \exp(c (\log k)^2)$ for all large $k$.

Source: Haitao Cao, *An improved lower bound for the van der Waerden number w(3,k)*, preprint,
2026 (a lower bound $W(3, k) \ge k^{\Omega(\log k)}$ of the same order); formalized here.
-/
theorem exists_eventually_not_forcesThreeK_of_lt_exp_log_sq :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ k : ℕ in Filter.atTop, ∀ N : ℕ,
      (N : ℝ) < Real.exp (c * Real.log k ^ 2) → ¬ ForcesThreeK N k := by
  refine ⟨1 / 2 ^ 16, by positivity, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (2 ^ (126 * 12))] with k hk N hN hforce
  have hk₀ : 0 < k := lt_of_lt_of_le (by positivity) hk
  set t := Nat.log 2 k / 126 with ht
  have ht₁₂ : 12 ≤ t := by
    have := Nat.le_log_of_pow_le (by norm_num) hk
    omega
  have hkt : 2 ^ (126 * t) ≤ k :=
    (Nat.pow_le_pow_right (by norm_num) (by omega)).trans (Nat.pow_log_le_self 2 hk₀.ne')
  have hkt' : k < 2 ^ (137 * t) := (Nat.lt_pow_succ_log_self (by norm_num) k).trans_le
    (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hlog₂ : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hlog : Real.log k ≤ 137 * t * Real.log 2 := by
    calc Real.log k ≤ Real.log (2 ^ (137 * t)) :=
          Real.log_le_log (by exact_mod_cast hk₀) (by exact_mod_cast hkt'.le)
      _ = _ := by rw [Real.log_pow]; push_cast; ring
  have hNt : (N : ℝ) < 2 ^ t ^ 2 := by
    calc (N : ℝ) < Real.exp (1 / 2 ^ 16 * Real.log k ^ 2) := hN
      _ ≤ Real.exp (1 / 2 ^ 16 * (137 * t * Real.log 2) ^ 2) := by gcongr
      _ = Real.exp (137 ^ 2 / 2 ^ 16 * Real.log 2 * (Real.log 2 * t ^ 2)) := by
          congr 1
          ring
      _ ≤ Real.exp (1 * (Real.log 2 * t ^ 2)) := by
          gcongr
          linarith
      _ = 2 ^ t ^ 2 := by
          rw [one_mul, Real.exp_mul, Real.exp_log (by norm_num)]
          exact_mod_cast Real.rpow_natCast 2 (t ^ 2)
  exact not_forcesThreeK_two_pow ht₁₂ (hforce.mono (by exact_mod_cast hNt.le) hkt)

/-- **Green's superpolynomial lower bound for $W(3, k)$ (statement).** Write $W(3, k)$ for the van
der Waerden number: the least $n$ such that every red/blue colouring of $\{1, \dots, n\}$ has a
red $3$-term or a blue $k$-term arithmetic progression (progressions have common difference
$d > 0$). Say that $N$ forces $W(3, k)$ if every red/blue colouring of $\{1, \dots, N\}$ has a red
$3$-term or a blue $k$-term arithmetic progression. This is the proposition that there is a real
constant $c > 0$ such that for all sufficiently large natural numbers $k$, no natural number
$N < \exp\bigl(c (\log k)^{4/3} / (\log \log k)^{1/3}\bigr)$ forces $W(3, k)$. Equivalently,
$W(3, k) \ge \exp\bigl(c (\log k)^{4/3} / (\log \log k)^{1/3}\bigr)$ for all large $k$. -/
def vanDerWaerdenThreeSuperpolynomial : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ k : ℕ in Filter.atTop, ∀ N : ℕ,
    (N : ℝ) < Real.exp (c * Real.log k ^ ((4 : ℝ) / 3) / Real.log (Real.log k) ^ ((1 : ℝ) / 3)) →
      ¬ ForcesThreeK N k

/--
**Green's superpolynomial lower bound for $W(3, k)$.** Write $W(3, k)$ for the van der Waerden
number: the least $n$ such that every red/blue colouring of $\{1, \dots, n\}$ has a red $3$-term
or a blue $k$-term arithmetic progression (progressions have common difference $d > 0$). Say that
$N$ forces $W(3, k)$ if every red/blue colouring of $\{1, \dots, N\}$ has a red $3$-term or a
blue $k$-term arithmetic progression. There is a real constant $c > 0$ such that for all
sufficiently large natural numbers $k$, no natural number
$N < \exp\bigl(c (\log k)^{4/3} / (\log \log k)^{1/3}\bigr)$ forces $W(3, k)$. Equivalently,
$W(3, k) \ge \exp\bigl(c (\log k)^{4/3} / (\log \log k)^{1/3}\bigr)$ for all large $k$.

Green's colouring has no $3$-term progression in one colour and no long progression in the other;
it disproves Graham's guess $W(3, k) \ll k^2$. Hunter improved the bound to
$\exp(c (\log k)^2 / \log \log k)$ (erdosproblems.com/721).

Source: T. F. Bloom, Erdős Problems, Problem #721,
https://www.erdosproblems.com/721 (status SOLVED); resolution: T. Schoen, A subexponential upper
bound for van der Waerden numbers W(3, k), Electron. J. Combin. 28 (2021), Paper 2.34; B. Green, New
lower bounds for van der Waerden numbers, Forum Math. Pi 10 (2022), e18, Schoen's abstract: N ≤
exp(O(k^{1-c})) for an absolute c > 0 whenever {1, …, N} splits into a 3-AP-free part and a
k-AP-free part; abstract of arXiv:2102.01543 (Green): w(3, k) ≥ k^{b(k)} with b(k) = c (log k / log
log k)^{1/3}; erdosproblems.com/721: both specific challenges of Erdős have been met,
https://www.combinatorics.org/ojs/index.php/eljc/article/view/v28i2p34.
-/
theorem vanDerWaerdenThreeSuperpolynomial_holds : vanDerWaerdenThreeSuperpolynomial := by
  obtain ⟨c, hc, h⟩ := exists_eventually_not_forcesThreeK_of_lt_exp_log_sq
  refine ⟨c, hc, ?_⟩
  have hlog : Filter.Tendsto (fun k : ℕ => Real.log k) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [h, hlog.eventually_ge_atTop (Real.exp 1)] with k hk hk₁ N hN
  refine hk N (hN.trans_le (Real.exp_le_exp.2 ?_))
  have h₁ : 1 ≤ Real.log k := (Real.one_le_exp zero_le_one).trans hk₁
  have h₂ : 1 ≤ Real.log (Real.log k) := (Real.le_log_iff_exp_le (by linarith)).2 hk₁
  calc c * Real.log k ^ ((4 : ℝ) / 3) / Real.log (Real.log k) ^ ((1 : ℝ) / 3)
      ≤ c * Real.log k ^ ((4 : ℝ) / 3) :=
        div_le_self (by positivity) (Real.one_le_rpow h₂ (by norm_num))
    _ ≤ c * Real.log k ^ (2 : ℝ) := by
        gcongr
        norm_num
    _ = _ := by rw [Real.rpow_two]

end MathlibExt.Combinatorics.VanDerWaerdenThreeKErdosProblem721Wanted
