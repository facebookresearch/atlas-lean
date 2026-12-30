/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.NumberTheory.HassePrincipleRandomFano.Internal.RobustSigma
public import Mathlib.Analysis.PSeries

/-!
# Bounds on deviations of normalised smooth zero counts from one
-/

@[expose] public section

namespace MathlibExt.NumberTheory.HassePrincipleRandomFanoWanted

namespace HassePrincipleRandomFano

namespace Core

open MvPolynomial Jets Finset Residues

variable {d n : ℕ}

section Prime

variable (p : ℕ) [hp : Fact p.Prime]

private lemma lcount_one {k : ℕ} (hk : 1 ≤ k) (a : Vec d n)
    (hsol : HasSolutionsIn (form d n a) ℚ_[p]) : 1 ≤ Medium.lcount p k a := by
  classical
  obtain ⟨x, j, hxj, hval⟩ := (integral_iff p a).mp hsol
  have hk1 : 1 < p ^ k := Nat.one_lt_pow (by omega) hp.out.one_lt
  have : Fact (1 < p ^ k) := ⟨hk1⟩
  have hmem : PadicInt.toZModPow k ∘ x ∈ univ.filter fun s : Pt n (ZMod (p ^ k)) =>
      Medium.NzP p k s ∧ valAt (residue d n (p ^ k) a) s = 0 := by
    refine mem_filter.mpr ⟨mem_univ _, ⟨j, ?_⟩, ?_⟩
    · simp only [Function.comp, hxj, map_one, ZMod.val_one]
      rw [Nat.mod_eq_of_lt hp.out.one_lt]; omega
    · rw [← red_vec, ← Jets.map_val, hval, map_zero]
  unfold Medium.lcount
  exact_mod_cast card_pos.mpr ⟨_, hmem⟩

/-- For prime `p` and `e,k ≥ 1`, solubility over `ℚ_[p]` and no singular projective zero modulo
`p^e` imply `lcount p k a / p^(kn) ≥ 1/p^((2e-1)n)`. -/
lemma factor_small {e k : ℕ} (he : 1 ≤ e) (hk : 1 ≤ k) (a : Vec d n)
    (hsol : HasSolutionsIn (form d n a) ℚ_[p]) (hnb : ¬ bad (residue d n (p ^ e) a)) :
    1 / (p : ℝ) ^ ((2 * e - 1) * n) ≤ Medium.lcount p k a / (p : ℝ) ^ (k * n) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.out.one_lt.le
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  rcases le_or_gt (2 * e - 1) k with hke | hke
  · have h := Medium.lcount_small p he hke a hsol hnb
    calc (p : ℝ) ^ (k * n) = ((p : ℝ) ^ (k - (2 * e - 1))) ^ n * (p : ℝ) ^ ((2 * e - 1) * n) := by
          rw [← pow_mul, ← pow_add]; congr 1
          rw [← Nat.add_mul, Nat.sub_add_cancel hke, mul_comm]
      _ ≤ Medium.lcount p k a * (p : ℝ) ^ ((2 * e - 1) * n) := by gcongr
  · have h := lcount_one p hk a hsol
    calc (p : ℝ) ^ (k * n) ≤ (p : ℝ) ^ ((2 * e - 1) * n) :=
          pow_le_pow_right₀ hp1 (Nat.mul_le_mul_right _ hke.le)
      _ = 1 * (p : ℝ) ^ ((2 * e - 1) * n) := (one_mul _).symm
      _ ≤ Medium.lcount p k a * (p : ℝ) ^ ((2 * e - 1) * n) := by gcongr

/-- For prime `p` and `k ≥ 1`, `lcount p k a / p^(kn)` is at least one minus the absolute deviation
of the smooth nonzero zero count modulo `p` divided by `p^n` from one. -/
lemma factor_large {k : ℕ} (hk : 1 ≤ k) (a : Vec d n) :
    1 - |Medium.sm p (residue d n p a) / (p : ℝ) ^ n - 1| ≤
      Medium.lcount p k a / (p : ℝ) ^ (k * n) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have h := Medium.lcount_large p hk a
  have e : (p : ℝ) ^ (k * n) = ((p : ℝ) ^ (k - 1)) ^ n * (p : ℝ) ^ n := by
    rw [← pow_mul, ← pow_add]; congr 1
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    simp only [Nat.add_sub_cancel]; ring
  have h2 : Medium.sm p (residue d n p a) / (p : ℝ) ^ n ≤
      Medium.lcount p k a / (p : ℝ) ^ (k * n) := by
    rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
    calc Medium.sm p (residue d n p a) * (((p : ℝ) ^ (k - 1)) ^ n * (p : ℝ) ^ n)
        = ((p : ℝ) ^ (k - 1)) ^ n * Medium.sm p (residue d n p a) * (p : ℝ) ^ n := by ring
      _ ≤ Medium.lcount p k a * (p : ℝ) ^ n := by gcongr
  have h3 := neg_abs_le (Medium.sm p (residue d n p a) / (p : ℝ) ^ n - 1)
  linarith

private lemma sm_le (b : Co d n (ZMod p)) :
    |Medium.sm p b / (p : ℝ) ^ n - 1| ≤ |Medium.zc b / (p : ℝ) ^ n - 1| +
      Medium.sc b / (p : ℝ) ^ n := by
  classical
  have hp0 : (0 : ℝ) < (p : ℝ) ^ n := by have := hp.out.pos; positivity
  have h1 : Medium.sm p b ≤ Medium.zc b := by
    unfold Medium.sm Medium.zc
    exact_mod_cast card_le_card fun x hx => by
      obtain ⟨h1, h2, -⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨h1, h2⟩
  have h2 : Medium.zc b ≤ Medium.sm p b + Medium.sc b := by
    unfold Medium.sm Medium.zc Medium.sc
    have := card_filter_add_card_filter_not (s := (Medium.nz n (ZMod p)).filter
      fun x => valAt b x = 0) (fun x => Jets.singular b (Medium.nrm x) (Medium.piv x))
    rw [filter_filter, filter_filter] at this
    have h3 : ((Medium.nz n (ZMod p)).filter fun x => valAt b x = 0 ∧
        Jets.singular b (Medium.nrm x) (Medium.piv x)).card ≤
        ((Medium.nz n (ZMod p)).filter fun x =>
          Jets.singular b (Medium.nrm x) (Medium.piv x)).card :=
      card_le_card fun x hx => by
        obtain ⟨h1, -, h2⟩ := mem_filter.mp hx
        exact mem_filter.mpr ⟨h1, h2⟩
    have h4 : ((Medium.nz n (ZMod p)).filter fun x => valAt b x = 0).card ≤
        ((Medium.nz n (ZMod p)).filter fun x => valAt b x = 0 ∧
          ¬ Jets.singular b (Medium.nrm x) (Medium.piv x)).card +
        ((Medium.nz n (ZMod p)).filter fun x =>
          Jets.singular b (Medium.nrm x) (Medium.piv x)).card := by omega
    exact_mod_cast h4
  have e1 : |Medium.sm p b / (p : ℝ) ^ n - Medium.zc b / (p : ℝ) ^ n| ≤
      Medium.sc b / (p : ℝ) ^ n := by
    rw [← sub_div, abs_div, abs_of_pos hp0, abs_of_nonpos (by linarith)]
    exact div_le_div_of_nonneg_right (by linarith) hp0.le
  calc _ = |(Medium.sm p b / (p : ℝ) ^ n - Medium.zc b / (p : ℝ) ^ n) +
        (Medium.zc b / (p : ℝ) ^ n - 1)| := by ring_nf
    _ ≤ _ := (abs_add_le _ _).trans (by linarith)

end Prime

/-- For prime `p`, the absolute difference between the smooth nonzero zero count divided by `p^n`
and `1`; zero for nonprime `p`. -/
noncomputable def devp (p : ℕ) (a : Vec d n) : ℝ :=
  if h : p.Prime then
    haveI : Fact p.Prime := ⟨h⟩
    |Medium.sm p (residue d n p a) / (p : ℝ) ^ n - 1|
  else 0

/-- For prime `p`, `devp p a` is the absolute deviation from one of the smooth nonzero zero count
modulo `p` divided by `p^n`. -/
lemma devp_eq (p : ℕ) [hp : Fact p.Prime] (a : Vec d n) :
    devp p a = |Medium.sm p (residue d n p a) / (p : ℝ) ^ n - 1| := by
  unfold devp; rw [dite_eq_left hp.out]

/-- The deviation `devp p a` is nonnegative for every natural `p`. -/
lemma devp_nonneg (p : ℕ) (a : Vec d n) : 0 ≤ devp p a := by
  unfold devp; split_ifs <;> positivity

open Classical in
private lemma card_fibre_le (p : ℕ) [hp : Fact p.Prime] {A : ℝ} (hA : (p : ℝ) ≤ A)
    (r : Co d n (ZMod p)) :
    (((forms d n A).filter fun a => residue d n p a = r).card : ℝ) ≤
      (5 * A / p) ^ Fintype.card (Mon d n) := by
  have hc : Sieve.Covers (ι := Mon d n) (fun a => residue d n p a = r) p {r} :=
    fun a ha => by rw [Finset.mem_singleton]; exact ha
  have h := Sieve.count_le (ι := Mon d n) hp.out.pos hc hA
    (F := ↑((forms d n A).filter fun a => residue d n p a = r)) (fun a ha => by
      obtain ⟨haF, har⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp ha)
      refine ⟨har, fun i => (PrimitiveLimit.coordinate_bound d n a i).trans ?_⟩
      simpa [forms] using haF)
  rw [Set.ncard_coe_finset, Finset.card_singleton, Nat.cast_one, one_mul] at h
  exact h

open Classical in
/-- For `d ≥ 1` and prime `p ≤ A`, the sum of `devp p a` over `forms d n A` is at most
`(5A)^#Mon (√(2p/p^n) + 1/p^n)`. -/
lemma sum_devp_le (p : ℕ) [hp : Fact p.Prime] {A : ℝ} (hA : (p : ℝ) ≤ A) (hd : 1 ≤ d) :
    ∑ a ∈ forms d n A, devp p a ≤
      5 ^ Fintype.card (Mon d n) * A ^ Fintype.card (Mon d n) *
        (√(2 * p / (p : ℝ) ^ n) + 1 / (p : ℝ) ^ n) := by
  set N := Fintype.card (Mon d n)
  set g : Co d n (ZMod p) → ℝ := fun r => |Medium.sm p r / (p : ℝ) ^ n - 1|
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have hfib : ∑ a ∈ forms d n A, devp p a =
      ∑ r : Co d n (ZMod p), g r * ((forms d n A).filter fun a => residue d n p a = r).card := by
    rw [← Finset.sum_fiberwise (forms d n A) (fun a => residue d n p a)]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_congr rfl fun a ha => by rw [devp_eq, (Finset.mem_filter.mp ha).2],
      Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hCo : (Fintype.card (Co d n (ZMod p)) : ℝ) = (p : ℝ) ^ N := by
    simp [Co, N, ZMod.card]
  have hg : ∑ r : Co d n (ZMod p), g r ≤
      (p : ℝ) ^ N * (√(2 * p / (p : ℝ) ^ n) + 1 / (p : ℝ) ^ n) := by
    have h1 := Medium.sum_dev_abs (F := ZMod p) (d := d) (n := n) hd
    have h2 := Medium.sum_sc (F := ZMod p) (d := d) (n := n) hd
    rw [ZMod.card, hCo] at h1
    rw [hCo] at h2
    calc ∑ r : Co d n (ZMod p), g r ≤ ∑ r : Co d n (ZMod p),
          (|Medium.zc r / (p : ℝ) ^ n - 1| + Medium.sc r / (p : ℝ) ^ n) :=
          Finset.sum_le_sum fun r _ => sm_le p r
      _ = ∑ r : Co d n (ZMod p), |Medium.zc r / (p : ℝ) ^ n - 1| +
          (∑ r : Co d n (ZMod p), Medium.sc r) / (p : ℝ) ^ n := by
          rw [Finset.sum_add_distrib, Finset.sum_div]
      _ ≤ (p : ℝ) ^ N * √(2 * p / (p : ℝ) ^ n) + (p : ℝ) ^ N / (p : ℝ) ^ n := by
          gcongr
      _ = _ := by ring
  rw [hfib]
  calc ∑ r : Co d n (ZMod p), g r * (((forms d n A).filter fun a => residue d n p a = r).card : ℝ)
      ≤ ∑ r : Co d n (ZMod p), g r * (5 * A / p) ^ N :=
        Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (card_fibre_le p hA r)
          (abs_nonneg _)
    _ = (5 * A / p) ^ N * ∑ r : Co d n (ZMod p), g r := by rw [← Finset.sum_mul, mul_comm]
    _ ≤ (5 * A / p) ^ N * ((p : ℝ) ^ N * (√(2 * p / (p : ℝ) ^ n) + 1 / (p : ℝ) ^ n)) :=
        mul_le_mul_of_nonneg_left hg (pow_nonneg (div_nonneg (by linarith) hp0.le) _)
    _ = _ := by
        rw [div_pow, mul_pow]; field_simp

open Classical in
/-- For `d ≥ 1` and `0 < q ≤ A`, at most `(n+1)(5A)^#Mon / q` forms in `forms d n A` admit a
singular zero in some chart modulo `q`. -/
lemma card_bad_le (hd : 1 ≤ d) (q : ℕ) (hq : 0 < q) {A : ℝ} (hA : (q : ℝ) ≤ A) :
    (((forms d n A).filter fun a => bad (residue d n q a)).card : ℝ) ≤
      ((n : ℝ) + 1) * 5 ^ Fintype.card (Mon d n) * A ^ Fintype.card (Mon d n) / q := by
  have hA0 : 0 < A := lt_of_lt_of_le (by exact_mod_cast hq) hA
  have h := LocalSieve.bad_bound (d := d) (n := n) hd hq (P := fun a => bad (residue d n q a))
    (fun a ha => ha) A hA
  unfold PrimitiveLimit.ratio at h
  have he : (PrimitiveLimit.region d n (fun a => bad (residue d n q a)) A) =
      ↑((forms d n A).filter fun a => bad (residue d n q a)) := by
    ext a
    simp [PrimitiveLimit.region, forms]
  rw [he, Set.ncard_coe_finset, div_le_iff₀ (by positivity)] at h
  calc _ ≤ ((n : ℝ) + 1) * 5 ^ PrimitiveLimit.Dim d n / q * A ^ PrimitiveLimit.Dim d n := h
    _ = _ := by unfold PrimitiveLimit.Dim; ring

private lemma term_le (hn : 4 ≤ n) {p : ℕ} (hp : 1 ≤ p) :
    √(2 * p / (p : ℝ) ^ n) + 1 / (p : ℝ) ^ n ≤ 3 * ((p : ℝ) ^ ((3 : ℝ) / 2))⁻¹ := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < p := by linarith
  set r := (p : ℝ) ^ ((3 : ℝ) / 2) with hr
  have hr0 : 0 < r := Real.rpow_pos_of_pos hp0 _
  have hr2 : r ^ 2 = (p : ℝ) ^ 3 := by
    rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul hp0.le]; norm_num
  have hrn : r ≤ (p : ℝ) ^ n := by
    rw [hr, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hp1 (by
      have : (4 : ℝ) ≤ n := by exact_mod_cast hn
      linarith)
  have h1 : √(2 * p / (p : ℝ) ^ n) ≤ 2 * r⁻¹ := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, inv_pow, hr2, div_le_iff₀ (by positivity)]
    have : (p : ℝ) ^ n = (p : ℝ) ^ 3 * (p : ℝ) ^ (n - 3) := by
      rw [← pow_add]; congr 1; omega
    rw [this]
    have h4 : (p : ℝ) ≤ (p : ℝ) ^ (n - 3) := le_self_pow₀ hp1 (by omega)
    have h5 : (0 : ℝ) < (p : ℝ) ^ 3 := by positivity
    field_simp
    nlinarith
  have h2 : 1 / (p : ℝ) ^ n ≤ r⁻¹ := by
    rw [one_div]; exact inv_anti₀ hr0 hrn
  linarith

/-- For `n ≥ 4` and `δ > 0`, some `w₀ ≥ 1` bounds the sum of `√(2p/p^n) + 1/p^n` over primes in
`(w₀,w]` by `δ` for every `w`. -/
lemma tail_small (hn : 4 ≤ n) {δ : ℝ} (hδ : 0 < δ) : ∃ w₀ : ℕ, 1 ≤ w₀ ∧ ∀ w : ℕ,
    ∑ p ∈ (Finset.Ioc w₀ w).filter Nat.Prime,
      (√(2 * p / (p : ℝ) ^ n) + 1 / (p : ℝ) ^ n) ≤ δ := by
  set f : ℕ → ℝ := fun k => 3 * ((k : ℝ) ^ ((3 : ℝ) / 2))⁻¹
  have hf : Summable f :=
    (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 3 / 2)).mul_left 3
  have hf0 : ∀ k, 0 ≤ f k := fun k => by positivity
  have ht := tendsto_sum_nat_add f
  obtain ⟨w₁, hw₁⟩ := (ht.eventually (gt_mem_nhds hδ)).exists_forall_of_atTop
  refine ⟨w₁ + 1, by omega, fun w => ?_⟩
  have hsub : ∀ p ∈ (Finset.Ioc (w₁ + 1) w).filter Nat.Prime,
      √(2 * p / (p : ℝ) ^ n) + 1 / (p : ℝ) ^ n ≤ f p := fun p hp =>
    term_le hn (Finset.mem_filter.mp hp).2.one_lt.le
  calc _ ≤ ∑ p ∈ (Finset.Ioc (w₁ + 1) w).filter Nat.Prime, f p := Finset.sum_le_sum hsub
    _ ≤ ∑ p ∈ Finset.Ioc (w₁ + 1) w, f p :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun k _ _ => hf0 k
    _ ≤ ∑ j ∈ Finset.range (w + 1), f (j + w₁) := by
        have e := Finset.sum_map (Finset.range (w + 1)) (addRightEmbedding w₁) f
        simp only [addRightEmbedding_apply] at e
        rw [← e]
        exact Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => by
            rw [Finset.mem_map]
            obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp hk
            exact ⟨k - w₁, Finset.mem_range.mpr (by omega), by
              simp only [addRightEmbedding_apply]; omega⟩) fun k _ _ => hf0 k
    _ ≤ ∑' j, f (j + w₁) := hf.comp_injective (add_left_injective w₁) |>.sum_le_tsum _
        fun j _ => hf0 _
    _ ≤ δ := (hw₁ w₁ le_rfl).le

end Core

end HassePrincipleRandomFano

end MathlibExt.NumberTheory.HassePrincipleRandomFanoWanted
