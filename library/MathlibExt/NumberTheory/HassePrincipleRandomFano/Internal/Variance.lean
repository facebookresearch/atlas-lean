/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.NumberTheory.HassePrincipleRandomFano.Internal.VarAux
public import MathlibExt.NumberTheory.HassePrincipleRandomFano.Internal.VarAlg

/-!
# The sum of squared discrepancies between exact and normalised near-zero counts
-/

@[expose] public section

namespace MathlibExt.NumberTheory.HassePrincipleRandomFanoWanted

namespace HassePrincipleRandomFano

namespace Core

open Finset

variable {d n : ℕ}

private lemma neg_mem_win {M : ℕ} {T : ℝ} {t : ℤ} : -t ∈ win M T ↔ t ∈ win M T := by
  simp only [win, Finset.mem_filter, Finset.mem_Icc, dvd_neg]
  constructor <;> rintro ⟨⟨h1, h2⟩, h3⟩ <;> exact ⟨⟨by omega, by omega⟩, h3⟩

private lemma alpha_neg {M : ℕ} {T : ℝ} (t : ℤ) : alpha (win M T) (-t) = alpha (win M T) t := by
  simp only [alpha, neg_eq_zero, neg_mem_win]

private lemma ev_neg (a : Vec d n) (x : Fin (n + 1) → ℤ) :
    ev d n a (-x) = (-1) ^ d * ev d n a x := by
  simp only [ev_eq_sum, nu, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  have h : ∏ i, (-x) i ^ (m.1 i) = (-1) ^ d * ∏ i, x i ^ (m.1 i) := by
    have e : ∀ i, (-x) i ^ (m.1 i) = (-1 : ℤ) ^ (m.1 i) * x i ^ (m.1 i) := fun i => by
      rw [Pi.neg_apply, neg_eq_neg_one_mul, mul_pow]
    rw [Finset.prod_congr rfl fun i _ => e i, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
      ← Finsupp.degree_eq_sum, m.2]
  rw [h]; ring

private lemma alpha_sq_le (W : Finset ℤ) (h0 : (0 : ℤ) ∈ W) (t : ℤ) :
    alpha W t ^ 2 ≤ (if t = 0 then 1 else 0) + (if t ∈ W then 1 else 0) / W.card := by
  have hc : (1 : ℝ) ≤ W.card := by exact_mod_cast Finset.card_pos.mpr ⟨0, h0⟩
  have hc0 : (0 : ℝ) < W.card := by linarith
  unfold alpha
  by_cases ht : t = 0
  · subst ht
    simp only [ite_true, h0]
    have : (0 : ℝ) ≤ 1 / W.card := by positivity
    have h1 : 1 / (W.card : ℝ) ≤ 1 := by rw [div_le_one hc0]; exact hc
    nlinarith
  · simp only [ht, ite_false, zero_sub, zero_add]
    by_cases hw : t ∈ W
    · simp only [hw, ite_true, neg_sq]
      rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) hc0, one_mul, sq]
      nlinarith
    · simp [hw]

open Classical in
/-- If `T ≥ 0`, `y = x` or `y = -x`, and every one-point fibre at `x` has count at most `C`, the
pair term is at most `2C`. -/
private lemma pairTerm_diag (F : Finset (Vec d n)) {M : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (x y : Fin (n + 1) → ℤ)
    (hy : y = x ∨ y = -x) {C : ℝ} (hC : ∀ t, cnt1 F x t ≤ C) :
    pairTerm F (win M T) x y ≤ 2 * C := by
  set W := win M T
  have h0 : (0 : ℤ) ∈ W := zero_mem_win M hT
  have hc0 : (0 : ℝ) < W.card := by exact_mod_cast Finset.card_pos.mpr ⟨0, h0⟩
  have hsq : pairTerm F W x y = ∑ a ∈ F, alpha W (ev d n a x) ^ 2 := by
    unfold pairTerm
    refine Finset.sum_congr rfl fun a _ => ?_
    rcases hy with rfl | rfl
    · ring
    · rw [ev_neg]
      rcases neg_one_pow_eq_or ℤ d with h | h
      · rw [h, one_mul]; ring
      · rw [h, neg_one_mul, alpha_neg]; ring
  rw [hsq]
  have hcnt : ∑ a ∈ F, (if ev d n a x ∈ W then (1 : ℝ) else 0) = ∑ t ∈ W, cnt1 F x t := by
    unfold cnt1
    rw [Finset.sum_boole]
    have hm : ((F.filter fun a => ev d n a x ∈ W) : Set (Vec d n)).MapsTo (fun a => ev d n a x) W :=
      fun a ha => (Finset.mem_filter.mp ha).2
    rw [Finset.card_eq_sum_card_fiberwise hm]
    push_cast
    refine Finset.sum_congr rfl fun t ht => ?_
    congr 2
    ext a
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨ha, -⟩, h⟩; exact ⟨ha, h⟩
    · rintro ⟨ha, h⟩; exact ⟨⟨ha, h ▸ ht⟩, h⟩
  have h0cnt : ∑ a ∈ F, (if ev d n a x = 0 then (1 : ℝ) else 0) = cnt1 F x 0 := by
    unfold cnt1; rw [Finset.sum_boole]
  calc ∑ a ∈ F, alpha W (ev d n a x) ^ 2
      ≤ ∑ a ∈ F, ((if ev d n a x = 0 then (1 : ℝ) else 0) +
          (if ev d n a x ∈ W then (1 : ℝ) else 0) / W.card) :=
        Finset.sum_le_sum fun a _ => alpha_sq_le W h0 (ev d n a x)
    _ = cnt1 F x 0 + (∑ t ∈ W, cnt1 F x t) / W.card := by
        rw [Finset.sum_add_distrib, h0cnt, ← Finset.sum_div, hcnt]
    _ ≤ C + (W.card * C) / W.card := by
        gcongr
        · exact hC 0
        · calc ∑ t ∈ W, cnt1 F x t ≤ ∑ _t ∈ W, C := Finset.sum_le_sum fun t _ => hC t
            _ = W.card * C := by simp
    _ = 2 * C := by field_simp; ring

/-- Integers in `[1,R]` that are primes greater than `w` or powers `p^(k+1)` of primes `p ≤ w`. -/
private noncomputable def badQ (w k R : ℕ) : Finset ℕ :=
  (Finset.Icc 1 R).filter fun q => (q.Prime ∧ w < q) ∨
    q ∈ ((Finset.range (w + 1)).filter Nat.Prime).image fun p => p ^ (k + 1)

private lemma one_le_of_mem_badQ {w k R q : ℕ} (h : q ∈ badQ w k R) : 1 ≤ q :=
  (Finset.mem_Icc.mp (Finset.mem_filter.mp h).1).1

private lemma badQ_mono {w k R R' : ℕ} (h : R ≤ R') : badQ w k R ⊆ badQ w k R' := by
  intro q hq
  simp only [badQ, Finset.mem_filter, Finset.mem_Icc] at hq ⊢
  exact ⟨⟨hq.1.1, hq.1.2.trans h⟩, hq.2⟩

private lemma modulus_ne_zero (w k : ℕ) : modulus w k ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ hp => pow_ne_zero _ (Finset.mem_filter.mp hp).2.ne_zero

/-- A nonzero natural number `v` not dividing `modulus w k` has a divisor in `badQ w k v`. -/
private lemma exists_badQ (w k : ℕ) {v : ℕ} (hv : v ≠ 0) (h : ¬ v ∣ modulus w k) :
    ∃ q ∈ badQ w k v, q ∣ v := by
  classical
  by_contra hno
  push Not at hno
  apply h
  rw [← Nat.factorization_le_iff_dvd hv (modulus_ne_zero w k)]
  intro p
  by_cases hp0 : v.factorization p = 0
  · rw [hp0]; exact Nat.zero_le _
  have hpp : p.Prime := by
    by_contra hnp; exact hp0 (Nat.factorization_eq_zero_of_not_prime _ hnp)
  have hpv : p ∣ v := by
    by_contra hnd; exact hp0 (Nat.factorization_eq_zero_of_not_dvd hnd)
  have hpw : p ≤ w := by
    by_contra hgt; push Not at hgt
    exact hno p (by
      simp only [badQ, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hpp.one_lt.le, Nat.le_of_dvd (Nat.pos_of_ne_zero hv) hpv⟩, Or.inl ⟨hpp, hgt⟩⟩) hpv
  have hmem : p ∈ (Finset.range (w + 1)).filter Nat.Prime :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hpw), hpp⟩
  have hk : v.factorization p ≤ k := by
    by_contra hgt; push Not at hgt
    have hd : p ^ (k + 1) ∣ v := (hpp.pow_dvd_iff_le_factorization hv).mpr hgt
    exact hno (p ^ (k + 1)) (by
      simp only [badQ, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ hpp.ne_zero),
        Nat.le_of_dvd (Nat.pos_of_ne_zero hv) hd⟩, Or.inr (Finset.mem_image_of_mem _ hmem)⟩) hd
  have hM : p ^ k ∣ modulus w k := Finset.dvd_prod_of_mem (fun p => p ^ k) hmem
  exact hk.trans ((hpp.pow_dvd_iff_le_factorization (modulus_ne_zero w k)).mp hM)

/-- The sum of `1/q²` over `badQ w k R` is at most `2/(w + 1) + 1/4^k`. -/
private lemma sum_badQ_le (w k R : ℕ) :
    ∑ q ∈ badQ w k R, ((q : ℝ) ^ 2)⁻¹ ≤ 2 / (w + 1) + 1 / 4 ^ k := by
  classical
  set P := (Finset.range (w + 1)).filter Nat.Prime
  set S₁ := Finset.Ioo w (R + 1)
  set S₂ := P.image fun p => p ^ (k + 1)
  have hsub : badQ w k R ⊆ S₁ ∪ S₂ := by
    intro q hq
    simp only [badQ, Finset.mem_filter, Finset.mem_Icc] at hq
    rcases hq.2 with ⟨-, hwq⟩ | hq'
    · exact Finset.mem_union_left _ (Finset.mem_Ioo.mpr ⟨hwq, Nat.lt_succ_of_le hq.1.2⟩)
    · exact Finset.mem_union_right _ hq'
  have hnn : ∀ q : ℕ, 0 ≤ ((q : ℝ) ^ 2)⁻¹ := fun q => by positivity
  have h1 : ∑ q ∈ S₁, ((q : ℝ) ^ 2)⁻¹ ≤ 2 / (w + 1) := by
    have := sum_Ioo_inv_sq_le (α := ℝ) w (R + 1)
    simpa using this
  have hinj : Set.InjOn (fun p : ℕ => p ^ (k + 1)) P := fun a _ b _ h =>
    Nat.pow_left_injective (Nat.succ_ne_zero k) h
  have h2 : ∑ q ∈ S₂, ((q : ℝ) ^ 2)⁻¹ ≤ 1 / 4 ^ k := by
    rw [Finset.sum_image hinj]
    calc ∑ p ∈ P, (((p ^ (k + 1) : ℕ) : ℝ) ^ 2)⁻¹ ≤ ∑ p ∈ Finset.Ioo 1 (w + 1),
          (1 / 4 ^ k) * ((p : ℝ) ^ 2)⁻¹ := by
          refine (Finset.sum_le_sum fun p hp => ?_).trans
            (Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) fun p _ _ => by positivity)
          · have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
            push_cast
            have e : ((p : ℝ) ^ (k + 1)) ^ 2 = ((p : ℝ) ^ 2) ^ k * (p : ℝ) ^ 2 := by ring
            rw [e, mul_inv, one_div]
            gcongr
            nlinarith
          · obtain ⟨hpw, hpp⟩ := Finset.mem_filter.mp hp
            exact Finset.mem_Ioo.mpr ⟨hpp.one_lt, Finset.mem_range.mp hpw⟩
      _ = (1 / 4 ^ k) * ∑ p ∈ Finset.Ioo 1 (w + 1), ((p : ℝ) ^ 2)⁻¹ := by rw [Finset.mul_sum]
      _ ≤ (1 / 4 ^ k) * 1 := by
          gcongr
          have := sum_Ioo_inv_sq_le (α := ℝ) 1 (w + 1)
          norm_num at this ⊢; linarith
      _ = 1 / 4 ^ k := by ring
  calc ∑ q ∈ badQ w k R, ((q : ℝ) ^ 2)⁻¹ ≤ ∑ q ∈ S₁ ∪ S₂, ((q : ℝ) ^ 2)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun q _ _ => hnn q
    _ ≤ ∑ q ∈ S₁, ((q : ℝ) ^ 2)⁻¹ + ∑ q ∈ S₂, ((q : ℝ) ^ 2)⁻¹ := by
        rw [← Finset.sum_union_inter]
        have : 0 ≤ ∑ q ∈ S₁ ∩ S₂, ((q : ℝ) ^ 2)⁻¹ := Finset.sum_nonneg fun q _ => hnn q
        linarith
    _ ≤ _ := add_le_add h1 h2

private lemma pnorm_sq (x : Fin (n + 1) → ℤ) : pnorm n x ^ 2 = ∑ i, (x i : ℝ) ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

private lemma sumsq_gt {x : Fin (n + 1) → ℤ} {B : ℝ} (hB : 0 < B) (h : B / 2 < pnorm n x) :
    B ^ 2 / 4 ≤ ∑ i, (x i : ℝ) ^ 2 := by
  rw [← pnorm_sq]; nlinarith

private lemma sumsq_le {x : Fin (n + 1) → ℤ} {B : ℝ} (h : pnorm n x ≤ B) :
    ∑ i, (x i : ℝ) ^ 2 ≤ B ^ 2 := by
  rw [← pnorm_sq]; exact pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2

private lemma norm_nu_ge {x : Fin (n + 1) → ℤ} {B : ℝ} (hB : 0 < B) (h : B / 2 < pnorm n x) :
    (B / 2) ^ d / (Nat.factorial d : ℝ) ≤ ‖toE (nu (d := d) x)‖ := by
  have hf : (1 : ℝ) ≤ Nat.factorial d := by
    have := Nat.factorial_pos d; exact_mod_cast this
  have h1 := norm_nu_sq_ge (d := d) x
  have h2 : (B ^ 2 / 4) ^ d ≤ (∑ i, (x i : ℝ) ^ 2) ^ d :=
    pow_le_pow_left₀ (by positivity) (sumsq_gt hB h) d
  have h3 : ((B / 2) ^ d / (Nat.factorial d : ℝ)) ^ 2 ≤ ‖toE (nu (d := d) x)‖ ^ 2 := by
    rw [div_pow, ← pow_mul, show d * 2 = 2 * d by ring, pow_mul]
    have e : ((B / 2) ^ 2) ^ d = (B ^ 2 / 4) ^ d := by congr 1; ring
    rw [e]
    rw [div_le_iff₀ (by positivity)]
    calc (B ^ 2 / 4) ^ d ≤ (Nat.factorial d : ℝ) * ‖toE (nu (d := d) x)‖ ^ 2 := h2.trans h1
      _ ≤ (Nat.factorial d : ℝ) ^ 2 * ‖toE (nu (d := d) x)‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (by nlinarith [hf]) (sq_nonneg _)
      _ = ‖toE (nu (d := d) x)‖ ^ 2 * (Nat.factorial d : ℝ) ^ 2 := by ring
  exact (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) (by norm_num : 2 ≠ 0)).mp h3

/-- For `d ≥ 1`, `K ≥ 0`, a primitive `K`-balanced `x` with `|x| > B/2`, `A,B > 0` and
`4(#Mon - 1)(n + 1)K ≤ A`, a fibre bound uniform in the prescribed integer value. -/
lemma cnt1_le_uniform (hd : 1 ≤ d) {x : Fin (n + 1) → ℤ} (hx : IsPrim n x) {K : ℝ} (hK : 0 ≤ K)
    (hbx : Bal n K x) {B : ℝ} (hB : 0 < B) (hxB : B / 2 < pnorm n x) {A : ℝ} (hA : 0 < A)
    (hρ : 4 * (((Fintype.card (Mon d n) - 1 : ℕ) : ℝ) * ((n + 1) * K)) ≤ A) (t : ℤ) :
    cnt1 (forms d n A) x t ≤
      (forms d n A).card * (2 * 9 ^ (Fintype.card (Mon d n) - 1) * Nat.factorial d) /
        (A * (B / 2) ^ d) := by
  obtain ⟨κ, hκ, h1, h2⟩ := single_bound (d := d) hd hx hK hbx
  set r := Fintype.card (Mon d n) - 1
  set ρ : ℝ := (r : ℝ) * ((n + 1) * K)
  have hρ0 : 0 ≤ ρ := by positivity
  have hν := norm_nu_ge (d := d) hB hxB
  have hνpos : 0 < ‖toE (nu (d := d) x)‖ := lt_of_lt_of_le (by positivity) hν
  have hlow := h2 A hA (by linarith)
  have hup := h1 A hA t
  have hA4 : (A / 4) ^ r ≤ (A / 2 - ρ) ^ r := pow_le_pow_left₀ (by positivity) (by linarith) r
  have hκ' : κ ≤ (forms d n A).card / ((A / 4) ^ r * (A * ‖toE (nu (d := d) x)‖ / 2)) := by
    rw [le_div_iff₀ (by positivity)]
    calc κ * ((A / 4) ^ r * (A * ‖toE (nu (d := d) x)‖ / 2)) ≤
        κ * ((A / 2 - ρ) ^ r * (A * ‖toE (nu (d := d) x)‖ / 2)) := by gcongr
      _ = κ * (A / 2 - ρ) ^ r * (A * ‖toE (nu (d := d) x)‖ / 2) := by ring
      _ ≤ _ := hlow
  have h9 : (2 * A + ρ) ^ r ≤ (9 * A / 4) ^ r := pow_le_pow_left₀ (by positivity) (by linarith) r
  calc cnt1 (forms d n A) x t ≤ κ * (2 * A + ρ) ^ r := hup
    _ ≤ (forms d n A).card / ((A / 4) ^ r * (A * ‖toE (nu (d := d) x)‖ / 2)) * (9 * A / 4) ^ r := by
        gcongr
    _ = (forms d n A).card * (2 * 9 ^ r) / (A * ‖toE (nu (d := d) x)‖) := by
        rw [div_pow, div_pow]; field_simp; ring
    _ ≤ (forms d n A).card * (2 * 9 ^ r) / (A * ((B / 2) ^ d / (Nat.factorial d : ℝ))) := by
        gcongr
    _ = _ := by field_simp

/-- For `d ≥ 2`, primitive `K`-balanced points of lengths greater than `B/2` with positive Gram
determinant, `K,T ≥ 0`, `A,B > 0` and `4(#Mon - 2)(n + 1)²K² ≤ A`, a pair-term bound in terms of
`pgcd² / gram`. -/
private lemma pairTerm_le_gcd (hd : 2 ≤ d) {x y : Fin (n + 1) → ℤ}
    (hx : IsPrim n x) (hy : IsPrim n y)
    {K : ℝ} (hK : 0 ≤ K) (hbx : Bal n K x) (hby : Bal n K y) {B : ℝ} (hB : 0 < B)
    (hxB : B / 2 < pnorm n x) (hyB : B / 2 < pnorm n y) (hg : 0 < gram x y) {A : ℝ} (hA : 0 < A)
    (hρ : 4 * (((Fintype.card (Mon d n) - 2 : ℕ) : ℝ) * ((n + 1) ^ 2 * (K * K))) ≤ A)
    (M : ℕ) {T : ℝ} (hT : 0 ≤ T) :
    pairTerm (forms d n A) (win M T) x y ≤
      64 * 9 ^ (Fintype.card (Mon d n) - 2) * (forms d n A).card * (Nat.factorial d : ℝ) ^ 2 /
        ((B ^ 2 / 4) ^ (d - 2) * A ^ 2) * ((pgcd x y : ℝ) ^ 2 / gram x y) := by
  have hx0 := prim_ne n hx
  have hy0 := prim_ne n hy
  have h1 := (pair_term_bound (d := d) hd hx0 hy0 hg hK hbx hby).1 A M T hA hT hρ
  have hdp := dual_prod_le (d := d) hd hB (sumsq_gt hB hxB) (sumsq_gt hB hyB) hg
  have hpg := pgcd_ne_zero hg
  have hvd := vgcd_dvd_pgcd (d := d) (by omega) hx hy
  have hΔ : (vgcd (d := d) x y : ℝ) ^ 2 ≤ (pgcd x y : ℝ) ^ 2 := by
    have : (vgcd (d := d) x y).natAbs ≤ (pgcd x y).natAbs :=
      Nat.le_of_dvd (Int.natAbs_pos.mpr hpg) (Int.natAbs_dvd_natAbs.mpr hvd)
    have h' : |(vgcd (d := d) x y : ℝ)| ≤ |(pgcd x y : ℝ)| := by
      rw [← Int.cast_abs, ← Int.cast_abs, Int.abs_eq_natAbs, Int.abs_eq_natAbs]
      exact_mod_cast this
    rw [← sq_abs, ← sq_abs (pgcd x y : ℝ)]
    exact pow_le_pow_left₀ (abs_nonneg _) h' 2
  refine h1.trans ?_
  set N2 := Fintype.card (Mon d n) - 2
  rw [show |(vgcd (d := d) x y : ℝ)| ^ 2 = (vgcd (d := d) x y : ℝ) ^ 2 from sq_abs _]
  calc 64 * 9 ^ N2 * ((forms d n A).card : ℝ) *
        (‖dual1 (toE (nu (d := d) x)) (toE (nu (d := d) y))‖ *
          ‖dual2 (toE (nu (d := d) x)) (toE (nu (d := d) y))‖) * (vgcd (d := d) x y : ℝ) ^ 2 / A ^ 2
      ≤ 64 * 9 ^ N2 * ((forms d n A).card : ℝ) *
        ((Nat.factorial d : ℝ) ^ 2 / ((B ^ 2 / 4) ^ (d - 2) * gram x y)) * (pgcd x y : ℝ) ^ 2 /
          A ^ 2 := by
        gcongr
    _ = _ := by field_simp

/-- For `d ≥ 2`, primitive `K`-balanced points with `B/2 < |x| ≤ B`, `B/2 < |y|`,
`gram x y > θ²B²|y|²`, `K,T ≥ 0`, `A,B,θ > 0`, `M ≥ 1` and `vgcd ∣ M`, a pair-term bound subject to
the radius and window inequality `hcond`. -/
private lemma pairTerm_le_good (hd : 2 ≤ d) {x y : Fin (n + 1) → ℤ}
    (hx : IsPrim n x) (hy : IsPrim n y)
    {K : ℝ} (hK : 0 ≤ K) (hbx : Bal n K x) (hby : Bal n K y) {B θ : ℝ} (hB : 0 < B) (hθ : 0 < θ)
    (hxB : B / 2 < pnorm n x) (hxB' : pnorm n x ≤ B) (hyB : B / 2 < pnorm n y)
    (hang : θ ^ 2 * B ^ 2 * pnorm n y ^ 2 < gram x y) {A : ℝ} (hA : 0 < A) {M : ℕ} (hM : 1 ≤ M)
    (hdiv : (vgcd (d := d) x y : ℤ) ∣ M) {T : ℝ} (hT : 0 ≤ T)
    (hcond : 4 * ((((Fintype.card (Mon d n) - 2 : ℕ) : ℝ) * ((n + 1) ^ 2 * (K * K))) +
      T * (2 * ((Nat.factorial d : ℝ) / ((B / 2) ^ d * θ)))) ≤ A) :
    pairTerm (forms d n A) (win M T) x y ≤
      512 * (Fintype.card (Mon d n) - 2 : ℕ) * 5 ^ (Fintype.card (Mon d n) - 2 - 1) *
        (forms d n A).card * ((Nat.factorial d : ℝ) / ((B / 2) ^ d * θ)) ^ 2 * (M : ℝ) ^ 2 *
        ((((Fintype.card (Mon d n) - 2 : ℕ) : ℝ) * ((n + 1) ^ 2 * (K * K))) +
          T * (2 * ((Nat.factorial d : ℝ) / ((B / 2) ^ d * θ)))) / A ^ 3 := by
  have hx0 := prim_ne n hx
  have hy0 := prim_ne n hy
  have hg : 0 < gram x y := lt_of_le_of_lt (by positivity) hang
  set E := (Nat.factorial d : ℝ) / ((B / 2) ^ d * θ)
  have hE : 0 ≤ E := by positivity
  have hang' : θ ^ 2 * ((∑ i, (x i : ℝ) ^ 2) * (∑ i, (y i : ℝ) ^ 2)) ≤ gram x y := by
    rw [← pnorm_sq y]
    calc θ ^ 2 * ((∑ i, (x i : ℝ) ^ 2) * pnorm n y ^ 2) ≤ θ ^ 2 * (B ^ 2 * pnorm n y ^ 2) := by
          gcongr; exact sumsq_le hxB'
      _ ≤ gram x y := by linarith
  obtain ⟨hw1, hw2⟩ := dual_le_of_angle (d := d) hd hB hθ (sumsq_gt hB hxB) (sumsq_gt hB hyB) hang'
  set ρ := (((Fintype.card (Mon d n) - 2 : ℕ) : ℝ) * ((n + 1) ^ 2 * (K * K)))
  have hρ0 : 0 ≤ ρ := by positivity
  have hsum : ‖dual1 (toE (nu (d := d) x)) (toE (nu (d := d) y))‖ +
      ‖dual2 (toE (nu (d := d) x)) (toE (nu (d := d) y))‖ ≤ 2 * E := by linarith
  have hcond' : 4 * (ρ + T * (‖dual1 (toE (nu (d := d) x)) (toE (nu (d := d) y))‖ +
      ‖dual2 (toE (nu (d := d) x)) (toE (nu (d := d) y))‖)) ≤ A := by
    have : T * (‖dual1 (toE (nu (d := d) x)) (toE (nu (d := d) y))‖ +
      ‖dual2 (toE (nu (d := d) x)) (toE (nu (d := d) y))‖) ≤ T * (2 * E) :=
      mul_le_mul_of_nonneg_left hsum hT
    linarith
  have h2 := (pair_term_bound (d := d) hd hx0 hy0 hg hK hbx hby).2 A M T hA hT hdiv hcond'
  have hΔ : |(vgcd (d := d) x y : ℝ)| ≤ M := by
    have hM0 : (M : ℤ) ≠ 0 := by exact_mod_cast (show M ≠ 0 by omega)
    have := Int.le_of_dvd (by exact_mod_cast (show 0 < M by omega)) ((dvd_abs _ _).mpr hdiv)
    rw [← Int.cast_abs]; exact_mod_cast (abs_dvd_abs _ _ |>.mpr hdiv |> fun h =>
      Int.le_of_dvd (by exact_mod_cast (show 0 < M by omega)) (by simpa using h))
  refine h2.trans ?_
  have hΔ2 : |(vgcd (d := d) x y : ℝ)| ^ 2 ≤ (M : ℝ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hΔ 2
  have hww : ‖dual1 (toE (nu (d := d) x)) (toE (nu (d := d) y))‖ *
      ‖dual2 (toE (nu (d := d) x)) (toE (nu (d := d) y))‖ ≤ E ^ 2 := by
    rw [sq]; exact mul_le_mul hw1 hw2 (norm_nonneg _) hE
  gcongr

private lemma natAbs_cast_eq (z : ℤ) : ((z.natAbs : ℕ) : ℝ) = |(z : ℝ)| := by
  rw [← Int.cast_natCast, ← Int.abs_eq_natAbs, Int.cast_abs]

private lemma pgcd_natAbs_le {x y : Fin (n + 1) → ℤ} (hg : 0 < gram x y)
    {B : ℝ} (hx : pnorm n x ≤ B)
    (hy : pnorm n y ≤ B) : ((pgcd x y).natAbs : ℝ) ≤ 2 * B ^ 2 := by
  have hpg := pgcd_ne_zero hg
  obtain ⟨⟨i, j⟩, -, hij⟩ : ∃ p ∈ (Finset.univ : Finset (Fin (n + 1) × Fin (n + 1))),
      x p.1 * y p.2 - x p.2 * y p.1 ≠ 0 := by
    by_contra h; push Not at h
    exact hpg (Finset.gcd_eq_zero_iff.mpr h)
  have hdvd : pgcd x y ∣ x i * y j - x j * y i :=
    Finset.gcd_dvd (f := fun p : Fin (n + 1) × Fin (n + 1) => x p.1 * y p.2 - x p.2 * y p.1)
      (Finset.mem_univ (i, j))
  have hle : (pgcd x y).natAbs ≤ (x i * y j - x j * y i).natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.mpr hij) (Int.natAbs_dvd_natAbs.mpr hdvd)
  have hB0 : 0 ≤ B := (Real.sqrt_nonneg _).trans hx
  calc ((pgcd x y).natAbs : ℝ) ≤ ((x i * y j - x j * y i).natAbs : ℝ) := by exact_mod_cast hle
    _ = |(x i : ℝ) * y j - x j * y i| := by rw [natAbs_cast_eq]; push_cast; ring_nf
    _ ≤ |(x i : ℝ) * y j| + |(x j : ℝ) * y i| := abs_sub _ _
    _ = |(x i : ℝ)| * |(y j : ℝ)| + |(x j : ℝ)| * |(y i : ℝ)| := by rw [abs_mul, abs_mul]
    _ ≤ B * B + B * B := by
        gcongr
        · exact (abs_le_pnorm x i).trans hx
        · exact (abs_le_pnorm y j).trans hy
        · exact (abs_le_pnorm x j).trans hx
        · exact (abs_le_pnorm y i).trans hy
    _ = 2 * B ^ 2 := by ring

/-- For `d ≥ 1` and primitive points of length at most `B` with positive Gram determinant, if `vgcd`
does not divide `modulus w k`, some member of `badQ w k ⌊2B²⌋₊` divides `pgcd`. -/
private lemma bad_pair_q (hd : 1 ≤ d) {x y : Fin (n + 1) → ℤ} (hx : IsPrim n x) (hy : IsPrim n y)
    (hg : 0 < gram x y) {B : ℝ} (hxB : pnorm n x ≤ B) (hyB : pnorm n y ≤ B) (w k : ℕ)
    (hbad : ¬ (vgcd (d := d) x y : ℤ) ∣ (modulus w k : ℕ)) :
    ∃ q ∈ badQ w k ⌊2 * B ^ 2⌋₊, (q : ℤ) ∣ pgcd x y := by
  set v := (vgcd (d := d) x y).natAbs
  have hv : v ≠ 0 := Int.natAbs_ne_zero.mpr (vgcd_ne_zero (d := d) hd (prim_ne n hy) hg.ne')
  have hnd : ¬ v ∣ modulus w k := by
    intro h
    apply hbad
    have : (vgcd (d := d) x y).natAbs ∣ ((modulus w k : ℕ) : ℤ).natAbs := by
      rw [Int.natAbs_natCast]; exact h
    exact Int.natAbs_dvd_natAbs.mp this
  obtain ⟨q, hq, hqv⟩ := exists_badQ w k hv hnd
  have hvd := vgcd_dvd_pgcd (d := d) hd hx hy
  have hvle : v ≤ ⌊2 * B ^ 2⌋₊ := by
    have h1 : v ≤ (pgcd x y).natAbs :=
      Nat.le_of_dvd (Int.natAbs_pos.mpr (pgcd_ne_zero hg)) (Int.natAbs_dvd_natAbs.mpr hvd)
    have h2 := pgcd_natAbs_le hg hxB hyB
    exact Nat.le_floor ((by exact_mod_cast h1 : (v : ℝ) ≤ (pgcd x y).natAbs).trans h2)
  refine ⟨q, badQ_mono hvle hq, ?_⟩
  exact (Int.natCast_dvd.mpr hqv).trans hvd

/-- For `d ≥ 1`, `n ≥ 4`, `B,L > 0` and primitive `L`-balanced `y` with `B/2 < |y| ≤ B`, a bound on
the sum of `pgcd² / gram` over a finite set of primitive `x` with `|x| ≤ B`, positive Gram
determinant and `vgcd` not dividing `modulus w k`. -/
private lemma bad_sum_y (hd : 1 ≤ d) (hn : 4 ≤ n) {y : Fin (n + 1) → ℤ} (hy : IsPrim n y) {B : ℝ}
    (hB : 0 < B) (hyB : B / 2 < pnorm n y) (hyB' : pnorm n y ≤ B) {L : ℝ} (hL : 0 < L)
    {ℓ : Fin n → Fin (n + 1) → ℤ} (hℓ : LinearIndependent ℝ (fun j i => (ℓ j i : ℝ)))
    (hℓy : ∀ j, ∑ i, ℓ j i * y i = 0 ∧ pnorm n (ℓ j) ≤ L) (w k : ℕ)
    (X : Finset (Fin (n + 1) → ℤ)) (hX : ∀ x ∈ X, IsPrim n x ∧ pnorm n x ≤ B) :
    ∑ x ∈ X.filter (fun x => 0 < gram x y ∧ ¬ (vgcd (d := d) x y : ℤ) ∣ (modulus w k : ℕ)),
        (pgcd x y : ℝ) ^ 2 / gram x y ≤
      (2 / (w + 1) + 1 / 4 ^ k) *
        (2 * (8 * (5 * 3 ^ n) * (1 * B * L) ^ n / (1 * B) ^ 2 / pnorm n y ^ 2)) := by
  classical
  set R := ⌊2 * B ^ 2⌋₊
  set Qs := badQ w k R
  set Xb := X.filter (fun x => 0 < gram x y ∧ ¬ (vgcd (d := d) x y : ℤ) ∣ (modulus w k : ℕ))
  set f : (Fin (n + 1) → ℤ) → ℝ := fun x => (pgcd x y : ℝ) ^ 2 / gram x y
  set c := 2 * (8 * (5 * 3 ^ n) * (1 * B * L) ^ n / (1 * B) ^ 2 / pnorm n y ^ 2)
  have hf0 : ∀ x ∈ Xb, 0 ≤ f x := fun x hx => by
    have := (Finset.mem_filter.mp hx).2.1; simp only [f]; positivity
  have hy0 := prim_ne n hy
  have step1 : ∀ x ∈ Xb, f x ≤ ∑ q ∈ Qs, (if (q : ℤ) ∣ pgcd x y then f x else 0) := by
    intro x hx
    obtain ⟨hxX, hg, hbad⟩ := Finset.mem_filter.mp hx
    obtain ⟨q, hq, hqd⟩ := bad_pair_q (d := d) hd (hX x hxX).1 hy hg (hX x hxX).2 hyB' w k hbad
    have := Finset.single_le_sum (f := fun q : ℕ => if (q : ℤ) ∣ pgcd x y then f x else 0)
      (fun q _ => by split_ifs; exacts [hf0 x hx, le_refl _]) hq
    simpa [hqd] using this
  have hc0 : 0 ≤ c := by
    have : 0 ≤ pnorm n y := Real.sqrt_nonneg _
    simp only [c]; positivity
  calc ∑ x ∈ Xb, f x ≤ ∑ x ∈ Xb, ∑ q ∈ Qs, (if (q : ℤ) ∣ pgcd x y then f x else 0) :=
        Finset.sum_le_sum step1
    _ = ∑ q ∈ Qs, ∑ x ∈ Xb.filter (fun x => (q : ℤ) ∣ pgcd x y), f x := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun q _ => (Finset.sum_filter _ _).symm
    _ ≤ ∑ q ∈ Qs, c * (q : ℝ) ^ 2 / (q : ℝ) ^ n := by
        refine Finset.sum_le_sum fun q hq => ?_
        have hq1 : 1 ≤ q := one_le_of_mem_badQ hq
        have hps := pair_sum_y_weighted hn hy hy0 hB hyB hL hℓ hℓy hq1 one_pos X
          (fun x hx => (hX x hx).2)
        refine le_trans ?_ hps
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun x hx _ => ?_
        · intro x hx
          obtain ⟨hxb, hqd⟩ := Finset.mem_filter.mp hx
          obtain ⟨hxX, hg, -⟩ := Finset.mem_filter.mp hxb
          refine Finset.mem_filter.mpr ⟨hxX, hqd, hg, ?_⟩
          calc gram x y ≤ (∑ i, (x i : ℝ) ^ 2) * (∑ i, (y i : ℝ) ^ 2) := gram_le x y
            _ ≤ B ^ 2 * pnorm n y ^ 2 := by
                rw [← pnorm_sq y]
                gcongr
                exact sumsq_le (hX x hxX).2
            _ = 1 ^ 2 * B ^ 2 * pnorm n y ^ 2 := by ring
        · have := (Finset.mem_filter.mp hx).2.2.1; positivity
    _ ≤ ∑ q ∈ Qs, c * ((q : ℝ) ^ 2)⁻¹ := by
        refine Finset.sum_le_sum fun q hq => ?_
        have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast one_le_of_mem_badQ hq
        rw [mul_div_assoc]
        refine mul_le_mul_of_nonneg_left ?_ hc0
        rw [div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ (by positivity), ← pow_add]
        exact pow_le_pow_right₀ hq1 (by omega)
    _ = c * ∑ q ∈ Qs, ((q : ℝ) ^ 2)⁻¹ := by rw [Finset.mul_sum]
    _ ≤ c * (2 / (w + 1) + 1 / 4 ^ k) := by gcongr; exact sum_badQ_le w k R
    _ = _ := by ring

private lemma mem_balPts {B K : ℝ} {x : Fin (n + 1) → ℤ} :
    x ∈ balPts n B K ↔ (IsPrim n x ∧ B / 2 < pnorm n x ∧ pnorm n x ≤ B) ∧ Bal n K x := by
  classical
  simp only [balPts, Finset.mem_filter, mem_pts]

open Classical in
/-- For `d ≥ 3`, `n ≥ 4`, `A,B,K,θ > 0`, `T ≥ 0` and the radius and window bounds `hρ₁`, `hρ₂`,
`hcond`, an upper bound on the sum over `x ∈ balPts n B K` for fixed `y ∈ balPts n B K`. -/
private theorem sum_x_le (hd : 3 ≤ d) (hn : 4 ≤ n) {A B K θ T : ℝ} {w k : ℕ}
    (hA : 0 < A) (hB : 0 < B)
    (hK : 0 < K) (hθ : 0 < θ) (hT : 0 ≤ T)
    (hρ₁ : 4 * (((Fintype.card (Mon d n) - 1 : ℕ) : ℝ) * ((n + 1) * K)) ≤ A)
    (hρ₂ : 4 * (((Fintype.card (Mon d n) - 2 : ℕ) : ℝ) * ((n + 1) ^ 2 * (K * K))) ≤ A)
    (hcond : 4 * ((((Fintype.card (Mon d n) - 2 : ℕ) : ℝ) * ((n + 1) ^ 2 * (K * K))) +
      T * (2 * ((Nat.factorial d : ℝ) / ((B / 2) ^ d * θ)))) ≤ A)
    {y : Fin (n + 1) → ℤ} (hy : y ∈ balPts n B K) :
    ∑ x ∈ balPts n B K, pairTerm (forms d n A) (win (modulus w k) T) x y ≤
      2 * (2 * ((forms d n A).card * (2 * 9 ^ (Fintype.card (Mon d n) - 1) * Nat.factorial d) /
        (A * (B / 2) ^ d))) +
      64 * 9 ^ (Fintype.card (Mon d n) - 2) * (forms d n A).card * (Nat.factorial d : ℝ) ^ 2 /
        ((B ^ 2 / 4) ^ (d - 2) * A ^ 2) *
        (2 * (8 * (5 * 3 ^ n) * (θ * B * K) ^ n / (θ * B) ^ 2 / pnorm n y ^ 2) * (1 : ℝ) ^ 2 /
            (1 : ℝ) ^ n +
          (2 / (w + 1) + 1 / 4 ^ k) *
            (2 * (8 * (5 * 3 ^ n) * (1 * B * K) ^ n / (1 * B) ^ 2 / pnorm n y ^ 2))) +
      (balPts n B K).card * (512 * (Fintype.card (Mon d n) - 2 : ℕ) *
        5 ^ (Fintype.card (Mon d n) - 2 - 1) * (forms d n A).card *
        ((Nat.factorial d : ℝ) / ((B / 2) ^ d * θ)) ^ 2 * (modulus w k : ℝ) ^ 2 *
        ((((Fintype.card (Mon d n) - 2 : ℕ) : ℝ) * ((n + 1) ^ 2 * (K * K))) +
          T * (2 * ((Nat.factorial d : ℝ) / ((B / 2) ^ d * θ)))) / A ^ 3) := by
  set X := balPts n B K
  set F := forms d n A
  set M := modulus w k
  set W := win M T
  obtain ⟨⟨hyP, hyB, hyB'⟩, hby⟩ := mem_balPts.mp hy
  have hy0 := prim_ne n hyP
  obtain ⟨ℓ, hℓ, hℓy⟩ := hby
  have hby : Bal n K y := ⟨ℓ, hℓ, hℓy⟩
  have hM : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr (modulus_ne_zero w k)
  set Cd := (F.card : ℝ) * (2 * 9 ^ (Fintype.card (Mon d n) - 1) * Nat.factorial d) /
    (A * (B / 2) ^ d)
  set CP := 64 * 9 ^ (Fintype.card (Mon d n) - 2) * (F.card : ℝ) * (Nat.factorial d : ℝ) ^ 2 /
    ((B ^ 2 / 4) ^ (d - 2) * A ^ 2)
  set CG := 512 * (Fintype.card (Mon d n) - 2 : ℕ) * 5 ^ (Fintype.card (Mon d n) - 2 - 1) *
    (F.card : ℝ) * ((Nat.factorial d : ℝ) / ((B / 2) ^ d * θ)) ^ 2 * (M : ℝ) ^ 2 *
    ((((Fintype.card (Mon d n) - 2 : ℕ) : ℝ) * ((n + 1) ^ 2 * (K * K))) +
      T * (2 * ((Nat.factorial d : ℝ) / ((B / 2) ^ d * θ)))) / A ^ 3
  have hCP : 0 ≤ CP := by positivity
  have hCG : 0 ≤ CG := by positivity
  have hCd : 0 ≤ Cd := by positivity
  set f := fun x => pairTerm F W x y
  -- split off the diagonal
  rw [← Finset.sum_filter_add_sum_filter_not X (fun x => gram x y = 0)]
  rw [← Finset.sum_filter_add_sum_filter_not (X.filter fun x => ¬ gram x y = 0)
    (fun x => gram x y ≤ θ ^ 2 * B ^ 2 * pnorm n y ^ 2)]
  rw [← Finset.sum_filter_add_sum_filter_not ((X.filter fun x => ¬ gram x y = 0).filter
    fun x => ¬ gram x y ≤ θ ^ 2 * B ^ 2 * pnorm n y ^ 2)
    (fun x => (vgcd (d := d) x y : ℤ) ∣ (M : ℕ))]
  have hdiag : ∑ x ∈ X.filter (fun x => gram x y = 0), f x ≤ 2 * (2 * Cd) := by
    have hsub : X.filter (fun x => gram x y = 0) ⊆ {y, -y} := by
      intro x hx
      obtain ⟨hxX, hg⟩ := Finset.mem_filter.mp hx
      obtain ⟨⟨hxP, -, -⟩, -⟩ := mem_balPts.mp hxX
      rcases eq_or_eq_neg_of_gram hxP hyP hg with h | h
      · simp [h]
      · simp [h]
    have hcard : (X.filter (fun x => gram x y = 0)).card ≤ 2 :=
      (Finset.card_le_card hsub).trans (Finset.card_le_two)
    calc ∑ x ∈ X.filter (fun x => gram x y = 0), f x ≤
        ∑ _x ∈ X.filter (fun x => gram x y = 0), 2 * Cd := by
          refine Finset.sum_le_sum fun x hx => ?_
          obtain ⟨hxX, hg⟩ := Finset.mem_filter.mp hx
          obtain ⟨⟨hxP, hxB, -⟩, hbx⟩ := mem_balPts.mp hxX
          refine pairTerm_diag F hT x y ?_ fun t => cnt1_le_uniform (d := d) (by omega) hxP hK.le
            hbx hB hxB hA hρ₁ t
          rcases eq_or_eq_neg_of_gram hxP hyP hg with h | h
          · exact Or.inl h
          · exact Or.inr h
      _ = (X.filter (fun x => gram x y = 0)).card * (2 * Cd) := by simp
      _ ≤ 2 * (2 * Cd) := by
          gcongr
          exact_mod_cast hcard
  have hsmall : ∑ x ∈ (X.filter fun x => ¬ gram x y = 0).filter
      (fun x => gram x y ≤ θ ^ 2 * B ^ 2 * pnorm n y ^ 2), f x ≤
      CP * (2 * (8 * (5 * 3 ^ n) * (θ * B * K) ^ n / (θ * B) ^ 2 / pnorm n y ^ 2) * (1 : ℝ) ^ 2 /
        (1 : ℝ) ^ n) := by
    have hps := pair_sum_y_weighted hn hyP hy0 hB hyB hK hℓ hℓy (le_refl 1) hθ X
      (fun x hx => (mem_balPts.mp hx).1.2.2)
    push_cast at hps
    calc _ ≤ ∑ x ∈ (X.filter fun x => ¬ gram x y = 0).filter
          (fun x => gram x y ≤ θ ^ 2 * B ^ 2 * pnorm n y ^ 2),
            CP * ((pgcd x y : ℝ) ^ 2 / gram x y) := by
          refine Finset.sum_le_sum fun x hx => ?_
          obtain ⟨hx1, -⟩ := Finset.mem_filter.mp hx
          obtain ⟨hxX, hg⟩ := Finset.mem_filter.mp hx1
          obtain ⟨⟨hxP, hxB, -⟩, hbx⟩ := mem_balPts.mp hxX
          exact pairTerm_le_gcd (d := d) (by omega) hxP hyP hK.le hbx hby hB hxB hyB
            (lt_of_le_of_ne (gram_nonneg x y) (Ne.symm hg)) hA hρ₂ M hT
      _ = CP * ∑ x ∈ (X.filter fun x => ¬ gram x y = 0).filter
          (fun x => gram x y ≤ θ ^ 2 * B ^ 2 * pnorm n y ^ 2), (pgcd x y : ℝ) ^ 2 / gram x y := by
          rw [Finset.mul_sum]
      _ ≤ CP * ∑ x ∈ X.filter (fun x => (1 : ℤ) ∣ pgcd x y ∧ 0 < gram x y ∧
          gram x y ≤ θ ^ 2 * B ^ 2 * pnorm n y ^ 2), (pgcd x y : ℝ) ^ 2 / gram x y := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_) hCP
          · intro x hx
            obtain ⟨hx1, h2⟩ := Finset.mem_filter.mp hx
            obtain ⟨hxX, hg⟩ := Finset.mem_filter.mp hx1
            exact Finset.mem_filter.mpr ⟨hxX, one_dvd _,
              lt_of_le_of_ne (gram_nonneg x y) (Ne.symm hg), h2⟩
          · intro x hx _
            have := (Finset.mem_filter.mp hx).2.2.1; positivity
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left (le_trans ?_ hps) hCP
          exact le_of_eq (by congr 1)
  have hbad : ∑ x ∈ ((X.filter fun x => ¬ gram x y = 0).filter
      fun x => ¬ gram x y ≤ θ ^ 2 * B ^ 2 * pnorm n y ^ 2).filter
      (fun x => ¬ (vgcd (d := d) x y : ℤ) ∣ (M : ℕ)), f x ≤
      CP * ((2 / (w + 1) + 1 / 4 ^ k) *
        (2 * (8 * (5 * 3 ^ n) * (1 * B * K) ^ n / (1 * B) ^ 2 / pnorm n y ^ 2))) := by
    have hbs := bad_sum_y (d := d) (by omega) hn hyP hB hyB hyB' hK hℓ hℓy w k X
      (fun x hx => ⟨(mem_balPts.mp hx).1.1, (mem_balPts.mp hx).1.2.2⟩)
    calc _ ≤ ∑ x ∈ ((X.filter fun x => ¬ gram x y = 0).filter
          fun x => ¬ gram x y ≤ θ ^ 2 * B ^ 2 * pnorm n y ^ 2).filter
          (fun x => ¬ (vgcd (d := d) x y : ℤ) ∣ (M : ℕ)), CP * ((pgcd x y : ℝ) ^ 2 / gram x y) := by
          refine Finset.sum_le_sum fun x hx => ?_
          obtain ⟨hx1, -⟩ := Finset.mem_filter.mp hx
          obtain ⟨hx2, -⟩ := Finset.mem_filter.mp hx1
          obtain ⟨hxX, hg⟩ := Finset.mem_filter.mp hx2
          obtain ⟨⟨hxP, hxB, -⟩, hbx⟩ := mem_balPts.mp hxX
          exact pairTerm_le_gcd (d := d) (by omega) hxP hyP hK.le hbx hby hB hxB hyB
            (lt_of_le_of_ne (gram_nonneg x y) (Ne.symm hg)) hA hρ₂ M hT
      _ = CP * ∑ x ∈ ((X.filter fun x => ¬ gram x y = 0).filter
          fun x => ¬ gram x y ≤ θ ^ 2 * B ^ 2 * pnorm n y ^ 2).filter
          (fun x => ¬ (vgcd (d := d) x y : ℤ) ∣ (M : ℕ)), (pgcd x y : ℝ) ^ 2 / gram x y := by
          rw [Finset.mul_sum]
      _ ≤ CP * ∑ x ∈ X.filter (fun x => 0 < gram x y ∧ ¬ (vgcd (d := d) x y : ℤ) ∣ (M : ℕ)),
          (pgcd x y : ℝ) ^ 2 / gram x y := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_) hCP
          · intro x hx
            obtain ⟨hx1, h3⟩ := Finset.mem_filter.mp hx
            obtain ⟨hx2, -⟩ := Finset.mem_filter.mp hx1
            obtain ⟨hxX, hg⟩ := Finset.mem_filter.mp hx2
            exact Finset.mem_filter.mpr ⟨hxX, lt_of_le_of_ne (gram_nonneg x y) (Ne.symm hg), h3⟩
          · intro x hx _
            have := (Finset.mem_filter.mp hx).2.1; positivity
      _ ≤ _ := mul_le_mul_of_nonneg_left hbs hCP
  have hgood : ∑ x ∈ ((X.filter fun x => ¬ gram x y = 0).filter
      fun x => ¬ gram x y ≤ θ ^ 2 * B ^ 2 * pnorm n y ^ 2).filter
      (fun x => (vgcd (d := d) x y : ℤ) ∣ (M : ℕ)), f x ≤ X.card * CG := by
    calc _ ≤ ∑ _x ∈ ((X.filter fun x => ¬ gram x y = 0).filter
          fun x => ¬ gram x y ≤ θ ^ 2 * B ^ 2 * pnorm n y ^ 2).filter
          (fun x => (vgcd (d := d) x y : ℤ) ∣ (M : ℕ)), CG := by
          refine Finset.sum_le_sum fun x hx => ?_
          obtain ⟨hx1, hdv⟩ := Finset.mem_filter.mp hx
          obtain ⟨hx2, hang⟩ := Finset.mem_filter.mp hx1
          obtain ⟨hxX, -⟩ := Finset.mem_filter.mp hx2
          obtain ⟨⟨hxP, hxB, hxB'⟩, hbx⟩ := mem_balPts.mp hxX
          push Not at hang
          exact pairTerm_le_good (d := d) (by omega) hxP hyP hK.le hbx hby hB hθ hxB hxB' hyB hang
            hA hM hdv hT hcond
      _ = (((X.filter fun x => ¬ gram x y = 0).filter
          fun x => ¬ gram x y ≤ θ ^ 2 * B ^ 2 * pnorm n y ^ 2).filter
          (fun x => (vgcd (d := d) x y : ℤ) ∣ (M : ℕ))).card * CG := by simp
      _ ≤ X.card * CG := by
          gcongr
          exact (Finset.filter_subset _ _).trans ((Finset.filter_subset _ _).trans
            (Finset.filter_subset _ _))
  have := add_le_add (add_le_add hdiag (add_le_add hsmall hgood)) hbad
  linarith

private lemma card_box_le {ι : Type*} [Fintype ι] (S : Finset (ι → ℤ)) {R : ℝ} (hR : 1 ≤ R)
    (h : ∀ a ∈ S, ∀ i, |(a i : ℝ)| ≤ R) : (S.card : ℝ) ≤ (3 * R) ^ Fintype.card ι := by
  classical
  have hsub : S ⊆ Fintype.piFinset fun _ => Finset.Icc (-⌊R⌋) ⌊R⌋ := by
    intro a ha
    rw [Fintype.mem_piFinset]
    intro i
    have := h a ha i
    rw [abs_le] at this
    rw [Finset.mem_Icc]
    constructor
    · have h1 : -(a i) ≤ ⌊R⌋ := Int.le_floor.mpr (by push_cast; linarith [this.1])
      omega
    · exact Int.le_floor.mpr this.2
  have hc := Finset.card_le_card hsub
  rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Int.card_Icc] at hc
  have hz : 0 ≤ ⌊R⌋ := Int.floor_nonneg.mpr (by linarith)
  have e : (((⌊R⌋ + 1 - -⌊R⌋).toNat : ℕ) : ℝ) = 2 * ⌊R⌋ + 1 := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]; push_cast; ring
  calc (S.card : ℝ) ≤ (((⌊R⌋ + 1 - -⌊R⌋).toNat ^ Fintype.card ι : ℕ) : ℝ) := by exact_mod_cast hc
    _ = (2 * (⌊R⌋ : ℝ) + 1) ^ Fintype.card ι := by push_cast; rw [e]
    _ ≤ (3 * R) ^ Fintype.card ι := by
        have h0 : (0 : ℝ) ≤ ⌊R⌋ := by exact_mod_cast hz
        exact pow_le_pow_left₀ (by linarith) (by linarith [Int.floor_le R]) _

/-- For `A ≥ 1`, the number of integer coefficient vectors of length at most `A` is at most
`(3A)^#Mon`. -/
lemma card_forms_le {A : ℝ} (hA : 1 ≤ A) :
    ((forms d n A).card : ℝ) ≤ (3 * A) ^ Fintype.card (Mon d n) := by
  classical
  refine card_box_le _ hA fun a ha i => ?_
  have hA' : lengthVec d n a ≤ A := by simpa [forms] using ha
  exact (PrimitiveLimit.coordinate_bound d n a i).trans hA'

private lemma card_balPts_le {B K : ℝ} (hB : 1 ≤ B) :
    ((balPts n B K).card : ℝ) ≤ (3 * B) ^ (n + 1) := by
  classical
  have := card_box_le (balPts n B K) hB fun x hx i =>
    (abs_le_pnorm x i).trans (mem_balPts.mp hx).1.2.2
  simpa using this

open Classical in
/-- An explicit bound on the sum over `forms d n A` of squared discrepancies between exact and
normalised near-zero counts on `balPts n B K` for `3 ≤ d ≤ n`, `n ≥ 4`, `A,B ≥ 1`, `K,θ > 0`,
`τ ≥ 0`, `K^n = Q^n B`, the radius bounds `hρ₁`, `hρ₂` and `16τ d! 2^d ≤ θ`. -/
theorem var_explicit (hd : 3 ≤ d) (h₁ : d ≤ n) (hn : 4 ≤ n) {A B K Q θ τ : ℝ} {w k : ℕ}
    (hA : 1 ≤ A) (hB : 1 ≤ B) (hK : 0 < K) (hKn : K ^ n = Q ^ n * B) (hθ : 0 < θ) (hτ : 0 ≤ τ)
    (hρ₁ : 4 * (((Fintype.card (Mon d n) - 1 : ℕ) : ℝ) * ((n + 1) * K)) ≤ A)
    (hρ₂ : 8 * (((Fintype.card (Mon d n) - 2 : ℕ) : ℝ) * ((n + 1) ^ 2 * (K * K))) ≤ A)
    (hτθ : 16 * τ * ((Nat.factorial d : ℝ) * 2 ^ d) ≤ θ) :
    ∑ a ∈ forms d n A, (zeros d n (balPts n B K) a -
        near d n (balPts n B K) (modulus w k) (τ * A * B ^ d) a) ^ 2 ≤
      (forms d n A).card * (8 * 9 ^ (Fintype.card (Mon d n) - 1) * (Nat.factorial d : ℝ) *
        3 ^ (n + 1) * 2 ^ d) * (B ^ (n + 1 - d) / A) +
      (forms d n A).card * ((3 ^ (n + 1) * 64 * 9 ^ (Fintype.card (Mon d n) - 2) *
        (Nat.factorial d : ℝ) ^ 2 * 4 ^ (d - 2) * 80 * 3 ^ n * 4) * Q ^ n *
        (θ ^ (n - 2) + (2 / (w + 1) + 1 / 4 ^ k))) * (B ^ (n + 1 - d) / A) ^ 2 +
      (forms d n A).card * ((3 ^ (2 * (n + 1)) * 512 * ((Fintype.card (Mon d n) - 2 : ℕ) : ℝ) *
        5 ^ (Fintype.card (Mon d n) - 2 - 1) * ((Nat.factorial d : ℝ) * 2 ^ d) ^ 2) *
        (modulus w k : ℝ) ^ 2 / θ ^ 2 *
        ((((Fintype.card (Mon d n) - 2 : ℕ) : ℝ) * ((n + 1) ^ 2 * (K * K))) / A +
          2 * τ * ((Nat.factorial d : ℝ) * 2 ^ d) / θ)) * (B ^ (n + 1 - d) / A) ^ 2 := by
  have hA0 : 0 < A := by linarith
  have hB0 : 0 < B := by linarith
  set X := balPts n B K
  set F := forms d n A
  set M := modulus w k
  set T := τ * A * B ^ d
  set f := (Nat.factorial d : ℝ)
  set E := f / ((B / 2) ^ d * θ)
  set ρ₂ := (((Fintype.card (Mon d n) - 2 : ℕ) : ℝ) * ((n + 1) ^ 2 * (K * K)))
  have hf : 0 < f := by positivity
  have hT : 0 ≤ T := by positivity
  have hρ0 : 0 ≤ ρ₂ := by positivity
  have hTE : T * (2 * E) = 2 * τ * A * (f * 2 ^ d) / θ := by
    simp only [T, E, div_pow]; field_simp
  have hcond : 4 * (ρ₂ + T * (2 * E)) ≤ A := by
    rw [hTE]
    have h1 : 4 * (2 * τ * A * (f * 2 ^ d) / θ) ≤ A / 2 := by
      have e : 4 * (2 * τ * A * (f * 2 ^ d) / θ) = A / 2 * (16 * τ * (f * 2 ^ d) / θ) := by
        field_simp; ring
      rw [e]
      have : 16 * τ * (f * 2 ^ d) / θ ≤ 1 := by rw [div_le_one hθ]; linarith
      nlinarith
    linarith
  have hρ₂' : 4 * ρ₂ ≤ A := by linarith
  rw [variance_eq, Finset.sum_comm]
  set Cd := (F.card : ℝ) * (2 * 9 ^ (Fintype.card (Mon d n) - 1) * f) / (A * (B / 2) ^ d)
  set CP := 64 * 9 ^ (Fintype.card (Mon d n) - 2) * (F.card : ℝ) * f ^ 2 /
    ((B ^ 2 / 4) ^ (d - 2) * A ^ 2)
  set CG := 512 * ((Fintype.card (Mon d n) - 2 : ℕ) : ℝ) * 5 ^ (Fintype.card (Mon d n) - 2 - 1) *
    (F.card : ℝ) * E ^ 2 * (M : ℝ) ^ 2 * (ρ₂ + T * (2 * E)) / A ^ 3
  set wq : ℝ := 2 / (w + 1) + 1 / 4 ^ k
  set Sm := 2 * (8 * (5 * 3 ^ n) * (θ * B * K) ^ n / (θ * B) ^ 2 * (4 / B ^ 2)) * (1 : ℝ) ^ 2 /
    (1 : ℝ) ^ n
  set Bd := 2 * (8 * (5 * 3 ^ n) * (1 * B * K) ^ n / (1 * B) ^ 2 * (4 / B ^ 2))
  have hCP : 0 ≤ CP := by positivity
  have hwq : 0 ≤ wq := by positivity
  have hstep : ∀ y ∈ X, ∑ x ∈ X, pairTerm F (win M T) x y ≤
      2 * (2 * Cd) + CP * (Sm + wq * Bd) + X.card * CG := by
    intro y hy
    have h := sum_x_le (d := d) (w := w) (k := k) hd hn hA0 hB0 hK hθ hT hρ₁ hρ₂' hcond hy
    refine h.trans ?_
    have hyB : B / 2 < pnorm n y := (mem_balPts.mp hy).1.2.1
    have hp : B ^ 2 / 4 < pnorm n y ^ 2 := by nlinarith
    have h4 : ∀ s : ℝ, 0 ≤ s → s / pnorm n y ^ 2 ≤ s * (4 / B ^ 2) := by
      intro s hs
      rw [div_le_iff₀ (by nlinarith)]
      calc s = s * (4 / B ^ 2) * (B ^ 2 / 4) := by field_simp
        _ ≤ s * (4 / B ^ 2) * pnorm n y ^ 2 := by gcongr
    have e1 : 2 * (8 * (5 * 3 ^ n) * (θ * B * K) ^ n / (θ * B) ^ 2 / pnorm n y ^ 2) * (1 : ℝ) ^ 2 /
        (1 : ℝ) ^ n ≤ Sm := by
      simp only [Sm]
      gcongr
      exact h4 _ (by positivity)
    have e2 : 2 * (8 * (5 * 3 ^ n) * (1 * B * K) ^ n / (1 * B) ^ 2 / pnorm n y ^ 2) ≤ Bd := by
      simp only [Bd]
      gcongr
      exact h4 _ (by positivity)
    have := add_le_add e1 (mul_le_mul_of_nonneg_left e2 hwq)
    have := mul_le_mul_of_nonneg_left this hCP
    linarith
  have hX : (X.card : ℝ) ≤ (3 * B) ^ (n + 1) := card_balPts_le hB
  calc ∑ y ∈ X, ∑ x ∈ X, pairTerm F (win M T) x y ≤
      ∑ _y ∈ X, (2 * (2 * Cd) + CP * (Sm + wq * Bd) + X.card * CG) := Finset.sum_le_sum hstep
    _ = X.card * (2 * (2 * Cd)) + X.card * (CP * (Sm + wq * Bd)) + X.card * (X.card * CG) := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ _ := by
        have a1 := FanoVarAlg.alg_diag (r := Fintype.card (Mon d n) - 1) (by omega : 2 ≤ d) h₁
          hA0 hB0 (Nat.cast_nonneg F.card) hf.le hX
        have a2 := FanoVarAlg.alg_small (f := f) (r := Fintype.card (Mon d n) - 2)
          (by omega : 2 ≤ d) h₁
          hA0 hB0 hθ (Nat.cast_nonneg F.card) hwq hK.le hKn hX
        have a3 := FanoVarAlg.alg_good (M := M) (r := Fintype.card (Mon d n) - 2)
          (by omega : 2 ≤ d) h₁
          hA0 hB0 hθ (Nat.cast_nonneg F.card) hf.le hρ0 hτ
          (Nat.cast_nonneg _) hX (Fintype.card (Mon d n) - 2)
        have ea : X.card * (2 * (2 * Cd)) = (X.card : ℝ) * (2 * (2 * ((F.card : ℝ) *
            (2 * 9 ^ (Fintype.card (Mon d n) - 1) * f) / (A * (B / 2) ^ d)))) := rfl
        have eg : (X.card : ℝ) * (X.card * CG) = (X.card : ℝ) * ((X.card : ℝ) *
            (512 * ((Fintype.card (Mon d n) - 2 : ℕ) : ℝ) * 5 ^ (Fintype.card (Mon d n) - 2 - 1) *
              (F.card : ℝ) * (f / ((B / 2) ^ d * θ)) ^ 2 * (M : ℝ) ^ 2 *
              (ρ₂ + τ * A * B ^ d * (2 * (f / ((B / 2) ^ d * θ)))) / A ^ 3)) := rfl
        rw [ea, eg]
        have := add_le_add (add_le_add a1 a2) a3
        refine this.trans (le_of_eq ?_)
        ring

end Core

end HassePrincipleRandomFano

end MathlibExt.NumberTheory.HassePrincipleRandomFanoWanted
