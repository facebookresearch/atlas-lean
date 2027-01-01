/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.NumberTheory.HassePrincipleRandomFano.Internal.RobustMarkov
import MathlibExt.Combinatorics.AP.VanDerWaerdenRatio

/-!
# Bounding forms with few normalised near-zeros despite passing real and small-prime tests
-/

@[expose] public section

namespace MathlibExt.NumberTheory.HassePrincipleRandomFanoWanted

namespace HassePrincipleRandomFano

namespace Core

open MvPolynomial Jets Finset Residues Filter RealPart PrimitiveLimit

variable {d n : ℕ}

private lemma mesh_anti {q Q : ℕ} (h : q ≤ Q) : ((1 : ℝ) / 2 ^ Q) ≤ ((1 : ℝ) / 2 ^ q) := by
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) h)

private lemma floor_ge_half {x : ℝ} (hx : 2 ≤ x) : x / 2 ≤ (⌊x⌋₊ : ℝ) := by
  have := Nat.lt_floor_add_one x
  linarith

open Classical in
/-- For `d ≥ 1`, `n ≥ 2`, `A > 0`, `|a| ≤ A` and `castVec d n a ∈ Gs c` for a configuration of level
at most `Q`, a normalised near-zero lower bound assuming `B ≥ 1`, `0 < τ ≤ #Mon · d / 2^Q`,
`k ≥ 1`, `w ≤ Q₁`, `Q₁ ≥ 1`, a positive local-product lower bound `P₀` and the size conditions
`hBm`, `hBL`, `hT`, `hQbig`. -/
private lemma near_lower (hd : 1 ≤ d) (hn : 2 ≤ n) {a : Vec d n} {A : ℝ} (hA : 0 < A)
    (ha : lengthVec d n a ≤ A) {c : Cfg n} (hc : castVec d n a ∈ Gs (d := d) c) {Q : ℕ}
    (hcQ : c.1 ≤ Q) {B : ℝ} (hB1 : 1 ≤ B) {τ : ℝ} (hτ : 0 < τ)
    (hτh : τ ≤ (Fintype.card (Mon d n) * d) * ((1 : ℝ) / 2 ^ Q)) {w k Q₁ : ℕ} (hk : 1 ≤ k)
    (hw : w ≤ Q₁) (hQ₁ : 1 ≤ Q₁) {P₀ : ℝ} (hP₀ : 0 < P₀)
    (hP : P₀ ≤ ∏ p ∈ (univ : Finset (PIdx Q₁)).filter (fun p => p.1 ≤ w),
        (@Medium.lcount d n p.1 ⟨pidx_prime p⟩ k a / (p.1 : ℝ) ^ (k * n)))
    (hBm : 2 * ((∏ p : PIdx Q₁, modA w k p : ℕ) : ℝ) ≤ B * ((1 : ℝ) / 2 ^ Q))
    (hBL : ((∏ p : PIdx Q₁, modA w k p : ℕ) : ℝ) * (Fintype.card (Mon d n) * d) ≤ B * τ)
    (hT : (modulus w k : ℝ) ≤ τ * A * B ^ d)
    (hQbig : 2 * 6 ^ (n + 1) * 2 ^ (n + 2) * ((Fintype.card (Mon d n) * d : ℝ)) *
      (modulus w k : ℝ) ≤ Q₁ * ((1 : ℝ) / 2 ^ Q) ^ n * τ * P₀) :
    ((1 : ℝ) / 2 ^ Q) ^ n * P₀ / (3 * 2 ^ (n + 2) * (Fintype.card (Mon d n) * d)) *
        (B ^ (n + 1) / (A * B ^ d)) ≤
      near d n (pts n B) (modulus w k) (τ * A * B ^ d) a := by
  set Λ : ℝ := Fintype.card (Mon d n) * d with hΛ
  have hN : 0 < Fintype.card (Mon d n) := Fintype.card_pos_iff.mpr ⟨pw 0⟩
  have hΛ0 : 0 < Λ := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have : (1 : ℝ) ≤ Fintype.card (Mon d n) := by exact_mod_cast hN
    positivity
  set h := ((1 : ℝ) / 2 ^ Q) with hh
  have hh0 : 0 < h := mesh_pos Q
  have hh' : h ≤ ((1 : ℝ) / 2 ^ c.1) := mesh_anti hcQ
  set m : ℕ := ∏ p : PIdx Q₁, modA w k p with hmdef
  set M : ℕ := modulus w k with hMdef
  have hm0 : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (prod_modA_neZero w k Q₁).out
  have hM1 : 1 ≤ M := by
    rw [hMdef]; unfold modulus
    exact Nat.one_le_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun p hp =>
      pow_ne_zero _ (Finset.mem_filter.mp hp).2.ne_zero)
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM1
  have hB0 : 0 < B := by linarith
  set T := τ * A * B ^ d with hTdef
  have hT0 : 0 < T := by positivity
  set L := 2 * B * τ / Λ with hL
  -- the slab count
  have hG : ∀ x : Fin (n + 1) → ℤ, FanoBox.red m x ∈ resSet a w k Q₁ →
      (M : ℤ) ∣ ev d n a x ∧ ∀ p : ℕ, p.Prime → p ≤ Q₁ → ∃ l, ¬ (p : ℤ) ∣ x l :=
    fun x hx => ⟨dvd_of_resSet hw hx, not_dvd_of_resSet hk hx⟩
  have hsl := slab_count hd hA ha hc hB1 hτ (hτh.trans (by gcongr)) (G := resSet a w k Q₁) hG
  have hsl' := (Nat.cast_le (α := ℝ)).mpr hsl
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_add] at hsl'
  -- floors
  have hf1 : B * h / (2 * m) ≤ (⌊B * ((1 : ℝ) / 2 ^ c.1) / m⌋₊ : ℝ) := by
    have h2 : 2 ≤ B * ((1 : ℝ) / 2 ^ c.1) / m := by
      rw [le_div_iff₀ hm0]; nlinarith
    have := floor_ge_half h2
    calc B * h / (2 * m) ≤ B * ((1 : ℝ) / 2 ^ c.1) / m / 2 := by
          rw [div_div, mul_comm (m : ℝ) 2]
          exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
      _ ≤ _ := this
  have hf2 : L / (2 * m) ≤ (⌊L / m⌋₊ : ℝ) := by
    have h2 : 2 ≤ L / m := by
      rw [le_div_iff₀ hm0, hL, le_div_iff₀ hΛ0]; nlinarith
    have := floor_ge_half h2
    calc L / (2 * m) = L / m / 2 := by ring
      _ ≤ _ := this
  -- density of the residue set
  have hden := resSet_density a hw hn (k := k)
  have hGd : P₀ / (2 * M) * (m : ℝ) ^ (n + 1) ≤ (#(resSet a w k Q₁) : ℝ) := by
    have := (div_le_div_of_nonneg_right hP (by positivity : (0 : ℝ) ≤ 2 * M)).trans hden
    rwa [le_div_iff₀ (by positivity)] at this
  -- the main term
  set Main := B ^ (n + 1) * h ^ n * τ * P₀ / (2 ^ (n + 1) * Λ * M) with hMain
  have hmne := hm0.ne'
  have hΛne := hΛ0.ne'
  have hMne := hM0.ne'
  have hmain : Main ≤ (⌊B * ((1 : ℝ) / 2 ^ c.1) / m⌋₊ : ℝ) ^ n * (⌊L / m⌋₊ : ℝ) *
      (#(resSet a w k Q₁) : ℝ) := by
    calc Main = (B * h / (2 * m)) ^ n * (L / (2 * m)) * (P₀ / (2 * M) * (m : ℝ) ^ (n + 1)) := by
          rw [hMain, hL, div_pow (B * h) (2 * (m : ℝ)) n, mul_pow,
            pow_succ (m : ℝ) n, pow_succ (2 : ℝ) n]
          field_simp
          ring
      _ ≤ _ := by gcongr
  have htail := card_tail (by omega) hB1 hQ₁ (n := n)
  have htail' : 2 * (6 * B) ^ (n + 1) / Q₁ ≤ Main / 2 := by
    have hQ0 : (0 : ℝ) < Q₁ := by exact_mod_cast hQ₁
    rw [hMain, div_le_iff₀ hQ0, mul_pow]
    have e : B ^ (n + 1) * h ^ n * τ * P₀ / (2 ^ (n + 1) * Λ * M) / 2 * Q₁ =
        B ^ (n + 1) * (Q₁ * h ^ n * τ * P₀) / (2 ^ (n + 2) * Λ * M) := by
      rw [pow_succ]; field_simp; ring
    rw [e, le_div_iff₀ (by positivity)]
    have hB' : 0 < B ^ (n + 1) := by positivity
    calc 2 * (6 ^ (n + 1) * B ^ (n + 1)) * (2 ^ (n + 2) * Λ * M) =
        B ^ (n + 1) * (2 * 6 ^ (n + 1) * 2 ^ (n + 2) * Λ * M) := by ring
      _ ≤ B ^ (n + 1) * (Q₁ * h ^ n * τ * P₀) := by gcongr
  have key := hmain.trans (hsl'.trans (add_le_add le_rfl (htail.trans htail')))
  have hnum : Main / 2 ≤ #((pts n B).filter fun x => ev d n a x ∈ win M T) := by
    linarith
  -- the window
  have hwin := card_win_le hM1 hT0.le
  have hwin' : ((win M T).card : ℝ) ≤ 3 * T / M := by
    have : 1 ≤ T / M := by rw [le_div_iff₀ hM0]; linarith
    calc ((win M T).card : ℝ) ≤ 2 * T / M + 1 := hwin
      _ ≤ 2 * T / M + T / M := by linarith
      _ = 3 * T / M := by ring
  have hwin0 : 0 < ((win M T).card : ℝ) :=
    lt_of_lt_of_le (by positivity) (card_win_ge hM1 hT0.le)
  unfold near
  rw [le_div_iff₀ hwin0]
  calc ((1 : ℝ) / 2 ^ Q) ^ n * P₀ / (3 * 2 ^ (n + 2) * Λ) * (B ^ (n + 1) / (A * B ^ d)) *
        ((win M T).card : ℝ)
      ≤ ((1 : ℝ) / 2 ^ Q) ^ n * P₀ / (3 * 2 ^ (n + 2) * Λ) * (B ^ (n + 1) / (A * B ^ d)) *
        (3 * T / M) := by gcongr
    _ = Main / 2 := by
        rw [hMain, hTdef, ← hh, pow_succ (2 : ℝ) (n + 1)]
        have hAne := hA.ne'
        have hBne : B ^ d ≠ 0 := pow_ne_zero _ hB0.ne'
        field_simp
    _ ≤ _ := hnum

private lemma prod_le_of_subset' {ι : Type*} {s t : Finset ι} (h : s ⊆ t) (f : ι → ℝ)
    (h0 : ∀ i ∈ t, 0 ≤ f i) (h1 : ∀ i ∈ t, f i ≤ 1) : ∏ i ∈ t, f i ≤ ∏ i ∈ s, f i := by
  classical
  rw [← Finset.prod_sdiff h]
  calc (∏ i ∈ t \ s, f i) * ∏ i ∈ s, f i ≤ 1 * ∏ i ∈ s, f i :=
        mul_le_mul_of_nonneg_right (Finset.prod_le_one₀ (fun i hi => h0 i (mem_sdiff.mp hi).1)
          fun i hi => h1 i (mem_sdiff.mp hi).1) (prod_nonneg fun i hi => h0 i (h hi))
    _ = _ := one_mul _

private lemma prod_ge_half {ι : Type*} (S : Finset ι) (y f : ι → ℝ)
    (hy : ∀ i, 0 ≤ y i) (hs : ∑ i ∈ S, y i ≤ 1 / 2) (hf : ∀ i, 1 - y i ≤ f i) :
    1 / 2 ≤ ∏ i ∈ S, f i := by
  classical
  have hle : ∀ i ∈ S, y i ≤ 1 := fun i hi =>
    (Finset.single_le_sum (f := y) (fun j _ => hy j) hi).trans (hs.trans (by norm_num))
  calc (1 : ℝ) / 2 ≤ 1 - ∑ i ∈ S, y i := by linarith only [hs]
    _ ≤ ∏ i ∈ S, (1 - y i) :=
      Erdos138.one_sub_sum_le_prod_one_sub S y (fun i _ => hy i) hle
    _ ≤ ∏ i ∈ S, f i := prod_le_prod₀ (fun i hi => sub_nonneg.mpr (hle i hi)) (fun i _ => hf i)

open Classical in
/-- For `k,e' ≥ 1` and a form satisfying `SmallLocal n w`, a lower bound on the product of
normalised local counts for primes `p ≤ min w Q₁`, assuming no singular projective zero modulo
`p^e'` for primes `p ≤ w₀` and total deviation at most `1/2` over primes in `(w₀,w]`. -/
private lemma local_lower {w k : ℕ} (hk : 1 ≤ k) (a : Vec d n) (hsl : SmallLocal n w (form d n a))
    {w₀ e' : ℕ} (he' : 1 ≤ e')
    (hnb : ∀ p ∈ (Finset.range (w₀ + 1)).filter Nat.Prime, ¬ bad (residue d n (p ^ e') a))
    (hdev : ∑ p ∈ (Finset.Ioc w₀ w).filter Nat.Prime, devp p a ≤ 1 / 2) (Q₁ : ℕ) :
    (∏ p ∈ (Finset.range (w₀ + 1)).filter Nat.Prime, 1 / (p : ℝ) ^ ((2 * e' - 1) * n)) / 2 ≤
      ∏ p ∈ (univ : Finset (PIdx Q₁)).filter (fun p => p.1 ≤ w),
        (@Medium.lcount d n p.1 ⟨pidx_prime p⟩ k a / (p.1 : ℝ) ^ (k * n)) := by
  set Ws := (Finset.range (w₀ + 1)).filter Nat.Prime with hWs
  set cs : ℝ := ∏ p ∈ Ws, 1 / (p : ℝ) ^ ((2 * e' - 1) * n) with hcsdef
  set S₁ := (univ : Finset (PIdx Q₁)).filter (fun p => p.1 ≤ w) with hS₁
  set fct : PIdx Q₁ → ℝ := fun p =>
    @Medium.lcount d n p.1 ⟨pidx_prime p⟩ k a / (p.1 : ℝ) ^ (k * n) with hfct
  have hf0 : ∀ p, 0 ≤ fct p := fun p => by
    simp only [hfct]; unfold Medium.lcount; positivity
  change cs / 2 ≤ ∏ p ∈ S₁, fct p
  rw [← prod_filter_mul_prod_filter_not S₁ (fun p => p.1 ≤ w₀)]
  have hsmall : cs ≤ ∏ p ∈ S₁.filter (fun p => p.1 ≤ w₀), fct p := by
    have h1 : ∀ p ∈ S₁.filter (fun p => p.1 ≤ w₀),
        1 / (p.1 : ℝ) ^ ((2 * e' - 1) * n) ≤ fct p := by
      intro p hp
      obtain ⟨hpS, hpw₀⟩ := mem_filter.mp hp
      have hpw := (mem_filter.mp hpS).2
      have : Fact p.1.Prime := ⟨pidx_prime p⟩
      exact factor_small p.1 he' hk a (hsl.2 p.1 hpw)
        (hnb p.1 (mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), pidx_prime p⟩))
    have hmapsub : (S₁.filter (fun p => p.1 ≤ w₀)).map
        ⟨Subtype.val, Subtype.val_injective⟩ ⊆ Ws := by
      intro q hq
      obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp hq
      simp only [Function.Embedding.coeFn_mk]
      exact mem_filter.mpr ⟨Finset.mem_range.mpr (by
        have := (mem_filter.mp hp).2; omega), pidx_prime p⟩
    calc cs ≤ ∏ q ∈ (S₁.filter (fun p => p.1 ≤ w₀)).map
          ⟨Subtype.val, Subtype.val_injective⟩, 1 / (q : ℝ) ^ ((2 * e' - 1) * n) :=
        prod_le_of_subset' hmapsub _ (fun q _ => by positivity) fun q hq => by
          have h2 : (1 : ℝ) ≤ (q : ℝ) ^ ((2 * e' - 1) * n) :=
            one_le_pow₀ (by exact_mod_cast (mem_filter.mp hq).2.one_lt.le)
          rw [div_le_one (by linarith)]; exact h2
      _ = ∏ p ∈ S₁.filter (fun p => p.1 ≤ w₀), 1 / (p.1 : ℝ) ^ ((2 * e' - 1) * n) :=
        Finset.prod_map _ _ _
      _ ≤ ∏ p ∈ S₁.filter (fun p => p.1 ≤ w₀), fct p :=
        prod_le_prod₀ (fun p _ => by positivity) h1
  have hlarge : 1 / 2 ≤ ∏ p ∈ S₁.filter (fun p => ¬ p.1 ≤ w₀), fct p := by
    have hmapsub : (S₁.filter (fun p => ¬ p.1 ≤ w₀)).map
        ⟨Subtype.val, Subtype.val_injective⟩ ⊆ (Finset.Ioc w₀ w).filter Nat.Prime := by
      intro q hq
      obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp hq
      simp only [Function.Embedding.coeFn_mk]
      obtain ⟨hpS, hpw₀⟩ := mem_filter.mp hp
      have hpw := (mem_filter.mp hpS).2
      exact mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, hpw⟩, pidx_prime p⟩
    have hdevS : ∑ p ∈ S₁.filter (fun p => ¬ p.1 ≤ w₀), devp p.1 a ≤ 1 / 2 := by
      calc _ = ∑ q ∈ (S₁.filter (fun p => ¬ p.1 ≤ w₀)).map
            ⟨Subtype.val, Subtype.val_injective⟩, devp q a := (Finset.sum_map _ _ _).symm
        _ ≤ ∑ q ∈ (Finset.Ioc w₀ w).filter Nat.Prime, devp q a :=
            Finset.sum_le_sum_of_subset_of_nonneg hmapsub fun q _ _ => devp_nonneg q a
        _ ≤ 1 / 2 := hdev
    apply prod_ge_half _ (fun p : PIdx Q₁ => devp p.1 a) fct (fun p => devp_nonneg p.1 a) hdevS
    intro p
    have : Fact p.1.Prime := ⟨pidx_prime p⟩
    rw [devp_eq]
    exact factor_large p.1 hk a
  calc cs / 2 = cs * (1 / 2) := by ring
    _ ≤ _ := mul_le_mul hsmall hlarge (by norm_num) (prod_nonneg fun p _ => hf0 p)

open Classical in
/-- For `d ≥ 1` and `A ≥ w₀^e'`, an upper bound on the number of forms of coefficient length at most
`A` with a singular projective zero modulo `p^e'` at some prime `p ≤ w₀`. -/
private lemma card_small_bad (hd : 1 ≤ d) {w₀ e' : ℕ} {A : ℝ} (hA : (w₀ : ℝ) ^ e' ≤ A) :
    (((Finset.range (w₀ + 1)).filter Nat.Prime).biUnion
        (fun p => (forms d n A).filter fun a => bad (residue d n (p ^ e') a))).card ≤
      ((w₀ : ℝ) + 1) * (((n : ℝ) + 1) * 5 ^ Fintype.card (Mon d n) *
        A ^ Fintype.card (Mon d n) / 2 ^ e') := by
  set N := Fintype.card (Mon d n)
  set Ws := (Finset.range (w₀ + 1)).filter Nat.Prime with hWs
  have hA0 : 0 ≤ A := le_trans (by positivity) hA
  have hX : 0 ≤ ((n : ℝ) + 1) * 5 ^ N * A ^ N := mul_nonneg (by positivity) (pow_nonneg hA0 _)
  calc _ ≤ ∑ p ∈ Ws, (((forms d n A).filter fun a => bad (residue d n (p ^ e') a)).card : ℝ) := by
        exact_mod_cast card_biUnion_le
    _ ≤ ∑ _p ∈ Ws, ((n : ℝ) + 1) * 5 ^ N * A ^ N / 2 ^ e' := sum_le_sum fun p hp => by
        have hpp := (mem_filter.mp hp).2
        have hpw := Finset.mem_range.mp (mem_filter.mp hp).1
        have hpe : ((p ^ e' : ℕ) : ℝ) ≤ A := by
          push_cast
          exact (pow_le_pow_left₀ (by positivity) (by exact_mod_cast (by omega : p ≤ w₀)) _).trans
            hA
        have key : ((n : ℝ) + 1) * 5 ^ N * A ^ N / ((p ^ e' : ℕ) : ℝ) ≤
            ((n : ℝ) + 1) * 5 ^ N * A ^ N / 2 ^ e' := by
          apply div_le_div_of_nonneg_left hX (by positivity)
          push_cast
          exact pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hpp.two_le) e'
        exact (card_bad_le hd (p ^ e') (pow_pos hpp.pos _) hpe).trans key
    _ = Ws.card * (((n : ℝ) + 1) * 5 ^ N * A ^ N / 2 ^ e') := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ((w₀ : ℝ) + 1) * (((n : ℝ) + 1) * 5 ^ N * A ^ N / 2 ^ e') := by
        refine mul_le_mul_of_nonneg_right ?_ (div_nonneg hX (by positivity))
        have := (card_filter_le (Finset.range (w₀ + 1)) Nat.Prime).trans
          (Finset.card_range (w₀ + 1)).le
        exact_mod_cast this

open Classical in
/-- For `d ≥ 1` and `A ≥ w`, if the sum of the stated local error bounds over primes in `(w₀,w]` is
at most `δ`, at most `2 · 5^N · A^N · δ` forms in `forms d n A` have total deviation strictly
greater than `1/2`, where `N` is the number of monomials. -/
private lemma card_large_dev (hd : 1 ≤ d) {w₀ w : ℕ} {A : ℝ} (hA : (w : ℝ) ≤ A) {δ : ℝ}
    (hδ : ∑ p ∈ (Finset.Ioc w₀ w).filter Nat.Prime,
      (√(2 * p / (p : ℝ) ^ n) + 1 / (p : ℝ) ^ n) ≤ δ) :
    (((forms d n A).filter fun a =>
        1 / 2 < ∑ p ∈ (Finset.Ioc w₀ w).filter Nat.Prime, devp p a).card : ℝ) ≤
      2 * (5 ^ Fintype.card (Mon d n) * A ^ Fintype.card (Mon d n) * δ) := by
  set N := Fintype.card (Mon d n)
  have hmk := card_filter_mul_le (forms d n A)
    (fun a => ∑ p ∈ (Finset.Ioc w₀ w).filter Nat.Prime, devp p a)
    (fun a _ => sum_nonneg fun p _ => devp_nonneg p a) (1 / 2)
    (fun a => 1 / 2 < ∑ p ∈ (Finset.Ioc w₀ w).filter Nat.Prime, devp p a)
    (fun a _ h => h.le)
  have hsum : ∑ a ∈ forms d n A, ∑ p ∈ (Finset.Ioc w₀ w).filter Nat.Prime, devp p a ≤
      5 ^ N * A ^ N * δ := by
    rw [Finset.sum_comm]
    calc _ ≤ ∑ p ∈ (Finset.Ioc w₀ w).filter Nat.Prime,
          5 ^ N * A ^ N * (√(2 * p / (p : ℝ) ^ n) + 1 / (p : ℝ) ^ n) :=
          sum_le_sum fun p hp => by
            have : Fact p.Prime := ⟨(mem_filter.mp hp).2⟩
            have hpw := (Finset.mem_Ioc.mp (mem_filter.mp hp).1).2
            exact sum_devp_le p ((by exact_mod_cast hpw : (p : ℝ) ≤ w).trans hA) hd
      _ = 5 ^ N * A ^ N * ∑ p ∈ (Finset.Ioc w₀ w).filter Nat.Prime,
          (√(2 * p / (p : ℝ) ^ n) + 1 / (p : ℝ) ^ n) := by rw [Finset.mul_sum]
      _ ≤ 5 ^ N * A ^ N * δ := by
          have h0 : (0 : ℝ) ≤ 5 ^ N * A ^ N := by
            have : (0 : ℝ) ≤ A := le_trans (Nat.cast_nonneg w) hA
            positivity
          exact mul_le_mul_of_nonneg_left hδ h0
  linarith

open Classical in
/-- For `3 ≤ d ≤ n`, `n ≥ 4` and every `ε > 0`, there exist `c₀,τ₀ > 0` such that for every cutoff
`w`, every `k ≥ 1` and every `0 < τ ≤ τ₀`, eventually at most `ε A^N` forms in `forms d n A` satisfy
`SmallLocal n w` but have normalised near-zero count on `pts n (scale d n A)` below
`c₀ · size d n A` in the window of modulus `modulus w k` and radius `τ A (scale d n A)^d`, where `N`
is the number of monomials. -/
theorem robust_proof (hd : 3 ≤ d) (h₁ : d ≤ n) (hn : 4 ≤ n) (ε : ℝ) (hε : 0 < ε) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ w k : ℕ, 1 ≤ k → ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ →
      ∀ᶠ A : ℝ in atTop,
      (((forms d n A).filter fun a => SmallLocal n w (form d n a) ∧
        near d n (pts n (scale d n A)) (modulus w k) (τ * A * scale d n A ^ d) a <
          c₀ * size d n A).card : ℝ) ≤ ε * A ^ Fintype.card (Mon d n) := by
  set N := Fintype.card (Mon d n) with hNdef
  have hN : 0 < N := Fintype.card_pos_iff.mpr ⟨pw 0⟩
  have hd1 : 1 ≤ d := by omega
  have hn2 : 2 ≤ n := by omega
  have hn1 : 1 ≤ n := by omega
  -- the real part
  obtain ⟨Q, hQ⟩ := small_ex (d := d) (n := n) hn1 (show 0 < ε / 8 by positivity)
  have hlim := ratio_tendsto d n (Ex (d := d) (n := n) Q) (ex_radial Q)
    (ex_closed Q).measurableSet (frontier_ex_null Q)
  have hEr : ∀ᶠ A : ℝ in atTop,
      ratio d n (fun a => castVec d n a ∈ Ex (d := d) (n := n) Q) A < ε / 4 :=
    hlim.eventually (gt_mem_nhds (by linarith))
  -- large primes
  have h5 : (0 : ℝ) < 5 ^ N := by positivity
  obtain ⟨w₀, hw₀1, hw₀⟩ := tail_small (n := n) hn (show 0 < ε / (16 * 5 ^ N) by positivity)
  -- small primes
  obtain ⟨e, he⟩ := pow_unbounded_of_one_lt (((w₀ : ℝ) + 1) * (((n : ℝ) + 1) * 5 ^ N) / ε * 8)
    (by norm_num : (1 : ℝ) < 2)
  set e' := e + 1 with he'
  set Ws := (Finset.range (w₀ + 1)).filter Nat.Prime with hWs
  set cs : ℝ := ∏ p ∈ Ws, 1 / (p : ℝ) ^ ((2 * e' - 1) * n) with hcsdef
  have hcs : 0 < cs := prod_pos fun p hp => by
    have := (mem_filter.mp hp).2.pos; positivity
  set Λ : ℝ := (N : ℝ) * d with hΛ
  have hΛ0 : 0 < Λ := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd1
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN
    positivity
  set hQm := ((1 : ℝ) / 2 ^ Q) with hQmdef
  have hQm0 : 0 < hQm := mesh_pos Q
  set P₀ := cs / 2 with hP₀def
  have hP₀ : 0 < P₀ := by positivity
  set C₁ := hQm ^ n * P₀ / (3 * 2 ^ (n + 2) * Λ) with hC₁
  have hC₁0 : 0 < C₁ := by positivity
  refine ⟨C₁ / 2, by positivity, Λ * hQm, by positivity, fun w k hk τ hτ hττ₀ => ?_⟩
  -- the auxiliary bound on prime factors
  set M := modulus w k with hMdef
  set K : ℝ := 2 * 6 ^ (n + 1) * 2 ^ (n + 2) * Λ * (M : ℝ) / (hQm ^ n * τ * P₀) with hK
  set Q₁ : ℕ := max w (max 1 ⌈K⌉₊) with hQ₁def
  have hwQ : w ≤ Q₁ := le_max_left _ _
  have hQ1 : 1 ≤ Q₁ := (le_max_left _ _).trans (le_max_right _ _)
  have hKQ : K ≤ Q₁ := (Nat.le_ceil K).trans (by
    exact_mod_cast (le_max_right _ _).trans (le_max_right _ _))
  have hQbig : 2 * 6 ^ (n + 1) * 2 ^ (n + 2) * Λ * (M : ℝ) ≤ Q₁ * hQm ^ n * τ * P₀ := by
    have h0 : 0 < hQm ^ n * τ * P₀ := by positivity
    rw [hK, div_le_iff₀ h0] at hKQ
    linarith
  set m : ℕ := ∏ p : PIdx Q₁, modA w k p with hmdef
  have hscale : Tendsto (scale d n) atTop atTop := by
    have := tendsto_rpow_atTop (ex_facts h₁ hn).1
    exact this.congr fun A => (scale_eq A).symm
  filter_upwards [eventually_ge_atTop 1, hEr, eventually_ge_atTop ((w₀ : ℝ) ^ e'),
    eventually_ge_atTop (w : ℝ), hscale.eventually (eventually_ge_atTop
      (max (2 * m / hQm) (m * Λ / τ))), eventually_ge_atTop ((M : ℝ) / τ)]
    with A hA1 hAr hAw₀ hAw hAB hAT
  have hA0 : 0 < A := by linarith
  set B := scale d n A with hBdef
  have hB1 : 1 ≤ B := one_le_scale h₁ hn hA1
  have hB0 : 0 < B := by linarith
  set F := forms d n A with hF
  set E₁ := F.filter fun a => castVec d n a ∈ Ex (d := d) (n := n) Q with hE₁
  set E₂ := Ws.biUnion fun p => F.filter fun a => bad (residue d n (p ^ e') a) with hE₂
  set E₃ := F.filter fun a =>
    1 / 2 < ∑ p ∈ (Finset.Ioc w₀ w).filter Nat.Prime, devp p a with hE₃
  -- forms outside the three exceptional sets have many near-zeros
  have hsub : (F.filter fun a => SmallLocal n w (form d n a) ∧
      near d n (pts n B) M (τ * A * B ^ d) a < C₁ / 2 * size d n A) ⊆ E₁ ∪ E₂ ∪ E₃ := by
    intro a ha
    obtain ⟨haF, hsl, hnear⟩ := mem_filter.mp ha
    by_contra hcon
    simp only [mem_union, not_or] at hcon
    obtain ⟨⟨hn1', hn2'⟩, hn3'⟩ := hcon
    have hlen : lengthVec d n a ≤ A := by simpa [hF, forms] using haF
    have hsol : castVec d n a ∈ soluble d n := (real_iff d n hn2 a).mp hsl.1
    have hgood : castVec d n a ∈ Good (d := d) (n := n) Q := by
      by_contra h
      exact hn1' (mem_filter.mpr ⟨haF, ⟨hsol, h⟩⟩)
    obtain ⟨c, hcQ, hgc⟩ := Set.mem_iUnion₂.mp hgood
    have hc1 : c.1 ≤ Q := by
      have := (Finset.mem_product.mp hcQ).1
      rw [Finset.mem_range] at this; omega
    have hnb : ∀ p ∈ Ws, ¬ bad (residue d n (p ^ e') a) := fun p hp hb =>
      hn2' (mem_biUnion.mpr ⟨p, hp, mem_filter.mpr ⟨haF, hb⟩⟩)
    have hdev : ∑ p ∈ (Finset.Ioc w₀ w).filter Nat.Prime, devp p a ≤ 1 / 2 := by
      by_contra h
      push Not at h
      exact hn3' (mem_filter.mpr ⟨haF, h⟩)
    have hP := local_lower (n := n) hk a hsl (w₀ := w₀) (by omega) hnb hdev Q₁
    rw [← hcsdef, ← hP₀def] at hP
    have hBm : 2 * (m : ℝ) ≤ B * hQm := by
      have := (le_max_left _ _).trans hAB
      rw [div_le_iff₀ hQm0] at this; linarith
    have hBL : (m : ℝ) * Λ ≤ B * τ := by
      have := (le_max_right _ _).trans hAB
      rw [div_le_iff₀ hτ] at this; linarith
    have hT : (M : ℝ) ≤ τ * A * B ^ d := by
      have h1 : (M : ℝ) ≤ τ * A := by rw [div_le_iff₀ hτ] at hAT; linarith
      have h2 : 1 ≤ B ^ d := one_le_pow₀ hB1
      have h3 : 0 ≤ τ * A := by positivity
      nlinarith
    have hnl := near_lower hd1 hn2 hA0 hlen hgc hc1 hB1 hτ hττ₀ hk hwQ hQ1 hP₀ hP hBm hBL hT
      hQbig
    have hsize : size d n A = B ^ (n + 1) / (A * B ^ d) := by
      unfold size
      rw [← hBdef]
      have : B ^ (n + 1) = B ^ d * B ^ (n + 1 - d) := by rw [← pow_add]; congr 1; omega
      rw [this]
      have hBd : B ^ d ≠ 0 := pow_ne_zero _ hB0.ne'
      field_simp
    have hnl' : C₁ * size d n A ≤ near d n (pts n B) M (τ * A * B ^ d) a := by
      rw [hsize]; exact hnl
    have hpos : 0 < C₁ * size d n A := mul_pos hC₁0 (size_pos d n hA0)
    linarith
  -- the three exceptional sets are small
  have hE₁c : (E₁.card : ℝ) ≤ ε / 4 * A ^ N := by
    have he1 : PrimitiveLimit.region d n (fun a => castVec d n a ∈ Ex (d := d) (n := n) Q) A =
        ↑E₁ := by
      ext a; simp [PrimitiveLimit.region, hE₁, hF, forms]
    unfold PrimitiveLimit.ratio at hAr
    rw [he1, Set.ncard_coe_finset, div_lt_iff₀ (by positivity)] at hAr
    exact hAr.le
  have hE₂c : (E₂.card : ℝ) ≤ ε / 8 * A ^ N := by
    have h2e : ((w₀ : ℝ) + 1) * (((n : ℝ) + 1) * 5 ^ N) / ε * 8 < 2 ^ e' := by
      calc _ < (2 : ℝ) ^ e := he
        _ ≤ 2 ^ e' := pow_le_pow_right₀ (by norm_num) (by omega)
    refine (card_small_bad (n := n) hd1 hAw₀).trans ?_
    rw [div_mul_eq_mul_div, div_lt_iff₀ hε] at h2e
    have hA' : 0 < A ^ N := by positivity
    have h2pos : (0 : ℝ) < 2 ^ e' := by positivity
    rw [show ((w₀ : ℝ) + 1) * (((n : ℝ) + 1) * 5 ^ N * A ^ N / 2 ^ e') =
      ((w₀ : ℝ) + 1) * (((n : ℝ) + 1) * 5 ^ N) * 8 / 2 ^ e' * (A ^ N / 8) by ring]
    have : ((w₀ : ℝ) + 1) * (((n : ℝ) + 1) * 5 ^ N) * 8 / 2 ^ e' ≤ ε := by
      rw [div_le_iff₀ h2pos]; linarith
    calc _ ≤ ε * (A ^ N / 8) := by gcongr
      _ = ε / 8 * A ^ N := by ring
  have hE₃c : (E₃.card : ℝ) ≤ ε / 8 * A ^ N := by
    have h := card_large_dev (n := n) hd1 hAw (hw₀ w)
    have : 2 * (5 ^ N * A ^ N * (ε / (16 * 5 ^ N))) = ε / 8 * A ^ N := by field_simp; ring
    linarith
  calc (((F.filter fun a => SmallLocal n w (form d n a) ∧
        near d n (pts n B) M (τ * A * B ^ d) a < C₁ / 2 * size d n A).card : ℕ) : ℝ)
      ≤ ((E₁ ∪ E₂ ∪ E₃).card : ℝ) := by exact_mod_cast card_le_card hsub
    _ ≤ E₁.card + E₂.card + E₃.card := by
        exact_mod_cast (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
    _ ≤ ε / 4 * A ^ N + ε / 8 * A ^ N + ε / 8 * A ^ N := by linarith
    _ ≤ ε * A ^ N := by nlinarith [pow_pos hA0 N]

end Core

end HassePrincipleRandomFano

end MathlibExt.NumberTheory.HassePrincipleRandomFanoWanted
