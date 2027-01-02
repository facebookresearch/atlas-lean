/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.NumberTheory.HassePrincipleRandomFano.Internal.VarLimit
public import MathlibExt.NumberTheory.HassePrincipleRandomFano.Internal.PlaneUnbal

@[expose] public section

namespace MathlibExt.NumberTheory.HassePrincipleRandomFanoWanted

namespace HassePrincipleRandomFano

namespace Core

open Finset Filter Real RealInnerProductSpace

variable {d n : ℕ}

/-! ### Bridges to the lattice-point counts -/

private lemma pnorm_eq_norm_iv (x : Fin (n + 1) → ℤ) : pnorm n x = ‖Planes.iv x‖ := by
  rw [EuclideanSpace.norm_eq, pnorm]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Planes.iv_apply, Real.norm_eq_abs, sq_abs]

private lemma bal_of_balP {K : ℝ} {x : Fin (n + 1) → ℤ} (h : Planes.BalP K x) : Bal n K x := by
  obtain ⟨ℓ, hli, hℓ⟩ := h
  refine ⟨ℓ, Planes.linIndep_cast_of_iv hli, fun j => ⟨?_, ?_⟩⟩
  · have := (hℓ j).1
    rw [Planes.inner_iv_int] at this
    exact_mod_cast this
  · rw [pnorm_eq_norm_iv]; exact (hℓ j).2

private lemma bal_mono {K K' : ℝ} (hKK' : K ≤ K') {x : Fin (n + 1) → ℤ} (h : Bal n K x) :
    Bal n K' x := by
  obtain ⟨ℓ, hli, hℓ⟩ := h
  exact ⟨ℓ, hli, fun j => ⟨(hℓ j).1, (hℓ j).2.trans hKK'⟩⟩

private lemma bal_self {u : Fin (n + 1) → ℤ} (hu : u ≠ 0) : Bal n (pnorm n u) u := by
  rw [pnorm_eq_norm_iv]
  exact bal_of_balP (Planes.trivial_relations hu)

open Classical in
/-- For `n ≥ 2`, there is `C > 0` such that, whenever `√(2 (n + 1)^(n + 1)) ≤ K ≤ B`, at most
`C B² (B/K)^n` points of `pts n B` are not `K`-balanced. -/
private lemma card_unbal_pts (hn : 2 ≤ n) : ∃ C : ℝ, 0 < C ∧ ∀ B K : ℝ,
    √(2 * ((n + 1 : ℕ) : ℝ) ^ (n + 1)) ≤ K → K ≤ B →
    (((pts n B).filter fun x => ¬ Bal n K x).card : ℝ) ≤ C * B ^ 2 * (B / K) ^ n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨C, hC, hcnt⟩ := Planes.card_unbal (m := m) (by omega)
  refine ⟨C, hC, fun B K hK hKB => ?_⟩
  refine le_trans ?_ (hcnt B K hK hKB)
  exact_mod_cast Finset.card_le_card (fun x hx => by
    obtain ⟨hxp, hnb⟩ := Finset.mem_filter.mp hx
    obtain ⟨hp, -, hB⟩ := (mem_pts (m + 1)).mp hxp
    exact Finset.mem_filter.mpr ⟨Planes.mem_ballPts.mpr (by rw [← pnorm_eq_norm_iv]; exact hB),
      hp, fun h => hnb (bal_of_balP h)⟩)

/-! ### Near-zero counts -/

open Classical in
private lemma near_sub_filter (X : Finset (Fin (n + 1) → ℤ)) (P : (Fin (n + 1) → ℤ) → Prop) (M : ℕ)
    (T : ℝ) (a : Vec d n) :
    near d n X M T a - near d n (X.filter P) M T a =
      near d n (X.filter fun x => ¬ P x) M T a := by
  unfold near
  rw [← sub_div]
  congr 1
  have h : (X.filter fun x => ev d n a x ∈ win M T).card =
      ((X.filter P).filter fun x => ev d n a x ∈ win M T).card +
      ((X.filter fun x => ¬ P x).filter fun x => ev d n a x ∈ win M T).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext x
      simp only [Finset.mem_filter, Finset.mem_union]
      tauto
    · rw [Finset.disjoint_left]
      intro x h1 h2
      simp only [Finset.mem_filter] at h1 h2
      exact h2.1.2 h1.1.2
  rw [h]; push_cast; ring

open Classical in
private lemma sum_ite_eq_sum_cnt1 (F : Finset (Vec d n)) (x : Fin (n + 1) → ℤ) (W : Finset ℤ) :
    ∑ a ∈ F, (if ev d n a x ∈ W then (1 : ℝ) else 0) = ∑ t ∈ W, cnt1 F x t := by
  unfold cnt1
  rw [Finset.sum_boole]
  have hm : ((F.filter fun a => ev d n a x ∈ W) : Set (Vec d n)).MapsTo
      (fun a => ev d n a x) W := fun a ha => (Finset.mem_filter.mp ha).2
  rw [Finset.card_eq_sum_card_fiberwise hm]
  push_cast
  refine Finset.sum_congr rfl fun t ht => ?_
  congr 2
  ext a
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨⟨ha, -⟩, h⟩; exact ⟨ha, h⟩
  · rintro ⟨ha, h⟩; exact ⟨⟨ha, h ▸ ht⟩, h⟩

open Classical in
private lemma sum_near_eq (F : Finset (Vec d n)) (U : Finset (Fin (n + 1) → ℤ)) (M : ℕ) (T : ℝ) :
    ∑ a ∈ F, near d n U M T a = (∑ x ∈ U, ∑ t ∈ win M T, cnt1 F x t) / (win M T).card := by
  unfold near
  rw [← Finset.sum_div]
  congr 1
  have h1 : ∀ a ∈ F, (((U.filter fun x => ev d n a x ∈ win M T).card : ℕ) : ℝ) =
      ∑ x ∈ U, (if ev d n a x ∈ win M T then (1 : ℝ) else 0) := fun a _ => by
    rw [Finset.sum_boole]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => sum_ite_eq_sum_cnt1 F x (win M T)

private lemma sum_cnt1_le_card (F : Finset (Vec d n)) (x : Fin (n + 1) → ℤ) (W : Finset ℤ) :
    ∑ t ∈ W, cnt1 F x t ≤ F.card := by
  classical
  rw [← sum_ite_eq_sum_cnt1]
  calc ∑ a ∈ F, (if ev d n a x ∈ W then (1 : ℝ) else 0) ≤ ∑ _a ∈ F, (1 : ℝ) :=
        Finset.sum_le_sum fun a _ => by split_ifs <;> norm_num
    _ = F.card := by simp

private lemma near_nonneg (X : Finset (Fin (n + 1) → ℤ)) (M : ℕ) (T : ℝ) (a : Vec d n) :
    0 ≤ near d n X M T a := by
  unfold near; positivity

/-- For `M ≥ 1` and `T ≥ 0`, the window has at least `T/M` elements. -/
lemma card_win_ge {M : ℕ} (hM : 1 ≤ M) {T : ℝ} (hT : 0 ≤ T) :
    T / M ≤ ((win M T).card : ℝ) := by
  set q := ⌊T / M⌋₊
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have hinj : Set.InjOn (fun j : ℤ => (M : ℤ) * j) ↑(Finset.Icc (-(q : ℤ)) q) :=
    fun i _ j _ h => mul_left_cancel₀ (by exact_mod_cast (show M ≠ 0 by omega)) h
  have hq : (M : ℝ) * q ≤ T := by
    have := Nat.floor_le (show 0 ≤ T / M by positivity)
    rw [le_div_iff₀ hM0] at this; linarith
  have hMq : (M : ℤ) * q ≤ ⌊T⌋ := Int.le_floor.mpr (by push_cast; linarith)
  have hsub : (Finset.Icc (-(q : ℤ)) q).image (fun j : ℤ => (M : ℤ) * j) ⊆ win M T := by
    intro t ht
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ht
    simp only [win, Finset.mem_filter, Finset.mem_Icc, dvd_mul_right, and_true]
    rw [Finset.mem_Icc] at hj
    have hM0' : (0 : ℤ) ≤ M := by exact_mod_cast (Nat.zero_le M)
    have h1 : (M : ℤ) * j ≤ M * q := mul_le_mul_of_nonneg_left hj.2 hM0'
    have h2 : (M : ℤ) * (-q) ≤ M * j := mul_le_mul_of_nonneg_left hj.1 hM0'
    constructor <;> linarith
  have hc := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj, Int.card_Icc] at hc
  have e : ((q : ℤ) + 1 - -(q : ℤ)).toNat = 2 * q + 1 := by omega
  rw [e] at hc
  have h1 : T / M < q + 1 := Nat.lt_floor_add_one _
  have h2 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  calc T / M ≤ 2 * q + 1 := by linarith
    _ ≤ (win M T).card := by exact_mod_cast hc

private lemma eventually_mul_rpow_le_rpow (c : ℝ) {p q : ℝ} (hpq : p < q) :
    ∀ᶠ A : ℝ in atTop, c * A ^ p ≤ A ^ q := by
  have h := tendsto_rpow_neg_atTop (show 0 < q - p by linarith)
  have h2 := h.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / (|c| + 1) by positivity))
  filter_upwards [h2, eventually_gt_atTop 0] with A hA hA0
  have e : A ^ p = A ^ (-(q - p)) * A ^ q := by
    rw [← Real.rpow_add hA0]; congr 1; ring
  have hpos : 0 ≤ A ^ (-(q - p)) := Real.rpow_nonneg hA0.le _
  have hq : 0 ≤ A ^ q := Real.rpow_nonneg hA0.le _
  have h3 : (|c| + 1) * A ^ (-(q - p)) < 1 := by
    rw [lt_div_iff₀ (by positivity)] at hA; linarith
  calc c * A ^ p ≤ |c| * A ^ p := mul_le_mul_of_nonneg_right (le_abs_self c)
        (Real.rpow_nonneg hA0.le _)
    _ ≤ (|c| + 1) * A ^ p := by gcongr; linarith
    _ = (|c| + 1) * A ^ (-(q - p)) * A ^ q := by rw [e]; ring
    _ ≤ 1 * A ^ q := by gcongr
    _ = A ^ q := one_mul _

private lemma unb_alg1 {CU F C₁ P2 c₀ ε AN Qn T3 : ℝ} (hCU : 0 ≤ CU) (hC₁ : 0 ≤ C₁) (hP2 : 0 ≤ P2)
    (hc : 0 ≤ c₀) (hε : 0 ≤ ε) (hF : F ≤ T3 * AN) (hAN : 0 ≤ AN) (hQn : 0 ≤ Qn)
    (hE : 4 * (2 * P2 * CU * C₁ * T3) ≤ c₀ * ε * Qn) :
    CU * F * C₁ * P2 ≤ ε * c₀ * AN / 4 * Qn := by
  have hX : 0 ≤ c₀ * ε * Qn * AN := by positivity
  calc CU * F * C₁ * P2 = (CU * C₁ * P2) * F := by ring
    _ ≤ (CU * C₁ * P2) * (T3 * AN) := mul_le_mul_of_nonneg_left hF (by positivity)
    _ = (CU * C₁ * P2 * T3) * AN := by ring
    _ ≤ (c₀ * ε * Qn / 8) * AN := mul_le_mul_of_nonneg_right (by linarith) hAN
    _ = (c₀ * ε * Qn * AN) / 8 := by ring
    _ ≤ (c₀ * ε * Qn * AN) / 4 := by linarith
    _ = ε * c₀ * AN / 4 * Qn := by ring

private lemma unb_alg2 {CU cLn F M B τ An c₀ ε AN T3 : ℝ}
    (hCU : 0 ≤ CU) (hcL : 0 ≤ cLn) (hM : 0 ≤ M)
    (hB : 0 ≤ B) (hc : 0 ≤ c₀) (hε : 0 ≤ ε) (hτ : 0 ≤ τ) (hF : F ≤ T3 * AN) (hAN : 0 ≤ AN)
    (hAn : 0 ≤ An) (hE : 8 * CU * M * T3 * cLn * B ≤ c₀ * τ * ε * An) :
    CU * cLn * F * M * B ≤ ε * c₀ * AN / 4 * (τ * An) := by
  have hX : 0 ≤ c₀ * τ * ε * An * AN := by positivity
  calc CU * cLn * F * M * B = (CU * cLn * M * B) * F := by ring
    _ ≤ (CU * cLn * M * B) * (T3 * AN) := mul_le_mul_of_nonneg_left hF (by positivity)
    _ = (8 * CU * M * T3 * cLn * B) * AN / 8 := by ring
    _ ≤ (c₀ * τ * ε * An) * AN / 8 := by gcongr
    _ ≤ (c₀ * τ * ε * An) * AN / 4 := by linarith
    _ = ε * c₀ * AN / 4 * (τ * An) := by ring

/-!
### The exceptional contribution of unbalanced points

For `3 ≤ d ≤ n`, `n ≥ 4` and `ε,c₀ > 0`, some `Q ≥ 1` ensures that for each modulus `M ≥ 1` and
`τ > 0`, eventually at most `ε A^N` forms in `forms d n A` have normalised near-zero contribution
from unbalanced points at least `(c₀/2) · size d n A`. Here `N` is the number of monomials,
`B = scale d n A`, the balance cutoff is `Q B^(1/n)` and the window radius is `τ A B^d`.
-/

open Classical in
/-- For `3 ≤ d ≤ n`, `n ≥ 4` and `ε,c₀ > 0`, some `Q ≥ 1` ensures that for each `M ≥ 1` and `τ > 0`,
eventually at most `ε A^#Mon` forms in `forms d n A` have normalised near-zero count on `pts n B`
exceeding the count on `balPts n B (Q B^(1/n))` by at least `(c₀/2) · size d n A`, with
`B = scale d n A` and window `win M (τ A B^d)`. -/
theorem unbalanced_proof (hd : 3 ≤ d) (h₁ : d ≤ n) (hn : 4 ≤ n) (ε c₀ : ℝ) (hε : 0 < ε)
    (hc : 0 < c₀) :
    ∃ Q : ℝ, 1 ≤ Q ∧ ∀ M : ℕ, 1 ≤ M → ∀ τ : ℝ, 0 < τ → ∀ᶠ A : ℝ in atTop,
      (((forms d n A).filter fun a =>
        c₀ / 2 * size d n A ≤ near d n (pts n (scale d n A)) M (τ * A * scale d n A ^ d) a -
          near d n (balPts n (scale d n A) (Q * scale d n A ^ ((1 : ℝ) / n))) M
            (τ * A * scale d n A ^ d) a).card : ℝ) ≤ ε * A ^ Fintype.card (Mon d n) := by
  obtain ⟨CU, hCU, hunb⟩ := card_unbal_pts (n := n) (by omega)
  set N := Fintype.card (Mon d n) with hNdef
  have hN : 2 ≤ N := mon_card d n (by omega) h₁
  set C₁ : ℝ := 2 * 9 ^ (N - 1) * (Nat.factorial d : ℝ) with hC₁def
  have hC₁ : 0 < C₁ := by positivity
  set E₁ : ℝ := 4 * (2 ^ (d + 1) * CU * C₁ * 3 ^ N) / (c₀ * ε) with hE₁def
  have hE₁ : 0 ≤ E₁ := by positivity
  set Q : ℝ := 1 + E₁ with hQdef
  have hQ1 : 1 ≤ Q := by linarith
  have hQn : E₁ ≤ Q ^ n := by
    have : Q ≤ Q ^ n := le_self_pow₀ hQ1 (by omega)
    linarith
  refine ⟨Q, hQ1, fun M hM τ hτ => ?_⟩
  set κ := √(2 * ((n + 1 : ℕ) : ℝ) ^ (n + 1)) with hκdef
  have hκ1 : 1 ≤ κ := Real.one_le_sqrt.mpr (by
    have : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ (n + 1) := one_le_pow₀ (by norm_cast; omega)
    linarith)
  set cL : ℝ := 4 * ((N - 1 : ℕ) : ℝ) * (n + 1) with hcLdef
  have hcL : 0 < cL := by
    have : (1 : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ N - 1)
    positivity
  obtain ⟨he0, he2, -⟩ := ex_facts h₁ hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have ev1 : ∀ᶠ A : ℝ in atTop, κ ≤ A ^ (ex d n / n) :=
    (tendsto_rpow_atTop (by positivity)).eventually_ge_atTop κ
  have ev2 : ∀ᶠ A : ℝ in atTop, Q * A ^ (ex d n / n) ≤ A ^ (ex d n) :=
    eventually_mul_rpow_le_rpow Q (by rw [div_lt_iff₀ hn0]; nlinarith)
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  set E₂ : ℝ := 8 * CU * M * 3 ^ N * cL ^ n / (c₀ * τ * ε) with hE₂def
  have ev4 : ∀ᶠ A : ℝ in atTop, E₂ * A ^ (ex d n - 1) ≤ A :=
    eventually_mul_rpow_le E₂ (by linarith)
  filter_upwards [eventually_ge_atTop 1, ev1, ev2, eventually_ge_atTop (cL * κ), ev4]
    with A hA h1 h2 h3 h4
  have hA0 : 0 < A := by linarith
  have hBe : scale d n A = A ^ ex d n := scale_eq A
  have hB1 : 1 ≤ scale d n A := one_le_scale h₁ hn hA
  have hBn : scale d n A ^ ((1 : ℝ) / n) = A ^ (ex d n / n) := scale_rpow_inv_eq hA0.le
  have hKn' : (scale d n A ^ ((1 : ℝ) / n)) ^ n = scale d n A := scale_rpow_inv hn hA0.le
  set B := scale d n A with hBdef
  have hB0 : 0 < B := by linarith
  set K := Q * B ^ ((1 : ℝ) / n) with hKdef
  have hK : κ ≤ K := by
    rw [hKdef, hBn]
    calc κ ≤ A ^ (ex d n / n) := h1
      _ = 1 * A ^ (ex d n / n) := (one_mul _).symm
      _ ≤ Q * A ^ (ex d n / n) := by gcongr
  have hKB : K ≤ B := by rw [hKdef, hBn, hBe]; exact h2
  have hK0 : 0 < K := lt_of_lt_of_le (by linarith) hK
  have hKn : K ^ n = Q ^ n * B := by rw [hKdef, mul_pow, hKn']
  set L := A / cL with hLdef
  have hL0 : 0 < L := by positivity
  have hρL : 4 * (((N - 1 : ℕ) : ℝ) * ((n + 1) * L)) ≤ A := by
    apply le_of_eq
    rw [hLdef, hcLdef]
    have : ((N - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : N - 1 ≠ 0)
    field_simp
  set T := τ * A * B ^ d with hTdef
  have hT0 : 0 ≤ T := by positivity
  have hTpos : 0 < T := by positivity
  set W := win M T with hWdef
  set F := forms d n A with hFdef
  set X := pts n B with hXdef
  set U := X.filter fun x => ¬ Bal n K x with hUdef
  have hS : size d n A = B ^ (n + 1 - d) / A := rfl
  set S := size d n A with hSdef
  have hSpos : 0 < S := by rw [hS]; positivity
  -- the predicate is about unbalanced points
  have hfilt : (F.filter fun a => c₀ / 2 * S ≤ near d n X M T a - near d n (balPts n B K) M T a) =
      F.filter fun a => c₀ / 2 * S ≤ near d n U M T a :=
    Finset.filter_congr fun a _ => by rw [show balPts n B K = X.filter (Bal n K) from rfl,
      near_sub_filter X (Bal n K) M T a]
  rw [hfilt]
  -- Markov
  have hmk := card_filter_mul_le F (near d n U M T) (fun a _ => near_nonneg U M T a)
    (c₀ / 2 * S) (fun a => c₀ / 2 * S ≤ near d n U M T a) (fun a _ h => h)
  rw [sum_near_eq] at hmk
  -- split the unbalanced points
  set U₁ := U.filter fun x => Bal n L x with hU₁def
  set U₂ := U.filter fun x => ¬ Bal n L x with hU₂def
  have hsplit : ∑ x ∈ U, ∑ t ∈ W, cnt1 F x t =
      ∑ x ∈ U₁, ∑ t ∈ W, cnt1 F x t + ∑ x ∈ U₂, ∑ t ∈ W, cnt1 F x t :=
    (Finset.sum_filter_add_sum_filter_not U _ _).symm
  set bnd : ℝ := (F.card : ℝ) * C₁ / (A * (B / 2) ^ d) with hbnddef
  have hU₁ : ∑ x ∈ U₁, ∑ t ∈ W, cnt1 F x t ≤ U₁.card * (W.card * bnd) := by
    have : ∀ x ∈ U₁, ∑ t ∈ W, cnt1 F x t ≤ W.card * bnd := by
      intro x hx
      obtain ⟨hxU, hbx⟩ := Finset.mem_filter.mp hx
      obtain ⟨hxX, -⟩ := Finset.mem_filter.mp hxU
      obtain ⟨hp, hxB, -⟩ := (mem_pts n).mp hxX
      calc ∑ t ∈ W, cnt1 F x t ≤ ∑ _t ∈ W, bnd := Finset.sum_le_sum fun t _ => by
            have := cnt1_le_uniform (d := d) (by omega) hp hL0.le hbx hB0 hxB hA0 hρL t
            simpa [hbnddef, hC₁def, mul_assoc] using this
        _ = W.card * bnd := by rw [Finset.sum_const, nsmul_eq_mul]
    calc ∑ x ∈ U₁, ∑ t ∈ W, cnt1 F x t ≤ ∑ _x ∈ U₁, W.card * bnd := Finset.sum_le_sum this
      _ = U₁.card * (W.card * bnd) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hU₂ : ∑ x ∈ U₂, ∑ t ∈ W, cnt1 F x t ≤ U₂.card * F.card := by
    calc ∑ x ∈ U₂, ∑ t ∈ W, cnt1 F x t ≤ ∑ _x ∈ U₂, (F.card : ℝ) :=
          Finset.sum_le_sum fun x _ => sum_cnt1_le_card F x W
      _ = U₂.card * F.card := by rw [Finset.sum_const, nsmul_eq_mul]
  have hcU₁ : (U₁.card : ℝ) ≤ CU * B ^ 2 * (B / K) ^ n := by
    refine le_trans ?_ (hunb B K hK hKB)
    exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
  have hcU₂ : (U₂.card : ℝ) ≤ CU * B ^ 2 * (B / L) ^ n := by
    by_cases hLB : L ≤ B
    · have hLκ : κ ≤ L := by rw [hLdef, le_div_iff₀ hcL]; linarith
      refine le_trans ?_ (hunb B L hLκ hLB)
      exact_mod_cast Finset.card_le_card (fun x hx => by
        obtain ⟨hxU, hnb⟩ := Finset.mem_filter.mp hx
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hxU).1, hnb⟩)
    · push Not at hLB
      have hempty : U₂ = ∅ := by
        refine Finset.filter_false_of_mem fun x hx hnb => hnb ?_
        obtain ⟨hxX, -⟩ := Finset.mem_filter.mp hx
        obtain ⟨hp, -, hxB⟩ := (mem_pts n).mp hxX
        exact bal_mono (hxB.trans hLB.le) (bal_self (prim_ne n hp))
      rw [hempty, Finset.card_empty, Nat.cast_zero]
      positivity
  have hW : T / M ≤ W.card := card_win_ge hM hT0
  have hWpos : 0 < (W.card : ℝ) := lt_of_lt_of_le (by positivity) hW
  have hF : (F.card : ℝ) ≤ (3 * A) ^ N := card_forms_le hA
  have hF0 : (0 : ℝ) ≤ F.card := Nat.cast_nonneg _
  -- the two error terms
  have hpow : B ^ n = B ^ d * B ^ (n + 1 - d) / B := by
    rw [← pow_add, Nat.add_sub_cancel' (by omega : d ≤ n + 1), pow_succ]
    field_simp
  have hAN : (3 * A) ^ N = 3 ^ N * A ^ N := mul_pow 3 A N
  have hP₁ : CU * B ^ 2 * (B / K) ^ n * bnd ≤ ε * A ^ N * (c₀ / 2 * S) / 2 := by
    have e1 : CU * B ^ 2 * (B / K) ^ n * bnd =
        (CU * F.card * C₁ * 2 ^ d / Q ^ n) * (B ^ (n + 1 - d) / A) := by
      rw [div_pow, hKn, hbnddef, div_pow, hpow]
      field_simp
    have e2 : ε * A ^ N * (c₀ / 2 * S) / 2 = (ε * c₀ * A ^ N / 4) * (B ^ (n + 1 - d) / A) := by
      rw [hS]; ring
    rw [e1, e2]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have hQpos : 0 < Q ^ n := by positivity
    rw [div_le_iff₀ hQpos]
    have hE : 4 * (2 ^ (d + 1) * CU * C₁ * 3 ^ N) ≤ c₀ * ε * Q ^ n := by
      rw [hE₁def, div_le_iff₀ (by positivity)] at hQn; linarith
    have h2d : (2 : ℝ) ^ (d + 1) = 2 * 2 ^ d := by rw [pow_succ]; ring
    rw [h2d] at hE
    have hFA : (F.card : ℝ) ≤ 3 ^ N * A ^ N := hAN ▸ hF
    exact unb_alg1 hCU.le hC₁.le (by positivity) hc.le hε.le hFA (by positivity) hQpos.le hE
  have hP₂ : CU * B ^ 2 * (B / L) ^ n * (F.card * (M / T)) ≤ ε * A ^ N * (c₀ / 2 * S) / 2 := by
    have e1 : CU * B ^ 2 * (B / L) ^ n * (F.card * (M / T)) =
        (CU * cL ^ n * F.card * M * B / (τ * A ^ n)) * (B ^ (n + 1 - d) / A) := by
      rw [div_pow, hLdef, div_pow, hTdef, hpow]
      field_simp
    have e2 : ε * A ^ N * (c₀ / 2 * S) / 2 = (ε * c₀ * A ^ N / 4) * (B ^ (n + 1 - d) / A) := by
      rw [hS]; ring
    rw [e1, e2]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [div_le_iff₀ (by positivity)]
    have hB2 : E₂ * B ≤ A ^ n := by
      have h5 : E₂ * A ^ ex d n = E₂ * A ^ (ex d n - 1) * A := by
        rw [mul_assoc, ← Real.rpow_add_one hA0.ne']; congr 2; ring
      rw [hBe, h5]
      calc E₂ * A ^ (ex d n - 1) * A ≤ A * A := by gcongr
        _ = A ^ 2 := by ring
        _ ≤ A ^ n := pow_le_pow_right₀ hA (by omega)
    have hE₂' : 8 * CU * M * 3 ^ N * cL ^ n * B ≤ c₀ * τ * ε * A ^ n := by
      rw [hE₂def, div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at hB2; linarith
    have hFA : (F.card : ℝ) ≤ 3 ^ N * A ^ N := hAN ▸ hF
    exact unb_alg2 hCU.le (by positivity) hM0.le hB0.le hc.le hε.le hτ.le hFA (by positivity)
      (by positivity) hE₂'
  -- conclusion
  have htot : (((F.filter fun a => c₀ / 2 * S ≤ near d n U M T a).card : ℕ) : ℝ) * (c₀ / 2 * S) ≤
      ε * A ^ N * (c₀ / 2 * S) := by
    refine hmk.trans ?_
    rw [hsplit, div_le_iff₀ hWpos]
    have h1WT : (1 : ℝ) ≤ W.card * (M / T) := by
      calc (1 : ℝ) = (T / M) * (M / T) := by field_simp
        _ ≤ W.card * (M / T) := mul_le_mul_of_nonneg_right hW (by positivity)
    have hMT : (F.card : ℝ) ≤ W.card * (F.card * (M / T)) := by
      calc (F.card : ℝ) = F.card * 1 := (mul_one _).symm
        _ ≤ F.card * (W.card * (M / T)) := mul_le_mul_of_nonneg_left h1WT hF0
        _ = W.card * (F.card * (M / T)) := by ring
    have hbnd0 : 0 ≤ bnd := by positivity
    have hb1 : (U₁.card : ℝ) * (W.card * bnd) ≤ W.card * (CU * B ^ 2 * (B / K) ^ n * bnd) := by
      calc (U₁.card : ℝ) * (W.card * bnd) ≤ (CU * B ^ 2 * (B / K) ^ n) * (W.card * bnd) :=
            mul_le_mul_of_nonneg_right hcU₁ (mul_nonneg hWpos.le hbnd0)
        _ = W.card * (CU * B ^ 2 * (B / K) ^ n * bnd) := by ring
    have hb2 : (U₂.card : ℝ) * F.card ≤
        W.card * (CU * B ^ 2 * (B / L) ^ n * (F.card * (M / T))) := by
      have h0 : (0 : ℝ) ≤ U₂.card := Nat.cast_nonneg _
      calc (U₂.card : ℝ) * F.card ≤ U₂.card * (W.card * (F.card * (M / T))) :=
            mul_le_mul_of_nonneg_left hMT h0
        _ ≤ (CU * B ^ 2 * (B / L) ^ n) * (W.card * (F.card * (M / T))) :=
            mul_le_mul_of_nonneg_right hcU₂ (by positivity)
        _ = W.card * (CU * B ^ 2 * (B / L) ^ n * (F.card * (M / T))) := by ring
    calc ∑ x ∈ U₁, ∑ t ∈ W, cnt1 F x t + ∑ x ∈ U₂, ∑ t ∈ W, cnt1 F x t ≤
        U₁.card * (W.card * bnd) + U₂.card * F.card := add_le_add hU₁ hU₂
      _ ≤ W.card * (CU * B ^ 2 * (B / K) ^ n * bnd) +
          W.card * (CU * B ^ 2 * (B / L) ^ n * (F.card * (M / T))) := add_le_add hb1 hb2
      _ ≤ W.card * (ε * A ^ N * (c₀ / 2 * S) / 2) + W.card * (ε * A ^ N * (c₀ / 2 * S) / 2) :=
          add_le_add (mul_le_mul_of_nonneg_left hP₁ hWpos.le)
            (mul_le_mul_of_nonneg_left hP₂ hWpos.le)
      _ = ε * A ^ N * (c₀ / 2 * S) * W.card := by ring
  exact le_of_mul_le_mul_right htot (by positivity)

end Core

end HassePrincipleRandomFano

end MathlibExt.NumberTheory.HassePrincipleRandomFanoWanted
