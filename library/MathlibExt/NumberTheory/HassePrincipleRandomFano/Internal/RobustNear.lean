/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.NumberTheory.HassePrincipleRandomFano.Internal.RobustReal
public import MathlibExt.NumberTheory.HassePrincipleRandomFano.Internal.RobustLocal
public import MathlibExt.NumberTheory.HassePrincipleRandomFano.Internal.RobustCount
public import MathlibExt.NumberTheory.HassePrincipleRandomFano.Internal.UnbalProof
public import Mathlib.Analysis.PSeries

/-!
# Near-zeros of a form on slabs of integer points
-/

@[expose] public section

namespace MathlibExt.NumberTheory.HassePrincipleRandomFanoWanted

namespace HassePrincipleRandomFano

namespace Core

open MvPolynomial PrimitiveLimit Jets Finset Filter RealPart

variable {d n : ℕ}

/-- Reducing the coefficients and point modulo `q` reduces the integer evaluation modulo `q`. -/
lemma valAt_red (q : ℕ) (a : Vec d n) (x : Fin (n + 1) → ℤ) :
    valAt (Residues.residue d n q a) (fun l => ((x l : ℤ) : ZMod q)) =
      ((ev d n a x : ℤ) : ZMod q) := by
  unfold valAt poly ev
  rw [map_sum]
  push_cast
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp [Residues.residue]

private lemma prod_insert_eq (m : Fin (n + 1) →₀ ℕ) (j : Fin (n + 1)) (t : ℝ) (y' : Fin n → ℝ) :
    ∏ i ∈ m.support, (Fin.insertNth j t y' : Fin (n + 1) → ℝ) i ^ m i =
      t ^ m j * ∏ l, y' l ^ m (j.succAbove l) := by
  change m.prod (fun i e => (Fin.insertNth j t y' : Fin (n + 1) → ℝ) i ^ e) = _
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_succAbove _ j]
  simp

private lemma value_insert (α : Space d n) (j : Fin (n + 1)) (t : ℝ) (y' : Fin n → ℝ) :
    value d n α (Fin.insertNth j t y') =
      ∑ m : Mon d n, α m * (t ^ m.1 j * ∏ l, y' l ^ m.1 (j.succAbove l)) := by
  unfold value
  exact Finset.sum_congr rfl fun m _ => by rw [prod_insert_eq]

private lemma exp_le (m : Mon d n) (j : Fin (n + 1)) : m.1 j ≤ d := by
  have h := Finset.single_le_sum (f := fun i => m.1 i) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ j)
  rw [← Finsupp.degree_eq_sum, m.2] at h
  exact h

/-- For coefficients of absolute value at most `1`, the value along a coordinate line in
`[-1,1]^(n+1)` is Lipschitz with constant `#Mon · d`. -/
private lemma value_lip {α : Space d n} (hα : ∀ m, |α m| ≤ 1) (j : Fin (n + 1)) {y' : Fin n → ℝ}
    (hy : ∀ l, |y' l| ≤ 1) {t t' : ℝ} (ht : |t| ≤ 1) (ht' : |t'| ≤ 1) :
    |value d n α (Fin.insertNth j t y') - value d n α (Fin.insertNth j t' y')| ≤
      (Fintype.card (Mon d n) * d) * |t - t'| := by
  rw [value_insert, value_insert, ← Finset.sum_sub_distrib]
  have hP : ∀ m : Mon d n, |∏ l, y' l ^ m.1 (j.succAbove l)| ≤ 1 := by
    intro m
    rw [Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun l _ => by
      rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (hy l)
  have hterm : ∀ m : Mon d n, |α m * (t ^ m.1 j * ∏ l, y' l ^ m.1 (j.succAbove l)) -
      α m * (t' ^ m.1 j * ∏ l, y' l ^ m.1 (j.succAbove l))| ≤ d * |t - t'| := by
    intro m
    have e : α m * (t ^ m.1 j * ∏ l, y' l ^ m.1 (j.succAbove l)) -
        α m * (t' ^ m.1 j * ∏ l, y' l ^ m.1 (j.succAbove l)) =
        α m * (t ^ m.1 j - t' ^ m.1 j) * ∏ l, y' l ^ m.1 (j.succAbove l) := by ring
    rw [e, abs_mul, abs_mul]
    have h1 := abs_pow_sub_pow_le t t' (m.1 j)
    have h2 : max |t| |t'| ^ (m.1 j - 1) ≤ 1 :=
      pow_le_one₀ (le_max_of_le_left (abs_nonneg _)) (max_le ht ht')
    have h3 : ((m.1 j : ℕ) : ℝ) ≤ d := by exact_mod_cast exp_le m j
    have h4 : |t ^ m.1 j - t' ^ m.1 j| ≤ d * |t - t'| := by
      calc _ ≤ |t - t'| * (m.1 j : ℝ) * max |t| |t'| ^ (m.1 j - 1) := h1
        _ ≤ |t - t'| * d * 1 := by gcongr
        _ = d * |t - t'| := by ring
    calc |α m| * |t ^ m.1 j - t' ^ m.1 j| * |∏ l, y' l ^ m.1 (j.succAbove l)|
        ≤ 1 * (d * |t - t'|) * 1 := by gcongr; exacts [hα m, hP m]
      _ = d * |t - t'| := by ring
  calc _ ≤ ∑ m : Mon d n, |α m * (t ^ m.1 j * ∏ l, y' l ^ m.1 (j.succAbove l)) -
        α m * (t' ^ m.1 j * ∏ l, y' l ^ m.1 (j.succAbove l))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _m : Mon d n, (d : ℝ) * |t - t'| := Finset.sum_le_sum fun m _ => hterm m
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]; ring

/-- For a form in `Gs c`, each transverse point in the configuration box admits a zero on the
corresponding closed coordinate segment. -/
private lemma ivt_zero {α : Space d n} {c : Cfg n} (hα : α ∈ Gs (d := d) c) {y' : Fin n → ℝ}
    (hy : y' ∈ tbox c.1 c.2.2.1) :
    ∃ t ∈ Set.Icc ((c.2.2.2.1 : ℝ) * ((1 : ℝ) / 2 ^ c.1))
        (((c.2.2.2.1 : ℝ) + c.2.2.2.2.1) * ((1 : ℝ) / 2 ^ c.1)),
      value d n α (Fin.insertNth c.2.1 t y') = 0 := by
  obtain ⟨hA, h⟩ := hα
  obtain ⟨h1, h2⟩ := h y' hy
  have hS : (1 : ℝ) ≤ c.2.2.2.2.1 := by exact_mod_cast hA.1
  have hle : (c.2.2.2.1 : ℝ) * ((1 : ℝ) / 2 ^ c.1)
      ≤ ((c.2.2.2.1 : ℝ) + c.2.2.2.2.1) * ((1 : ℝ) / 2 ^ c.1) := by
    have := mesh_pos c.1
    nlinarith
  have hcont : ContinuousOn (fun t => (if c.2.2.2.2.2 then (1 : ℝ) else -1) * value d n α
      (Fin.insertNth c.2.1 t y'))
      (Set.Icc ((c.2.2.2.1 : ℝ) * ((1 : ℝ) / 2 ^ c.1))
          (((c.2.2.2.1 : ℝ) + c.2.2.2.2.1) * ((1 : ℝ) / 2 ^ c.1))) :=
    (continuous_const.mul ((value_cont' α).comp
      (Continuous.finInsertNth c.2.1 continuous_id continuous_const))).continuousOn
  obtain ⟨t, ht, hz⟩ := intermediate_value_Icc' hle hcont ⟨h2.le, h1.le⟩
  refine ⟨t, ht, ?_⟩
  have hsg : (if c.2.2.2.2.2 then (1 : ℝ) else -1) ≠ 0 := by
    split <;> norm_num
  exact (mul_eq_zero.mp hz).resolve_left hsg

private lemma value_cast_ev (a : Vec d n) (x : Fin (n + 1) → ℤ) :
    value d n (castVec d n a) (fun i => (x i : ℝ)) = (ev d n a x : ℝ) := by
  unfold value ev castVec
  push_cast
  refine Finset.sum_congr rfl fun m _ => ?_
  congr 1
  exact Finsupp.prod_fintype _ _ (fun _ => pow_zero _)

private lemma en_cast (x : Fin (n + 1) → ℤ) : FanoSign.en (fun i => (x i : ℝ)) = pnorm n x := by
  rw [FanoSign.en_eq, pnorm]

/-- Nonzero non-primitive integer points of `[-⌈B⌉,⌈B⌉]^(n+1)` with no common prime divisor at most
`Q₁`. -/
noncomputable def tailSet (B : ℝ) (Q₁ : ℕ) : Finset (Fin (n + 1) → ℤ) := by
  classical
  exact (Fintype.piFinset fun _ => Finset.Icc (-⌈B⌉) ⌈B⌉).filter fun x => x ≠ 0 ∧
    ¬ IsPrim n x ∧ ∀ p : ℕ, p.Prime → p ≤ Q₁ → ∃ l, ¬ (p : ℤ) ∣ x l

open Classical in
/-- For `d ≥ 1`, `A > 0`, `|a| ≤ A`, `castVec d n a ∈ Gs c`, `B ≥ 1`, `0 < τ ≤ #Mon · d / 2^c.1`
and `m ≠ 0`, a lower bound on the sum of the primitive window count and the tail count when
membership in the prescribed residue classes forces divisibility of the value by `M` and excludes
common prime divisors up to `Q₁`. -/
lemma slab_count (hd : 1 ≤ d) {a : Vec d n} {A : ℝ} (hA : 0 < A) (ha : lengthVec d n a ≤ A)
    {c : Cfg n} (hc : castVec d n a ∈ Gs (d := d) c) {B : ℝ} (hB : 1 ≤ B) {τ : ℝ} (hτ : 0 < τ)
    (hτh : τ ≤ (Fintype.card (Mon d n) * d) * ((1 : ℝ) / 2 ^ c.1)) {M m Q₁ : ℕ} [NeZero m]
    {G : Finset (Fin (n + 1) → ZMod m)}
    (hG : ∀ x : Fin (n + 1) → ℤ, FanoBox.red m x ∈ G → (M : ℤ) ∣ ev d n a x ∧
      ∀ p : ℕ, p.Prime → p ≤ Q₁ → ∃ l, ¬ (p : ℤ) ∣ x l) :
    ⌊B * ((1 : ℝ) / 2 ^ c.1) / m⌋₊ ^ n *
        ⌊2 * B * τ / (Fintype.card (Mon d n) * d) / m⌋₊ * #G ≤
      #((pts n B).filter fun x => ev d n a x ∈ win M (τ * A * B ^ d)) +
        #(tailSet (n := n) B Q₁) := by
  set Λ : ℝ := Fintype.card (Mon d n) * d with hΛ
  have hN : 0 < Fintype.card (Mon d n) := Fintype.card_pos_iff.mpr ⟨pw 0⟩
  have hΛ0 : 0 < Λ := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have : (1 : ℝ) ≤ Fintype.card (Mon d n) := by exact_mod_cast hN
    positivity
  set h := ((1 : ℝ) / 2 ^ c.1) with hh
  have hh0 : 0 < h := mesh_pos c.1
  set α : Space d n := A⁻¹ • castVec d n a with hαdef
  have hα : α ∈ Gs (d := d) c := (gs_radial c (castVec d n a) (inv_pos.mpr hA)).mpr hc
  have hαb : ∀ m, |α m| ≤ 1 := by
    intro m
    simp only [hαdef, Pi.smul_apply, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hA]
    rw [inv_mul_le_iff₀ hA, mul_one]
    exact (coordinate_bound d n a m).trans ha
  have hB0 : 0 < B := by linarith
  -- the zero on each line
  let yv : (Fin n → ℤ) → Fin n → ℝ := fun x' l => (x' l : ℝ) / B
  let tstar : (Fin n → ℤ) → ℝ := fun x' =>
    if hy : yv x' ∈ tbox c.1 c.2.2.1 then (ivt_zero hα hy).choose else 0
  have htstar : ∀ x', yv x' ∈ tbox c.1 c.2.2.1 →
      tstar x' ∈ Set.Icc ((c.2.2.2.1 : ℝ) * h) (((c.2.2.2.1 : ℝ) + c.2.2.2.2.1) * h) ∧
        value d n α (Fin.insertNth c.2.1 (tstar x') (yv x')) = 0 := by
    intro x' hy
    simp only [tstar, dite_eq_left hy]
    exact (ivt_zero hα hy).choose_spec
  set lo : (Fin n → ℤ) → ℝ := fun x' => B * (tstar x' - τ / Λ)
  have hcb := FanoBox.count_box (m := m) c.2.1 (fun l => B * ((c.2.2.1 l : ℝ) * h)) (B * h)
    (2 * B * τ / Λ) lo G
  refine hcb.trans ?_
  rw [← card_union_of_disjoint (by
    rw [Finset.disjoint_left]
    intro x h1 h2
    obtain ⟨-, hnp, -⟩ := (mem_filter.mp h2).2
    exact hnp ((mem_pts n).mp (mem_filter.mp h1).1).1)]
  refine card_le_card fun x hx => ?_
  obtain ⟨hxb, hxG⟩ := mem_filter.mp hx
  obtain ⟨x', hx', hxt⟩ := mem_biUnion.mp hxb
  obtain ⟨t, ht, rfl⟩ := mem_image.mp hxt
  rw [Fintype.mem_piFinset] at hx'
  rw [Finset.mem_Icc] at ht
  -- the real point
  have hy : yv x' ∈ tbox c.1 c.2.2.1 := by
    intro l _
    have h1 := hx' l
    rw [Finset.mem_Icc] at h1
    have e1 := (Int.ceil_le.mp h1.1)
    have e2 := (Int.le_floor.mp h1.2)
    constructor
    · rw [le_div_iff₀ hB0]; linarith
    · rw [div_le_iff₀ hB0]; linarith
  obtain ⟨hts, hzero⟩ := htstar x' hy
  have htb : |(t : ℝ) / B - tstar x'| ≤ τ / Λ := by
    have e1 := Int.ceil_le.mp ht.1
    have e2 := Int.le_floor.mp ht.2
    simp only [lo] at e1 e2
    rw [abs_le]
    constructor
    · rw [le_sub_iff_add_le, le_div_iff₀ hB0]; nlinarith
    · rw [sub_le_iff_le_add, div_le_iff₀ hB0]
      have : 2 * B * τ / Λ = B * (2 * (τ / Λ)) := by ring
      nlinarith
  have hτΛ : τ / Λ ≤ h := by rw [div_le_iff₀ hΛ0]; linarith
  have hAdm := hα.1
  have hreg := hAdm.2 (yv x') hy ((t : ℝ) / B) ⟨by linarith [abs_le.mp htb, hts.1],
    by linarith [abs_le.mp htb, hts.2]⟩
  have hreg' := hAdm.2 (yv x') hy (tstar x') ⟨by linarith [hts.1], by linarith [hts.2]⟩
  -- the real point is the scaled integer point
  have hz : (Fin.insertNth c.2.1 ((t : ℝ) / B) (yv x') : Fin (n + 1) → ℝ) =
      B⁻¹ • fun i => ((Fin.insertNth c.2.1 t x' : Fin (n + 1) → ℤ) i : ℝ) := by
    funext i
    refine Fin.succAboveCases c.2.1 ?_ (fun l => ?_) i
    · simp [div_eq_inv_mul]
    · simp [yv, div_eq_inv_mul]
  have hen : FanoSign.en (Fin.insertNth c.2.1 ((t : ℝ) / B) (yv x')) =
      B⁻¹ * pnorm n (Fin.insertNth c.2.1 t x') := by
    rw [hz, FanoSign.en_smul (inv_pos.mpr hB0).le, en_cast]
  have hval : value d n α (Fin.insertNth c.2.1 ((t : ℝ) / B) (yv x')) =
      A⁻¹ * (B⁻¹) ^ d * (ev d n a (Fin.insertNth c.2.1 t x') : ℝ) := by
    rw [hz, value_smul, hαdef, value_smul_coef, value_cast_ev]; ring
  -- bounds
  have hcoord : ∀ z : Fin (n + 1) → ℝ, FanoSign.en z ≤ 1 → ∀ l, |z l| ≤ 1 :=
    fun z hz l => (FanoSign.abs_le_en z l).trans hz
  have hyl : ∀ l, |yv x' l| ≤ 1 := by
    intro l
    have := hcoord _ hreg.2 (c.2.1.succAbove l)
    simpa using this
  have hlip := value_lip hαb c.2.1 hyl (by simpa using hcoord _ hreg.2 c.2.1)
    (by simpa using hcoord _ hreg'.2 c.2.1)
  rw [hzero, sub_zero, hval] at hlip
  have hev : |(ev d n a (Fin.insertNth c.2.1 t x') : ℝ)| ≤ τ * A * B ^ d := by
    have h1 : A⁻¹ * (B⁻¹) ^ d * |(ev d n a (Fin.insertNth c.2.1 t x') : ℝ)| ≤ τ := by
      have := hlip.trans (mul_le_mul_of_nonneg_left htb hΛ0.le)
      rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hA), abs_of_pos (by positivity)] at this
      calc _ ≤ Λ * (τ / Λ) := this
        _ = τ := by field_simp
    have hAB : 0 < A * B ^ d := by positivity
    have e : (A * B ^ d) * (A⁻¹ * (B⁻¹) ^ d) = 1 := by
      rw [inv_pow]; field_simp
    calc |(ev d n a (Fin.insertNth c.2.1 t x') : ℝ)|
        = (A * B ^ d) * (A⁻¹ * (B⁻¹) ^ d) * |(ev d n a (Fin.insertNth c.2.1 t x') : ℝ)| := by
          rw [e, one_mul]
      _ = (A * B ^ d) * (A⁻¹ * (B⁻¹) ^ d * |(ev d n a (Fin.insertNth c.2.1 t x') : ℝ)|) := by
          ring
      _ ≤ (A * B ^ d) * τ := mul_le_mul_of_nonneg_left h1 hAB.le
      _ = τ * A * B ^ d := by ring
  have hpn : B / 2 < pnorm n (Fin.insertNth c.2.1 t x') ∧
      pnorm n (Fin.insertNth c.2.1 t x') ≤ B := by
    rw [hen] at hreg
    obtain ⟨r1, r2⟩ := hreg
    rw [inv_mul_eq_div, lt_div_iff₀ hB0] at r1
    rw [inv_mul_eq_div, div_le_iff₀ hB0] at r2
    constructor <;> linarith
  obtain ⟨hM, hp⟩ := hG _ hxG
  have hwin : ev d n a (Fin.insertNth c.2.1 t x') ∈ win M (τ * A * B ^ d) := by
    simp only [win, mem_filter, Finset.mem_Icc]
    rw [abs_le] at hev
    refine ⟨⟨?_, Int.le_floor.mpr (by exact_mod_cast hev.2)⟩, hM⟩
    have : -(τ * A * B ^ d) ≤ (ev d n a (Fin.insertNth c.2.1 t x') : ℝ) := hev.1
    have h2 : -ev d n a (Fin.insertNth c.2.1 t x') ≤ ⌊τ * A * B ^ d⌋ :=
      Int.le_floor.mpr (by push_cast; linarith)
    omega
  by_cases hprim : IsPrim n (Fin.insertNth c.2.1 t x')
  · exact mem_union_left _ (mem_filter.mpr ⟨(mem_pts n).mpr ⟨hprim, hpn⟩, hwin⟩)
  · refine mem_union_right _ (mem_filter.mpr ⟨?_, ?_, hprim, hp⟩)
    · rw [Fintype.mem_piFinset]
      intro i
      have h1 : |((Fin.insertNth c.2.1 t x' : Fin (n + 1) → ℤ) i : ℝ)| ≤ B := by
        have := FanoSign.abs_le_en (fun i => ((Fin.insertNth c.2.1 t x' : Fin (n + 1) → ℤ) i : ℝ)) i
        rw [en_cast] at this
        exact this.trans hpn.2
      rw [abs_le] at h1
      rw [Finset.mem_Icc]
      constructor
      · have : ((-⌈B⌉ : ℤ) : ℝ) ≤ ((Fin.insertNth c.2.1 t x' : Fin (n + 1) → ℤ) i : ℝ) := by
          push_cast; linarith [Int.le_ceil B]
        exact_mod_cast this
      · have : ((Fin.insertNth c.2.1 t x' : Fin (n + 1) → ℤ) i : ℝ) ≤ ((⌈B⌉ : ℤ) : ℝ) := by
          linarith [Int.le_ceil B]
        exact_mod_cast this
    · intro h0
      rw [h0] at hpn
      have : pnorm n (0 : Fin (n + 1) → ℤ) = 0 := by simp [pnorm]
      rw [this] at hpn
      linarith [hpn.1]

open Classical in
private lemma card_mult (B' g : ℕ) (hg : 1 ≤ g) (hgB : g ≤ B') :
    ((((Fintype.piFinset fun _ : Fin (n + 1) => Finset.Icc (-(B' : ℤ)) B').filter
      fun x => ∀ i, (g : ℤ) ∣ x i).card : ℕ) : ℝ) ≤ (3 * B' / g) ^ (n + 1) := by
  set D := (Fintype.piFinset fun _ : Fin (n + 1) => Finset.Icc (-(B' : ℤ)) B').filter
    fun x => ∀ i, (g : ℤ) ∣ x i
  set q := B' / g with hq
  have hg0 : (0 : ℤ) < g := by exact_mod_cast hg
  have hqz : ((q : ℕ) : ℤ) = (B' : ℤ) / g := by rw [hq]; push_cast; rfl
  have hmaps : ∀ x ∈ D, (fun i => x i / (g : ℤ)) ∈
      Fintype.piFinset fun _ : Fin (n + 1) => Finset.Icc (-(q : ℤ)) q := by
    intro x hx
    obtain ⟨h1, h2⟩ := mem_filter.mp hx
    rw [Fintype.mem_piFinset] at h1 ⊢
    intro i
    have hb := Finset.mem_Icc.mp (h1 i)
    have he : (g : ℤ) * (x i / g) = x i := Int.mul_ediv_cancel' (h2 i)
    rw [Finset.mem_Icc, hqz]
    constructor
    · have : -(x i / g) ≤ (B' : ℤ) / g := by
        rw [Int.le_ediv_iff_mul_le hg0]; nlinarith
      linarith
    · rw [Int.le_ediv_iff_mul_le hg0]; nlinarith
  have hinj : Set.InjOn (fun x : Fin (n + 1) → ℤ => fun i => x i / (g : ℤ)) D := by
    intro x hx y hy hxy
    funext i
    have h1 := congrFun hxy i
    have ex : (g : ℤ) * (x i / g) = x i := Int.mul_ediv_cancel' ((mem_filter.mp hx).2 i)
    have ey : (g : ℤ) * (y i / g) = y i := Int.mul_ediv_cancel' ((mem_filter.mp hy).2 i)
    simp only at h1
    rw [← ex, ← ey, h1]
  have hc := Finset.card_le_card_of_injOn _ hmaps hinj
  rw [Fintype.card_piFinset, Finset.prod_const, Int.card_Icc, card_univ, Fintype.card_fin] at hc
  have e : ((q : ℤ) + 1 - -(q : ℤ)).toNat = 2 * q + 1 := by omega
  rw [e] at hc
  have hq1 : 1 ≤ q := (Nat.one_le_div_iff hg).mpr hgB
  have hqr : (q : ℝ) ≤ B' / g := Nat.cast_div_le
  have h3 : ((2 * q + 1 : ℕ) : ℝ) ≤ 3 * B' / g := by
    push_cast
    have : (1 : ℝ) ≤ q := by exact_mod_cast hq1
    rw [mul_div_assoc]; linarith
  calc ((D.card : ℕ) : ℝ) ≤ (((2 * q + 1) ^ (n + 1) : ℕ) : ℝ) := by exact_mod_cast hc
    _ = ((2 * q + 1 : ℕ) : ℝ) ^ (n + 1) := by push_cast; ring
    _ ≤ (3 * B' / g) ^ (n + 1) := pow_le_pow_left₀ (by positivity) h3 _

open Classical in
/-- For `n ≥ 1`, `B ≥ 1` and `Q₁ ≥ 1`, the tail set has cardinality at most `2(6B)^(n+1)/Q₁`. -/
lemma card_tail (hn : 1 ≤ n) {B : ℝ} (hB : 1 ≤ B) {Q₁ : ℕ} (hQ : 1 ≤ Q₁) :
    ((tailSet (n := n) B Q₁).card : ℝ) ≤ 2 * (6 * B) ^ (n + 1) / Q₁ := by
  set B' := ⌈B⌉₊ with hB'
  have hBz : ⌈B⌉ = (B' : ℤ) := (Int.natCast_ceil_eq_ceil (by linarith)).symm
  set D : ℕ → Finset (Fin (n + 1) → ℤ) := fun g =>
    (Fintype.piFinset fun _ : Fin (n + 1) => Finset.Icc (-(B' : ℤ)) B').filter
      fun x => ∀ i, (g : ℤ) ∣ x i
  have hsub : tailSet (n := n) B Q₁ ⊆ (Finset.Ioc Q₁ B').biUnion D := by
    intro x hx
    obtain ⟨hcube, hx0, hnp, hsmall⟩ := mem_filter.mp hx
    rw [hBz] at hcube
    simp only [IsPrim, not_forall] at hnp
    obtain ⟨k, hk, hku⟩ := hnp
    have hk0 : k ≠ 0 := by
      rintro rfl
      apply hx0
      funext i
      exact zero_dvd_iff.mp (hk i)
    set g := k.natAbs with hgdef
    have hg1 : g ≠ 1 := fun h => hku (Int.isUnit_iff_natAbs_eq.mpr h)
    have hg0 : g ≠ 0 := Int.natAbs_ne_zero.mpr hk0
    have hgd : ∀ i, (g : ℤ) ∣ x i := fun i => Int.natAbs_dvd.mpr (hk i)
    have hgQ : Q₁ < g := by
      by_contra hle
      push Not at hle
      have hp := Nat.minFac_prime hg1
      obtain ⟨l, hl⟩ := hsmall g.minFac hp ((Nat.minFac_le (by omega)).trans hle)
      exact hl ((Int.natCast_dvd_natCast.mpr (Nat.minFac_dvd g)).trans (hgd l))
    have hgB : g ≤ B' := by
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hx0
      have h1 := Int.natAbs_le_of_dvd_ne_zero (hgd i) hi
      have h2 := Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp hcube) i)
      have : (x i).natAbs ≤ B' := by omega
      simp at h1
      omega
    exact mem_biUnion.mpr ⟨g, Finset.mem_Ioc.mpr ⟨hgQ, hgB⟩,
      mem_filter.mpr ⟨hcube, hgd⟩⟩
  have hB'1 : (B' : ℝ) ≤ 2 * B := by
    have := Nat.ceil_lt_add_one (show 0 ≤ B by linarith)
    linarith
  have hB'0 : (1 : ℝ) ≤ B' := by
    have : (1 : ℕ) ≤ B' := Nat.one_le_iff_ne_zero.mpr (by
      rw [hB']; exact (Nat.ceil_pos.mpr (by linarith)).ne')
    exact_mod_cast this
  have hterm : ∀ g ∈ Finset.Ioc Q₁ B', (((D g).card : ℕ) : ℝ) ≤
      (3 * B') ^ (n + 1) * ((g : ℝ) ^ 2)⁻¹ := by
    intro g hg
    obtain ⟨hg1, hg2⟩ := Finset.mem_Ioc.mp hg
    have hgpos : (1 : ℝ) ≤ g := by exact_mod_cast (show 1 ≤ g by omega)
    refine (card_mult B' g (by omega) hg2).trans ?_
    rw [div_pow, div_eq_mul_inv]
    gcongr
    omega
  calc ((tailSet (n := n) B Q₁).card : ℝ) ≤ (((Finset.Ioc Q₁ B').biUnion D).card : ℝ) := by
        exact_mod_cast card_le_card hsub
    _ ≤ ∑ g ∈ Finset.Ioc Q₁ B', (((D g).card : ℕ) : ℝ) := by exact_mod_cast card_biUnion_le
    _ ≤ ∑ g ∈ Finset.Ioc Q₁ B', (3 * B') ^ (n + 1) * ((g : ℝ) ^ 2)⁻¹ := sum_le_sum hterm
    _ = (3 * B') ^ (n + 1) * ∑ g ∈ Finset.Ioo Q₁ (B' + 1), ((g : ℝ) ^ 2)⁻¹ := by
        rw [← Finset.mul_sum]
        congr 1
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext g; simp [Finset.mem_Ioc, Finset.mem_Ioo]
    _ ≤ (3 * B') ^ (n + 1) * (2 / ((Q₁ : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left (sum_Ioo_inv_sq_le Q₁ (B' + 1)) (by positivity)
    _ ≤ (6 * B) ^ (n + 1) * (2 / Q₁) := by
        have hQ0 : (0 : ℝ) < Q₁ := by exact_mod_cast hQ
        have h1 : 3 * (B' : ℝ) ≤ 6 * B := by linarith
        have h2 : 2 / ((Q₁ : ℝ) + 1) ≤ 2 / Q₁ :=
          div_le_div_of_nonneg_left (by norm_num) hQ0 (by linarith)
        exact mul_le_mul (pow_le_pow_left₀ (by positivity) h1 _) h2 (by positivity)
          (by positivity)
    _ = 2 * (6 * B) ^ (n + 1) / Q₁ := by ring

end Core

end HassePrincipleRandomFano

end MathlibExt.NumberTheory.HassePrincipleRandomFanoWanted
