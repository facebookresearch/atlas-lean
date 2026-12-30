/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.TopologicallyQuasinormalNormalKourovka9Problem33.Internal.EscapeScale
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Algebra.Group.TransferInstance
import Mathlib.Tactic.Group
import Mathlib.Topology.Algebra.FilterBasis

/-!
# The vector space of one-parameter subgroups

In a locally compact group without small subgroups, the one-parameter subgroups form a
finite-dimensional real vector space: the sum of `a` and `b` is the limit, along an ultrafilter, of
the powers of `a (1 / n) * b (1 / n)`. This is due to A. M. Gleason and H. Yamabe. The sum is
constructed from sequences along an ultrafilter, as in the nonstandard treatment of J. Hirschfeld.
-/

public section

open Filter Topology
open scoped Pointwise

namespace MathlibExt.Topology.TopologicallyQuasinormalNormalKourovka9Problem33.Internal

variable {G : Type} [Group G] [TopologicalSpace G]

/-! ### Scalars -/

/-- Multiplication by scalars. -/
instance instSMulLine : SMul ℝ (Line G) where
  smul r a := ⟨fun t => a.fn (r * t), fun x y => by rw [mul_add, a.add],
    a.cont.comp (continuous_const.mul continuous_id)⟩

/-- The value of a multiple. -/
@[simp] lemma smul_fn (r : ℝ) (a : Line G) (t : ℝ) : (r • a).fn t = a.fn (r * t) := rfl

private lemma mul_smul_line (r s : ℝ) (a : Line G) : (r * s) • a = r • s • a := by
  ext t; simp only [smul_fn]; congr 1; ring

private lemma one_smul_line (a : Line G) : (1 : ℝ) • a = a := by ext t; simp

private lemma Line.zpow_one_div (a : Line G) (n : ℕ) (j : ℤ) :
    a.fn (1 / (n : ℝ)) ^ j = a.fn (j / n) := by rw [← a.zpow, mul_one_div]

/-- Integral parts of multiples approximate a real number. -/
lemma tendsto_floor_div (t : ℝ) :
    Tendsto (fun n : ℕ => (⌊(n : ℝ) * t⌋ : ℝ) / n) atTop (𝓝 t) := by
  have h : Tendsto (fun n : ℕ => Int.fract ((n : ℝ) * t) / n) atTop (𝓝 0) :=
    squeeze_zero (fun n => div_nonneg (Int.fract_nonneg _) n.cast_nonneg)
      (fun n => div_le_div_of_nonneg_right (Int.fract_lt_one _).le n.cast_nonneg)
      tendsto_one_div_atTop_nhds_zero_nat
  have h1 := (tendsto_const_nhds (x := t)).sub h
  rw [sub_zero] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [← Int.self_sub_floor]
  field_simp
  ring

/-- Along `hyperfilter ℕ`, the powers of `a (1 / n)` converge to the one-parameter subgroup `a`. -/
lemma Line.limit (a : Line G) (t : ℝ) :
    Tendsto (fun n : ℕ => a.fn (1 / (n : ℝ)) ^ ⌊(n : ℝ) * t⌋) (hyperfilter ℕ) (𝓝 (a.fn t)) := by
  simp only [a.zpow_one_div]
  exact (a.cont.tendsto t).comp ((tendsto_floor_div t).mono_left Nat.hyperfilter_le_atTop)

/-! ### Sequences of small elements -/

variable [LocallyCompactSpace G] [NoSmallSubgroups G]

/-- Sequences whose `n`-th term has escape time at least a fixed multiple of `n`. -/
private def BigSeq (g : ℕ → G) : Prop :=
  ∃ c : ℕ, 0 < c ∧ ∀ᶠ n in hyperfilter ℕ, g n ∈ scale G (n / c)

/-- Sequences with `g n ∈ scale G (L * n)` along `hyperfilter ℕ`, for every `L`. -/
@[expose] def SmallSeq (g : ℕ → G) : Prop := ∀ L : ℕ, ∀ᶠ n in hyperfilter ℕ, g n ∈ scale G (L * n)

private lemma eventually_ge (m : ℕ) : ∀ᶠ n in hyperfilter ℕ, m ≤ n :=
  Nat.hyperfilter_le_atTop (eventually_ge_atTop m)

private lemma BigSeq.inv {g : ℕ → G} : BigSeq g → BigSeq fun n => (g n)⁻¹
  | ⟨c, hc, h⟩ => ⟨c, hc, h.mono fun _ => inv_mem_scale⟩

private lemma SmallSeq.inv {g : ℕ → G} (h : SmallSeq g) : SmallSeq fun n => (g n)⁻¹ :=
  fun L => (h L).mono fun _ => inv_mem_scale

variable [IsTopologicalGroup G]

private lemma BigSeq.tendsto [T2Space G] {g : ℕ → G} (hg : BigSeq g) :
    Tendsto g (hyperfilter ℕ) (𝓝 1) := by
  obtain ⟨c, hc, h⟩ := hg
  refine tendsto_def.mpr fun V hV => ?_
  obtain ⟨m, hm⟩ := exists_scale_subset hV
  filter_upwards [h, eventually_ge (m * c)] with n h1 h2
  exact hm (scale_anti ((Nat.le_div_iff_mul_le hc).mpr h2) h1)

variable [T2Space G]

private lemma BigSeq.eventually_mem {g : ℕ → G} (hg : BigSeq g) :
    ∀ᶠ n in hyperfilter ℕ, g n ∈ win G := hg.tendsto (win_mem_nhds G)

private lemma SmallSeq.mul {g h : ℕ → G} (hg : SmallSeq g) (hh : SmallSeq h) :
    SmallSeq fun n => g n * h n := by
  obtain ⟨c, -, hp⟩ := exists_scale_mul_subset (G := G)
  intro L
  filter_upwards [hg (c * L), hh (c * L)] with n h1 h2
  rw [mul_assoc] at h1 h2
  exact hp _ (Set.mul_mem_mul h1 h2)

private lemma BigSeq.mul {g h : ℕ → G} (hg : BigSeq g) (hh : BigSeq h) :
    BigSeq fun n => g n * h n := by
  obtain ⟨c, hc2, hp⟩ := exists_scale_mul_subset (G := G)
  obtain ⟨a, ha, h1⟩ := hg
  obtain ⟨b, hb, h2⟩ := hh
  refine ⟨c * a * b, by positivity, ?_⟩
  filter_upwards [h1, h2] with n h1 h2
  have hd := Nat.div_mul_le_self n (c * a * b)
  set d := n / (c * a * b)
  refine hp d (Set.mul_mem_mul (scale_anti ((Nat.le_div_iff_mul_le ha).mpr ?_) h1)
    (scale_anti ((Nat.le_div_iff_mul_le hb).mpr ?_) h2))
  · exact le_trans (by nlinarith [Nat.zero_le (d * c * a)]) hd
  · exact le_trans (by nlinarith [Nat.zero_le (d * c * b)]) hd

private lemma BigSeq.comm {g h : ℕ → G} (hg : BigSeq g)
    (hh : Tendsto h (hyperfilter ℕ) (𝓝 1)) :
    SmallSeq fun n => g n * (h n * g n * (h n)⁻¹)⁻¹ := by
  obtain ⟨c, hc, hg⟩ := hg
  intro L
  obtain ⟨U, hU, hs⟩ := eventually_conj (G := G) (L * (2 * c))
  obtain ⟨m, hm⟩ := eventually_atTop.mp hs
  filter_upwards [hg, hh hU, eventually_ge (m * c), eventually_ge c] with n h1 h2 h3 h4
  refine scale_anti ?_ (hm _ ((Nat.le_div_iff_mul_le hc).mpr h3) _ h1 _ h2)
  calc L * n ≤ L * (2 * (n / c * c)) := Nat.mul_le_mul_left _ (le_div_mul hc h4)
    _ = _ := by ring

/-- Conjugating a sequence of very large escape times by elements of a compact set. -/
lemma SmallSeq.conj {g h : ℕ → G} (hg : SmallSeq g) {B : Set G} (hB : IsCompact B)
    (hh : ∀ᶠ n in hyperfilter ℕ, h n ∈ B) : SmallSeq fun n => h n * g n * (h n)⁻¹ := by
  obtain ⟨k, hk0, hc⟩ := exists_conj_mem_scale hB
  intro L
  filter_upwards [hg (L * k), hh] with n h1 h2
  exact hc _ _ h2 _ (by rw [mul_right_comm]; exact h1)

/-- Multiplying an element with powers in a compact set by an element of large escape time changes
its powers little. -/
private lemma exists_mul_pow_near {B V : Set G} (hB : IsCompact B) (hV : V ∈ 𝓝 (1 : G)) :
    ∃ k : ℕ, 0 < k ∧ ∀ N : ℕ, ∀ e ∈ scale G (N * k), ∀ b : G, (∀ i ≤ N, b ^ i ∈ B) →
      ∀ j ≤ N, (e * b) ^ j * (b ^ j)⁻¹ ∈ V := by
  obtain ⟨k₀, hk₀, hc⟩ := exists_conj_mem_scale hB
  obtain ⟨k₁, hk₁, hw⟩ := exists_scale_pow_subset hV
  refine ⟨k₁ * k₀, by positivity, fun N e he b hb j hj => ?_⟩
  have h1 : ∀ j ≤ N, (e * b) ^ j * (b ^ j)⁻¹ ∈ scale G (N * k₁) ^ j := by
    intro j hj
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ (scale G (N * k₁)), show (e * b) ^ (j + 1) * (b ^ (j + 1))⁻¹ =
        (e * b) ^ j * (b ^ j)⁻¹ * (b ^ j * e * (b ^ j)⁻¹) by rw [pow_succ, pow_succ]; group]
      exact Set.mul_mem_mul (ih (by omega))
        (hc (N * k₁) (b ^ j) (hb j (by omega)) e (by rwa [mul_assoc]))
  exact hw N (Set.pow_subset_pow_right (one_mem_scale _) hj (h1 j hj))

/-! ### Sequences and one-parameter subgroups -/

omit [IsTopologicalGroup G] [T2Space G] in
/-- If `a ∈ ball G R` and `m ≤ R * n`, then `a (1 / n)` lies in the escape set of index `m`. -/
lemma one_div_mem_scale {a : Line G} {R : ℝ} (h : a ∈ ball G R) {n m : ℕ} (hn : 0 < n)
    (hm : (m : ℝ) ≤ R * n) : a.fn (1 / (n : ℝ)) ∈ scale G m := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  exact mem_scale_of_ball h (by rwa [abs_of_pos (by positivity), mul_one_div, div_le_iff₀ hn0])

omit [T2Space G] [IsTopologicalGroup G] in
/-- Every one-parameter subgroup stays in the fixed neighbourhood for some time. -/
lemma exists_mem_ball (a : Line G) : ∃ R : ℝ, 0 < R ∧ a ∈ ball G R := by
  have h0 : ∀ᶠ t in 𝓝 (0 : ℝ), a.fn t ∈ win G :=
    a.cont.continuousAt.eventually_mem (by rw [a.zero]; exact win_mem_nhds G)
  obtain ⟨r, hr, hK⟩ := Metric.eventually_nhds_iff.mp h0
  exact ⟨r / 2, by positivity, fun t ht => hK (by rw [Real.dist_eq, sub_zero]; linarith)⟩

omit [T2Space G] [IsTopologicalGroup G] in
private lemma Line.bigSeq (a : Line G) : BigSeq fun n => a.fn (1 / (n : ℝ)) := by
  obtain ⟨R, hR, ha⟩ := exists_mem_ball a
  obtain ⟨c, hc⟩ := exists_nat_gt (1 / R)
  have hc0 : (0 : ℝ) < c := (one_div_pos.mpr hR).trans hc
  refine ⟨c, by exact_mod_cast hc0, (eventually_ge 1).mono fun n hn => one_div_mem_scale ha hn ?_⟩
  refine Nat.cast_div_le.trans ?_
  rw [div_lt_iff₀ hR] at hc
  rw [div_le_iff₀ hc0]
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

private lemma exists_line_of_bigSeq {g : ℕ → G} (hg : BigSeq g) :
    ∃ a : Line G, (∀ t, Tendsto (fun n : ℕ => g n ^ ⌊(n : ℝ) * t⌋) (hyperfilter ℕ) (𝓝 (a.fn t))) ∧
      SmallSeq fun n => g n * (a.fn (1 / (n : ℝ)))⁻¹ := by
  obtain ⟨c, hc, hg⟩ := hg
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  have hn : Tendsto (fun n : ℕ => n / c) (hyperfilter ℕ) atTop :=
    (Nat.tendsto_div_const_atTop hc.ne').mono_left Nat.hyperfilter_le_atTop
  obtain ⟨a, ha, ht⟩ := exists_limit_line hn hg
  have hdiv (n : ℕ) : |(n : ℝ) - (n / c : ℕ) * c| ≤ c := by
    have h1 : ((n % c : ℕ) : ℝ) + c * (n / c : ℕ) = n := by exact_mod_cast Nat.mod_add_div n c
    have h2 : ((n % c : ℕ) : ℝ) ≤ c := by exact_mod_cast (Nat.mod_lt n hc).le
    rw [abs_le]
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (n % c)]
  refine ⟨⟨fun t => a.fn (c * t), fun x y => by rw [mul_add, a.add], a.cont.comp (by fun_prop)⟩,
    fun t => ?_, fun L => ?_⟩
  · have hj (n : ℕ) : (⌊(n : ℝ) * t⌋ - ⌊((n / c : ℕ) : ℝ) * (c * t)⌋).natAbs ≤ ⌈c * |t|⌉₊ + 1 := by
      have h1 : |(n : ℝ) * t - (n / c : ℕ) * (c * t)| ≤ c * |t| := by
        rw [← mul_assoc, ← sub_mul, abs_mul]
        exact mul_le_mul_of_nonneg_right (hdiv n) (abs_nonneg t)
      have h2 : |((⌊(n : ℝ) * t⌋ - ⌊((n / c : ℕ) : ℝ) * (c * t)⌋ : ℤ) : ℝ)| < c * |t| + 1 := by
        push_cast
        rw [abs_le] at h1
        rw [abs_lt]
        constructor <;> linarith [Int.floor_le ((n : ℝ) * t), Int.lt_floor_add_one ((n : ℝ) * t),
          Int.floor_le (((n / c : ℕ) : ℝ) * (c * t)),
          Int.lt_floor_add_one (((n / c : ℕ) : ℝ) * (c * t))]
      rw [← Int.cast_abs, ← Nat.cast_natAbs] at h2
      have h3 := h2.trans_le (add_le_add_left (Nat.le_ceil (c * |t|)) 1)
      exact_mod_cast h3.le
    have h := (tendsto_zpow_of_bounded hn hg _ (Eventually.of_forall hj)).mul (ht (c * t))
    rw [one_mul] at h
    exact h.congr fun n => by rw [← zpow_add, sub_add_cancel]
  · obtain ⟨d, -, hp⟩ := exists_scale_mul_subset (G := G)
    filter_upwards [mul_inv_mem_scale_of_limit (d * L * (2 * c)) hn hg ha ht, eventually_ge c,
      hn.eventually_ge_atTop (d * L * c), hn.eventually_ge_atTop 1] with n h1 h2 h3 h4
    have hm : (0 : ℝ) < (n / c : ℕ) := by exact_mod_cast h4
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    rw [show g n * (a.fn (c * (1 / (n : ℝ))))⁻¹ = (g n * (a.fn (1 / ((n / c : ℕ) : ℝ)))⁻¹) *
      a.fn (1 / ((n / c : ℕ) : ℝ) - c * (1 / (n : ℝ))) by
        rw [sub_eq_add_neg, a.add, a.neg]; group]
    refine hp (L * n) (Set.mul_mem_mul (scale_anti ?_ h1) (mem_scale_of_ball ha ?_))
    · calc d * (L * n) = d * L * n := by ring
        _ ≤ d * L * (2 * (n / c * c)) := Nat.mul_le_mul_left _ (le_div_mul hc h2)
        _ = _ := by ring
    · rw [show 1 / ((n / c : ℕ) : ℝ) - c * (1 / (n : ℝ)) =
        ((n : ℝ) - (n / c : ℕ) * c) / ((n / c : ℕ) * n) by field_simp, abs_div,
        abs_of_pos (mul_pos hm hn0), ← mul_div_assoc, div_le_one (mul_pos hm hn0)]
      have h5 : (d * L * c : ℝ) ≤ (n / c : ℕ) := by exact_mod_cast h3
      calc ((d * (L * n) : ℕ) : ℝ) * |(n : ℝ) - (n / c : ℕ) * c| ≤ (d * (L * n) : ℕ) * c :=
            mul_le_mul_of_nonneg_left (hdiv n) (Nat.cast_nonneg _)
        _ = d * L * c * n := by push_cast; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right h5 hn0.le

/-- Multiplying `b (1 / n)` by an element of large escape time changes its powers little. -/
lemma exists_line_pow_near (b : Line G) {t : ℝ} (ht : 0 ≤ t) {V : Set G} (hV : V ∈ 𝓝 (1 : G)) :
    ∃ k : ℕ, 0 < k ∧ ∀ n : ℕ, 0 < n → ∀ e ∈ scale G (k * n),
      (e * b.fn (1 / (n : ℝ))) ^ ⌊(n : ℝ) * t⌋ * (b.fn (1 / (n : ℝ)) ^ ⌊(n : ℝ) * t⌋)⁻¹ ∈ V := by
  obtain ⟨m, hm⟩ := exists_nat_ge t
  obtain ⟨k, hk, hw⟩ := exists_mul_pow_near
    ((isCompact_Icc (a := (0 : ℝ)) (b := m)).image b.cont) hV
  refine ⟨(m + 1) * k, by positivity, fun n hn e he => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [← Int.natCast_floor_eq_floor (by positivity), zpow_natCast, zpow_natCast]
  refine hw (m * n) e (scale_anti ?_ he) _ (fun i hi => ?_) _ (Nat.floor_le_of_le ?_)
  · calc m * n * k ≤ m * n * k + n * k := Nat.le_add_right _ _
      _ = _ := by ring
  · rw [← zpow_natCast, b.zpow_one_div]
    refine ⟨_, ⟨by positivity, ?_⟩, rfl⟩
    rw [div_le_iff₀ hn0]
    exact_mod_cast hi
  · push_cast
    nlinarith

private lemma eq_of_smallSeq {a b : Line G}
    (h : SmallSeq fun n => a.fn (1 / (n : ℝ)) * (b.fn (1 / (n : ℝ)))⁻¹) : a = b := by
  have key : ∀ t : ℝ, 0 ≤ t → a.fn t = b.fn t := by
    intro t ht
    by_contra hne
    obtain ⟨V, hV, hVc, hVs⟩ := exists_mem_nhds_isClosed_subset
      (show ({a.fn t * (b.fn t)⁻¹}ᶜ : Set G) ∈ 𝓝 (1 : G) from
        isClosed_singleton.isOpen_compl.mem_nhds fun h => hne (mul_inv_eq_one.mp h.symm))
    obtain ⟨k, -, hw⟩ := exists_line_pow_near b ht hV
    refine hVs (hVc.mem_of_tendsto ((a.limit t).mul (b.limit t).inv) ?_) rfl
    filter_upwards [h k, eventually_ge 1] with n h1 hn
    simpa using hw n hn _ h1
  ext t
  rcases le_total 0 t with ht | ht
  · exact key t ht
  · have := key (-t) (by linarith)
    rw [a.neg, b.neg] at this
    exact inv_injective this

/-! ### Addition -/

variable (G) in
private noncomputable def bigSub : Subgroup (ℕ → G) where
  carrier := {g | BigSeq g}
  one_mem' := ⟨1, one_pos, Eventually.of_forall fun _ => one_mem_scale _⟩
  mul_mem' := BigSeq.mul
  inv_mem' := BigSeq.inv

variable (G) in
private noncomputable def smallSub : Subgroup (bigSub G) where
  carrier := {g | SmallSeq g.1}
  one_mem' := fun _ => Eventually.of_forall fun _ => one_mem_scale _
  mul_mem' := SmallSeq.mul
  inv_mem' := SmallSeq.inv

private instance normal_smallSub : (smallSub G).Normal where
  conj_mem e he g := (show SmallSeq e.1 from he).conj (isCompact_win G) (BigSeq.eventually_mem g.2)

private noncomputable instance commGroupSeq : CommGroup (bigSub G ⧸ smallSub G) :=
  { (inferInstance : Group (bigSub G ⧸ smallSub G)) with
    mul_comm := by
      intro x y
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
      obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective y
      rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq]
      have := BigSeq.comm (BigSeq.inv h.2) (BigSeq.inv g.2).tendsto
      change SmallSeq _
      convert this using 2 with n
      change (g.1 n * h.1 n)⁻¹ * (h.1 n * g.1 n) = _
      group }

private noncomputable def Line.cls (a : Line G) : bigSub G ⧸ smallSub G :=
  QuotientGroup.mk ⟨_, a.bigSeq⟩

private lemma cls_eq_mk_iff {a : Line G} {g : bigSub G} :
    a.cls = QuotientGroup.mk g ↔ SmallSeq fun n => g.1 n * (a.fn (1 / (n : ℝ)))⁻¹ := by
  rw [Line.cls, QuotientGroup.eq]
  constructor
  · intro h
    convert (show SmallSeq _ from h).conj (isCompact_win G) a.bigSeq.eventually_mem using 2 with n
    change _ = a.fn (1 / (n : ℝ)) * ((a.fn (1 / (n : ℝ)))⁻¹ * g.1 n) * (a.fn (1 / (n : ℝ)))⁻¹
    group
  · intro h
    change SmallSeq _
    convert h.conj (isCompact_win G) a.bigSeq.inv.eventually_mem using 2 with n
    change (a.fn (1 / (n : ℝ)))⁻¹ * g.1 n = _
    group

private lemma cls_bijective : Function.Bijective (Line.cls (G := G)) := by
  constructor
  · intro a b h
    exact (eq_of_smallSeq (cls_eq_mk_iff (g := ⟨_, b.bigSeq⟩).mp h)).symm
  · intro x
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨a, -, ha⟩ := exists_line_of_bigSeq g.2
    exact ⟨a, cls_eq_mk_iff.mpr ha⟩

private noncomputable def lineEquiv : Line G ≃ Additive (bigSub G ⧸ smallSub G) :=
  (Equiv.ofBijective _ cls_bijective).trans Additive.ofMul

/-- Addition of one-parameter subgroups. -/
@[no_expose] noncomputable instance instAddCommGroupLine : AddCommGroup (Line G) :=
  lineEquiv.addCommGroup

private lemma cls_add (a b : Line G) : (a + b).cls = a.cls * b.cls := by
  have : lineEquiv (a + b) = lineEquiv a + lineEquiv b := by
    rw [Equiv.add_def, Equiv.apply_symm_apply]
  exact this

/-- The value of the zero one-parameter subgroup. -/
@[simp] lemma zero_fn (t : ℝ) : (0 : Line G).fn t = 1 := by
  have h0 : (0 : Line G).cls = 1 := by
    have : lineEquiv (0 : Line G) = 0 := by rw [Equiv.zero_def, Equiv.apply_symm_apply]
    exact this
  have : (0 : Line G) = ⟨fun _ => 1, fun _ _ => (one_mul 1).symm, continuous_const⟩ := by
    refine cls_bijective.1 (h0.trans ((QuotientGroup.eq_one_iff _).mpr ?_).symm)
    exact fun _ => Eventually.of_forall fun _ => one_mem_scale _
  rw [this]

/-- At small times, the values of `a + b` are close to the products of those of `a` and `b`. -/
lemma smallSeq_add (a b : Line G) :
    SmallSeq fun n => a.fn (1 / (n : ℝ)) * b.fn (1 / (n : ℝ)) * ((a + b).fn (1 / (n : ℝ)))⁻¹ :=
  cls_eq_mk_iff (g := ⟨_, a.bigSeq⟩ * ⟨_, b.bigSeq⟩).mp (cls_add a b)

/-- The sum is determined by its values at small times. -/
lemma eq_add_of_smallSeq {a b c : Line G}
    (h : SmallSeq fun n => a.fn (1 / (n : ℝ)) * b.fn (1 / (n : ℝ)) * (c.fn (1 / (n : ℝ)))⁻¹) :
    c = a + b := by
  refine cls_bijective.1 (.trans ?_ (cls_add a b).symm)
  exact cls_eq_mk_iff (g := ⟨_, a.bigSeq⟩ * ⟨_, b.bigSeq⟩).mpr h

/-- Along `hyperfilter ℕ`, the powers of `a (1 / n) * b (1 / n)` converge to `a + b`. -/
lemma add_limit (a b : Line G) (t : ℝ) :
    Tendsto (fun n : ℕ => (a.fn (1 / (n : ℝ)) * b.fn (1 / (n : ℝ))) ^ ⌊(n : ℝ) * t⌋)
      (hyperfilter ℕ) (𝓝 ((a + b).fn t)) := by
  obtain ⟨c, hc, hs⟩ := exists_line_of_bigSeq (a.bigSeq.mul b.bigSeq)
  rw [← eq_add_of_smallSeq hs]
  exact hc t

/-! ### Topology -/

omit [IsTopologicalGroup G] [T2Space G] in
private lemma ball_anti {R S : ℝ} (h : R ≤ S) : ball G S ⊆ ball G R := fun _ ha t ht =>
  ha t (ht.trans h)

private lemma eq_zero_of_ball {a : Line G} (h : ∀ R : ℝ, 0 < R → a ∈ ball G R) : a = 0 := by
  ext t
  rw [zero_fn]
  refine eq_one_of_zpow_mem_win fun j => ?_
  rw [← a.zpow]
  exact h (|(j : ℝ) * t| + 1) (by positivity) _ (by linarith)

omit [IsTopologicalGroup G] in
private lemma mem_ball_of_limit {g : ℕ → G} {a : Line G} {R S : ℝ} (hRS : R < S)
    (ha : ∀ t, Tendsto (fun n : ℕ => g n ^ ⌊(n : ℝ) * t⌋) (hyperfilter ℕ) (𝓝 (a.fn t)))
    (hg : ∀ᶠ n : ℕ in hyperfilter ℕ, g n ∈ scale G ⌊S * n⌋₊) : a ∈ ball G R := by
  intro t ht
  apply (isCompact_win G).isClosed.mem_of_tendsto (ha t)
  have hd : 0 < S - R := by linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / (S - R))
  filter_upwards [hg, eventually_ge N] with n h1 hn
  refine h1 _ (Nat.le_floor ?_)
  have hn' : 2 / (S - R) < n := hN.trans_le (by exact_mod_cast hn)
  rw [div_lt_iff₀ hd] at hn'
  have h2 := mul_le_mul_of_nonneg_left (abs_le.mp ht).1 (Nat.cast_nonneg (α := ℝ) n)
  have h3 := mul_le_mul_of_nonneg_left (abs_le.mp ht).2 (Nat.cast_nonneg (α := ℝ) n)
  rw [Nat.cast_natAbs, Int.cast_abs, abs_le]
  constructor <;> nlinarith [Int.floor_le ((n : ℝ) * t), Int.lt_floor_add_one ((n : ℝ) * t)]

private lemma exists_add_mem_ball : ∃ c : ℝ, 1 ≤ c ∧ ∀ R : ℝ, 0 < R → ∀ a ∈ ball G (c * R),
    ∀ b ∈ ball G (c * R), a + b ∈ ball G R := by
  obtain ⟨c, hc, hp⟩ := exists_scale_mul_subset (G := G)
  refine ⟨2 * c, by exact_mod_cast (by omega : 1 ≤ 2 * c), fun R hR a ha b hb => ?_⟩
  refine mem_ball_of_limit (show R < 2 * R by linarith) (add_limit a b)
    ((eventually_ge 1).mono fun n hn => hp _ (Set.mul_mem_mul ?_ ?_))
  all_goals
    refine one_div_mem_scale ‹_› hn ?_
    push_cast
    have := Nat.floor_le (show 0 ≤ 2 * R * (n : ℝ) by positivity)
    nlinarith [Nat.cast_nonneg (α := ℝ) c]

private lemma add_smul_line (r s : ℝ) (a : Line G) : (r + s) • a = r • a + s • a := by
  apply eq_add_of_smallSeq
  simp only [smul_fn, add_mul, a.add, mul_inv_cancel]
  exact fun _ => Eventually.of_forall fun _ => one_mem_scale _

omit [IsTopologicalGroup G] [T2Space G] in
/-- If `a ∈ ball G S` and `|r| * R ≤ S`, then `r • a ∈ ball G R`. -/
lemma smul_mem_ball {a : Line G} {r R S : ℝ} (h : a ∈ ball G S) (hr : |r| * R ≤ S) :
    r • a ∈ ball G R := fun t ht => by
  rw [smul_fn]
  apply h
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_left ht (abs_nonneg r)).trans hr

private noncomputable def smulHom (a : Line G) : ℝ →+ Line G :=
  AddMonoidHom.mk' (· • a) fun r s => add_smul_line r s a

/-- The value of the negative. -/
lemma neg_fn (a : Line G) (t : ℝ) : (-a).fn t = (a.fn t)⁻¹ := by
  have : -a = (-1 : ℝ) • a := by
    have := (smulHom a).map_neg 1
    change (-1 : ℝ) • a = -((1 : ℝ) • a) at this
    rw [this, one_smul_line]
  rw [this, smul_fn, neg_one_mul, a.neg]

@[instance_reducible] private noncomputable def lineBasis : AddGroupFilterBasis (Line G) :=
  addGroupFilterBasisOfComm {U | ∃ R : ℝ, 0 < R ∧ U = ball G R} ⟨_, 1, one_pos, rfl⟩
    (by
      rintro _ _ ⟨R, hR, rfl⟩ ⟨S, hS, rfl⟩
      exact ⟨_, ⟨max R S, by positivity, rfl⟩, fun a ha =>
        ⟨ball_anti (le_max_left _ _) ha, ball_anti (le_max_right _ _) ha⟩⟩)
    (by
      rintro _ ⟨R, _, rfl⟩ t _
      rw [zero_fn]; exact mem_of_mem_nhds (win_mem_nhds G))
    (by
      rintro _ ⟨R, hR, rfl⟩
      obtain ⟨c, hc, h⟩ := exists_add_mem_ball (G := G)
      refine ⟨_, ⟨c * R, by positivity, rfl⟩, ?_⟩
      rintro _ ⟨a, ha, b, hb, rfl⟩
      exact h R hR a ha b hb)
    (by
      rintro _ ⟨R, hR, rfl⟩
      refine ⟨_, ⟨R, hR, rfl⟩, fun a ha t ht => ?_⟩
      rw [neg_fn, ← a.neg]
      exact ha _ (by rwa [abs_neg]))

/-- The topology given by the balls. -/
@[no_expose] noncomputable instance instTopologicalSpaceLine : TopologicalSpace (Line G) :=
  lineBasis.topology

/-- Addition is continuous. -/
instance instIsTopologicalAddGroupLine : IsTopologicalAddGroup (Line G) :=
  lineBasis.isTopologicalAddGroup

/-- The neighbourhoods of zero are the sets that contain a ball of positive radius. -/
lemma mem_nhds_zero_iff {U : Set (Line G)} : U ∈ 𝓝 0 ↔ ∃ R : ℝ, 0 < R ∧ ball G R ⊆ U := by
  rw [(lineBasis (G := G)).nhds_zero_hasBasis.mem_iff]
  constructor
  · rintro ⟨_, ⟨R, hR, rfl⟩, h⟩; exact ⟨R, hR, h⟩
  · rintro ⟨R, hR, h⟩; exact ⟨_, ⟨R, hR, rfl⟩, h⟩

/-- Balls of positive radius are neighbourhoods of zero. -/
lemma ball_mem_nhds {R : ℝ} (hR : 0 < R) : ball G R ∈ 𝓝 0 :=
  mem_nhds_zero_iff.mpr ⟨R, hR, Set.Subset.rfl⟩

/-- The topology is Hausdorff. -/
instance instT2SpaceLine : T2Space (Line G) := by
  apply IsTopologicalAddGroup.t2Space_of_zero_sep
  intro a ha
  by_contra! h
  exact ha (eq_zero_of_ball fun R hR => h _ (ball_mem_nhds hR))

private lemma tendsto_smul_zero (a : Line G) : Tendsto (fun r : ℝ => r • a) (𝓝 0) (𝓝 0) := by
  refine tendsto_def.mpr fun U hU => ?_
  obtain ⟨R, hR, hRU⟩ := mem_nhds_zero_iff.mp hU
  obtain ⟨S, hS, ha⟩ := exists_mem_ball a
  filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) (show 0 < S / R by positivity)] with r hr
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, le_div_iff₀ hR] at hr
  exact hRU (smul_mem_ball ha hr)

private lemma smul_add_line (r : ℝ) (a b : Line G) : r • (a + b) = r • a + r • b := by
  have hc (x : Line G) : Continuous fun r : ℝ => r • x :=
    continuous_of_continuousAt_zero (smulHom x) (by
      change Tendsto _ _ (𝓝 ((smulHom x) 0))
      rw [map_zero]; exact tendsto_smul_zero x)
  refine Rat.denseRange_cast.induction_on r
    (isClosed_eq (hc _) ((hc a).add (hc b))) fun q => ?_
  have hn (n : ℤ) (x : Line G) : (n : ℝ) • x = n • x := by
    have := map_zsmul (smulHom x) n (1 : ℝ)
    change (n • (1 : ℝ)) • x = n • ((1 : ℝ) • x) at this
    rwa [one_smul_line, zsmul_one] at this
  have hd : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  have hq (x : Line G) : ((q.den : ℤ) : ℝ) • (q : ℝ) • x = q.num • x := by
    rw [← mul_smul_line, ← hn, Int.cast_natCast]
    congr 1
    exact_mod_cast q.den_mul_eq_num
  have hinj {x y : Line G} (h : ((q.den : ℤ) : ℝ) • x = ((q.den : ℤ) : ℝ) • y) : x = y := by
    have := congrArg ((q.den : ℝ)⁻¹ • ·) h
    simpa only [← mul_smul_line, Int.cast_natCast, inv_mul_cancel₀ hd, one_smul_line] using this
  apply hinj
  rw [hq, smul_add, ← hq a, ← hq b, hn _ (_ + _), smul_add, ← hn, ← hn]

/-- The one-parameter subgroups form a real vector space. -/
noncomputable instance instModuleLine : Module ℝ (Line G) where
  one_smul := by exact one_smul_line
  mul_smul := by exact mul_smul_line
  smul_zero r := by ext t; rw [smul_fn, zero_fn, zero_fn]
  smul_add := by exact smul_add_line
  add_smul := by exact add_smul_line
  zero_smul a := by ext t; rw [smul_fn, zero_mul, a.zero, zero_fn]

/-- Multiplication by scalars is continuous. -/
instance instContinuousSMulLine : ContinuousSMul ℝ (Line G) := by
  refine ContinuousSMul.of_nhds_zero ?_ tendsto_smul_zero fun r => ?_
  · refine tendsto_def.mpr fun U hU => ?_
    obtain ⟨R, hR, hRU⟩ := mem_nhds_zero_iff.mp hU
    filter_upwards [prod_mem_prod (Metric.closedBall_mem_nhds (0 : ℝ) one_pos) (ball_mem_nhds hR)]
      with p hp
    have hp1 := hp.1
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hp1
    exact hRU (smul_mem_ball hp.2 (by nlinarith))
  · refine tendsto_def.mpr fun U hU => ?_
    obtain ⟨R, hR, hRU⟩ := mem_nhds_zero_iff.mp hU
    filter_upwards [ball_mem_nhds (show 0 < (|r| + 1) * R by positivity)] with a ha
    exact hRU (smul_mem_ball ha (by nlinarith))

/-! ### Finite dimension -/

/-- Pointwise convergence inside the unit ball is convergence. -/
lemma tendsto_of_pointwise {ι : Type*} {l : Filter ι} {h : ι → Line G} {b : Line G}
    (hb : b ∈ ball G 1) (hh : ∀ᶠ i in l, h i ∈ ball G 1)
    (hp : ∀ t, Tendsto (fun i => (h i).fn t) l (𝓝 (b.fn t))) : Tendsto h l (𝓝 b) := by
  rw [← tendsto_sub_nhds_zero_iff]
  refine tendsto_def.mpr fun V hV => ?_
  obtain ⟨S, hS, hSV⟩ := mem_nhds_zero_iff.mp hV
  obtain ⟨L, hL⟩ := exists_nat_gt S
  obtain ⟨e, he, U, hU, hcl⟩ := exists_close (G := G) L
  have hlim : Tendsto (fun i => (b.fn (1 / e))⁻¹ * (h i).fn (1 / e)) l (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (b.fn (1 / e))⁻¹)).mul (hp (1 / e))
  filter_upwards [hh, hlim (interior_mem_nhds.mpr hU)] with i h1 h2
  refine hSV ?_
  change h i - b ∈ ball G S
  rw [sub_eq_add_neg]
  refine mem_ball_of_limit hL (add_limit _ _) ?_
  have hq (a : Line G) : Tendsto (fun n : ℕ => a.fn (1 / (n : ℝ)) ^ (n / e)) (hyperfilter ℕ)
      (𝓝 (a.fn (1 / e))) := by
    simp only [← a.npow]
    exact (a.cont.tendsto _).comp ((tendsto_div_mul he).mono_left Nat.hyperfilter_le_atTop)
  filter_upwards [Nat.hyperfilter_le_atTop hcl, eventually_ge 1,
    ((hq b).inv.mul (hq (h i))) (mem_interior_iff_mem_nhds.mp h2)] with n h3 hn h4
  rw [neg_fn, show ⌊(L : ℝ) * n⌋₊ = L * n by exact_mod_cast Nat.floor_natCast (R := ℝ) (L * n)]
  exact h3 _ (one_div_mem_scale hb hn (by simp)) _ (one_div_mem_scale h1 hn (by simp)) h4

private lemma isCompact_ball : IsCompact (ball G 1) := by
  rw [isCompact_iff_ultrafilter_le_nhds]
  intro U hU
  have hU' : ∀ᶠ a in (U : Filter (Line G)), a ∈ ball G 1 := le_principal_iff.mp hU
  have hex (t : ℝ) : ∃ x : G, Tendsto (fun a : Line G => a.fn t) U (𝓝 x) := by
    obtain ⟨m, hm⟩ := exists_nat_gt |t|
    have hm0 : (0 : ℝ) < m := (abs_nonneg t).trans_lt hm
    obtain ⟨x, -, hx⟩ := (isCompact_win_pow (G := G) m).ultrafilter_le_nhds'
      (U.map fun a => a.fn t) (hU'.mono fun a ha => by
        change a.fn t ∈ _
        rw [show t = (m : ℝ) * (t / m) by field_simp, a.npow]
        exact Set.pow_mem_pow (ha _ (by
          rw [abs_div, abs_of_pos hm0, div_le_one hm0]; exact hm.le)))
    exact ⟨x, hx⟩
  choose b hb using hex
  have hadd (x y : ℝ) : b (x + y) = b x * b y :=
    tendsto_nhds_unique (hb _) (((hb x).mul (hb y)).congr fun a => (a.add x y).symm)
  have hwin (t : ℝ) (ht : |t| ≤ 1) : b t ∈ win G :=
    (isCompact_win G).isClosed.mem_of_tendsto (hb t) (hU'.mono fun a ha => ha t ht)
  exact ⟨⟨b, hadd, continuous_of_additive hadd one_pos hwin⟩, hwin,
    tendsto_of_pointwise (h := id) hwin hU' hb⟩

/-- The space of one-parameter subgroups is finite-dimensional. -/
instance instFiniteDimensionalLine : FiniteDimensional ℝ (Line G) :=
  have : LocallyCompactSpace (Line G) :=
    isCompact_ball.locallyCompactSpace_of_mem_nhds_of_addGroup (ball_mem_nhds one_pos)
  FiniteDimensional.of_locallyCompactSpace ℝ

end MathlibExt.Topology.TopologicallyQuasinormalNormalKourovka9Problem33.Internal
