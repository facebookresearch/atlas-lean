/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.Topology.Algebra.Group.Pointwise
import Mathlib.MeasureTheory.Group.Pointwise
import Mathlib.MeasureTheory.Measure.Real

/-!
# Products of small sets and Haar measure

Let `S` be a symmetric set containing `1` in a topological group with a left-invariant measure,
and let `R` consist of quotients of elements of `S` whose `m`-th powers are close. The powers
`R ^ l` stay near `S ^ n` for `l` up to a fixed multiple of `n`. The averaging argument goes
back to A. M. Gleason.
-/

public section

open MeasureTheory Filter Topology
open scoped ENNReal Pointwise

namespace MathlibExt.Topology.TopologicallyQuasinormalNormalKourovka9Problem33.Internal

variable {G : Type} [MeasurableSpace G]

/-- The sum of the measures of the parts of `Y` in the first `n` sets of a sequence. -/
private noncomputable def mass (μ : Measure G) (A : ℕ → Set G) (n : ℕ) (Y : Set G) : ℝ :=
  ∑ j ∈ Finset.range n, μ.real (Y ∩ A j)

private lemma mass_le (μ : Measure G) (A B : ℕ → Set G) (n : ℕ) {Y : Set G} (hy : μ Y ≠ ∞)
    (h : ∀ j, A j ⊆ B (j + 1)) : mass μ A n Y ≤ mass μ B n Y + μ.real Y := by
  have hl : mass μ A n Y ≤ ∑ j ∈ Finset.range n, μ.real (Y ∩ B (j + 1)) :=
    Finset.sum_le_sum fun j _ => measureReal_mono (Set.inter_subset_inter_right Y (h j))
      (measure_ne_top_of_subset Set.inter_subset_left hy)
  have he := Finset.sum_range_succ' (fun j => μ.real (Y ∩ B j)) n
  rw [Finset.sum_range_succ] at he
  have hle := measureReal_mono (s₁ := Y ∩ B n) Set.inter_subset_left hy
  unfold mass at *
  linarith [measureReal_nonneg (μ := μ) (s := Y ∩ B 0)]

private lemma mass_split (μ : Measure G) (A : ℕ → Set G) (n : ℕ) {Y Z : Set G} (hz : μ Z ≠ ∞)
    (hy : MeasurableSet Y) (h : Y ⊆ Z) : mass μ A n (Z \ Y) + mass μ A n Y = mass μ A n Z := by
  unfold mass
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hh := measureReal_sdiff_add_inter (μ := μ) (s := Z ∩ A i) hy
    (measure_ne_top_of_subset Set.inter_subset_left hz)
  rwa [Set.inter_sdiff_right_comm, Set.inter_right_comm, Set.inter_eq_self_of_subset_right h] at hh

private lemma mass_end (μ : Measure G) (A : ℕ → Set G) (n : ℕ) {Y Z : Set G} (hz : μ Z ≠ ∞)
    (hy : MeasurableSet Y) (h : Y ⊆ Z) :
    |mass μ A n Z - mass μ A n Y| ≤ n * (μ.real Z - μ.real Y) := by
  rw [← mass_split μ A n hz hy h, add_sub_cancel_right, ← measureReal_sdiff h hy hz]
  unfold mass
  rw [abs_of_nonneg (Finset.sum_nonneg fun i _ => measureReal_nonneg)]
  calc _ ≤ ∑ _i ∈ Finset.range n, μ.real (Z \ Y) :=
        Finset.sum_le_sum fun _ _ => measureReal_mono Set.inter_subset_left
          (measure_ne_top_of_subset Set.sdiff_subset hz)
    _ = _ := by simp

private lemma mem_of_mass_pos [Group G] (μ : Measure G) (S V : Set G) (n : ℕ) {D : Set G}
    (h1 : 1 ∈ S) {x : G} (h : 0 < mass μ (fun i => S ^ i * V) n (x • D)) :
    x ∈ S ^ n * (V * D⁻¹) := by
  by_contra hn
  refine h.ne' (Finset.sum_eq_zero fun i hi => ?_)
  have hem : (x • D) ∩ (S ^ i * V) = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    rintro _ ⟨⟨d, hd, rfl⟩, y, hy, v, hv, he⟩
    refine hn ⟨y, Set.pow_subset_pow_right h1 (Finset.mem_range.mp hi).le hy, v * d⁻¹,
      Set.mul_mem_mul hv (Set.inv_mem_inv.mpr hd), ?_⟩
    change y * v = x * d at he
    change y * (v * d⁻¹) = x
    rw [← mul_assoc, he, mul_inv_cancel_right]
  simp [hem]

variable [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [BorelSpace G]

private lemma real_smul (μ : Measure G) [μ.IsMulLeftInvariant] (x : G) (D : Set G) :
    μ.real (x • D) = μ.real D := by
  rw [Measure.real, measure_smul, Measure.real]

private lemma mass_smul (μ : Measure G) [μ.IsMulLeftInvariant] (A : ℕ → Set G) (n : ℕ) (x : G)
    (D : Set G) : mass μ A n (x • D) = mass μ (fun i => (fun y => x * y) ⁻¹' A i) n D := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← real_smul μ x (D ∩ _), Set.smul_set_inter]
  congr 2
  exact (Set.image_preimage_eq _ (MulAction.surjective x)).symm

section Layers
variable (μ : Measure G) [μ.IsMulLeftInvariant] (S V : Set G) (n : ℕ)

private lemma mass_step {Y : Set G} (hy : μ Y ≠ ∞) {s : G} (hs : s ∈ S) (hi : s⁻¹ ∈ S) :
    |mass μ (fun i => S ^ i * V) n (s • Y) - mass μ (fun i => S ^ i * V) n Y| ≤ μ.real Y := by
  rw [mass_smul]
  have hstep (i : ℕ) {a y : G} (ha : a ∈ S) (hy : y ∈ S ^ i * V) : a * y ∈ S ^ (i + 1) * V := by
    rw [pow_succ', mul_assoc]
    exact Set.mul_mem_mul ha hy
  refine abs_le.mpr ⟨?_, ?_⟩
  · linarith [mass_le μ (fun i => S ^ i * V) (fun i => (fun y => s * y) ⁻¹' (S ^ i * V)) n hy
      fun i _ hy => hstep i hs hy]
  · linarith [mass_le μ (fun i => (fun y => s * y) ⁻¹' (S ^ i * V)) (fun i => S ^ i * V) n hy
      fun i y hy => by simpa using hstep i hi (show s * y ∈ S ^ i * V from hy)]

private lemma mass_compare {Y Z : Set G} (hz : μ Z ≠ ∞) (hy : MeasurableSet Y) (h : Y ⊆ Z)
    {s : G} (hs : s ∈ S) (hi : s⁻¹ ∈ S) :
    let F := mass μ (fun i => S ^ i * V) n
    |(F (s • Z) - F Z) - (F (s • Y) - F Y)| ≤ μ.real Z - μ.real Y := by
  have hq := mass_step μ S V n (Y := Z \ Y) (measure_ne_top_of_subset Set.sdiff_subset hz) hs hi
  rw [measureReal_sdiff h hy hz] at hq
  have h1 := mass_split μ (fun i => S ^ i * V) n hz hy h
  have h2 := mass_split μ (fun i => S ^ i * V) n (Y := s • Y) (Z := s • Z)
    (by rwa [measure_smul]) (hy.const_smul s) (Set.smul_set_mono h)
  rw [← Set.smul_set_sdiff] at h2
  dsimp only
  rw [← h1, ← h2]
  convert hq using 2
  ring

private lemma telescope (f : ℕ → ℝ) (δ ε : ℝ) (m : ℕ)
    (h : ∀ j < m, |δ - (f (j + 1) - f j)| ≤ ε) : |m * δ - (f m - f 0)| ≤ m * ε := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_succ, add_mul, one_mul, add_mul, one_mul,
      show (m : ℝ) * δ + δ - (f (m + 1) - f 0) =
        ((m : ℝ) * δ - (f m - f 0)) + (δ - (f (m + 1) - f m)) by ring]
    exact (abs_add_le _ _).trans (add_le_add (ih fun j hj => h j (by omega)) (h m (by omega)))

private lemma mass_slope (m : ℕ) {Y Z : Set G} (hz : μ Z ≠ ∞) (hy : MeasurableSet Y) (h : Y ⊆ Z)
    {ε : ℝ} (hy1 : μ.real Y = 1) (hz1 : μ.real Z ≤ 1 + ε) {s : G} (hs : s ∈ S) (hi : s⁻¹ ∈ S)
    (hnear : ∀ k < m, (s ^ k) • Y ⊆ Z) :
    let F := mass μ (fun i => S ^ i * V) n
    |m * (F (s • Y) - F Y) - (F (s ^ m • Y) - F Y)| ≤ m * (2 * ε) := by
  intro F
  have hb : |F (s • Z) - F Z - (F (s • Y) - F Y)| ≤ ε :=
    (mass_compare μ S V n hz hy h hs hi).trans (by linarith)
  have hh (k : ℕ) (hk : k < m) :
      |F (s • Y) - F Y - (F (s ^ (k + 1) • Y) - F (s ^ k • Y))| ≤ 2 * ε := by
    have hc : |F (s • Z) - F Z - (F (s ^ (k + 1) • Y) - F (s ^ k • Y))| ≤ ε := by
      rw [pow_succ', mul_smul]
      refine (mass_compare μ S V n hz (hy.const_smul (s ^ k)) (hnear k hk) hs hi).trans ?_
      rw [real_smul]
      linarith
    rw [abs_le] at hb hc ⊢
    constructor <;> linarith
  simpa using telescope (fun j => F (s ^ j • Y)) _ _ m hh

private lemma mass_pair {m : ℕ} {Y Z P : Set G} (hz : μ Z ≠ ∞) (hy : MeasurableSet Y)
    (h : Y ⊆ Z) (hp : μ P ≠ ∞) {ε η : ℝ} (hy1 : μ.real Y = 1) (hz1 : μ.real Z ≤ 1 + ε)
    (hp1 : μ.real P ≤ 1 + η) (hm : 0 < m) (hε : n * η ≤ m * ε) (hi : ∀ s ∈ S, s⁻¹ ∈ S) {a b : G}
    (ha : a ∈ S) (hb : b ∈ S) (hnear : ∀ s ∈ S, ∀ k < m, (s ^ k) • Y ⊆ Z)
    (ha' : (a ^ m) • Y ⊆ P) (hb' : (b ^ m) • Y ⊆ P) :
    let F := mass μ (fun i => S ^ i * V) n
    |F (b • Y) - F (a • Y)| ≤ 6 * ε := by
  intro F
  have he (x : G) (hx : x • Y ⊆ P) : |F P - F (x • Y)| ≤ m * ε := by
    refine (mass_end μ _ n hp (hy.const_smul x) hx).trans (le_trans ?_ hε)
    rw [real_smul]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h₁ := abs_le.mp (he _ ha')
  have h₂ := abs_le.mp (he _ hb')
  have h₃ := abs_le.mp (mass_slope μ S V n m hz hy h hy1 hz1 ha (hi _ ha) (hnear _ ha))
  have h₄ := abs_le.mp (mass_slope μ S V n m hz hy h hy1 hz1 hb (hi _ hb) (hnear _ hb))
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  refine le_of_mul_le_mul_left ?_ hm'
  rw [← abs_of_pos hm', ← abs_mul, abs_of_pos hm', abs_le]
  constructor <;> linarith

end Layers

/-- Let the first `m` powers of the elements of the symmetric set `S` move translates of `D` only
slightly, and let `R` consist of quotients `b * a⁻¹` of elements of `S` with close `m`-th powers.
Then `R ^ l` lies in `S ^ n * (V * D⁻¹)` as long as `l` is less than a fixed multiple of `n`. -/
lemma pow_subset_of_near [T2Space G] (μ : Measure G) [μ.IsMulLeftInvariant]
    {S V D C W P R : Set G} {n m : ℕ} {ε η : ℝ}
    (hd : IsCompact D) (hd1 : μ.real D = 1) (hdv : D ⊆ V)
    (hw : μ W ≠ ∞) (hw1 : μ.real W ≤ 1 + ε) (hdw : D ⊆ W)
    (hp : μ P ≠ ∞) (hp1 : μ.real P ≤ 1 + η) (hdp : D ⊆ P)
    (hm : 0 < m) (hε : n * η ≤ m * ε) (he : 0 < ε) (h1 : 1 ∈ S) (hi : ∀ s ∈ S, s⁻¹ ∈ S)
    (hc : S ^ n * (V * D⁻¹) ⊆ C)
    (hnear : ∀ t ∈ S * C, ∀ s ∈ S, ∀ j < m, (s ^ j) • (t • D) ⊆ t • W)
    (hR : ∀ r ∈ R, ∃ a ∈ S, ∃ b ∈ S, b * a⁻¹ = r ∧
      ∀ t ∈ S * C, ((a ^ m)⁻¹ * b ^ m) • (t • D) ⊆ t • P)
    {l : ℕ} (hl : l * (6 * ε) < n) : R ^ l ⊆ S ^ n * (V * D⁻¹) := by
  let F := fun z : G => mass μ (fun i => S ^ i * V) n (z • D)
  have hstep {r z : G} (hr : r ∈ R) (hz : z ∈ C) : |F (r * z) - F z| ≤ 6 * ε := by
    obtain ⟨a, ha, b, hb, rfl, hab⟩ := hR r hr
    have ht : a⁻¹ * z ∈ S * C := Set.mul_mem_mul (hi _ ha) hz
    set t := a⁻¹ * z with htdef
    have hbp : b ^ m • (t • D) ⊆ a ^ m • (t • P) := by
      have := Set.smul_set_mono (a := a ^ m) (hab t ht)
      rwa [← mul_smul, mul_inv_cancel_left] at this
    have := mass_pair μ S V n (Y := t • D) (Z := t • W) (P := a ^ m • (t • P)) (m := m)
      (by rwa [measure_smul]) (hd.smul t).measurableSet (Set.smul_set_mono hdw)
      (by rwa [measure_smul, measure_smul]) (by rwa [real_smul]) (by rwa [real_smul])
      (by rwa [real_smul, real_smul]) hm hε hi ha hb (hnear t ht)
      (Set.smul_set_mono (Set.smul_set_mono hdp)) hbp
    rwa [← mul_smul, ← mul_smul, htdef, mul_inv_cancel_left, ← mul_assoc] at this
  have hF1 : F 1 = n := by
    have hD (i : ℕ) : D ∩ (S ^ i * V) = D := Set.inter_eq_self_of_subset_left
      fun d h => ⟨1, Set.one_mem_pow h1, d, hdv h, one_mul _⟩
    simp [F, mass, hD, hd1]
  suffices h : ∀ x ∈ R ^ l, (n : ℝ) - l * (6 * ε) ≤ F x from fun x hx =>
    mem_of_mass_pos μ S V n h1 (lt_of_lt_of_le (sub_pos.mpr hl) (h x hx))
  induction l with
  | zero =>
    intro x hx
    rw [pow_zero, Set.mem_one] at hx
    simp [hx, hF1]
  | succ l ih =>
    intro x hx
    rw [Nat.cast_succ] at hl ⊢
    rw [pow_succ'] at hx
    obtain ⟨r, hr, y, hy, rfl⟩ := hx
    have h₁ : (l : ℝ) * (6 * ε) < n := by linarith
    have h₂ := ih h₁ y hy
    have h₃ := hc (mem_of_mass_pos μ S V n h1 (lt_of_lt_of_le (sub_pos.mpr h₁) h₂))
    have h₄ := (abs_le.mp (hstep hr h₃)).1
    change _ ≤ F (r * y)
    linarith

omit [BorelSpace G] in
/-- Small elements move the translates `t • D`, for `t` in a compact set, only slightly. -/
lemma exists_near (μ : Measure G) [μ.OuterRegular] {D C : Set G} (hd : IsCompact D)
    (h1 : μ D = 1) (hc : IsCompact C) {ε : ℝ} (hε : 0 < ε) :
    ∃ W U : Set G, D ⊆ W ∧ μ W ≠ ∞ ∧ μ.real W ≤ 1 + ε ∧ U ∈ 𝓝 (1 : G) ∧
      ∀ s ∈ U, ∀ t ∈ C, s • (t • D) ⊆ t • W := by
  have hr : μ D < ENNReal.ofReal (1 + ε) := by
    rw [h1, ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)
  obtain ⟨W, hw, ho, hl⟩ := D.exists_isOpen_lt_of_lt _ hr
  have hf := (hl.trans_le le_top).ne
  have ht : ∀ᶠ s : G in 𝓝 1, ∀ z ∈ C ×ˢ D, z.1⁻¹ * s * z.1 * z.2 ∈ W := by
    apply (hc.prod hd).eventually_forall_of_forall_eventually
    rintro ⟨x, d⟩ ⟨_, h⟩
    exact (ho.preimage (f := fun z : G × G × G => z.2.1⁻¹ * z.1 * z.2.1 * z.2.2)
      (by fun_prop)).mem_nhds (by simpa using hw h)
  refine ⟨W, _, hw, hf, ?_, ht, ?_⟩
  · have hb := (ENNReal.toReal_lt_toReal hf ENNReal.ofReal_ne_top).mpr hl
    rw [ENNReal.toReal_ofReal (by positivity)] at hb
    exact hb.le
  · rintro s hs t htc _ ⟨_, ⟨d, hd, rfl⟩, rfl⟩
    exact ⟨_, hs (t, d) ⟨htc, hd⟩, by simp [mul_assoc]⟩

end MathlibExt.Topology.TopologicallyQuasinormalNormalKourovka9Problem33.Internal
