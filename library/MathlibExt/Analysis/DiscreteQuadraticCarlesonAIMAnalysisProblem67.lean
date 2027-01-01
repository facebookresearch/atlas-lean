/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# The discrete quadratic Carleson operator on ℓ² (AIM multilinear operators workshop, Question 8)

AIM workshop Carleson theorems and multilinear operators, Question 8 (Anderson, Pierce): the
discrete analogue of the Stein-Wainger polynomial Carleson theorem, `‖sup_λ |∑_m f(n - m) e^{iλm²} /
m|‖_{ℓ²_n} ≲ ‖f‖_{ℓ²}`.
-/

module

public import Mathlib.Analysis.Complex.Exponential
import MathlibExt.Analysis.DiscreteQuadratic.BlockTruncations

@[expose] public section

namespace MathlibExt.Analysis.DiscreteQuadraticCarlesonAIMAnalysisProblem67Wanted

/-!
Source: AIM workshop Carleson theorems and multilinear operators (2015), open problems compiled by
S. Guo, https://aimath.org/pastworkshops/multilinopsproblems.pdf, Question 8 (T. Anderson, L.
Pierce). UnsolvedMath record UM-20000535 (`AIM-ANALYSIS-0067`), dataset ulamai/UnsolvedMath v1.8.0,
CC BY 4.0.

The `m = 0` term is omitted (it is undefined). The estimate is stated on finitely supported `f`,
which are dense in `ℓ²(ℤ)` and make every inner sum finite; the supremum over `λ ∈ ℝ` is linearized
by an arbitrary choice `λ = t(n)` for each `n`, and the `ℓ²` sum is bounded on every window `|n| ≤
N`, which together are equivalent to the displayed bound. The phase `e^{iλm²}` is Krause and Roos's
`e(λ m²) = e^{2πiλm²}` after rescaling `λ`, which does not change the supremum over `λ ∈ ℝ`.
-/

/-- `∑_{m ≠ 0} f(n - m) e^{i t m²} / m` for a finitely supported `f : ℤ → ℂ`, written as a sum
over `k = n - m` in the support of `f`. -/
noncomputable def quadraticModulatedHilbert (f : ℤ →₀ ℂ) (n : ℤ) (t : ℝ) : ℂ :=
  ∑ k ∈ f.support.filter (· ≠ n),
    f k * Complex.exp (Complex.I * t * ((n - k : ℤ) : ℂ) ^ 2) / ((n - k : ℤ) : ℂ)

/-- The AIM question (Carleson theorems and multilinear operators, Question 8, T. Anderson and L.
Pierce): the discrete quadratic Carleson operator `f ↦ sup_t |∑_{m ≠ 0} f(n - m) e^{i t m²} / m|` is
bounded on `ℓ²(ℤ)`, stated on finitely supported `f` with the supremum linearized (an arbitrary
`t = t(n)` for each `n`) and over the finite windows `|n| ≤ N`. -/
def discreteQuadraticCarleson : Prop :=
  ∃ C : ℝ, ∀ (f : ℤ →₀ ℂ) (t : ℤ → ℝ) (N : ℕ),
    ∑ n ∈ Finset.Icc (-(N : ℤ)) N, ‖quadraticModulatedHilbert f n (t n)‖ ^ 2 ≤
      C * ∑ k ∈ f.support, ‖f k‖ ^ 2

open MathlibExt.Analysis.DiscreteQuadratic

noncomputable section

open Finset

/-! ### Scale decomposition and removal of the cutoff

Split the transform into dyadic annuli. Away from the major arcs, the inverse estimate
for quadratic sums controls the Gram matrix. On the major arcs, group the rational
centers by denominator. In each group a given output uses one center across all scales.
The scaled errors grow by a factor of four at each doubling. The annuli with error less
than one therefore give an interval of pure rational terms plus differences. The other
annuli and those differences contribute at most one term per dyadic error bin.

`minor_bound`, `rational_bound`, and `perturbation_bound` supply summable bounds for
these three parts. A finite cutoff suffices for every support and output window.
-/

private def active (a : ℝ) (j : ℕ) : Prop :=
  64 ≤ (2 : ℕ) ^ j ∧ ∃ r, IsMajor a (2 ^ j) r

private instance instDecidableActive (a : ℝ) (j : ℕ) : Decidable (active a j) :=
  Classical.propDecidable _

private def center (a : ℝ) (j : ℕ) : ℚ := if h : active a j then h.2.choose else 0

private lemma center_major {a : ℝ} {j : ℕ} (h : active a j) : IsMajor a (2 ^ j) (center a j) := by
  rw [center, dite_eq_left h]
  exact h.2.choose_spec

private def bandIndex (a : ℝ) (j : ℕ) := Nat.log 2 (center a j).den

private lemma center_band (a : ℝ) (j : ℕ) : InBand (2 ^ bandIndex a j) (center a j) := by
  refine ⟨Nat.pow_log_le_self _ (center a j).den_pos.ne', ?_⟩
  simpa only [bandIndex, pow_succ'] using Nat.lt_pow_succ_log_self (by decide : 1 < 2)
    (center a j).den

private def scaled (a : ℝ) (r : ℚ) (j : ℕ) := |a - r| * ((2 ^ j : ℕ) : ℝ) ^ 2

private lemma scaled_mono (a : ℝ) (r : ℚ) {i j : ℕ} (h : i ≤ j) :
    scaled a r i ≤ scaled a r j := by unfold scaled; gcongr

private lemma major_small {a : ℝ} {r : ℚ} {N : ℕ} (hn : 64 ≤ N) (h : IsMajor a N r) :
    r.den ^ 2 ≤ N ∧ |a - r| * N ≤ 1 / 8 := by
  refine ⟨(pow_le_pow_right₀ (show 1 ≤ r.den from r.den_pos) (by decide : 2 ≤ 100)).trans h.1, ?_⟩
  let t := |a - r| * (N : ℝ) ^ 2
  have hn' : (64 : ℝ) ≤ N := by exact_mod_cast hn
  have ht : t ^ 2 ≤ N := by
    rcases le_total t 1 with h₁ | h₁
    · exact (pow_le_one₀ (by unfold t; positivity) h₁).trans (by linarith)
    · exact (pow_le_pow_right₀ h₁ (by decide : 2 ≤ 100)).trans h.2
  have hu : 8 * t ≤ N := (sq_le_sq₀ (by unfold t; positivity) (by positivity)).mp (by nlinarith)
  apply le_of_mul_le_mul_right _ (by linarith : (0 : ℝ) < N)
  unfold t at hu
  linarith

private lemma major_unique {a : ℝ} {r s : ℚ} {N M : ℕ} (hn : 64 ≤ N) (hm : N ≤ M)
    (hr : IsMajor a N r) (hs : IsMajor a M s) (hd : s.den ^ 2 ≤ 4 * N) : r = s := by
  obtain ⟨hr₁, hr₂⟩ := major_small hn hr
  have hs₂ := (major_small (hn.trans hm) hs).2
  have ht : r.den * s.den ≤ 2 * N := by
    have hh := Nat.mul_le_mul hr₁ hd
    apply (pow_le_pow_iff_left₀ (by omega) (by omega) (by decide : 2 ≠ 0)).mp
    rw [mul_pow]
    nlinarith
  have he : |(r : ℝ) - s| * N ≤ 1 / 4 := by
    have hv := mul_le_mul_of_nonneg_right (abs_sub_le (r : ℝ) a s) (Nat.cast_nonneg N)
    rw [abs_sub_comm _ a, add_mul] at hv
    have ht' := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hm) (abs_nonneg (a - s))
    linarith
  have hd' := (Nat.le_of_dvd (Nat.mul_pos r.den_pos s.den_pos) (Rat.sub_den_dvd r s)).trans ht
  have hd'' : ((r - s).den : ℝ) ≤ 2 * N := by exact_mod_cast hd'
  have hnum : ((r - s).num : ℝ) = (r - s).den * ((r : ℝ) - s) := by
    rw [← Rat.cast_sub]; exact_mod_cast (r - s).den_mul_eq_num.symm
  have hlt : |((r - s).num : ℝ)| < 1 := by
    rw [hnum, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    linarith [mul_le_mul_of_nonneg_right hd'' (abs_nonneg ((r : ℝ) - s))]
  exact sub_eq_zero.mp (Rat.zero_of_num_zero (Int.abs_lt_one_iff.mp (by exact_mod_cast hlt)))

private lemma center_eq {a : ℝ} {i j : ℕ} (hi : active a i) (hj : active a j)
    (he : bandIndex a i = bandIndex a j) : center a i = center a j := by
  wlog h : i ≤ j generalizing i j
  · exact (this hj hi he.symm (by omega)).symm
  have ht := (center_band a j).2
  rw [← he] at ht
  have hv := ht.le.trans (Nat.mul_le_mul_left 2 (center_band a i).1)
  apply major_unique hi.1 (Nat.pow_le_pow_right (by decide) h) (center_major hi) (center_major hj)
  refine (Nat.pow_le_pow_left hv 2).trans ?_
  rw [mul_pow]
  exact Nat.mul_le_mul_left 4 (major_small hi.1 (center_major hi)).1

private def errorBin (t : ℝ) : ℤ :=
  if h : 0 < t then (exists_mem_Ico_zpow h (by norm_num : (1 : ℝ) < 2)).choose else 0

private lemma errorBin_spec {t : ℝ} (h : 0 < t) :
    t ∈ Set.Ico ((2 : ℝ) ^ errorBin t) (2 * 2 ^ errorBin t) := by
  rw [errorBin, dite_eq_left h]
  have he := (exists_mem_Ico_zpow h (by norm_num : (1 : ℝ) < 2)).choose_spec
  rwa [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one, mul_comm _ (2 : ℝ)] at he

private lemma errorBin_neg {t : ℝ} (h : 0 < t) : errorBin t < 0 ↔ t < 1 := by
  obtain ⟨h₁, h₂⟩ := errorBin_spec h
  constructor
  · intro he
    apply h₂.trans_le
    rw [mul_comm, ← zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]
    exact zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
  · intro ht
    by_contra! hge
    exact ht.not_ge ((one_le_zpow₀ (by norm_num) hge).trans h₁)

private def err (a : ℝ) (j : ℕ) := scaled a (center a j) j

private def tag (a : ℝ) (j : ℕ) := (bandIndex a j, errorBin (err a j))

private lemma tag_injective {a : ℝ} {i j : ℕ} (hi : active a i) (hj : active a j)
    (hpi : 0 < err a i) (hpj : 0 < err a j) (he : tag a i = tag a j) : i = j := by
  wlog h : i ≤ j generalizing i j
  · exact (this hj hi hpj hpi he.symm (by omega)).symm
  by_contra hne
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj he
  have hv : 4 * err a i ≤ err a j := by
    unfold err
    rw [center_eq hi hj h₁]
    refine le_trans (le_of_eq ?_) (scaled_mono a (center a j) (show i + 1 ≤ j by omega))
    unfold scaled; rw [pow_succ]; push_cast; ring
  have hl := (errorBin_spec hpi).1
  rw [h₂] at hl
  linarith [(errorBin_spec hpj).2]

private def pureScales (a : ℝ) (J i : ℕ) : Finset ℕ :=
  (range J).filter fun j => active a j ∧ err a j < 1 ∧ bandIndex a j = i

private lemma pure_interval {a : ℝ} {J i : ℕ} (h : (pureScales a J i).Nonempty) :
    ∃ (r : ℚ) (l u : ℕ), InBand (2 ^ i) r ∧ (2 ^ i : ℕ) ^ 100 ≤ 2 ^ l ∧ l ≤ u ∧
      pureScales a J i = Ico l u ∧ ∀ j ∈ pureScales a J i, center a j = r := by
  let S := pureScales a J i
  let l := S.min' h
  let m := S.max' h
  have hl : l ∈ S := min'_mem _ _
  have hm : m ∈ S := max'_mem _ _
  obtain ⟨_, hl₁, _, hl₃⟩ := mem_filter.mp hl
  obtain ⟨hm₀, hm₁, hm₂, hm₃⟩ := mem_filter.mp hm
  let r := center a l
  have he (j : ℕ) (hj : j ∈ S) : center a j = r := by
    obtain ⟨_, hj₁, _, hj₃⟩ := mem_filter.mp hj
    exact center_eq hj₁ hl₁ (hj₃.trans hl₃.symm)
  have hr : InBand (2 ^ i) r := by rw [← hl₃]; exact center_band a l
  have hd : r.den ^ 100 ≤ 2 ^ l := (center_major hl₁).1
  refine ⟨r, l, m + 1, hr, (Nat.pow_le_pow_left hr.1 100).trans hd,
    (le_max' _ _ hl).trans (Nat.le_succ m), ?_, he⟩
  ext j
  constructor
  · intro hj
    exact mem_Ico.mpr ⟨min'_le _ _ hj, Nat.lt_succ_of_le (le_max' _ _ hj)⟩
  · intro hj
    obtain ⟨hjl, hjm⟩ := mem_Ico.mp hj
    have hjm' : j ≤ m := Nat.le_of_lt_succ hjm
    have hv : 2 ^ l ≤ (2 : ℕ) ^ j := Nat.pow_le_pow_right (by decide) hjl
    have hn := hl₁.1.trans hv
    have hβ : scaled a r j < 1 := by
      refine (scaled_mono a r hjm').trans_lt ?_
      unfold err at hm₂
      rwa [he m hm] at hm₂
    have hrj : IsMajor a (2 ^ j) r := by
      refine ⟨hd.trans hv, (pow_le_one₀ (by unfold scaled; positivity) hβ.le).trans ?_⟩
      exact_mod_cast (show 1 ≤ (2 : ℕ) ^ j by omega)
    have hj₁ : active a j := ⟨hn, r, hrj⟩
    have hj₂ : center a j = r := by
      apply major_unique hn le_rfl (center_major hj₁) hrj
      have ht := (major_small hn hrj).1
      omega
    refine mem_filter.mpr ⟨mem_range.mpr (hjm'.trans_lt (mem_range.mp hm₀)), hj₁, ?_, ?_⟩
    · rw [err, hj₂]; exact hβ
    · rw [bandIndex, hj₂]; exact hl₃

private def remaining (a : ℝ) (J : ℕ) (p : ℕ × ℤ) : Finset ℕ :=
  (range J).filter fun j => active a j ∧ 0 < err a j ∧ tag a j = p

private lemma remaining_single {a : ℝ} {J : ℕ} {p : ℕ × ℤ} (h : (remaining a J p).Nonempty) :
    ∃ j : ℕ, remaining a J p = {j} ∧ InBand (2 ^ p.1) (center a j) ∧
      IsMajor a (2 ^ j) (center a j) ∧ err a j ∈ Set.Ico ((2 : ℝ) ^ p.2) (2 * 2 ^ p.2) := by
  obtain ⟨j, hj⟩ := h
  obtain ⟨_, ha, he, ht⟩ := mem_filter.mp hj
  refine ⟨j, ?_, ?_, center_major ha, ?_⟩
  · ext k
    rw [mem_singleton]
    constructor
    · intro hk
      obtain ⟨_, ha', he', ht'⟩ := mem_filter.mp hk
      exact tag_injective ha' ha he' he (ht'.trans ht.symm)
    · rintro rfl; exact hj
  · rw [← ht]; exact center_band _ _
  · rw [← ht]; exact errorBin_spec he

private def primary (f : ℤ →₀ ℂ) (a : ℤ → ℝ) (J i : ℕ) (x : ℤ) : ℂ :=
  ∑ j ∈ pureScales (a x) J i, annulus f x (2 ^ j) (center (a x) j)

private def residual (f : ℤ →₀ ℂ) (a : ℤ → ℝ) (J : ℕ) (p : ℕ × ℤ) (x : ℤ) : ℂ :=
  ∑ j ∈ remaining (a x) J p, (annulus f x (2 ^ j) (a x) -
    if p.2 < 0 then annulus f x (2 ^ j) (center (a x) j) else 0)

private def other (f : ℤ →₀ ℂ) (a : ℤ → ℝ) (j : ℕ) (x : ℤ) : ℂ :=
  if active (a x) j then 0 else annulus f x (2 ^ j) (a x)

private lemma split_annuli (f : ℤ →₀ ℂ) (a : ℤ → ℝ) (J : ℕ) (x : ℤ)
    (I : Finset ℕ) (P : Finset (ℕ × ℤ)) (hi : ∀ j ∈ range J, bandIndex (a x) j ∈ I)
    (hp : ∀ j ∈ range J, tag (a x) j ∈ P) :
    ∑ j ∈ range J, annulus f x (2 ^ j) (a x) =
      (∑ j ∈ range J, other f a j x) + (∑ i ∈ I, primary f a J i x) +
        ∑ p ∈ P, residual f a J p x := by
  unfold primary pureScales residual remaining
  simp_rw [sum_filter]
  rw [sum_comm (s := I), sum_comm (s := P), ← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro j hj
  rw [sum_eq_single_of_mem (bandIndex (a x) j) (hi _ hj) (by
    intro i _ hn; exact ite_eq_right fun h => hn h.2.2.symm),
    sum_eq_single_of_mem (tag (a x) j) (hp _ hj) (by
      intro p _ hn; exact ite_eq_right fun h => hn h.2.2.symm)]
  by_cases h : active (a x) j
  · by_cases ht : 0 < err (a x) j
    · simp only [h, other, tag, ht, true_and, and_true, ite_true, zero_add, errorBin_neg ht]
      split <;> ring
    · have hz : err (a x) j = 0 := le_antisymm (le_of_not_gt ht) (by unfold err scaled; positivity)
      have hlt : err (a x) j < 1 := by rw [hz]; norm_num
      have he : a x = center (a x) j := by
        unfold err scaled at hz
        exact sub_eq_zero.mp (abs_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right (by positivity)))
      simp only [h, other, ht, hlt, true_and, and_true, ite_true, ite_false,
        zero_add, add_zero]
      exact congrArg (annulus f x (2 ^ j)) he
  · simp [other, h]

private lemma restrict_window (X : Finset ℤ) (p : ℤ → Prop) [DecidablePred p]
    (f g : ℤ → ℂ) (he : ∀ x ∈ X, p x → f x = g x) (hz : ∀ x ∈ X, ¬p x → f x = 0) :
    windowNorm X f = windowNorm (X.filter p) g := by
  unfold windowNorm
  apply congrArg Real.sqrt
  rw [sum_filter]
  refine sum_congr rfl fun x hx => ?_
  split
  · rename_i h; rw [he x hx h]
  · rename_i h; rw [hz x hx h, norm_zero, zero_pow (by decide : 2 ≠ 0)]

private lemma sum_blocks {ι : Type*} (X : Finset ℤ) (I : Finset ι) (F : ι → ℤ → ℂ)
    (c : ι → ℝ) (hc : Summable c) (A : ℝ) (ha : 0 ≤ A)
    (h : ∀ i, windowNorm X (F i) ≤ c i * A) :
    windowNorm X (fun x => ∑ i ∈ I, F i x) ≤ (∑' i, |c i|) * A := by
  refine (windowNorm_sum X I F).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hc.abs.sum_le_tsum I fun i _ => abs_nonneg _) ha)
  rw [sum_mul]
  exact sum_le_sum fun i _ => (h i).trans (mul_le_mul_of_nonneg_right (le_abs_self _) ha)

private lemma uniform_annuli (hs : RationalBound) :
    ∃ C : ℝ, ∀ (X : Finset ℤ) (a : ℤ → ℝ) (f : ℤ →₀ ℂ) (J : ℕ),
      windowNorm X (fun x => ∑ j ∈ range J, annulus f x (2 ^ j) (a x)) ≤
        C * windowNorm f.support f := by
  obtain ⟨b, hb, hminor⟩ := minor_bound
  obtain ⟨c, hc, hpure⟩ := hs
  obtain ⟨d, hd, hpert⟩ := perturbation_bound
  refine ⟨(∑' j, |b j|) + (∑' i, |c i|) + ∑' p, |d p|, ?_⟩
  intro X a f J
  let I := X.biUnion fun x => (range J).image (bandIndex (a x))
  let P := X.biUnion fun x => (range J).image (tag (a x))
  let A := windowNorm f.support f
  have ha : 0 ≤ A := Real.sqrt_nonneg _
  have hm (j : ℕ) : windowNorm X (other f a j) ≤ b j * A := by
    rw [restrict_window X (fun x => ¬active (a x) j) (other f a j)
      (fun x => annulus f x (2 ^ j) (a x)) (fun x _ h => by simp [other, h])
      (fun x _ h => by simp [other, not_not.mp h])]
    exact hminor j _ a f fun x hx => (mem_filter.mp hx).2
  have hq (i : ℕ) : windowNorm X (primary f a J i) ≤ c i * A := by
    let p (x : ℤ) := (pureScales (a x) J i).Nonempty
    have he (x : ℤ) (hx : p x) := pure_interval hx
    choose! r l u hr hl hu hS hcenter using he
    rw [restrict_window X p (primary f a J i)
      (fun x => ∑ j ∈ Ico (l x) (u x), annulus f x (2 ^ j) (r x)) (by
        intro x _ hx
        unfold primary
        rw [← hS x hx]
        exact sum_congr rfl fun j hj => by rw [hcenter x hx j hj]) (by
        intro x _ hx
        rw [primary, not_nonempty_iff_eq_empty.mp hx, sum_empty])]
    exact hpure i _ r l u f (fun x hx => hr x (mem_filter.mp hx).2)
      (fun x hx => ⟨hl x (mem_filter.mp hx).2, hu x (mem_filter.mp hx).2⟩)
  have hβ (p : ℕ × ℤ) : windowNorm X (residual f a J p) ≤ d p * A := by
    let q (x : ℤ) := (remaining (a x) J p).Nonempty
    have he (x : ℤ) (hx : q x) := remaining_single hx
    choose! j hj hr hm he' using he
    let r (x : ℤ) := center (a x) (j x)
    let R (x : ℤ) := (2 : ℕ) ^ j x
    rw [restrict_window X q (residual f a J p)
      (fun x => annulus f x (R x) (a x) - if p.2 < 0 then annulus f x (R x) (r x) else 0)
      (by intro x _ hx; rw [residual, hj x hx, sum_singleton])
      (by intro x _ hx; rw [residual, not_nonempty_iff_eq_empty.mp hx, sum_empty])]
    exact hpert p.1 p.2 _ a r R f fun x hx =>
      ⟨hr x (mem_filter.mp hx).2, hm x (mem_filter.mp hx).2, he' x (mem_filter.mp hx).2⟩
  let B (x : ℤ) := ∑ j ∈ range J, other f a j x
  let C (x : ℤ) := ∑ i ∈ I, primary f a J i x
  let D (x : ℤ) := ∑ p ∈ P, residual f a J p x
  have he (x : ℤ) (hx : x ∈ X) : ∑ j ∈ range J, annulus f x (2 ^ j) (a x) =
      B x + C x + D x := split_annuli f a J x I P
    (fun j hj => mem_biUnion.mpr ⟨x, hx, mem_image_of_mem _ hj⟩)
    (fun j hj => mem_biUnion.mpr ⟨x, hx, mem_image_of_mem _ hj⟩)
  rw [windowNorm_congr X he, add_mul, add_mul]
  exact (windowNorm_add X (fun x => B x + C x) D).trans (add_le_add
    ((windowNorm_add X B C).trans (add_le_add (sum_blocks X (range J) _ b hb A ha hm)
      (sum_blocks X I _ c hc A ha hq))) (sum_blocks X P _ d hd A ha hβ))

private lemma cutoff_kernel (t : ℝ) (k : ℤ) (J : ℕ) (hk : k ≠ 0) (hJ : k.natAbs < 2 ^ J) :
    ∑ j ∈ range J, kernel (2 ^ j) (t / (2 * Real.pi)) k =
      Complex.exp (Complex.I * t * (k : ℂ) ^ 2) / k := by
  let m := Nat.log 2 k.natAbs
  have h₁ : 2 ^ m ≤ k.natAbs := Nat.pow_log_le_self _ (Int.natAbs_pos.mpr hk).ne'
  have h₂ : k.natAbs < 2 * 2 ^ m := by
    rw [← pow_succ']; exact Nat.lt_pow_succ_log_self (by decide) _
  have hm : m ∈ range J := by
    rw [mem_range]
    by_contra! h
    exact hJ.not_ge ((Nat.pow_le_pow_right (by decide) h).trans h₁)
  rw [sum_eq_single_of_mem m hm (by
    intro i _ hi
    unfold kernel
    apply ite_eq_right
    rintro ⟨hl, hu⟩
    apply hi
    rw [← pow_succ'] at hu
    exact (Nat.log_eq_of_pow_le_of_lt_pow hl hu).symm), kernel, ite_eq_left ⟨h₁, h₂⟩]
  have he : 2 * Real.pi * (t / (2 * Real.pi) * (k : ℝ) ^ 2) = t * k ^ 2 := by
    field_simp
  change Complex.exp (↑(2 * Real.pi * (t / (2 * Real.pi) * (k : ℝ) ^ 2) : ℝ) * Complex.I) / k = _
  rw [he, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_intCast]
  ring_nf

private lemma cutoff (X : Finset ℤ) (t : ℤ → ℝ) (f : ℤ →₀ ℂ) :
    ∃ J : ℕ, ∀ x ∈ X, quadraticModulatedHilbert f x (t x) =
      ∑ j ∈ range J, annulus f x (2 ^ j) (t x / (2 * Real.pi)) := by
  let J := X.sup Int.natAbs + f.support.sup Int.natAbs
  refine ⟨J, ?_⟩
  intro x hx
  unfold quadraticModulatedHilbert annulus
  rw [sum_comm, sum_filter]
  apply sum_congr rfl
  intro y hy
  rw [← mul_sum]
  by_cases he : y = x
  · subst y
    simp [kernel, show ∀ j : ℕ, ¬ (2 : ℕ) ^ j ≤ 0 by intro j; exact not_le.mpr (by positivity)]
  · have hk : x - y ≠ 0 := sub_ne_zero.mpr (Ne.symm he)
    have hJ : (x - y).natAbs < 2 ^ J := (Int.natAbs_sub_le x y).trans_lt
      ((Nat.add_le_add (le_sup (f := Int.natAbs) hx) (le_sup (f := Int.natAbs) hy)).trans_lt
        Nat.lt_two_pow_self)
    rw [ite_eq_left he, cutoff_kernel (t x) (x - y) J hk hJ, mul_div_assoc]

end

/--
Resolved true: Krause and Roos proved `ℓ²(ℤⁿ)` bounds for `sup_λ |∑_{y ≠ 0} f(x - y) e(λ|y|^{2d})
K(y)|`; the case `n = d = 1`, `K(y) = 1/y` (`Ω = sign`, mean zero on `S⁰`) is this question, which
they credit to Lillian Pierce at the 2015 AIM workshop. Source: AIM workshop Carleson theorems and
multilinear operators (2015), open problems compiled by S. Guo,
https://aimath.org/pastworkshops/multilinopsproblems.pdf, Question 8 (T. Anderson, L. Pierce);
resolution: B. Krause and J. Roos, Discrete analogues of maximally modulated singular integrals of
Stein-Wainger type, J. Eur. Math. Soc. 24 (2022), 3183-3213, arXiv:1907.00405, Theorem 1.1:
sup_{λ∈R} |Σ_{y∈Z^n∖{0}} f(x - y) e(λ|y|^{2d}) K(y)| is bounded on ℓ^2(Z^n) for a homogeneous
Calderón-Zygmund kernel K(x) = Ω(x)/|x|^n (Ω smooth, degree 0, mean zero on the sphere); n = d = 1,
K(y) = 1/y is the case Lillian Pierce asked at the 2015 AIM workshop,
https://doi.org/10.4171/jems/1160.
-/
public theorem discreteQuadraticCarleson_holds : discreteQuadraticCarleson := by
  obtain ⟨C, hC⟩ := uniform_annuli rational_bound
  refine ⟨C ^ 2, fun f t N => ?_⟩
  let X := Finset.Icc (-(N : ℤ)) (N : ℤ)
  obtain ⟨J, hJ⟩ := cutoff X t f
  have h := pow_le_pow_left₀ (Real.sqrt_nonneg _)
    (hC X (fun x => t x / (2 * Real.pi)) f J) 2
  unfold windowNorm at h
  rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at h
  exact le_trans (le_of_eq (Finset.sum_congr rfl fun x hx => by rw [hJ x hx])) h

end MathlibExt.Analysis.DiscreteQuadraticCarlesonAIMAnalysisProblem67Wanted
