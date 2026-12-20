/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.NLagrangeSpectrumDivisibility
public import Mathlib.Algebra.ContinuedFractions.Computation.Basic
public import Mathlib.Data.EReal.Basic
public import Mathlib.NumberTheory.Divisors
public import Mathlib.NumberTheory.DiophantineApproximation.Basic
public import Mathlib.Order.LiminfLimsup
public import MathlibExt.NumberTheory.ContinuedFractions.CommonPrefix
import Mathlib.Data.Int.ModEq
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Tactic.LinearCombination

/-!
# Attainment in the Markoff spectrum

`nLagrangeSpectrum_subset_nMarkoffSpectrum_attained` realizes each finite Lagrange
value by a pair of irrational roots of a limiting product of linear forms.
-/

namespace MetaMathlibExt

@[expose] public section

open Filter Topology

section Helpers

private noncomputable def score (n : ℕ) (x : ℝ) (q : ℚ) : ℝ :=
  (q.den.gcd n : ℝ) / ((q.den : ℝ) ^ 2 * |(q : ℝ) - x|)

private abbrev nearRat (x : ℝ) := comap ((↑) : ℚ → ℝ) (𝓝[≠] x)

private lemma good_frequently (n : ℕ) {x : ℝ} (hx : Irrational x) :
    ∃ᶠ q in nearRat x, 1 ≤ score n x q := by
  rw [nearRat, frequently_comap, frequently_iff]
  intro _ h
  obtain ⟨ε, hε, he⟩ := Metric.mem_nhdsWithin_iff.mp h
  obtain ⟨r, hr, hr'⟩ := exists_rat_btwn (show x < x + ε by linarith)
  obtain ⟨q, hq, hl⟩ := Real.exists_rat_abs_sub_lt_and_lt_of_irrational hx r
  rw [abs_of_neg (sub_neg.mpr hr)] at hl
  have hm : (q : ℝ) ∈ Metric.ball x ε ∩ {x}ᶜ := by
    refine ⟨?_, (hx.ne_rat q).symm⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_sub_comm]
    linarith
  refine ⟨_, he hm, ?_⟩
  refine ⟨q, rfl, ?_⟩
  have hd : 0 < (q.den : ℝ) := by exact_mod_cast q.pos
  have ha := abs_pos.mpr (sub_ne_zero.mpr (hx.ne_rat q).symm)
  have hg : (1 : ℝ) ≤ q.den.gcd n := by exact_mod_cast Nat.gcd_pos_of_pos_left n q.pos
  rw [score, le_div_iff₀ (by positivity), one_mul, abs_sub_comm]
  exact (mul_comm _ _).trans_le (((lt_div_iff₀ (by positivity)).mp hq).le.trans hg)

-- Cancelling a common factor k costs at most k in the gcd and saves k² below.
private lemma reduce_bound {x c : ℝ} (hx : Irrational x) (n : ℕ) (s t : ℤ) (ht : t ≠ 0)
    (h : score n x (Rat.divInt s t) < c) :
    (Int.gcd t n : ℝ) ≤ c * |(t : ℝ) * (s - t * x)| := by
  let q := Rat.divInt s t
  have hd : q.den ∣ t.natAbs := by
    simpa using Int.natAbs_dvd_natAbs.mpr (Rat.den_dvd s t)
  obtain ⟨k, hk⟩ := hd
  have hk0 : 0 < k := Nat.pos_of_ne_zero fun e => ht (by simp [e] at hk; omega)
  have hg : (Int.gcd t n : ℝ) ≤ (q.den.gcd n : ℝ) * k := by
    have hdvd : Int.gcd t n ∣ q.den.gcd n * k := by
      rw [Int.gcd_eq_natAbs, Int.natAbs_natCast, hk, ← Nat.gcd_mul_right]
      exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
        ((Nat.gcd_dvd_right _ _).trans (dvd_mul_right _ _))
    exact_mod_cast Nat.le_of_dvd (Nat.mul_pos (Nat.gcd_pos_of_pos_left n q.pos) hk0) hdvd
  have ht' : (t : ℝ) ≠ 0 := by exact_mod_cast ht
  have he : |(t : ℝ) * (s - t * x)| =
      ((q.den : ℝ) ^ 2 * |(q : ℝ) - x|) * k ^ 2 := by
    rw [show (s : ℝ) - t * x = t * ((q : ℝ) - x) by
      rw [show (q : ℝ) = s / (t : ℝ) from Rat.cast_divInt _ _, mul_sub,
        mul_div_cancel₀ _ ht'], abs_mul, abs_mul, ← Int.cast_abs, ← Nat.cast_natAbs, hk]
    push_cast
    ring
  have hp : 0 < (q.den : ℝ) := by exact_mod_cast q.pos
  have ha := abs_pos.mpr (sub_ne_zero.mpr (hx.ne_rat q).symm)
  have hc := (div_lt_iff₀ (show 0 < (q.den : ℝ) ^ 2 * |(q : ℝ) - x| by positivity)).mp h
  rw [he, ← mul_assoc]
  exact hg.trans (mul_le_mul hc.le (by exact_mod_cast Nat.le_self_pow (by decide) k)
    (by positivity) ((Nat.cast_nonneg _).trans hc.le))

private lemma small_error_bound {x a : ℝ} {n : ℕ} (hx : Irrational x)
    (ha : nLagrangeApproximability n x = a) {c : ℝ} (hc : a < c) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ s t : ℤ, (s, t) ≠ 0 → |(s : ℝ) - t * x| < ε →
      (Int.gcd t n : ℝ) ≤ c * |(t : ℝ) * (s - t * x)| := by
  have h : ∀ᶠ q in nearRat x, (score n x q : EReal) < c :=
    eventually_lt_of_limsup_lt (ha.trans_lt (EReal.coe_lt_coe_iff.mpr hc))
  rw [nearRat, eventually_comap] at h
  obtain ⟨ε, hε, he⟩ := Metric.mem_nhdsWithin_iff.mp h
  refine ⟨min ε 1, by positivity, fun s t hst hs => ?_⟩
  have hone (u : ℤ) (hu : u ≠ 0) : (1 : ℝ) ≤ |(u : ℝ)| := by
    rw [← Int.cast_abs, ← Nat.cast_natAbs]
    exact_mod_cast Int.natAbs_pos.mpr hu
  have ht : t ≠ 0 := by
    rintro rfl
    have hne : s ≠ 0 := fun e => hst (by simp [e])
    simpa using (not_lt.mpr (hone s hne)) (by simpa using (lt_min_iff.mp hs).2)
  apply reduce_bound hx n s t ht
  apply EReal.coe_lt_coe_iff.mp
  apply he _ _ rfl
  refine ⟨?_, (hx.ne_rat _).symm⟩
  rw [Metric.mem_ball, Real.dist_eq, Rat.cast_divInt, div_sub' (by exact_mod_cast ht :
    (t : ℝ) ≠ 0), abs_div]
  exact (div_le_self (abs_nonneg _) (hone t ht)).trans_lt (lt_min_iff.mp hs).1

private lemma complete_basis (q : ℚ) :
    ∃ r b : ℤ, q.num * b - q.den * r = 1 ∧ 0 ≤ b ∧ b < q.den := by
  let u := Int.gcdA q.num q.den
  let v := Int.gcdB q.num q.den
  have h : q.num * u + q.den * v = 1 := by
    rw [← Int.gcd_eq_gcd_ab, Int.gcd_eq_natAbs, Int.natAbs_natCast, q.reduced.gcd_eq_one]
    rfl
  have hd : 0 < (q.den : ℤ) := by exact_mod_cast q.pos
  refine ⟨-v - q.num * (u / q.den), u % q.den, ?_, Int.emod_nonneg _ hd.ne',
    Int.emod_lt_of_pos _ hd⟩
  rw [Int.emod_def]
  linear_combination h

private lemma residue_constant (U : Ultrafilter ℕ) {n : ℕ} (hn : 1 ≤ n) (f : ℕ → ℤ) :
    ∃ z : ℤ, ∀ᶠ i in (U : Filter ℕ), f i % n = z := by
  let g := fun i => f i % (n : ℤ)
  have hn' : 0 < (n : ℤ) := by omega
  have hm : Set.Ico 0 (n : ℤ) ∈ U.map g :=
    show ∀ᶠ i in (U : Filter ℕ), g i ∈ Set.Ico 0 (n : ℤ) from
      .of_forall fun i => ⟨Int.emod_nonneg _ hn'.ne', Int.emod_lt_of_pos _ hn'⟩
  obtain ⟨z, -, hz⟩ := Ultrafilter.eq_pure_of_finite_mem (Set.finite_Ico _ _) hm
  exact ⟨z, show {z} ∈ U.map g by rw [hz]; simp⟩

private lemma compact_limit (U : Ultrafilter ℕ) (f : ℕ → ℝ) (a b : ℝ)
    (h : ∀ᶠ i in (U : Filter ℕ), f i ∈ Set.Icc a b) :
    ∃ x, Tendsto f (U : Filter ℕ) (𝓝 x) := by
  obtain ⟨x, -, hx⟩ := isCompact_Icc.ultrafilter_le_nhds' (U.map f)
    (show Set.Icc a b ∈ U.map f from h)
  exact ⟨x, hx⟩

private noncomputable def err (x : ℝ) (q : ℚ) : ℝ :=
  (q.den : ℝ) ^ 2 * ((q : ℝ) - x)

private lemma score_mul_err {x : ℝ} (hx : Irrational x) (n : ℕ) (q : ℚ) :
    score n x q * |err x q| = q.den.gcd n := by
  have hd : 0 < (q.den : ℝ) := by exact_mod_cast q.pos
  have ha := abs_pos.mpr (sub_ne_zero.mpr (hx.ne_rat q).symm)
  rw [score, err, abs_mul, abs_of_nonneg (sq_nonneg (q.den : ℝ)), div_mul_cancel₀ _ (by positivity)]

private lemma err_limit {x a : ℝ} {n : ℕ} (hn : 1 ≤ n) (hx : Irrational x)
    (ha : nLagrangeApproximability n x = a) :
    ∃ (U : Ultrafilter ℕ) (q : ℕ → ℚ) (A : ℝ),
      Tendsto (fun i => score n x (q i)) (U : Filter ℕ) (𝓝 a) ∧
      Tendsto (fun i => err x (q i)) (U : Filter ℕ) (𝓝 A) ∧
      Tendsto (fun i => ((q i).den : ℝ)⁻¹) (U : Filter ℕ) (𝓝 0) := by
  have hf := good_frequently n hx
  have : NeBot (nearRat x) := ⟨fun h => by simp [h] at hf⟩
  let f := fun q => (score n x q : EReal)
  change limsup f (nearRat x) = (a : EReal) at ha
  have ha1 : (1 : ℝ) ≤ a := by
    apply EReal.coe_le_coe_iff.mp
    rw [← ha]
    exact le_limsup_of_frequently_le (hf.mono fun _ h => EReal.coe_le_coe_iff.mpr h)
  obtain ⟨q, hq, hnear⟩ := exists_seq_tendsto_limsup (u := f) (f := nearRat x)
  rw [ha] at hq
  let U := Ultrafilter.of (atTop : Filter ℕ)
  let L := (U : Filter ℕ)
  have hu : L ≤ atTop := Ultrafilter.of_le _
  have hs : Tendsto (fun i => score n x (q i)) L (𝓝 a) :=
    EReal.tendsto_coe.mp (hq.mono_left hu)
  have he : ∀ᶠ i in L, err x (q i) ∈ Set.Icc (-(2 * n : ℝ)) (2 * n) := by
    filter_upwards [hs.eventually (lt_mem_nhds (show (1 / 2 : ℝ) < a by linarith))] with i hi
    change 1 / 2 < score n x (q i) at hi
    have hg : ((q i).den.gcd n : ℝ) ≤ n := by
      exact_mod_cast Nat.le_of_dvd hn (Nat.gcd_dvd_right _ _)
    apply abs_le.mp
    nlinarith [score_mul_err hx n (q i), abs_nonneg (err x (q i))]
  obtain ⟨A, hA⟩ := compact_limit U _ _ _ he
  have hg : 1 ≤ a * |A| := by
    apply ge_of_tendsto (hs.mul hA.abs)
    exact .of_forall fun i => by
      rw [score_mul_err hx]
      exact_mod_cast Nat.gcd_pos_of_pos_left n (q i).pos
  have hA0 : A ≠ 0 := fun h => by norm_num [h] at hg
  have hcasts : Tendsto (fun i => (q i : ℝ)) L (𝓝 x) :=
    (tendsto_comap.comp (hnear.mono_left hu)).mono_right nhdsWithin_le_nhds
  refine ⟨U, q, A, hs, hA, ?_⟩
  have hlim := ((hcasts.sub_const x).div hA hA0).sqrt
  rw [sub_self, zero_div, Real.sqrt_zero] at hlim
  refine hlim.congr (fun i => ?_)
  have hd : 0 < ((q i).den : ℝ) := by exact_mod_cast (q i).pos
  have hne := sub_ne_zero.mpr (hx.ne_rat (q i)).symm
  simp only [err, Pi.div_apply]
  rw [show ((q i : ℝ) - x) / ((q i).den ^ 2 * ((q i : ℝ) - x)) =
    (((q i).den : ℝ)⁻¹) ^ 2 by field_simp, Real.sqrt_sq (by positivity)]

-- In the basis (p,d), (r,b), the two normalized factors are B and A B - t.
private lemma basis_identity (x : ℝ) (q : ℚ) (r b s t : ℤ)
    (h : q.num * b - q.den * r = 1) :
    let B := (s : ℝ) + b / (q.den : ℝ) * t
    let P := q.num * s + r * t
    let D := (q.den : ℤ) * s + b * t
    (P : ℝ) - D * x = (err x q * B - t) * (q.den : ℝ)⁻¹ ∧
    (D : ℝ) * (P - D * x) = B * (err x q * B - t) := by
  have hd : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.pos.ne'
  have hr : (q.num : ℝ) * b - q.den * r = 1 := by exact_mod_cast h
  dsimp only
  have e : (↑(q.num * s + r * t) : ℝ) - ↑((q.den : ℤ) * s + b * t) * x =
      (err x q * (s + b / (q.den : ℝ) * t) - t) * (q.den : ℝ)⁻¹ := by
    rw [err, Rat.cast_def]
    push_cast
    field_simp
    linear_combination -(t : ℝ) * hr
  refine ⟨e, ?_⟩
  rw [e]
  push_cast
  field_simp

private lemma basis_nonzero {p d r b s t : ℤ} (h : p * b - d * r = 1)
    (hne : (s, t) ≠ 0) : (p * s + r * t, d * s + b * t) ≠ 0 := by
  intro he
  have h1 : p * s + r * t = 0 := congrArg Prod.fst he
  have h2 : d * s + b * t = 0 := congrArg Prod.snd he
  apply hne
  apply Prod.ext
  · change s = 0
    linear_combination b * h1 - r * h2 - s * h
  · change t = 0
    linear_combination p * h2 - d * h1 - t * h

private lemma limit_bound {x a : ℝ} {n : ℕ} (hx : Irrational x)
    (ha : nLagrangeApproximability n x = a)
    (L : Filter ℕ) [L.NeBot] (q : ℕ → ℚ) (r b : ℕ → ℤ)
    (hb : ∀ i, (q i).num * b i - (q i).den * r i = 1)
    {A v : ℝ} (hA : Tendsto (fun i => err x (q i)) L (𝓝 A))
    (hv : Tendsto (fun i => (b i : ℝ) / (q i).den) L (𝓝 v))
    (hi : Tendsto (fun i => ((q i).den : ℝ)⁻¹) L (𝓝 0))
    (s t D : ℤ) (hne : (s, t) ≠ 0)
    (hD : ∀ᶠ i in L, ((q i).den : ℤ) * s + b i * t ≡ D [ZMOD n]) :
    (Int.gcd D n : ℝ) ≤ a * |(s + v * t) * (A * (s + v * t) - t)| := by
  suffices h : ∀ c : ℝ, a < c →
      (Int.gcd D n : ℝ) ≤ c * |(s + v * t) * (A * (s + v * t) - t)| by
    exact ge_of_tendsto (tendsto_nhdsWithin_of_tendsto_nhds
      (tendsto_id.mul_const |(s + v * t) * (A * (s + v * t) - t)|) (s := Set.Ioi a))
      (eventually_mem_nhdsWithin.mono fun _ hc => h _ hc)
  intro c hc
  obtain ⟨ε, hε, he⟩ := small_error_bound hx ha hc
  have hB := (hv.mul_const (t : ℝ)).const_add (s : ℝ)
  have hC := (hA.mul hB).sub_const (t : ℝ)
  have herr := (hC.mul hi).abs
  rw [mul_zero, abs_zero] at herr
  apply ge_of_tendsto ((hB.mul hC).abs.const_mul c)
  filter_upwards [hD, herr.eventually (gt_mem_nhds hε)] with i hd hsmall
  obtain ⟨e₁, e₂⟩ := basis_identity x (q i) (r i) (b i) s t (hb i)
  have h := he _ _ (basis_nonzero (hb i) hne) (by rw [e₁]; exact hsmall)
  rw [e₂, ← Int.gcd_emod, show (((q i).den : ℤ) * s + b i * t) % n = D % n from hd,
    Int.gcd_emod] at h
  exact h

-- Freeze the bottom row modulo n so every integer combination retains its gcd weight.
private lemma limiting_basis {x a : ℝ} {n : ℕ} (hn : 1 ≤ n) (hx : Irrational x)
    (ha : nLagrangeApproximability n x = a) :
    ∃ (p d r b : ℤ) (A v : ℝ), p * b - d * r = 1 ∧
      (Int.gcd d n : ℝ) = a * |A| ∧
      ∀ s t : ℤ, (s, t) ≠ 0 →
        (Int.gcd (d * s + b * t) n : ℝ) ≤
          a * |(s + v * t) * (A * (s + v * t) - t)| := by
  obtain ⟨U, q, A, hs, hA, hi⟩ := err_limit hn hx ha
  choose r b hb using fun i => complete_basis (q i)
  let L := (U : Filter ℕ)
  have hcomp : ∀ᶠ i in L, (b i : ℝ) / (q i).den ∈ Set.Icc (0 : ℝ) 1 := by
    refine .of_forall fun i => ?_
    have hd : 0 < ((q i).den : ℝ) := by exact_mod_cast (q i).pos
    exact ⟨div_nonneg (by exact_mod_cast (hb i).2.1) hd.le,
      (div_le_one hd).mpr (by exact_mod_cast (hb i).2.2.le)⟩
  obtain ⟨v, hv⟩ := compact_limit U _ _ _ hcomp
  obtain ⟨d₀, hd⟩ := residue_constant U hn (fun i => (q i).den)
  obtain ⟨b₀, hbr⟩ := residue_constant U hn b
  obtain ⟨j, hdj, hbj⟩ := (hd.and hbr).exists
  have hd' : ∀ᶠ i in L, ((q i).den : ℤ) ≡ (q j).den [ZMOD n] :=
    hd.mono fun _ h => h.trans hdj.symm
  refine ⟨(q j).num, (q j).den, r j, b j, A, v, (hb j).1, ?_, ?_⟩
  · apply tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds (hs.mul hA.abs)
    filter_upwards [hd'] with i h
    change (Int.gcd (q j).den n : ℝ) = score n x (q i) * |err x (q i)|
    rw [score_mul_err hx, ← Int.gcd_emod, ← show ((q i).den : ℤ) % n = (q j).den % (n : ℤ)
      from h, Int.gcd_emod, Int.gcd_eq_natAbs, Int.natAbs_natCast, Int.natAbs_natCast]
  · intro s t hne
    apply limit_bound hx ha L q r b (fun i => (hb i).1) hA hv hi s t _ hne
    filter_upwards [hd', hbr] with i h h'
    have he : b i ≡ b j [ZMOD n] := h'.trans hbj.symm
    exact (h.mul_right s).add (he.mul_right t)

private def Realized (n : ℕ) (a : ℝ) : Prop :=
  ∃ ξ ξ' : ℝ, Irrational ξ ∧ Irrational ξ' ∧ ξ ≠ ξ' ∧
    nMarkoffApproximability n ξ ξ' = a ∧
    ∃ s t : ℤ, (s, t) ≠ 0 ∧
      (((Int.gcd t n : ℝ) * |ξ - ξ'| /
        (|(s : ℝ) - t * ξ| * |(s : ℝ) - t * ξ'|) : ℝ) : EReal) = a

private lemma root_irrational {u v : ℝ}
    (h : ∀ s t : ℤ, (s, t) ≠ 0 → u * s + v * t ≠ 0) :
    Irrational (-v / u) := by
  have hu : u ≠ 0 := by simpa using h 1 0 (by simp)
  rintro ⟨q, hq⟩
  have hd : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.pos.ne'
  apply h q.num q.den (fun he => q.den_ne_zero (by simpa using congrArg Prod.snd he))
  rw [Rat.cast_def, div_eq_div_iff hd hu] at hq
  push_cast
  linear_combination hq

private lemma realize_forms {n : ℕ} (hn : 1 ≤ n) (a u v w z : ℝ)
    (det : u * z - v * w = -1)
    (bound : ∀ s t : ℤ, (s, t) ≠ 0 → (Int.gcd t n : ℝ) ≤
      a * |(u * s + v * t) * (w * s + z * t)|)
    (eq : ∃ s t : ℤ, (s, t) ≠ 0 ∧ (Int.gcd t n : ℝ) =
      a * |(u * s + v * t) * (w * s + z * t)|) :
    Realized n a := by
  have hne (s t : ℤ) (hst : (s, t) ≠ 0) :
      (u * s + v * t) * (w * s + z * t) ≠ 0 := by
    have hg : 0 < (Int.gcd t n : ℝ) := by
      rw [Int.gcd_eq_natAbs, Int.natAbs_natCast]
      exact_mod_cast Nat.gcd_pos_of_pos_right t.natAbs hn
    intro he
    have h := bound s t hst
    rw [he, abs_zero, mul_zero] at h
    exact hg.not_ge h
  have h0 := hne 1 0 (by simp)
  have huw : u * w ≠ 0 := by simpa using h0
  have hu := left_ne_zero_of_mul huw
  have hw := right_ne_zero_of_mul huw
  let X := -v / u
  let Y := -z / w
  have hxy : X - Y = -1 / (u * w) := by
    dsimp only [X, Y]
    field_simp
    linear_combination det
  have hscore (s t : ℤ) :
      (Int.gcd t n : ℝ) * |X - Y| / (|(s : ℝ) - t * X| * |(s : ℝ) - t * Y|) =
        (Int.gcd t n : ℝ) / |(u * s + v * t) * (w * s + z * t)| := by
    rw [hxy, ← abs_mul, show ((s : ℝ) - t * X) * (s - t * Y) =
      (u * s + v * t) * (w * s + z * t) / (u * w) by dsimp only [X, Y]; field_simp; ring,
      abs_div, abs_div, abs_neg, abs_one, mul_one_div,
      div_div_div_cancel_right₀ (abs_ne_zero.mpr huw)]
  obtain ⟨p, d, hpd, heq⟩ := eq
  have hatt : (Int.gcd d n : ℝ) * |X - Y| / (|(p : ℝ) - d * X| * |(p : ℝ) - d * Y|) = a := by
    rw [hscore, heq, mul_div_cancel_right₀ _ (abs_ne_zero.mpr (hne p d hpd))]
  refine ⟨X, Y, root_irrational (fun s t h => left_ne_zero_of_mul (hne s t h)),
    root_irrational (fun s t h => right_ne_zero_of_mul (hne s t h)),
    sub_ne_zero.mp (hxy.symm ▸ div_ne_zero (by norm_num) huw), ?_,
    p, d, hpd, congrArg Real.toEReal hatt⟩
  unfold nMarkoffApproximability
  apply le_antisymm
  · apply iSup_le
    rintro ⟨⟨s, t⟩, hst⟩
    apply EReal.coe_le_coe_iff.mpr
    rw [hscore]
    exact (div_le_iff₀ (abs_pos.mpr (hne s t hst))).mpr (bound s t hst)
  · apply le_iSup_of_le (⟨(p, d), hpd⟩ : {st : ℤ × ℤ // st ≠ 0})
    exact (congrArg Real.toEReal hatt).symm.le

-- Pull the limiting factors back through the inverse of the chosen integral basis.
private lemma realize_value {n : ℕ} (hn : 1 ≤ n) {a : ℝ} (ha : a ∈ nLagrangeSpectrum n) :
    Realized n a := by
  obtain ⟨x, hx, h⟩ := ha
  obtain ⟨p, d, r, b, A, v, det, he, hb⟩ := limiting_basis hn hx h
  have det' : (p : ℝ) * b - d * r = 1 := by exact_mod_cast det
  let u := (b : ℝ) - v * d
  let z := -(r : ℝ) + v * p
  apply realize_forms hn a u z (A * u + d) (A * z - p)
  · dsimp only [u, z]
    linear_combination -det'
  · intro s t hst
    have hdet : b * p - (-d) * (-r) = 1 := by linear_combination det
    have hnz := basis_nonzero hdet hst
    have H := hb _ _ hnz
    rw [show d * (b * s + -r * t) + b * (-d * s + p * t) = t by
      linear_combination t * det] at H
    push_cast at H
    dsimp only [u, z]
    convert H using 1
    ring_nf
  · have hp : (p, d) ≠ 0 := by
      rintro hh
      simp at hh
      simp [hh.1, hh.2] at det
    refine ⟨p, d, hp, ?_⟩
    have h1 : u * p + z * d = 1 := by
      dsimp only [u, z]
      linear_combination det'
    rw [h1, one_mul, show (A * u + d) * p + (A * z - p) * d = A by
      linear_combination A * h1]
    exact he

end Helpers

/-- **The $n$-Lagrange spectrum lies in the $n$-Markoff spectrum, with attained suprema.** Let
$n \ge 1$, let $L_n$ and $M_n$ be the $n$-Lagrange and $n$-Markoff spectra, and let $\mu_n$ be the
$n$-Markoff approximability. Then $L_n \subseteq M_n$. Moreover, for every $\alpha \in L_n$ there
are distinct irrational real numbers $\xi$ and $\xi'$ with $\mu_n(\xi, \xi') = \alpha$ at which the
supremum defining $\mu_n(\xi, \xi')$ is attained: some pair of integers $(s, t) \ne (0, 0)$
satisfies
$$\frac{\gcd(t, n)\,|\xi - \xi'|}{|s - t\xi|\,|s - t\xi'|} = \alpha.$$

Source: Brandon Dong, Soren Dupont, Evan M. O'Dorney and W. Theo Waitkus, *Raney Transducers and the
Lowest Point of the n-Lagrange Spectrum*, INTEGERS 25 (2025), Article A47,
Proposition 9 (`integers-2025-A47-prop-9`). -/
public theorem nLagrangeSpectrum_subset_nMarkoffSpectrum_attained (n : ℕ) (hn : 1 ≤ n) :
    nLagrangeSpectrum n ⊆ nMarkoffSpectrum n ∧
      ∀ α ∈ nLagrangeSpectrum n, ∃ ξ ξ' : ℝ, Irrational ξ ∧ Irrational ξ' ∧ ξ ≠ ξ' ∧
        nMarkoffApproximability n ξ ξ' = α ∧
        ∃ s t : ℤ, (s, t) ≠ 0 ∧
          (((Int.gcd t n : ℝ) * |ξ - ξ'| /
            (|(s : ℝ) - t * ξ| * |(s : ℝ) - t * ξ'|) : ℝ) : EReal) = α
    := by
  refine ⟨fun a ha => ?_, fun _ ha => realize_value hn ha⟩
  obtain ⟨ξ, ξ', hξ, hξ', hne, he, -⟩ := realize_value hn ha
  exact ⟨ξ, ξ', hξ, hξ', hne, he⟩

end

end MetaMathlibExt
