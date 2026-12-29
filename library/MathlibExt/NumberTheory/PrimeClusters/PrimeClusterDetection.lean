/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.PrimeClusters.SieveDiscrepancy
import Mathlib.Tactic

/-!
# Detecting clusters of prime translates

The ordinary and conditioned estimates use the same prime set. A positive difference
of the sums detects a translate, and the support of the triangle places it beyond any
prescribed lower bound.
-/

namespace MathlibExt.NumberTheory.PrimeClusters

open Finset

open Filter

variable {m k W N r Y : ℕ}

/-- Let `w` be nonnegative, `N > 0` and `4 (L + h i) ≤ N` for every shift. Sum over `x < N`
in the class `a` modulo `W`. If the sum of `primeWeight N (x + h i) * w x` over all shifts
and such `x` exceeds `m log N` times the sum of `w x` in that class below `N`, then some
`x > L` in the class makes `x + h i` prime for more than `m` indices `i`. -/
public lemma detect_prime_shifts (h : Fin k → ℕ) (a : ZMod W) (w : ℕ → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hn : 0 < N) (L : ℕ) (hl : ∀ i, 4 * (L + h i) ≤ N)
    (hgt : m * Real.log N * classSum N a w <
      ∑ i, classSum N a (fun x ↦ primeWeight N (x + h i) * w x)) :
    ∃ x : ℕ, L < x ∧ a = (x : ZMod W) ∧ m < #{i | (x + h i).Prime} := by
  unfold classSum at hgt
  rw [mul_sum, sum_comm] at hgt
  obtain ⟨x,_,hx⟩ := exists_lt_of_sum_lt hgt
  by_cases ha : a = (x : ZMod W)
  · simp only [ha, ↓reduceIte, ← sum_mul] at hx
    have h0 := Real.log_natCast_nonneg N
    have hp : 0 ≤ (m : ℝ) * Real.log N := by positivity
    have hpos : 0 < ∑ i, primeWeight N (x + h i) := by
      by_contra! h'
      exact hx.not_ge (mul_le_mul_of_nonneg_right (h'.trans hp) (hw x))
    refine ⟨x,?_,ha,?_⟩
    · by_contra! hle
      refine hpos.not_ge (sum_nonpos fun i _ ↦ ?_)
      by_cases h' : primeWeight N (x + h i) = 0
      · exact h'.le
      have := (primeWeight_support (by positivity) h').2.1
      rw [div_lt_iff₀ (by norm_num)] at this
      norm_cast at this
      specialize hl i
      omega
    by_contra! hs
    apply hx.not_ge
    refine mul_le_mul_of_nonneg_right ?_ (hw x)
    calc
      _ ≤ ∑ i, if (x + h i).Prime then Real.log N else 0 := by
        refine sum_le_sum fun i _ ↦ ?_
        split
        · exact (primeWeight_bounds (by exact_mod_cast hn) _).2
        next h' => simp [primeWeight,h']
      _ ≤ _ := by rw [← sum_filter, sum_const, nsmul_eq_mul]; gcongr
  simp [ha] at hx

private lemma ordinary_count {J w M X : ℝ} (hx : 0 ≤ X) (hj : 1 ≤ J)
    (hm : M ≤ 2 * J) (he : |w - X * M| ≤ X) : w ≤ 3 * X * J := by
  linarith [(abs_le.mp he).2, mul_le_mul_of_nonneg_left hm hx, mul_le_mul_of_nonneg_left hj hx]

private lemma prime_count {c r L X T V J w M : ℝ} (hx : 0 < X) (ht : 0 < T)
    (hv : 0 < V) (hj : 1 ≤ J) (hr : 1 ≤ r) (hl : 1 ≤ L)
    (hc : 20 * (3 * (m : ℝ) * 819200 + 1) < c * r)
    (hm : J * c * r ^ 2 * (T / V) * L ≤ M)
    {A : ℝ} (ha : X / 20 ≤ A) (he : |w - A / T * M| ≤ X / V) :
    (m : ℝ) * (819200 * r * L) * (3 * (X / V) * J) < w := by
  have hp : 0 < c * r := lt_trans (by positivity) hc
  have hj' := zero_lt_one.trans_le hj
  have hr' := zero_lt_one.trans_le hr
  have hl' := zero_lt_one.trans_le hl
  have hc' : 0 < c := pos_of_mul_pos_left hp hr'.le
  have ha' : 0 < A := lt_of_lt_of_le (by positivity) ha
  have h1 : X / V * J * r * L * (c * r / 20) ≤ A / T * M := by
    refine le_trans (le_of_eq ?_) (mul_le_mul (div_le_div_of_nonneg_right ha ht.le) hm
      (by positivity) (by positivity))
    field_simp
  have h2 : X / V ≤ X / V * J * r * L := by
    exact ((le_mul_of_one_le_right (by positivity : 0 ≤ X / V) hj).trans
      (le_mul_of_one_le_right (by positivity) hr)).trans (le_mul_of_one_le_right (by positivity) hl)
  have h3 := mul_lt_mul_of_pos_left hc (show 0 < X / V * J * r * L by positivity)
  linarith only [h1,h2,h3,(abs_le.mp he).1]

private lemma remaining_primes {D e : ℕ} (h : Fin k → ℕ) (hi : Function.Injective h)
    (hW : 0 < W) (hw : ∀ p : ℕ, p.Prime → p ≤ max D (max k (univ.sup h)) → p ∣ W)
    (p : ℕ) (hp : p ∈ sievePrimes W e N) :
    W.Coprime p ∧ k ≤ p ∧ Function.Injective (fun i ↦ (h i : ZMod p)) := by
  obtain ⟨h1,h2⟩ := mem_sdiff.mp (mem_erase.mp hp).2
  have hpr := (Nat.mem_primesLE.mp h1).2
  have hn : ¬p ∣ W := fun hd ↦ h2 (Nat.mem_primeFactors.mpr ⟨hpr,hd,hW.ne'⟩)
  have ht : max k (univ.sup h) < p :=
    (le_max_right D _).trans_lt (lt_of_not_ge fun hl ↦ hn (hw p hpr hl))
  have hb (i) : h i < p := (le_sup (mem_univ i)).trans_lt ((le_max_right ..).trans_lt ht)
  refine ⟨(hpr.coprime_iff_not_dvd.mpr hn).symm,(le_max_left ..).trans ht.le,?_⟩
  intro i j he
  exact hi (Nat.ModEq.eq_of_lt_of_lt ((ZMod.natCast_eq_natCast_iff ..).mp he) (hb i) (hb j))

/-- For every `m` there are `k > 0` and `D` with the following property. Take `k` distinct
nonnegative shifts `h i` and `W > 0` divisible by every prime up to the maximum of `D`, `k`
and the largest shift. In every class `a` modulo `W` for which all `a + h i` are units,
there are arbitrarily large `x` with more than `m` prime values among the `x + h i`. -/
public theorem prime_shifts_presieved (m : ℕ) :
    ∃ k D : ℕ, 0 < k ∧ ∀ h : Fin k → ℕ, Function.Injective h →
      ∀ W : ℕ, 0 < W → (∀ p : ℕ, p.Prime → p ≤ max D (max k (univ.sup h)) → p ∣ W) →
      ∀ a : ZMod W, (∀ i, IsUnit (a + (h i : ZMod W))) → ∀ L : ℕ,
        ∃ x : ℕ, L < x ∧ a = (x : ZMod W) ∧ m < #{i | (x + h i).Prime} := by
  obtain ⟨c,hc,hgain⟩ := profile_gain
  obtain ⟨r,hr⟩ := exists_nat_gt (20 * (3 * (m : ℝ) * 819200 + 1) / c)
  have hr0 : 0 < r := by exact_mod_cast (lt_trans (by positivity) hr : (0 : ℝ) < r)
  rw [div_lt_iff₀ hc,mul_comm (r : ℝ)] at hr
  obtain ⟨D,hD⟩ := hgain r hr0
  refine ⟨2 ^ r,D,by positivity,fun h hi W hW hw a hu L ↦ ?_⟩
  have ht : Tendsto (sieveRadius r) atTop atTop :=
    tendsto_pow_atTop (by positivity : (8192 * 2 ^ r * r : ℕ) ≠ 0)
  have ht' := (tendsto_pow_atTop (by decide : 100 ≠ 0)).comp ht
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hg := hD W hW (fun p hp hle ↦ hw p hp (hle.trans (le_max_left ..)))
  suffices ∀ᶠ Y : ℕ in atTop, ∃ x : ℕ, L < x ∧ a = (x : ZMod W) ∧
      m < #{i | (x + h i).Prime} from this.exists.choose_spec
  filter_upwards [eventually_gt_atTop 0, hlog.eventually_ge_atTop 1,
    ht'.eventually_ge_atTop 200000, ht'.eventually_ge_atTop (4 * (L + univ.sup h)),
    hg, ht.eventually (cluster_counts r hW h a)] with Y hy hl hN hlarge hmodel hcounts
  let R := sieveRadius r Y
  let N := R ^ 100
  change 200000 ≤ N at hN
  change 1 ≤ Real.log (Y : ℝ) at hl
  have hn : 0 < N := by omega
  have hL (i) : 4 * (L + h i) ≤ N :=
    (Nat.mul_le_mul_left 4 (Nat.add_le_add_left (le_sup (f := h) (mem_univ i)) L)).trans hlarge
  obtain ⟨e,he,_,hcounts⟩ := hcounts
  let P := sievePrimes W e (Y ^ (2 ^ r))
  have hP : P ⊆ R.primesLE := fun _ hp ↦
    Nat.primesLE_mono (le_sieveRadius hr0 hy) (mem_sdiff.mp (mem_erase.mp hp).2).1
  obtain ⟨ho,hp⟩ := hcounts P hP (by simp [P,sievePrimes]) (remaining_primes h hi hW hw) Y
  obtain ⟨J,hj,hm,hm'⟩ := hmodel e he
  have ha : (N : ℝ) / 20 ≤ triangleMass N := triangle_mass (by exact_mod_cast hN)
  have hgt := sum_lt_sum_of_nonempty (univ_nonempty (α := Fin (2 ^ r))) fun i _ ↦
    prime_count (by positivity : (0 : ℝ) < N)
      (by exact_mod_cast Nat.totient_pos.mpr hW : (0 : ℝ) < W.totient)
      (by positivity) hj (by exact_mod_cast hr0 : (1 : ℝ) ≤ r) hl hr (hm' i) ha
      (hp i (by specialize hL i; change 4 * h i ≤ N; omega) (hu i))
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at hgt
  have hscale : Real.log (N : ℝ) = (2 : ℝ) ^ r * (819200 * (r : ℝ) * Real.log Y) := by
    unfold N R sieveRadius
    rw [Nat.cast_pow, Real.log_pow, Nat.cast_pow, Real.log_pow]
    push_cast
    ring
  refine detect_prime_shifts h a _ (clusterWeight_nonneg P R Y r h) hn L hL ?_
  have h0 := Real.log_natCast_nonneg N
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (ordinary_count (by positivity) hj hm ho)
    (by positivity)) (lt_of_eq_of_lt ?_ hgt)
  change (m : ℝ) * Real.log N * (3 * ((N : ℝ) / W) * J) = _
  rw [hscale]
  ring

end MathlibExt.NumberTheory.PrimeClusters
