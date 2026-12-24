/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.NumberTheory.CoveringSystem
import MathlibExt.NumberTheory.PrimeCounting.PrimeReciprocalBounds
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Data.Finset.NatDivisors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A uniform bound on the least modulus of a distinct covering system

`MathlibExt.NumberTheory.LargeModulusCoveringSystemsWanted.conjecture_refuted` proves
that every finite covering of the integers by classes with distinct moduli has a modulus
below a uniform bound.

We lift a weighted average through the prime powers in the product of the moduli. At each
large prime we remove the newly covered points and increase the weights of the survivors.
A second moment estimate bounds the total mass lost by less than half. The reciprocal sum
over sufficiently large moduli with only small prime factors is also less than half, so
their classes cannot cover the remaining mass.

UnsolvedMath record `OPG-493`, dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.


## Attribution
Open Garden problem OPG-493 asks whether, for every lower bound `N`, the
integers admit a finite covering by residue classes with pairwise distinct
moduli, all at least `N`.
UnsolvedMath record `OPG-493`, dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.LargeModulusCoveringSystemsWanted

/-- **Covering systems with arbitrarily large distinct moduli (OPG-493).** The statement that
for every natural number $N$ there are finitely many residue classes $a_1 \bmod m_1, \dots,
a_k \bmod m_k$ that cover $\mathbb{Z}$ (every integer lies in at least one of them) whose moduli
are pairwise distinct and all at least $N$. -/
def conjecture : Prop :=
  ∀ N : ℕ, ∃ classes : Finset (ℤ × ℕ),
    Int.IsCoveringSystem classes ∧
      (∀ c ∈ classes, N ≤ c.2) ∧
      ∀ c₁ ∈ classes, ∀ c₂ ∈ classes, c₁.2 = c₂.2 → c₁ = c₂

open Finset

noncomputable section

private abbrev Avg := (ℕ → ℝ) →ₗ[ℝ] ℝ

private lemma scale (E : Avg) (c : ℝ) (f : ℕ → ℝ) :
    E (fun x => c * f x) = c * E f :=
  map_smul E c f

private def hit (d : ℕ) (a : ℤ) (x : ℕ) : ℝ :=
  if (x : ℤ) ≡ a [ZMOD (d : ℤ)] then 1 else 0

private lemma hit_nn (d : ℕ) (a : ℤ) (x : ℕ) : 0 ≤ hit d a x := by
  unfold hit
  split <;> norm_num

private lemma count (d : ℕ) (a : ℤ) (n : ℕ) :
    ∑ i ∈ range (n * d), hit d a i ≤ (n : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul, sum_range_add, Nat.cast_succ]
    refine add_le_add ih ?_
    by_cases h : ∃ i ∈ range d, ((n * d + i : ℕ) : ℤ) ≡ a [ZMOD (d : ℤ)]
    · obtain ⟨i, hi, he⟩ := h
      rw [sum_eq_single_of_mem i hi]
      · unfold hit
        split <;> norm_num
      intro j hj hne
      unfold hit
      apply ite_eq_right
      intro hj'
      apply hne
      apply Nat.ModEq.eq_of_lt_of_lt _ (mem_range.mp hj) (mem_range.mp hi)
      exact Nat.ModEq.add_left_cancel' _ (Int.natCast_modEq_iff.mp (hj'.trans he.symm))
    · push Not at h
      rw [sum_eq_zero (f := fun i => hit d a (n * d + i)) fun i hi => ite_eq_right (h i hi)]
      norm_num

variable {p m k : ℕ}

-- Over each old residue x modulo m, average over the p^k lifts given by the Chinese
-- remainder theorem. Each lift has the same old residue and a prescribed new one.
private def liftPoint (hc : Nat.Coprime (p ^ k) m) (x i : ℕ) : ℕ :=
  (Nat.chineseRemainder hc i x).val

private def uniform (hc : Nat.Coprime (p ^ k) m) (x : ℕ) : Avg where
  toFun f := (∑ i ∈ range (p ^ k), f (liftPoint hc x i)) / (p : ℝ) ^ k
  map_add' f g := by simp [sum_add_distrib, add_div]
  map_smul' c f := by simp [← mul_sum, mul_div_assoc]

private lemma uniform_mono_on_lifts (hc : Nat.Coprime (p ^ k) m) (x : ℕ)
    {f g : ℕ → ℝ} (h : ∀ i, f (liftPoint hc x i) ≤ g (liftPoint hc x i)) :
    uniform hc x f ≤ uniform hc x g :=
  div_le_div_of_nonneg_right (sum_le_sum fun i _ => h i) (by positivity : 0 ≤ (p : ℝ) ^ k)

private lemma uniform_one (hp : p.Prime) (hc : Nat.Coprime (p ^ k) m) (x : ℕ) :
    uniform hc x 1 = 1 := by
  have := hp.pos
  simp [uniform, div_self, this.ne']

private lemma hit_old (hc : Nat.Coprime (p ^ k) m) (x i : ℕ) {q d : ℕ} (hd : d ∣ m)
    (a : ℤ) : hit (q * d) a (liftPoint hc x i) ≤ hit d a x := by
  have he := Int.natCast_modEq_iff.mpr ((Nat.chineseRemainder hc i x).2.2.of_dvd hd)
  unfold hit
  split
  next h =>
    rw [ite_eq_left (he.symm.trans (h.of_dvd (Int.natCast_dvd_natCast.mpr (dvd_mul_left d q))))]
  split <;> norm_num

private lemma hit_avg (hp : p.Prime) (hc : Nat.Coprime (p ^ k) m) (x : ℕ)
    {j d : ℕ} (hj : j ≤ k) (hd : d ∣ m) (a : ℤ) :
    uniform hc x (hit (p ^ j * d) a) ≤ (p : ℝ)⁻¹ ^ j * hit d a x := by
  have hp0 := hp.pos
  have h := pow_dvd_pow p hj
  have hle : uniform hc x (hit (p ^ j * d) a) ≤
      (∑ i ∈ range (p ^ k), hit (p ^ j) a i) / (p : ℝ) ^ k := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    refine sum_le_sum fun i _ => ?_
    have he := Int.natCast_modEq_iff.mpr ((Nat.chineseRemainder hc i x).2.1.of_dvd h)
    unfold hit
    split
    next ha =>
      rw [ite_eq_left (he.symm.trans (ha.of_dvd (Int.natCast_dvd_natCast.mpr (dvd_mul_right _ _))))]
    split <;> norm_num
  by_cases ha : (x : ℤ) ≡ a [ZMOD (d : ℤ)]
  · rw [show hit d a x = 1 from ite_eq_left ha, mul_one]
    apply hle.trans
    rw [div_le_iff₀ (by positivity), inv_pow, ← div_eq_inv_mul]
    obtain ⟨n, hn⟩ := h
    rw [← Nat.cast_pow, ← Nat.cast_pow, hn, mul_comm (p ^ j), Nat.cast_mul,
      mul_div_cancel_right₀ _ (by positivity)]
    exact count _ _ _
  · have he : hit d a x = 0 := ite_eq_right ha
    rw [he, mul_zero, ← map_zero (uniform hc x)]
    exact uniform_mono_on_lifts hc x fun i => (hit_old hc x i hd a).trans he.le

private abbrev Residues := ℕ → ℤ

-- Allow an arbitrary residue for every divisor, even those absent from the cover.
-- Layer j collects the divisors whose new prime power is p^j.
private def hits (m : ℕ) (r : Residues) : ℕ → ℝ :=
  ∑ d ∈ m.divisors, hit d (r d)

private def layer (m p j : ℕ) (r : Residues) : ℕ → ℝ :=
  ∑ d ∈ m.divisors, hit (p ^ j * d) (r (p ^ j * d))

private def shift (p j : ℕ) (r : Residues) : Residues :=
  fun d => r (p ^ j * d)

private lemma hits_nn (m : ℕ) (r : Residues) : 0 ≤ hits m r :=
  sum_nonneg fun _ _ x => hit_nn _ _ x

private lemma layer_nn (m p j : ℕ) (r : Residues) : 0 ≤ layer m p j r :=
  sum_nonneg fun _ _ x => hit_nn _ _ x

private lemma layer_old (hc : Nat.Coprime (p ^ k) m) (x i j : ℕ) (r : Residues) :
    layer m p j r (liftPoint hc x i) ≤ hits m (shift p j r) x := by
  simp only [layer, hits, Finset.sum_apply]
  exact sum_le_sum fun d hd => hit_old hc x i (Nat.mem_divisors.mp hd).1 _

private lemma layer_avg (hp : p.Prime) (hc : Nat.Coprime (p ^ k) m) (x : ℕ)
    {j : ℕ} (hj : j ≤ k) (r : Residues) :
    uniform hc x (layer m p j r) ≤ (p : ℝ)⁻¹ ^ j * hits m (shift p j r) x := by
  simp only [layer, hits, map_sum, Finset.sum_apply, mul_sum]
  exact sum_le_sum fun d hd => hit_avg hp hc x hj (Nat.mem_divisors.mp hd).1 _

open scoped Pointwise in
private lemma split_hits (hp : p.Prime) (m k : ℕ) (r : Residues) :
    hits (p ^ k * m) r ≤ ∑ j ∈ range (k + 1), layer m p j r := by
  unfold hits
  rw [Nat.divisors_mul]
  have h : (p ^ k).divisors * m.divisors =
      ((p ^ k).divisors ×ˢ m.divisors).image (fun t => t.1 * t.2) := by
    ext
    simp [Finset.mem_mul]
    grind
  rw [h]
  refine (sum_image_le_of_nonneg (fun d _ x => hit_nn d (r d) x)).trans ?_
  rw [sum_product, Nat.sum_divisors_prime_pow hp]
  exact le_rfl

private def bad (m p k P : ℕ) (r : Residues) : ℕ → ℝ :=
  if p < P then 0 else min 1 (∑ j ∈ range k, layer m p (j + 1) r)

private lemma bad_bounds (m p k P : ℕ) (r : Residues) :
    0 ≤ bad m p k P r ∧ bad m p k P r ≤ 1 := by
  unfold bad
  split
  · exact ⟨le_rfl, zero_le_one⟩
  · exact ⟨le_inf zero_le_one (sum_nonneg fun j _ => layer_nn _ _ _ _), inf_le_left⟩

-- If a fraction α of the lifts is bad, give the others weight 1 + α times their
-- uniform weight. This leaves mass (1 + α)(1 - α) = 1 - α² in the fibre.
private def tilt (U : Avg) (b : ℕ → ℝ) : Avg where
  toFun f := (1 + U b) * U ((1 - b) * f)
  map_add' f g := by rw [mul_add, map_add, mul_add]
  map_smul' c f := by
    simp only [RingHom.id_apply, mul_smul_comm, map_smul, smul_eq_mul]
    ring

private lemma uniform_mono (hc : Nat.Coprime (p ^ k) m) (x : ℕ) : Monotone (uniform hc x) :=
  fun _ _ h => uniform_mono_on_lifts hc x fun _ => h _

private lemma tilt_mass {U : Avg} (h1 : U 1 = 1) (b : ℕ → ℝ) :
    tilt U b 1 = 1 - U b * U b := by
  change (1 + U b) * U ((1 - b) * 1) = _
  rw [mul_one, map_sub, h1]
  ring

private lemma tilt_mono {U : Avg} (hu : Monotone U) {b : ℕ → ℝ}
    (hb : 0 ≤ b ∧ b ≤ 1) : Monotone (tilt U b) := by
  have h : 0 ≤ U b := (map_zero U).symm.le.trans (hu hb.1)
  intro f g hfg
  exact mul_le_mul_of_nonneg_left (hu (mul_le_mul_of_nonneg_left hfg (sub_nonneg.mpr hb.2)))
    (by positivity : 0 ≤ 1 + U b)

private lemma tilt_le {U : Avg} (hu : Monotone U) (h1 : U 1 = 1)
    {b : ℕ → ℝ} (hb : 0 ≤ b ∧ b ≤ 1) {f : ℕ → ℝ} (hf : 0 ≤ f) :
    tilt U b f ≤ 2 * U f := by
  have h : U b ≤ 1 := (hu hb.2).trans h1.le
  exact mul_le_mul (by linarith : 1 + U b ≤ 2)
    (hu (mul_le_of_le_one_left hf (sub_le_self _ hb.1)))
    ((map_zero U).symm.le.trans (hu (mul_nonneg (sub_nonneg.mpr hb.2) hf))) (by norm_num)

private def extend (E : Avg) (K : ℕ → Avg) : Avg where
  toFun f := E (fun x => K x f)
  map_add' f g := by
    simp only [map_add]
    exact map_add E (fun x => K x f) (fun x => K x g)
  map_smul' c f := by
    simp only [map_smul, RingHom.id_apply]
    exact map_smul E c (fun x => K x f)

private lemma inv_half (hp : p.Prime) : (p : ℝ)⁻¹ ≤ 1 / 2 := by
  rw [← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hp.two_le)

private lemma geo {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1 / 2) (k : ℕ) :
    ∑ i ∈ range k, t ^ i ≤ 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ']
    simp only [pow_succ, ← sum_mul, pow_zero]
    nlinarith

private def grid (t : ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ range k, ∑ j ∈ range k, t ^ max i j

private lemma grid_step (t : ℝ) (k : ℕ) :
    grid t (k + 1) = grid t k * t + 2 * (∑ i ∈ range k, t ^ i) * t + 1 := by
  unfold grid
  rw [sum_range_succ']
  simp_rw [sum_range_succ' (fun j => t ^ max _ j) k]
  simp only [max_eq_left (Nat.zero_le _), max_eq_right (Nat.zero_le _), Nat.succ_max_succ,
    pow_succ, pow_zero, sum_add_distrib, ← sum_mul]
  ring

private lemma grid_le {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1 / 2) (k : ℕ) :
    grid t k ≤ 6 := by
  induction k with
  | zero => simp [grid]
  | succ k ih =>
    rw [grid_step]
    nlinarith [geo ht hu k]

-- Two simultaneous congruences restrict the new coordinate modulo p^max(i,j).
-- The tilt costs a factor of at most two, except that old pairs cost at most one.
private def coeff (t : ℝ) (i j : ℕ) : ℝ :=
  2 * t ^ max i j - if i = 0 then if j = 0 then 1 else 0 else 0

private lemma coeff_sum {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1 / 2) (k : ℕ) :
    ∑ i ∈ range (k + 1), ∑ j ∈ range (k + 1), coeff t i j ≤ 1 + 20 * t := by
  have he : ∀ i : ℕ, (∑ j ∈ range (k + 1),
      if i = 0 then if j = 0 then (1 : ℝ) else 0 else 0) = if i = 0 then 1 else 0 := by
    intro i
    by_cases hi : i = 0 <;> simp [hi]
  simp only [coeff, sum_sub_distrib, he, ← mul_sum]
  have h0 : (∑ i ∈ range (k + 1), if i = 0 then (1 : ℝ) else 0) = 1 := by simp
  rw [h0]
  change 2 * grid t (k + 1) - 1 ≤ _
  rw [grid_step]
  nlinarith [grid_le ht hu k, geo ht hu k]

-- The two layers of a pair can induce different residues on the old divisors.
-- Bounding every mixed moment permits these two shifts independently.
private def Moment (E : Avg) (m : ℕ) (B : ℝ) : Prop :=
  ∀ r s : Residues, E (hits m r * hits m s) ≤ B

private def nextAvg (E : Avg) (hc : Nat.Coprime (p ^ k) m) (b : ℕ → ℝ) : Avg :=
  extend E fun x => tilt (uniform hc x) b

private lemma next_mono {E : Avg} {b : ℕ → ℝ} (hE : Monotone E) (hc : Nat.Coprime (p ^ k) m)
    (hb : 0 ≤ b ∧ b ≤ 1) : Monotone (nextAvg E hc b) :=
  fun _ _ h => hE fun x => tilt_mono (uniform_mono hc x) hb h

private lemma tilt_const (hp : p.Prime) (hc : Nat.Coprime (p ^ k) m)
    {b : ℕ → ℝ} (hb : 0 ≤ b ∧ b ≤ 1) (x : ℕ) {f : ℕ → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hf : ∀ l, f (liftPoint hc x l) ≤ a) : tilt (uniform hc x) b f ≤ a := by
  let U := uniform hc x
  have ht : tilt U b 1 ≤ 1 := by
    rw [tilt_mass (uniform_one hp hc x)]
    exact sub_le_self _ (mul_self_nonneg _)
  refine le_trans (b := tilt U b (fun _ => a * (1 : ℝ))) ?_ ?_
  · apply mul_le_mul_of_nonneg_left _ (add_nonneg zero_le_one
      ((map_zero U).symm.le.trans (uniform_mono hc x hb.1)))
    apply uniform_mono_on_lifts
    intro l
    simp only [Pi.mul_apply, mul_one]
    exact mul_le_mul_of_nonneg_left (hf l) (sub_nonneg.mpr (hb.2 _))
  · rw [scale]
    exact mul_le_of_le_one_right ha ht

private lemma pair_le {E : Avg} {B : ℝ} {b : ℕ → ℝ}
    (hp : p.Prime) (hc : Nat.Coprime (p ^ k) m)
    (hE : Monotone E) (hB : Moment E m B) (hb : 0 ≤ b ∧ b ≤ 1)
    (r s : Residues) {i j : ℕ} (hi : i ≤ k) (hij : j ≤ i) :
    nextAvg E hc b (layer m p i r * layer m p j s) ≤ coeff (p : ℝ)⁻¹ i j * B := by
  let R := hits m (shift p i r)
  let S := hits m (shift p j s)
  let c := coeff (p : ℝ)⁻¹ i j
  have hc0 : 0 ≤ c := by
    by_cases h : i = 0
    · norm_num [c, coeff, h, show j = 0 by omega]
    · simp only [c, coeff, h, ite_false, sub_zero]; positivity
  refine le_trans (b := E (fun x => c * (R * S) x)) ?_ ?_
  · apply hE
    intro x
    let U := uniform hc x
    have h1 : U 1 = 1 := uniform_one hp hc x
    have hu : Monotone U := uniform_mono hc x
    have hx : 0 ≤ S x := hits_nn _ _ x
    change tilt U b (layer m p i r * layer m p j s) ≤ c * (R x * S x)
    by_cases h : i = 0
    · have hj0 : j = 0 := by omega
      have hco : c = 1 := by norm_num [c, coeff, h, hj0]
      rw [hco, one_mul]
      apply tilt_const hp hc hb x (mul_nonneg (hits_nn _ _ x) hx)
      intro l
      exact mul_le_mul (layer_old hc x l i r) (layer_old hc x l j s)
        (layer_nn _ _ _ _ _) (hits_nn _ _ _)
    · refine (tilt_le hu h1 hb (mul_nonneg (layer_nn _ _ _ _) (layer_nn _ _ _ _))).trans ?_
      have ht : U (layer m p i r * layer m p j s) ≤ U (fun y => S x * layer m p i r y) := by
        apply uniform_mono_on_lifts
        intro l
        rw [Pi.mul_apply, mul_comm]
        exact mul_le_mul_of_nonneg_right (layer_old hc x l j s) (layer_nn _ _ _ _ _)
      rw [scale] at ht
      apply (mul_le_mul_of_nonneg_left
        (ht.trans (mul_le_mul_of_nonneg_left (layer_avg hp hc x hi r) hx))
        (by norm_num : (0 : ℝ) ≤ 2)).trans
      simp only [c, coeff, h, ite_false, sub_zero, max_eq_left hij, R]
      exact le_of_eq (by ring)
  · rw [scale]
    exact mul_le_mul_of_nonneg_left (hB _ _) hc0

private lemma next_moment {E : Avg} {B : ℝ} {b : ℕ → ℝ}
    (hp : p.Prime) (hc : Nat.Coprime (p ^ k) m)
    (hE : Monotone E) (hB : Moment E m B) (h0 : 0 ≤ B) (hb : 0 ≤ b ∧ b ≤ 1) :
    Moment (nextAvg E hc b) (p ^ k * m) ((1 + 20 * (p : ℝ)⁻¹) * B) := by
  intro r s
  refine (next_mono hE hc hb (mul_le_mul (split_hits hp m k r) (split_hits hp m k s)
    (hits_nn _ _) (sum_nonneg fun j _ => layer_nn _ _ _ _))).trans ?_
  rw [sum_mul_sum]
  simp only [map_sum]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (coeff_sum (by positivity) (inv_half hp) k) h0)
  simp only [sum_mul]
  refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
  rcases le_total j i with h | h
  · exact pair_le hp hc hE hB hb r s (Nat.le_of_lt_succ (mem_range.mp hi)) h
  · have he : coeff (p : ℝ)⁻¹ i j = coeff (p : ℝ)⁻¹ j i := by
      unfold coeff
      rw [max_comm]
      split_ifs <;> simp_all
    rw [mul_comm (layer m p i r), he]
    exact pair_le hp hc hE hB hb s r (Nat.le_of_lt_succ (mem_range.mp hj)) h

-- Bound the bad fraction over each x by a union bound over the positive layers.
private def risk (m p k : ℕ) (r : Residues) : ℕ → ℝ :=
  ∑ j ∈ range k, (p : ℝ)⁻¹ ^ (j + 1) • hits m (shift p (j + 1) r)

private lemma bad_le (hp : p.Prime) (hc : Nat.Coprime (p ^ k) m) (x P : ℕ)
    (r : Residues) : uniform hc x (bad m p k P r) ≤ risk m p k r x := by
  have h : bad m p k P r ≤ ∑ j ∈ range k, layer m p (j + 1) r := by
    unfold bad
    split
    · exact sum_nonneg fun j _ => layer_nn _ _ _ _
    · exact inf_le_right
  refine (uniform_mono hc x h).trans ?_
  simp only [risk, map_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact sum_le_sum fun j hj => layer_avg hp hc x (mem_range.mp hj) r

private lemma risk_le {E : Avg} {B : ℝ} (hp : p.Prime) (hB : Moment E m B) (h0 : 0 ≤ B) (k : ℕ)
    (r : Residues) : E (risk m p k r * risk m p k r) ≤ (2 * (p : ℝ)⁻¹) ^ 2 * B := by
  let t := (p : ℝ)⁻¹
  have ht : 0 ≤ t := by unfold t; positivity
  have hg : ∑ j ∈ range k, t ^ (j + 1) ≤ 2 * t := by
    simp only [pow_succ, ← sum_mul]
    exact mul_le_mul_of_nonneg_right (geo ht (inv_half hp) k) ht
  refine le_trans (b := (∑ j ∈ range k, t ^ (j + 1)) ^ 2 * B) ?_
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hg 2) h0)
  unfold risk
  rw [sum_mul_sum, sq, sum_mul_sum]
  simp only [map_sum, sum_mul]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  rw [smul_mul_assoc, mul_smul_comm, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hB _ _) (by positivity))
    (by positivity)

private lemma mass_loss {E : Avg} {B : ℝ}
    (hp : p.Prime) (hc : Nat.Coprime (p ^ k) m) (hE : Monotone E)
    (hB : Moment E m B) (h0 : 0 ≤ B) (P : ℕ) (r : Residues) :
    E 1 - nextAvg E hc (bad m p k P r) 1 ≤
      if p < P then 0 else (2 * (p : ℝ)⁻¹) ^ 2 * B := by
  let b := bad m p k P r
  let f := fun x => uniform hc x b
  have he : nextAvg E hc b 1 = E 1 - E (f * f) := by
    rw [← map_sub]
    change E (fun x => tilt (uniform hc x) b 1) = _
    congr 1
    ext x
    exact tilt_mass (uniform_one hp hc x) _
  rw [he, sub_sub_cancel]
  split
  next h =>
    have hf : f = 0 := by ext; simp [f, b, bad, h]
    simp [hf]
  refine le_trans (hE ?_) (risk_le hp hB h0 k r)
  intro x
  have h : 0 ≤ f x := (map_zero (uniform hc x)).symm.le.trans
    (uniform_mono hc x (bad_bounds m p k P r).1)
  exact mul_self_le_mul_self h (bad_le hp hc x P r)

private lemma killed {P j d : ℕ} (hP : P ≤ p) (hj : j < k) (hd : d ∈ m.divisors)
    (r : Residues) (U : Avg) :
    tilt U (bad m p k P r) (hit (p ^ (j + 1) * d) (r (p ^ (j + 1) * d))) = 0 := by
  let a := r (p ^ (j + 1) * d)
  have he : (1 - bad m p k P r) * hit (p ^ (j + 1) * d) a = 0 := by
    ext x
    rw [Pi.mul_apply]
    by_cases ha : hit (p ^ (j + 1) * d) a x = 0
    · rw [ha, mul_zero]; rfl
    have h1 : hit (p ^ (j + 1) * d) a x = 1 := by
      unfold hit at *
      split <;> simp_all
    have hl : 1 ≤ layer m p (j + 1) r x := by
      rw [layer, Finset.sum_apply]
      exact h1.symm.le.trans (single_le_sum (f := fun e =>
        hit (p ^ (j + 1) * e) (r (p ^ (j + 1) * e)) x) (fun _ _ => hit_nn ..) hd)
    have hs : 1 ≤ (∑ i ∈ range k, layer m p (i + 1) r) x := by
      rw [Finset.sum_apply]
      exact hl.trans (single_le_sum (f := fun i => layer m p (i + 1) r x)
        (fun _ _ => layer_nn _ _ _ _ _) (mem_range.mpr hj))
    have hb : bad m p k P r x = 1 := by
      rw [bad, ite_eq_right (not_lt.mpr hP)]
      exact min_eq_left hs
    simp [hb]
  change (1 + U _) * U ((1 - bad m p k P r) * hit (p ^ (j + 1) * d) a) = 0
  rw [he, map_zero, mul_zero]

-- Smooth moduli retain the uniform upper bound for every residue. For each other
-- modulus the single residue prescribed by the cover has zero weight.
private def Control (E : Avg) (m P : ℕ) (r : Residues) : Prop :=
  ∀ d ∈ m.divisors, (d ∈ P.smoothNumbers → ∀ a, E (hit d a) ≤ (d : ℝ)⁻¹) ∧
    (d ∉ P.smoothNumbers → E (hit d (r d)) ≤ 0)

private lemma smooth_pow {P : ℕ} (hp : p.Prime) (h : p < P) (j : ℕ) :
    p ^ j ∈ P.smoothNumbers := by
  induction j with
  | zero => simp [Nat.mem_smoothNumbers]
  | succ j ih =>
    rw [pow_succ]
    apply Nat.mul_mem_smoothNumbers ih
    simp [Nat.mem_smoothNumbers, Nat.primeFactorsList_prime hp, hp.ne_zero, h]

open scoped Pointwise in
private lemma next_control {E : Avg} {r : Residues} {P : ℕ}
    (hp : p.Prime) (hc : Nat.Coprime (p ^ k) m) (hE : Monotone E)
    (h : Control E m P r) (hs : p < P → m ∈ P.smoothNumbers) :
    Control (nextAvg E hc (bad m p k P r)) (p ^ k * m) P r := by
  intro n hn
  rw [Nat.divisors_mul, Finset.mem_mul] at hn
  obtain ⟨q, hq, d, hd, rfl⟩ := hn
  obtain ⟨j, hj, rfl⟩ := (Nat.mem_divisors_prime_pow hp k).mp hq
  have hd' := (Nat.mem_divisors.mp hd).1
  by_cases ht : p < P
  · have hdS := Nat.mem_smoothNumbers_of_dvd (hs ht) hd'
    have hnS := Nat.mul_mem_smoothNumbers (smooth_pow hp ht j) hdS
    refine ⟨fun _ a => ?_, fun hn => (hn hnS).elim⟩
    have he : nextAvg E hc (bad m p k P r) (hit (p ^ j * d) a) =
        E (fun x => uniform hc x (hit (p ^ j * d) a)) := by
      simp [nextAvg, extend, tilt, bad, ht]
    rw [he, Nat.cast_mul, Nat.cast_pow, mul_inv, ← inv_pow]
    refine (hE (show (fun x => uniform hc x (hit (p ^ j * d) a)) ≤
      (fun x => (p : ℝ)⁻¹ ^ j * hit d a x) from fun x => hit_avg hp hc x hj hd' a)).trans ?_
    rw [scale]
    exact mul_le_mul_of_nonneg_left ((h d hd).1 hdS a) (by positivity)
  cases j with
  | zero =>
    rw [pow_zero, one_mul]
    have he (a : ℤ) : nextAvg E hc (bad m p k P r) (hit d a) ≤ E (hit d a) := by
      apply hE
      intro x
      refine tilt_const hp hc (bad_bounds ..) x (hit_nn ..) fun i => ?_
      simpa using hit_old hc x i (q := 1) hd' a
    exact ⟨fun hdS a => (he a).trans ((h d hd).1 hdS a),
      fun hdS => (he _).trans ((h d hd).2 hdS)⟩
  | succ j =>
    have hnS : p ^ (j + 1) * d ∉ P.smoothNumbers := by
      intro hu
      have ht' := Nat.mem_smoothNumbers_of_dvd hu
        ((dvd_pow_self p (Nat.succ_ne_zero j)).trans (dvd_mul_right _ _))
      exact ht ((Nat.mem_smoothNumbers.mp ht').2 p (by simp [Nat.primeFactorsList_prime hp]))
    refine ⟨fun hu => (hnS hu).elim, fun _ => ?_⟩
    change E (fun x => tilt (uniform hc x) _ _) ≤ 0
    simp_rw [killed (not_lt.mp ht) (show j < k from hj) hd r]
    exact (map_zero E).le


private def momentBound (s : Finset ℕ) : ℝ :=
  ∏ q ∈ s, (1 + 20 * (q : ℝ)⁻¹)

private lemma momentBound_nonneg (s : Finset ℕ) : 0 ≤ momentBound s :=
  prod_nonneg fun _ _ => by positivity

-- Split off the primes up to exp 320. For the others the prime reciprocal estimate
-- bounds the logarithm of the moment multiplier by half the logarithm of p.
private lemma momentBound_le (hp : p.Prime) {s : Finset ℕ} (hs : s ⊆ p.primesLE) :
    momentBound s ≤
      Real.exp (20 * ∑ q ∈ Nat.primesLE ⌊Real.exp 320⌋₊, (q : ℝ)⁻¹) *
        (p : ℝ) ^ (1 / 2 : ℝ) := by
  let u := Nat.primesLE ⌊Real.exp 320⌋₊
  have h1 : 1 ≤ (p : ℝ) := by exact_mod_cast hp.one_lt.le
  have h := Nat.sum_primesLE_sdiff_inv_le_log_div
    (Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 320)) h1
  rw [Nat.floor_natCast, Real.log_exp] at h
  have hsum : ∑ q ∈ s, (q : ℝ)⁻¹ ≤
      (∑ q ∈ u, (q : ℝ)⁻¹) + 8 * Real.log p / 320 := by
    refine le_trans ?_ (add_le_add_right h _)
    rw [← sum_union disjoint_sdiff]
    apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)
    intro q hq
    by_cases hqu : q ∈ u
    · exact mem_union_left _ hqu
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hs hq, hqu⟩)
  calc
    momentBound s ≤ ∏ q ∈ s, Real.exp (20 * (q : ℝ)⁻¹) := by
      unfold momentBound
      refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun q _ => ?_
      rw [add_comm]
      exact Real.add_one_le_exp _
    _ ≤ _ := by
      rw [← Real.exp_sum, ← mul_sum, Real.rpow_def_of_pos (by linarith : 0 < (p : ℝ)),
        ← Real.exp_add, Real.exp_le_exp]
      change 20 * _ ≤ 20 * (∑ q ∈ u, (q : ℝ)⁻¹) + _
      linarith

private lemma summable_loss :
    ∃ cost : ℕ → ℝ, Summable cost ∧
      ∀ p : ℕ, p.Prime → ∀ s ⊆ p.primesLE,
        (2 * (p : ℝ)⁻¹) ^ 2 * momentBound s ≤ cost p := by
  let C := Real.exp (20 * ∑ q ∈ Nat.primesLE ⌊Real.exp 320⌋₊, (q : ℝ)⁻¹)
  refine ⟨fun n => 4 * C * (n : ℝ) ^ (-3 / 2 : ℝ),
    (Real.summable_nat_rpow.mpr (by norm_num : (-3 / 2 : ℝ) < -1)).mul_left _, ?_⟩
  intro p hp s hs
  apply (mul_le_mul_of_nonneg_left (momentBound_le hp hs)
    (sq_nonneg (2 * (p : ℝ)⁻¹))).trans
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  change _ ≤ 4 * C * (p : ℝ) ^ (-3 / 2 : ℝ)
  rw [show (-3 / 2 : ℝ) = -((2 : ℕ) : ℝ) + 1 / 2 by norm_num, Real.rpow_add hp0,
    Real.rpow_neg hp0.le, Real.rpow_natCast, ← inv_pow]
  exact le_of_eq (by unfold C; ring)

private lemma small_tail {f : ℕ → ℝ} (hf : Summable f) :
    ∃ N : ℕ, 0 < N ∧ ∀ t : Finset ℕ, (∀ n ∈ t, N ≤ n) → ∑ n ∈ t, f n < 1 / 2 := by
  obtain ⟨s, hs⟩ := summable_iff_vanishing.mp hf (Set.Iio (1 / 2 : ℝ))
    (Iio_mem_nhds (by norm_num))
  refine ⟨s.sup id + 1, Nat.succ_pos _, fun t ht => hs t ?_⟩
  exact disjoint_left.mpr fun n hn hns =>
    (Nat.not_succ_le_self _) ((ht n hn).trans (le_sup (f := id) hns))

private lemma smooth_tail (P : ℕ) :
    ∃ N : ℕ, 0 < N ∧ ∀ t : Finset ℕ, (∀ n ∈ t, N ≤ n) →
      ∑ n ∈ t, P.smoothNumbers.indicator (fun d => (d : ℝ)⁻¹) n < 1 / 2 := by
  apply small_tail
  apply summable_subtype_iff_indicator.mp
  let f : ℕ →* ℝ :=
    (invMonoidWithZeroHom.comp (Nat.castRingHom ℝ).toMonoidWithZeroHom).toMonoidHom
  have h {q : ℕ} (hq : q.Prime) : ‖f q‖ < 1 := by
    change ‖(q : ℝ)⁻¹‖ < 1
    rw [Real.norm_of_nonneg (by positivity)]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hq.one_lt)
  exact (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric h P).2.summable

private lemma smooth_product {P : ℕ} (e : ℕ → ℕ) (s : Finset ℕ)
    (hs : ∀ q ∈ s, q.Prime) (ht : ∀ q ∈ s, q < P) :
    ∏ q ∈ s, q ^ e q ∈ P.smoothNumbers := by
  induction s using Finset.induction_on with
  | empty => simp [Nat.mem_smoothNumbers]
  | @insert q s hq ih =>
    rw [prod_insert hq]
    exact Nat.mul_mem_smoothNumbers
      (smooth_pow (hs q (mem_insert_self ..)) (ht q (mem_insert_self ..)) _)
      (ih (fun a ha => hs a (mem_insert_of_mem ha)) (fun a ha => ht a (mem_insert_of_mem ha)))

private lemma initial (P : ℕ) (r : Residues) :
    ∃ E : Avg, Monotone E ∧ Control E 1 P r ∧ Moment E 1 1 ∧ E 1 = 1 := by
  let E : Avg := LinearMap.proj 0
  have h (a : ℤ) : hit 1 a = 1 := by
    ext x
    simp [hit, Int.ModEq]
  have hone : E 1 = 1 := rfl
  refine ⟨E, fun _ _ hfg => hfg 0, ?_, ?_, hone⟩
  · simp [Control, Nat.mem_smoothNumbers, Nat.not_prime_one, h, hone]
  · intro a b
    simp [hits, h, hone]

-- Process the primes in increasing order, keeping simultaneous bounds on the mass,
-- the mixed moments and the weight of each individual congruence.
private lemma build_average (P : ℕ) (r : Residues) (e : ℕ → ℕ)
    {cost : ℕ → ℝ} (hc : ∀ p : ℕ, p.Prime → ∀ s ⊆ p.primesLE,
      (2 * (p : ℝ)⁻¹) ^ 2 * momentBound s ≤ cost p)
    (s : Finset ℕ) (hs : ∀ q ∈ s, q.Prime) :
    ∃ E : Avg, Monotone E ∧ Control E (∏ q ∈ s, q ^ e q) P r ∧
      Moment E (∏ q ∈ s, q ^ e q) (momentBound s) ∧
      1 - E 1 ≤ ∑ q ∈ s, if q < P then 0 else cost q := by
  induction s using Finset.induction_on_max with
  | empty =>
    obtain ⟨E, hE, hC, hM, h1⟩ := initial P r
    refine ⟨E, hE, ?_, ?_, ?_⟩
    · simpa using hC
    · simpa [momentBound] using hM
    · simp [h1]
  | insert p s hlt ih =>
    have hp := hs p (mem_insert_self ..)
    have hs' : ∀ q ∈ s, q.Prime := fun q hq => hs q (mem_insert_of_mem hq)
    have hn : p ∉ s := fun h => lt_irrefl p (hlt p h)
    have hsub : s ⊆ p.primesLE := fun q hq =>
      Nat.mem_primesLE.mpr ⟨(hlt q hq).le, hs' q hq⟩
    let m := ∏ q ∈ s, q ^ e q
    have hco : Nat.Coprime (p ^ e p) m := by
      apply Nat.Coprime.pow_left
      apply Nat.coprime_prod_right_iff.mpr
      intro q hq
      exact ((Nat.coprime_primes hp (hs' q hq)).mpr (hlt q hq).ne').pow_right _
    have hsm : p < P → m ∈ P.smoothNumbers := fun h =>
      smooth_product e s hs' (fun q hq => (hlt q hq).trans h)
    obtain ⟨E, hE, hC, hM, h1⟩ := ih hs'
    have hb := bad_bounds m p (e p) P r
    have hB := momentBound_nonneg s
    rw [prod_insert hn, sum_insert hn]
    refine ⟨nextAvg E hco (bad m p (e p) P r), next_mono hE hco hb,
      next_control hp hco hE hC hsm, ?_, ?_⟩
    · rw [momentBound, prod_insert hn]
      exact next_moment hp hco hE hM hB hb
    · have hl := mass_loss hp hco hE hM hB P r
      have hcost : E 1 - nextAvg E hco (bad m p (e p) P r) 1 ≤
          if p < P then 0 else cost p := by
        apply hl.trans
        split
        · exact le_rfl
        · exact hc p hp s hsub
      linarith

private lemma exists_average :
    ∃ P : ℕ, ∀ m : ℕ, m ≠ 0 → ∀ r : Residues,
      ∃ E : Avg, Monotone E ∧ Control E m P r ∧ 1 / 2 < E 1 := by
  obtain ⟨cost, hsum, hc⟩ := summable_loss
  obtain ⟨P, _, hP⟩ := small_tail hsum
  refine ⟨P, fun m hm r => ?_⟩
  obtain ⟨E, hE, hC, _, hmass⟩ := build_average P r m.factorization hc m.primeFactors
    (fun _ h => Nat.prime_of_mem_primeFactors h)
  rw [← Nat.prod_primeFactors_pow_factorization hm] at hC
  refine ⟨E, hE, hC, ?_⟩
  have ht := hP (m.primeFactors.filter fun q => ¬ q < P)
    (fun _ h => not_lt.mp (mem_filter.mp h).2)
  simp only [sum_filter, ite_not] at ht
  linarith

private lemma cover_weight {classes : Finset (ℤ × ℕ)} (hcov : Int.IsCoveringSystem classes)
    (hinj : ∀ c ∈ classes, ∀ d ∈ classes, c.2 = d.2 → c = d) :
    ∃ r : Residues, (1 : ℕ → ℝ) ≤ ∑ d ∈ classes.image Prod.snd, hit d (r d) := by
  classical
  let r : Residues := fun d => if h : ∃ a, (a, d) ∈ classes then h.choose else 0
  refine ⟨r, fun x => ?_⟩
  obtain ⟨c, hc, hz⟩ := hcov x
  have hex : ∃ a, (a, c.2) ∈ classes := ⟨c.1, hc⟩
  have he : r c.2 = c.1 := by
    rw [show r c.2 = hex.choose from dite_eq_left hex]
    exact congrArg Prod.fst (hinj _ hex.choose_spec c hc rfl)
  rw [Finset.sum_apply]
  refine le_trans ?_ (single_le_sum (f := fun d => hit d (r d) x)
    (fun _ _ => hit_nn ..) (mem_image_of_mem Prod.snd hc))
  rw [he, hit, ite_eq_left hz]
  exact le_rfl

private lemma controlled_sum {P : ℕ} {E : Avg} {r : Residues} (t : Finset ℕ)
    (h : Control E (∏ d ∈ t, d) P r) (ht : ∀ d ∈ t, 0 < d) :
    E (∑ d ∈ t, hit d (r d)) ≤
      ∑ d ∈ t, P.smoothNumbers.indicator (fun d => (d : ℝ)⁻¹) d := by
  rw [map_sum]
  refine sum_le_sum fun d hd => ?_
  have hdiv := Nat.mem_divisors.mpr
    ⟨dvd_prod_of_mem (fun d => d) hd, (Finset.prod_pos ht).ne'⟩
  by_cases hs : d ∈ P.smoothNumbers
  · rw [Set.indicator_of_mem hs]
    exact (h d hdiv).1 hs _
  · rw [Set.indicator_of_notMem hs]
    exact (h d hdiv).2 hs

end

/--
**Hough's minimum modulus theorem.** There is a natural number $N$ such that no finite set of
residue classes covering $\mathbb{Z}$ has pairwise distinct moduli that are all at least $N$.
Hence the conjecture of Open Garden problem OPG-493 is false.

Source: Bob Hough, Solution of the minimum modulus problem for covering systems, Annals of
Mathematics 181 (2015), 361-382; arXiv:1307.0874, https://arxiv.org/abs/1307.0874. Moved from
`OpenConjectures/NumberTheory/LargeModulusCoveringSystems`.
-/
theorem conjecture_refuted : ¬ conjecture := by
  intro h
  obtain ⟨P, hP⟩ := exists_average
  obtain ⟨N, hN, htail⟩ := smooth_tail P
  obtain ⟨classes, hcov, hlarge, hinj⟩ := h N
  obtain ⟨r, hr⟩ := cover_weight hcov hinj
  let t := classes.image Prod.snd
  have ht : ∀ d ∈ t, N ≤ d := by
    intro d hd
    obtain ⟨c, hc, rfl⟩ := mem_image.mp hd
    exact hlarge c hc
  have hpos : ∀ d ∈ t, 0 < d := fun d hd => hN.trans_le (ht d hd)
  obtain ⟨E, hE, hC, hmass⟩ := hP (∏ d ∈ t, d) (Finset.prod_pos hpos).ne' r
  exact (not_lt_of_ge ((hE hr).trans (controlled_sum t hC hpos)))
    ((htail t ht).trans hmass)

end MathlibExt.NumberTheory.LargeModulusCoveringSystemsWanted
