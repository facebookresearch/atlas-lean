/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.FunctionField.Multiplicity
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Power-free monic polynomials over finite fields

Over a finite field of size $q$, the number of $\ell$-free monic polynomials of degree $n$
coprime to a monic irreducible $P$ of degree $d$ is
$$q^n (1 - q^{1-\ell})(1 - q^{-d}) / (1 - q^{-d\ell}) + O(1)$$
for $\ell \ge 2$, with bounded error uniform in $n$ and $P$ for fixed field, $\ell$ and $d$.
The module also gives an asymptotic formula for the mean number of prime factors of
multiplicity $k$ on $h$-free monic polynomials of degree $n$ for $1 < k < h$ as $n \to \infty$.

Statement credit for the coprime count: Arévalo Gómez and Lalín, INTEGERS 25 (2025),
Article A9, Lemma 3 (not read; unverified).
-/

open Filter Polynomial UniqueFactorizationMonoid

namespace MetaMathlibExt

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

namespace HFreeMean

variable {h k n t : ℕ} {P f g : F[X]}

omit [Fintype F] in
private theorem factor_mem (hp : P ∈ normalizedFactors f) : P ∈ monicIrreducible F := by
  have hP := prime_of_normalized_factor P hp
  exact ⟨(normalize_normalized_factor P hp) ▸ monic_normalize hP.ne_zero, hP.irreducible⟩

omit [Fintype F] in
private theorem pow_dvd (hp : P ∈ monicIrreducible F) (hf : f.Monic) (j : ℕ) :
    P ^ j ∣ f ↔ j ≤ (normalizedFactors f).count P := by
  rw [dvd_iff_normalizedFactors_le_normalizedFactors (pow_ne_zero j hp.1.ne_zero) hf.ne_zero,
    hp.2.normalizedFactors_pow, hp.1.normalize_eq_self, Multiset.le_count_iff_replicate_le]

omit [Fintype F] in
private theorem count_lt (hf : f ∈ hFree F h) (hh : 0 < h) (P : F[X]) :
    (normalizedFactors f).count P < h := by
  by_cases hp : P ∈ normalizedFactors f
  · exact lt_of_not_ge fun he => hf.2 P (factor_mem hp) ((pow_dvd (factor_mem hp) hf.1 h).2 he)
  · rwa [Multiset.count_eq_zero_of_notMem hp]

omit [Fintype F] [DecidableEq F] in
private theorem split_exists (hh : 0 < h) (hf : f.Monic) :
    ∃ a b : F[X], a.Monic ∧ b ∈ hFree F h ∧ a ^ h * b = f := by
  induction f using WellFounded.induction (measure (natDegree (R := F))).wf with
  | h f ih =>
    by_cases he : f ∈ hFree F h
    · exact ⟨1, f, monic_one, he, by simp⟩
    obtain ⟨p, hp, a, ha⟩ : ∃ p ∈ monicIrreducible F, ∃ a, f = p ^ h * a := by
      by_contra! bad
      exact he ⟨hf, fun p hp ⟨a, ha⟩ => bad p hp a ha⟩
    have hm := hp.1.pow h
    have hma := hm.of_mul_monic_left (ha ▸ hf)
    have hlt : a.natDegree < f.natDegree := by
      rw [ha, hm.natDegree_mul hma, natDegree_pow]
      exact Nat.lt_add_of_pos_left (Nat.mul_pos hh hp.2.natDegree_pos)
    obtain ⟨b, c, hb, hc, hbc⟩ := ih a hlt hma
    exact ⟨p * b, c, hp.1.mul hb, hc, by rw [mul_pow, mul_assoc, hbc, ← ha]⟩

omit [Fintype F] [DecidableEq F] in
private theorem split_unique (hh : 0 < h) {a b : F[X]} (ha : a.Monic) (hb : b.Monic)
    (hf : f ∈ hFree F h) (hg : g ∈ hFree F h) (he : a ^ h * f = b ^ h * g) :
    a = b ∧ f = g := by
  classical
  have hu : normalizedFactors a = normalizedFactors b := by
    apply Multiset.ext.mpr
    intro p
    have eq := congrArg (fun r => (normalizedFactors r).count p / h) he
    simp only [normalizedFactors_mul (ha.pow h).ne_zero hf.1.ne_zero,
      normalizedFactors_mul (hb.pow h).ne_zero hg.1.ne_zero, normalizedFactors_pow,
      Multiset.count_add, Multiset.count_nsmul, Nat.mul_add_div hh,
      Nat.div_eq_of_lt (count_lt hf hh p), Nat.div_eq_of_lt (count_lt hg hh p),
      Nat.add_zero] at eq
    exact eq
  have hab := congrArg Multiset.prod hu
  rw [prod_normalizedFactors_eq ha.ne_zero, prod_normalizedFactors_eq hb.ne_zero,
    ha.normalize_eq_self, hb.normalize_eq_self] at hab
  subst b
  exact ⟨rfl, mul_left_cancel₀ (ha.pow h).ne_zero he⟩

-- The shift `t` avoids a separate boundary term for a negative remaining degree.
private noncomputable def slice (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (n t : ℕ) : Finset F[X] :=
  if t ≤ n then fixedDegreeMonic F (n - t) else ∅

private theorem mem_slice : f ∈ slice F n t ↔ f.Monic ∧ t + f.natDegree = n := by
  unfold slice
  split <;> simp only [mem_fixedDegreeMonic, Finset.notMem_empty] <;> grind

open Classical in
private noncomputable def free (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (h n t : ℕ) : Finset F[X] :=
  (slice F n t).filter (· ∈ hFree F h)

private theorem mem_free : f ∈ free F h n t ↔ f ∈ hFree F h ∧ t + f.natDegree = n := by
  classical
  rw [free, Finset.mem_filter, mem_slice]
  exact ⟨fun e => ⟨e.2, e.1.2⟩, fun e => ⟨⟨e.1.1, e.2⟩, e.1⟩⟩

private theorem split_card (F : Type*) [Field F] [Fintype F] [DecidableEq F] (hh : 0 < h)
    (n t r : ℕ) (hr : n < t + r * h) :
    (slice F n t).card = ∑ i ∈ Finset.range r,
      Fintype.card F ^ i * (free F h n (t + i * h)).card := by
  let s (i : ℕ) := fixedDegreeMonic F i ×ˢ free F h n (t + i * h)
  have eq : ((Finset.range r).sigma s).card = (slice F n t).card := by
    refine Finset.card_bij (fun p _ => p.2.1 ^ h * p.2.2) ?_ ?_ ?_
    · rintro ⟨i, a, b⟩ hp
      simp only [Finset.mem_sigma, s, Finset.mem_product, mem_fixedDegreeMonic, mem_free] at hp
      obtain ⟨_, ⟨ha, rfl⟩, hb, hd⟩ := hp
      refine mem_slice.mpr ⟨(ha.pow h).mul hb.1, ?_⟩
      rw [(ha.pow h).natDegree_mul hb.1, natDegree_pow, mul_comm h, ← add_assoc, hd]
    · rintro ⟨i, a, b⟩ hp ⟨j, c, d⟩ hq he
      simp only [Finset.mem_sigma, s, Finset.mem_product, mem_fixedDegreeMonic, mem_free] at hp hq
      obtain ⟨_, ⟨ha, rfl⟩, hb, _⟩ := hp
      obtain ⟨_, ⟨hc, rfl⟩, hd, _⟩ := hq
      obtain ⟨rfl, rfl⟩ := split_unique hh ha hc hb hd he
      rfl
    · intro f hf
      obtain ⟨hm, hd⟩ := mem_slice.mp hf
      obtain ⟨a, b, ha, hb, rfl⟩ := split_exists hh hm
      rw [(ha.pow h).natDegree_mul hb.1, natDegree_pow, mul_comm h, ← add_assoc] at hd
      refine ⟨⟨a.natDegree, a, b⟩, ?_, rfl⟩
      simp only [Finset.mem_sigma, s, Finset.mem_product, Finset.mem_range, mem_fixedDegreeMonic,
        mem_free]
      refine ⟨?_, ⟨ha, trivial⟩, hb, hd⟩
      by_contra! hle
      have := Nat.mul_le_mul_right h hle
      omega
  rw [← eq, Finset.card_sigma]
  simp only [s, Finset.card_product, card_fixedDegreeMonic]

-- Removing the zeroth term leaves the same sum shifted by `h` and multiplied by `q`.
private theorem free_card (F : Type*) [Field F] [Fintype F] [DecidableEq F] (hh : 0 < h)
    (n t : ℕ) :
    (slice F n t).card = Fintype.card F * (slice F n (t + h)).card + (free F h n t).card := by
  have hr := Nat.le_mul_of_pos_right (n + 1) hh
  rw [split_card F hh n t (n + 1 + 1) (by rw [add_mul, one_mul]; omega),
    split_card F hh n (t + h) (n + 1) (by omega), Finset.sum_range_succ', Finset.mul_sum]
  simp only [zero_mul, add_zero, pow_zero, one_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pow_succ', mul_assoc, add_mul, one_mul, add_comm (i * h), add_assoc]

private noncomputable def avoid (P : F[X]) (h n t : ℕ) : Finset F[X] :=
  (free F h n t).filter (fun f => (normalizedFactors f).count P = 0)

omit [Fintype F] in
private theorem count_mul (hp : P ∈ monicIrreducible F) (hf : f.Monic) (j : ℕ) (Q : F[X]) :
    (normalizedFactors (P ^ j * f)).count Q =
      (if P = Q then j else 0) + (normalizedFactors f).count Q := by
  rw [normalizedFactors_mul (hp.1.pow j).ne_zero hf.ne_zero, hp.2.normalizedFactors_pow,
    hp.1.normalize_eq_self, Multiset.count_add, Multiset.count_replicate]

private theorem exact_card (hp : P ∈ monicIrreducible F) (hk : k < h) (n t : ℕ) :
    ((free F h n t).filter (fun f => (normalizedFactors f).count P = k)).card =
      (avoid P h n (t + k * P.natDegree)).card := by
  symm
  refine Finset.card_bij (fun f _ => P ^ k * f) ?_ ?_ ?_
  · intro f hf
    rw [avoid, Finset.mem_filter, mem_free] at hf
    obtain ⟨⟨hf, hd⟩, hz⟩ := hf
    have hm := (hp.1.pow k).mul hf.1
    rw [Finset.mem_filter, mem_free, count_mul hp hf.1, ite_eq_left rfl, hz, add_zero,
      (hp.1.pow k).natDegree_mul hf.1, natDegree_pow, ← add_assoc]
    refine ⟨⟨⟨hm, ?_⟩, hd⟩, rfl⟩
    intro Q hQ
    rw [pow_dvd hQ hm, count_mul hp hf.1]
    split
    · subst Q
      simpa [hz] using hk.not_ge
    · simpa using (count_lt hf (Nat.zero_lt_of_lt hk) Q).not_ge
  · exact fun _ _ _ _ he => mul_left_cancel₀ (hp.1.pow k).ne_zero he
  · intro b hb
    rw [Finset.mem_filter, mem_free] at hb
    obtain ⟨⟨hb, hd⟩, he⟩ := hb
    obtain ⟨a, rfl⟩ := (pow_dvd hp hb.1 k).mpr he.ge
    have ha := (hp.1.pow k).of_mul_monic_left hb.1
    rw [(hp.1.pow k).natDegree_mul ha, natDegree_pow, ← add_assoc] at hd
    rw [count_mul hp ha, ite_eq_left rfl] at he
    refine ⟨a, ?_, rfl⟩
    rw [avoid, Finset.mem_filter, mem_free]
    exact ⟨⟨⟨ha, fun Q hQ hdiv => hb.2 Q hQ (dvd_mul_of_dvd_right hdiv _)⟩, hd⟩, by omega⟩

private theorem partition_card (hp : P ∈ monicIrreducible F) (hh : 0 < h) (n t : ℕ) :
    (free F h n t).card = ∑ j ∈ Finset.range h, (avoid P h n (t + j * P.natDegree)).card := by
  let v (f : F[X]) := (normalizedFactors f).count P
  have hsub : ∀ f ∈ free F h n t, v f ∈ Finset.range h := fun f hf =>
    Finset.mem_range.mpr (count_lt (mem_free.mp hf).1 hh _)
  rw [← Finset.filter_true_of_mem hsub, ← Finset.sum_card_fiberwise_eq_card_filter]
  exact Finset.sum_congr rfl fun j hj => exact_card hp (Finset.mem_range.mp hj) n t

-- Subtract the two partitions one prime degree apart: only their endpoints survive.
private theorem recurrence (hp : P ∈ monicIrreducible F) (hh : 0 < h) (n t : ℕ) :
    ((avoid P h n t).card : ℝ) = (free F h n t).card -
      ((free F h n (t + P.natDegree)).card : ℝ) + (avoid P h n (t + h * P.natDegree)).card := by
  let c (i : ℕ) := (avoid P h n (t + i * P.natDegree)).card
  have e : (free F h n t).card + c h = (free F h n (t + P.natDegree)).card + c 0 := by
    rw [partition_card hp hh, partition_card hp hh, ← Finset.sum_range_succ c,
      Finset.sum_range_succ']
    simp only [c, Nat.succ_mul, add_assoc, add_comm P.natDegree]
  simp only [c, zero_mul, add_zero] at e
  have er := congrArg Nat.cast (α := ℕ) (β := ℝ) e
  push_cast at er
  linarith

omit [Fintype F] in
private theorem omega_hasSum (hk : 0 < k) (hf : f.Monic) :
    HasSum (fun p : monicIrreducible F =>
      if (normalizedFactors f).count p.val = k then (1 : ℝ) else 0) (omegaMult F k f : ℝ) := by
  cases Subsingleton.elim (inferInstance : DecidableEq F)
    (fun a b => Classical.propDecidable (a = b))
  classical
  let s := (normalizedFactors f).toFinset
  let u := s.attach.image fun p => (⟨p.val, factor_mem (Multiset.mem_toFinset.mp p.property)⟩ :
    monicIrreducible F)
  have hu (p : monicIrreducible F) : p ∈ u ↔ p.val ∈ s := by
    simp only [u, Finset.mem_image, Finset.mem_attach, true_and]
    exact ⟨fun ⟨a, e⟩ => (congrArg Subtype.val e) ▸ a.property, fun hp => ⟨⟨_, hp⟩, rfl⟩⟩
  have he : omegaMult F k f = (u.filter fun p => (normalizedFactors f).count p.val = k).card := by
    unfold omegaMult
    rw [ite_eq_right hf.ne_zero]
    symm
    refine Finset.card_bij (fun p _ => p.val) ?_ (fun _ _ _ _ e => Subtype.ext e) ?_
    · intro p hp
      rw [Finset.mem_filter, hu] at hp
      exact Finset.mem_filter.mpr hp
    · intro p hp
      obtain ⟨hm, hc⟩ := Finset.mem_filter.mp hp
      refine ⟨⟨p, factor_mem (Multiset.mem_toFinset.mp hm)⟩, ?_, rfl⟩
      rw [Finset.mem_filter, hu]
      exact ⟨hm, hc⟩
  rw [he, Finset.card_filter]
  push_cast
  apply hasSum_sum_of_ne_finset_zero
  intro p hp
  simp only [hu, s, Multiset.mem_toFinset] at hp
  simp [Multiset.count_eq_zero_of_notMem hp, hk.ne]

private theorem total_hasSum (hk : 0 < k) (hkh : k < h) (n : ℕ) :
    HasSum (fun p : monicIrreducible F => ((avoid p.val h n (k * p.val.natDegree)).card : ℝ))
      (∑ f ∈ free F h n 0, (omegaMult F k f : ℝ)) := by
  have hs := hasSum_sum (s := free F h n 0) (fun f hf => omega_hasSum hk (mem_free.mp hf).1.1)
  apply hs.congr_fun
  intro p
  have he := exact_card p.property hkh n 0
  rw [zero_add] at he
  rw [← he, Finset.card_filter]
  push_cast
  rfl

private noncomputable def mass (q : ℝ) (n t : ℕ) : ℝ := q ^ n / q ^ t

private noncomputable def density (q : ℝ) (h : ℕ) : ℝ := 1 - q / q ^ h

private noncomputable def localFactor (x : ℝ) (h : ℕ) : ℝ := (1 - 1 / x) / (1 - 1 / x ^ h)

variable {q x : ℝ}

private theorem density_bounds (hq : 1 < q) (hh : 1 < h) :
    0 < density q h ∧ density q h ≤ 1 := by
  have hq0 : 0 < q := by linarith
  have hpow : q < q ^ h := by simpa using pow_lt_pow_right₀ hq hh
  unfold density
  constructor
  · exact sub_pos.mpr ((div_lt_one (by positivity)).mpr hpow)
  · exact sub_le_self _ (by positivity)

private theorem local_bounds (hx : 1 < x) (hh : 0 < h) :
    0 ≤ localFactor x h ∧ localFactor x h ≤ 1 := by
  have hx0 : 0 < x := by linarith
  have hd : 0 < 1 - 1 / x ^ h :=
    sub_pos.mpr ((div_lt_one (by positivity)).mpr (one_lt_pow₀ hx hh.ne'))
  unfold localFactor
  constructor
  · exact div_nonneg (sub_nonneg.mpr ((div_le_one hx0).mpr hx.le)) hd.le
  · rw [div_le_iff₀ hd, one_mul, sub_le_sub_iff_left]
    exact one_div_le_one_div_of_le hx0 (by simpa using pow_le_pow_right₀ hx.le hh)

private theorem mass_bound (hq : 1 < q) (ht : n ≤ t + h) : mass q n t ≤ q ^ h := by
  have hq0 : 0 < q := by linarith
  rw [mass, div_le_iff₀ (by positivity), ← pow_add, add_comm h]
  exact pow_le_pow_right₀ hq.le ht

private theorem free_main (hh : 0 < h) (ht : t + h ≤ n) :
    ((free F h n t).card : ℝ) = mass (Fintype.card F) n t * density (Fintype.card F) h := by
  have hq : 0 < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.card_pos
  have eq := congrArg (Nat.cast : ℕ → ℝ) (free_card F hh n t)
  rw [slice, slice, ite_eq_left (by omega : t ≤ n), ite_eq_left ht, card_fixedDegreeMonic,
    card_fixedDegreeMonic] at eq
  push_cast at eq
  rw [eq_sub_iff_add_eq'.mpr eq.symm, mass, density]
  rw [div_eq_of_eq_mul (by positivity) (by rw [← pow_add, Nat.sub_add_cancel (by omega : t ≤ n)] :
    (Fintype.card F : ℝ) ^ n = (Fintype.card F : ℝ) ^ (n - t) * (Fintype.card F : ℝ) ^ t)]
  rw [show n - t = n - (t + h) + h by omega, pow_add]
  field_simp

private theorem free_le (n t : ℕ) :
    ((free F h n t).card : ℝ) ≤ mass (Fintype.card F) n t := by
  have hq : 0 < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.card_pos
  classical
  refine le_trans (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))) ?_
  unfold slice mass
  split
  · rw [card_fixedDegreeMonic, Nat.cast_pow, le_div_iff₀ (by positivity), ← pow_add,
      Nat.sub_add_cancel (by assumption)]
  · simp only [Finset.card_empty, Nat.cast_zero]
    positivity

private theorem free_error (hq : 1 < (Fintype.card F : ℝ)) (hh : 1 < h) (n t : ℕ) :
    |((free F h n t).card : ℝ) - mass (Fintype.card F) n t * density (Fintype.card F) h| ≤
      (Fintype.card F : ℝ) ^ h := by
  by_cases ht : t + h ≤ n
  · rw [free_main (by omega) ht, sub_self, abs_zero]
    positivity
  have hm := mass_bound hq (le_of_not_ge ht)
  obtain ⟨ha, hb⟩ := density_bounds hq hh
  have h0 : 0 ≤ mass (Fintype.card F) n t := by unfold mass; positivity
  exact abs_sub_le_iff.mpr ⟨(sub_le_self _ (mul_nonneg h0 ha.le)).trans
    ((free_le n t).trans hm), (sub_le_self _ (Nat.cast_nonneg _)).trans
    ((mul_le_of_le_one_right h0 hb).trans hm)⟩

private theorem local_main (hq : 1 < q) (hh : 0 < h) {d : ℕ} (hd : 0 < d) (n t : ℕ) :
    mass q n t * density q h * localFactor (q ^ d) h =
      mass q n t * density q h - mass q n (t + d) * density q h +
        mass q n (t + h * d) * density q h * localFactor (q ^ d) h := by
  have hq0 : 0 < q := by linarith
  have hx := one_lt_pow₀ hq hd.ne'
  have hd' : 0 < 1 - 1 / (q ^ d) ^ h :=
    sub_pos.mpr ((div_lt_one (by positivity)).mpr (one_lt_pow₀ hx hh.ne'))
  have he : localFactor (q ^ d) h * (1 - 1 / (q ^ d) ^ h) = 1 - 1 / q ^ d :=
    div_mul_cancel₀ _ hd'.ne'
  unfold mass
  rw [pow_add, pow_add, mul_comm h d, pow_mul]
  linear_combination (norm := ring) (q ^ n / q ^ t * density q h) * he

-- The error repeats after a shift of `h * deg P` until one of the two free counts
-- reaches the boundary, where the remaining terms are bounded independently of `P`.
private theorem avoid_error (hp : P ∈ monicIrreducible F) (hh : 1 < h) (n t : ℕ) :
    |((avoid P h n t).card : ℝ) - mass (Fintype.card F) n t * density (Fintype.card F) h *
      localFactor ((Fintype.card F : ℝ) ^ P.natDegree) h| ≤ 3 * (Fintype.card F : ℝ) ^ h := by
  have hq : 1 < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.one_lt_card (α := F)
  have hd := hp.2.natDegree_pos
  have hh0 : 0 < h := by omega
  have hle := Nat.le_mul_of_pos_left P.natDegree hh0
  induction t using WellFounded.induction (measure (fun t : ℕ => n - t)).wf with
  | h t ih =>
    rw [recurrence hp hh0, local_main hq hh0 hd, add_sub_add_comm, sub_sub_sub_comm]
    by_cases ht : t + h * P.natDegree + h ≤ n
    · rw [free_main hh0 (by omega : t + h ≤ n),
        free_main hh0 (by omega : t + P.natDegree + h ≤ n), sub_self, sub_self, sub_zero, zero_add]
      exact ih (t + h * P.natDegree) (show n - (t + h * P.natDegree) < n - t by omega)
    refine (abs_add_le _ _).trans ?_
    rw [show (3 : ℝ) = 1 + 1 + 1 by norm_num, add_mul, add_mul, one_mul]
    refine add_le_add ((abs_sub _ _).trans (add_le_add (free_error hq hh _ _)
      (free_error hq hh _ _))) ?_
    have hm := mass_bound hq (le_of_not_ge ht)
    obtain ⟨ha, hb⟩ := density_bounds hq hh
    obtain ⟨hc, he⟩ := local_bounds (one_lt_pow₀ hq hd.ne') hh0
    have h0 : 0 ≤ mass (Fintype.card F) n (t + h * P.natDegree) := by unfold mass; positivity
    refine abs_sub_le_iff.mpr ⟨(sub_le_self _ (by positivity)).trans ?_,
      (sub_le_self _ (Nat.cast_nonneg _)).trans ?_⟩
    · exact (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))).trans
        ((free_le _ _).trans hm)
    · exact (mul_le_of_le_one_right (by positivity) he).trans
        ((mul_le_of_le_one_right h0 hb).trans hm)

-- Interpolate the uniform error with the trivial bound past the degree cut-off.
private theorem interpolated (hp : P ∈ monicIrreducible F) (hh : 1 < h) {s : ℝ}
    (hs : 0 ≤ s) (hs' : s ≤ 1) (n t : ℕ) :
    |((avoid P h n t).card : ℝ) - mass (Fintype.card F) n t * density (Fintype.card F) h *
      localFactor ((Fintype.card F : ℝ) ^ P.natDegree) h| ≤
      3 * (Fintype.card F : ℝ) ^ h * (Fintype.card F : ℝ) ^ (s * (n - (t : ℝ))) := by
  have hq : 1 < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.one_lt_card (α := F)
  have hq0 : 0 < (Fintype.card F : ℝ) := by linarith
  by_cases ht : t ≤ n
  · exact (avoid_error hp hh n t).trans (le_mul_of_one_le_right (by positivity)
      (Real.one_le_rpow hq.le (mul_nonneg hs (sub_nonneg.mpr (by exact_mod_cast ht)))))
  have he : avoid P h n t = ∅ := by simp [avoid, free, slice, ht]
  obtain ⟨ha, hb⟩ := density_bounds hq hh
  obtain ⟨hc, hd⟩ := local_bounds (one_lt_pow₀ hq hp.2.natDegree_pos.ne') (by omega : 0 < h)
  have h0 : 0 ≤ mass (Fintype.card F) n t := by unfold mass; positivity
  rw [he, Finset.card_empty, Nat.cast_zero, zero_sub, abs_neg, abs_of_nonneg (by positivity)]
  refine (mul_le_of_le_one_right (by positivity) hd).trans ?_
  refine (mul_le_of_le_one_right h0 hb).trans (le_trans ?_ (le_mul_of_one_le_left
    (by positivity) (by linarith [one_le_pow₀ hq.le (n := h)])))
  have hn : (n : ℝ) ≤ t := by exact_mod_cast (le_of_not_ge ht)
  rw [mass, ← Real.rpow_natCast, ← Real.rpow_natCast _ t, ← Real.rpow_sub hq0]
  exact Real.rpow_le_rpow_of_exponent_le hq.le (by nlinarith)

private theorem summable_degree (F : Type*) [Field F] [Fintype F]
    {r : ℝ} (hr : 0 ≤ r) (hrq : Fintype.card F * r < 1) :
    Summable (fun p : monicIrreducible F => r ^ p.val.natDegree) := by
  classical
  have hs := summable_geometric_of_lt_one (by positivity) hrq
  refine summable_of_sum_le (fun p => pow_nonneg hr _)
    (c := ∑' i : ℕ, ((Fintype.card F : ℝ) * r) ^ i) ?_
  intro u
  let deg (p : monicIrreducible F) := p.val.natDegree
  rw [← Finset.sum_fiberwise_of_maps_to (s := u) (g := deg)
    (fun _ hp => Finset.mem_image_of_mem deg hp)]
  refine le_trans (Finset.sum_le_sum ?_) (hs.sum_le_tsum _ (fun _ _ => by positivity))
  intro d _
  have hc : (u.filter fun p => deg p = d).card ≤ (fixedDegreeMonic F d).card := by
    refine Finset.card_le_card_of_injOn Subtype.val ?_ Subtype.val_injective.injOn
    intro p hp
    exact mem_fixedDegreeMonic.mpr ⟨p.property.1, (Finset.mem_filter.mp hp).2⟩
  rw [card_fixedDegreeMonic] at hc
  calc
    _ = ∑ _p ∈ u.filter (fun p => deg p = d), r ^ d := by
      refine Finset.sum_congr rfl fun p hp => ?_
      exact congrArg (r ^ ·) (Finset.mem_filter.mp hp).2
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_pow]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)

private noncomputable def mainTerm (p : monicIrreducible F) (h k : ℕ) : ℝ :=
  polyNorm F p ^ (h - k - 1) * (polyNorm F p - 1) / (polyNorm F p ^ h - 1)

private theorem local_identity (hx : 1 < x) (hkh : k < h) :
    x ^ (h - k - 1) * (x - 1) / (x ^ h - 1) = localFactor x h / x ^ k := by
  have hx0 : 0 < x := by linarith
  have hd := sub_pos.mpr (one_lt_pow₀ hx (by omega : h ≠ 0))
  unfold localFactor
  rw [show 1 - 1 / x ^ h = (x ^ h - 1) / x ^ h by field_simp]
  field_simp
  ring_nf
  rw [← pow_succ', ← pow_add, show h - k - 1 + 1 + k = h by omega]

private theorem prime_bound (p : monicIrreducible F) (hh : 1 < h) (hkh : k < h)
    {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) (n : ℕ) :
    let q : ℝ := Fintype.card F
    ‖((avoid p.val h n (k * p.val.natDegree)).card : ℝ) -
      q ^ n * density q h * mainTerm p h k‖ ≤
      3 * q ^ h * q ^ (s * n) * (q ^ (-(s * k))) ^ p.val.natDegree := by
  intro q
  have hq : 1 < q := by unfold q; exact_mod_cast Fintype.one_lt_card (α := F)
  have hq0 : 0 < q := by linarith
  have he : q ^ n * density q h * mainTerm p h k =
      mass q n (k * p.val.natDegree) * density q h * localFactor (q ^ p.val.natDegree) h := by
    rw [mainTerm, polyNorm_of_ne_zero F p.property.1.ne_zero,
      local_identity (one_lt_pow₀ hq p.property.2.natDegree_pos.ne') hkh, mass,
      mul_comm k, pow_mul]
    ring
  rw [Real.norm_eq_abs, he, mul_assoc (3 * q ^ h), ← Real.rpow_mul_natCast hq0.le,
    ← Real.rpow_add hq0, show s * n + -(s * k) * p.val.natDegree =
      s * (n - ((k * p.val.natDegree : ℕ) : ℝ)) by push_cast; ring]
  exact interpolated p.property hh hs hs' n _

private theorem mean_bound (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (hk : 1 < k) (hkh : k < h) {s : ℝ} (hs : 1 < s * k) (hs' : s ≤ 1) (hn : h ≤ n) :
    let q : ℝ := Fintype.card F
    ‖hFreeMoment F h k 1 n - hFreeOmegaMultSum F h k‖ ≤
      (3 * q ^ h / density q h * ∑' p : monicIrreducible F, (q ^ (-(s * k))) ^ p.val.natDegree) *
        q ^ (s * n - n) := by
  intro q
  have hq : 1 < q := by unfold q; exact_mod_cast Fintype.one_lt_card (α := F)
  have hq0 : 0 < q := by linarith
  have hh := hk.trans hkh
  have hk0 : 0 < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hs0 : 0 ≤ s := by nlinarith
  let D := q ^ n * density q h
  have hD : 0 < D := mul_pos (by positivity) (density_bounds hq hh).1
  let a (p : monicIrreducible F) := ((avoid p.val h n (k * p.val.natDegree)).card : ℝ)
  let e (p : monicIrreducible F) := a p - D * mainTerm p h k
  let w (p : monicIrreducible F) := (q ^ (-(s * k))) ^ p.val.natDegree
  have hw : Summable w := by
    apply summable_degree F (by positivity)
    change q * q ^ (-(s * k)) < 1
    rw [Real.rpow_neg hq0.le, ← div_eq_mul_inv, div_lt_one (by positivity)]
    simpa using Real.rpow_lt_rpow_of_exponent_lt hq hs
  have hmajor := hw.mul_left (3 * q ^ h * q ^ (s * n))
  have hbound : ∀ p, ‖e p‖ ≤ 3 * q ^ h * q ^ (s * n) * w p :=
    fun p => prime_bound p hh hkh hs0 hs' n
  have hes : Summable e := hmajor.of_norm_bounded hbound
  have hen : Summable (fun p => ‖e p‖) := hmajor.of_norm_bounded (fun p => by
    rw [norm_norm]; exact hbound p)
  have ha := total_hasSum (by omega : 0 < k) hkh n (F := F)
  -- Subtract the summable errors from the finite counts to get convergence of the
  -- main series as well as its value.
  have hm : hFreeOmegaMultSum F h k =
      ((∑ f ∈ free F h n 0, (omegaMult F k f : ℝ)) - ∑' p, e p) / D := by
    apply HasSum.tsum_eq
    apply ((ha.sub hes.hasSum).div_const D).congr_fun
    intro p
    change mainTerm p h k = (a p - (a p - D * mainTerm p h k)) / D
    rw [sub_sub_cancel, mul_div_cancel_left₀ _ hD.ne']
  have hc : ((free F h n 0).card : ℝ) = D := by
    rw [free_main (by omega) (by omega), mass, pow_zero, div_one]
  have hm' : hFreeMoment F h k 1 n = (∑ f ∈ free F h n 0, (omegaMult F k f : ℝ)) / D := by
    rw [← hc]
    classical
    simp [hFreeMoment, free, slice]
  rw [hm', hm, ← sub_div, sub_sub_cancel, norm_div, Real.norm_of_nonneg hD.le]
  refine (div_le_div_of_nonneg_right ((norm_tsum_le_tsum_norm hen).trans
    (hen.tsum_le_tsum hbound hmajor)) hD.le).trans ?_
  rw [tsum_mul_left, Real.rpow_sub hq0, Real.rpow_natCast]
  unfold D w
  exact le_of_eq (by ring)

end HFreeMean

open HFreeMean

/-- **Mean of $\omega_k$ over $h$-free polynomials.** Let $F$ be a finite field with $q$ elements,
let $h, k$ be natural numbers with $1 < k < h$, and let $\varepsilon > 0$. Write $S_h \cap M_n$ for
the set of monic polynomials $f$ of degree $n$ over $F$ that are $h$-free (no $P^h$ with $P$ monic
irreducible divides $f$), and $\omega_k(f)$ for the number of monic irreducible $P$ that divide $f$
exactly $k$ times. For monic irreducible $P$ put $|P| = q^{\deg P}$ and
$a_P = |P|^{h-k-1}(|P| - 1)/(|P|^h - 1)$, and let $S_{h,k} = \sum_P a_P$, the sum over monic
irreducible $P$. Then, as $n \to \infty$, the mean of $\omega_k$ over
$S_h \cap M_n$ is $S_{h,k} + O(q^{n/k - n + \varepsilon n})$.

Source: Juan Arévalo Gómez and Matilde Lalín, *Prime Factors with Given Multiplicity in
h-Free and h-Full Polynomials over Function Fields*, INTEGERS 25 (2025), Article A9,
Theorem 3, Equation (6) (`integers-2025-A9-thm-3`). -/
public theorem omegaMult_hFree_mean_asymptotic
    (F : Type*) [Field F] [Fintype F] [DecidableEq F] (h k : ℕ) (hk : 1 < k) (hkh : k < h)
    (ε : ℝ) (hε : 0 < ε) :
    (fun n : ℕ => hFreeMoment F h k 1 n - hFreeOmegaMultSum F h k)
      =O[atTop] (fun n : ℕ => (Fintype.card F : ℝ) ^ ((n : ℝ) / k - n + ε * n)) := by
  let q : ℝ := Fintype.card F
  have hq : 1 < q := by unfold q; exact_mod_cast Fintype.one_lt_card (α := F)
  have hq0 : 0 < q := by linarith
  have hk' : 1 < (k : ℝ) := by exact_mod_cast hk
  have hk0 : 0 < (k : ℝ) := by linarith
  let s := min (1 / (k : ℝ) + ε) 1
  have hs : 1 < s * k := by
    rw [← div_lt_iff₀ hk0]
    exact lt_min (by linarith) ((div_lt_one hk0).mpr hk')
  have hd := (density_bounds hq (hk.trans hkh)).1
  refine Asymptotics.IsBigO.of_bound (3 * q ^ h / density q h *
    ∑' p : monicIrreducible F, (q ^ (-(s * k))) ^ p.val.natDegree) ?_
  filter_upwards [eventually_ge_atTop h] with n hn
  refine (mean_bound F hk hkh hs (min_le_right _ _) hn).trans ?_
  rw [Real.norm_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq.le ?_)
    (mul_nonneg (by positivity) (tsum_nonneg fun _ => by positivity))
  have he : s ≤ 1 / (k : ℝ) + ε := min_le_left _ _
  calc
    _ ≤ (1 / (k : ℝ) + ε) * n - n := by gcongr
    _ = _ := by ring

open scoped Classical in
/--
**Counting $\ell$-free polynomials coprime to an irreducible.** Let $F$ be a finite field with
$q$ elements, let $\ell \ge 2$ and let $d$ be a natural number. Call a monic polynomial over $F$
$\ell$-free if it is divisible by the $\ell$-th power of no monic irreducible polynomial. There is a
constant $C \ge 0$ such that for every monic irreducible polynomial $P$ over $F$ of degree $d$,
with $|P| = q^{d}$, and every natural number $n$, the number $N$ of $\ell$-free monic polynomials
of degree $n$ over $F$ that are coprime to $P$ satisfies
$$\left| N - \frac{q^n (1 - q^{1-\ell})(1 - |P|^{-1})}{1 - |P|^{-\ell}} \right| \le C.$$
So $C$ depends on $F$, $\ell$ and $d$ but not on $P$ or $n$.

The source states the lemma for $\ell > 0$. The factor $1 - q^{1-\ell}$ equals $1/\zeta_q(\ell)$,
where $\zeta_q(s) = 1/(1 - q^{1-s})$ is the zeta function of the polynomial ring over $F$; it has
a pole at $s = 1$, so the statement here assumes $\ell \ge 2$.
Source: Juan Arévalo Gómez and Matilde Lalín, *Prime Factors with Given Multiplicity in
h-Free and h-Full Polynomials over Function Fields*, INTEGERS 25 (2025), Article A9,
Lemma 3.
-/
public theorem card_hFree_coprime_irreducible_asymptotic
    (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (ℓ : ℕ) (hℓ : 2 ≤ ℓ) (d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ P ∈ monicIrreducible F, P.natDegree = d → ∀ n : ℕ,
      |(((fixedDegreeMonic F n).filter fun f =>
          f ∈ hFree F ℓ ∧ IsCoprime f P).card : ℝ) -
        ((Fintype.card F : ℝ) ^ n *
          (1 - (Fintype.card F : ℝ) ^ (1 - (ℓ : ℤ))) *
          (1 - ((Fintype.card F : ℝ) ^ P.natDegree)⁻¹) /
          (1 - (((Fintype.card F : ℝ) ^ P.natDegree) ^ ℓ)⁻¹))| ≤ C := by
  refine ⟨3 * (Fintype.card F : ℝ) ^ ℓ, by positivity, ?_⟩
  intro P hP _ n
  have hcount : ((fixedDegreeMonic F n).filter fun f => f ∈ hFree F ℓ ∧ IsCoprime f P) =
      avoid P ℓ n 0 := by
    rw [avoid, free, slice, ite_eq_left (Nat.zero_le n), Nat.sub_zero, Finset.filter_filter]
    apply Finset.filter_congr
    intro f hf
    refine and_congr_right fun _ => ?_
    have hdvd := pow_dvd hP (mem_fixedDegreeMonic.mp hf).1 1
    rw [pow_one] at hdvd
    rw [isCoprime_comm, hP.2.coprime_iff_not_dvd, hdvd]
    omega
  have hq : (Fintype.card F : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [hcount, zpow_sub₀ hq, zpow_one, zpow_natCast, mul_div_assoc]
  simpa only [mass, pow_zero, div_one, density, localFactor, one_div] using
    avoid_error hP hℓ n 0

end MetaMathlibExt
