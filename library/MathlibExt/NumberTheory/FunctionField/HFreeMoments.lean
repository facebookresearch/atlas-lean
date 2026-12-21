/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.FunctionField.Multiplicity
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
import MathlibExt.NumberTheory.BFreeDirichletConvolutionFqTBFreeDivisorSumOneIsBigO

/-!
# Second moments of prime multiplicities on h-free polynomials

For a finite set of primes, impose the `h`-free condition and count multiplicities only
at those primes. Inserting `p` discards multiples of `p ^ h` and increments the count on
multiples of `p ^ k` that are not multiples of `p ^ (k + 1)`. Each restriction to multiples
shifts the degree, since the old weights are unchanged by multiplication by `p`.

For `q ^ (1 / k) < r < q`, a shift by `d` discounts the error bound `B * r ^ n` by `r ^ (-d)`.
The resulting factors in `finiteSieve` have bounded product, so we can take the limit over
finite sets of primes before dividing the second moment sum by the count.
-/

open Filter Polynomial UniqueFactorizationMonoid

namespace MetaMathlibExt

attribute [local instance] Classical.propDecidable

@[expose] public section

/-- **Squared prime sum for multiplicity $k$ on $h$-free polynomials.** Let $F$ be a finite field
with $q$ elements and let $h$, $k$ be natural numbers. For a monic irreducible polynomial $P$
over $F$ write $|P| = q^{\deg P}$ and $a_P = |P|^{\max(h-k-1,\,0)} (|P| - 1)/(|P|^h - 1)$, read
as $0$ when the denominator vanishes (only when $h = 0$). The squared prime sum is the real
number $\sum_P a_P^2$, the sum over all monic irreducible $P$, taken to be $0$ when the series
does not converge absolutely.

Source: Juan Arévalo Gómez and Matilde Lalín, *Prime Factors with Given Multiplicity in
h-Free and h-Full Polynomials over Function Fields*, INTEGERS 25 (2025), Article A9,
Theorem 3. -/
public noncomputable def hFreeOmegaMultSqSum (F : Type*) [Field F] [Fintype F] (h k : ℕ) : ℝ :=
  ∑' P : monicIrreducible F,
    (polyNorm F P ^ (h - k - 1) * (polyNorm F P - 1) / (polyNorm F P ^ h - 1)) ^ 2

end

namespace HFreeSieve

noncomputable section

variable {F : Type*} [Field F]

private abbrev Pr (F : Type*) [Field F] := ↥(monicIrreducible F)

private abbrev exactPower (k : ℕ) (p : Pr F) (f : F[X]) : Prop :=
  p.val ^ k ∣ f ∧ ¬p.val ^ (k + 1) ∣ f

private def weight (h k : ℕ) (s : Finset (Pr F)) (j : ℕ) (f : F[X]) : ℝ :=
  if ∀ p ∈ s, ¬p.val ^ h ∣ f then ((s.filter fun p => exactPower k p f).card : ℝ) ^ j else 0

private def cut (u : F[X]) (w : F[X] → ℝ) (f : F[X]) : ℝ := if u ∣ f then w f else 0

variable {h k : ℕ} {s : Finset (Pr F)} {p : Pr F}

private lemma invariant (hp : p ∉ s) (h k j m : ℕ) (f : F[X]) :
    weight h k s j (p.val ^ m * f) = weight h k s j f := by
  have hd (b : Pr F) (hb : b ∈ s) (e : ℕ) :
      b.val ^ e ∣ p.val ^ m * f ↔ b.val ^ e ∣ f := by
    have hc : IsCoprime b.val p.val := by
      apply b.property.2.coprime_iff_not_dvd.mpr
      intro hbp
      have he := (b.property.2.associated_of_dvd p.property.2 hbp)
      exact hp ((Subtype.ext (eq_of_monic_of_associated b.property.1 p.property.1 he) : b = p) ▸ hb)
    exact ⟨hc.pow.dvd_of_dvd_mul_left, fun h => dvd_mul_of_dvd_right h _⟩
  unfold weight exactPower
  have he : (∀ b ∈ s, ¬b.val ^ h ∣ p.val ^ m * f) ↔ ∀ b ∈ s, ¬b.val ^ h ∣ f :=
    forall_congr' fun b => forall_congr' fun hb => not_congr (hd b hb h)
  simp only [he]
  split
  · congr 2
    apply congrArg Finset.card
    exact Finset.filter_congr fun b hb => and_congr (hd b hb k) (not_congr (hd b hb (k + 1)))
  · rfl

private lemma insert_weight [DecidableEq F] (hp : p ∉ s) (hkh : k < h) (j : ℕ) (v : F[X] → ℝ)
    (hv : ∀ f, v f = if ∀ b ∈ s, ¬b.val ^ h ∣ f then
      let x : ℝ := (s.filter fun b => exactPower k b f).card
      (x + 1) ^ j - x ^ j else 0) :
    weight h k (insert p s) j = weight h k s j - cut (p.val ^ h) (weight h k s j) +
      (cut (p.val ^ k) v - cut (p.val ^ (k + 1)) v) := by
  funext f
  simp only [Pi.add_apply, Pi.sub_apply, cut, hv, weight, Finset.forall_mem_insert,
    exactPower]
  rw [Finset.filter_insert]
  have ha : p.val ^ h ∣ f → p.val ^ (k + 1) ∣ f := dvd_trans (pow_dvd_pow _ hkh)
  have hb : p.val ^ (k + 1) ∣ f → p.val ^ k ∣ f := dvd_trans (pow_dvd_pow _ (Nat.le_succ k))
  have hn : p ∉ s.filter (fun b => b.val ^ k ∣ f ∧ ¬b.val ^ (k + 1) ∣ f) :=
    fun hm => hp (Finset.mem_filter.mp hm).1
  by_cases hc : ∀ b ∈ s, ¬b.val ^ h ∣ f
  · simp only [eq_true hc, and_true, ite_true]
    by_cases hh : p.val ^ h ∣ f
    · simp [hh, ha hh, hb (ha hh)]
    by_cases hl : p.val ^ (k + 1) ∣ f
    · simp [hh, hl, hb hl]
    by_cases hk : p.val ^ k ∣ f <;> simp [hh, hl, hk, hn]
  · simp only [hc, and_false, ite_false, ite_self, sub_zero, add_zero]

variable [Fintype F] [DecidableEq F]

local notation "q" => (Fintype.card F : ℝ)

private lemma slice (n : ℕ) :
    (∀ f : F[X], f ∈ fixedDegreeMonic F n ↔ f.Monic ∧ f.natDegree = n) ∧
      (fixedDegreeMonic F n).card = Fintype.card F ^ n := by
  let e := ((monicEquivDegreeLT (R := F) n).trans (degreeLTEquiv F n).toEquiv).symm
  have he : fixedDegreeMonic F n = Finset.univ.image (fun c => (e c).val) := by
    simp only [fixedDegreeMonic, C_mul_X_pow_eq_monomial]
    rfl
  rw [he]
  constructor
  · intro f
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨c, rfl⟩
      exact (e c).property
    · intro hf
      exact ⟨e.symm ⟨f, hf⟩, by simp⟩
  · rw [Finset.card_image_of_injective _ (show Function.Injective (fun c => (e c).val) from
        Subtype.val_injective.comp e.injective)]
    simp

private lemma cutSum (w : F[X] → ℝ) {u : F[X]} (hu : u.Monic)
    (hw : ∀ f, w (u * f) = w f) (n : ℕ) :
    ∑ f ∈ fixedDegreeMonic F n, cut u w f =
      if u.natDegree ≤ n then ∑ f ∈ fixedDegreeMonic F (n - u.natDegree), w f else 0 := by
  simp only [cut, ← Finset.sum_filter]
  split_ifs with hn
  · symm
    refine Finset.sum_bij (fun g _ => u * g) ?_ ?_ ?_ (fun g _ => (hw g).symm)
    · intro g hg
      obtain ⟨hm, hd⟩ := (slice _).1 g |>.mp hg
      exact Finset.mem_filter.mpr ⟨((slice n).1 _).mpr ⟨hu.mul hm,
        by rw [hu.natDegree_mul hm, hd, Nat.add_sub_of_le hn]⟩, dvd_mul_right _ _⟩
    · exact fun _ _ _ _ => mul_left_cancel₀ hu.ne_zero
    · intro f hf
      obtain ⟨hf, g, rfl⟩ := Finset.mem_filter.mp hf
      obtain ⟨hm, hd⟩ := ((slice n).1 _).mp hf
      have hg := hu.of_mul_monic_left hm
      rw [hu.natDegree_mul hg] at hd
      exact ⟨g, ((slice _).1 _).mpr ⟨hg, by omega⟩, rfl⟩
  · rw [Finset.filter_eq_empty_iff.mpr, Finset.sum_empty]
    intro f hf hd
    obtain ⟨hm, he⟩ := ((slice n).1 f).mp hf
    exact hn (he ▸ natDegree_le_of_dvd hd hm.ne_zero)

-- Keeping a bound on the leading coefficient also controls shifts past degree zero.
private def Approx (r : ℝ) (w : F[X] → ℝ) (a B : ℝ) : Prop :=
  |a| ≤ B ∧ ∀ n : ℕ, |(∑ f ∈ fixedDegreeMonic F n, w f) - q ^ n * a| ≤ r ^ n * B

variable {r a b B D : ℝ} {w v : F[X] → ℝ}

private lemma Approx.add (hw : Approx r w a B) (hv : Approx r v b D) :
    Approx r (w + v) (a + b) (B + D) := by
  refine ⟨(abs_add_le _ _).trans (add_le_add hw.1 hv.1), fun n => ?_⟩
  simp only [Pi.add_apply, Finset.sum_add_distrib, mul_add, add_sub_add_comm]
  exact (abs_add_le _ _).trans (add_le_add (hw.2 n) (hv.2 n))

private lemma Approx.sub (hw : Approx r w a B) (hv : Approx r v b D) :
    Approx r (w - v) (a - b) (B + D) := by
  refine ⟨(abs_sub _ _).trans (add_le_add hw.1 hv.1), fun n => ?_⟩
  simp only [Pi.sub_apply, Finset.sum_sub_distrib, mul_sub, mul_add]
  rw [sub_sub_sub_comm]
  exact (abs_sub _ _).trans (add_le_add (hw.2 n) (hv.2 n))

private lemma Approx.mono (hw : Approx r w a B) (hr : 0 < r) (hBD : B ≤ D) :
    Approx r w a D :=
  ⟨hw.1.trans hBD, fun n => (hw.2 n).trans (by gcongr)⟩

private lemma Approx.shift (hw : Approx r w a B) (hr : 1 ≤ r) (hrq : r ≤ q)
    (p : Pr F) {m : ℕ} (hm : k ≤ m) (hi : ∀ f, w (p.val ^ m * f) = w f) :
    Approx r (cut (p.val ^ m) w) ((q ^ (p.val.natDegree * m))⁻¹ * a)
      ((r ^ (p.val.natDegree * k))⁻¹ * B) := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hq : 0 < q := hr0.trans_le hrq
  have hB := (abs_nonneg _).trans hw.1
  suffices Approx r (cut (p.val ^ m) w) ((q ^ (p.val.natDegree * m))⁻¹ * a)
      ((r ^ (p.val.natDegree * m))⁻¹ * B) from this.mono hr0 (by gcongr)
  let d := p.val.natDegree * m
  constructor
  · rw [abs_mul, abs_of_pos (by positivity : 0 < (q ^ (p.val.natDegree * m))⁻¹)]
    gcongr
    exact hw.1
  intro n
  rw [cutSum _ (p.property.1.pow m) hi, natDegree_pow, Nat.mul_comm m]
  change |(if d ≤ n then _ else _) - q ^ n * ((q ^ d)⁻¹ * a)| ≤ r ^ n * ((r ^ d)⁻¹ * B)
  rw [← mul_assoc, ← mul_assoc]
  split_ifs with hd
  · rw [← pow_sub₀ _ hq.ne' hd, ← pow_sub₀ _ hr0.ne' hd]
    exact hw.2 _
  · rw [zero_sub, abs_neg, abs_mul, abs_of_pos (by positivity : 0 < q ^ n * (q ^ d)⁻¹),
      ← div_eq_mul_inv, ← div_eq_mul_inv, ← inv_div, ← inv_div (r ^ d),
      div_eq_mul_inv (q ^ d), div_eq_mul_inv (r ^ d), ← pow_sub₀ _ hq.ne' (by omega : n ≤ d),
      ← pow_sub₀ _ hr0.ne' (by omega : n ≤ d)]
    gcongr
    exact hw.1

private def survive (h : ℕ) (p : Pr F) : ℝ := 1 - (q ^ (p.val.natDegree * h))⁻¹

private def prob (h k : ℕ) (p : Pr F) : ℝ :=
  polyNorm F p ^ (h - k - 1) * (polyNorm F p - 1) / (polyNorm F p ^ h - 1)

private def cost (r : ℝ) (k : ℕ) (p : Pr F) : ℝ := (r ^ (p.val.natDegree * k))⁻¹

omit [DecidableEq F] in
private lemma localProb (p : Pr F) (hkh : k < h) :
    survive h p * prob h k p = (q ^ (p.val.natDegree * k))⁻¹ -
      (q ^ (p.val.natDegree * (k + 1)))⁻¹ := by
  have hq : 1 < q := by exact_mod_cast Fintype.one_lt_card (α := F)
  have hd : 0 < p.val.natDegree := p.property.2.natDegree_pos
  have hx : 1 < q ^ p.val.natDegree := one_lt_pow₀ hq hd.ne'
  have h0 : 0 < q ^ p.val.natDegree := zero_lt_one.trans hx
  have h1 := sub_pos.mpr (one_lt_pow₀ hx (show h ≠ 0 by omega))
  simp only [survive, prob, polyNorm, ite_eq_right p.property.1.ne_zero, pow_mul]
  have he : (q ^ p.val.natDegree) ^ h = (q ^ p.val.natDegree) ^ (h - k - 1) *
      (q ^ p.val.natDegree) ^ (k + 1) := by rw [← pow_add, show h - k - 1 + (k + 1) = h by omega]
  field_simp
  rw [he, pow_succ]
  ring

-- For j = 0, 1, 2 the increment v is respectively 0, 1, 2x + 1 on the old sifted set,
-- so a common bound of 3B suffices. One discarded shift and two increment shifts cost 7B.
private lemma step (hp : p ∉ s) (hkh : k < h) (hr : 1 ≤ r) (hrq : r ≤ q)
    (j : ℕ) (hw : Approx r (weight h k s j) a B) (hv : Approx r v b (B + B + B))
    (hi : ∀ m : ℕ, ∀ f, v (p.val ^ m * f) = v f)
    (he : ∀ f, v f = if ∀ b ∈ s, ¬b.val ^ h ∣ f then
      let x : ℝ := (s.filter fun b => exactPower k b f).card
      (x + 1) ^ j - x ^ j else 0) :
    Approx r (weight h k (insert p s) j) (survive h p * (a + prob h k p * b))
      ((1 + 7 * cost r k p) * B) := by
  rw [insert_weight hp hkh j v he]
  have h1 := hw.sub (hw.shift hr hrq p hkh.le (invariant hp h k j h))
  have h2 := (hv.shift hr hrq p (le_refl k) (hi k)).sub
    (hv.shift hr hrq p (show k ≤ k + 1 from Nat.le_succ k) (hi (k + 1)))
  convert h1.add h2 using 1
  · rw [mul_add, ← mul_assoc, localProb p hkh]
    unfold survive
    ring
  · unfold cost
    ring

private lemma finiteSieve (hkh : k < h) (hr : 1 ≤ r) (hrq : r ≤ q) (s : Finset (Pr F)) :
    let A := ∏ p ∈ s, survive h p
    let M := ∑ p ∈ s, prob h k p
    let U := ∑ p ∈ s, prob h k p ^ 2
    let E := ∏ p ∈ s, (1 + 7 * cost r k p)
    Approx r (weight h k s 0) A E ∧ Approx r (weight h k s 1) (A * M) E ∧
      Approx r (weight h k s 2) (A * (M ^ 2 - U + M)) E := by
  have hr0 := zero_lt_one.trans_le hr
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.sum_empty]
    refine ⟨⟨by simp, fun n => ?_⟩, ⟨by simp, fun n => ?_⟩, ⟨by simp, fun n => ?_⟩⟩ <;>
      simp [weight, (slice (F := F) n).2, pow_nonneg hr0.le]
  | @insert p s hp ih =>
    simp only [Finset.prod_insert hp, Finset.sum_insert hp]
    obtain ⟨h0, h1, h2⟩ := ih
    let E := ∏ p ∈ s, (1 + 7 * cost r k p)
    have hE : 0 ≤ E := (abs_nonneg _).trans h0.1
    have hz : Approx r (0 : F[X] → ℝ) 0 (E + E + E) := by
      refine ⟨by simpa using (show 0 ≤ E + E + E by positivity), fun n => ?_⟩
      simp only [Pi.zero_apply, Finset.sum_const_zero, mul_zero, sub_zero, abs_zero]
      positivity
    refine ⟨?_, ?_, ?_⟩
    · simpa only [mul_zero, add_zero] using step hp hkh hr hrq 0 h0 hz
        (fun _ _ => rfl) (by intro f; simp)
    · have hv := h0.mono hr0 (show E ≤ E + E + E by linarith)
      convert step hp hkh hr hrq 1 h1 hv (invariant hp h k 0) (by intro f; simp [weight])
        using 1
      ring
    · have hv := (h1.add h1).add h0
      have hi (m : ℕ) (f : F[X]) :
          (weight h k s 1 + weight h k s 1 + weight h k s 0) (p.val ^ m * f) =
            (weight h k s 1 + weight h k s 1 + weight h k s 0) f := by
        simp only [Pi.add_apply, invariant hp]
      convert step hp hkh hr hrq 2 h2 hv hi (by
        intro f
        simp only [Pi.add_apply, weight, pow_one, pow_zero]
        split <;> ring) using 1
      ring

omit [Fintype F] [DecidableEq F] in
private lemma fullWeight (hk : 1 < k) (hkh : k < h) (j : ℕ) {f : F[X]} (hf : f.Monic) :
    ∀ᶠ s : Finset (Pr F) in atTop, weight h k s j f =
      if f ∈ hFree F h then (omegaMult F k f : ℝ) ^ j else 0 := by
  have hmem (p : Pr F) : p.val ∈ (normalizedFactors f).toFinset ↔ p.val ∣ f := by
    rw [Multiset.mem_toFinset, Polynomial.mem_normalizedFactors_iff hf.ne_zero]
    simp only [p.property.1, p.property.2, true_and]
  have hfin : {p : Pr F | p.val ∣ f}.Finite := by
    refine ((Finset.finite_toSet (normalizedFactors f).toFinset).preimage
      Subtype.val_injective.injOn).subset ?_
    intro p hp
    exact (hmem p).mpr hp
  filter_upwards [eventually_ge_atTop hfin.toFinset] with s hs
  have hs' (p : Pr F) (hd : p.val ∣ f) : p ∈ s := hs (hfin.mem_toFinset.mpr hd)
  have he : (∀ p ∈ s, ¬p.val ^ h ∣ f) ↔ f ∈ hFree F h := by
    refine ⟨fun ha => ⟨hf, fun P hP hd => ?_⟩, fun ha p _ => ha.2 _ p.property⟩
    exact ha ⟨P, hP⟩ (hs' _ ((dvd_pow_self P (by omega : h ≠ 0)).trans hd)) hd
  unfold weight
  simp only [he]
  split
  · unfold omegaMult
    rw [ite_eq_right hf.ne_zero]
    congr 2
    refine Finset.card_bij (fun p _ => p.val) ?_ (fun _ _ _ _ => Subtype.ext) ?_
    · intro p hp
      obtain ⟨_, hd, hn⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨(hmem p).mpr ((dvd_pow_self _ (by omega : k ≠ 0)).trans hd),
        count_normalizedFactors_eq p.property.2 p.property.1.normalize_eq_self hd hn⟩
    · intro P hP
      obtain ⟨hm, hc⟩ := Finset.mem_filter.mp hP
      obtain ⟨hi, hmon, hd⟩ := (Polynomial.mem_normalizedFactors_iff hf.ne_zero).mp
        (Multiset.mem_toFinset.mp hm)
      refine ⟨⟨P, hmon, hi⟩, Finset.mem_filter.mpr ⟨hs' _ hd, ?_⟩, rfl⟩
      apply emultiplicity_eq_coe.mp
      rw [emultiplicity_eq_count_normalizedFactors hi hf.ne_zero, hmon.normalize_eq_self, hc]
  · rfl

omit [DecidableEq F] in
private lemma summableCost {t : ℝ} (ht : 1 < t * k) :
    Summable (cost (F := F) (q ^ t) k) := by
  have hq : 0 < q := by positivity
  let i : Pr F → {f : F[X] // f.Monic} := fun p => ⟨p.val, p.property.1⟩
  have hi : Function.Injective i := fun _ _ he =>
    Subtype.ext (congrArg (fun f : {f : F[X] // f.Monic} => f.val) he)
  convert (summable_monic_weight (F := F) ht).comp_injective hi using 1
  funext p
  change ((q ^ t) ^ (p.val.natDegree * k))⁻¹ = q ^ (-(t * k) * (p.val.natDegree : ℝ))
  rw [← Real.rpow_mul_natCast hq.le, ← Real.rpow_neg hq.le, Nat.cast_mul]
  congr 1
  ring

omit [DecidableEq F] in
private lemma localBounds (hkh : k < h) (hr : 1 ≤ r) (hrq : r ≤ q) (p : Pr F) :
    0 < survive h p ∧ cost q h p ≤ cost r k p ∧
      0 ≤ prob h k p ∧ prob h k p ≤ cost r k p ∧ cost r k p ≤ 1 := by
  have hq : 1 < q := by exact_mod_cast Fintype.one_lt_card (α := F)
  have hq0 := zero_lt_one.trans hq
  have hr0 := zero_lt_one.trans_le hr
  have hs : 0 < survive h p := by
    apply sub_pos.mpr
    exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ hq (Nat.mul_pos p.property.2.natDegree_pos
      (show 0 < h by omega)).ne')
  refine ⟨hs, ?_, ?_, ?_, ?_⟩
  · unfold cost
    apply (inv_le_inv₀ (by positivity) (by positivity)).mpr
    exact (pow_le_pow_left₀ hr0.le hrq _).trans
      (pow_le_pow_right₀ hq.le (Nat.mul_le_mul_left _ hkh.le))
  · rw [← mul_nonneg_iff_of_pos_left hs, localProb p hkh]
    apply sub_nonneg.mpr
    gcongr
    · exact hq.le
    · omega
  · calc
      prob h k p ≤ (q ^ (p.val.natDegree * k))⁻¹ := by
        apply le_of_mul_le_mul_left _ hs
        rw [localProb p hkh, survive, sub_mul, one_mul, ← mul_inv, ← pow_add]
        apply sub_le_sub_left
        gcongr
        · exact hq.le
        rw [Nat.mul_succ, add_comm (p.val.natDegree * h)]
        gcongr
        exact Nat.le_mul_of_pos_right _ (by omega)
      _ ≤ cost r k p := by unfold cost; gcongr
  · exact inv_le_one_of_one_le₀ (one_le_pow₀ hr)

private lemma passToLimit (hk : 1 < k) (hkh : k < h) (hr : 1 ≤ r)
    (hs : Summable (cost (F := F) r k)) (j : ℕ) (c : Finset (Pr F) → ℝ)
    (hc : Tendsto c atTop (nhds a))
    (hb : ∀ s, Approx r (weight h k s j) (c s) (∏ p ∈ s, (1 + 7 * cost r k p))) (n : ℕ) :
    |(∑ f ∈ (fixedDegreeMonic F n).filter (· ∈ hFree F h), (omegaMult F k f : ℝ) ^ j) -
      q ^ n * a| ≤ r ^ n * Real.exp (∑' p : Pr F, 7 * cost r k p) := by
  have hr0 := zero_lt_one.trans_le hr
  have hpos (p : Pr F) : 0 ≤ 7 * cost r k p := by unfold cost; positivity
  rw [Finset.sum_filter]
  apply le_of_tendsto (tendsto_const_nhds.sub (hc.const_mul (q ^ n))).abs
  have hev : ∀ᶠ s : Finset (Pr F) in atTop, ∀ f ∈ fixedDegreeMonic F n,
      weight h k s j f = if f ∈ hFree F h then (omegaMult F k f : ℝ) ^ j else 0 :=
    (Finset.eventually_all _).mpr fun f hf => fullWeight hk hkh j (((slice n).1 f).mp hf).1
  filter_upwards [hev] with s he
  rw [← Finset.sum_congr rfl he]
  exact ((hb s).2 n).trans (mul_le_mul_of_nonneg_left
    ((Real.prod_one_add_le_exp_sum s hpos).trans (Real.exp_le_exp.mpr
      ((hs.mul_left 7).sum_le_tsum s (fun p _ => hpos p)))) (pow_nonneg hr0.le _))

private lemma estimates (hk : 1 < k) (hkh : k < h) (hr : 1 ≤ r) (hrq : r ≤ q)
    (hs : Summable (cost (F := F) r k)) :
    ∃ A E : ℝ, A ≠ 0 ∧ 0 < E ∧ ∀ n : ℕ,
      let S := (fixedDegreeMonic F n).filter (· ∈ hFree F h)
      let M := hFreeOmegaMultSum F h k
      |(S.card : ℝ) - q ^ n * A| ≤ r ^ n * E ∧
      |(∑ f ∈ S, (omegaMult F k f : ℝ) ^ 2) -
        q ^ n * (A * (M ^ 2 - hFreeOmegaMultSqSum F h k + M))| ≤ r ^ n * E := by
  have hb := localBounds (F := F) hkh hr hrq
  have hp : Summable (prob (F := F) h k) := hs.of_nonneg_of_le
    (fun p => (hb p).2.2.1) (fun p => (hb p).2.2.2.1)
  have hu : Summable (fun p : Pr F => prob h k p ^ 2) := hp.of_nonneg_of_le
    (fun p => sq_nonneg _) fun p => by
      obtain ⟨_, _, h0, h1, h2⟩ := hb p
      exact pow_le_of_le_one h0 (h1.trans h2) (by decide)
  have ha : Summable (fun p : Pr F => ‖-cost q h p‖) := by
    simp only [norm_neg]
    exact (hs.of_nonneg_of_le (g := cost q h) (fun p => by unfold cost; positivity)
      (fun p => (hb p).2.1)).norm
  have ht : Multipliable (survive (F := F) h) := by
    unfold survive
    simpa only [cost, sub_eq_add_neg] using multipliable_one_add_of_summable ha
  have hn : (∏' p : Pr F, survive h p) ≠ 0 := by
    simpa only [survive, cost, sub_eq_add_neg] using
      tprod_one_add_ne_zero_of_summable (fun p => (show 1 + -cost q h p ≠ 0 by
        rw [← sub_eq_add_neg]; exact (hb p).1.ne')) ha
  refine ⟨_, Real.exp (∑' p : Pr F, 7 * cost r k p), hn, Real.exp_pos _, fun n => ?_⟩
  have hA : Tendsto (fun s : Finset (Pr F) => ∏ p ∈ s, survive h p) atTop
      (nhds (∏' p : Pr F, survive h p)) := ht.hasProd
  have hM : Tendsto (fun s : Finset (Pr F) => ∑ p ∈ s, prob h k p) atTop
      (nhds (hFreeOmegaMultSum F h k)) := hp.hasSum
  have hU : Tendsto (fun s : Finset (Pr F) => ∑ p ∈ s, prob h k p ^ 2) atTop
      (nhds (hFreeOmegaMultSqSum F h k)) := hu.hasSum
  constructor
  · simpa using passToLimit hk hkh hr hs 0 _ hA (fun s => (finiteSieve hkh hr hrq s).1) n
  · exact passToLimit hk hkh hr hs 2 _ (hA.mul (((hM.pow 2).sub hU).add hM))
      (fun s => (finiteSieve hkh hr hrq s).2.2) n

private lemma ratioBound {A E x y Q R L : ℝ} (hA : A ≠ 0) (hE : 0 < E)
    (hQ : 0 < Q) (hR : 0 < R) (hx : |x - Q * (A * L)| ≤ R * E)
    (hy : |y - Q * A| ≤ R * E) (hsmall : R / Q * E < |A| / 2) :
    |x / y - L| ≤ ((E * (1 + |L|)) / (|A| / 2)) * (R / Q) := by
  have ha := abs_pos.mpr hA
  have hd : Q * (|A| / 2) ≤ |y| := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hQ] at hsmall
    have ht := abs_sub_abs_le_abs_sub (Q * A) y
    rw [abs_mul, abs_of_pos hQ, abs_sub_comm] at ht
    linarith
  have hy0 : y ≠ 0 := abs_pos.mp (lt_of_lt_of_le (by positivity) hd)
  rw [div_sub' hy0, abs_div]
  calc
    _ ≤ (R * E * (1 + |L|)) / (Q * (|A| / 2)) := by
      refine div_le_div₀ (by positivity) ?_ (by positivity) hd
      calc
        _ = |(x - Q * (A * L)) - (y - Q * A) * L| := by ring_nf
        _ ≤ _ := by
          apply (abs_sub _ _).trans
          rw [abs_mul, mul_add, mul_one]
          exact add_le_add hx (mul_le_mul_of_nonneg_right hy (abs_nonneg _))
    _ = _ := by ring

end
end HFreeSieve

open HFreeSieve

/-- **Second moment of $\omega_k$ over $h$-free polynomials.** Let $F$ be a finite field with $q$
elements, let $h, k$ be natural numbers with $1 < k < h$, and let $\varepsilon > 0$. Write
$S_h \cap M_n$ for the set of monic polynomials $f$ of degree $n$ over $F$ that are $h$-free (no
$P^h$ with $P$ monic irreducible divides $f$), and $\omega_k(f)$ for the number of monic
irreducible $P$ that divide $f$ exactly $k$ times. For monic irreducible $P$ put
$|P| = q^{\deg P}$ and $a_P = |P|^{h-k-1}(|P| - 1)/(|P|^h - 1)$, and let $S_{h,k} = \sum_P a_P$,
the sum over monic irreducible $P$. Then, as $n \to \infty$, the mean of $\omega_k^2$ over
$S_h \cap M_n$ is $S_{h,k}^2 - \sum_P a_P^2 + S_{h,k} + O(q^{n/k - n + \varepsilon n})$.

Source: Juan Arévalo Gómez and Matilde Lalín, *Prime Factors with Given Multiplicity in
h-Free and h-Full Polynomials over Function Fields*, INTEGERS 25 (2025), Article A9,
Theorem 3, Equation (7) (`integers-2025-A9-thm-3`). -/
public theorem omegaMult_hFree_secondMoment_asymptotic
    (F : Type*) [Field F] [Fintype F] [DecidableEq F] (h k : ℕ) (hk : 1 < k) (hkh : k < h)
    (ε : ℝ) (hε : 0 < ε) :
    (fun n : ℕ => hFreeMoment F h k 2 n -
        (hFreeOmegaMultSum F h k ^ 2 - hFreeOmegaMultSqSum F h k + hFreeOmegaMultSum F h k))
      =O[atTop] (fun n : ℕ => (Fintype.card F : ℝ) ^ ((n : ℝ) / k - n + ε * n)) := by
  let Q := (Fintype.card F : ℝ)
  have hQ : 1 < Q := by unfold Q; exact_mod_cast Fintype.one_lt_card (α := F)
  have hQ0 := zero_lt_one.trans hQ
  have hk' : 1 < (k : ℝ) := by exact_mod_cast hk
  have hk0 := zero_lt_one.trans hk'
  have hk1 : 1 / (k : ℝ) < 1 := (div_lt_one hk0).mpr hk'
  obtain ⟨t, ht, htop⟩ := exists_between (lt_min hk1 (show 1 / (k : ℝ) < 1 / k + ε by linarith))
  obtain ⟨ht1, htε⟩ := lt_min_iff.mp htop
  let r := Q ^ t
  have hr : 1 < r := Real.one_lt_rpow hQ (lt_trans (by positivity) ht)
  have hrQ : r < Q := by simpa using Real.rpow_lt_rpow_of_exponent_lt hQ ht1
  have hr0 := zero_lt_one.trans hr
  obtain ⟨A, E, hA, hE, hb⟩ := estimates hk hkh hr.le hrQ.le
    (summableCost (F := F) ((div_lt_iff₀ hk0).mp ht))
  let L := hFreeOmegaMultSum F h k ^ 2 - hFreeOmegaMultSqSum F h k + hFreeOmegaMultSum F h k
  have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hr0.le hQ0.le)
    ((div_lt_one hQ0).mpr hrQ)).mul_const E
  rw [zero_mul] at hlim
  have ha := abs_pos.mpr hA
  apply Asymptotics.IsBigO.of_bound (E * (1 + |L|) / (|A| / 2))
  filter_upwards [hlim.eventually (gt_mem_nhds (by positivity : 0 < |A| / 2))] with n hn
  rw [div_pow] at hn
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity :
    0 < Q ^ ((n : ℝ) / k - n + ε * n))]
  refine (ratioBound hA hE (pow_pos hQ0 n) (pow_pos hr0 n) (hb n).2 (hb n).1 hn).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  change (Q ^ t) ^ n / Q ^ n ≤ Q ^ ((n : ℝ) / k - n + ε * n)
  rw [← Real.rpow_mul_natCast hQ0.le, ← Real.rpow_natCast, ← Real.rpow_sub hQ0]
  apply Real.rpow_le_rpow_of_exponent_le hQ.le
  calc
    _ ≤ (1 / (k : ℝ) + ε) * n - n := by gcongr
    _ = _ := by ring

end MetaMathlibExt
