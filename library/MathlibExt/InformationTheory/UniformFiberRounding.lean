/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.FiniteHistogram
public import MathlibExt.Probability.MarkovMixing
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Deterministic conversion of one finite uniform law into another

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1, Definition 6.2 and Lemma 6.8, pp. 169, 172. Vadhan defines statistical distance and states
that deterministic maps do not increase the listed entropy measures. The simultaneous finite
optima, quotient-remainder formulas and comparison of equality conditions are proved here, not
asserted in the book.
-/

set_option linter.style.whitespace true
set_option linter.unusedFintypeInType true

@[expose] public section

namespace MathlibExt.InformationTheory.UniformFiberRounding

open Finset MathlibExt.Probability.MarkovMixing CSLibExt.Privacy.DifferentialPrivacy

variable {N M : ℕ}

/-- **Fiber size.** Count the inputs producing a specified output, including size zero for an
unused output. Under a uniform nonempty input this count divided by $N$ is the atom probability.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Lemma 6.8, p. 172, discusses deterministic images and their support. The finite fiber-count
representation for this optimization is used here. -/
abbrev fiber (f : Fin N → Fin M) (y : Fin M) : ℕ := CSLibExt.Privacy.DifferentialPrivacy.histCount f y

/-- **Output mass of a deterministic uniform input.** The mass of an output $y$ is the size of
its fiber divided by $N$; for positive $N$ this sums the $1/N$ input atoms in the fiber. For
$N = 0$ every mass is $0$, by Lean's convention $x/0 = 0$: there is no uniform law on an empty
input. The comparison law on positive $M$ has constant mass $1/M$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Definition 6.2, p. 169, compares finite laws; the atom formula here specializes deterministic
sampling to the uniform starting law. -/
noncomputable abbrev mass (f : Fin N → Fin M) (y : Fin M) : ℝ :=
  CSLibExt.Privacy.DifferentialPrivacy.histFreq f y

/-- **Balanced integer fibers.** Every fiber has the quotient size, or (only for a nonzero
remainder) the quotient plus one. The total input count then forces exactly $N\bmod M$ larger
fibers. No specified order of the large fibers is required.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Lemma 6.8, p. 172, gives entropy monotonicity and support bounds; this discrete balancing
condition is the minimizer criterion developed here. -/
def Balanced (f : Fin N → Fin M) : Prop :=
  ∀ y, fiber f y = N / M ∨ (0 < N % M ∧ fiber f y = N / M + 1)

private lemma total (f : Fin N → Fin M) : ∑ y, fiber f y = N := by
  have h := sum_card_fiberwise_eq_card_filter (univ : Finset (Fin N)) univ f
  simpa [fiber, histCount] using h

private lemma chord (f : Fin N → Fin M) (q r : ℕ) (h : M * q + r = N) (u v : ℝ) :
    (∑ y, (u + (v-u)*((fiber f y : ℝ)-q))) = (M-r : ℝ)*u + r*v := by
  simp only [sum_add_distrib, ← mul_sum, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Nat.cast_sum, total]
  have H : (M : ℝ)*q+r = N := by exact_mod_cast h
  rw [← H]; ring

private lemma supporting (f : Fin N → Fin M) (q r : ℕ) (h : M * q + r = N) (u v : ℝ) (g : ℕ → ℝ)
    (minor : ∀ a : ℕ, u + (v-u)*((a : ℝ)-q) ≤ g a) :
    (M-r : ℝ)*u + r*v ≤ ∑ y, g (fiber f y) ∧
      ((∑ y, g (fiber f y)) = (M-r : ℝ)*u + r*v ↔
        ∀ y, g (fiber f y) = u + (v-u)*((fiber f y : ℝ)-q)) := by
  rw [← chord f q r h u v]
  refine ⟨sum_le_sum fun y _ ↦ minor _, ?_, fun he ↦ sum_congr rfl fun y _ ↦ he y⟩
  intro hs y
  have he := sub_eq_zero.mpr hs; rw [← sum_sub_distrib] at he
  exact sub_eq_zero.mp ((sum_eq_zero_iff_of_nonneg fun i _ ↦ sub_nonneg.mpr (minor (fiber f i))).mp
    he y (mem_univ y))

private lemma quadratic (a q : ℕ) :
    0 ≤ ((a : ℝ)-q)*(a-q-1) ∧ (((a : ℝ)-q)*(a-q-1) = 0 ↔ a = q ∨ a = q+1) := by
  constructor
  · rcases le_or_gt a q with h | h
    · have hh : (a : ℝ) ≤ q := by exact_mod_cast h
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    · have hh : (q : ℝ)+1 ≤ a := by exact_mod_cast h
      exact mul_nonneg (by linarith) (by linarith)
  · rw [mul_eq_zero]; constructor
    · rintro (h|h)
      · left; exact_mod_cast sub_eq_zero.mp h
      · right; exact_mod_cast (show (a : ℝ) = q+1 by linarith)
    · rintro (rfl|rfl) <;> simp

private lemma balance_plain (f : Fin N → Fin M) :
    Balanced f ↔ ∀ y, fiber f y = N/M ∨ fiber f y = N/M+1 := by
  refine ⟨fun h y ↦ (h y).imp_right And.right, ?_⟩
  intro h y; by_cases hr : N%M = 0
  · have hpos i : (N/M : ℕ) ≤ fiber f i := by rcases h i with hi|hi <;> omega
    have hdiv : M*(N/M) = N := by simpa [hr] using Nat.div_add_mod N M
    have hs : ∑ i, ((fiber f i : ℝ)-(N/M : ℕ)) = 0 := by
      rw [sum_sub_distrib, ← Nat.cast_sum, total]
      simp only [sum_const, card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← Nat.cast_mul, hdiv, sub_self]
    left; exact_mod_cast sub_eq_zero.mp ((sum_eq_zero_iff_of_nonneg fun i _ ↦
      sub_nonneg.mpr (Nat.cast_le.mpr (hpos i))).mp hs y (mem_univ y))
  · exact (h y).imp_right fun hh ↦ ⟨Nat.pos_of_ne_zero hr, hh⟩

/-- **Sharp collision probability with all equality cases.** For positive input size, the map
forces the output set to be nonempty. Write $N=Mq+r$, $0\le r<M$. The output collision
probability is at least
$((M-r)q^2+r(q+1)^2)/N^2$. It takes this value exactly for balanced fibers, also when $N<M$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Lemma 6.8, p. 172, gives entropy monotonicity and support bounds, not an optimum over
deterministic maps. The integer collision minimum is proved here. -/
theorem collision_min [NeZero N] (f : Fin N → Fin M) :
    let q : ℝ := (N / M : ℕ)
    let r : ℝ := (N % M : ℕ)
    let opt := (((M : ℝ)-r)*q^2 + r*(q+1)^2) / (N : ℝ)^2
    opt ≤ ∑ y, mass f y ^ 2 ∧ ((∑ y, mass f y ^ 2) = opt ↔ Balanced f) := by
  intro q r opt
  have hqr := Nat.div_add_mod N M
  have H := supporting f (N/M) (N%M) hqr (q^2) ((q+1)^2) (fun a ↦ (a : ℝ)^2) (fun a ↦ by
    dsimp only [q]; nlinarith [(quadratic a (N/M)).1])
  have hn : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have denom := sq_pos_of_pos hn
  simp only [mass, histFreq, div_pow, ← sum_div]; change _ / _ ≤ _ / _ ∧ (_ / _ = _ / _ ↔ _)
  rw [div_le_div_iff_of_pos_right denom, div_left_inj₀ denom.ne', H.2, balance_plain]
  refine ⟨H.1, forall_congr' fun y ↦ ?_⟩
  have Q := (quadratic (fiber f y) (N/M)).2
  dsimp only [q]; constructor <;> intro h
  · apply Q.mp; nlinarith
  · have := Q.mpr h; nlinarith

private lemma abs_chord (a q : ℕ) {m r : ℝ} (hr : 0 < r) (hm : r < m) :
    let u := r + ((m-r)-r)*((a : ℝ)-q)
    u ≤ |m*((a : ℝ)-q)-r| ∧ (|m*((a : ℝ)-q)-r| = u ↔ a = q ∨ a = q+1) := by
  intro u; dsimp only [u]
  by_cases h : a = q ∨ a = q+1
  · rcases h with rfl|rfl
    · simp [abs_of_pos hr]
    · simp only [Nat.cast_add_one, add_sub_cancel_left, mul_one, abs_of_pos (sub_pos.mpr hm)]
      constructor <;> grind
  · have H : a < q ∨ q+1 < a := by omega
    suffices hlt : r + (m-r-r)*((a : ℝ)-q) < |m*(a-q)-r| from ⟨hlt.le, iff_of_false hlt.ne' h⟩
    rcases H with hl|hh
    · have hq : (a : ℝ) < q := by exact_mod_cast hl
      have hp := mul_pos (sub_pos.mpr hm) (sub_pos.mpr hq)
      have hn := mul_neg_of_pos_of_neg (hr.trans hm) (sub_neg.mpr hq)
      rw [abs_of_neg (by linarith : m*((a : ℝ)-q)-r < 0)]; nlinarith
    · have hq : (q : ℝ)+1 < a := by exact_mod_cast hh
      have hp := mul_pos hr (show 0 < (a : ℝ)-q-1 by linarith)
      have hn := mul_pos (hr.trans hm) (show 0 < (a : ℝ)-q-1 by linarith)
      rw [abs_of_pos (by nlinarith : 0 < m*((a : ℝ)-q)-r)]; nlinarith

/-- **Sharp total variation with all equality cases.** For positive sizes $N,M$, the distance
from the pushforward to the uniform law on $M$ outputs is at least $r(M-r)/(NM)$, where
$r=N\bmod M$. Equality holds exactly when the fibers are balanced. If $r=0$, the bound is
zero, but for $M>1$ a constant map does not attain it.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Definition 6.2 and Lemma 6.3(7), p. 169, define statistical difference and identify it with half
the atomwise absolute difference. The discrete optimum is proved here. -/
theorem variation_min [NeZero N] [NeZero M] (f : Fin N → Fin M) :
    let r : ℝ := (N % M : ℕ)
    let opt := r*(M-r)/(N*(M : ℝ))
    opt ≤ tvDist (mass f) (fun _ ↦ (M : ℝ)⁻¹) ∧
      (tvDist (mass f) (fun _ ↦ (M : ℝ)⁻¹) = opt ↔ Balanced f) := by
  let q := N/M
  intro r opt
  have hM : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hqr : (M : ℝ)*q+r = N := by dsimp only [r,q]; exact_mod_cast Nat.div_add_mod N M
  let g (a : ℕ) := |(M : ℝ)*(a-q)-r|
  have units y : |mass f y - (M : ℝ)⁻¹| = g (fiber f y) / (N*(M : ℝ)) := by
    dsimp [g]; rw [← abs_of_pos (mul_pos hN hM), ← abs_div]; congr 1
    unfold mass histFreq; field_simp; nlinarith
  have he : tvDist (mass f) (fun _ ↦ (M : ℝ)⁻¹) = (∑ y, g (fiber f y)) / (2*N*M) := by
    rw [tvDist_eq_sum_abs_sub_div_two]; simp_rw [units]; rw [← sum_div]; ring
  have ho : opt = (2*r*(M-r))/(2*N*M) := by dsimp only [opt]; field_simp
  rw [he, ho, div_le_div_iff_of_pos_right (by positivity), div_left_inj₀ (by positivity)]
  by_cases hz : N%M = 0
  · have hr : r = 0 := by simp [r, hz]
    simp only [hr, mul_zero, zero_mul]
    refine ⟨sum_nonneg fun _ _ ↦ abs_nonneg _, ?_⟩
    rw [sum_eq_zero_iff_of_nonneg fun i _ ↦ abs_nonneg _]
    simp [g, hr, hM.ne', Balanced, hz, q, sub_eq_zero]
  · have hp : 0 < r := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hz)
    have hlt : r < (M : ℝ) := Nat.cast_lt.mpr (Nat.mod_lt _ (NeZero.pos M))
    have H := supporting f q (N%M) (Nat.div_add_mod N M) r (M-r) g
      (fun a ↦ (abs_chord a q hp hlt).1)
    change (M-r)*r+r*(M-r) ≤ _ ∧ (_ = (M-r)*r+r*(M-r) ↔ _) at H
    rw [show 2*r*(M-r) = (M-r)*r+r*(M-r) by ring, H.2, balance_plain]
    exact ⟨H.1, forall_congr' fun y ↦ (abs_chord (fiber f y) q hp hlt).2⟩

/-- **Reduction modulo the target size.** Read the input as its ordinary integer index and
return its residue modulo $M>0$, as `Fin.ofNat M`. This is a single deterministic map, not a
randomized mixture of choices of which fibers to round up.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Lemma 6.8, p. 172, concerns deterministic processing. The specific modulo construction attaining
the finite optima is used here, not attributed to the lemma. -/
abbrev modulo (N M : ℕ) [NeZero M] (x : Fin N) : Fin M := Fin.ofNat M x.val

private def blocks (N M : ℕ) : ((Fin (N/M) × Fin M) ⊕ Fin (N%M)) ≃ Fin N :=
  ((finProdFinEquiv.sumCongr (Equiv.refl _)).trans finSumFinEquiv).trans
    (finCongr (by rw [Nat.mul_comm]; exact Nat.div_add_mod N M))

/-- **Exact sizes in the attaining map.** In reduction modulo $M>0$, precisely the first $r$
outputs receive an extra preimage. In particular the same map has balanced fibers for both
optimization theorems, even when the output alphabet is larger than the input.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Lemma 6.8, p. 172, bounds the entropy of deterministic images. These exact integer fiber sizes
and the attaining-map certificate are calculated here. -/
theorem modulo_fibers (N M : ℕ) [NeZero M] :
    (∀ y, fiber (modulo N M) y = N/M + (if y.val < N%M then 1 else 0)) ∧
      Balanced (modulo N M) := by
  have left (p : Fin (N/M) × Fin M) : modulo N M (blocks N M (.inl p)) = p.2 := by
    apply Fin.ext; change (p.2.val + M * p.1.val) % M = p.2.val
    simp [Nat.add_mod, Nat.mod_eq_of_lt p.2.isLt]
  have right (i : Fin (N%M)) : (modulo N M (blocks N M (.inr i))).val = i.val := by
    change (N/M*M+i.val) % M = i.val
    simp [Nat.add_mod, Nat.mod_eq_of_lt (i.isLt.trans (Nat.mod_lt _ (NeZero.pos M)))]
  have H (y : Fin M) : fiber (modulo N M) y = N/M + (if y.val < N%M then 1 else 0) := by
    rw [fiber, histCount, card_eq_sum_ones, sum_filter, ← (blocks N M).sum_comp]
    simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, left, sum_ite_eq', mem_univ, ↓reduceIte,
      sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    congr 1
    have he i : modulo N M (blocks N M (.inr i)) = y ↔ i.val = y.val := by rw [Fin.ext_iff, right]
    simp only [he]; split_ifs with h
    · let j : Fin (N%M) := ⟨y.val,h⟩
      simp only [show ∀ i : Fin (N%M), i.val = y.val ↔ i = j from fun i ↦
        (Fin.ext_iff (a := i) (b := j)).symm,
        sum_ite_eq', mem_univ, ↓reduceIte]
    · exact sum_eq_zero fun i _ ↦ ite_eq_right (by have := i.isLt; omega)
  refine ⟨H, fun y ↦ ?_⟩; rw [H y]; split_ifs with h
  · right; exact ⟨by omega, rfl⟩
  · left; omega

/-- **When an exactly uniform image exists.** A deterministic map between nonempty finite
alphabets can send uniform to uniform if and only if the output size divides the input size.
When feasible, reduction modulo the output size provides such a map.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Lemma 6.8, p. 172, bounds entropy by log support; this divisibility criterion is an additional
finite counting obstruction, not just the support bound. -/
theorem exact_iff (N M : ℕ) [NeZero N] [NeZero M] :
    (∃ f : Fin N → Fin M, mass f = fun _ ↦ (M : ℝ)⁻¹) ↔ M ∣ N := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hM : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  constructor
  · rintro ⟨f,hf⟩; let y : Fin M := 0
    have h := congrFun hf y; change (fiber f y : ℝ) / N = (M : ℝ)⁻¹ at h
    field_simp at h; exact ⟨fiber f y, by rw [mul_comm]; exact_mod_cast h.symm⟩
  · intro hd; refine ⟨modulo N M, funext fun y ↦ ?_⟩
    have hz := Nat.mod_eq_zero_of_dvd hd
    have he : M * (N/M) = N := by simpa [hz] using Nat.div_add_mod N M
    simp only [mass, histFreq, (modulo_fibers N M).1 y, hz, Nat.not_lt_zero, ↓reduceIte, Nat.add_zero]
    field_simp; rw [mul_comm]; exact_mod_cast he

/-- **Min-entropy of the deterministic output, in bits.** The value is $\log_2(N/L)$ for the
largest fiber size $L$; on nonempty input and output types this is minus the binary logarithm of
the largest output atom. For $N = 0$ the value is $0$, by Lean's conventions $x/0 = 0$ and
$\log 0 = 0$, not because there is a uniform law on an empty input. This objective alone need
not characterize balanced fibers.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.2, Lemma 6.8, p. 172, states monotonicity and the support bound; here the
deterministic-image min-entropy is expressed using integer fiber sizes. -/
noncomputable def minBits (f : Fin N → Fin M) : ℝ :=
  Real.logb 2 ((N : ℝ) / ((univ.sup (fiber f) : ℕ) : ℝ))

/-- **Maximum attainable min-entropy.** For positive sizes the smallest possible largest fiber
has size $q$ if $r=0$, otherwise $q+1$. Thus the maximum output min-entropy equals the binary
logarithm of $N/\lceil N/M\rceil$, attained by the same residue map as the two other optima.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Lemma 6.8, p. 172, bounds min-entropy under deterministic maps. The sharp ceiling correction and
its simultaneous attainment are established here. -/
theorem min_entropy_max [NeZero N] [NeZero M] (f : Fin N → Fin M) :
    let ceil := N/M + (if N%M = 0 then 0 else 1)
    minBits f ≤ Real.logb 2 (N / (ceil : ℝ)) ∧
      minBits (modulo N M) = Real.logb 2 (N / (ceil : ℝ)) := by
  intro ceil
  have hm := NeZero.pos M; have hn := NeZero.pos N; have hd := Nat.div_add_mod N M
  have pos : 0 < ceil := by
    dsimp only [ceil]; split_ifs with hz
    · simpa using Nat.div_pos (Nat.le_of_dvd hn (Nat.dvd_of_mod_eq_zero hz)) hm
    · exact Nat.succ_pos _
  have lower (g : Fin N → Fin M) : ceil ≤ univ.sup (fiber g) := by
    have h := sum_le_sum (s := univ) fun i _ ↦ le_sup (f := fiber g) (mem_univ i)
    simp only [total, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    change N ≤ M * univ.sup (fiber g) at h
    by_contra! ha; dsimp only [ceil] at ha; split_ifs at ha with hz
    · nlinarith [Nat.mul_lt_mul_of_pos_left ha hm]
    · have hx := Nat.mul_le_mul_left M (Nat.le_of_lt_succ ha)
      have gt : M * (N/M) < N := (Nat.lt_add_of_pos_right (Nat.pos_of_ne_zero hz)).trans_eq hd
      exact gt.not_ge (h.trans hx)
  refine ⟨?_, ?_⟩
  · unfold minBits; apply (Real.logb_le_logb (by norm_num : (1 : ℝ) < 2)
      (div_pos (Nat.cast_pos.mpr hn) (Nat.cast_pos.mpr (pos.trans_le (lower f))))
      (div_pos (Nat.cast_pos.mpr hn) (Nat.cast_pos.mpr pos))).mpr
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg N) (Nat.cast_pos.mpr pos)
      (Nat.cast_le.mpr (lower f))
  · have eqc : univ.sup (fiber (modulo N M)) = ceil := by
      apply (Finset.sup_le fun y _ ↦ ?_).antisymm (lower _)
      rw [(modulo_fibers N M).1]; dsimp only [ceil]; split_ifs <;> omega
    rw [minBits, eqc]

end MathlibExt.InformationTheory.UniformFiberRounding
