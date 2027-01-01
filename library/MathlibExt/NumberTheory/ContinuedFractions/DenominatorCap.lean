/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.ContinuedFractions.Computation.Basic
public import Mathlib.Data.Rat.Floor
import Mathlib.Algebra.ContinuedFractions.Computation.Approximations
import Mathlib.Algebra.ContinuedFractions.Computation.TerminatesIffRat
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.Linarith

/-!
# Closest rational approximations with a denominator cap

This file proves `Rat.exists_nearest_of_denominator_cap`: for an integer $Q \ge 1$, among
rationals of reduced denominator at most $Q$, one nearest to a rational $x$ is $x$ itself,
the last continued-fraction convergent
within the bound, or the intermediate fraction after it. The proof compares the candidates
through the determinant-one relation between consecutive convergents.

## References

- Swastik Kopparty (scribe: Cole Franks), [*Continued fractions, rational approximations*](https://www.math.toronto.edu/swastik/courses/rutgers/ANT-F14/lec2.pdf),
  Algorithmic Number Theory, Rutgers, Fall 2014, Lecture 2, §2, Problem 1 and Theorem 8, pp. 4–5.
-/

namespace Rat

open GenContFract
open GenContFract (of)

private lemma integral_continuant (x : ℚ) (n : ℕ) :
    ∃ p q : ℤ, (of x).contsAux n = ⟨p, q⟩ := by
  induction n using Nat.twoStepInduction with
  | zero => exact ⟨1, 0, by simp⟩
  | one => exact ⟨⌊x⌋, 1, by simp [of_h_eq_floor]⟩
  | more n ih₀ ih₁ =>
    obtain ⟨p, q, h⟩ := ih₁
    by_cases ht : (of x).TerminatedAt n
    · exact ⟨p, q, (contsAux_stable_step_of_terminated ht).trans h⟩
    obtain ⟨r, s, h'⟩ := ih₀
    obtain ⟨gp, hgp⟩ := Option.ne_none_iff_exists'.mp ht
    obtain ⟨ha, a, hb⟩ := of_partNum_eq_one_and_exists_int_partDen_eq hgp
    exact ⟨a * p + r, a * q + s, by simp [contsAux_recurrence hgp h' h, ha, hb]⟩

private lemma den_le_continuant {p q : ℤ} (hq : 0 < q) :
    (((p : ℚ) / q).den : ℤ) ≤ q := by
  simpa only [Rat.divInt_eq_div] using Int.le_of_dvd hq (Rat.den_dvd p q)

private lemma exists_den_crossing {x : ℚ} {Q : ℕ} (hQ : 0 < Q) (hx : Q < x.den) :
    ∃ n, (of x).dens n ≤ Q ∧ (Q : ℚ) < (of x).dens (n + 1) := by
  have hmono : Monotone (of x).dens := monotone_nat_of_le_succ fun _ => of_den_mono
  obtain ⟨k, hk⟩ := terminates_of_rat x
  obtain ⟨p, q, hpq⟩ := integral_continuant x (k + 1)
  have hq : (of x).dens k = q := congrArg Pair.b hpq
  have hqpos : 0 < q := by
    have h := hmono (Nat.zero_le k)
    rw [zeroth_den_eq_one, hq] at h
    exact_mod_cast (zero_lt_one.trans_le h)
  have hxk := of_correctness_of_terminatedAt hk
  change x = ((of x).contsAux (k + 1)).a / ((of x).contsAux (k + 1)).b at hxk
  rw [hpq] at hxk
  have hex : ∃ j, (Q : ℚ) < (of x).dens j := by
    refine ⟨k, hq ▸ ?_⟩
    have h := den_le_continuant (p := p) hqpos
    rw [← hxk] at h
    exact_mod_cast (lt_of_lt_of_le (by exact_mod_cast hx : (Q : ℤ) < x.den) h)
  classical
  have hi := Nat.find_spec hex
  cases hn : Nat.find hex with
  | zero =>
    rw [hn, zeroth_den_eq_one] at hi
    exact False.elim (hi.not_ge (by exact_mod_cast hQ))
  | succ n =>
    refine ⟨n, le_of_not_gt (Nat.find_min hex (by omega : n < Nat.find hex)), ?_⟩
    simpa only [hn] using hi

-- For determinant-one neighbors, an interior fraction has denominator at least b + d.
private lemma outside_of_small_den {a b c d p q : ℤ} (hb : 0 < b) (hd : 0 < d) (hq : 0 < q)
    (hdet : c * b - a * d = 1) (hcap : q < b + d) :
    (p : ℚ) / q ≤ a / b ∨ (c : ℚ) / d ≤ p / q := by
  by_contra! h
  obtain ⟨hl, hr⟩ := h
  rw [div_lt_div_iff₀ (by exact_mod_cast hb) (by exact_mod_cast hq)] at hl
  rw [div_lt_div_iff₀ (by exact_mod_cast hq) (by exact_mod_cast hd)] at hr
  have h₁ : 1 ≤ p * b - a * q := by
    have : a * q < p * b := by exact_mod_cast hl
    omega
  have h₂ : 1 ≤ c * q - p * d := by
    have : p * d < c * q := by exact_mod_cast hr
    omega
  nlinarith [mul_le_mul_of_nonneg_right h₁ hd.le, mul_le_mul_of_nonneg_right h₂ hb.le,
    congrArg (· * q) hdet]

-- The target is a weighted average of the two endpoints, with positive weights.
private lemma oriented_nearest {a b c d p q : ℤ} {x w v : ℚ} (hb : 0 < b) (hd : 0 < d)
    (hq : 0 < q) (hdet : c * b - a * d = 1) (hcap : q < b + d) (hw : 0 < w) (hv : 0 < v)
    (hx : (w + v) * x = w * (a / b) + v * (c / d)) :
    min |x - a / b| |x - c / d| ≤ |x - p / q| := by
  have horder : (a : ℚ) / b ≤ c / d := by
    apply (div_le_div_iff₀ (by exact_mod_cast hb) (by exact_mod_cast hd)).mpr
    exact_mod_cast (show a * d ≤ c * b by omega)
  have hl : (a : ℚ) / b ≤ x := by
    apply le_of_mul_le_mul_left (a := w + v) _ (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left horder hv.le]
  have hr : x ≤ (c : ℚ) / d := by
    apply le_of_mul_le_mul_left (a := w + v) _ (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left horder hw.le]
  rcases outside_of_small_den hb hd hq hdet hcap with h | h
  · apply (min_le_left ..).trans
    rw [abs_of_nonneg (sub_nonneg.mpr hl), abs_of_nonneg (sub_nonneg.mpr (h.trans hl))]
    linarith
  · apply (min_le_right ..).trans
    rw [abs_of_nonpos (sub_nonpos.mpr hr), abs_of_nonpos (sub_nonpos.mpr (hr.trans h))]
    linarith

-- With consecutive columns (p,q),(r,s), the exact value has complete quotient z.
-- Truncating that quotient at the cap makes two determinant-one endpoints.
private lemma nearest_from_columns {x z : ℚ} {p q r s : ℤ} {Q : ℕ}
    (hq : 0 < q) (hcap : q ≤ Q) (hdet : |r * q - s * p| = 1)
    (hz : (Q : ℚ) < z * q + s) (hx : x = (z * p + r) / (z * q + s)) :
    ∃ t : ℤ, t * q + s ≤ Q ∧ (Q : ℤ) < (t + 1) * q + s ∧
      ∃ y : ℚ, y.den ≤ Q ∧ (y = p / q ∨ y = (t * p + r : ℤ) / (t * q + s : ℤ)) ∧
        ∀ v : ℚ, v.den ≤ Q → |x - y| ≤ |x - v| := by
  let t := ((Q : ℤ) - s) / q
  let c := t * p + r
  let d := t * q + s
  have hle : d ≤ Q := by dsimp [d, t]; linarith [Int.ediv_mul_le ((Q : ℤ) - s) hq.ne']
  have hgt : (Q : ℤ) < (t + 1) * q + s := by
    dsimp [t]; linarith [Int.lt_ediv_add_one_mul_self ((Q : ℤ) - s) hq]
  have hd : 0 < d := by dsimp [d]; linarith
  have ht : (t : ℚ) < z := by
    have hdQ : (t : ℚ) * q + s ≤ Q := by exact_mod_cast hle
    exact lt_of_mul_lt_mul_right (a := (q : ℚ)) (by linarith) (by exact_mod_cast hq.le)
  let w := (z - t) * q
  have hw : 0 < w := mul_pos (sub_pos.mpr ht) (by exact_mod_cast hq)
  have hd' : 0 < (d : ℚ) := by exact_mod_cast hd
  have havg : (w + d) * x = w * ((p : ℚ) / q) + d * ((c : ℚ) / d) := by
    have hden : 0 < z * q + s := lt_of_le_of_lt (Nat.cast_nonneg Q) hz
    have h := (eq_div_iff hden.ne').mp hx
    rw [mul_comm (d : ℚ), div_mul_cancel₀ _ hd'.ne']
    dsimp [w, c, d]; push_cast
    field_simp
    nlinarith [congrArg (· * (q : ℚ)) h]
  have hdet' : |c * q - p * d| = 1 := by
    convert hdet using 2
    dsimp [c, d]
    ring
  have hbest (v : ℚ) (hv : v.den ≤ Q) :
      min |x - p / q| |x - c / d| ≤ |x - v| := by
    have hsize : (v.den : ℤ) < q + d := by
      have : (v.den : ℤ) ≤ Q := by exact_mod_cast hv
      dsimp [d]; linarith
    have hv₀ : 0 < (v.den : ℤ) := by exact_mod_cast v.pos
    rcases (abs_eq (by decide : (0 : ℤ) ≤ 1)).mp hdet' with h | h
    · simpa only [Int.cast_natCast, num_div_den] using
        oriented_nearest (p := v.num) hq hd hv₀ h hsize hw hd' havg
    · have heq : p * d - c * q = 1 := by linarith
      have havg' : ((d : ℚ) + w) * x = d * ((c : ℚ) / d) + w * ((p : ℚ) / q) := by linarith
      simpa only [Int.cast_natCast, num_div_den, min_comm |x - c / d|] using
        oriented_nearest (p := v.num) hd hq hv₀ heq (by linarith) hd' hw havg'
  refine ⟨t, hle, hgt, ?_⟩
  by_cases h : |x - p / q| ≤ |x - c / d|
  · refine ⟨(p : ℚ) / q, ?_, Or.inl rfl, ?_⟩
    · exact_mod_cast (den_le_continuant (p := p) hq).trans hcap
    · simpa only [min_eq_left h] using hbest
  · refine ⟨(c : ℚ) / d, ?_, Or.inr rfl, ?_⟩
    · exact_mod_cast (den_le_continuant (p := c) hd).trans hle
    · simpa only [min_eq_right (le_of_not_ge h)] using hbest

/-- **Nearest rational with a denominator bound.** For rational $x$ and a positive integer $Q$,
there is a rational $y$ of reduced denominator at most $Q$ minimizing $|x-y|$ among all such
rationals. If the reduced denominator of $x$ is at most $Q$, take $y=x$. Otherwise let $p_n/q_n$
be the last regular continued-fraction convergent with $q_n\le Q$, starting at
$p_0/q_0=\lfloor x\rfloor/1$ with $(p_{-1},q_{-1})=(1,0)$. For the largest integer $t$ with
$tq_n+q_{n-1}\le Q$, at least one of $p_n/q_n$ and $(tp_n+p_{n-1})/(tq_n+q_{n-1})$ is such a
$y$; which one depends on $x$.

Source: S. Kopparty, *Algorithmic Number Theory*, Fall 2014, Lecture 2 (scribe: C. Franks),
§2, Problem 1 and Theorem 8, pp. 4–5. -/
public theorem exists_nearest_of_denominator_cap (x : ℚ) {Q : ℕ} (hQ : 0 < Q) :
    ∃ y : ℚ, y.den ≤ Q ∧ (∀ v : ℚ, v.den ≤ Q → |x - y| ≤ |x - v|) ∧
      if x.den ≤ Q then y = x else
        ∃ (n : ℕ) (t : ℤ),
          let g := GenContFract.of x
          let C := g.contsAux (n + 1)
          let P := g.contsAux n
          C.b ≤ Q ∧ (Q : ℚ) < g.dens (n + 1) ∧
            t * C.b + P.b ≤ Q ∧ (Q : ℚ) < (t + 1 : ℚ) * C.b + P.b ∧
            (y = g.convs n ∨ y = (t * C.a + P.a) / (t * C.b + P.b)) := by
  by_cases hok : x.den ≤ Q
  · exact ⟨x, hok, fun _ _ => by simp, by simp [hok]⟩
  obtain ⟨n, hlo, hhi⟩ := exists_den_crossing hQ (lt_of_not_ge hok)
  have hnt : ¬(of x).TerminatedAt n := by
    intro ht
    have he := congrArg Pair.b (contsAux_stable_step_of_terminated ht)
    change (of x).dens (n + 1) = (of x).dens n at he
    linarith
  obtain ⟨gp, hgp⟩ := Option.ne_none_iff_exists'.mp hnt
  obtain ⟨next, hnext, hb⟩ := IntFractPair.exists_succ_get?_stream_of_gcf_of_get?_eq_some hgp
  obtain ⟨pair, hpair, hfr, -⟩ := IntFractPair.succ_nth_stream_eq_some_iff.mp hnext
  let z := pair.fr⁻¹
  obtain ⟨p, q, hc⟩ := integral_continuant x (n + 1)
  obtain ⟨r, s, hp⟩ := integral_continuant x n
  have hq : (of x).dens n = q := congrArg Pair.b hc
  have hmono : Monotone (of x).dens := monotone_nat_of_le_succ fun _ => of_den_mono
  have hqpos : 0 < q := by
    have h := hmono (Nat.zero_le n)
    rw [zeroth_den_eq_one, hq] at h
    exact_mod_cast (zero_lt_one.trans_le h)
  have hdet : |r * q - s * p| = 1 := by
    have h : ((of x).contsAux n).a * ((of x).contsAux (n + 1)).b -
        ((of x).contsAux n).b * ((of x).contsAux (n + 1)).a = (-1) ^ n := by
      cases n with
      | zero => simp
      | succ n => exact (SimpContFract.of x).determinant (mt (terminated_stable n.le_succ) hnt)
    rw [hp, hc] at h
    change (r : ℚ) * q - s * p = (-1) ^ n at h
    exact_mod_cast (congrArg abs h).trans (abs_neg_one_pow n)
  have ha := (of_partNum_eq_one_and_exists_int_partDen_eq hgp).1
  have hstep : (of x).dens (n + 1) = gp.b * q + s := by
    change ((of x).contsAux (n + 2)).b = _
    simp [contsAux_recurrence hgp hp hc, ha]
  have hz : gp.b ≤ z := hb ▸ IntFractPair.succ_nth_stream_b_le_nth_stream_fr_inv hpair hnext
  have hzcap : (Q : ℚ) < z * q + s := by
    rw [hstep] at hhi
    have h := mul_le_mul_of_nonneg_right hz (by exact_mod_cast hqpos.le : 0 ≤ (q : ℚ))
    exact hhi.trans_le (add_le_add_left h _)
  have hx : x = (z * p + r) / (z * q + s) := by
    simpa [GenContFract.compExactValue, hfr, nextConts, nextNum, nextDen, z, hp, hc] using
      compExactValue_correctness_of_stream_eq_some hpair
  rw [hq] at hlo
  obtain ⟨t, ht₁, ht₂, y, hy, hwhich, hbest⟩ :=
    nearest_from_columns hqpos (by exact_mod_cast hlo) hdet hzcap hx
  refine ⟨y, hy, hbest, ?_⟩
  simp only [hok, ↓reduceIte]
  refine ⟨n, t, ?_⟩
  rw [hp, hc]
  dsimp only [GenContFract.Pair.b, GenContFract.Pair.a]
  refine ⟨hlo, hhi, by exact_mod_cast ht₁, by exact_mod_cast ht₂, ?_⟩
  change y = ((of x).contsAux (n + 1)).a / ((of x).contsAux (n + 1)).b ∨ _
  simpa only [hc, Int.cast_add, Int.cast_mul] using hwhich

end Rat
