/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ZeckendorfNewInformationZone
import Mathlib.Order.Filter.AtTopBot.Basic
import MathlibExt.NumberTheory.ZeckendorfTruncationBoundary

/-!
# Existence of the Zeckendorf digit-sum variation for shift one

For a Zeckendorf-adic integer $x$, the truncated variation for adding $1$ is eventually constant
exactly when the digits contain a pair of consecutive zeros at indices $j,j+1$ with $j\ge 2$.
Above the first such pair the odometer leaves all digits unchanged, so increasing the truncation
order does not change the variation. If there is no such pair, the digits alternate from index $2$
on, and adding $1$ gives the zero sequence. Then there are arbitrarily late truncations at which
including one more digit decreases the variation by $1$.

The alternating prefix before the first pair of zeros yields the two cylinders in
`zeckAdicVariation_one_exists_iff`: $C_{00(10)^d}$ for a first pair at $j=2d+2$, and
$C_{001(01)^d}$ for one at $j=2d+3$, with $d\ge 0$. Cylinder words are written from the
highest index to the lowest, with digit $x_2$ on the right.

For $d \ge 0$ and $x$ in the odd cylinder $C_{001(01)^d}$ of Zeckendorf-adic integers,
`zeckAdicVariation_one_of_mem_cylinder_odd` computes the variation $-d$ and its truncations
at every order $k \ge 2$. Adding one clears the $d+1$ lower ones, sets digit $2d+3$,
and leaves the higher digits unchanged.

For $d \ge 0$ and $x$ in the even cylinder $C_{00(10)^d}$ of Zeckendorf-adic integers,
`zeckAdicVariation_one_of_mem_cylinder_even` computes the variation $1-d$ and its truncations
at every order $k \ge 2$. Adding one clears the $d$ lower ones, sets digit $2d+2$,
and leaves the higher digits unchanged.

## References

* Yohan Hosten, *On the Variation of the Sum of Digits in the Zeckendorf Representation:
  An Algorithm to Compute the Distribution and Mixing Properties*, Journal of Integer Sequences 27
  (2024), Article 24.3.2, pp. 1–48, Sections 2.1, 2.2 and 4, and Lemma 27 (p. 27; the
  existence criterion and the formulas on both cylinders).
-/

namespace MetaMathlibExt

open Filter

-- The least zero pair is where the carry stops, and every lower digit is cleared.
private theorem odometer_of_first_zero_pair {x : ℕ → Bool} {j : ℕ}
    (hpair : 2 ≤ j ∧ x j = false ∧ x (j + 1) = false)
    (hfirst : ∀ i < j, ¬ (2 ≤ i ∧ x i = false ∧ x (i + 1) = false)) :
    (∀ k < j, zeckOdometer x k = false) ∧ zeckOdometer x j = true := by
  refine ⟨?_, zeckOdometer_apply_eq_true_iff.mpr (Or.inl ⟨hpair, hfirst⟩)⟩
  intro k hk
  apply Bool.eq_false_iff.mpr
  intro ht
  rcases zeckOdometer_apply_eq_true_iff.mp ht with ⟨h, -⟩ | ⟨-, i, hi, h⟩
  · exact hfirst k hk h
  · exact hfirst i (hi.trans hk) h

-- No digit strictly above a zero pair changes, so the truncated count is stable there.
private theorem truncVariation_one_eq_of_zero_pair {x : ℕ → Bool} {j k : ℕ}
    (hj : 2 ≤ j ∧ x j = false ∧ x (j + 1) = false) (hk : j ≤ k) :
    zeckAdicTruncVariation 1 k x = zeckAdicTruncVariation 1 j x := by
  induction k, hk using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    have hT : zeckOdometer x (k + 1) = x (k + 1) := by
      apply Bool.eq_iff_iff.mpr
      rw [zeckOdometer_apply_eq_true_iff]
      constructor
      · rintro (⟨-, hmin⟩ | h)
        · exact (hmin j (by omega) hj).elim
        · exact h.1
      · exact fun h => Or.inr ⟨h, j, by omega, hj⟩
    simpa only [Function.iterate_one, hT, add_sub_cancel_right, ih] using
      zeckAdicTruncVariation_succ 1 x (k := k) (by have := hj.1; omega)

private theorem eventually_const_iff_exists_zeroPair (x : ℕ → Bool) :
    (∃ d, ∀ᶠ k in atTop, zeckAdicTruncVariation 1 k x = d) ↔
      ∃ j, 2 ≤ j ∧ x j = false ∧ x (j + 1) = false := by
  constructor
  · rintro ⟨d, hd⟩
    by_contra h
    have hno (j : ℕ) : ¬(2 ≤ j ∧ x j = false ∧ x (j + 1) = false) := fun hj => h ⟨j, hj⟩
    obtain ⟨n, hn⟩ := eventually_atTop.mp hd
    let k := max n 1
    have hlate : ∃ j > k, x j = true := by
      have hk : 2 ≤ k + 1 := by dsimp [k]; omega
      cases h₁ : x (k + 1)
      · exact ⟨k + 2, by omega, Bool.eq_true_of_not_eq_false fun h₂ => hno _ ⟨hk, h₁, h₂⟩⟩
      · exact ⟨k + 1, by omega, h₁⟩
    obtain ⟨j, hj, hjx⟩ := hlate
    have hT : zeckOdometer x j = false := by
      apply Bool.eq_false_iff.mpr
      intro ht
      rcases zeckOdometer_apply_eq_true_iff.mp ht with ⟨hs, -⟩ | ⟨-, i, -, hs⟩
      · exact hno j hs
      · exact hno i hs
    have hn₁ : n ≤ j - 1 := le_trans (le_max_left n 1) (by omega)
    have hstep := zeckAdicTruncVariation_succ 1 x (k := j - 1)
      (le_trans (le_max_right n 1) (by omega))
    rw [show j - 1 + 1 = j by omega, Function.iterate_one, hT, hjx,
      hn _ (by omega), hn _ hn₁] at hstep
    simp at hstep
    omega
  · rintro ⟨j, hj⟩
    exact ⟨zeckAdicTruncVariation 1 j x,
      eventually_atTop.mpr ⟨j, fun _ hk => truncVariation_one_eq_of_zero_pair hj hk⟩⟩

/-- **When the variation $\Delta^{(1)}$ exists.** Let $x$ be a Zeckendorf-adic integer with digits
$x_k$, and let $\Delta_k^{(1)}(x)$ be its truncated variation of order $k$ for $r = 1$. The
integer sequence $(\Delta_k^{(1)}(x))_k$ is eventually constant (equivalently, the variation
$\Delta^{(1)}(x) = \lim_{k \to \infty} \Delta_k^{(1)}(x)$ exists) if and only if there is
$d \ge 0$ such that either $x_{2d+3} = x_{2d+2} = 0$ and $x_{2i+1} = 1$, $x_{2i} = 0$ for
$1 \le i \le d$ (the cylinder $C_{00(10)^d}$), or $x_{2d+4} = x_{2d+3} = 0$, $x_{2d+2} = 1$ and
$x_{2i+1} = 0$, $x_{2i} = 1$ for $1 \le i \le d$ (the cylinder $C_{001(01)^d}$).

Source: Yohan Hosten, *On the Variation of the Sum of Digits in the Zeckendorf Representation:
An Algorithm to Compute the Distribution and Mixing Properties*, Journal of Integer Sequences 27
(2024), Article 24.3.2, Lemma 27 (`jis-2024-24.3.2-lem-27`), first part. -/
public theorem zeckAdicVariation_one_exists_iff {x : ℕ → Bool} (hx : x ∈ zeckAdic) :
    (∃ d, ∀ᶠ k in Filter.atTop, zeckAdicTruncVariation 1 k x = d) ↔
      ∃ d : ℕ,
        (x (2 * d + 3) = false ∧ x (2 * d + 2) = false ∧
          ∀ i, 1 ≤ i → i ≤ d → x (2 * i + 1) = true ∧ x (2 * i) = false) ∨
        (x (2 * d + 4) = false ∧ x (2 * d + 3) = false ∧ x (2 * d + 2) = true ∧
          ∀ i, 1 ≤ i → i ≤ d → x (2 * i + 1) = false ∧ x (2 * i) = true) := by
  classical
  rw [eventually_const_iff_exists_zeroPair]
  constructor
  · intro h
    let j := Nat.find h
    obtain ⟨hj, hz, hz'⟩ := Nat.find_spec h
    have hnext (i : ℕ) (hi : 2 ≤ i) (hij : i < j) : x (i + 1) = !x i := by
      have hmin := Nat.find_min h hij
      cases hxi : x i
      · exact Bool.eq_true_of_not_eq_false fun hf => hmin ⟨hi, hxi, hf⟩
      · exact (mem_zeckAdic_iff.mp hx).2.2 i hi hxi
    have heven (m : ℕ) (hm : 2 * m + 2 ≤ j) : x (2 * m + 2) = x 2 := by
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [show 2 * (m + 1) + 2 = (2 * m + 2 + 1) + 1 by omega,
          hnext (2 * m + 2 + 1) (by omega) (by omega), hnext (2 * m + 2) (by omega) (by omega),
          Bool.not_not, ih (by omega)]
    have hpairs (d : ℕ) (hd : 2 * d + 2 ≤ j) (i : ℕ) (hi : 1 ≤ i) (hid : i ≤ d) :
        x (2 * i + 1) = !x 2 ∧ x (2 * i) = x 2 := by
      have hi' : x (2 * i) = x 2 := by
        rw [show 2 * i = 2 * (i - 1) + 2 by omega, heven _ (by omega)]
      exact ⟨(hnext (2 * i) (by omega) (by omega)).trans (congrArg Bool.not hi'), hi'⟩
    let d := (j - 2) / 2
    have hj' : j = 2 * d + 2 ∨ j = 2 * d + 3 := by dsimp only [d]; omega
    refine ⟨d, ?_⟩
    rcases hj' with hj' | hj'
    · rw [show Nat.find h = j from rfl, hj'] at hz hz'
      have h₂ : x 2 = false := (heven d (by omega)).symm.trans hz
      exact Or.inl ⟨hz', hz, fun i hi hid => by simpa [h₂] using hpairs d (by omega) i hi hid⟩
    · rw [show Nat.find h = j from rfl, hj'] at hz hz'
      have he := heven d (by omega)
      have ho := hnext (2 * d + 2) (by omega) (by omega)
      rw [he, show 2 * d + 2 + 1 = 2 * d + 3 by omega, hz] at ho
      have h₂ : x 2 = true := Bool.eq_true_of_not_eq_false' ho.symm
      exact Or.inr ⟨hz', hz, he.trans h₂, fun i hi hid => by
        simpa [h₂] using hpairs d (by omega) i hi hid⟩
  · rintro ⟨d, ⟨h₃, h₂, -⟩ | ⟨h₄, h₃, -, -⟩⟩
    · exact ⟨2 * d + 2, by omega, h₂, h₃⟩
    · exact ⟨2 * d + 3, by omega, h₃, h₄⟩

/-- Let $x$ be a Zeckendorf-adic integer with $x_j = x_{j+1} = 0$ for some $j \ge 2$, and with
$x_k = 1$ for every $2 \le k < j$ of parity opposite to $j$. Then the truncated variation of
order $k$ for $r = 1$ is minus the number of such indices in $[2, k]$ when $1 \le k < j$, and one
minus the number of such indices in $[2, j - 1]$ when $k \ge j$. -/
private theorem truncVariation_one_of_alternating_prefix {x : ℕ → Bool} (hx : x ∈ zeckAdic)
    {j : ℕ} (hpair : 2 ≤ j ∧ x j = false ∧ x (j + 1) = false)
    (hone : ∀ k, 2 ≤ k → k < j → k % 2 ≠ j % 2 → x k = true) :
    (∀ k, 1 ≤ k → k < j → zeckAdicTruncVariation 1 k x = -(((k - 1 + j % 2) / 2 : ℕ) : ℤ)) ∧
      ∀ k, j ≤ k → zeckAdicTruncVariation 1 k x = 1 - (((j - 2 + j % 2) / 2 : ℕ) : ℤ) := by
  -- The digits of the parity of `j` are zero, since the next digit is one.
  have hzero (k : ℕ) (hk : 2 ≤ k) (hk' : k < j) (hp : k % 2 = j % 2) : x k = false := by
    apply Bool.eq_false_iff.mpr
    intro ht
    have h := (mem_zeckAdic_iff.mp hx).2.2 k hk ht
    rw [hone (k + 1) (by omega) (by omega) (by omega)] at h
    contradiction
  have hfirst (i : ℕ) (hi : i < j) : ¬ (2 ≤ i ∧ x i = false ∧ x (i + 1) = false) := by
    rintro ⟨hi', hfalse, hfalse'⟩
    by_cases hp : i % 2 = j % 2
    · rw [hone (i + 1) (by omega) (by omega) (by omega)] at hfalse'
      contradiction
    · rw [hone i hi' hi hp] at hfalse
      contradiction
  obtain ⟨hbelow, hcarry⟩ := odometer_of_first_zero_pair hpair hfirst
  have hlow (k : ℕ) (hk : 1 ≤ k) (hk' : k < j) :
      zeckAdicTruncVariation 1 k x = -(((k - 1 + j % 2) / 2 : ℕ) : ℤ) := by
    induction k, hk using Nat.le_induction with
    | base => simpa using zeckAdicTruncVariation_eq_zero_of_le_one 1 x le_rfl
    | succ k hk ih =>
      rw [zeckAdicTruncVariation_succ 1 x hk, Function.iterate_one, hbelow _ (by omega),
        ih (by omega)]
      by_cases hp : (k + 1) % 2 = j % 2
      · rw [hzero _ (by omega) hk' hp]
        simp only [Bool.toNat_false, Nat.cast_zero, add_zero, sub_zero]
        omega
      · rw [hone _ (by omega) hk' hp]
        simp only [Bool.toNat_false, Bool.toNat_true, Nat.cast_zero, Nat.cast_one]
        omega
  have hc : zeckAdicTruncVariation 1 j x = 1 - (((j - 2 + j % 2) / 2 : ℕ) : ℤ) := by
    have hstep := zeckAdicTruncVariation_succ 1 x (k := j - 1) (by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ j), Function.iterate_one, hcarry, hpair.2.1,
      hlow (j - 1) (by omega) (by omega)] at hstep
    rw [hstep]
    simp only [Bool.toNat_true, Bool.toNat_false, Nat.cast_one, Nat.cast_zero]
    omega
  exact ⟨hlow, fun k hk => (truncVariation_one_eq_of_zero_pair hpair hk).trans hc⟩

/-- **The variation $\Delta^{(1)}$ on the cylinder $C_{001(01)^d}$.** Let $d \ge 0$ and let $x$ be a
Zeckendorf-adic integer in the cylinder $C_{001(01)^d}$, that is, one whose digits satisfy
$x_{2d+4} = x_{2d+3} = 0$, $x_{2d+2} = 1$ and $x_{2i+1} = 0$, $x_{2i} = 1$ for $1 \le i \le d$.
Write $\Delta_k^{(1)}(x)$ for the truncated variation of order $k$ and $\Delta^{(1)}(x)$ for the
variation, both for $r = 1$. Then $\Delta^{(1)}(x) = -d$, and for every $k \ge 2$:
$\Delta_k^{(1)}(x) = -k/2$ if $k$ is even and $k \le 2d + 2$; $\Delta_k^{(1)}(x) = (1 - k)/2$ if
$k$ is odd and $k \le 2d + 1$; $\Delta_k^{(1)}(x) = (3 - k)/2$ if $k = 2d + 3$; and
$\Delta_k^{(1)}(x) = -d$ if $k \ge 2d + 4$.

Source: Yohan Hosten, *On the Variation of the Sum of Digits in the Zeckendorf Representation:
An Algorithm to Compute the Distribution and Mixing Properties*, Journal of Integer Sequences 27
(2024), Article 24.3.2, Lemma 27 (`jis-2024-24.3.2-lem-27`), second cylinder. -/
public theorem zeckAdicVariation_one_of_mem_cylinder_odd {x : ℕ → Bool}
    (hx : x ∈ zeckAdic) {d : ℕ} (h4 : x (2 * d + 4) = false) (h3 : x (2 * d + 3) = false)
    (h2 : x (2 * d + 2) = true)
    (hb : ∀ i, 1 ≤ i → i ≤ d → x (2 * i + 1) = false ∧ x (2 * i) = true) :
    zeckAdicVariation 1 x = -d ∧ ∀ k, 2 ≤ k →
      (k % 2 = 0 → k ≤ 2 * d + 2 → 2 * zeckAdicTruncVariation 1 k x = -k) ∧
      (k % 2 = 1 → k ≤ 2 * d + 1 → 2 * zeckAdicTruncVariation 1 k x = 1 - k) ∧
      (k = 2 * d + 3 → 2 * zeckAdicTruncVariation 1 k x = 3 - k) ∧
      (2 * d + 4 ≤ k → zeckAdicTruncVariation 1 k x = -d) := by
  have heven (k : ℕ) (hk : 2 ≤ k) (hk' : k < 2 * d + 3) (hp : k % 2 ≠ (2 * d + 3) % 2) :
      x k = true := by
    by_cases he : k = 2 * d + 2
    · simpa only [he] using h2
    · have h := (hb (k / 2) (by omega) (by omega)).2
      rwa [show 2 * (k / 2) = k by omega] at h
  obtain ⟨hlow, hhigh'⟩ := truncVariation_one_of_alternating_prefix hx
    ⟨by omega, h3, h4⟩ heven
  have hhigh (k : ℕ) (hk : 2 * d + 3 ≤ k) : zeckAdicTruncVariation 1 k x = -d := by
    rw [hhigh' k hk]
    omega
  refine ⟨zeckAdicVariation_eq_of_eventually (eventually_atTop.mpr ⟨_, hhigh⟩),
    fun k hk => ⟨?_, ?_, ?_, fun h => hhigh k (by omega)⟩⟩
  · intro hp h
    rw [hlow k (by omega) (by omega)]
    omega
  · intro hp h
    rw [hlow k (by omega) (by omega)]
    omega
  · rintro rfl
    rw [hhigh _ le_rfl]
    omega

/-- **The variation $\Delta^{(1)}$ on the cylinder $C_{00(10)^d}$.** Let $d \ge 0$ and let $x$ be a
Zeckendorf-adic integer in the cylinder $C_{00(10)^d}$, that is, one whose digits satisfy
$x_{2d+3} = x_{2d+2} = 0$ and $x_{2i+1} = 1$, $x_{2i} = 0$ for $1 \le i \le d$. Write
$\Delta_k^{(1)}(x)$ for the truncated variation of order $k$ and $\Delta^{(1)}(x)$ for the
variation, both for $r = 1$. Then $\Delta^{(1)}(x) = 1 - d$, and for every $k \ge 2$:
$\Delta_k^{(1)}(x) = (2 - k)/2$ if $k$ is even and $k \le 2d$; $\Delta_k^{(1)}(x) = (1 - k)/2$ if
$k$ is odd and $k \le 2d + 1$; and $\Delta_k^{(1)}(x) = 1 - d$ if $k \ge 2d + 2$.

Source: Yohan Hosten, *On the Variation of the Sum of Digits in the Zeckendorf Representation:
An Algorithm to Compute the Distribution and Mixing Properties*, Journal of Integer Sequences 27
(2024), Article 24.3.2, Lemma 27 (`jis-2024-24.3.2-lem-27`), first cylinder. -/
public theorem zeckAdicVariation_one_of_mem_cylinder_even {x : ℕ → Bool}
    (hx : x ∈ zeckAdic) {d : ℕ} (h3 : x (2 * d + 3) = false) (h2 : x (2 * d + 2) = false)
    (hb : ∀ i, 1 ≤ i → i ≤ d → x (2 * i + 1) = true ∧ x (2 * i) = false) :
    zeckAdicVariation 1 x = 1 - d ∧ ∀ k, 2 ≤ k →
      (k % 2 = 0 → k ≤ 2 * d → 2 * zeckAdicTruncVariation 1 k x = 2 - k) ∧
      (k % 2 = 1 → k ≤ 2 * d + 1 → 2 * zeckAdicTruncVariation 1 k x = 1 - k) ∧
      (2 * d + 2 ≤ k → zeckAdicTruncVariation 1 k x = 1 - d) := by
  have hodd (k : ℕ) (hk : 2 ≤ k) (hk' : k < 2 * d + 2) (hp : k % 2 ≠ (2 * d + 2) % 2) :
      x k = true := by
    have h := (hb (k / 2) (by omega) (by omega)).1
    rwa [show 2 * (k / 2) + 1 = k by omega] at h
  obtain ⟨hlow, hhigh'⟩ := truncVariation_one_of_alternating_prefix hx
    ⟨by omega, h2, h3⟩ hodd
  have hhigh (k : ℕ) (hk : 2 * d + 2 ≤ k) : zeckAdicTruncVariation 1 k x = 1 - d := by
    rw [hhigh' k hk]
    omega
  refine ⟨zeckAdicVariation_eq_of_eventually (eventually_atTop.mpr ⟨_, hhigh⟩),
    fun k hk => ⟨?_, ?_, hhigh k⟩⟩
  · intro hp h
    rw [hlow k (by omega) (by omega)]
    omega
  · intro hp h
    rw [hlow k (by omega) (by omega)]
    omega

end MetaMathlibExt
