/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.ArithmeticFunction.Defs
public import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# Monotone additive functions are logarithms

The integers next to a power of $a$ are coprime to $a$. They let us compare the values of $f$
at powers of $a$ to the exponent times $f(a)$, with an error independent of the exponent.
-/

namespace ArithmeticFunction
open Real

private lemma adjacent_power_bounds {f : ℕ → ℝ}
    (hmono : MonotoneOn f (Set.Ici 1))
    (hadd : ∀ a b : ℕ, 0 < a → 0 < b → a.Coprime b → f (a*b) = f a + f b)
    {a : ℕ} (ha : 2 ≤ a) (r : ℕ) :
    (r : ℝ)*f a - f a ≤ f (a^r) ∧ f (a^r) ≤ r*f a + f (a+1) := by
  have h1 : f 1 = 0 := by
    have h := hadd 1 1 (by decide) (by decide) (by decide); simp at h; linarith
  have nonneg {b : ℕ} (hb : 0 < b) : 0 ≤ f b := h1 ▸ hmono (by decide : 1 ∈ Set.Ici 1) hb hb
  have hfa := nonneg (by omega : 0 < a)
  have adj (i : ℕ) : (i : ℝ)*f a ≤ f (a^(i+1)-1) ∧ f (a^(i+1)+1) ≤ i*f a + f (a+1) := by
    induction i with
    | zero => simpa using nonneg (by omega : 0 < a-1)
    | succ i ih =>
      let v := a^(i+1)
      have hv : 2 ≤ v := (Nat.one_lt_pow (by omega) (by omega : 1 < a))
      have hd : a ∣ v := dvd_pow_self _ (Nat.succ_ne_zero i)
      have hminus : a.Coprime (v-1) := Nat.Coprime.of_dvd_left hd
        ((Nat.coprime_self_sub_right (by omega : 1 ≤ v)).mpr (Nat.coprime_one_right v))
      have hplus : a.Coprime (v+1) := Nat.Coprime.of_dvd_left hd (by simp : v.Coprime (v+1))
      have hl : a*(v-1) ≤ a*v-1 := by rw [Nat.mul_sub]; simp; omega
      have hu : a*v+1 ≤ a*(v+1) := by rw [Nat.mul_add]; simp; omega
      change _ ≤ f (a^(i+1+1)-1) ∧ f (a^(i+1+1)+1) ≤ _
      rw [pow_succ' a (i+1)]
      have hlpos : 0 < a*(v-1) := Nat.mul_pos (by omega) (by omega)
      have L := hmono (a := a*(v-1)) (b := a*v-1) hlpos (hlpos.trans_le hl) hl
      have U := hmono (a := a*v+1) (b := a*(v+1)) (by change 1 ≤ a*v+1; omega)
        (by change 0 < a*(v+1); positivity) hu
      rw [hadd _ _ (by omega) (by omega) hminus] at L
      rw [hadd _ _ (by omega) (by omega) hplus] at U
      change (i : ℝ)*f a ≤ f (v-1) ∧ f (v+1) ≤ i*f a + f (a+1) at ih
      change _ ≤ f (a*v-1) ∧ f (a*v+1) ≤ _
      push_cast; constructor <;> linarith [ih.1, ih.2]
  cases r with
  | zero => simpa [h1] using And.intro hfa (nonneg (by omega : 0 < a+1))
  | succ r =>
    have hv : 2 ≤ a^(r+1) := Nat.one_lt_pow (by omega) (by omega)
    have L := hmono (a := a^(r+1)-1) (b := a^(r+1)) (by change 1 ≤ _; omega)
      (by change 1 ≤ _; omega) (by omega)
    have U := hmono (a := a^(r+1)) (b := a^(r+1)+1) (by change 1 ≤ _; omega)
      (by change 1 ≤ _; omega) (by omega)
    push_cast; constructor <;> linarith [(adj r).1, (adj r).2]

private lemma unbounded_scale {x C : ℝ} (h : ∀ r : ℕ, r*x ≤ C) : x ≤ 0 := by
  by_contra! hx
  obtain ⟨r, hr⟩ := exists_nat_gt (C/x)
  exact (not_lt_of_ge (h r)) ((div_lt_iff₀ hx).mp hr)

/-- **Erdős's characterization of the logarithm.** A nondecreasing real function on positive
integers that adds on products of coprime positive integers is $c\log n$ for a constant $c\ge0$.
There is no assumption of additivity on noncoprime products and no assertion at zero.

Source: K. Kovács, [*On a conjecture concerning additive arithmetical functions II*](https://publi.math.unideb.hu/load_doi.php?pdoi=10_5486_PMD_1997_1829), Theorem 1 (Erdős), p. 177. -/
public theorem monotone_coprime_additive_eq_log {f : ℕ → ℝ} (hm : MonotoneOn f (Set.Ici 1))
    (ha : ∀ a b : ℕ, 0 < a → 0 < b → a.Coprime b → f (a * b) = f a + f b) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ n : ℕ, 0 < n → f n = c * log n := by
  have h1 : f 1 = 0 := by
    have h := ha 1 1 (by decide) (by decide) (by decide); simp at h; linarith
  have f2 : 0 ≤ f 2 := h1 ▸ hm (by decide : 1 ∈ Set.Ici (1 : ℕ))
    (by decide : 2 ∈ Set.Ici 1) (by decide)
  have hl : 0 < log 2 := log_pos (by norm_num)
  refine ⟨f 2 / log 2, div_nonneg f2 hl.le, fun n hn => ?_⟩
  rcases eq_or_ne n 1 with rfl | hne
  · simp [h1]
  have hn₂ : 2 ≤ n := by omega
  let A := log (n : ℝ) / log 2
  have hA : 0 ≤ A := div_nonneg (log_nonneg (by exact_mod_cast hn)) hl.le
  have bounds (r : ℕ) : (r : ℝ)*(f n - A*f 2) ≤ 2*f 2 + f 3 + f n ∧
      r*(A*f 2 - f n) ≤ 2*f 2 + f (n+1) := by
    let j := ⌊(r : ℝ)*A⌋₊
    have hj : (j : ℝ) ≤ r*A := Nat.floor_le (mul_nonneg (Nat.cast_nonneg r) hA)
    have hj' : (r : ℝ)*A < j+1 := Nat.lt_floor_add_one _
    have hlogeq : (r : ℝ)*A*log 2 = r*log n := by dsimp [A]; field_simp
    have low : 2^j ≤ n^r := by
      have hh := mul_le_mul_of_nonneg_right hj hl.le
      rw [hlogeq] at hh
      have h := (log_le_log_iff (by positivity : 0 < (2 : ℝ)^j) (by positivity : 0 < (n : ℝ)^r)).mp
        (by simpa only [log_pow] using hh)
      exact_mod_cast h
    have high : n^r ≤ 2^(j+1) := by
      have hh := mul_le_mul_of_nonneg_right hj'.le hl.le
      rw [hlogeq] at hh
      have h := (log_le_log_iff (by positivity : 0 < (n : ℝ)^r)
        (by positivity : 0 < (2 : ℝ)^(j+1))).mp
        (by simpa only [log_pow, Nat.cast_succ] using hh)
      exact_mod_cast h
    have mono {a b : ℕ} (h₀ : 0 < a) (h : a ≤ b) : f a ≤ f b := hm h₀ (h₀.trans_le h) h
    have hL := mono (pow_pos (by decide : 0 < 2) j) low
    have hU := mono (pow_pos hn r) high
    have B := adjacent_power_bounds hm ha hn₂ r
    have B₀ := adjacent_power_bounds hm ha (by decide : 2 ≤ 2) j
    have B₁ := adjacent_power_bounds hm ha (by decide : 2 ≤ 2) (j+1)
    push_cast at B₁
    change _ ≤ _ ∧ _ ≤ ((j : ℝ)+1)*f 2 + f 3 at B₁
    constructor <;> nlinarith [B.1, B.2, B₀.1, B₁.2, mul_le_mul_of_nonneg_right hj f2,
      mul_le_mul_of_nonneg_right hj'.le f2]
  have hle := unbounded_scale (fun r => (bounds r).1)
  have hge := unbounded_scale (fun r => (bounds r).2)
  change f n = f 2 / log 2 * log n
  rw [show f 2 / log 2 * log n = A*f 2 by dsimp [A]; ring]; linarith

/-- **Monotone multiplicative functions are powers.** A real multiplicative arithmetic function
nondecreasing on the positive integers and satisfying $f(2)>1$ has $f(n)=n^\alpha$ there for
some $\alpha>0$. Multiplicativity is required only for coprime factors.

Source: K. Kovács, [*On a conjecture concerning additive arithmetical functions II*](https://publi.math.unideb.hu/load_doi.php?pdoi=10_5486_PMD_1997_1829), p. 177, Theorem 1 (Erdős). The multiplicative statement is derived here by taking logarithms. -/
public theorem monotone_multiplicative_eq_rpow {f : ArithmeticFunction ℝ}
    (hf : f.IsMultiplicative) (hm : MonotoneOn f (Set.Ici 1)) (h2 : 1 < f 2) :
    ∃ α : ℝ, 0 < α ∧ ∀ n : ℕ, 0 < n → f n = (n : ℝ) ^ α := by
  have hpos {n : ℕ} (hn : 0 < n) : 0 < f n := by
    have H := hm (a := 1) (b := n) (by decide) hn hn
    rw [hf.map_one] at H; linarith
  let g (n : ℕ) := log (f n)
  have hg : MonotoneOn g (Set.Ici 1) := fun i hi j hj hij =>
    Real.log_le_log (hpos hi) (hm hi hj hij)
  have hga (i j : ℕ) (hi : 0 < i) (hj : 0 < j) (hij : i.Coprime j) : g (i*j) = g i + g j := by
    simp only [g, hf.map_mul_of_coprime hij, log_mul (hpos hi).ne' (hpos hj).ne']
  obtain ⟨α, hα, h⟩ := monotone_coprime_additive_eq_log hg hga
  refine ⟨α, lt_of_le_of_ne hα (fun he => ?_), fun n hn => ?_⟩
  · have hh := h 2 (by decide)
    simp only [g, ← he, zero_mul] at hh
    exact (Real.log_pos h2).ne' hh
  · rw [rpow_def_of_pos (by exact_mod_cast hn) α, mul_comm, ← h n hn]
    exact (exp_log (hpos hn)).symm

end ArithmeticFunction
