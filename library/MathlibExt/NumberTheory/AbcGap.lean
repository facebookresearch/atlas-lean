/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.AbcConjecture

/-!
# A gap bound from the abc conjecture

We assume `MetaMathlibExt.AbcConjecture`, the signed form with a constant whose statement is
that of the target `MetaMathlibExt.abc_conjecture` in `WantedExt`; the target itself is not
imported. The equivalence `MetaMathlibExt.abcConjecture_iff_finite` gives the positive form
with finitely many exceptions. After dividing the summands by their gcd we apply that form to
$x+y=z$. Coprimality of $x$ and $y$ also gives coprimality of each with $z$.
-/

@[expose] public section

namespace MetaMathlibExt

open UniqueFactorizationMonoid

/-- **Gaps between positive integers under abc.** Assuming abc, for every real $\delta > 0$
there is a real $K \ge 1$ such that all positive integers $a,b$ with $c = a + b$ satisfy
$c \le K \operatorname{rad}(ac) b c^\delta$. No coprimality assumption is needed (derived here). -/
theorem abc_gap_bound (habc : MetaMathlibExt.AbcConjecture) {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c →
      (c : ℝ) ≤ K * (radical (a * c) : ℕ) * b * (c : ℝ) ^ δ := by
  obtain ⟨M, hM⟩ := ((habc.finite (δ / 3) (by positivity)).image fun t => t.2.2).bddAbove
  let K := (M : ℝ) + 1
  have hK : 1 ≤ K := by unfold K; simp
  have pk : 0 < K := by linarith
  refine ⟨K, hK, ?_⟩
  rintro a b _ ha hb rfl
  obtain ⟨x, y, hxy, hx, hy⟩ := Nat.exists_coprime a b
  let g := a.gcd b
  change a = x * g at hx
  change b = y * g at hy
  have hg : 0 < g := Nat.gcd_pos_of_pos_left b ha
  have px : 0 < x := Nat.pos_of_mul_pos_right (hx ▸ ha : 0 < x * g)
  have py : 0 < y := Nat.pos_of_mul_pos_right (hy ▸ hb : 0 < y * g)
  have hz : a + b = (x + y) * g := by rw [add_mul, ← hx, ← hy]
  have le : x + y ≤ a + b := hz.symm ▸ Nat.le_mul_of_pos_right _ hg
  let R := radical (x * y * (x + y))
  have pR : (1 : ℝ) ≤ R := by exact_mod_cast Nat.radical_pos _
  have pc : (1 : ℝ) ≤ (↑(a + b : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ a + b)
  have main : (↑(x + y : ℕ) : ℝ) ≤ K * R * (↑(a + b : ℕ) : ℝ) ^ δ := by
    by_cases h : (R : ℝ) ^ (1 + δ / 3) < ↑(x + y : ℕ)
    · have sm : x + y ≤ M := hM ⟨(x, y, x + y), ⟨px, py, rfl, hxy, h⟩, rfl⟩
      calc
        _ ≤ (M : ℝ) := by exact_mod_cast sm
        _ ≤ K := by unfold K; linarith
        _ ≤ K * R := le_mul_of_one_le_right (by linarith) pR
        _ ≤ _ := le_mul_of_one_le_right (by positivity) (Real.one_le_rpow pc hδ.le)
    · have rle : (R : ℝ) ≤ (↑(a + b : ℕ) : ℝ) ^ 3 := by
        suffices R ≤ (a + b) ^ 3 by exact_mod_cast this
        refine (Nat.radical_le_self_iff.mpr (by positivity : x * y * (x + y) ≠ 0)).trans ?_
        rw [show (a + b) ^ 3 = (a + b) * (a + b) * (a + b) by ring]
        gcongr <;> omega
      apply (le_of_not_gt h).trans
      rw [Real.rpow_add (by linarith : (0 : ℝ) < R), Real.rpow_one]
      have e : ((↑(a + b : ℕ) : ℝ) ^ 3) ^ (δ / 3) = (↑(a + b : ℕ) : ℝ) ^ δ := by
        rw [← Real.rpow_natCast_mul (by positivity)]
        norm_num; ring_nf
      exact mul_le_mul (le_mul_of_one_le_left (by positivity) hK)
        ((Real.rpow_le_rpow (by positivity) rle (by positivity)).trans_eq e)
        (by positivity) (by positivity)
  have rd : R ≤ radical (a * (a + b)) * y := by
    apply Nat.le_of_dvd (mul_pos (Nat.radical_pos _) py)
    unfold R
    rw [mul_right_comm]
    have dv : x * (x + y) ∣ a * (a + b) := mul_dvd_mul (dvd_of_mul_right_eq g hx.symm)
      (dvd_of_mul_right_eq g hz.symm)
    exact radical_mul_dvd.trans
      (mul_dvd_mul (radical_dvd_radical dv (by positivity)) radical_dvd_self)
  calc
    _ = (↑(x + y : ℕ) : ℝ) * g := by exact_mod_cast hz
    _ ≤ K * R * (↑(a + b : ℕ) : ℝ) ^ δ * g := by gcongr
    _ ≤ K * (↑(radical (a * (a + b)) * y : ℕ) : ℝ) * (↑(a + b : ℕ) : ℝ) ^ δ * g := by gcongr
    _ = _ := by rw [Nat.cast_mul, show (b : ℝ) = y * (g : ℝ) by exact_mod_cast hy]; ring

end MetaMathlibExt
