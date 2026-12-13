/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.HopfAlgebra.PolynomialLattice.Carries
import Mathlib.Tactic

/-!
# The split detecting exactly one prime-power level
-/

public section
open Finset
namespace PolynomialLattice
variable {p : ℕ} (hp : p.Prime)
include hp

lemma one_carry (j : ℕ) : carries p (p ^ j) (p ^ (j + 1) - p ^ j) = {j + 1} := by
  let a := p ^ j; let N := p ^ (j + 1)
  have ha : 0 < a := pow_pos hp.pos _
  have hlt : a < N := Nat.pow_lt_pow_right hp.one_lt (by omega)
  have eq : a + (N - a) = N := by omega
  have hc := count_carries hp a (N - a)
  rw [eq, Nat.factorization_choose_prime_pow hp hlt.le ha.ne', Nat.factorization_pow_self hp] at hc
  have hn : j + 1 ≤ N := by simpa [N, Nat.log_pow hp.one_lt] using Nat.log_le_self p N
  have hmem : j + 1 ∈ carries p a (N - a) := by
    simp only [carries, mem_filter, mem_Ico, eq]; refine ⟨⟨by omega, by omega⟩, ?_⟩
    change N ≤ a % N + (N - a) % N
    rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega), eq]
  obtain ⟨k, h⟩ := card_eq_one.mp (show (carries p a (N - a)).card = 1 by omega)
  rw [h] at hmem; exact h.trans (congrArg singleton (mem_singleton.mp hmem).symm)

lemma bit_step (s : ℕ → Bool) (j : ℕ) : mass p s (p ^ (j + 1)) =
    mass p s (p ^ j) + mass p s (p ^ (j + 1) - p ^ j) + (if s j then 1 else 0) := by
  have he := mass_add hp s (p ^ j) (p ^ (j + 1) - p ^ j)
  have hl : p ^ j ≤ p ^ (j + 1) := Nat.pow_le_pow_right hp.pos (by omega)
  rw [Nat.add_sub_of_le hl] at he
  cases h : s j <;> simpa [chosen, one_carry hp, filter_singleton, h] using he

lemma split_nonpower {n : ℕ} (hn : 1 < n) (h : ¬ ∃ j, n = p ^ (j + 1)) :
    ∃ i, 0 < i ∧ i < n ∧ (n.choose i).factorization p = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  by_contra! hem
  have e := Choose.eq_pow_multiplicity_of_choose_modEq_zero_nat (p := p) (by omega : 0 < n)
    (fun i hi => Nat.modEq_zero_iff_dvd.mpr <| (hp.dvd_iff_one_le_factorization
      (Nat.choose_pos (by have := (mem_Icc.mp hi).2; omega)).ne').mpr (by
        have := hem i (by have := (mem_Icc.mp hi).1; omega) (by have := (mem_Icc.mp hi).2; omega)
        omega))
  cases hx : multiplicity p n with
  | zero => rw [hx, pow_zero] at e; omega
  | succ j => exact h ⟨j, hx ▸ e⟩

/-- **Two integral carry weights agree if they agree at the one-carry splits.**
Fix a prime $p$. Let two nonnegative integer weights agree in degrees zero and one.
Suppose each addition defect lies between zero and the $p$-valuation of the corresponding
binomial coefficient. If the two weights have the same defect at the split of each $p^{j+1}$
into $p^j$ and $p^{j+1}-p^j$, then the weights agree at every degree.

Source: Derived here for the classification posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.C, Exercise 16, printed p. 292. -/
lemma weight_ext (u v : ℕ → ℕ) (h0 : u 0 = v 0) (h1 : u 1 = v 1)
    (hu : ∀ i j, u i + u j ≤ u (i + j) ∧ u (i + j) ≤ u i + u j + ((i + j).choose i).factorization p)
    (hv : ∀ i j, v i + v j ≤ v (i + j) ∧ v (i + j) ≤ v i + v j + ((i + j).choose i).factorization p)
    (he : ∀ j, u (p ^ (j + 1)) - (u (p ^ j) + u (p ^ (j + 1) - p ^ j)) =
      v (p ^ (j + 1)) - (v (p ^ j) + v (p ^ (j + 1) - p ^ j))) : u = v := by
  funext n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | n; · exact h0
    rcases n with _ | n; · exact h1
    let N := n + 2
    by_cases h : ∃ j, N = p ^ (j + 1)
    · obtain ⟨j,hj⟩ := h; let a := p ^ j
      have ha : 0 < a := pow_pos hp.pos _
      have hl : a < N := hj ▸ Nat.pow_lt_pow_right hp.one_lt (by omega)
      have eq : a + (N - a) = N := by omega
      have h₁ := (hu a (N - a)).1; have h₂ := (hv a (N - a)).1; rw [eq] at h₁ h₂
      have e := he j; rw [← hj] at e
      have h₃ := ih a hl; have h₄ := ih (N - a) (show N - a < N by omega)
      change u N = v N; change u N - (u a + u (N - a)) = v N - (v a + v (N - a)) at e; omega
    · obtain ⟨i,hp',hl,hz⟩ := split_nonpower hp (show 1 < N by dsimp [N]; omega) h
      have eq : i + (N - i) = N := by omega
      have h₁ := hu i (N - i); have h₂ := hv i (N - i); rw [eq, hz] at h₁ h₂
      have h₃ := ih i hl; have h₄ := ih (N - i) (show N - i < N by omega)
      change u N = v N; omega

end PolynomialLattice
