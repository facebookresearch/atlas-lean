/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Extremal allocation of finite-stratum detection probes

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, uniform sampling and Algorithm 2.24, p. 24; §3.2, Proposition 3.5, p. 53. Vadhan uses
random samples and studies correctness across inputs. The finite-stratum no-replacement audit and
its extremal allocations are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.ConcentratedStratumAuditExtrema

/-- **Probability of missing every defective item.** A population starts with $N$ items, of which
$G$ are good. On successive uniform draws from the remaining items, a surviving all-good path draws
its next good item with probability $(G-k)/(N-k)$ after $k$ draws. Natural subtraction makes the
miss probability zero past exhaustion of the good items. The rule is interpreted only up to the
population size.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, uniform sampling and Algorithm 2.24, p. 24; §3.2, Proposition 3.5, p. 53. Vadhan
discusses finite uniform sampling. This no-replacement audit model is specified here. -/
noncomputable def miss (N G : ℕ) : ℕ → ℝ
  | 0 => 1
  | k+1 => miss N G k*((G-k:ℕ):ℝ)/(N-k:ℕ)

/-- **Worst and best splits of a fixed two-stratum inspection budget.** Both independent strata have
size $N$ and $G\le N$ good items. Allocate a total of $T\le N$ inspections between them, with counts
fixed before sampling, and sample uniformly without replacement in each stratum, independently
across the strata. The probability of no detection is smallest when all inspections go to one
stratum, and largest when the two inspection counts differ by at most one. In particular,
concentrating rather than balancing weakly improves detection in this model. No strictness is
asserted when a stratum is entirely good or all admissible splits already guarantee detection.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, uniform sampling and Algorithm 2.24, p. 24; §3.2, Proposition 3.5, p. 53. Vadhan samples
finite inputs and studies tapes correct on an entire input set. The finite-stratum allocation
extremum is proved here. -/
theorem split (N G : ℕ) (valid : G ≤ N) (a b : ℕ) (room : a + b ≤ N) :
    let H := miss N G
    H (a+b) ≤ H a*H b ∧ H a*H b ≤ H ((a+b)/2)*H ((a+b+1)/2) := by
  intro H
  let ratio := fun k : ℕ ↦ ((G-k:ℕ):ℝ)/(N-k:ℕ)
  have next k : H (k+1)=H k*ratio k := by dsimp [H,miss,ratio]; ring
  have nn k : 0≤H k := by
    induction k with
    | zero => exact zero_le_one
    | succ k ih => rw [next]; exact mul_nonneg ih (by dsimp [ratio]; positivity)
  have decreasing k l (kl : k≤l) (ln : l<N) : ratio l≤ratio k := by
    dsimp [ratio]; by_cases lg : l≤G
    · have kn : k≤N := by omega
      have kg : k≤G := by omega
      have ln' : 0<((N-l:ℕ):ℝ) := by exact_mod_cast Nat.sub_pos_of_lt ln
      have kn' : 0<((N-k:ℕ):ℝ) := by exact_mod_cast Nat.sub_pos_of_lt (by omega : k<N)
      apply (div_le_div_iff₀ ln' kn').mpr
      push_cast [Nat.cast_sub lg,Nat.cast_sub kg,Nat.cast_sub ln.le,Nat.cast_sub kn]
      have dl : (0:ℝ)≤l-k := by exact_mod_cast (show (k:ℝ)≤l by exact_mod_cast kl) |> sub_nonneg.mpr
      have dg : (G:ℝ)≤N := by exact_mod_cast valid
      nlinarith [mul_nonneg dl (sub_nonneg.mpr dg)]
    · rw [Nat.sub_eq_zero_of_le (le_of_not_ge lg)]; simp only [Nat.cast_zero,zero_div]; positivity
  have move k l (kl : k≤l) (ln : l<N) : H k*H (l+1)≤H (k+1)*H l := by
    rw [next,next]
    have z := mul_le_mul_of_nonneg_left (decreasing k l kl ln) (mul_nonneg (nn k) (nn l))
    convert z using 1 <;> ring
  have low k l (kl : k≤l) (sz : k+l≤N) : H (k+l)≤H k*H l := by
    induction k generalizing l with
    | zero => simp [H,miss]
    | succ k ih => calc
        H (k+1+l) = H (k+(l+1)) := by congr 1; omega
        _ ≤ H k*H (l+1) := ih _ (by omega) (by omega)
        _ ≤ H (k+1)*H l := move _ _ (by omega) (by omega)
  have high k d (sz : k+(k+d)≤N) : H k*H (k+d)≤H ((k+(k+d))/2)*H ((k+(k+d)+1)/2) := by
    induction d using Nat.strong_induction_on generalizing k with
    | ind d ih =>
      by_cases near : d≤1
      · have eq : (k+(k+d))/2=k := by omega
        have eq' : (k+(k+d)+1)/2=k+d := by omega
        rw [eq,eq']
      · have step := move k (k+d-1) (by omega) (by omega)
        have recu := ih (d-2) (by omega) (k+1) (by omega)
        have h1 : k+d-1+1=k+d := by omega
        have h2 : k+1+(d-2)=k+d-1 := by omega
        have h3 : k+1+(k+1+(d-2))=k+(k+d) := by omega
        rw [h1] at step; rw [h3,h2] at recu; exact step.trans recu
  have ordered k l (kl : k≤l) (sz : k+l≤N) :
      H (k+l)≤H k*H l ∧ H k*H l≤H ((k+l)/2)*H ((k+l+1)/2) := by
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le kl; exact ⟨low _ _ kl sz,high _ _ sz⟩
  rcases le_total a b with h|h
  · exact ordered _ _ h room
  · simpa [Nat.add_comm b a,mul_comm (H b) (H a)] using ordered b a h (by omega)

end MathlibExt.Probability.ConcentratedStratumAuditExtrema
