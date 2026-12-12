/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.NLagrangeSpectrum
import Mathlib.Algebra.GCDMonoid.Nat

/-!
# Divisibility of the Lagrange and Markoff spectrum indices

For positive natural numbers $m$ and $n$ with $m \mid n$, the $n$-Lagrange and $n$-Markoff
spectra lie in the corresponding $m$-spectra. Taking $m = 1$ gives inclusion in the classical
spectra. The proof factors a maximizing divisor of $n$ and uses one factor to scale the
irrational witness or the pair of distinct irrational witnesses.

## References

* Brandon Dong, Soren Dupont, Evan M. O’Dorney, and W. Theo Waitkus,
  *Raney Transducers and the Lowest Point of the n-Lagrange Spectrum*, INTEGERS 25 (2025),
  Article A47, pp. 1–30, introduction, equations (3)–(4), and §3, Proposition 6 and
  Corollary 7 (p. 6, equations (8)–(9)).
-/

namespace MetaMathlibExt

@[expose] public section

/-- **$n$-Lagrange spectrum.** For a natural number $n$, the $n$-Lagrange spectrum $L_n$ is the set
of real numbers $\alpha$ such that $\lambda_n(\xi) = \alpha$ for some irrational real number
$\xi$, where $\lambda_n$ is the $n$-Lagrange approximability; only finite values of $\lambda_n$
count. For $n = 1$ this is the classical Lagrange spectrum $L$.

Source: Brandon Dong, Soren Dupont, Evan M. O'Dorney and W. Theo Waitkus, *Raney Transducers and the
Lowest Point of the n-Lagrange Spectrum*, INTEGERS 25 (2025), Article A47,
Introduction, equation (3). -/
def nLagrangeSpectrum (n : ℕ) : Set ℝ :=
  {α | ∃ ξ : ℝ, Irrational ξ ∧ nLagrangeApproximability n ξ = α}

/-- **Membership in the $n$-Lagrange spectrum.** For every natural number $n$ and real number
$\alpha$, $\alpha$ lies in the $n$-Lagrange spectrum $L_n$ if and only if $\alpha = \lambda_n(\xi)$
for some irrational real number $\xi$, where $\lambda_n$ is the $n$-Lagrange approximability.

Source: Brandon Dong, Soren Dupont, Evan M. O'Dorney and W. Theo Waitkus, *Raney Transducers and the
Lowest Point of the n-Lagrange Spectrum*, INTEGERS 25 (2025), Article A47,
Introduction, equation (3). -/
theorem mem_nLagrangeSpectrum (n : ℕ) (α : ℝ) :
    α ∈ nLagrangeSpectrum n ↔ ∃ ξ : ℝ, Irrational ξ ∧ nLagrangeApproximability n ξ = α :=
  Iff.rfl

/-- **The $n$-Markoff spectrum.** For a natural number $n$ and irrational numbers $\xi \ne \xi'$,
the $n$-Markoff approximability $\mu_n(\xi, \xi')$ is the extended real number
$\sup_{(s, t) \in \mathbb{Z}^2 \setminus \{0\}}
\gcd(t, n) \, |\xi - \xi'| / (|s - t\xi| \, |s - t\xi'|)$. The $n$-Markoff spectrum $M_n$ is the
set of real numbers $\alpha$ such that $\mu_n(\xi, \xi') = \alpha$ for some irrational numbers
$\xi \ne \xi'$. For $n = 1$ this is the classical Markoff spectrum $M$.

Source: Brandon Dong, Soren Dupont, Evan M. O'Dorney and W. Theo Waitkus, *Raney Transducers and the
Lowest Point of the n-Lagrange Spectrum*, INTEGERS 25 (2025), Article A47,
Introduction, equation (4). -/
def nMarkoffSpectrum (n : ℕ) : Set ℝ :=
  {α | ∃ ξ ξ' : ℝ, Irrational ξ ∧ Irrational ξ' ∧ ξ ≠ ξ' ∧ nMarkoffApproximability n ξ ξ' = α}

/-- **Membership in the $n$-Markoff spectrum.** For every natural number $n$ and real number
$\alpha$, $\alpha$ lies in the $n$-Markoff spectrum $M_n$ if and only if $\alpha = \mu_n(\xi, \xi')$
for some distinct irrational real numbers $\xi$ and $\xi'$, where $\mu_n$ is the $n$-Markoff
approximability.

Source: Brandon Dong, Soren Dupont, Evan M. O'Dorney and W. Theo Waitkus, *Raney Transducers and the
Lowest Point of the n-Lagrange Spectrum*, INTEGERS 25 (2025), Article A47,
Introduction, equation (4). -/
theorem mem_nMarkoffSpectrum (n : ℕ) (α : ℝ) :
    α ∈ nMarkoffSpectrum n ↔
      ∃ ξ ξ' : ℝ, Irrational ξ ∧ Irrational ξ' ∧ ξ ≠ ξ' ∧ nMarkoffApproximability n ξ ξ' = α :=
  Iff.rfl

-- The scaled divisors of m are divisors of m * k and include a maximizing one.
private theorem exists_divisor_scale_sup_eq {m k : ℕ} (hm : m ≠ 0) (hn : m * k ≠ 0)
    (f : ℕ → EReal) :
    ∃ a : ℕ, a ≠ 0 ∧ m.divisors.sup (fun b => f (b * a)) = (m * k).divisors.sup f := by
  obtain ⟨g, hg, hmax⟩ := Finset.exists_mem_eq_sup _ (Nat.nonempty_divisors.mpr hn) f
  obtain ⟨b, a, hb, ha, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul (Nat.mem_divisors.mp hg).1
  have ha₀ : a ≠ 0 := fun h => (Nat.pos_of_mem_divisors hg).ne' (by simp [h])
  refine ⟨a, ha₀, le_antisymm (Finset.sup_le fun d hd => ?_) ?_⟩
  · exact Finset.le_sup (Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul (Nat.mem_divisors.mp hd).1 ha, hn⟩)
  · rw [hmax]
    exact Finset.le_sup (f := fun d => f (d * a)) (Nat.mem_divisors.mpr ⟨hb, hm⟩)

private theorem spectra_subset_of_dvd {m n : ℕ} (hm : 1 ≤ m) (hmn : m ∣ n) (hn : 1 ≤ n) :
    nLagrangeSpectrum n ⊆ nLagrangeSpectrum m ∧ nMarkoffSpectrum n ⊆ nMarkoffSpectrum m := by
  obtain ⟨k, rfl⟩ := hmn
  constructor
  · intro α hα
    obtain ⟨ξ, hξ, hvalue⟩ := (mem_nLagrangeSpectrum _ _).mp hα
    have hξ₁ : Irrational (ξ + 1) := by simpa using hξ.add_intCast 1
    have hlarge := (nApproximability_eq_sup_divisors _ hn ξ (ξ + 1) hξ hξ₁ (by simp)).1
    obtain ⟨a, ha, hsup⟩ := exists_divisor_scale_sup_eq (Nat.ne_of_gt hm) (Nat.ne_of_gt hn)
      (fun g => nLagrangeApproximability 1 (g * ξ))
    have hscaled : Irrational ((a : ℝ) * ξ) := irrational_natCast_mul_iff.mpr ⟨ha, hξ⟩
    have hscaled₁ : Irrational ((a : ℝ) * ξ + 1) := by simpa using hscaled.add_intCast 1
    have hsmall := (nApproximability_eq_sup_divisors _ hm _ _ hscaled hscaled₁ (by simp)).1
    refine (mem_nLagrangeSpectrum _ _).mpr ⟨a * ξ, hscaled, ?_⟩
    calc
      _ = _ := hsmall
      _ = (m * k).divisors.sup (fun g => nLagrangeApproximability 1 (g * ξ)) := by
        simpa only [Nat.cast_mul, mul_assoc] using hsup
      _ = α := hlarge.symm.trans hvalue
  · intro α hα
    obtain ⟨ξ, ξ', hξ, hξ', hne, hvalue⟩ := (mem_nMarkoffSpectrum _ _).mp hα
    have hlarge := (nApproximability_eq_sup_divisors _ hn _ _ hξ hξ' hne).2
    obtain ⟨a, ha, hsup⟩ := exists_divisor_scale_sup_eq (Nat.ne_of_gt hm) (Nat.ne_of_gt hn)
      (fun g => nMarkoffApproximability 1 (g * ξ) (g * ξ'))
    have hscaled : Irrational ((a : ℝ) * ξ) := irrational_natCast_mul_iff.mpr ⟨ha, hξ⟩
    have hscaled' : Irrational ((a : ℝ) * ξ') := irrational_natCast_mul_iff.mpr ⟨ha, hξ'⟩
    have hne' : (a : ℝ) * ξ ≠ (a : ℝ) * ξ' :=
      mul_right_injective₀ (by exact_mod_cast ha) |>.ne hne
    have hsmall := (nApproximability_eq_sup_divisors _ hm _ _ hscaled hscaled' hne').2
    refine (mem_nMarkoffSpectrum _ _).mpr ⟨a * ξ, a * ξ', hscaled, hscaled', hne', ?_⟩
    calc
      _ = _ := hsmall
      _ = (m * k).divisors.sup (fun g => nMarkoffApproximability 1 (g * ξ) (g * ξ')) := by
        simpa only [Nat.cast_mul, mul_assoc] using hsup
      _ = α := hlarge.symm.trans hvalue

/-- **Divisibility inclusions of the $n$-Lagrange and $n$-Markoff spectra.** Let $m$ and $n$
be natural numbers with $m \ge 1$, $n \ge 1$ and $m \mid n$, and write $L_k$ and $M_k$ for the
$k$-Lagrange and $k$-Markoff spectra. Then $L_n \subseteq L_m$ and $M_n \subseteq M_m$; in
particular $L_n \subseteq L_1$ and $M_n \subseteq M_1$, where $L_1$ and $M_1$ are the
classical Lagrange and Markoff spectra.

Source: Brandon Dong, Soren Dupont, Evan M. O'Dorney and W. Theo Waitkus, *Raney Transducers and the
Lowest Point of the n-Lagrange Spectrum*, INTEGERS 25 (2025), Article A47,
Corollary 7 (`integers-2025-A47-cor-7`), equations (8) and (9). -/
public theorem nSpectrum_subset_of_dvd (m n : ℕ) (hm : 1 ≤ m) (hmn : m ∣ n) (hn : 1 ≤ n) :
    (nLagrangeSpectrum n ⊆ nLagrangeSpectrum m ∧ nMarkoffSpectrum n ⊆ nMarkoffSpectrum m) ∧
      nLagrangeSpectrum n ⊆ nLagrangeSpectrum 1 ∧ nMarkoffSpectrum n ⊆ nMarkoffSpectrum 1 :=
  ⟨spectra_subset_of_dvd hm hmn hn, spectra_subset_of_dvd le_rfl (one_dvd n) hn⟩

end

end MetaMathlibExt
