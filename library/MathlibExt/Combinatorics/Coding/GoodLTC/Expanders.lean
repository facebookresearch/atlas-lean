/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Coding.GoodLTC.RateDistance.SquareAPI
public import MathlibExt.Combinatorics.SimpleGraph.CayleyExpander.SymmFamily
import MathlibExt.Combinatorics.SimpleGraph.CayleyExpander.SpecialLinearGroup
import MathlibExt.LinearAlgebra.Matrix.SpecialLinearGroup.TransvectionRelations
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Cayley expander families of every large even degree

This file proves `MathlibExt.Combinatorics.GoodLTC.exists_symmGen_isExpander`: for every `λ > 0`
there is `R₀` such that for every even `r ≥ R₀` there are arbitrarily large finite groups with a
labelled symmetric generating family of size `r` whose Cayley graph is a two-sided
`λ`-expander.

The groups are `SL₃(ZMod p)`, `p` prime. The twelve elementary transvections `E_ij(±1)` have a
two-sided spectral gap independent of `p`
(`MathlibExt.Combinatorics.CayleyExpander.hasBound_elementaryFamily`, an elementary finite form
of Shalom's bounded-generation proof of property (T) for `SL₃(ℤ)`). Iterated triple products make
the normalized bound `((12 - c) / 12) ^ 3 ^ n` as small as wanted; repairing the identity labels
and padding with copies and inverse pairs gives every large even size
(`exists_symmGen_isExpander_of_hasBound`).

In the source's construction (arXiv:2207.11929v1, Section 4, proof of Theorem 4.1) this role is
played by the explicit Cayley graphs of `PSL₂(𝔽_q)` of Theorem 2.17 and Proposition 2.18, which
bound only the second largest eigenvalue and have degrees near `p + 1` for primes `p ≡ 1 (mod 4)`.
The two-sided bound for every large even degree is proved here, by the route above.

`SymmGen.toSymmFamily` and `SymmFamily.toSymmGen` convert between the labelled symmetric generating
families of `MathlibExt.Combinatorics.Coding.GoodLTC.Basic` and the symmetric families of
`MathlibExt.Combinatorics.SimpleGraph.CayleyExpander.SymmFamily`; the two adjacency matrices agree
(`SymmGen.toSymmFamily_cayleyMatrix`).

## References

* I. Dinur, S. Evra, R. Livne, A. Lubotzky and S. Mozes, *Good locally testable codes*,
  arXiv:2207.11929, Section 2.
* G. A. Margulis, *Explicit constructions of concentrators*, Problems Inform. Transmission 9
  (1973), 325–332 (not read; unverified).
* Y. Shalom, *Bounded generation and Kazhdan's property (T)*, Publ. Math. IHÉS 90 (1999),
  145–168 (not read; unverified).
-/

namespace MathlibExt.Combinatorics.CayleyExpander.SymmFamily

open MathlibExt.Combinatorics.GoodLTC

variable {G : Type*} [Group G] {r : ℕ}

/-- **Labelled symmetric generating family of a symmetric family.** For a group $G$,
$r \in \mathbb{N}$ and a symmetric family $(g_i)_{i < r}$ of elements of $G$ indexed by
$\{0, \dots, r - 1\}$ with no identity label, the labelled symmetric generating family with the
same elements $g_i$ and the same involution of the labels.

Source: defined here. -/
def toSymmGen (S : SymmFamily G (Fin r)) (hS : S.NeOne) : SymmGen G r :=
  ⟨S.gen, S.inv, S.inv_inv, S.inv_ne, S.gen_inv, hS⟩

/-- **Expansion from an operator bound.** Let $G$ be a finite group, $r \in \mathbb{N}$,
$\lambda \in \mathbb{R}$ and $(g_i)_{i < r}$ a symmetric family of elements of $G$ indexed by
$\{0, \dots, r - 1\}$ with no identity label that has operator bound $\lambda r$. Then the
labelled symmetric generating family with the same elements and the same involution of the
labels is a $\lambda$-expander. -/
theorem isExpander_toSymmGen [Fintype G] (S : SymmFamily G (Fin r)) (hS : S.NeOne) {lam : ℝ}
    (hb : S.HasBound (lam * r)) : (S.toSymmGen hS).IsExpander lam := by
  intro f hf
  have h2 : ‖WithLp.toLp 2 (S.op f)‖ ^ 2 ≤ (lam * r * ‖WithLp.toLp 2 f‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (hb f hf) 2
  rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2] at h2
  simpa [op, toSymmGen, Real.norm_eq_abs, sq_abs] using h2

end MathlibExt.Combinatorics.CayleyExpander.SymmFamily

namespace MathlibExt.Combinatorics.GoodLTC

open Finset CayleyExpander

/-- **Symmetric family of a labelled symmetric generating family.** For a group $G$ and a labelled
symmetric generating family $(g_i)_{i < r}$ of $G$ with involution $\iota$ of the labels, the
symmetric family of elements of $G$ indexed by $\{0, \dots, r - 1\}$ with the same elements
$g_i$ and the same involution $\iota$.

Source: defined here. -/
def SymmGen.toSymmFamily {G : Type*} [Group G] {r : ℕ} (S : SymmGen G r) :
    SymmFamily G (Fin r) :=
  ⟨S.gen, S.invLabel, S.invLabel_invLabel, S.invLabel_ne, S.gen_invLabel⟩

/-- **The two adjacency matrices of a labelled symmetric generating family agree.** For a group $G$
and a labelled symmetric generating family $(g_i)_{i < r}$ of $G$, its adjacency matrix equals
the adjacency matrix of the same family viewed as a symmetric family indexed by
$\{0, \dots, r - 1\}$; both have entry at $(g, h)$ the number of labels $i$ with $g_i g = h$. -/
theorem SymmGen.toSymmFamily_cayleyMatrix {G : Type*} [Group G] [DecidableEq G]
    {r : ℕ} (S : SymmGen G r) : S.toSymmFamily.cayleyMatrix = S.cayleyMatrix :=
  rfl

/-- **Amplification of an operator bound.** Let $G$ be a finite group with an element $g_0 \ne 1$,
and $(s_i)_{i \in I}$ a symmetric family of elements of $G$ indexed by a finite set $I$ with an
even and positive number $d = |I|$ of labels, that has operator bound $\mu$, where $\mu \ge 0$.
Let $n \in \mathbb{N}$ and let $r$ be an even natural number with $d^{3^n} \le r$. Then there is
a labelled symmetric generating family $(g_i)_{i < r}$ of $G$ that is a $\lambda$-expander for

$$\lambda = 3 \Bigl(\frac{\mu}{d}\Bigr)^{3^n} + \frac{2}{|G|} + \frac{d^{3^n}}{r}.$$ -/
theorem exists_symmGen_isExpander_of_hasBound {G : Type} [Group G] [Fintype G] {ι : Type}
    [Fintype ι] (S : SymmFamily G ι) (hd0 : 0 < Fintype.card ι) (hd : Even (Fintype.card ι))
    {μ : ℝ} (hμ : 0 ≤ μ)
    (hS : S.HasBound μ) {g₀ : G} (hg₀ : g₀ ≠ 1) (n : ℕ) {r : ℕ} (hr : Even r)
    (hrm : Fintype.card ι ^ 3 ^ n ≤ r) :
    ∃ T : SymmGen G r, T.IsExpander
      (3 * (μ / Fintype.card ι) ^ 3 ^ n + 2 / Fintype.card G +
        (Fintype.card ι ^ 3 ^ n : ℕ) / r) := by
  set d := Fintype.card ι
  set m := d ^ 3 ^ n with hm
  have hm0 : 0 < m := pow_pos hd0 _
  have hmeven : Even m := (Nat.even_pow' (pow_ne_zero _ (by norm_num))).mpr hd
  obtain ⟨κ, _, P, hcard, hP⟩ := S.exists_power hμ hS n
  set e : κ ≃ Fin m := Fintype.equivFinOfCardEq hcard
  set P₁ := P.transfer e
  have hP₁ := hP.transfer e
  set Q := P₁.repair g₀
  have hQ := hP₁.repair g₀
  have hid := P₁.idCount_le hP₁ (pow_nonneg hμ _)
  have hQne := P₁.neOne_repair hg₀
  set q := r / m
  set t := r % m
  have hrqt : r = m * q + t := (Nat.div_add_mod r m).symm
  have ht : Even t := by
    have hr' : Even (m * q + t) := hrqt ▸ hr
    exact (Nat.even_add.mp hr').mp (hmeven.mul_right q)
  obtain ⟨u, hu⟩ := ht
  set W := (Q.copies (Fin q)).sum (pairFamily g₀ u)
  have hW := (hQ.copies (κ := Fin q)).sum (pairFamily g₀ u).hasBound_card
  have hWne := (hQne.copies (κ := Fin q)).sum (pairFamily_neOne hg₀ u)
  have hcardW : Fintype.card ((Fin q × Fin m) ⊕ (Fin u × Bool)) = r := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    have hmc : Fintype.card ι ^ 3 ^ n = m := rfl
    have := Nat.mul_comm m q
    omega
  set e₂ := Fintype.equivFinOfCardEq hcardW
  set lam := 3 * (μ / d) ^ 3 ^ n + 2 / Fintype.card G + (m : ℕ) / (r : ℝ)
  have hr0 : 0 < r := lt_of_lt_of_le hm0 hrm
  refine ⟨(W.transfer e₂).toSymmGen (hWne.transfer e₂), SymmFamily.isExpander_toSymmGen _ _ ?_⟩
  refine SymmFamily.HasBound.mono (hW.transfer e₂) ?_
  -- the numerical comparison
  have hcardP₁ : Fintype.card (Fin m) = m := Fintype.card_fin m
  rw [hcardP₁] at hid
  simp only [Fintype.card_fin, Fintype.card_prod, Fintype.card_bool]
  push_cast
  have hGpos : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr0
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm0
  have hqm : (q : ℝ) * m ≤ r := by
    have : q * m ≤ r := by rw [hrqt]; nlinarith
    exact_mod_cast this
  have htm : (u : ℝ) * 2 ≤ m := by
    have : t < m := Nat.mod_lt _ hm0
    have : u * 2 ≤ m := by omega
    exact_mod_cast this
  have hμk : (μ / d) ^ 3 ^ n * m = μ ^ 3 ^ n := by
    rw [hm, Nat.cast_pow, div_pow, div_mul_cancel₀]
    exact pow_ne_zero _ (by exact_mod_cast hd0.ne')
  -- (q * (μ^k + 2 * id) + 2u) ≤ lam * r
  have key : (q : ℝ) * (μ ^ 3 ^ n + 2 * P₁.idCount) + (u * 2 : ℝ) ≤ lam * r := by
    have hidm : (P₁.idCount : ℝ) ≤ μ ^ 3 ^ n + m / Fintype.card G := hid
    have hA : (q : ℝ) * (μ ^ 3 ^ n + 2 * P₁.idCount) ≤
        q * (3 * μ ^ 3 ^ n + 2 * m / Fintype.card G) := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      have : 2 * (m : ℝ) / Fintype.card G = 2 * (m / Fintype.card G) := by ring
      rw [this]
      linarith
    have hB : (q : ℝ) * (3 * μ ^ 3 ^ n + 2 * m / Fintype.card G) ≤
        r * (3 * (μ / d) ^ 3 ^ n + 2 / Fintype.card G) := by
      have : (q : ℝ) * (3 * μ ^ 3 ^ n + 2 * m / Fintype.card G) =
          (q * m) * (3 * (μ / d) ^ 3 ^ n + 2 / Fintype.card G) := by
        rw [← hμk]; field_simp
      rw [this]
      apply mul_le_mul_of_nonneg_right hqm
      positivity
    have hC : (m : ℝ) = (m : ℕ) / (r : ℝ) * r := by field_simp
    have : lam * r = r * (3 * (μ / d) ^ 3 ^ n + 2 / Fintype.card G) + (m : ℕ) / (r : ℝ) * r := by
      simp only [lam]; ring
    rw [this]
    linarith
  linarith [key]

/-- **Cayley expander families of every large even degree.** For every $\lambda > 0$ there is
$R_0 \in \mathbb{N}$ such that for every even $r \ge R_0$ and every $N \in \mathbb{N}$ there are
a finite group $G$ with $|G| \ge N$ and a labelled symmetric generating family $(g_i)_{i < r}$
of $G$ that is a $\lambda$-expander.

Source: derived here, by a route different from the source's. In the construction of I. Dinur,
S. Evra, R. Livne, A. Lubotzky and S. Mozes, *Good locally testable codes*, arXiv:2207.11929v1
(Section 4, proof of Theorem 4.1), this role is played by the explicit Cayley graphs of
Theorem 2.17 and Proposition 2.18, which bound only the second largest eigenvalue and have degrees
near $p + 1$ for primes $p \equiv 1 \pmod 4$. -/
theorem exists_symmGen_isExpander :
    ∀ lam : ℝ, 0 < lam → ∃ R₀ : ℕ, ∀ r ≥ R₀, Even r → ∀ N : ℕ,
      ∃ (G : Type) (_ : Group G) (_ : Fintype G), N ≤ Fintype.card G ∧
        ∃ S : SymmGen G r, S.IsExpander lam := by
  intro lam hlam
  set ρ : ℝ := (12 - elementarySpectralGap) / 12
  have hc₀ : elementarySpectralGap < 12 := elementarySpectralGap_lt_twelve
  have hρ0 : 0 ≤ ρ := by simp only [ρ]; linarith
  have hρ1 : ρ < 1 := by simp only [ρ]; linarith [elementarySpectralGap_pos]
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < lam / 9) hρ1
  have hk : ρ ^ 3 ^ n ≤ lam / 9 :=
    (pow_le_pow_of_le_one hρ0 hρ1.le (Nat.lt_pow_self (by norm_num)).le).trans hn.le
  set m : ℕ := 12 ^ 3 ^ n
  have hm0 : 0 < m := by positivity
  refine ⟨m * (⌈3 / lam⌉₊ + 1), fun r hr hreven N => ?_⟩
  obtain ⟨p, hpN, hp⟩ := Nat.exists_infinite_primes (max N ⌈6 / lam⌉₊)
  have := Fact.mk hp
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have hcard : p ≤ Fintype.card (Matrix.SpecialLinearGroup (Fin 3) (ZMod p)) := by
    simpa [ZMod.card] using
      Matrix.SpecialLinearGroup.card_le_card_specialLinearGroup (R := ZMod p) h01
  refine ⟨Matrix.SpecialLinearGroup (Fin 3) (ZMod p), inferInstance, inferInstance,
    (le_max_left _ _).trans (hpN.trans hcard), ?_⟩
  have hrm : Fintype.card ElementaryLabel ^ 3 ^ n ≤ r := by
    rw [card_elementaryLabel]
    exact (Nat.le_mul_of_pos_right m (Nat.succ_pos _)).trans hr
  have hg₀ : Matrix.SpecialLinearGroup.transvection h01 (1 : ZMod p) ≠ 1 := by
    intro h
    have := congrArg (fun A : Matrix.SpecialLinearGroup (Fin 3) (ZMod p) =>
      (A : Matrix (Fin 3) (Fin 3) (ZMod p)) 0 1) h
    simp [Matrix.SpecialLinearGroup.transvection_coe, Matrix.one_apply_ne h01] at this
  obtain ⟨T, hT⟩ := exists_symmGen_isExpander_of_hasBound (elementaryFamily p)
    (by rw [card_elementaryLabel]; norm_num) (by rw [card_elementaryLabel]; decide) (by linarith)
    hasBound_elementaryFamily hg₀ n hreven hrm
  refine ⟨T, hT.mono (by positivity) ?_⟩
  rw [card_elementaryLabel]
  -- the three error terms are each at most `λ / 3`
  have h1 : 3 * ((12 - elementarySpectralGap) / ((12 : ℕ) : ℝ)) ^ 3 ^ n ≤ lam / 3 := by
    have : ((12 : ℕ) : ℝ) = 12 := by norm_num
    rw [this]
    linarith
  have hGpos : (0 : ℝ) < Fintype.card (Matrix.SpecialLinearGroup (Fin 3) (ZMod p)) := by
    exact_mod_cast Fintype.card_pos
  have h2 : 2 / (Fintype.card (Matrix.SpecialLinearGroup (Fin 3) (ZMod p)) : ℝ) ≤ lam / 3 := by
    have hp6 : 6 / lam ≤ (p : ℝ) := by
      have := Nat.le_ceil (6 / lam)
      have h' : (⌈6 / lam⌉₊ : ℝ) ≤ p := by exact_mod_cast (le_max_right _ _).trans hpN
      linarith
    have hpG : (p : ℝ) ≤ Fintype.card (Matrix.SpecialLinearGroup (Fin 3) (ZMod p)) := by
      exact_mod_cast hcard
    rw [div_le_iff₀ hGpos]
    have : 6 / lam * lam = 6 := by field_simp
    nlinarith
  have h3 : ((12 ^ 3 ^ n : ℕ) : ℝ) / r ≤ lam / 3 := by
    have hrpos : (0 : ℝ) < r := by
      have : 0 < r := lt_of_lt_of_le (Nat.mul_pos hm0 (Nat.succ_pos _)) hr
      exact_mod_cast this
    rw [div_le_iff₀ hrpos]
    have hmeq : ((12 ^ 3 ^ n : ℕ) : ℝ) = m := rfl
    have hr' : (m : ℝ) * (⌈3 / lam⌉₊ + 1) ≤ r := by exact_mod_cast hr
    have hceil : 3 / lam ≤ ⌈3 / lam⌉₊ := Nat.le_ceil _
    have h4 : 1 ≤ lam / 3 * (⌈3 / lam⌉₊ + 1) := by
      have h5 := mul_le_mul_of_nonneg_left hceil (by positivity : 0 ≤ lam / 3)
      have h6 : lam / 3 * (3 / lam) = 1 := by field_simp
      linarith
    have hmR : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    rw [hmeq]
    calc (m : ℝ) ≤ m * (lam / 3 * (⌈3 / lam⌉₊ + 1)) := le_mul_of_one_le_right hmR h4
      _ = lam / 3 * (m * (⌈3 / lam⌉₊ + 1)) := by ring
      _ ≤ lam / 3 * r := mul_le_mul_of_nonneg_left hr' (by positivity)
  linarith

end MathlibExt.Combinatorics.GoodLTC

end
