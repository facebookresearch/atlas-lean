/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fin.Tuple.NatAntidiagonal
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.RingTheory.MvPowerSeries.Inverse
public import Mathlib.RingTheory.MvPowerSeries.Substitution

/-! # Appending the last part of an odd-length down/up composition -/

namespace MetaMathlibExt

@[expose] public section

/-- The last index $k - 1$ of a tuple with $k > 0$ parts lies in `Fin k`, that is, $k - 1 < k$. -/
theorem downUpCompositionCount_last_lt {k : ℕ} (h : 0 < k) : k - 1 < k :=
  Nat.sub_lt h Nat.one_pos

/-- **Down/up compositions.** A down/up (descending wiggly) composition of $n$ with $k$ parts is a
sequence $(\sigma_1, \dots, \sigma_k)$ of positive integers with sum $n$ such that
$\sigma_1 > \sigma_2 < \sigma_3 > \sigma_4 < \cdots$, that is, $\sigma_i > \sigma_{i+1}$ for odd
$i$ and $\sigma_i < \sigma_{i+1}$ for even $i$. For $n, k, j \ge 0$, $w(n, k, j)$ is the number of
down/up compositions of $n$ with $k$ parts whose last part $\sigma_k$ equals $j$, where the empty
composition ($k = 0$) is taken to have last part $0$.

Source: Mohammed L. Nadji, Moussa Ahmia, Daniel F. Checa, and José L. Ramírez, *Arndt
Compositions with Restricted Parts, Palindromes, and Colored Variants*, Journal of Integer
Sequences 28 (2025), Article 25.3.6, Section 3 (the set `W`, OEIS A025049). -/
def downUpCompositionCount (n k j : ℕ) : ℕ :=
  ((Finset.Nat.antidiagonalTuple k n).filter fun c =>
    (∀ i, 0 < c i) ∧
      (∀ i i' : Fin k, (i' : ℕ) = i + 1 →
        ((i : ℕ) % 2 = 0 → c i' < c i) ∧ ((i : ℕ) % 2 = 1 → c i < c i')) ∧
      (if h : 0 < k then c ⟨k - 1, downUpCompositionCount_last_lt h⟩ else 0) = j).card

/-- **Generating function of down/up compositions with an even number of parts.** $F(x, y, z)$ is
the formal power series in $\mathbb{Q}[[x, y, z]]$ whose coefficient of $x^n y^k z^j$ is the
number of down/up compositions of $n$ with $k$ parts and last part $j$ when $k$ is even, and $0$
when $k$ is odd. The empty composition, with last part $0$, contributes the constant term $1$.

Source: Mohammed L. Nadji, Moussa Ahmia, Daniel F. Checa, and José L. Ramírez, *Arndt
Compositions with Restricted Parts, Palindromes, and Colored Variants*, Journal of Integer
Sequences 28 (2025), Article 25.3.6, Section 3.1 (definition of `F`). -/
noncomputable def downUpEvenGF : MvPowerSeries (Fin 3) ℚ := fun e =>
  if e 1 % 2 = 0 then (downUpCompositionCount (e 0) (e 1) (e 2) : ℚ) else 0

/-- **Generating function of down/up compositions with an odd number of parts.** $G(x, y, z)$ is
the formal power series in $\mathbb{Q}[[x, y, z]]$ whose coefficient of $x^n y^k z^j$ is the
number of down/up compositions of $n$ with $k$ parts and last part $j$ when $k$ is odd, and $0$
when $k$ is even.

Source: Mohammed L. Nadji, Moussa Ahmia, Daniel F. Checa, and José L. Ramírez, *Arndt
Compositions with Restricted Parts, Palindromes, and Colored Variants*, Journal of Integer
Sequences 28 (2025), Article 25.3.6, Section 3.1 (definition of `G`). -/
noncomputable def downUpOddGF : MvPowerSeries (Fin 3) ℚ := fun e =>
  if e 1 % 2 = 1 then (downUpCompositionCount (e 0) (e 1) (e 2) : ℚ) else 0

end

open Finset

private abbrev lastSize {k : ℕ} (c : Fin k → ℕ) :=
  if h : 0 < k then c ⟨k - 1, downUpCompositionCount_last_lt h⟩ else 0

private abbrev wiggles {k : ℕ} (c : Fin k → ℕ) :=
  ∀ i i' : Fin k, (i' : ℕ) = i + 1 →
    ((i : ℕ) % 2 = 0 → c i' < c i) ∧ ((i : ℕ) % 2 = 1 → c i < c i')

private abbrev tuples (n k : ℕ) := (Finset.Nat.antidiagonalTuple k n).filter fun c ↦
  (∀ i, 0 < c i) ∧ wiggles c

private lemma count_as_fiber (n k j : ℕ) : downUpCompositionCount n k j =
    ((tuples n k).filter fun c ↦ lastSize c = j).card := by
  unfold downUpCompositionCount; congr 1; ext c; simp [tuples, and_assoc]

private lemma mem_tuples {k n : ℕ} {c : Fin k → ℕ} : c ∈ tuples n k ↔
    (∑ i, c i) = n ∧ (∀ i, 0 < c i) ∧ wiggles c := by
  simp only [tuples, Finset.mem_filter, Finset.Nat.mem_antidiagonalTuple]

private lemma last_snoc {k : ℕ} (c : Fin k → ℕ) (j : ℕ) :
    lastSize (Fin.snoc c j : Fin (k + 1) → ℕ) = j := by
  simp only [lastSize, dite_eq_left (Nat.zero_lt_succ k)]
  exact Fin.snoc_last (α := fun _ : Fin (k + 1) ↦ ℕ) j c

-- The prefix length is even, so the new adjacency, if present, is an ascent.
private lemma snoc_mem {n k j : ℕ} (hk : k % 2 = 0) (c : Fin k → ℕ) :
    (Fin.snoc c j : Fin (k + 1) → ℕ) ∈ tuples (n + j) (k + 1) ↔
      c ∈ tuples n k ∧ lastSize c < j := by
  rw [mem_tuples, mem_tuples, Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, Nat.add_right_cancel_iff]
  constructor
  · rintro ⟨hs, hp, hw⟩
    refine ⟨⟨hs, fun i ↦ by simpa using hp i.castSucc, fun i i' h ↦ ?_⟩, ?_⟩
    · simpa using hw i.castSucc i'.castSucc h
    · by_cases h : 0 < k
      · let i : Fin k := ⟨k - 1, by omega⟩
        have eqn : ((Fin.last k : Fin (k + 1)) : ℕ) = i.castSucc.val + 1 := by dsimp [i]; omega
        have := (hw i.castSucc (Fin.last k) eqn).2 (by dsimp [i]; omega)
        rw [Fin.snoc_castSucc, Fin.snoc_last] at this
        simpa only [lastSize, dite_eq_left h] using this
      · simpa [lastSize, h] using hp (Fin.last k)
  · rintro ⟨⟨hs, hp, hw⟩, hj⟩
    refine ⟨hs, fun i ↦ ?_, fun i i' hadj ↦ ?_⟩
    · exact Fin.lastCases (by simpa using (Nat.zero_le _).trans_lt hj)
        (fun t ↦ by simpa using hp t) i
    · have hi : i.val < k := by omega
      let t : Fin k := ⟨i, hi⟩
      have ei : i = t.castSucc := rfl
      by_cases ht : i'.val < k
      · let t' : Fin k := ⟨i', ht⟩
        have ei' : i' = t'.castSucc := rfl
        rw [ei, ei']; simpa using hw t t' hadj
      · have ei' : i' = Fin.last k := Fin.ext (by dsimp; omega)
        have hl : lastSize c = c t := by
          simp only [lastSize, dite_eq_left (show 0 < k by omega)]
          congr 1; apply Fin.ext; dsimp [t]; omega
        rw [ei, ei']; simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc]
        exact ⟨fun h ↦ by dsimp [t] at h; omega, fun _ ↦ hl ▸ hj⟩

/-- **Appending a peak to an even-length down/up composition.** For even $k$, the number
of down/up compositions of weight $n+j$ and length $k+1$ ending in $j$ is the sum, over
$0\le a<j$, of the numbers of length-$k$ down/up compositions of $n$ ending in $a$. The empty
composition has weight zero and last part zero.

Source: M. L. Nadji, M. Ahmia, D. F. Checa and J. L. Ramírez, *Arndt Compositions with
Restricted Parts, Palindromes, and Colored Variants*, [proof of Theorem 13, p. 13](https://cs.uwaterloo.ca/journals/JIS/VOL28/Ramirez/ramirez19.pdf#page=13),
append a part strictly larger than the preceding one. The displayed count is the coefficient
form of that step. -/
public theorem downUpCompositionCount_append_peak (n k j : ℕ) (hk : k % 2 = 0) :
    downUpCompositionCount (n + j) (k + 1) j = ∑ a ∈ range j, downUpCompositionCount n k a := by
  simp_rw [count_as_fiber]; rw [Finset.sum_card_fiberwise_eq_card_filter]; symm
  apply Finset.card_bij (fun c _ ↦ (Fin.snoc c j : Fin (k + 1) → ℕ))
  · intro c hc
    obtain ⟨h, hl⟩ := Finset.mem_filter.mp hc
    exact Finset.mem_filter.mpr ⟨(snoc_mem hk c).mpr ⟨h, Finset.mem_range.mp hl⟩, last_snoc c j⟩
  · intro c _ c' _ eqn; simpa using congrArg Fin.init eqn
  · intro d hd
    obtain ⟨hd, hl⟩ := Finset.mem_filter.mp hd
    have hj : d (Fin.last k) = j := hl
    have recover : (Fin.snoc (Fin.init d) j : Fin (k + 1) → ℕ) = d := hj ▸ Fin.snoc_init_self d
    obtain ⟨hp, ha⟩ := (snoc_mem hk (Fin.init d)).mp (recover ▸ hd)
    exact ⟨_, Finset.mem_filter.mpr ⟨hp, Finset.mem_range.mpr ha⟩, recover⟩

private lemma count_last_gt {n j : ℕ} (h : n < j) (k : ℕ) : downUpCompositionCount n k j = 0 := by
  rw [count_as_fiber, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro c hc; obtain ⟨hc, e⟩ := Finset.mem_filter.mp hc; obtain ⟨s, _, _⟩ := mem_tuples.mp hc
  unfold lastSize at e; split at e
  · rename_i hk
    have le := Finset.single_le_sum (f := c) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ (⟨k - 1, downUpCompositionCount_last_lt hk⟩ : Fin k))
    omega
  · omega

open MvPowerSeries

private abbrev S := MvPowerSeries (Fin 3) ℚ
private noncomputable abbrev idx (n k j : ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm ![n, k, j]
private noncomputable abbrev shear : Fin 3 → S := ![X 0, X 1, X 0 * X 2]

private lemma idx_eta (e : Fin 3 →₀ ℕ) : idx (e 0) (e 1) (e 2) = e := by
  ext i; fin_cases i <;> rfl

private lemma idx_le {n k j a b c : ℕ} : idx a b c ≤ idx n k j ↔ a ≤ n ∧ b ≤ k ∧ c ≤ j := by
  constructor
  · intro h; exact ⟨h 0, h 1, h 2⟩
  · rintro ⟨hn, hk, hj⟩ i; fin_cases i <;> assumption

private lemma idx_sub (n k j a b c : ℕ) : idx n k j - idx a b c = idx (n - a) (k - b) (j - c) := by
  ext i; fin_cases i <;> rfl

private lemma xz_mono : (X 0 * X 2 : S) = monomial (idx 1 0 1) 1 := by
  rw [X, X, monomial_mul_monomial, one_mul]; congr 2; ext i; fin_cases i <;> simp [idx]

private lemma xyz_mono : (X 0 * X 1 * X 2 : S) = monomial (idx 1 1 1) 1 := by
  simp only [X, monomial_mul_monomial, one_mul]; congr 2; ext i; fin_cases i <;> simp [idx]

private lemma shifted_coeff (g : S) (a b c n k j : ℕ) :
    coeff (idx n k j) (monomial (idx a b c) 1 * g) =
      if a ≤ n ∧ b ≤ k ∧ c ≤ j then coeff (idx (n - a) (k - b) (j - c)) g else 0 := by
  simp only [coeff_monomial_mul, idx_le, idx_sub, one_mul]

-- Substitution z ↦ xz sends (u,v,w) to (u+w,v,w) injectively; there is no
-- preimage for a monomial whose last exponent exceeds its weight.
private lemma coeff_shear (f : S) (n k j : ℕ) : coeff (idx n k j) (subst shear f) =
    if j ≤ n then coeff (idx (n - j) k j) f else 0 := by
  classical
  have hs : HasSubst shear :=
    hasSubst_of_constantCoeff_zero (fun i ↦ by fin_cases i <;> simp [shear])
  have mono (d : Fin 3 →₀ ℕ) : (d.prod fun i a ↦ shear i ^ a) =
      monomial (idx (d 0 + d 2) (d 1) (d 2)) 1 := by
    rw [Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_three]
    change X 0 ^ d 0 * X 1 ^ d 1 * (X 0 * X 2 : S) ^ d 2 = _
    simp only [mul_pow, X_pow_eq, monomial_mul_monomial, one_mul]
    congr 2; ext i; fin_cases i <;> simp [idx]
  have eqn (d : Fin 3 →₀ ℕ) : idx n k j = idx (d 0 + d 2) (d 1) (d 2) ↔
      n = d 0 + d 2 ∧ k = d 1 ∧ j = d 2 := by
    constructor
    · intro h; exact ⟨DFunLike.congr_fun h 0, DFunLike.congr_fun h 1, DFunLike.congr_fun h 2⟩
    · rintro ⟨rfl, rfl, rfl⟩; rfl
  rw [coeff_subst hs]; simp_rw [mono, coeff_monomial, eqn, smul_eq_mul]
  split_ifs with h
  · rw [finsum_eq_single _ (idx (n - j) k j)]
    · simp [idx, Nat.sub_add_cancel h]
    · intro d hd; suffices ¬(n = d 0 + d 2 ∧ k = d 1 ∧ j = d 2) by simp [this]
      rintro ⟨rfl, rfl, rfl⟩; exact hd (by simpa using (idx_eta d).symm)
  · apply finsum_eq_zero_of_forall_eq_zero; intro d
    have : ¬(n = d 0 + d 2 ∧ k = d 1 ∧ j = d 2) := by omega
    simp [this]

-- Subtract the two partial sums at successive peak heights. Only prefixes ending in j remain.
private lemma odd_step (p k j : ℕ) (hk : k % 2 = 0) :
    downUpCompositionCount (p + (j + 1)) (k + 1) (j + 1) =
      downUpCompositionCount (p + j) (k + 1) j + downUpCompositionCount p k j := by
  rw [downUpCompositionCount_append_peak p k (j + 1) hk,
    downUpCompositionCount_append_peak p k j hk, Finset.sum_range_succ]

private lemma functional_eq : (1 - X 0 * X 2 : S) * downUpOddGF =
    X 0 * X 1 * X 2 * subst shear downUpEvenGF := by
  apply MvPowerSeries.ext; intro e
  suffices ∀ n k j : ℕ, coeff (idx n k j) ((1 - X 0 * X 2 : S) * downUpOddGF) =
      coeff (idx n k j) (X 0 * X 1 * X 2 * subst shear downUpEvenGF) by
    simpa only [idx_eta] using this (e 0) (e 1) (e 2)
  intro n k j
  -- After clearing 1-xz, an interior coefficient is exactly the count difference in odd_step.
  -- The zero indices are kept separate so truncated exponent subtraction cannot add a term.
  rw [sub_mul, one_mul, map_sub, xz_mono, xyz_mono, shifted_coeff, shifted_coeff, coeff_shear]
  have odd (a b d : ℕ) : coeff (idx a b d) downUpOddGF =
      if b % 2 = 1 then (downUpCompositionCount a b d : ℚ) else 0 := rfl
  have even (a b d : ℕ) : coeff (idx a b d) downUpEvenGF =
      if b % 2 = 0 then (downUpCompositionCount a b d : ℚ) else 0 := rfl
  simp only [odd, even, Nat.zero_le, true_and, Nat.sub_zero]
  cases k with
  | zero => simp
  | succ k =>
    by_cases hk : k % 2 = 0
    · have hk' : (k + 1) % 2 = 1 := by omega
      simp only [Nat.add_one_sub_one, Nat.le_add_left, hk, hk', ite_true,
        true_and]
      cases j with
      | zero =>
        simpa using congrArg (Nat.cast (R := ℚ)) (downUpCompositionCount_append_peak n k 0 hk)
      | succ j =>
        cases n with
        | zero => simp [count_last_gt (Nat.zero_lt_succ j)]
        | succ n =>
          simp only [Nat.le_add_left, and_self, ite_true, Nat.add_one_sub_one]
          by_cases hj : j ≤ n
          · rw [ite_eq_left hj, sub_eq_iff_eq_add]
            have H := odd_step (n - j) k j hk
            rw [← Nat.add_assoc, Nat.sub_add_cancel hj] at H
            simpa only [Nat.cast_add, add_comm] using congrArg (Nat.cast (R := ℚ)) H
          · simp [hj, count_last_gt (lt_of_not_ge hj),
              count_last_gt (Nat.succ_lt_succ (lt_of_not_ge hj))]
    · have hk' : (k + 1) % 2 ≠ 1 := by omega
      simp [hk, hk']

/-- **Odd-length down/up compositions from even-length ones.** Let $F(x, y, z)$ and $G(x, y, z)$
in $\mathbb{Q}[[x, y, z]]$ be the generating functions of down/up compositions with an even,
respectively odd, number of parts by weight ($x$), number of parts ($y$) and last part ($z$).
Then
$$G(x, y, z) = \frac{xyz}{1 - xz}\, F(x, y, xz).$$

Source: Mohammed L. Nadji, Moussa Ahmia, Daniel F. Checa, and José L. Ramírez, *Arndt
Compositions with Restricted Parts, Palindromes, and Colored Variants*, Journal of Integer
Sequences 28 (2025), Article 25.3.6, [Theorem 13, p. 13](https://cs.uwaterloo.ca/journals/JIS/VOL28/Ramirez/ramirez19.pdf#page=13). -/
public theorem downUpOddGF_eq :
    downUpOddGF = MvPowerSeries.X 0 * MvPowerSeries.X 1 * MvPowerSeries.X 2 *
      (1 - MvPowerSeries.X 0 * MvPowerSeries.X 2)⁻¹ *
        MvPowerSeries.subst
          ![MvPowerSeries.X 0, MvPowerSeries.X 1, MvPowerSeries.X 0 * MvPowerSeries.X 2]
          downUpEvenGF := by
  have h : MvPowerSeries.constantCoeff (1 - X 0 * X 2 : S) ≠ 0 := by simp
  calc
    downUpOddGF = (1 - X 0 * X 2 : S)⁻¹ * ((1 - X 0 * X 2) * downUpOddGF) := by
      rw [← mul_assoc, MvPowerSeries.inv_mul_cancel _ h, one_mul]
    _ = _ := by rw [functional_eq]; change _ = _ * _ * subst shear downUpEvenGF; ring

end MetaMathlibExt
