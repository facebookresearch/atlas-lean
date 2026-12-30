/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.WythoffTerminalPositions
import Mathlib.Tactic.LinearCombination
import MathlibExt.Combinatorics.WythoffMexGoldenRatio

/-!
# No redundant move in Wythoff's game with terminal positions

This file proves `MetaMathlibExt.wythoffTerminal_no_redundant_move`. Let $1 \le \ell \le 4$, let
$(a_n)$ be the mex sequence of the game $K^\ell$, let $b_n = a_n + n + \ell + 1$, and let $P$ be the
set of positions $(x, y)$ with $x + y \le \ell$ together with the pairs $(a_n, b_n)$ and
$(b_n, a_n)$. For every move vector $v$ equal to $(i, 0)$, $(0, i)$ or $(i, i)$ with $i > 0$,
there is a position $p \notin P$ such that every move of $K^\ell$ from $p$ into $P$ is a move
by $v$.

The witnesses are as follows.

* For $v = (i, 0)$ take $p = (b_0 + i, a_0) = (2\ell + 2 + i, \ell + 1)$: the only position of
  $P$ in the row $\ell + 1$ is $(b_0, a_0)$, and no position of $P$ lies below $p$ in its column
  or on its diagonal. The case $v = (0, i)$ is symmetric, with $p = (\ell + 1, 2\ell + 2 + i)$.
* For $v = (i, i)$ take $p = (a_n + i, b_n + i)$ for an index $n$ such that $a_n + i$ and
  $b_n + i$ are both terms of $(a_n)$. If there were no such index, then for every $n$ one of
  $a_n + i$, $b_n + i$ would be a term of $(b_n)$. Counting these terms shows that at most $i$
  indices $m$ with $N \le m < N + \lfloor N/2 \rfloor$ have $a_m + i$ in $(b_n)$, so there are
  arbitrarily long runs of consecutive indices $m$ with $a_m + i = a_{m + \alpha(m)}$. The offset
  $\alpha$ is nondecreasing on such a run and lies between $1$ and $i$, so it is constant, equal to
  some $c$, on a long sub-run, and then $a_{m + kc} = a_m + ki$ for $k$ up to a prescribed bound.
  This contradicts the golden-ratio formula $a_n = \lfloor (n + \ell)\varphi \rfloor + \lambda_n$
  with bounded $\lambda_n$ (`MetaMathlibExt.wythoffMex_floor_goldenRatio`), because
  $|i - c\varphi| \ge 1/(2i)$: with $\psi$ the conjugate of $\varphi$, the product
  $(i - c\varphi)(i - c\psi) = i^2 - ic - c^2$ is a nonzero integer.

The argument does not use the hypothesis $\ell \le 4$.

## References

* Antoine Renard and Michel Rigo, *Variants of Wythoff Game With Terminal Positions or Blocking
  Maneuvers*, Journal of Integer Sequences 29 (2026), Article 26.1.6, Theorem 30.
-/

namespace MetaMathlibExt

namespace wythoffTerminal_no_redundant_move

local notation "a" => wythoffMexA
local notation "b" => wythoffMexB

private theorem b_eq (ℓ n : ℕ) : b ℓ n = a ℓ n + n + ℓ + 1 := rfl

open scoped Classical in
-- Each index below `N` sends `a n` or `b n` to the companion sequence by adding `i`, and
-- these values are distinct, so at most `i` indices in `[N, N + N / 2)` send `a n` there.
private theorem exceptions_card (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (i N : ℕ)
    (hF : ∀ n, (∃ m, b ℓ m = a ℓ n + i) ∨ ∃ m, b ℓ m = b ℓ n + i) :
    ((Finset.Ico N (N + N / 2)).filter fun n => ∃ m, b ℓ m = a ℓ n + i).card ≤ i := by
  set S := (Finset.Ico N (N + N / 2)).filter fun n => ∃ m, b ℓ m = a ℓ n + i
  obtain ⟨hmono, hbmono, -, hab, -, hgap⟩ := wythoffMex_properties ℓ hℓ
  have hbound (k : ℕ) : a ℓ (N + k) ≤ a ℓ N + 2 * k := by
    induction k with
    | zero => simp
    | succ k ih =>
      have h := (hgap (N + k)).1
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
      rw [← Nat.add_assoc]
      omega
  let z : ℕ → ℕ := fun n => if ∃ m, b ℓ m = a ℓ n + i then a ℓ n else b ℓ n
  have hz (n : ℕ) : (∃ m, b ℓ m = z n + i) ∧ z n < b ℓ (n + 1) := by
    have e1 := b_eq ℓ n
    have e2 := hbmono (show n < n + 1 by omega)
    by_cases h : ∃ m, b ℓ m = a ℓ n + i
    · have hzn : z n = a ℓ n := by simp only [z, h, ↓reduceIte]
      rw [hzn]
      exact ⟨h, by omega⟩
    · have hzn : z n = b ℓ n := by simp only [z, h, ↓reduceIte]
      rw [hzn]
      exact ⟨(hF n).resolve_left h, e2⟩
  have h1 : ((Finset.range N).image z).card = N := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro n _ m _ h
    simp only [z] at h
    split_ifs at h
    · exact hmono.injective h
    · exact absurd h (hab n m)
    · exact absurd h.symm (hab m n)
    · exact hbmono.injective h
  have h2 : (S.image (a ℓ)).card = S.card := Finset.card_image_of_injective _ hmono.injective
  have hdisj : Disjoint ((Finset.range N).image z) (S.image (a ℓ)) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [Finset.mem_image, Finset.mem_range] at hx hx'
    obtain ⟨n, hn, rfl⟩ := hx
    obtain ⟨k, hk, hke⟩ := hx'
    have hkN : N ≤ k := (Finset.mem_Ico.mp (Finset.mem_filter.mp hk).1).1
    simp only [z] at hke
    split_ifs at hke
    · exact absurd (hmono.injective hke) (by omega)
    · exact hab k n hke
  set D := (Finset.range N).image z ∪ S.image (a ℓ)
  have hDcard : D.card = N + S.card := by
    rw [Finset.card_union_of_disjoint hdisj, h1, h2]
  have hsub : D.image (· + i) ⊆ (Finset.range (N + i)).image (b ℓ) := by
    intro y hy
    simp only [Finset.mem_image] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    have hx' : (∃ m, b ℓ m = x + i) ∧ x < b ℓ N := by
      rcases Finset.mem_union.mp hx with hx | hx
      · simp only [Finset.mem_image, Finset.mem_range] at hx
        obtain ⟨n, hn, rfl⟩ := hx
        exact ⟨(hz n).1, (hz n).2.trans_le (hbmono.monotone hn)⟩
      · simp only [Finset.mem_image] at hx
        obtain ⟨k, hk, rfl⟩ := hx
        obtain ⟨hk1, hk2⟩ := Finset.mem_filter.mp hk
        obtain ⟨hk3, hk4⟩ := Finset.mem_Ico.mp hk1
        refine ⟨hk2, ?_⟩
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk3
        have := hbound d
        have := b_eq ℓ N
        omega
    obtain ⟨⟨m, hm⟩, hxN⟩ := hx'
    refine Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr ?_, hm⟩
    apply hbmono.lt_iff_lt.mp
    rw [hm, Nat.add_comm N i]
    have := hbmono.add_le_nat i N
    omega
  have h3 := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ (add_left_injective i)] at h3
  have h4 := (Finset.card_image_le (s := Finset.range (N + i)) (f := b ℓ))
  rw [Finset.card_range] at h4
  omega

open scoped Classical in
-- Pigeonhole: one of `i + 1` consecutive blocks of length `R` holds no exceptional index.
private theorem exists_good_block (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (i R : ℕ)
    (hF : ∀ n, (∃ m, b ℓ m = a ℓ n + i) ∨ ∃ m, b ℓ m = b ℓ n + i) :
    ∃ n₀, ∀ n, n₀ ≤ n → n < n₀ + R → ¬∃ m, b ℓ m = a ℓ n + i := by
  set N := 2 * ((i + 1) * R)
  by_contra! h
  choose g hg using fun j : ℕ => h (N + j * R)
  have hsub : (Finset.range (i + 1)).image g ⊆
      (Finset.Ico N (N + N / 2)).filter fun n => ∃ m, b ℓ m = a ℓ n + i := by
    intro x hx
    simp only [Finset.mem_image, Finset.mem_range] at hx
    obtain ⟨j, hj, rfl⟩ := hx
    obtain ⟨h1, h2, h3⟩ := hg j
    simp only [Finset.mem_filter, Finset.mem_Ico]
    refine ⟨⟨by omega, ?_⟩, h3⟩
    have := Nat.mul_le_mul_right R (show j + 1 ≤ i + 1 by omega)
    rw [Nat.add_mul, Nat.one_mul] at this
    omega
  have hinj : Set.InjOn g (Finset.range (i + 1)) := by
    intro j _ k _ hjk
    obtain ⟨a1, a2, -⟩ := hg j
    obtain ⟨b1, b2, -⟩ := hg k
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have := Nat.mul_le_mul_right R (show j + 1 ≤ k by omega)
      rw [Nat.add_mul, Nat.one_mul] at this
      omega
    · have := Nat.mul_le_mul_right R (show k + 1 ≤ j by omega)
      rw [Nat.add_mul, Nat.one_mul] at this
      omega
  have := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj, Finset.card_range] at this
  have := exceptions_card ℓ hℓ i N hF
  omega

-- The conjugate `ψ` of `φ` gives `(i - cφ)(i - cψ) = i² - ic - c²`, a nonzero integer.
private theorem gold_bound (i c : ℕ) (hi : 0 < i) (hc : 0 < c) (hci : c ≤ i) :
    1 ≤ |(i : ℝ) - c * Real.goldenRatio| * (2 * i) := by
  have hsum := Real.goldenRatio_add_goldenConj
  have hprod := Real.goldenRatio_mul_goldenConj
  have hneg := Real.goldenConj_neg
  have hgt := Real.neg_one_lt_goldenConj
  have hic : (0 : ℝ) < i := by exact_mod_cast hi
  have hcc : (0 : ℝ) < c := by exact_mod_cast hc
  have hcle : (c : ℝ) ≤ i := by exact_mod_cast hci
  have hfac : ((i : ℝ) - c * Real.goldenRatio) * ((i : ℝ) - c * Real.goldenConj) =
      (((i : ℤ) ^ 2 - i * c - c ^ 2 : ℤ) : ℝ) := by
    push_cast
    linear_combination (-(i : ℝ) * c) * hsum + (c : ℝ) ^ 2 * hprod
  have hz : ((i : ℤ) ^ 2 - i * c - c ^ 2 : ℤ) ≠ 0 := by
    intro h
    rw [h, Int.cast_zero] at hfac
    rcases mul_eq_zero.mp hfac with h1 | h1
    · apply Real.goldenRatio_irrational
      refine ⟨(i : ℚ) / c, ?_⟩
      push_cast
      rw [div_eq_iff hcc.ne']
      linarith
    · nlinarith
  have hz' : (1 : ℝ) ≤ |(((i : ℤ) ^ 2 - i * c - c ^ 2 : ℤ) : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hz
  have hψ : |(i : ℝ) - c * Real.goldenConj| ≤ 2 * i := by
    rw [abs_of_pos (by nlinarith)]
    nlinarith
  calc (1 : ℝ) ≤ |(((i : ℤ) ^ 2 - i * c - c ^ 2 : ℤ) : ℝ)| := hz'
    _ = |(i : ℝ) - c * Real.goldenRatio| * |(i : ℝ) - c * Real.goldenConj| := by
      rw [← abs_mul, hfac]
    _ ≤ |(i : ℝ) - c * Real.goldenRatio| * (2 * i) := by gcongr

open scoped Classical in
-- If no pair `(a n, b n)` translated by `(i, i)` has both coordinates in the range of `a`, then
-- `exists_good_block` gives a long run of indices on which `a n + i` is again a term of `a`. On
-- a sub-run the offset of its index is a constant `c`, so `a (n + k * c) = a n + k * i`, which
-- contradicts `wythoffMex_floor_goldenRatio` because `gold_bound` keeps `c * φ` away from `i`.
private theorem witness (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (i : ℕ) (hi : 0 < i) :
    ∃ n, (∃ t, a ℓ t = a ℓ n + i) ∧ ∃ s, a ℓ s = b ℓ n + i := by
  by_contra! hF'
  obtain ⟨hmono, -, hcover, -, -, -⟩ := wythoffMex_properties ℓ hℓ
  have ha (n : ℕ) : ℓ < a ℓ n := (hcover _).mpr (Or.inl ⟨n, rfl⟩)
  have hF : ∀ n, (∃ m, b ℓ m = a ℓ n + i) ∨ ∃ m, b ℓ m = b ℓ n + i := by
    intro n
    have := ha n
    have := b_eq ℓ n
    rcases (hcover (a ℓ n + i)).mp (by omega) with h | h
    · right
      exact ((hcover (b ℓ n + i)).mp (by omega)).resolve_left fun ⟨s, hs⟩ => hF' n h s hs
    · exact Or.inl h
  obtain ⟨lam, ⟨C, hC⟩, hlam⟩ := wythoffMex_floor_goldenRatio ℓ hℓ
  set K := 2 * i * (2 * C.toNat + 1) with hK
  set L := K * i with hL
  set R := i * L + 1 with hR
  obtain ⟨n₀, hn₀⟩ := exists_good_block ℓ hℓ i R hF
  let τ : ℕ → ℕ := fun n => if h : ∃ t, a ℓ t = a ℓ n + i then Nat.find h else 0
  have hτ (n : ℕ) (h1 : n₀ ≤ n) (h2 : n < n₀ + R) : a ℓ (τ n) = a ℓ n + i := by
    have h : ∃ t, a ℓ t = a ℓ n + i :=
      ((hcover _).mp ((ha n).trans_le (Nat.le_add_right _ i))).resolve_right (hn₀ n h1 h2)
    simp only [τ, h, ↓reduceDIte]
    exact Nat.find_spec h
  have hτlo (n : ℕ) (h1 : n₀ ≤ n) (h2 : n < n₀ + R) : n < τ n :=
    hmono.lt_iff_lt.mp (by rw [hτ n h1 h2]; omega)
  have hτhi (n : ℕ) (h1 : n₀ ≤ n) (h2 : n < n₀ + R) : τ n ≤ n + i := by
    have h3 := hτlo n h1 h2
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt h3
    have := hmono.add_le_nat (d + 1) n
    rw [Nat.add_comm (d + 1) n, ← Nat.add_assoc, ← hd, hτ n h1 h2] at this
    omega
  have hτstep (n : ℕ) (h1 : n₀ ≤ n) (h2 : n + 1 < n₀ + R) : τ n < τ (n + 1) := by
    apply hmono.lt_iff_lt.mp
    rw [hτ n h1 (by omega), hτ (n + 1) (by omega) h2]
    have := hmono (show n < n + 1 by omega)
    omega
  have hαmono (m m' : ℕ) (h1 : n₀ ≤ m) (h2 : m ≤ m') (h3 : m' < n₀ + R) :
      τ m - m ≤ τ m' - m' := by
    induction m', h2 using Nat.le_induction with
    | base => exact le_rfl
    | succ m' hm ih =>
      have := hτstep m' (by omega) h3
      have := ih (by omega)
      have := hτlo m' (by omega) (by omega)
      have := hτlo (m' + 1) (by omega) h3
      omega
  have hjL (j : ℕ) (hj : j < i) : j * L + L ≤ i * L := by
    have := Nat.mul_le_mul_right L (show j + 1 ≤ i by omega)
    rwa [Nat.add_mul, Nat.one_mul] at this
  have hj : ∃ j < i, τ (n₀ + j * L) - (n₀ + j * L) = τ (n₀ + j * L + L) - (n₀ + j * L + L) := by
    by_contra! h
    have key (j : ℕ) (hj : j ≤ i) : j + 1 ≤ τ (n₀ + j * L) - (n₀ + j * L) := by
      induction j with
      | zero =>
        have := hτlo n₀ le_rfl (by omega)
        simp only [Nat.zero_mul, Nat.add_zero]
        omega
      | succ j ih =>
        have h1 := ih (by omega)
        have h2 := h j (by omega)
        have h4 := hjL j (by omega)
        have h3 := hαmono (n₀ + j * L) (n₀ + j * L + L) (by omega) (by omega) (by omega)
        rw [Nat.add_mul, Nat.one_mul, ← Nat.add_assoc]
        omega
    have := key i le_rfl
    have := hτhi (n₀ + i * L) (by omega) (by omega)
    omega
  obtain ⟨j, hji, hjeq⟩ := hj
  set n₁ := n₀ + j * L with hn₁
  set c := τ n₁ - n₁ with hc
  have hjL' := hjL j hji
  have hc1 : 0 < c := by have := hτlo n₁ (by omega) (by omega); omega
  have hci : c ≤ i := by have := hτhi n₁ (by omega) (by omega); omega
  have hshift (n : ℕ) (h1 : n₁ ≤ n) (h2 : n ≤ n₁ + L) : a ℓ (n + c) = a ℓ n + i := by
    have e1 := hαmono n₁ n (by omega) h1 (by omega)
    have e2 := hαmono n (n₁ + L) (by omega) h2 (by omega)
    have e3 := hτlo n (by omega) (by omega)
    have e4 : τ n = n + c := by omega
    rw [← e4]
    exact hτ n (by omega) (by omega)
  have hiter (k : ℕ) (hk : k ≤ K) : a ℓ (n₁ + k * c) = a ℓ n₁ + k * i := by
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 := ih (by omega)
      have h2 : k * c ≤ L := by
        have := Nat.mul_le_mul (show k ≤ K by omega) hci
        omega
      have h3 := hshift (n₁ + k * c) (by omega) (by omega)
      rw [Nat.add_mul, Nat.one_mul, ← Nat.add_assoc, h3, h1, Nat.add_mul, Nat.one_mul,
        Nat.add_assoc]
  have hper := hiter K le_rfl
  -- The golden-ratio formula bounds `K i - K c φ`.
  set φ := Real.goldenRatio with hφ
  have hA := (hlam (n₁ + K * c)).1
  have hB := (hlam n₁).1
  have hCA := abs_le.mp (hC (n₁ + K * c))
  have hCB := abs_le.mp (hC n₁)
  have hfA := Int.floor_le (((n₁ + K * c + ℓ : ℕ) : ℝ) * φ)
  have hgA := Int.lt_floor_add_one (((n₁ + K * c + ℓ : ℕ) : ℝ) * φ)
  have hfB := Int.floor_le (((n₁ + ℓ : ℕ) : ℝ) * φ)
  have hgB := Int.lt_floor_add_one (((n₁ + ℓ : ℕ) : ℝ) * φ)
  have hperR : ((a ℓ (n₁ + K * c) : ℤ) : ℝ) = ((a ℓ n₁ : ℤ) : ℝ) + (K : ℝ) * i := by
    rw [hper]
    push_cast
    ring
  rw [hA, hB] at hperR
  push_cast at hperR hfA hgA hfB hgB
  have hCA' : ((lam (n₁ + K * c) : ℤ) : ℝ) ≤ C := by exact_mod_cast hCA.2
  have hCA'' : -(C : ℝ) ≤ ((lam (n₁ + K * c) : ℤ) : ℝ) := by exact_mod_cast hCA.1
  have hCB' : ((lam n₁ : ℤ) : ℝ) ≤ C := by exact_mod_cast hCB.2
  have hCB'' : -(C : ℝ) ≤ ((lam n₁ : ℤ) : ℝ) := by exact_mod_cast hCB.1
  have hdev : |(K : ℝ) * ((i : ℝ) - c * φ)| < 2 * C + 1 := by
    rw [abs_lt]
    constructor <;> nlinarith
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg K)] at hdev
  have hgold := gold_bound i c hi hc1 hci
  have hCt : (C : ℝ) ≤ (C.toNat : ℝ) := by exact_mod_cast Int.self_le_toNat C
  have hKR : (K : ℝ) = 2 * i * (2 * C.toNat + 1) := by
    rw [hK]
    push_cast
    ring
  have hKnn : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hx := abs_nonneg ((i : ℝ) - c * φ)
  have hic : (0 : ℝ) < i := by exact_mod_cast hi
  nlinarith

end wythoffTerminal_no_redundant_move

open wythoffTerminal_no_redundant_move

/-- **No redundant move in $K^\ell$ for $1 \le \ell \le 4$.** Let $1 \le \ell \le 4$. Let $a_n$ be
the least natural number $m > \ell$ with $m \ne a_i$ and $m \ne b_i$ for all $i < n$, where
$b_i = a_i + i + \ell + 1$, and let $P$ be the set of positions $(x, y)$ with $x + y \le \ell$
together with the pairs $(a_n, b_n)$ and $(b_n, a_n)$ for $n \ge 0$. Let $v$ be one of the move
vectors $(i, 0)$, $(0, i)$ or $(i, i)$ with $i > 0$. Then there is a position $p \notin P$ such
that every move of $K^\ell$ from $p$ to a position $q \in P$ satisfies $p = q + v$.

In other words, once the moves by $v$ are removed from $K^\ell$, the set $P$ is no longer
absorbing. Since $P$ is the set of P-positions of $K^\ell$ (Theorem 17) and stays stable when
moves are removed, removing the moves by $v$ changes the set of P-positions.

Source: Antoine Renard and Michel Rigo, *Variants of Wythoff Game With Terminal Positions
or Blocking Maneuvers*, Journal of Integer Sequences 29 (2026), Article 26.1.6,
Theorem 30 (`jis-2026-26.1.6-thm-30`). -/
public theorem wythoffTerminal_no_redundant_move (ℓ : ℕ) (hℓ₁ : 1 ≤ ℓ) (hℓ₄ : ℓ ≤ 4)
    (v : ℕ × ℕ) (hv : ∃ i, 0 < i ∧ (v = (i, 0) ∨ v = (0, i) ∨ v = (i, i))) :
    ∃ x, x ∉ wythoffTerminalPSet ℓ ∧ ∀ y ∈ wythoffTerminalPSet ℓ,
      wythoffTerminalMove ℓ x y → y.1 + v.1 = x.1 ∧ y.2 + v.2 = x.2 := by
  obtain ⟨hmono, -, -, hab, -, -⟩ := wythoffMex_properties ℓ hℓ₁
  have hbound (n : ℕ) : n + (ℓ + 1) ≤ wythoffMexA ℓ n := by
    simpa only [Nat.add_zero, wythoffMexA_zero] using hmono.add_le_nat n 0
  obtain ⟨i, hi, hv⟩ := hv
  -- From `(b₀ + i, a₀)` the only move into the set reaches `(b₀, a₀)`.
  have horizontal : ∃ x, x ∉ wythoffTerminalPSet ℓ ∧ ∀ y ∈ wythoffTerminalPSet ℓ,
      wythoffTerminalMove ℓ x y → y.1 + i = x.1 ∧ y.2 = x.2 := by
    refine ⟨(2 * ℓ + 2 + i, ℓ + 1), ?_, ?_⟩
    · rintro (h | ⟨n, h⟩)
      · change 2 * ℓ + 2 + i + (ℓ + 1) ≤ ℓ at h
        omega
      · have := b_eq ℓ n
        have := hbound n
        rcases h with h | h <;> obtain ⟨h1, h2⟩ := Prod.mk.inj h <;> omega
    · rintro ⟨y₁, y₂⟩ hy ⟨-, hm⟩
      dsimp only at hm ⊢
      rcases hy with hy | ⟨n, hy⟩
      · change y₁ + y₂ ≤ ℓ at hy
        rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨k, hk, h1, h2⟩ <;> omega
      · have := b_eq ℓ n
        have := hbound n
        rcases hy with hy | hy <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj hy <;>
          rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨k, hk, h1, h2⟩ <;> omega
  rcases hv with rfl | rfl | rfl
  · exact horizontal
  · -- Swapping the piles preserves both the set and the move relation.
    obtain ⟨x, hx, h⟩ := horizontal
    have swap {p : ℕ × ℕ} (hp : p ∈ wythoffTerminalPSet ℓ) : p.swap ∈ wythoffTerminalPSet ℓ := by
      rcases hp with ht | ⟨n, rfl | rfl⟩
      · exact Or.inl ((Nat.add_comm p.2 p.1).trans_le ht)
      · exact Or.inr ⟨n, Or.inr rfl⟩
      · exact Or.inr ⟨n, Or.inl rfl⟩
    refine ⟨x.swap, fun hp => hx (swap hp), fun y hy hm => ?_⟩
    have hmove : wythoffTerminalMove ℓ x y.swap := by
      refine ⟨hm.1.trans_eq (Nat.add_comm x.2 x.1), ?_⟩
      rcases hm.2 with h' | h' | ⟨k, hk, h₁, h₂⟩
      · exact Or.inr (Or.inl h')
      · exact Or.inl h'
      · exact Or.inr (Or.inr ⟨k, hk, h₂, h₁⟩)
    exact (h _ (swap hy) hmove).symm
  · -- A move by `(i, i)`: translate a pair `(a n, b n)` onto two terms of the sequence `a`.
    obtain ⟨n, ⟨t, ht⟩, ⟨s, hs⟩⟩ := witness ℓ hℓ₁ i hi
    have hbn := b_eq ℓ n
    have han := hbound n
    refine ⟨(wythoffMexA ℓ n + i, wythoffMexB ℓ n + i), ?_, ?_⟩
    · rintro (h | ⟨m, h | h⟩)
      · change wythoffMexA ℓ n + i + (wythoffMexB ℓ n + i) ≤ ℓ at h
        omega
      · obtain ⟨-, h2⟩ := Prod.mk.inj h
        exact hab s m (hs.trans h2)
      · obtain ⟨h1, -⟩ := Prod.mk.inj h
        exact hab t m (ht.trans h1)
    · rintro ⟨y₁, y₂⟩ hy ⟨-, hm⟩
      dsimp only at hm ⊢
      rcases hy with hy | ⟨m, hy | hy⟩
      · change y₁ + y₂ ≤ ℓ at hy
        rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨k, hk, h1, h2⟩ <;> omega
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hy
        have hbm := b_eq ℓ m
        rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨k, hk, h1, h2⟩
        · exact absurd (hs.trans h1.symm) (hab s m)
        · obtain rfl := hmono.injective (ht.trans h1.symm)
          have := hmono.lt_iff_lt.mp (show wythoffMexA ℓ n < wythoffMexA ℓ t by omega)
          omega
        · have hmn : m = n := by omega
          subst hmn
          omega
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hy
        have hbm := b_eq ℓ m
        rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨k, hk, h1, h2⟩
        · obtain rfl := hmono.injective (hs.trans h1.symm)
          omega
        · exact absurd (ht.trans h1.symm) (hab t m)
        · omega

end MetaMathlibExt
