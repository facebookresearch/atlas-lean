/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A seed-length obstruction for collision extraction

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.4, Problem 6.4(3), pp. 204–205. Vadhan asks for a seed lower bound up to an unspecified
additive constant. The finite obstruction, explicit constants and bit-length conversion for the
stated entropy cutoffs are proved here.
-/

set_option linter.style.whitespace true
set_option linter.unusedFintypeInType true

@[expose] public section

namespace MathlibExt.InformationTheory.CollisionSeedObstruction

open Finset

variable {X S Y : Type*} [Fintype X] [Fintype S] [Fintype Y] [DecidableEq Y]

/-- **Atom mass from a flat input.** For independent uniform source row in a nonempty set and
uniform seed from a nonempty alphabet, count the labeled incidences with the specified output
and divide by the number of source-seed pairs. Different seeds may hit the same output.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Problem 6.4(3), p. 205, hints at a uniform source chosen using a target set. Here its precise
finite output law is written as labeled edge counts. -/
noncomputable def flatOut (E : X → S → Y) (rows : Finset X) (y : Y) : ℝ :=
  ((rows ×ˢ univ).filter fun z ↦ E z.1 z.2 = y).card / ((rows.card : ℝ) * Fintype.card S)

/-- **Collision probability.** The sum of squared atoms of a normalized finite law equals the
probability that two independent samples coincide.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Lemma 4.8(1), p. 85, identifies collision probability with the squared norm. The lower bound here
uses this finite atom formula. -/
noncomputable def collision (p : Y → ℝ) : ℝ := ∑ y, p y ^ 2

private lemma heavy {I : Type*} [Fintype I] (f : I → ℕ) {t : ℕ} (ht : t ≤ Fintype.card I) :
    ∃ T : Finset I, T.card = t ∧ t * (∑ i, f i) ≤ Fintype.card I * ∑ i ∈ T, f i := by
  classical
  obtain ⟨T,hT,hmax⟩ := exists_max_image ((univ : Finset I).powersetCard t)
    (fun U ↦ ∑ i ∈ U, f i) (powersetCard_nonempty.mpr (by simpa using ht))
  have hc := (mem_powersetCard.mp hT).2
  have order (i : I) (hi : i ∈ T) (j : I) (hj : j ∉ T) : f j ≤ f i := by
    have hn : j ∉ T.erase i := fun h ↦ hj (mem_of_mem_erase h)
    have he : (insert j (T.erase i)).card = t := by
      rw [card_insert_of_notMem hn, card_erase_of_mem hi, ← hc]; have := card_pos.mpr ⟨i, hi⟩; omega
    have h := hmax _ (mem_powersetCard.mpr ⟨subset_univ _, he⟩)
    rw [sum_insert hn] at h; have := sum_erase_add T f hi; omega
  have outside j (hj : j ∈ Tᶜ) : t * f j ≤ ∑ i ∈ T, f i := by
    simpa [hc] using sum_le_sum (s := T) fun i hi ↦ order i hi j (mem_compl.mp hj)
  have h := sum_le_sum (s := Tᶜ) outside
  simp only [← mul_sum, sum_const, nsmul_eq_mul] at h
  refine ⟨T, hc, ?_⟩
  have hcard : Fintype.card I = t + Tᶜ.card := by rw [card_compl, hc]; omega
  rw [← sum_add_sum_compl T f, hcard]
  nlinarith

omit [Fintype Y] in
private lemma hits {I : Type*} (edges : Finset I) (col : I → Y) (T : Finset Y) :
    ∑ y ∈ T, (edges.filter fun i ↦ col i = y).card = (edges.filter fun i ↦ col i ∈ T).card :=
  sum_card_fiberwise_eq_card_filter ..

/-- **Choose a flat witness from high-incidence columns.**
Let $E$ map a row in a finite set $X$ and a seed in a finite set $S$ to an output in a finite
set $Y$, with $N=|X|$, $D=|S|\ge1$ and $M=|Y|\ge1$. Let $K,t$ be natural numbers with
$1\le K\le N$, $t\le M$ and $KM\le tND$. Then there are a set of $K$ rows and a set $T$ of $t$
outputs such that, for a row uniform on those $K$ rows and an independent uniform seed, the
output lies in $T$ with probability at least $1/D$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Problem 6.4(3), p. 205, hints at choosing a source from rows adjacent to a target. This explicit
size criterion selects incidences before selecting the flat source. -/
theorem witness [Nonempty Y] [Nonempty S] (E : X → S → Y) {K t : ℕ}
    (hK : 0 < K) (hN : K ≤ Fintype.card X) (ht : t ≤ Fintype.card Y)
    (h : K * Fintype.card Y ≤ t * (Fintype.card X * Fintype.card S)) :
    ∃ (rows : Finset X) (T : Finset Y), rows.card = K ∧ T.card = t ∧
      (Fintype.card S : ℝ)⁻¹ ≤ ∑ y ∈ T, flatOut E rows y := by
  classical
  let col (z : X × S) := E z.1 z.2
  let weights y := (univ.filter fun z ↦ col z = y).card
  have hsum : ∑ y, weights y = Fintype.card X * Fintype.card S := by
    simpa [weights, Fintype.card_prod] using hits (univ : Finset (X × S)) col univ
  obtain ⟨T,hT,hheavy⟩ := heavy weights ht
  have hhit := h.trans (hsum ▸ hheavy)
  have hmin : K ≤ (univ.filter fun z ↦ col z ∈ T).card := by
    rw [← hits]; exact Nat.le_of_mul_le_mul_left (by simpa only [mul_comm K] using hhit)
      Fintype.card_pos
  obtain ⟨P,hP,hc⟩ := exists_subset_card_eq hmin
  obtain ⟨rows,hrs,_,hrows⟩ := exists_subsuperset_card_eq (subset_univ (P.image Prod.fst))
    ((card_image_le).trans_eq hc) (by simpa using hN)
  refine ⟨rows,T,hrows,hT,?_⟩
  have hinc : P ⊆ (rows ×ˢ univ).filter (fun z ↦ col z ∈ T) := fun z hz ↦
    mem_filter.mpr ⟨mem_product.mpr ⟨hrs (mem_image_of_mem _ hz), mem_univ _⟩,
      (mem_filter.mp (hP hz)).2⟩
  have hcount := card_le_card hinc; rw [hc, ← hits] at hcount
  simp only [flatOut, ← sum_div, hrows, ← Nat.cast_sum]
  apply (le_div_iff₀ (mul_pos (Nat.cast_pos.mpr hK) (Nat.cast_pos.mpr Fintype.card_pos))).mpr
  rw [mul_left_comm, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), mul_one]
  exact_mod_cast hcount

omit [DecidableEq Y] in
private lemma event_sq (p : Y → ℝ) (T : Finset Y) :
    (∑ y ∈ T, p y)^2 ≤ T.card * collision p := by
  have h := sum_mul_sq_le_sq_mul_sq T (fun _ ↦ (1 : ℝ)) p
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at h
  exact h.trans (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (subset_univ T)
    (fun y _ _ ↦ sq_nonneg (p y))) (Nat.cast_nonneg _))

/-- **Finite obstruction for every target size.**
Let $E$ map a row in a finite set $X$ and a seed in a finite set $S$ to an output in a finite
set $Y$, with $N=|X|$, $D=|S|\ge1$ and $M=|Y|\ge1$. Let $K,t$ be natural numbers with
$1\le K\le N$, $t\le M$ and $KM\le tND$. Then for some set of $K$ rows, the output of $E$ on a
row uniform on that set and an independent uniform seed has collision probability at least
$1/(D^2t)$, stated as $D^2t$ times the collision probability being at least $1$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Problem 6.4(3), p. 205, asks for a one-bit-deficit lower bound and suggests testing mass on a
target set. The all-target-size obstruction is proved here. -/
theorem obstruction [Nonempty Y] [Nonempty S] (E : X → S → Y) {K t : ℕ}
    (hK : 0 < K) (hN : K ≤ Fintype.card X) (ht : t ≤ Fintype.card Y)
    (h : K * Fintype.card Y ≤ t * (Fintype.card X * Fintype.card S)) :
    ∃ rows : Finset X, rows.card = K ∧
      1 ≤ (Fintype.card S : ℝ)^2 * t * collision (flatOut E rows) := by
  obtain ⟨rows,T,hr,hT,hw⟩ := witness E hK hN ht h
  have hcs := (pow_le_pow_left₀ (inv_nonneg.mpr (Nat.cast_nonneg _)) hw 2).trans
    (event_sq (flatOut E rows) T)
  rw [hT, inv_pow] at hcs
  have hD : (0 : ℝ) < Fintype.card S := Nat.cast_pos.mpr Fintype.card_pos
  refine ⟨rows,hr,?_⟩
  have hc := mul_le_mul_of_nonneg_left hcs (sq_nonneg (Fintype.card S : ℝ))
  rwa [mul_inv_cancel₀ (pow_ne_zero _ hD.ne'), ← mul_assoc] at hc

/-- **Tradeoff for flat inputs at one bit of deficiency.** For nonempty finite alphabets and
$1\le K\le N$, if every flat $K$-row source has output collision probability at most $2/M$,
then $1<2KD/N+2D^2/M$. The strict inequality is due to the ceiling in the choice of a target
size; it does not assume any spectral contraction or balance of the table.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Problem 6.4(3), pp. 204–205, asks for a seed-length lower bound under a guarantee on all Rényi
sources. This stronger finite inequality tests only flat inputs. -/
theorem tradeoff [Nonempty X] [Nonempty Y] [Nonempty S] (E : X → S → Y) {K : ℕ}
    (hK : 0 < K) (hN : K ≤ Fintype.card X)
    (cap : ∀ rows : Finset X, rows.card = K → collision (flatOut E rows) ≤ 2 / Fintype.card Y) :
    1 < 2 * K * Fintype.card S / Fintype.card X + 2 * (Fintype.card S : ℝ)^2 / Fintype.card Y := by
  let N : ℝ := Fintype.card X
  let M : ℝ := Fintype.card Y
  let D : ℝ := Fintype.card S
  have hn : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hm : 0 < M := Nat.cast_pos.mpr Fintype.card_pos
  have hd : 0 < D := Nat.cast_pos.mpr Fintype.card_pos
  have hk : (K : ℝ) ≤ N := Nat.cast_le.mpr hN
  have hd1 : 1 ≤ D := Nat.one_le_cast.mpr Fintype.card_pos
  let x := K * M / (N*D)
  let t := ⌈x⌉₊
  have hnd := mul_pos hn hd
  have hx : x ≤ M := by
    apply (div_le_iff₀ hnd).mpr; nlinarith [mul_le_mul_of_nonneg_right hk hm.le,
      mul_le_mul_of_nonneg_left hd1 (mul_nonneg hm.le hn.le)]
  have hhit : K * M ≤ t * (N*D) := (div_le_iff₀ hnd).mp (Nat.le_ceil x)
  dsimp only [N,M,D] at hhit
  obtain ⟨rows,hr,hc⟩ := obstruction E hK hN (Nat.ceil_le.mpr hx) (by exact_mod_cast hhit)
  have hub := cap rows hr
  have ht : (t : ℝ) < x + 1 := Nat.ceil_lt_add_one (div_nonneg
    (mul_nonneg (Nat.cast_nonneg K) hm.le) hnd.le)
  have h1 : 1 ≤ D^2 * t * (2/M) := hc.trans (mul_le_mul_of_nonneg_left hub
    (mul_nonneg (sq_nonneg D) (Nat.cast_nonneg _)))
  have h2 := mul_lt_mul_of_pos_left ht (show 0 < D^2 * (2/M) by positivity)
  have h3 : 1 < D^2 * (2/M) * (x+1) := by linarith [mul_right_comm (D^2) (t : ℝ) (2/M)]
  apply h3.trans_eq; dsimp only [x]; change _ = 2 * K * D / N + 2*D^2 / M
  field_simp

/-- **Seed-length dichotomy in cardinalities.**
Let $E$ map a row in a nonempty finite set $X$ and a seed in a nonempty finite set $S$ to an
output in a nonempty finite set $Y$, with $N=|X|$, $D=|S|$ and $M=|Y|$, and let $1\le K\le N$.
Suppose that for every set of $K$ rows, the output of $E$ on a row uniform on that set and an
independent uniform seed has collision probability at most $2/M$. Then $N<4KD$ or $M<4D^2$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Problem 6.4(3), p. 205, asks for the seed length up to an additive constant. The finite
alternative with factors four follows from the tradeoff proved here. -/
theorem alternatives [Nonempty X] [Nonempty Y] [Nonempty S] (E : X → S → Y) {K : ℕ}
    (hK : 0 < K) (hN : K ≤ Fintype.card X)
    (cap : ∀ rows : Finset X, rows.card = K → collision (flatOut E rows) ≤ 2 / Fintype.card Y) :
    Fintype.card X < 4 * K * Fintype.card S ∨ Fintype.card Y < 4 * Fintype.card S ^ 2 := by
  have h := tradeoff E hK hN cap
  by_contra! contra
  obtain ⟨ha,hb⟩ := contra
  have h1 : 2 * K * Fintype.card S / (Fintype.card X : ℝ) ≤ 1/2 := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)]
    have H : (4 : ℝ) * K * Fintype.card S ≤ Fintype.card X := by exact_mod_cast ha
    linarith
  have h2 : 2 * (Fintype.card S : ℝ)^2 / Fintype.card Y ≤ 1/2 := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)]
    have H : (4 : ℝ) * (Fintype.card S : ℝ)^2 ≤ Fintype.card Y := by exact_mod_cast hb
    linarith
  linarith

/-- **Output law for arbitrary source masses.** Push a row law through the table using an
independent uniform seed on a nonempty alphabet. The input need not be flat or balanced.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Problem 6.4, p. 204, defines Rényi extraction on a source and a uniform seed. Here the finite
joint sampling is written as a sum over labeled incidences. -/
noncomputable def output (E : X → S → Y) (p : X → ℝ) (y : Y) : ℝ :=
  (∑ z ∈ univ.filter (fun z : X × S ↦ E z.1 z.2 = y), p z.1) / Fintype.card S

omit [Fintype Y] in
private lemma output_flat [DecidableEq X] (E : X → S → Y) (U : Finset X) (y : Y) :
    output E (fun x ↦ if x ∈ U then (U.card : ℝ)⁻¹ else 0) y = flatOut E U y := by
  classical
  let V := univ.filter (fun z : X × S ↦ E z.1 z.2 = y)
  have eqset : V.filter (fun z ↦ z.1 ∈ U) = (U ×ˢ univ).filter (fun z ↦ E z.1 z.2 = y) := by
    ext z; simp [V, and_comm]
  unfold output flatOut; rw [← sum_filter]; change (∑ _z ∈ V.filter _, _) / _ = _
  rw [eqset]; simp [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]

/-- **Seed bits from the one-bit Rényi guarantee.** On $n$ input, $d$ seed and $m$ output bits,
assume every normalized law with collision probability at most $2^{-k}$ produces collision
probability at most $2/2^m$. These are precisely the base-two entropy cutoffs $k$ and $m-1$.
For $k\le n$, necessarily $d>\min(n-k-2,m/2-1)$, hence $d\ge\min(n-k,m/2)-2$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.4, Problem 6.4(3), p. 205, asks for the lower bound with an unspecified additive constant. The
explicit finite constants follow here by restricting the assumed guarantee to flat sources of
size $2^k$; no sufficiency is asserted. -/
theorem bit_length (n d m k : ℕ) (hk : k ≤ n)
    (E : (Fin n → Bool) → (Fin d → Bool) → (Fin m → Bool))
    (extracts : ∀ p : (Fin n → Bool) → ℝ, (∀ x, 0 ≤ p x) → ∑ x, p x = 1 →
      collision p ≤ ((2 : ℝ)^k)⁻¹ → collision (output E p) ≤ 2 / (2 : ℝ)^m) :
    min ((n : ℝ) - k - 2) ((m : ℝ)/2 - 1) < d ∧ min ((n : ℝ) - k) ((m : ℝ)/2) - 2 ≤ d := by
  classical
  have cap (U : Finset (Fin n → Bool)) (hu : U.card = 2^k) :
      collision (flatOut E U) ≤ 2 / Fintype.card (Fin m → Bool) := by
    let p x := if x ∈ U then (U.card : ℝ)⁻¹ else 0
    have hnorm : (∑ x, p x) = 1 := by simp [p,hu]
    have hcp : collision p ≤ ((2 : ℝ)^k)⁻¹ := by
      simp only [collision, p, ite_pow, zero_pow (by decide : 2 ≠ 0), ← sum_filter]; simp [hu, sq]
    have he : output E p = flatOut E U := funext (output_flat E U)
    simpa [he] using extracts p (fun x ↦ by dsimp [p]; split_ifs <;> positivity) hnorm hcp
  have hh := alternatives E (K := 2^k) (by positivity)
    (by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hk) cap
  simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool] at hh
  have result : (n : ℝ) - k - 2 < d ∨ (m : ℝ)/2 - 1 < d := by
    rcases hh with H | H
    · have hp : (2 : ℕ)^n < 2^(2+k+d) := by simpa [pow_add] using H
      have hn := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hp
      left; exact_mod_cast (show (n : ℤ) - k - 2 < d by omega)
    · have hp : (2 : ℕ)^m < 2^(2+d*2) := by simpa [pow_add, pow_mul] using H
      have hm := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hp
      right; have H' : (m : ℝ) < 2 + d*2 := by exact_mod_cast hm
      linarith
  rcases result with hl | hr
  · exact ⟨(min_le_left ..).trans_lt hl, by linarith [min_le_left ((n : ℝ)-k) ((m : ℝ)/2)]⟩
  · exact ⟨(min_le_right ..).trans_lt hr, by linarith [min_le_right ((n : ℝ)-k) ((m : ℝ)/2)]⟩

/-- **Degree lower bound with an explicit constant.**
Let $E$ map a row in a nonempty finite set $X$ and a seed in a nonempty finite set $S$ to an
output in a nonempty finite set $Y$, with $N=|X|$, $D=|S|$ and $M=|Y|$, and let $1\le K\le N$.
Suppose that for every set of $K$ rows, the output of $E$ on a row uniform on that set and an
independent uniform seed has collision probability at most $2/M$. Then
$\min(N/(4K),\sqrt M/2)<D$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Problem 6.4(3), p. 205, asks for the corresponding seed-bit bound up to an additive constant;
this finite cardinality form needs only the flat-source tests. -/
theorem degree [Nonempty X] [Nonempty Y] [Nonempty S] (E : X → S → Y) {K : ℕ}
    (hK : 0 < K) (hN : K ≤ Fintype.card X)
    (cap : ∀ rows : Finset X, rows.card = K → collision (flatOut E rows) ≤ 2 / Fintype.card Y) :
    min (Fintype.card X / (4 * (K : ℝ))) (Real.sqrt (Fintype.card Y) / 2) < Fintype.card S := by
  rcases alternatives E hK hN cap with hx | hy
  · apply (min_le_left ..).trans_lt; rw [div_lt_iff₀ (by positivity)]
    exact_mod_cast (show Fintype.card X < Fintype.card S * (4*K) by simpa [mul_comm] using hx)
  · apply (min_le_right ..).trans_lt
    have ha : (Fintype.card Y : ℝ) < 4 * (Fintype.card S : ℝ)^2 := by exact_mod_cast hy
    have hd : (0 : ℝ) < Fintype.card S := Nat.cast_pos.mpr Fintype.card_pos
    have hh := Real.sq_sqrt (Nat.cast_nonneg (Fintype.card Y))
    by_contra! h; nlinarith [sq_nonneg (Real.sqrt (Fintype.card Y) - 2 * Fintype.card S),
      mul_nonneg (by linarith : 0 ≤ Real.sqrt (Fintype.card Y) - 2 * Fintype.card S)
        (by positivity : 0 ≤ Real.sqrt (Fintype.card Y) + 2 * Fintype.card S)]

end MathlibExt.InformationTheory.CollisionSeedObstruction
