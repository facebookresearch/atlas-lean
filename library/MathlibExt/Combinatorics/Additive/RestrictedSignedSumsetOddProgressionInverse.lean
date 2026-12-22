/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.AP.Basic
public import MathlibExt.Combinatorics.Additive.RestrictedSignedSumset
public import MathlibExt.Combinatorics.Additive.RestrictedSignedSumsetAPOneExtra
public import MathlibExt.Combinatorics.RestrictedSignedSumsetCardRestrictedSignedSumsetFourFiveGe
import MathlibExt.Combinatorics.Additive.RestrictedSignedSumsetAPEquality
import MathlibExt.Combinatorics.Additive.RestrictedSignedSumsetAPZero
import MathlibExt.Combinatorics.Additive.RestrictedSignedSumsetWitnessCount
import MathlibExt.Combinatorics.Additive.RestrictedSumsetCardinality
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Order.WellFounded
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Inverse theorems for extremal restricted signed sumsets of nonnegative integers

Let $4 \le h \le k - 1$ and let $A = \{a_1 < \dots < a_k\}$ be positive integers with
$|h^{\wedge}_{\pm} A| = 2hk - h^2 + 1$. Write $A_{h+1} = \{a_1, \dots, a_{h+1}\}$ and
$A' = A \setminus \{a_1\}$.

The sets $-h^{\wedge} A'$, $h^{\wedge}_{\pm} A_{h+1}$ and $h^{\wedge} A'$ lie in
$h^{\wedge}_{\pm} A$ and meet only in $\pm(a_2 + \dots + a_{h+1})$. When
$|h^{\wedge}_{\pm} A_{h+1}| \ge (h+1)^2$, Nathanson's bound for $h^{\wedge} A'$ makes the count
tight: their union is $h^{\wedge}_{\pm} A$ and $|h^{\wedge} A'|$ is minimal. If the union is all of
$h^{\wedge}_{\pm} A$ and $k \ge h + 2$, the element $a_1 + a_3 + \dots + a_h + a_{h+2}$ is
larger than every element of $h^{\wedge}_{\pm} A_{h+1}$ other than its maximum and smaller than
every element of $h^{\wedge} A'$ other than its minimum. Both of these extremes equal
$a_2 + \dots + a_{h+1}$, so the element equals that sum, which gives
$a_{h+2} - a_{h+1} = a_2 - a_1$. Each of the conditions (a)–(e) then makes $A$ an arithmetic
progression, and Corollary 1 identifies its difference as $2a_1$.

Under conditions (d) and (e) with $k = h + 1$ there is no $a_{h+2}$. There $A'$ is an
arithmetic progression and $|h^{\wedge}_{\pm} A| = (h+1)^2$. For $0 < a < c$ and $e > 0$, the
set $\{a\} \cup \{c + je : 0 \le j < h\}$ with $h \ge 4$ has at least $(h+1)^2$ restricted
signed $h$-fold sums, with equality only when $c = 3a$ and $e = 2a$. This is proved by
induction on $h$ from the five-element case, Theorem 10 of the source
(`card_restrictedSignedSumset_four_five_ge`). Going from $h$ to $h + 1$, adjoining the next
term $p$ gives the previous sumset shifted by $p$, and at least $2h + 3$ further sums lie below
that copy. Those are counted by a second induction: below the copy lie the sums counted at the
previous step shifted down by $p$, and two more, either both in the last window of width $2e$
or one there and one below it.

When the least element is zero, the threshold for the first $h+1$ terms changes from
$(h+1)^2$ to $h(h+1)+1$. The same union and gap arguments apply. In the short case
$k=h+1$, a positive tail $c,c+e,\dots$ of step $e>0$ with $c\ne e$ gives at least
eight distinct restricted signed sums of two elements already on $\{0,c,c+e\}$.
Each extension from $n$ to $n+1$ for $n\ge 2$ adds at least $2n+2$ to the count,
ruling out equality.

## References

* Mohan, Raj Kumar Mistri, and Ram Krishna Pandey, *Some Direct and Inverse Problems for the
  Restricted Signed Sumset in the Set of Integers*, INTEGERS 24 (2024), Article A81, Theorem 5
  and its proof, pp. 8–10, with Theorem 2 (Nathanson), Theorem 3, Corollary 1 and Lemma 1.
  The paper's proof of cases (d) and (e) uses $a_{h+2}$, which does not exist when $k = h + 1$;
  the induction for that case is ours, with Theorem 10 of the source as its base case.
-/

open Finset

namespace MetaMathlibExt

@[expose] public section

/-- **Values of a finite integer sequence after its first term.** For a sequence
$a_0, \dots, a_{k-1}$ of integers, this is the set $\{a_i : 1 \le i < k\}$. When the sequence is
strictly increasing, it is the set $A' = A \setminus \{a_0\}$ obtained from
$A = \{a_0, \dots, a_{k-1}\}$ by removing its least element.

Source: Mohan, Raj Kumar Mistri, Ram Krishna Pandey, *Some Direct and Inverse Problems for the
Restricted Signed Sumset in the Set of Integers*, INTEGERS 24 (2024), Article A81, notation `A'`. -/
public def tailFinset {k : ℕ} (a : Fin k → ℤ) : Finset ℤ :=
  (Finset.univ.filter fun i : Fin k => 0 < (i : ℕ)).image a

/-- **Zero-based integer interval.** For a natural number $k$, the integer interval $[0, k-1]$ is
the set $\{0, 1, \dots, k-1\}$ of integers $i$ with $0 \le i < k$; it is empty when $k = 0$.

Source: Mohan, Raj Kumar Mistri, Ram Krishna Pandey, *Some Direct and Inverse Problems for the
Restricted Signed Sumset in the Set of Integers*, INTEGERS 24 (2024), Article A81, interval
notation (not read; unverified). -/
public def zeroInterval (k : ℕ) : Finset ℤ :=
  (Finset.range k).image (fun i : ℕ => (i : ℤ))

end

/-! ### A point followed by an arithmetic progression

The set $\{a\} \cup \{c + je : j < n\}$ with $0 < a < c$ and $e > 0$. -/

private theorem mem_rss_of_support {h : ℕ} {A B N : Finset ℤ} (hBA : B ⊆ A) (hB : B.card = h)
    (hNB : N ⊆ B) : (∑ x ∈ B, x) - 2 * ∑ x ∈ N, x ∈ restrictedSignedSumset h A := by
  unfold restrictedSignedSumset
  exact Finset.mem_image.mpr ⟨⟨B, N⟩, Finset.mem_sigma.mpr
    ⟨Finset.mem_powersetCard.mpr ⟨hBA, hB⟩, Finset.mem_powerset.mpr hNB⟩, rfl⟩

private theorem support_of_mem_rss {h : ℕ} {A : Finset ℤ} {x : ℤ}
    (hx : x ∈ restrictedSignedSumset h A) :
    ∃ B ⊆ A, B.card = h ∧ ∃ N ⊆ B, (∑ y ∈ B, y) - 2 * ∑ y ∈ N, y = x := by
  unfold restrictedSignedSumset at hx
  obtain ⟨⟨B, N⟩, hp, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨hB, hN⟩ := Finset.mem_sigma.mp hp
  exact ⟨B, (Finset.mem_powersetCard.mp hB).1, (Finset.mem_powersetCard.mp hB).2, N,
    Finset.mem_powerset.mp hN, rfl⟩

/-- Adjoining a new element `b` with sign `+` or `-` to the supports. -/
private theorem shift_mem_rss {n : ℕ} {A : Finset ℤ} {b x : ℤ} (hb : b ∉ A)
    (hx : x ∈ restrictedSignedSumset n A) :
    x + b ∈ restrictedSignedSumset (n + 1) (insert b A) ∧
      x - b ∈ restrictedSignedSumset (n + 1) (insert b A) := by
  obtain ⟨B, hBA, hB, N, hNB, rfl⟩ := support_of_mem_rss hx
  have hbB : b ∉ B := fun h => hb (hBA h)
  have hbN : b ∉ N := fun h => hbB (hNB h)
  have hBA' : insert b B ⊆ insert b A := Finset.insert_subset_insert _ hBA
  have hB' : (insert b B).card = n + 1 := by rw [Finset.card_insert_of_notMem hbB, hB]
  constructor
  · have := mem_rss_of_support hBA' hB' (N := N) ((hNB).trans (Finset.subset_insert _ _))
    rw [Finset.sum_insert hbB] at this
    convert this using 1
    ring
  · have := mem_rss_of_support hBA' hB' (N := insert b N) (Finset.insert_subset_insert _ hNB)
    rw [Finset.sum_insert hbB, Finset.sum_insert hbN] at this
    convert this using 1
    ring

/-! ### The point-and-progression sets -/

/-- The term `c + j e`. -/
private def apF (c e : ℤ) (j : ℕ) : ℤ := c + (j : ℤ) * e

/-- The progression `{c + j e : j < n}`. -/
private def apP (c e : ℤ) (n : ℕ) : Finset ℤ := (Finset.range n).image (apF c e)

/-- The set `{a} ∪ {c + j e : j < n}`. -/
private def apT (a c e : ℤ) (n : ℕ) : Finset ℤ := insert a (apP c e n)

/-- The sum `∑_{j < n} (c + j e)`. -/
private def apS (c e : ℤ) (n : ℕ) : ℤ := ∑ j ∈ Finset.range n, apF c e j

section

variable {a c e : ℤ}

private theorem apF_succ (c e : ℤ) (j : ℕ) : apF c e (j + 1) = apF c e j + e := by
  simp only [apF]; push_cast; ring

private theorem apF_strictMono (he : 0 < e) : StrictMono (apF c e) := by
  intro i j hij
  have : (i : ℤ) < j := by exact_mod_cast hij
  simp only [apF]
  nlinarith

private theorem apF_ge (he : 0 < e) (j : ℕ) : c ≤ apF c e j := by
  simp only [apF]
  have : (0 : ℤ) ≤ j := by positivity
  nlinarith

private theorem apS_succ (c e : ℤ) (n : ℕ) : apS c e (n + 1) = apS c e n + apF c e n := by
  simp only [apS, Finset.sum_range_succ]

private theorem apP_succ (c e : ℤ) (n : ℕ) :
    apP c e (n + 1) = insert (apF c e n) (apP c e n) := by
  simp only [apP, Finset.range_add_one, Finset.image_insert]

private theorem mem_apP {n : ℕ} {y : ℤ} : y ∈ apP c e n ↔ ∃ j < n, apF c e j = y := by
  simp only [apP, Finset.mem_image, Finset.mem_range]

private theorem apF_notMem_apP (he : 0 < e) (n : ℕ) : apF c e n ∉ apP c e n := by
  intro h
  obtain ⟨j, hj, hjn⟩ := mem_apP.mp h
  exact (apF_strictMono he hj).ne hjn

private theorem card_apP (he : 0 < e) (n : ℕ) : (apP c e n).card = n := by
  rw [apP, Finset.card_image_of_injective _ (apF_strictMono he).injective, Finset.card_range]

private theorem sum_apP (he : 0 < e) (n : ℕ) : ∑ y ∈ apP c e n, y = apS c e n := by
  rw [apP, Finset.sum_image (fun i _ j _ hij => (apF_strictMono he).injective hij), apS]

private theorem ge_of_mem_apP (he : 0 < e) {n : ℕ} {y : ℤ} (hy : y ∈ apP c e n) : c ≤ y := by
  obtain ⟨j, -, rfl⟩ := mem_apP.mp hy
  exact apF_ge he j

private theorem le_of_mem_apP (he : 0 < e) {n : ℕ} {y : ℤ} (hy : y ∈ apP c e (n + 1)) :
    y ≤ apF c e n := by
  obtain ⟨j, hj, rfl⟩ := mem_apP.mp hy
  exact (apF_strictMono he).monotone (Nat.lt_succ_iff.mp hj)

private theorem a_notMem_apP (hac : a < c) (he : 0 < e) (n : ℕ) : a ∉ apP c e n := fun h =>
  absurd (ge_of_mem_apP he h) (not_le.mpr hac)

private theorem apT_succ (c e : ℤ) (n : ℕ) :
    apT a c e (n + 1) = insert (apF c e n) (apT a c e n) := by
  simp only [apT, apP_succ, Finset.insert_comm]

private theorem apF_notMem_apT (hac : a < c) (he : 0 < e) (n : ℕ) : apF c e n ∉ apT a c e n := by
  intro h
  rcases Finset.mem_insert.mp h with h | h
  · exact absurd (h ▸ apF_ge he n) (not_le.mpr hac)
  · exact apF_notMem_apP he n h

private theorem card_apT (hac : a < c) (he : 0 < e) (n : ℕ) : (apT a c e n).card = n + 1 := by
  rw [apT, Finset.card_insert_of_notMem (a_notMem_apP hac he n), card_apP he]

private theorem sum_nonneg_of_subset_apT (ha : 0 ≤ a) (hac : a < c) (he : 0 < e) {n : ℕ}
    {S : Finset ℤ} (hS : S ⊆ apT a c e n) : 0 ≤ ∑ y ∈ S, y :=
  Finset.sum_nonneg fun y hy => by
    rcases Finset.mem_insert.mp (hS hy) with rfl | h
    · exact ha
    · exact (hac.trans_le (ge_of_mem_apP he h)).le |> fun h' => by linarith

/-- A nonempty subset of the progression sums to at least `c`. -/
private theorem sum_ge_of_nonempty_subset_apP (ha : 0 ≤ a) (hac : a < c) (he : 0 < e) {n : ℕ}
    {S : Finset ℤ} (hS : S ⊆ apP c e n) (hne : S.Nonempty) : c ≤ ∑ y ∈ S, y := by
  obtain ⟨y, hy⟩ := hne
  have hpos : ∀ z ∈ S, 0 ≤ z := fun z hz => by
    have := ge_of_mem_apP he (hS hz); linarith
  calc c ≤ y := ge_of_mem_apP he (hS hy)
    _ ≤ ∑ z ∈ S, z := Finset.single_le_sum hpos hy

/-- Every element of the `n`-fold restricted signed sumset of the `(n+1)`-element set
`apT a c e n` is at least `-apS c e n`. -/
private theorem ge_neg_apS_of_mem (ha : 0 ≤ a) (hac : a < c) (he : 0 < e) {n : ℕ} {z : ℤ}
    (hz : z ∈ restrictedSignedSumset n (apT a c e n)) : -apS c e n ≤ z := by
  obtain ⟨B, hBA, hB, N, hNB, rfl⟩ := support_of_mem_rss hz
  have hN : ∑ y ∈ N, y ≤ ∑ y ∈ B, y :=
    Finset.sum_le_sum_of_subset_of_nonneg hNB fun y hy _ =>
      sum_nonneg_of_subset_apT ha hac he (Finset.singleton_subset_iff.mpr (hBA hy)) |>
        fun h => by simpa using h
  have hN0 : 0 ≤ ∑ y ∈ N, y := sum_nonneg_of_subset_apT ha hac he (hNB.trans hBA)
  -- `∑ B ≤ apS n`: `B` misses exactly one element of `apT`, which is at least `a`.
  have hsd : (apT a c e n \ B).card = 1 := by
    rw [Finset.card_sdiff_of_subset hBA, card_apT hac he, hB]; simp
  obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hsd
  have hwmem : w ∈ apT a c e n := by
    have : w ∈ apT a c e n \ B := hw ▸ Finset.mem_singleton_self w
    exact (Finset.mem_sdiff.mp this).1
  have hwa : a ≤ w := by
    rcases Finset.mem_insert.mp hwmem with rfl | h
    · exact le_rfl
    · exact hac.le.trans (ge_of_mem_apP he h)
  have hsum : ∑ y ∈ B, y + w = a + apS c e n := by
    have h1 := Finset.sum_sdiff hBA (f := fun y => y)
    rw [hw, Finset.sum_singleton] at h1
    rw [apT, Finset.sum_insert (a_notMem_apP hac he n), sum_apP he] at h1
    linarith
  linarith

end

/-! ### Counting below the shifted copy -/

section

variable {a c e : ℤ}

private theorem rss_mono {h : ℕ} {A A' : Finset ℤ} (hA : A ⊆ A') :
    restrictedSignedSumset h A ⊆ restrictedSignedSumset h A' := by
  intro x hx
  obtain ⟨B, hBA, hB, N, hNB, rfl⟩ := support_of_mem_rss hx
  exact mem_rss_of_support (hBA.trans hA) hB hNB

private theorem card_ge_of_list {S : Finset ℤ} {L : List ℤ} (hL : L.Nodup)
    (hm : ∀ x ∈ L, x ∈ S) : L.length ≤ S.card := by
  have := Finset.card_le_card (show L.toFinset ⊆ S from fun x hx => hm x (List.mem_toFinset.mp hx))
  rwa [List.toFinset_card_of_nodup hL] at this

/-- Seven pairwise distinct elements of `S` give `7 ≤ S.card`. -/
private theorem seven_le {S : Finset ℤ} {x0 x1 x2 x3 x4 x5 x6 : ℤ} (h0 : x0 ∈ S) (h1 : x1 ∈ S)
    (h2 : x2 ∈ S) (h3 : x3 ∈ S) (h4 : x4 ∈ S) (h5 : x5 ∈ S) (h6 : x6 ∈ S)
    (hd : [x0, x1, x2, x3, x4, x5, x6].Nodup) : 7 ≤ S.card := by
  refine card_ge_of_list hd fun x hx => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

/-- The elements of the `(n+1)`-fold sumset of `apT a c e (n+1)` below the threshold
`apF n - apS n`, which is the least element of the copy shifted by the next term. -/
private def lowPart (a c e : ℤ) (n : ℕ) : Finset ℤ :=
  (restrictedSignedSumset (n + 1) (apT a c e (n + 1))).filter
    (fun y => y < apF c e n - apS c e n)

private theorem base_mem (hac : a < c) (he : 0 < e) (u : Fin 4 → ℤ)
    (hu : ∀ i, u i = -1 ∨ u i = 0 ∨ u i = 1) (hcount : ∑ i, |u i| = 3) :
    (∑ i, u i * ![a, c, c + e, c + 2 * e] i) ∈ restrictedSignedSumset 3 (apT a c e 3) := by
  have hmono : StrictMono ![a, c, c + e, c + 2 * e] := by
    refine Fin.strictMono_iff_lt_succ.mpr fun i => ?_
    fin_cases i
    · change a < c; exact hac
    · change c < c + e; linarith
    · change c + e < c + 2 * e; linarith
  have hinj : Function.Injective ![a, c, c + e, c + 2 * e] := hmono.injective
  have hsub : orderedFinset ![a, c, c + e, c + 2 * e] ⊆ apT a c e 3 := by
    intro y hy
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hy
    simp only [apT, Finset.mem_insert, mem_apP, apF]
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr ⟨0, by norm_num, by simp⟩
    · exact Or.inr ⟨1, by norm_num, by simp⟩
    · exact Or.inr ⟨2, by norm_num, by simp⟩
  exact rss_mono hsub (mem_restrictedSignedSumset_of_fin_coefficients hinj u hu hcount)

private theorem lowPart_two_mem (hac : a < c) (he : 0 < e) (u : Fin 4 → ℤ)
    (hu : ∀ i, u i = -1 ∨ u i = 0 ∨ u i = 1) (hcount : ∑ i, |u i| = 3)
    (hlt : u 0 * a + u 1 * c + u 2 * (c + e) + u 3 * (c + 2 * e) < e - c) :
    u 0 * a + u 1 * c + u 2 * (c + e) + u 3 * (c + 2 * e) ∈ lowPart a c e 2 := by
  have hS3 : apS c e 2 = 2 * c + e := by
    simp only [apS, Finset.sum_range_succ, Finset.sum_range_zero, apF]; push_cast; ring
  have hF2 : apF c e 2 = c + 2 * e := by simp only [apF]; push_cast; ring
  have hm := base_mem hac he u hu hcount
  simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at hm
  refine Finset.mem_filter.mpr ⟨hm, ?_⟩
  rw [hS3, hF2]; linarith

private theorem nodup7 {x0 x1 x2 x3 x4 x5 x6 : ℤ}
    (h01 : x0 ≠ x1) (h02 : x0 ≠ x2) (h03 : x0 ≠ x3) (h04 : x0 ≠ x4) (h05 : x0 ≠ x5)
    (h06 : x0 ≠ x6) (h12 : x1 ≠ x2) (h13 : x1 ≠ x3) (h14 : x1 ≠ x4) (h15 : x1 ≠ x5)
    (h16 : x1 ≠ x6) (h23 : x2 ≠ x3) (h24 : x2 ≠ x4) (h25 : x2 ≠ x5) (h26 : x2 ≠ x6)
    (h34 : x3 ≠ x4) (h35 : x3 ≠ x5) (h36 : x3 ≠ x6) (h45 : x4 ≠ x5) (h46 : x4 ≠ x6)
    (h56 : x5 ≠ x6) : [x0, x1, x2, x3, x4, x5, x6].Nodup := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true, not_false_eq_true]
  exact ⟨⟨h01, h02, h03, h04, h05, h06⟩, ⟨h12, h13, h14, h15, h16⟩, ⟨h23, h24, h25, h26⟩,
    ⟨h34, h35, h36⟩, ⟨h45, h46⟩, h56⟩

private theorem card_lowPart_two_gen (hac : a < c) (he : 0 < e) (ha : 0 < a)
    (h1 : c ≠ e + a) (h3 : c ≠ 2 * e + a) : 7 ≤ (lowPart a c e 2).card := by
  have r0 := lowPart_two_mem hac he ![0, -1, -1, -1] (by decide) (by decide) (by simp; linarith)
  have r1 := lowPart_two_mem hac he ![-1, 0, -1, -1] (by decide) (by decide) (by simp; linarith)
  have r2 := lowPart_two_mem hac he ![1, 0, -1, -1] (by decide) (by decide) (by simp; linarith)
  have r3 := lowPart_two_mem hac he ![1, -1, 0, -1] (by decide) (by decide) (by simp; linarith)
  have r4 := lowPart_two_mem hac he ![1, -1, -1, 0] (by decide) (by decide) (by simp; linarith)
  have r5 := lowPart_two_mem hac he ![0, 1, -1, -1] (by decide) (by decide) (by simp; linarith)
  have r6 := lowPart_two_mem hac he ![0, -1, 1, -1] (by decide) (by decide) (by simp; linarith)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at r0 r1 r2 r3 r4 r5 r6
  refine seven_le r0 r1 r2 r3 r4 r5 r6 (nodup7 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_) <;>
    first
    | (intro h; linarith)
    | (intro h; exact h1 (by linarith))
    | (intro h; exact h3 (by linarith))

private theorem card_lowPart_two_e1 (hac : a < c) (he : 0 < e) (ha : 0 < a)
    (h1 : c = e + a) (h2 : e ≠ 2 * a) : 7 ≤ (lowPart a c e 2).card := by
  have r0 := lowPart_two_mem hac he ![0, -1, -1, -1] (by decide) (by decide) (by simp; linarith)
  have r1 := lowPart_two_mem hac he ![-1, 0, -1, -1] (by decide) (by decide) (by simp; linarith)
  have r2 := lowPart_two_mem hac he ![1, 0, -1, -1] (by decide) (by decide) (by simp; linarith)
  have r7 := lowPart_two_mem hac he ![-1, -1, 0, -1] (by decide) (by decide) (by simp; linarith)
  have r4 := lowPart_two_mem hac he ![1, -1, -1, 0] (by decide) (by decide) (by simp; linarith)
  have r5 := lowPart_two_mem hac he ![0, 1, -1, -1] (by decide) (by decide) (by simp; linarith)
  have r6 := lowPart_two_mem hac he ![0, -1, 1, -1] (by decide) (by decide) (by simp; linarith)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at r0 r1 r2 r7 r4 r5 r6
  subst h1
  refine seven_le r0 r1 r2 r7 r4 r5 r6 (nodup7 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_) <;>
    first
    | (intro h; linarith)
    | (intro h; exact h2 (by linarith))

private theorem card_lowPart_two_e1' (hac : a < c) (he : 0 < e) (ha : 0 < a)
    (h1 : c = e + a) (h2 : e = 2 * a) : 7 ≤ (lowPart a c e 2).card := by
  have r0 := lowPart_two_mem hac he ![0, -1, -1, -1] (by decide) (by decide) (by simp; linarith)
  have r1 := lowPart_two_mem hac he ![-1, 0, -1, -1] (by decide) (by decide) (by simp; linarith)
  have r2 := lowPart_two_mem hac he ![1, 0, -1, -1] (by decide) (by decide) (by simp; linarith)
  have r4 := lowPart_two_mem hac he ![1, -1, -1, 0] (by decide) (by decide) (by simp; linarith)
  have r5 := lowPart_two_mem hac he ![0, 1, -1, -1] (by decide) (by decide) (by simp; linarith)
  have r6 := lowPart_two_mem hac he ![0, -1, 1, -1] (by decide) (by decide) (by simp; linarith)
  have r8 := lowPart_two_mem hac he ![-1, 1, -1, 0] (by decide) (by decide) (by simp; linarith)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at r0 r1 r2 r4 r5 r6 r8
  subst h1; subst h2
  refine seven_le r0 r1 r2 r4 r5 r6 r8 (nodup7 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_) <;> (intro h; linarith)

private theorem card_lowPart_two_e2 (hac : a < c) (he : 0 < e) (ha : 0 < a)
    (h3 : c = 2 * e + a) (h2 : e ≠ 2 * a) : 7 ≤ (lowPart a c e 2).card := by
  have r0 := lowPart_two_mem hac he ![0, -1, -1, -1] (by decide) (by decide) (by simp; linarith)
  have r1 := lowPart_two_mem hac he ![-1, 0, -1, -1] (by decide) (by decide) (by simp; linarith)
  have r2 := lowPart_two_mem hac he ![1, 0, -1, -1] (by decide) (by decide) (by simp; linarith)
  have r3 := lowPart_two_mem hac he ![1, -1, 0, -1] (by decide) (by decide) (by simp; linarith)
  have r7 := lowPart_two_mem hac he ![-1, -1, 0, -1] (by decide) (by decide) (by simp; linarith)
  have r5 := lowPart_two_mem hac he ![0, 1, -1, -1] (by decide) (by decide) (by simp; linarith)
  have r6 := lowPart_two_mem hac he ![0, -1, 1, -1] (by decide) (by decide) (by simp; linarith)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at r0 r1 r2 r3 r7 r5 r6
  subst h3
  refine seven_le r0 r1 r2 r3 r7 r5 r6 (nodup7 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_) <;>
    first
    | (intro h; linarith)
    | (intro h; exact h2 (by linarith))

private theorem card_lowPart_two_e2' (hac : a < c) (he : 0 < e) (ha : 0 < a)
    (h3 : c = 2 * e + a) (h2 : e = 2 * a) : 7 ≤ (lowPart a c e 2).card := by
  have r0 := lowPart_two_mem hac he ![0, -1, -1, -1] (by decide) (by decide) (by simp; linarith)
  have r1 := lowPart_two_mem hac he ![-1, 0, -1, -1] (by decide) (by decide) (by simp; linarith)
  have r2 := lowPart_two_mem hac he ![1, 0, -1, -1] (by decide) (by decide) (by simp; linarith)
  have r3 := lowPart_two_mem hac he ![1, -1, 0, -1] (by decide) (by decide) (by simp; linarith)
  have r5 := lowPart_two_mem hac he ![0, 1, -1, -1] (by decide) (by decide) (by simp; linarith)
  have r6 := lowPart_two_mem hac he ![0, -1, 1, -1] (by decide) (by decide) (by simp; linarith)
  have r9 := lowPart_two_mem hac he ![-1, 1, 0, -1] (by decide) (by decide) (by simp; linarith)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at r0 r1 r2 r3 r5 r6 r9
  subst h3; subst h2
  refine seven_le r0 r1 r2 r3 r5 r6 r9 (nodup7 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_) <;> (intro h; linarith)

/-- At least seven elements of the threefold sumset of `{a, c, c + e, c + 2e}` lie below
`e - c`. -/
private theorem card_lowPart_two (hac : a < c) (he : 0 < e) (ha : 0 < a) :
    7 ≤ (lowPart a c e 2).card := by
  by_cases h1 : c = e + a
  · by_cases h2 : e = 2 * a
    · exact card_lowPart_two_e1' hac he ha h1 h2
    · exact card_lowPart_two_e1 hac he ha h1 h2
  · by_cases h3 : c = 2 * e + a
    · by_cases h2 : e = 2 * a
      · exact card_lowPart_two_e2' hac he ha h3 h2
      · exact card_lowPart_two_e2 hac he ha h3 h2
    · exact card_lowPart_two_gen hac he ha h1 h3

end

/-! ### The induction step for the low part -/

section

variable {a c e : ℤ}

private theorem shift_lowPart (hac : a < c) (he : 0 < e) (n : ℕ) {x : ℤ}
    (hx : x ∈ lowPart a c e n) :
    x - apF c e (n + 1) ∈ restrictedSignedSumset (n + 2) (apT a c e (n + 2)) ∧
      x - apF c e (n + 1) < apF c e (n + 1) - apS c e (n + 1) - 2 * e := by
  obtain ⟨hmem, hlt⟩ := Finset.mem_filter.mp hx
  refine ⟨?_, ?_⟩
  · have := (shift_mem_rss (apF_notMem_apT hac he (n + 1)) hmem).2
    rwa [← apT_succ] at this
  · rw [apS_succ, apF_succ]; linarith

private theorem w1_mem (he : 0 < e) (n : ℕ) :
    2 * apF c e n - apS c e (n + 2) ∈ restrictedSignedSumset (n + 2) (apT a c e (n + 2)) := by
  have hmem : apF c e n ∈ apP c e (n + 2) := mem_apP.mpr ⟨n, by omega, rfl⟩
  have := mem_rss_of_support (A := apT a c e (n + 2)) (B := apP c e (n + 2))
    (N := (apP c e (n + 2)).erase (apF c e n)) (Finset.subset_insert _ _) (card_apP he _)
    (Finset.erase_subset _ _)
  simp only [Finset.sum_erase_eq_sub hmem, sum_apP he] at this
  convert this using 1; ring

private theorem w2_mem (hac : a < c) (he : 0 < e) (n : ℕ) {t s : ℕ} (ht : t < n + 2)
    (hs : s < n + 2) (hts : t ≠ s) :
    -a - apS c e (n + 2) + apF c e t + 2 * apF c e s ∈
      restrictedSignedSumset (n + 2) (apT a c e (n + 2)) := by
  have htP : apF c e t ∈ apP c e (n + 2) := mem_apP.mpr ⟨t, ht, rfl⟩
  have hsP : apF c e s ∈ (apP c e (n + 2)).erase (apF c e t) :=
    Finset.mem_erase.mpr ⟨fun h => hts ((apF_strictMono he).injective h).symm,
      mem_apP.mpr ⟨s, hs, rfl⟩⟩
  have haE : a ∉ (apP c e (n + 2)).erase (apF c e t) := fun h =>
    a_notMem_apP hac he _ (Finset.mem_of_mem_erase h)
  have haE2 : a ∉ ((apP c e (n + 2)).erase (apF c e t)).erase (apF c e s) := fun h =>
    haE (Finset.mem_of_mem_erase h)
  have hB : (insert a ((apP c e (n + 2)).erase (apF c e t))).card = n + 2 := by
    rw [Finset.card_insert_of_notMem haE, Finset.card_erase_of_mem htP, card_apP he]; omega
  have := mem_rss_of_support (A := apT a c e (n + 2))
    (Finset.insert_subset_insert _ (Finset.erase_subset _ _)) hB
    (N := insert a (((apP c e (n + 2)).erase (apF c e t)).erase (apF c e s)))
    (Finset.insert_subset_insert _ (Finset.erase_subset _ _))
  simp only [Finset.sum_insert haE, Finset.sum_insert haE2, Finset.sum_erase_eq_sub hsP,
    Finset.sum_erase_eq_sub htP, sum_apP he] at this
  convert this using 1; ring

private theorem new2_mem (hac : a < c) (he : 0 < e) (n : ℕ) :
    a - apS c e (n + 1) ∈ restrictedSignedSumset (n + 2) (apT a c e (n + 2)) := by
  have hsub : apT a c e (n + 1) ⊆ apT a c e (n + 2) := by
    rw [apT_succ c e (n + 1)]; exact Finset.subset_insert _ _
  have := mem_rss_of_support (A := apT a c e (n + 2)) (B := apT a c e (n + 1))
    (N := apP c e (n + 1)) hsub (card_apT hac he _) (Finset.subset_insert _ _)
  have hsum : ∑ y ∈ apT a c e (n + 1), y = a + apS c e (n + 1) := by
    rw [apT, Finset.sum_insert (a_notMem_apP hac he _), sum_apP he]
  rw [hsum, sum_apP he] at this
  convert this using 1; ring

/-- When `c - a ≥ (2n+1) e`, the element `a - apS (n+1)` is not in the shifted copy
`h^∧_± apT (n+1) - apF (n+1)`. -/
private theorem new2_notMem_shift (ha : 0 ≤ a) (hac : a < c) (he : 0 < e) {n : ℕ}
    (hn : 1 ≤ n) (hreg : (2 * (n : ℤ) + 1) * e ≤ c - a) {x : ℤ}
    (hx : x ∈ restrictedSignedSumset (n + 1) (apT a c e (n + 1))) :
    x - apF c e (n + 1) ≠ a - apS c e (n + 1) := by
  intro hEq
  obtain ⟨B, hBA, hB, N, hNB, rfl⟩ := support_of_mem_rss hx
  have key : ∑ y ∈ B, y - 2 * ∑ y ∈ N, y + apS c e (n + 1) = a + apF c e (n + 1) := by
    linarith
  have hF1 : apF c e (n + 1) = c + (n : ℤ) * e + e := by simp only [apF]; push_cast; ring
  have hFn : apF c e n = c + (n : ℤ) * e := rfl
  have hne : e ≤ (n : ℤ) * e := by
    have : (1 : ℤ) ≤ n := by exact_mod_cast hn
    nlinarith
  by_cases haB : a ∈ B
  · have hB'P : B.erase a ⊆ apP c e (n + 1) := by
      intro y hy
      rcases Finset.mem_insert.mp (hBA (Finset.mem_of_mem_erase hy)) with h | h
      · exact absurd h (Finset.ne_of_mem_erase hy)
      · exact h
    have hB'card : (B.erase a).card = n := by rw [Finset.card_erase_of_mem haB, hB]; rfl
    have hsumB : ∑ y ∈ B, y = a + ∑ y ∈ B.erase a, y := (Finset.add_sum_erase B _ haB).symm
    have hsd : (apP c e (n + 1) \ B.erase a).card = 1 := by
      rw [Finset.card_sdiff_of_subset hB'P, card_apP he, hB'card]; omega
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hsd
    have hwP : w ∈ apP c e (n + 1) :=
      (Finset.mem_sdiff.mp (hw ▸ Finset.mem_singleton_self w)).1
    have hsumB' : ∑ y ∈ B.erase a, y + w = apS c e (n + 1) := by
      have h1 := Finset.sum_sdiff hB'P (f := fun y => y)
      rw [hw, Finset.sum_singleton, sum_apP he] at h1; linarith
    have hwle : w ≤ apF c e n := le_of_mem_apP he hwP
    have hwge : c ≤ w := ge_of_mem_apP he hwP
    have hN'B' : N.erase a ⊆ B.erase a := fun y hy =>
      Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase hy, hNB (Finset.mem_of_mem_erase hy)⟩
    obtain ⟨t, ht0, hta, hsumN⟩ : ∃ t : ℤ, 0 ≤ t ∧ t ≤ a ∧
        ∑ y ∈ N, y = t + ∑ y ∈ N.erase a, y := by
      by_cases haN : a ∈ N
      · exact ⟨a, ha, le_rfl, (Finset.add_sum_erase N _ haN).symm⟩
      · exact ⟨0, le_rfl, ha, by rw [zero_add, Finset.erase_eq_of_notMem haN]⟩
    have hsumD : ∑ y ∈ (B.erase a) \ (N.erase a), y + ∑ y ∈ N.erase a, y =
        ∑ y ∈ B.erase a, y := Finset.sum_sdiff hN'B'
    by_cases hD : ((B.erase a) \ (N.erase a)).Nonempty
    · have hDge : c ≤ ∑ y ∈ (B.erase a) \ (N.erase a), y :=
        sum_ge_of_nonempty_subset_apP ha hac he (Finset.sdiff_subset.trans hB'P) hD
      have hcontra : 2 * (c - a) ≤ (n : ℤ) * e + e := by linarith
      nlinarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hD, Finset.sum_empty] at hsumD
      linarith
  · have hBP : B ⊆ apP c e (n + 1) := fun y hy =>
      (Finset.mem_insert.mp (hBA hy)).resolve_left fun h => haB (h ▸ hy)
    have hBeq : B = apP c e (n + 1) :=
      Finset.eq_of_subset_of_card_le hBP (by rw [hB, card_apP he])
    subst hBeq
    rw [sum_apP he] at key
    have hsumD : ∑ y ∈ apP c e (n + 1) \ N, y + ∑ y ∈ N, y = apS c e (n + 1) := by
      rw [Finset.sum_sdiff hNB, sum_apP he]
    by_cases hD : (apP c e (n + 1) \ N).Nonempty
    · have hDge : c ≤ ∑ y ∈ apP c e (n + 1) \ N, y :=
        sum_ge_of_nonempty_subset_apP ha hac he Finset.sdiff_subset hD
      nlinarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hD, Finset.sum_empty] at hsumD
      have : 0 < apF c e (n + 1) := by linarith
      linarith

/-- The low part grows by at least two from one step to the next. -/
private theorem card_lowPart_succ (ha : 0 ≤ a) (hac : a < c) (he : 0 < e) {n : ℕ} (hn : 2 ≤ n) :
    (lowPart a c e n).card + 2 ≤ (lowPart a c e (n + 1)).card := by
  set I := (lowPart a c e n).image (fun x => x - apF c e (n + 1)) with hI
  have hIcard : I.card = (lowPart a c e n).card :=
    Finset.card_image_of_injective _ (sub_left_injective)
  have hIlt : ∀ y ∈ I, y < apF c e (n + 1) - apS c e (n + 1) - 2 * e := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    exact (shift_lowPart hac he n hx).2
  have hIsub : I ⊆ lowPart a c e (n + 1) := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨hm, hl⟩ := shift_lowPart hac he n hx
    exact Finset.mem_filter.mpr ⟨hm, by linarith⟩
  -- the left end of the last window
  have hW1 : 2 * apF c e n - apS c e (n + 2) = apF c e (n + 1) - apS c e (n + 1) - 2 * e := by
    rw [apS_succ c e (n + 1), apF_succ c e n]; ring
  have hu : 2 * apF c e n - apS c e (n + 2) ∈ lowPart a c e (n + 1) :=
    Finset.mem_filter.mpr ⟨w1_mem he n, by linarith⟩
  have huI : 2 * apF c e n - apS c e (n + 2) ∉ I := fun h => by
    have := hIlt _ h; linarith
  obtain ⟨v, hv, hvu, hvI⟩ : ∃ v, v ∈ lowPart a c e (n + 1) ∧
      v ≠ 2 * apF c e n - apS c e (n + 2) ∧ v ∉ I := by
    set q := (c - a) / e with hq
    set r := (c - a) % e with hr
    have hdiv : r + e * q = c - a := Int.emod_add_mul_ediv (c - a) e
    have hr0 : 0 ≤ r := Int.emod_nonneg _ he.ne'
    have hre : r < e := Int.emod_lt_of_pos _ he
    have hq0 : 0 ≤ q := Int.ediv_nonneg (by linarith) he.le
    by_cases hreg : q ≤ 2 * n
    · -- two elements in the last window
      obtain ⟨J, hJ⟩ : ∃ J : ℕ, (J : ℤ) = 2 * n + 1 - q := ⟨(2 * n + 1 - q).toNat,
        Int.toNat_of_nonneg (by linarith)⟩
      have hJ1 : 1 ≤ J := by omega
      have hJn : J ≤ 2 * n + 1 := by omega
      obtain ⟨t, s, ht, hs, hts, htsJ⟩ : ∃ t s : ℕ, t < n + 2 ∧ s < n + 2 ∧ t ≠ s ∧
          t + 2 * s = J := by
        rcases Nat.even_or_odd J with ⟨k, hk⟩ | ⟨k, hk⟩
        · exact ⟨0, k, by omega, by omega, by omega, by omega⟩
        · by_cases hk1 : k = 1
          · exact ⟨3, 0, by omega, by omega, by omega, by omega⟩
          · exact ⟨1, k, by omega, by omega, by omega, by omega⟩
      have hvt : apF c e t + 2 * apF c e s = 3 * c + (2 * n + 1 - q) * e := by
        have : ((t : ℤ) + 2 * s) = J := by exact_mod_cast htsJ
        simp only [apF]; rw [← hJ, ← this]; ring
      have hval : -a - apS c e (n + 2) + apF c e t + 2 * apF c e s -
          (2 * apF c e n - apS c e (n + 2)) = r + e := by
        have hFn : apF c e n = c + (n : ℤ) * e := rfl
        rw [hFn]; linear_combination hvt - hdiv
      refine ⟨-a - apS c e (n + 2) + apF c e t + 2 * apF c e s,
        Finset.mem_filter.mpr ⟨w2_mem hac he n ht hs hts, by linarith⟩, by
          intro h; linarith, fun h => by have := hIlt _ h; linarith⟩
    · -- one element in the window and one below it
      have hreg' : (2 * (n : ℤ) + 1) * e ≤ c - a := by
        have : 2 * (n : ℤ) + 1 ≤ q := by omega
        nlinarith
      have hlow : a - apS c e (n + 1) < 2 * apF c e n - apS c e (n + 2) := by
        rw [hW1, apF_succ]
        have hFn : apF c e n = c + (n : ℤ) * e := rfl
        have : (0 : ℤ) ≤ n * e := by positivity
        rw [hFn]; nlinarith
      refine ⟨a - apS c e (n + 1), Finset.mem_filter.mpr ⟨new2_mem hac he n, by linarith⟩,
        hlow.ne, fun h => ?_⟩
      obtain ⟨x, hx, hxv⟩ := Finset.mem_image.mp h
      exact new2_notMem_shift ha hac he (by omega) hreg' (Finset.mem_filter.mp hx).1 hxv
  have hsub : insert v (insert (2 * apF c e n - apS c e (n + 2)) I) ⊆ lowPart a c e (n + 1) :=
    Finset.insert_subset hv (Finset.insert_subset hu hIsub)
  have hc := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, not_or]; exact ⟨hvu, hvI⟩),
    Finset.card_insert_of_notMem huI, hIcard] at hc
  omega

private theorem card_lowPart (ha : 0 < a) (hac : a < c) (he : 0 < e) {n : ℕ} (hn : 2 ≤ n) :
    2 * n + 3 ≤ (lowPart a c e n).card := by
  induction n, hn using Nat.le_induction with
  | base => exact card_lowPart_two hac he ha
  | succ n hn ih => have := card_lowPart_succ ha.le hac he hn; omega

/-- The sumset of `apT (n+1)` contains the copy shifted by `apF n` and the low part. -/
private theorem card_rss_apT_succ (ha : 0 ≤ a) (hac : a < c) (he : 0 < e) {n : ℕ} :
    (restrictedSignedSumset n (apT a c e n)).card + (lowPart a c e n).card ≤
      (restrictedSignedSumset (n + 1) (apT a c e (n + 1))).card := by
  set C := (restrictedSignedSumset n (apT a c e n)).image (fun x => x + apF c e n)
  have hCcard : C.card = (restrictedSignedSumset n (apT a c e n)).card :=
    Finset.card_image_of_injective _ (add_left_injective _)
  have hCsub : C ⊆ restrictedSignedSumset (n + 1) (apT a c e (n + 1)) := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    have := (shift_mem_rss (apF_notMem_apT hac he n) hx).1
    rwa [← apT_succ] at this
  have hdisj : Disjoint C (lowPart a c e n) := by
    rw [Finset.disjoint_left]
    intro y hy hyl
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    have h1 := ge_neg_apS_of_mem ha hac he hx
    have h2 := (Finset.mem_filter.mp hyl).2
    linarith
  have hsub : C ∪ lowPart a c e n ⊆ restrictedSignedSumset (n + 1) (apT a c e (n + 1)) :=
    Finset.union_subset hCsub (Finset.filter_subset _ _)
  have hc := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, hCcard] at hc
  exact hc

/-- The five-element case from Theorem 10. -/
private theorem card_rss_apT_four (ha : 0 < a) (hac : a < c) (he : 0 < e) :
    25 ≤ (restrictedSignedSumset 4 (apT a c e 4)).card ∧
      ((restrictedSignedSumset 4 (apT a c e 4)).card = 25 → c = 3 * a ∧ e = 2 * a) := by
  have hpos : ∀ x ∈ apT a c e 4, 0 < x := fun x hx => by
    rcases Finset.mem_insert.mp hx with rfl | h
    · exact ha
    · have := ge_of_mem_apP he h; linarith
  obtain ⟨hge, hiff⟩ := card_restrictedSignedSumset_four_five_ge (apT a c e 4)
    (card_apT hac he 4) hpos
  refine ⟨by exact_mod_cast hge, fun h25 => ?_⟩
  obtain ⟨m, hm, hmin, hA⟩ := hiff.mp (by exact_mod_cast h25)
  have hma : m = a := by
    have h1 := hmin a (Finset.mem_insert_self _ _)
    rcases Finset.mem_insert.mp hm with h | h
    · exact h
    · have := ge_of_mem_apP he h; linarith
  subst hma
  have memA : ∀ j < 4, ∃ i : ℕ, i < 5 ∧ apF c e j = m * (2 * i + 1) := by
    intro j hj
    have hj' : apF c e j ∈ apT m c e 4 :=
      Finset.mem_insert_of_mem (mem_apP.mpr ⟨j, hj, rfl⟩)
    rw [hA] at hj'
    obtain ⟨y, hy, hyv⟩ := Finset.mem_image.mp hj'
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
    exact ⟨i, Finset.mem_range.mp hi, hyv.symm⟩
  obtain ⟨i0, hi0, h0⟩ := memA 0 (by norm_num)
  obtain ⟨i1, hi1, h1⟩ := memA 1 (by norm_num)
  obtain ⟨i3, hi3, h3⟩ := memA 3 (by norm_num)
  simp only [apF, Nat.cast_zero, zero_mul, add_zero, Nat.cast_one, one_mul,
    Nat.cast_ofNat] at h0 h1 h3
  have hi0' : 1 ≤ i0 := by
    by_contra hc
    have : i0 = 0 := by omega
    subst this; simp at h0; linarith
  have hi10 : i0 + 1 ≤ i1 := by
    by_contra hc
    have : (i1 : ℤ) ≤ i0 := by exact_mod_cast (show i1 ≤ i0 by omega)
    nlinarith
  have hc3 : 3 * m ≤ c := by
    have : (1 : ℤ) ≤ i0 := by exact_mod_cast hi0'
    nlinarith
  have he2 : 2 * m ≤ e := by
    have : (i0 : ℤ) + 1 ≤ i1 := by exact_mod_cast hi10
    nlinarith
  have h9 : c + 3 * e ≤ 9 * m := by
    have : (i3 : ℤ) ≤ 4 := by exact_mod_cast (show i3 ≤ 4 by omega)
    nlinarith
  constructor <;> linarith

/-- **Restricted signed sumsets of a point followed by an arithmetic progression.** -/
private theorem card_rss_apT_ge (ha : 0 < a) (hac : a < c) (he : 0 < e) {n : ℕ} (hn : 4 ≤ n) :
    (n + 1) ^ 2 ≤ (restrictedSignedSumset n (apT a c e n)).card ∧
      ((restrictedSignedSumset n (apT a c e n)).card = (n + 1) ^ 2 →
        c = 3 * a ∧ e = 2 * a) := by
  induction n, hn using Nat.le_induction with
  | base => simpa using card_rss_apT_four ha hac he
  | succ n hn ih =>
    have hstep := card_rss_apT_succ ha.le hac he (n := n)
    have hlow := card_lowPart ha hac he (show 2 ≤ n by omega)
    obtain ⟨ih1, ih2⟩ := ih
    refine ⟨by nlinarith, fun heq => ih2 ?_⟩
    have : (restrictedSignedSumset n (apT a c e n)).card ≤ (n + 1) ^ 2 := by nlinarith
    omega

/-! ### A zero followed by a progression

For positive `c` and `e` with `c ≠ e`, the two-fold sumset has at least eight elements.
The low part starts at six or more, so the strict surplus over `n(n+1)+1` persists. -/

private theorem six_le {S : Finset ℤ} {x₀ x₁ x₂ x₃ x₄ x₅ : ℤ} (h₀ : x₀ ∈ S)
    (h₁ : x₁ ∈ S) (h₂ : x₂ ∈ S)
    (h₃ : x₃ ∈ S) (h₄ : x₄ ∈ S)
    (h₅ : x₅ ∈ S) (hd : [x₀, x₁, x₂, x₃, x₄, x₅].Nodup) :
    6 ≤ S.card := by
  refine card_ge_of_list hd fun x hx => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

private theorem card_lowPart_zero_two (hc : 0 < c) (he : 0 < e) (hne : c ≠ e) :
    6 ≤ (lowPart 0 c e 2).card := by
  have r0 := lowPart_two_mem hc he ![0, -1, -1, -1] (by decide) (by decide) (by simp; omega)
  have r1 := lowPart_two_mem hc he ![1, 0, -1, -1] (by decide) (by decide) (by simp; omega)
  have r2 := lowPart_two_mem hc he ![1, -1, 0, -1] (by decide) (by decide) (by simp; omega)
  have r3 := lowPart_two_mem hc he ![1, -1, -1, 0] (by decide) (by decide) (by simp; omega)
  have r4 := lowPart_two_mem hc he ![0, 1, -1, -1] (by decide) (by decide) (by simp; omega)
  have r5 := lowPart_two_mem hc he ![0, -1, 1, -1] (by decide) (by decide) (by simp; omega)
  -- The fourth and fifth witnesses coincide exactly when `c = 2e`.
  by_cases h : c = 2 * e
  · have r := lowPart_two_mem hc he ![1, 1, 0, -1] (by decide) (by decide) (by simp; omega)
    refine six_le r0 r1 r2 r3 r r5 ?_
    simp [List.nodup_cons]; omega
  · refine six_le r0 r1 r2 r3 r4 r5 ?_
    simp [List.nodup_cons]; omega

private theorem card_rss_zero_two (hc : 0 < c) (he : 0 < e) (hne : c ≠ e) :
    8 ≤ (restrictedSignedSumset 2 (apT 0 c e 2)).card := by
  have hmono : StrictMono ![0, c, c + e] := by
    refine Fin.strictMono_iff_lt_succ.mpr fun i => ?_
    fin_cases i <;> simp <;> omega
  have hset : orderedFinset ![0, c, c + e] = apT 0 c e 2 := by
    ext x
    rw [apT, apP_succ, apP_succ]
    simp [orderedFinset, Fin.exists_fin_succ, apP, apF]
    grind
  have mem (u : Fin 3 → ℤ) (hu : ∀ i, u i = -1 ∨ u i = 0 ∨ u i = 1)
      (hcount : ∑ i, |u i| = 2) : u 1 * c + u 2 * (c + e) ∈
        restrictedSignedSumset 2 (apT 0 c e 2) := by
    rw [← hset]
    simpa [Fin.sum_univ_three] using
      mem_restrictedSignedSumset_of_fin_coefficients hmono.injective u hu hcount
  have r0 := mem ![1, 1, 0] (by decide) (by decide)
  have r1 := mem ![1, 0, 1] (by decide) (by decide)
  have r2 := mem ![0, -1, 1] (by decide) (by decide)
  have r3 := mem ![0, 1, 1] (by decide) (by decide)
  simp at r0 r1 r2 r3
  refine card_restrictedSignedSumset_ge_twice_length (xs := [c, c + e, e, c + (c + e)]) ?_ ?_ ?_
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true, not_false_eq_true]
    omega
  · intro x hx; simp at hx; omega
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption

private theorem card_rss_zero_strict (hc : 0 < c) (he : 0 < e) (hne : c ≠ e)
    {n : ℕ} (hn : 2 ≤ n) :
    n * (n + 1) + 1 < (restrictedSignedSumset n (apT 0 c e n)).card := by
  have low (m : ℕ) (hm : 2 ≤ m) : 2 * m + 2 ≤ (lowPart 0 c e m).card := by
    induction m, hm using Nat.le_induction with
    | base => exact card_lowPart_zero_two hc he hne
    | succ m hm ih => have := card_lowPart_succ le_rfl hc he hm; omega
  induction n, hn using Nat.le_induction with
  | base => exact card_rss_zero_two hc he hne
  | succ n hn ih =>
    have := card_rss_apT_succ le_rfl hc he (n := n)
    nlinarith [low n hn]

end

section

variable {k : ℕ} {a : Fin k → ℤ}

/-! ### Supports and memberships -/

private theorem support_of_mem_rs {h : ℕ} {A : Finset ℤ} {x : ℤ}
    (hx : x ∈ restrictedSumset h A) : ∃ B ⊆ A, B.card = h ∧ ∑ y ∈ B, y = x := by
  unfold restrictedSumset at hx
  obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hx
  exact ⟨B, (Finset.mem_powersetCard.mp hB).1, (Finset.mem_powersetCard.mp hB).2, rfl⟩

private theorem rs_subset_rss {h : ℕ} {A : Finset ℤ} :
    restrictedSumset h A ⊆ restrictedSignedSumset h A := by
  intro x hx
  obtain ⟨B, hBA, hB, rfl⟩ := support_of_mem_rs hx
  have := mem_rss_of_support hBA hB (Finset.empty_subset B)
  simpa using this

private theorem neg_mem_rs_of_mem_rs_neg {h : ℕ} {S : Finset ℤ} {z : ℤ}
    (hz : z ∈ restrictedSumset h (S.image (-·))) : -z ∈ restrictedSumset h S := by
  obtain ⟨B, hBS, hB, rfl⟩ := support_of_mem_rs hz
  have hsub : B.image (-·) ⊆ S := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp (hBS hx)
    simpa using hs
  unfold restrictedSumset
  refine Finset.mem_image.mpr ⟨B.image (-·), Finset.mem_powersetCard.mpr ⟨hsub, ?_⟩, ?_⟩
  · rw [Finset.card_image_of_injective _ neg_injective, hB]
  · rw [Finset.sum_image (fun x _ y _ hxy => neg_injective hxy), Finset.sum_neg_distrib]

private theorem mem_orderedFinset' {y : ℤ} : y ∈ orderedFinset a ↔ ∃ i, a i = y := by
  simp [orderedFinset]

private theorem mem_initialSegment' {n : ℕ} {y : ℤ} :
    y ∈ initialSegment a n ↔ ∃ i : Fin k, (i : ℕ) < n ∧ a i = y := by
  simp [initialSegment]

private theorem mem_tailFinset' {y : ℤ} :
    y ∈ tailFinset a ↔ ∃ i : Fin k, 0 < (i : ℕ) ∧ a i = y := by
  simp [tailFinset]

private theorem orderedFinset_castLE' {m : ℕ} (hm : m ≤ k) :
    orderedFinset (fun i : Fin m => a (i.castLE hm)) = initialSegment a m := by
  ext x
  simp only [orderedFinset, initialSegment, mem_image, mem_filter, mem_univ, true_and]
  exact ⟨fun ⟨i, hi⟩ => ⟨i.castLE hm, i.isLt, hi⟩,
    fun ⟨i, hi, hix⟩ => ⟨⟨i, hi⟩, hix⟩⟩

private theorem card_initialSegment' (ha : StrictMono a) {m : ℕ} (hm : m ≤ k) :
    (initialSegment a m).card = m := by
  have hinj : Function.Injective fun i : Fin m => a (Fin.castLE hm i) :=
    (ha.comp (Fin.strictMono_castLE hm)).injective
  rw [← orderedFinset_castLE' hm, orderedFinset, Finset.card_image_of_injective _ hinj,
    Finset.card_univ, Fintype.card_fin]

private theorem card_tailFinset' (ha : StrictMono a) (hk : 0 < k) :
    (tailFinset a).card = k - 1 := by
  have hfilt : (Finset.univ.filter fun i : Fin k => 0 < (i : ℕ)) =
      Finset.univ.erase ⟨0, hk⟩ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq,
      and_true]
    constructor
    · intro h hi; rw [hi] at h; exact lt_irrefl _ h
    · intro h; exact Nat.pos_of_ne_zero fun h0 => h (Fin.ext h0)
  rw [tailFinset, Finset.card_image_of_injective _ ha.injective, hfilt,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]

private theorem tail_subset (k : ℕ) (a : Fin k → ℤ) : tailFinset a ⊆ orderedFinset a := by
  intro y hy
  obtain ⟨i, -, rfl⟩ := mem_tailFinset'.mp hy
  exact mem_orderedFinset'.mpr ⟨i, rfl⟩

private theorem initial_subset (k : ℕ) (a : Fin k → ℤ) (n : ℕ) :
    initialSegment a n ⊆ orderedFinset a := by
  intro y hy
  obtain ⟨i, -, rfl⟩ := mem_initialSegment'.mp hy
  exact mem_orderedFinset'.mpr ⟨i, rfl⟩

/-! ### The two extreme-element lemmas -/

variable {h : ℕ}

/-- Every element of `h^∧_± A_{h+1}` is its maximum `∑ A_{h+1} - a₀` or at most
`∑ A_{h+1} - a₁`. -/
private theorem rss_initial_cases (ha : StrictMono a) (hpos : ∀ i, 0 ≤ a i) (hk : h + 1 ≤ k)
    (h1 : 1 ≤ h) {z : ℤ} (hz : z ∈ restrictedSignedSumset h (initialSegment a (h + 1))) :
    z = ∑ y ∈ initialSegment a (h + 1), y - a ⟨0, by omega⟩ ∨
      z ≤ ∑ y ∈ initialSegment a (h + 1), y - a ⟨1, by omega⟩ := by
  set I := initialSegment a (h + 1) with hI
  obtain ⟨B, hBI, hB, N, hNB, rfl⟩ := support_of_mem_rss hz
  have hIcard : I.card = h + 1 := card_initialSegment' ha hk
  have hsd : (I \ B).card = 1 := by
    rw [Finset.card_sdiff_of_subset hBI, hIcard, hB]; simp
  obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hsd
  have hwmem : w ∈ I \ B := by rw [hw]; exact Finset.mem_singleton_self w
  have hwI : w ∈ I := (Finset.mem_sdiff.mp hwmem).1
  have hwB : w ∉ B := (Finset.mem_sdiff.mp hwmem).2
  have hsumB : ∑ y ∈ B, y + w = ∑ y ∈ I, y := by
    have h1 := Finset.sum_sdiff hBI (f := fun y => y)
    rw [hw, Finset.sum_singleton] at h1; linarith
  have hpos' : ∀ y ∈ I, 0 ≤ y := fun y hy => by
    obtain ⟨i, -, rfl⟩ := mem_initialSegment'.mp hy; exact hpos i
  have hge1 : ∀ y ∈ I, y ≠ a ⟨0, by omega⟩ → a ⟨1, by omega⟩ ≤ y := by
    intro y hy hy0
    obtain ⟨i, -, rfl⟩ := mem_initialSegment'.mp hy
    have : (i : ℕ) ≠ 0 := fun h0 => hy0 (congrArg a (Fin.ext h0))
    exact ha.monotone (show (⟨1, by omega⟩ : Fin k) ≤ i from by
      change 1 ≤ (i : ℕ); omega)
  have hN0 : 0 ≤ ∑ y ∈ N, y := Finset.sum_nonneg fun y hy => hpos' y (hBI (hNB hy))
  have ha01 : 0 < a ⟨0, by omega⟩ + a ⟨1, by omega⟩ := by
    have := hpos ⟨0, by omega⟩
    have := ha (show (⟨0, by omega⟩ : Fin k) < ⟨1, by omega⟩ from Nat.zero_lt_one)
    linarith
  by_cases hw0 : w = a ⟨0, by omega⟩
  · by_cases hN : N = ∅
    · left; subst hN; simp; linarith
    · right
      obtain ⟨y, hy⟩ := Finset.nonempty_iff_ne_empty.mpr hN
      have hyne : y ≠ a ⟨0, by omega⟩ := by
        intro h; rw [h, ← hw0] at hy; exact hwB (hNB hy)
      have hy1 := hge1 y (hBI (hNB hy)) hyne
      have hyN : y ≤ ∑ y ∈ N, y :=
        Finset.single_le_sum (fun x hx => hpos' x (hBI (hNB hx))) hy
      linarith
  · right
    have := hge1 w hwI hw0
    linarith

/-- Every element of `h^∧ A'` is its minimum `∑ A_{h+1} - a₀` or at least that plus
`a_{h+1} - a_h`. -/
private theorem rs_tail_cases (ha : StrictMono a) (hk : h + 2 ≤ k) {z : ℤ}
    (hz : z ∈ restrictedSumset h (tailFinset a)) :
    z = ∑ y ∈ initialSegment a (h + 1), y - a ⟨0, by omega⟩ ∨
      ∑ y ∈ initialSegment a (h + 1), y - a ⟨0, by omega⟩ +
        (a ⟨h + 1, by omega⟩ - a ⟨h, by omega⟩) ≤ z := by
  set I := initialSegment a (h + 1) with hI
  obtain ⟨B, hBT, hB, rfl⟩ := support_of_mem_rs hz
  have h0I : a ⟨0, by omega⟩ ∈ I :=
    mem_initialSegment'.mpr ⟨⟨0, by omega⟩, by change 0 < h + 1; omega, rfl⟩
  set B0 := I.erase (a ⟨0, by omega⟩) with hB0
  have hB0card : B0.card = h := by
    rw [Finset.card_erase_of_mem h0I, card_initialSegment' ha (by omega)]; omega
  have hsumB0 : ∑ y ∈ B0, y = ∑ y ∈ I, y - a ⟨0, by omega⟩ := Finset.sum_erase_eq_sub h0I
  by_cases hBB : B = B0
  · left; rw [hBB, hsumB0]
  · right
    have hle : ∀ y ∈ B0, y ≤ a ⟨h, by omega⟩ := by
      intro y hy
      obtain ⟨i, hi, rfl⟩ := mem_initialSegment'.mp (Finset.mem_of_mem_erase hy)
      exact ha.monotone (show i ≤ (⟨h, by omega⟩ : Fin k) from by
        change (i : ℕ) ≤ h; omega)
    have hge : ∀ y ∈ B \ B0, a ⟨h + 1, by omega⟩ ≤ y := by
      intro y hy
      obtain ⟨hyB, hyB0⟩ := Finset.mem_sdiff.mp hy
      obtain ⟨i, hi0, rfl⟩ := mem_tailFinset'.mp (hBT hyB)
      by_contra hlt
      have hih : (i : ℕ) ≤ h := by
        by_contra hc
        exact hlt (ha.monotone (show (⟨h + 1, by omega⟩ : Fin k) ≤ i from by
          change h + 1 ≤ (i : ℕ); omega))
      apply hyB0
      refine Finset.mem_erase.mpr ⟨fun he => ?_, mem_initialSegment'.mpr ⟨i, by omega, rfl⟩⟩
      have := congrArg Fin.val (ha.injective he)
      simp only at this; omega
    have hcard : (B \ B0).card = (B0 \ B).card := by
      have h1 := Finset.card_sdiff_add_card_inter B B0
      have h2 := Finset.card_sdiff_add_card_inter B0 B
      rw [Finset.inter_comm] at h2
      omega
    have hne : (B \ B0).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have hsub : B ⊆ B0 := Finset.sdiff_eq_empty_iff_subset.mp hemp
      exact hBB (Finset.eq_of_subset_of_card_le hsub (by rw [hB, hB0card]))
    have hr : 1 ≤ (B \ B0).card := Finset.card_pos.mpr hne
    have hs1 : (B \ B0).card • a ⟨h + 1, by omega⟩ ≤ ∑ y ∈ B \ B0, y :=
      Finset.card_nsmul_le_sum _ _ _ hge
    have hs2 : ∑ y ∈ B0 \ B, y ≤ (B0 \ B).card • a ⟨h, by omega⟩ :=
      Finset.sum_le_card_nsmul _ _ _ fun y hy => hle y (Finset.mem_sdiff.mp hy).1
    have hsplitB : ∑ y ∈ B, y = ∑ y ∈ B \ B0, y + ∑ y ∈ B ∩ B0, y := by
      rw [← Finset.sum_union (Finset.disjoint_sdiff_inter B B0), Finset.sdiff_union_inter]
    have hsplitB0 : ∑ y ∈ B0, y = ∑ y ∈ B0 \ B, y + ∑ y ∈ B ∩ B0, y := by
      rw [Finset.inter_comm, ← Finset.sum_union (Finset.disjoint_sdiff_inter B0 B),
        Finset.sdiff_union_inter]
    rw [nsmul_eq_mul] at hs1 hs2
    rw [hcard] at hs1
    have hgap : a ⟨h, by omega⟩ < a ⟨h + 1, by omega⟩ := ha (show (⟨h, by omega⟩ : Fin k) <
      ⟨h + 1, by omega⟩ from by change h < h + 1; omega)
    have hr' : (1 : ℤ) ≤ ((B0 \ B).card : ℤ) := by rw [← hcard]; exact_mod_cast hr
    nlinarith

/-- The sets `-h^∧ A'`, `h^∧_± A_{h+1}` and `h^∧ A'` lie in `h^∧_± A`. -/
private theorem union_subset_rss (k h : ℕ) (a : Fin k → ℤ) :
    restrictedSumset h ((tailFinset a).image (-·)) ∪
        restrictedSignedSumset h (initialSegment a (h + 1)) ∪
        restrictedSumset h (tailFinset a) ⊆ restrictedSignedSumset h (orderedFinset a) := by
  refine Finset.union_subset (Finset.union_subset ?_ ?_) ?_
  · intro z hz
    have hz' := neg_mem_rs_of_mem_rs_neg hz
    have := signed_neg (rss_mono (tail_subset k a) (rs_subset_rss hz'))
    simpa using this
  · exact rss_mono (initial_subset k a _)
  · exact rs_subset_rss.trans (rss_mono (tail_subset k a))

/-- If the total cardinality equals a lower bound `m` for the initial segment plus
`2h(k-1-h)`, the union fills the signed sumset and the tail attains its lower bound. -/
private theorem union_eq_of_card (ha : StrictMono a) (hpos : ∀ i, 0 ≤ a i) (hh : 1 ≤ h)
    (hk : h + 2 ≤ k) {m : ℤ}
    (heq : ((restrictedSignedSumset h (orderedFinset a)).card : ℤ) =
      m + 2 * (h : ℤ) * (k - 1 - (h : ℤ)))
    (hX : m ≤ ((restrictedSignedSumset h (initialSegment a (h + 1))).card : ℤ)) :
    restrictedSignedSumset h (orderedFinset a) =
        restrictedSumset h ((tailFinset a).image (-·)) ∪
          restrictedSignedSumset h (initialSegment a (h + 1)) ∪
          restrictedSumset h (tailFinset a) ∧
      ((restrictedSumset h (tailFinset a)).card : ℤ) = (h : ℤ) * (k - 1) - (h : ℤ) ^ 2 + 1 := by
  set Z := restrictedSumset h ((tailFinset a).image (-·)) with hZ
  set X := restrictedSignedSumset h (initialSegment a (h + 1)) with hXdef
  set Y := restrictedSumset h (tailFinset a) with hY
  set M0 := ∑ y ∈ initialSegment a (h + 1), y - a ⟨0, by omega⟩ with hM0
  have hU := union_subset_rss k h a
  have hTcard : (tailFinset a).card = k - 1 := card_tailFinset' ha (by omega)
  have hTne : (tailFinset a).Nonempty := by
    rw [← Finset.card_pos, hTcard]; omega
  have hpos' : ∀ y ∈ tailFinset a, 0 < y := fun y hy => by
    obtain ⟨i, hi, rfl⟩ := mem_tailFinset'.mp hy
    exact lt_of_le_of_lt (hpos ⟨0, by omega⟩) (ha hi)
  have hYpos : ∀ z ∈ Y, 0 < z := by
    intro z hz
    obtain ⟨B, hBT, hB, rfl⟩ := support_of_mem_rs hz
    exact Finset.sum_pos (fun y hy => hpos' y (hBT hy))
      (Finset.card_pos.mp (by rw [hB]; omega))
  have h10 : a ⟨0, by omega⟩ < a ⟨1, by omega⟩ := ha (show (⟨0, by omega⟩ : Fin k) <
    ⟨1, by omega⟩ from by change 0 < 1; omega)
  have hgap : a ⟨h, by omega⟩ < a ⟨h + 1, by omega⟩ := ha (show (⟨h, by omega⟩ : Fin k) <
    ⟨h + 1, by omega⟩ from by change h < h + 1; omega)
  have hXle : ∀ z ∈ X, z ≤ M0 := by
    intro z hz
    rcases rss_initial_cases ha hpos (by omega) hh hz with h1 | h1 <;> linarith
  have hYge : ∀ z ∈ Y, M0 ≤ z := by
    intro z hz
    rcases rs_tail_cases ha hk hz with h1 | h1 <;> linarith
  -- the two intersections
  have hZX : (Z ∩ X).card ≤ 1 := by
    refine Finset.card_le_one.mpr fun x hx y hy => ?_
    have key : ∀ z ∈ Z ∩ X, z = -M0 := by
      intro z hz
      obtain ⟨hzZ, hzX⟩ := Finset.mem_inter.mp hz
      have h1 := hYge _ (neg_mem_rs_of_mem_rs_neg hzZ)
      have h2 := hXle _ (signed_neg hzX)
      linarith
    rw [key x hx, key y hy]
  have hZXY : ((Z ∪ X) ∩ Y).card ≤ 1 := by
    refine Finset.card_le_one.mpr fun x hx y hy => ?_
    have key : ∀ z ∈ (Z ∪ X) ∩ Y, z = M0 := by
      intro z hz
      obtain ⟨hzZX, hzY⟩ := Finset.mem_inter.mp hz
      rcases Finset.mem_union.mp hzZX with hzZ | hzX
      · have h1 := hYpos _ (neg_mem_rs_of_mem_rs_neg hzZ)
        have h2 := hYpos _ hzY
        linarith
      · have h1 := hXle _ hzX
        have h2 := hYge _ hzY
        linarith
    rw [key x hx, key y hy]
  have hc1 := Finset.card_union_add_card_inter Z X
  have hc2 := Finset.card_union_add_card_inter (Z ∪ X) Y
  -- Nathanson's lower bound for `h^∧ A'` and `h^∧ (-A')`
  have hYlb := (card_restrictedSumset_ge_and_eq_iff_ap h (tailFinset a) hTne hh
    (by rw [hTcard]; omega)).1
  have hnegcard : ((tailFinset a).image (-·)).card = k - 1 := by
    rw [Finset.card_image_of_injective _ neg_injective, hTcard]
  have hZlb := (card_restrictedSumset_ge_and_eq_iff_ap h ((tailFinset a).image (-·))
    (hTne.image _) hh (by rw [hnegcard]; omega)).1
  rw [hTcard] at hYlb
  rw [hnegcard] at hZlb
  have hUcard := Finset.card_le_card hU
  have hk1 : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
  rw [hk1] at hYlb hZlb
  have hcZXY : ((Z ∪ X ∪ Y).card : ℤ) + 1 ≥ ((Z ∪ X).card : ℤ) + Y.card := by
    have : ((Z ∪ X ∪ Y).card : ℤ) + ((Z ∪ X) ∩ Y).card = ((Z ∪ X).card : ℤ) + Y.card := by
      exact_mod_cast hc2
    have : (((Z ∪ X) ∩ Y).card : ℤ) ≤ 1 := by exact_mod_cast hZXY
    linarith
  have hcZX : ((Z ∪ X).card : ℤ) + 1 ≥ (Z.card : ℤ) + X.card := by
    have : ((Z ∪ X).card : ℤ) + (Z ∩ X).card = (Z.card : ℤ) + X.card := by exact_mod_cast hc1
    have : ((Z ∩ X).card : ℤ) ≤ 1 := by exact_mod_cast hZX
    linarith
  have hUc : ((Z ∪ X ∪ Y).card : ℤ) ≤ (restrictedSignedSumset h (orderedFinset a)).card := by
    exact_mod_cast hUcard
  refine ⟨(Finset.eq_of_subset_of_card_le hU ?_).symm, ?_⟩
  · have : ((restrictedSignedSumset h (orderedFinset a)).card : ℤ) ≤ (Z ∪ X ∪ Y).card := by
      linarith
    exact_mod_cast this
  · linarith

/-- The element `a₀ + a₂ + ⋯ + a_{h-1} + a_{h+1}` forces `a_{h+1} - a_h = a₁ - a₀` when
`h^∧_± A` is the union. -/
private theorem gap_eq_of_union (ha : StrictMono a) (hpos : ∀ i, 0 ≤ a i) (hh : 2 ≤ h)
    (hk : h + 2 ≤ k)
    (hU : restrictedSignedSumset h (orderedFinset a) ⊆
      restrictedSumset h ((tailFinset a).image (-·)) ∪
        restrictedSignedSumset h (initialSegment a (h + 1)) ∪
        restrictedSumset h (tailFinset a)) :
    a ⟨h + 1, by omega⟩ - a ⟨h, by omega⟩ = a ⟨1, by omega⟩ - a ⟨0, by omega⟩ := by
  set I := initialSegment a (h + 1) with hI
  have h1I : a ⟨1, by omega⟩ ∈ I :=
    mem_initialSegment'.mpr ⟨⟨1, by omega⟩, by change 1 < h + 1; omega, rfl⟩
  have hhI : a ⟨h, by omega⟩ ∈ I.erase (a ⟨1, by omega⟩) := by
    refine Finset.mem_erase.mpr ⟨fun he => ?_, mem_initialSegment'.mpr ⟨⟨h, by omega⟩,
      by change h < h + 1; omega, rfl⟩⟩
    have := congrArg Fin.val (ha.injective he)
    simp only at this; omega
  have hh1 : a ⟨h + 1, by omega⟩ ∉ (I.erase (a ⟨1, by omega⟩)).erase (a ⟨h, by omega⟩) := by
    intro hm
    obtain ⟨i, hi, he⟩ := mem_initialSegment'.mp
      (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm))
    have := congrArg Fin.val (ha.injective he)
    simp only at this; omega
  set B := insert (a ⟨h + 1, by omega⟩) ((I.erase (a ⟨1, by omega⟩)).erase (a ⟨h, by omega⟩))
    with hBdef
  have hBcard : B.card = h := by
    rw [hBdef, Finset.card_insert_of_notMem hh1, Finset.card_erase_of_mem hhI,
      Finset.card_erase_of_mem h1I, card_initialSegment' ha (by omega)]
    omega
  have hBsub : B ⊆ orderedFinset a := by
    refine Finset.insert_subset (mem_orderedFinset'.mpr ⟨_, rfl⟩) ?_
    exact (Finset.erase_subset _ _).trans ((Finset.erase_subset _ _).trans (initial_subset k a _))
  have hxmem := mem_rss_of_support hBsub hBcard (Finset.empty_subset B)
  have hsum : ∑ y ∈ B, y = ∑ y ∈ I, y - a ⟨1, by omega⟩ - a ⟨h, by omega⟩ +
      a ⟨h + 1, by omega⟩ := by
    simp only [hBdef, Finset.sum_insert hh1, Finset.sum_erase_eq_sub hhI,
      Finset.sum_erase_eq_sub h1I]
    ring
  simp only [Finset.sum_empty, mul_zero, sub_zero] at hxmem
  have hxpos : 0 ≤ ∑ y ∈ B, y := by
    refine Finset.sum_nonneg fun y hy => ?_
    obtain ⟨i, rfl⟩ := mem_orderedFinset'.mp (hBsub hy)
    exact hpos i
  have h10 : a ⟨0, by omega⟩ < a ⟨1, by omega⟩ := ha (show (⟨0, by omega⟩ : Fin k) <
    ⟨1, by omega⟩ from by change 0 < 1; omega)
  have hgap : a ⟨h, by omega⟩ < a ⟨h + 1, by omega⟩ := ha (show (⟨h, by omega⟩ : Fin k) <
    ⟨h + 1, by omega⟩ from by change h < h + 1; omega)
  rcases Finset.mem_union.mp (hU hxmem) with hZX | hY
  · rcases Finset.mem_union.mp hZX with hZ | hX
    · obtain ⟨B', hB'T, hB', hsum'⟩ := support_of_mem_rs hZ
      have : ∑ y ∈ B', y < 0 := by
        refine Finset.sum_neg (fun y hy => ?_) (Finset.card_pos.mp (by rw [hB']; omega))
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (hB'T hy)
        obtain ⟨i, hi, rfl⟩ := mem_tailFinset'.mp hx
        exact neg_neg_of_pos (lt_of_le_of_lt (hpos ⟨0, by omega⟩) (ha hi))
      linarith
    · rcases rss_initial_cases ha hpos (by omega) (by omega) hX with h1 | h1
      · linarith
      · linarith
  · rcases rs_tail_cases ha hk hY with h1 | h1
    · linarith
    · linarith

/-! ### Arithmetic progressions -/

private theorem ap_formula {d : ℤ} (hap : IsIndexedAP a d) (hk : 0 < k) :
    ∀ n (hn : n < k), a ⟨n, hn⟩ = a ⟨0, hk⟩ + n * d := by
  intro n
  induction n with
  | zero => intro hn; simp
  | succ n ih =>
    intro hn
    rw [hap.2 ⟨n, by omega⟩ ⟨n + 1, hn⟩ rfl, ih (by omega)]
    push_cast; ring

private theorem isIndexedAP_of_formula {d : ℤ} (hd : 0 < d) (hk : 0 < k)
    (hf : ∀ n (hn : n < k), a ⟨n, hn⟩ = a ⟨0, hk⟩ + n * d) : IsIndexedAP a d := by
  refine ⟨hd, fun i j hij => ?_⟩
  have hi := hf i i.isLt
  have hj := hf j j.isLt
  simp only [Fin.eta] at hi hj
  rw [hi, hj, ← hij]; push_cast; ring

/-- An arithmetic progression with difference twice its first term is `a₀ * {1, 3, …}`. -/
private theorem eq_scaled_of_ap (hk : 0 < k) {d : ℤ} (hap : IsIndexedAP a d)
    (hd : d = 2 * a ⟨0, hk⟩) :
    orderedFinset a = scaleFinset (a ⟨0, hk⟩) (oddProgression k) := by
  have hf := ap_formula hap hk
  ext y
  simp only [mem_orderedFinset', scaleFinset, oddProgression, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨i, rfl⟩
    refine ⟨2 * (i : ℤ) + 1, ⟨i, i.isLt, rfl⟩, ?_⟩
    rw [show a i = a ⟨i, i.isLt⟩ from rfl, hf i i.isLt, hd]; ring
  · rintro ⟨_, ⟨n, hn, rfl⟩, rfl⟩
    exact ⟨⟨n, hn⟩, by rw [hf n hn, hd]; ring⟩

/-- An arithmetic-progression description of a set enumerated by a strictly increasing map
determines the map. -/
private theorem eq_ap_of_strictMono {m : ℕ} {f : Fin m → ℤ} (hf : StrictMono f) {b d : ℤ}
    (hd : 0 < d) (hS : (Finset.univ.image f : Set ℤ).IsAPOfLengthWith m b d) :
    ∀ i : Fin m, f i = b + (i : ℕ) * d := by
  have hg : StrictMono fun i : Fin m => b + ((i : ℕ) : ℤ) * d := by
    intro i j hij
    have : ((i : ℕ) : ℤ) < (j : ℕ) := by exact_mod_cast hij
    nlinarith
  have hrange : Set.range f = Set.range fun i : Fin m => b + ((i : ℕ) : ℤ) * d := by
    have h2 := hS.2
    ext y
    have hy : y ∈ (Finset.univ.image f : Set ℤ) ↔ y ∈ Set.range f := by simp
    rw [← hy, h2]
    simp only [Set.mem_ofPred_eq, Set.mem_range, nsmul_eq_mul, Nat.cast_lt]
    constructor
    · rintro ⟨n, hn, rfl⟩; exact ⟨⟨n, hn⟩, rfl⟩
    · rintro ⟨i, rfl⟩; exact ⟨i, i.isLt, rfl⟩
  intro i
  exact congrFun ((hf.range_inj_of_wellFoundedLT hg).mp hrange) i

/-- The tail of `a` in arithmetic progression, indexwise. -/
private theorem tail_formula (ha : StrictMono a) (hk : 0 < k) {b d : ℤ} (hd : 0 < d)
    (hS : (tailFinset a : Set ℤ).IsAPOfLengthWith (k - 1) b d) :
    ∀ n (hn : n + 1 < k), a ⟨n + 1, hn⟩ = b + n * d := by
  let f : Fin (k - 1) → ℤ := fun i => a ⟨i + 1, by omega⟩
  have hf : StrictMono f := fun i j hij => ha (show (⟨i + 1, _⟩ : Fin k) < ⟨j + 1, _⟩ from by
    change (i : ℕ) + 1 < j + 1; exact Nat.succ_lt_succ hij)
  have himg : (Finset.univ.image f) = tailFinset a := by
    ext y
    simp only [Finset.mem_image, Finset.mem_univ, true_and, mem_tailFinset', f]
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨⟨i + 1, by omega⟩, by simp, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i - 1, by omega⟩, congrArg a (Fin.ext (by simp only; omega))⟩
  rw [← himg] at hS
  intro n hn
  exact eq_ap_of_strictMono hf hd hS ⟨n, by omega⟩

/-- The initial segment of `a` in arithmetic progression, indexwise. -/
private theorem initial_formula (ha : StrictMono a) {m : ℕ} (hm : m ≤ k) {b d : ℤ} (hd : 0 < d)
    (hS : (initialSegment a m : Set ℤ).IsAPOfLengthWith m b d) :
    ∀ n (hn : n < m), a ⟨n, by omega⟩ = b + n * d := by
  have hf : StrictMono fun i : Fin m => a (i.castLE hm) := ha.comp (Fin.strictMono_castLE hm)
  rw [← orderedFinset_castLE' hm] at hS
  intro n hn
  exact eq_ap_of_strictMono hf hd hS ⟨n, hn⟩

end

/-! ### The case `k = h + 1` -/

private def prefixBound (h : ℕ) (x : ℤ) : ℤ :=
  if x = 0 then (h : ℤ) * (h + 1) + 1 else ((h + 1 : ℕ) : ℤ) ^ 2

/-- Under (d) or (e) with `k = h + 1`, the point-and-progression theorem applies. -/
private theorem ap_of_tail_ap_eq_succ {h k : ℕ} (hh : 4 ≤ h) (hkh : k = h + 1) {a : Fin k → ℤ}
    (ha : StrictMono a) (hpos : ∀ i, 0 ≤ a i)
    (heq : ((restrictedSignedSumset h (orderedFinset a)).card : ℤ) =
      prefixBound h (a ⟨0, by omega⟩) + 2 * (h : ℤ) * (k - 1 - (h : ℤ)))
    {b d : ℤ} (hd : 0 < d) (hS : (tailFinset a : Set ℤ).IsAPOfLengthWith (k - 1) b d) :
    ∃ d, IsIndexedAP a d := by
  subst hkh
  have hf := tail_formula ha (by omega) hd hS
  have hb : b = a ⟨1, by omega⟩ := by simpa using (hf 0 (by omega)).symm
  have hab : a ⟨0, by omega⟩ < b := by
    rw [hb]; exact ha (show (⟨0, by omega⟩ : Fin (h + 1)) < ⟨1, by omega⟩ from by
      change 0 < 1; omega)
  have hset : orderedFinset a =
      insert (a ⟨0, by omega⟩) ((Finset.range h).image fun j : ℕ => b + j * d) := by
    ext y
    simp only [mem_orderedFinset', Finset.mem_insert, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨i, rfl⟩
      by_cases hi : (i : ℕ) = 0
      · left; exact congrArg a (Fin.ext hi)
      · right
        refine ⟨(i : ℕ) - 1, by omega, ?_⟩
        rw [← hf ((i : ℕ) - 1) (by omega)]
        exact congrArg a (Fin.ext (by simp only; omega))
    · rintro (rfl | ⟨j, hj, rfl⟩)
      · exact ⟨_, rfl⟩
      · exact ⟨⟨j + 1, by omega⟩, hf j (by omega)⟩
  change orderedFinset a = apT (a ⟨0, by omega⟩) b d h at hset
  rw [hset] at heq
  have hcard : ((restrictedSignedSumset h (apT (a ⟨0, by omega⟩) b d h)).card : ℤ) =
      prefixBound h (a ⟨0, by omega⟩) := by
    rw [heq]; push_cast; ring
  have hfirst : b = a ⟨0, by omega⟩ + d := by
    rcases (hpos ⟨0, by omega⟩).eq_or_lt with hz | hp
    · rw [← hz] at hab hcard ⊢
      simp only [prefixBound, ite_true, zero_add] at hcard ⊢
      by_contra hne
      have hlt := card_rss_zero_strict hab hd hne (show 2 ≤ h by omega)
      have he : (restrictedSignedSumset h (apT 0 b d h)).card = h * (h + 1) + 1 := by
        exact_mod_cast hcard
      exact hlt.ne he.symm
    · simp only [prefixBound, ite_eq_right hp.ne'] at hcard
      obtain ⟨hb3, hd2⟩ := (card_rss_apT_ge hp hab hd hh).2 (by exact_mod_cast hcard)
      linarith
  refine ⟨d, isIndexedAP_of_formula hd (by omega) fun n hn => ?_⟩
  rcases n with _ | n
  · simp
  · rw [hf n hn, hfirst]; push_cast; ring

/-! ### The common inverse argument -/

private theorem indexedAP_of_extremal
    (h k : ℕ) (hh : 4 ≤ h) (hk : h ≤ k - 1) (a : Fin k → ℤ)
    (ha : StrictMono a) (hpos : ∀ i, 0 ≤ a i)
    (heq : ((restrictedSignedSumset h (orderedFinset a)).card : ℤ) =
      prefixBound h (a ⟨0, by omega⟩) + 2 * (h : ℤ) * (k - 1 - (h : ℤ)))
    (hcase :
      (∃ d, IsIndexedAP a d) ∨
      (∃ b d, 0 < d ∧ (initialSegment a (h + 1) : Set ℤ).IsAPOfLengthWith (h + 1) b d) ∨
      (((restrictedSignedSumset h (initialSegment a (h + 1))).card : ℤ) ≥
          prefixBound h (a ⟨0, by omega⟩) ∧ 4 ≤ h ∧ h ≤ k - 3) ∨
      (restrictedSignedSumset h (orderedFinset a) =
          restrictedSumset h ((tailFinset a).image (-·)) ∪
            restrictedSignedSumset h (initialSegment a (h + 1)) ∪
            restrictedSumset h (tailFinset a) ∧
        ∃ b d, 0 < d ∧ (tailFinset a : Set ℤ).IsAPOfLengthWith (k - 1) b d) ∨
      (((restrictedSignedSumset h (initialSegment a (h + 1))).card : ℤ) ≥
          prefixBound h (a ⟨0, by omega⟩) ∧
        ∃ b d, 0 < d ∧ (tailFinset a : Set ℤ).IsAPOfLengthWith (k - 1) b d)) :
    ∃ d, IsIndexedAP a d := by
  have hk1 : h + 1 ≤ k := by omega
  have hkcast : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
  -- With `k ≥ h + 2`, an arithmetic progression `A'` and the union, `A` is a progression.
  have finish_tail : ∀ {b d : ℤ}, 0 < d →
      (tailFinset a : Set ℤ).IsAPOfLengthWith (k - 1) b d → h + 2 ≤ k →
      restrictedSignedSumset h (orderedFinset a) ⊆
        restrictedSumset h ((tailFinset a).image (-·)) ∪
          restrictedSignedSumset h (initialSegment a (h + 1)) ∪
          restrictedSumset h (tailFinset a) → ∃ d, IsIndexedAP a d := by
    intro b d hd hS hk2 hU
    have hf := tail_formula ha (by omega) hd hS
    have hgap := gap_eq_of_union ha hpos (by omega) hk2 hU
    have hh1 : a ⟨h + 1, by omega⟩ = b + h * d := hf h (by omega)
    have hh0 : a ⟨h, by omega⟩ = b + h * d - d := by
      have e : (⟨h, by omega⟩ : Fin k) = ⟨h - 1 + 1, by omega⟩ :=
        Fin.ext (by change h = h - 1 + 1; omega)
      rw [e, hf (h - 1) (by omega)]
      have : ((h - 1 : ℕ) : ℤ) = (h : ℤ) - 1 := by omega
      rw [this]; ring
    have hb : b = a ⟨1, by omega⟩ := by simpa using (hf 0 (by omega)).symm
    refine ⟨d, isIndexedAP_of_formula hd (by omega) fun n hn => ?_⟩
    rcases n with _ | n
    · simp
    · rw [hf n hn]
      push_cast
      linear_combination hb - hgap + hh1 - hh0
  rcases hcase with hA | ⟨b, d, hd, hS⟩ | ⟨hX, -, hk3⟩ | ⟨hUeq, b, d, hd, hS⟩ | ⟨hX, b, d, hd, hS⟩
  · exact hA
  · -- (b): the first `h + 1` terms are a progression
    have hf := initial_formula ha hk1 hd hS
    have hb : b = a ⟨0, by omega⟩ := by simpa using (hf 0 (by omega)).symm
    by_cases hkh : k = h + 1
    · refine ⟨d, isIndexedAP_of_formula hd (by omega) fun n hn => ?_⟩
      rw [hf n (by omega), hb]
    · have hk2 : h + 2 ≤ k := by omega
      let a' : Fin (h + 1) → ℤ := fun i => a (i.castLE hk1)
      have ha' : StrictMono a' := ha.comp (Fin.strictMono_castLE hk1)
      have hap' : IsIndexedAP a' d := by
        refine ⟨hd, fun i j hij => ?_⟩
        simp only [a']
        have hi := hf i i.isLt
        have hj := hf j j.isLt
        have ei : a (i.castLE hk1) = a ⟨i, by omega⟩ := rfl
        have ej : a (j.castLE hk1) = a ⟨j, by omega⟩ := rfl
        rw [ei, ej, hi, hj, ← hij]; push_cast; ring
      have hX' : prefixBound h (a ⟨0, by omega⟩) ≤
          ((restrictedSignedSumset h (initialSegment a (h + 1))).card : ℤ) := by
        rw [← orderedFinset_castLE' hk1]
        rcases (hpos ⟨0, by omega⟩).eq_or_lt with hz | hp
        · simp only [prefixBound, ← hz, ite_true]
          rw [card_restrictedSignedSumset_ap_zero h (h + 1) hh (by omega) a' d ha'
            (fun i => hpos _) hz.symm hap']
          push_cast; exact le_of_eq (by ring)
        · have hpos' : ∀ i, 0 < a' i := fun i =>
            hp.trans_le (ha.monotone (show (⟨0, by omega⟩ : Fin k) ≤ i.castLE hk1 from
              Nat.zero_le _))
          have hX := (card_restrictedSignedSumset_ap_h_add_one h (by omega) a' d ha'
            hpos' hap').1
          simp only [prefixBound, ite_eq_right hp.ne']
          split_ifs at hX <;> linarith
      obtain ⟨hUeq, hYcard⟩ := union_eq_of_card ha hpos (by omega) hk2 heq hX'
      have hgap := gap_eq_of_union ha hpos (by omega) hk2 hUeq.subset
      by_cases hk3 : k = h + 2
      · refine ⟨d, isIndexedAP_of_formula hd (by omega) fun n hn => ?_⟩
        by_cases hnh : n ≤ h
        · rw [hf n (by omega), hb]
        · have hn' : n = h + 1 := by omega
          subst hn'
          have h1 : a ⟨1, by omega⟩ = b + d := by simpa using hf 1 (by omega)
          have h0 : a ⟨0, by omega⟩ = b := by simpa using hf 0 (by omega)
          have hh' : a ⟨h, by omega⟩ = b + h * d := hf h (by omega)
          push_cast
          linear_combination hgap + hh' + h1 - 2 * h0
      · -- `A'` is a progression by Nathanson's inverse theorem
        have hTcard := card_tailFinset' ha (show 0 < k by omega)
        have hTne : (tailFinset a).Nonempty := by rw [← Finset.card_pos, hTcard]; omega
        have hiff := (card_restrictedSumset_ge_and_eq_iff_ap h (tailFinset a) hTne
          (by omega) (by rw [hTcard]; omega)).2 (by rw [hTcard]; omega) (by omega)
          (by rw [hTcard]; omega)
        rw [hTcard] at hiff
        obtain ⟨b', d', hd', hS'⟩ := hiff.mp (by
          rw [hYcard, hkcast])
        exact finish_tail hd' hS' hk2 hUeq.subset
  · -- (c)
    have hk2 : h + 2 ≤ k := by omega
    obtain ⟨hUeq, hYcard⟩ := union_eq_of_card ha hpos (by omega) hk2 heq hX
    have hTcard := card_tailFinset' ha (show 0 < k by omega)
    have hTne : (tailFinset a).Nonempty := by rw [← Finset.card_pos, hTcard]; omega
    have hiff := (card_restrictedSumset_ge_and_eq_iff_ap h (tailFinset a) hTne
      (by omega) (by rw [hTcard]; omega)).2 (by rw [hTcard]; omega) (by omega)
      (by rw [hTcard]; omega)
    rw [hTcard] at hiff
    obtain ⟨b', d', hd', hS'⟩ := hiff.mp (by
      rw [hYcard, hkcast])
    exact finish_tail hd' hS' hk2 hUeq.subset
  · -- (d)
    by_cases hkh : k = h + 1
    · exact ap_of_tail_ap_eq_succ hh hkh ha hpos heq hd hS
    · exact finish_tail hd hS (by omega) hUeq.subset
  · -- (e)
    by_cases hkh : k = h + 1
    · exact ap_of_tail_ap_eq_succ hh hkh ha hpos heq hd hS
    · have hk2 : h + 2 ≤ k := by omega
      obtain ⟨hUeq, -⟩ := union_eq_of_card ha hpos (by omega) hk2 heq hX
      exact finish_tail hd hS hk2 hUeq.subset

/-- **Inverse theorem for the extremal restricted signed sumset of positive integers.** Let $h$
and $k$ be natural numbers with $4 \le h \le k - 1$, and let
$A = \{a_1 < a_2 < \cdots < a_k\}$ be a set of $k$ positive integers. Write
$A_{h+1} = \{a_1, \dots, a_{h+1}\}$, $A' = \{a_2, \dots, a_k\}$ and $-A' = \{-x : x \in A'\}$.
Suppose that the restricted signed sumset $h^{\wedge}_{\pm} A$ has exactly $2hk - h^2 + 1$
elements and that at least one of the following holds:
(a) there is $d > 0$ with $a_{i+1} = a_i + d$ for all $1 \le i < k$;
(b) $A_{h+1} = \{b + nd : 0 \le n \le h\}$ for some integers $b$ and $d > 0$;
(c) $h^{\wedge}_{\pm} A_{h+1}$ has at least $(h+1)^2$ elements and $4 \le h \le k - 3$;
(d) $h^{\wedge}_{\pm} A = h^{\wedge}(-A') \cup h^{\wedge}_{\pm} A_{h+1} \cup h^{\wedge} A'$, where
$h^{\wedge}$ is the restricted sumset, and $A' = \{b + nd : 0 \le n < k - 1\}$ for some
integers $b$ and $d > 0$;
(e) $h^{\wedge}_{\pm} A_{h+1}$ has at least $(h+1)^2$ elements and
$A' = \{b + nd : 0 \le n < k - 1\}$ for some integers $b$ and $d > 0$.
Then $A = a_1 \cdot \{1, 3, \dots, 2k - 1\} = \{(2i - 1) a_1 : 1 \le i \le k\}$.

Source: Mohan, Raj Kumar Mistri, Ram Krishna Pandey, *Some Direct and Inverse Problems for the
Restricted Signed Sumset in the Set of Integers*, INTEGERS 24 (2024), Article A81, Theorem 5. -/
public theorem eq_scaled_oddProgression_of_extremal
    (h k : ℕ) (hh : 4 ≤ h) (hk : h ≤ k - 1) (a : Fin k → ℤ)
    (ha : StrictMono a) (hpos : ∀ i, 0 < a i)
    (heq : ((restrictedSignedSumset h (orderedFinset a)).card : ℤ) =
      2 * (h : ℤ) * k - (h : ℤ) ^ 2 + 1)
    (hcase :
      (∃ d, IsIndexedAP a d) ∨
      (∃ b d, 0 < d ∧ (initialSegment a (h + 1) : Set ℤ).IsAPOfLengthWith (h + 1) b d) ∨
      (((restrictedSignedSumset h (initialSegment a (h + 1))).card : ℤ) ≥
          ((h + 1 : ℕ) : ℤ) ^ 2 ∧ 4 ≤ h ∧ h ≤ k - 3) ∨
      (restrictedSignedSumset h (orderedFinset a) =
          restrictedSumset h ((tailFinset a).image (-·)) ∪
            restrictedSignedSumset h (initialSegment a (h + 1)) ∪
            restrictedSumset h (tailFinset a) ∧
        ∃ b d, 0 < d ∧ (tailFinset a : Set ℤ).IsAPOfLengthWith (k - 1) b d) ∨
      (((restrictedSignedSumset h (initialSegment a (h + 1))).card : ℤ) ≥
          ((h + 1 : ℕ) : ℤ) ^ 2 ∧
        ∃ b d, 0 < d ∧ (tailFinset a : Set ℤ).IsAPOfLengthWith (k - 1) b d)) :
    orderedFinset a = scaleFinset
      (a ⟨0, Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 3) (Nat.le_trans hh hk))
        (Nat.sub_le k 1)⟩) (oddProgression k) := by
  have hAP : ∃ d, IsIndexedAP a d := by
    apply indexedAP_of_extremal h k hh hk a ha (fun i => (hpos i).le)
    · rw [heq, prefixBound, ite_eq_right (hpos _).ne']; push_cast; ring
    · simpa only [prefixBound, ite_eq_right (hpos _).ne'] using hcase
  obtain ⟨d, hd⟩ := hAP
  exact eq_scaled_of_ap (by omega) hd
    ((card_restrictedSignedSumset_ap_ge h k (by omega) (by omega) a d ha (hpos _) hd).2.mp heq)

/-- **Inverse theorem for the extremal restricted signed sumset of sets containing zero.** Let
$h$ and $k$ be natural numbers with $4 \le h \le k - 1$, and let
$A = \{a_0 < a_1 < \cdots < a_{k-1}\}$ be a set of $k$ nonnegative integers with $a_0 = 0$.
Write $A_h = \{a_0, \dots, a_h\}$, $A' = \{a_1, \dots, a_{k-1}\}$ and
$-A' = \{-x : x \in A'\}$. Suppose that the restricted signed sumset $h^{\wedge}_{\pm} A$ has
exactly $2hk - h(h+1) + 1$ elements and that at least one of the following holds:
(a) there is $d > 0$ with $a_{i+1} = a_i + d$ for all $0 \le i < k - 1$;
(b) $A_h = \{b + nd : 0 \le n \le h\}$ for some integers $b$ and $d > 0$;
(c) $h^{\wedge}_{\pm} A_h$ has at least $h(h+1) + 1$ elements and $4 \le h \le k - 3$;
(d) $h^{\wedge}_{\pm} A = h^{\wedge}(-A') \cup h^{\wedge}_{\pm} A_h \cup h^{\wedge} A'$, where
$h^{\wedge}$ is the restricted sumset, and $A' = \{b + nd : 0 \le n < k - 1\}$ for some
integers $b$ and $d > 0$;
(e) $h^{\wedge}_{\pm} A_h$ has at least $h(h+1) + 1$ elements and
$A' = \{b + nd : 0 \le n < k - 1\}$ for some integers $b$ and $d > 0$.
Then $A = a_1 \cdot \{0, 1, \dots, k - 1\} = \{i a_1 : 0 \le i < k\}$.

Source: Mohan, Raj Kumar Mistri, Ram Krishna Pandey, *Some Direct and Inverse Problems for the
Restricted Signed Sumset in the Set of Integers*, INTEGERS 24 (2024), Article A81, Theorem 6
(not read; unverified). -/
public theorem eq_scaled_zeroInterval_of_extremal
    (h k : ℕ) (hh : 4 ≤ h) (hk : h ≤ k - 1) (a : Fin k → ℤ)
    (ha : StrictMono a) (hnonneg : ∀ i, 0 ≤ a i)
    (hzero : a ⟨0, Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 3)
      (Nat.le_trans hh hk)) (Nat.sub_le k 1)⟩ = 0)
    (heq : ((restrictedSignedSumset h (orderedFinset a)).card : ℤ) =
      2 * (h : ℤ) * k - (h : ℤ) * (h + 1) + 1)
    (hcase :
      (∃ d, IsIndexedAP a d) ∨
      (∃ b d, 0 < d ∧ (initialSegment a (h + 1) : Set ℤ).IsAPOfLengthWith (h + 1) b d) ∨
      (((restrictedSignedSumset h (initialSegment a (h + 1))).card : ℤ) ≥
          (h : ℤ) * (h + 1) + 1 ∧ 4 ≤ h ∧ h ≤ k - 3) ∨
      (restrictedSignedSumset h (orderedFinset a) =
          restrictedSumset h ((tailFinset a).image (-·)) ∪
            restrictedSignedSumset h (initialSegment a (h + 1)) ∪
            restrictedSumset h (tailFinset a) ∧
        ∃ b d, 0 < d ∧ (tailFinset a : Set ℤ).IsAPOfLengthWith (k - 1) b d) ∨
      (((restrictedSignedSumset h (initialSegment a (h + 1))).card : ℤ) ≥
          (h : ℤ) * (h + 1) + 1 ∧
        ∃ b d, 0 < d ∧ (tailFinset a : Set ℤ).IsAPOfLengthWith (k - 1) b d)) :
    orderedFinset a = scaleFinset
      (a ⟨1, Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.succ_lt_succ (Nat.zero_lt_succ 2))
        (Nat.le_trans hh hk)) (Nat.sub_le k 1)⟩) (zeroInterval k) := by
  have hAP : ∃ d, IsIndexedAP a d := by
    apply indexedAP_of_extremal h k hh hk a ha hnonneg
    · rw [heq, prefixBound, ite_eq_left hzero]; ring
    · simpa only [prefixBound, ite_eq_left hzero] using hcase
  obtain ⟨d, hd⟩ := hAP
  have hfirst : a ⟨1, by omega⟩ = d := by
    rw [hd.2 ⟨0, by omega⟩ ⟨1, by omega⟩ rfl, hzero, zero_add]
  rw [hfirst]
  ext y
  simp only [mem_orderedFinset', scaleFinset, zeroInterval, Finset.mem_image, Finset.mem_range]
  have hf := ap_formula hd (by omega)
  constructor
  · rintro ⟨i, rfl⟩
    refine ⟨i, ⟨i, i.isLt, rfl⟩, ?_⟩
    simpa [hzero, mul_comm] using (hf i i.isLt).symm
  · rintro ⟨_, ⟨n, hn, rfl⟩, rfl⟩
    exact ⟨⟨n, hn⟩, by rw [hf n hn, hzero, zero_add, mul_comm]⟩

end MetaMathlibExt
