/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Additive.IrrationalStepProgressions
import Mathlib.Data.Int.Interval
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathlibExt.Combinatorics.Additive.UnionTwoAPNotMSTDNotIsMSTDSetIntervalAPNatOfTwoMulSubOneLe

/-!
# The union of an interval and an integer progression is not MSTD

Kumar, Mohan, and Pandey study unions of the interval $I_n = \{0, 1, \dots, n - 1\}$ and a
finite arithmetic progression $J(x, m, d) = \{x + id : i = 0, 1, \dots, m\}$ of real numbers.
With `realIntervalSet`, `realAPSet` and `IsMSTDSet` from
`MathlibExt.Combinatorics.Additive.IrrationalStepProgressions`, this file shows that
$I_n \cup J(x, m, d)$ is not an MSTD set for natural numbers $n \ge 3$, $m \ge 2$, $d \ge 2$ and
$x > n - 1$. The case $n + 1 \le x \le 2n - 2$, the source's Lemma 1, is also stated on its own,
for natural numbers $n \ge 3$, $d \ge 2$, $x \ge n + 1$ and any natural number $m$. Both
statements follow from the argument below.

For $x > n - 1$, write $A = I_n \cup J$. Then $A + A = (A + I_n) \cup (J + J)$, the set $A - I_n$
is a translate of $A + I_n$, and $|J + J| \le 2m + 1$. The set $A - I_n$ lies in
$[-(n - 1), \infty)$, while the $2m + 1$ differences $0 - (x + id)$ for $0 \le i \le m$ and
$1 - (x + id)$ for $1 \le i \le m$ lie below $-(n - 1)$ and are distinct because $d > 1$. The
argument uses only $n \ge 2$ and real numbers $x > n - 1$ and $d > 1$.

For natural $x$ and $d$ this is a case of the source's Theorem 1, which its Lemmas 1 and 2 prove
for $x \ge n + 1$; its Lemma 3 treats $x \notin \mathbb{N}$.

## Main results

- `not_isMSTDSet_intervalAP_nat_of_le_two_mul_sub_two`: for natural numbers $n \ge 3$, any $m$,
  $d \ge 2$, and $x \ge n + 1$, the set $I_n \cup J(x, m, d)$ is not an MSTD set.
- `not_isMSTDSet_intervalAP_nat_of_lt`: for natural numbers $n \ge 3$, $m \ge 2$, $d \ge 2$ and
  $x > n - 1$, the set $I_n \cup J(x, m, d)$ is not an MSTD set.

## References

- Manish Kumar, Mohan, and Ram Krishna Pandey, *The Union of Two Arithmetic Progressions with
  Different Common Differences Is Not an MSTD Set*, INTEGERS 26 (2026), Article A58, pp. 1–24,
  Theorem 1 (p. 4), Lemma 12 (pp. 12–13), and Lemma 13 (p. 13).
  https://math.colgate.edu/~integers/aa58/aa58.pdf
  The rational-step cases of Lemmas 12 and 13 follow here from the general separated case of
  Theorem 1: the step is positive by its prescribed rational form, and the first interval is a
  unit-step progression. The remaining hypotheses are retained as in the source.
-/

namespace MetaMathlibExt

open scoped Pointwise

/-- The interval $I_n$ with $n \ge 2$ and a progression $J(x, m, d)$ of reals with $x > n - 1$
and $d > 1$ form no MSTD set. -/
private theorem not_isMSTDSet_intervalAP_of_lt {n m : ℕ} {x d : ℝ} (hn : 2 ≤ n)
    (hx : (n : ℝ) - 1 < x) (hd : 1 < d) :
    ¬ IsMSTDSet (realIntervalSet n ∪ realAPSet x m d) := by
  set I := realIntervalSet n
  set J := realAPSet x m d
  set A := I ∪ J
  have hI {y : ℝ} : y ∈ I ↔ ∃ i : ℕ, i < n ∧ (i : ℝ) = y := by
    simp [I, realIntervalSet]
  have hJ {y : ℝ} : y ∈ J ↔ ∃ i : ℕ, i < m + 1 ∧ x + i * d = y := by
    simp [J, realAPSet]
  have hd₀ : 0 < d := by linarith
  have hx₀ : 0 < x := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  -- Sums: `A + A = (A + I) ∪ (J + J)`, and `J + J` has at most `2m + 1` elements.
  have hsum : A + A ⊆ (A + I) ∪ (J + J) := by
    intro s hs
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp hs
    rcases Finset.mem_union.mp hb with hb | hb
    · exact Finset.mem_union_left _ (Finset.add_mem_add ha hb)
    rcases Finset.mem_union.mp ha with ha | ha
    · rw [add_comm a b]
      exact Finset.mem_union_left _ (Finset.add_mem_add (Finset.mem_union_right _ hb) ha)
    · exact Finset.mem_union_right _ (Finset.add_mem_add ha hb)
  have hJJ : (J + J).card ≤ 2 * m + 1 := by
    refine (Finset.card_le_card (t := (Finset.range (2 * m + 1)).image
      fun k : ℕ => 2 * x + k * d) ?_).trans (Finset.card_image_le.trans (by simp))
    intro s hs
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp hs
    obtain ⟨i, hi, rfl⟩ := hJ.mp ha
    obtain ⟨j, hj, rfl⟩ := hJ.mp hb
    refine Finset.mem_image.mpr ⟨i + j, Finset.mem_range.mpr (by omega), ?_⟩
    push_cast
    ring
  -- Translating by `-(n - 1)` maps `A + I` into `A - I`.
  have hshift : (A + I).card ≤ (A - I).card := by
    refine Finset.card_le_card_of_injOn (fun s => s - (n - 1)) ?_ fun s _ t _ h => by simpa using h
    intro s hs
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp hs
    obtain ⟨i, hi, rfl⟩ := hI.mp hb
    refine Finset.mem_sub.mpr ⟨a, ha, ((n - 1 - i : ℕ) : ℝ), hI.mpr ⟨n - 1 - i, by omega, rfl⟩, ?_⟩
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast
    ring
  -- `2m + 1` further differences lie below `-(n - 1)`, hence outside `A - I`.
  set N₀ := (Finset.range (m + 1)).image fun i : ℕ => 0 - (x + i * d)
  set N₁ := (Finset.Icc 1 m).image fun i : ℕ => 1 - (x + i * d)
  have hinj (c : ℝ) : Function.Injective fun i : ℕ => c - (x + i * d) := by
    intro i j h
    have : (i : ℝ) * d = j * d := by simpa using h
    exact_mod_cast mul_right_cancel₀ hd₀.ne' this
  have hN₀ : N₀.card = m + 1 := by
    rw [Finset.card_image_of_injective _ (hinj 0), Finset.card_range]
  have hN₁ : N₁.card = m := by
    rw [Finset.card_image_of_injective _ (hinj 1), Nat.card_Icc]
    omega
  have h0 : (0 : ℝ) ∈ I := hI.mpr ⟨0, by omega, by simp⟩
  have h1 : (1 : ℝ) ∈ I := hI.mpr ⟨1, by omega, by simp⟩
  have hlow : ∀ y ∈ A - I, 1 - (n : ℝ) ≤ y := by
    intro y hy
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_sub.mp hy
    obtain ⟨i, hi, rfl⟩ := hI.mp hb
    have hi' : (i : ℝ) + 1 ≤ n := by exact_mod_cast hi
    have ha₀ : 0 ≤ a := by
      rcases Finset.mem_union.mp ha with ha | ha
      · obtain ⟨j, -, rfl⟩ := hI.mp ha
        positivity
      · obtain ⟨j, -, rfl⟩ := hJ.mp ha
        positivity
    linarith
  have hdisj : Disjoint (A - I) (N₀ ∪ N₁) := by
    refine Finset.disjoint_left.mpr fun y hy hN => ?_
    have := hlow y hy
    rcases Finset.mem_union.mp hN with hN | hN
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hN
      have : 0 ≤ (i : ℝ) * d := by positivity
      linarith
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hN
      have : d ≤ (i : ℝ) * d :=
        le_mul_of_one_le_left hd₀.le (by exact_mod_cast (Finset.mem_Icc.mp hi).1)
      linarith
  have hdisj' : Disjoint N₀ N₁ := by
    refine Finset.disjoint_left.mpr fun y hy₀ hy₁ => ?_
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hy₀
    obtain ⟨j, -, h⟩ := Finset.mem_image.mp hy₁
    have h : (j : ℝ) * d - i * d = 1 := by linarith
    rcases lt_or_ge i j with hij | hij
    · have hij : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
      nlinarith
    · have hij : (j : ℝ) ≤ i := by exact_mod_cast hij
      nlinarith
  have hsub : (A - I) ∪ (N₀ ∪ N₁) ⊆ A - A := by
    refine Finset.union_subset (Finset.sub_subset_sub_left Finset.subset_union_left)
      (Finset.union_subset ?_ ?_)
    · intro y hy
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
      exact Finset.sub_mem_sub (Finset.mem_union_left _ h0)
        (Finset.mem_union_right _ (hJ.mpr ⟨i, Finset.mem_range.mp hi, rfl⟩))
    · intro y hy
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
      exact Finset.sub_mem_sub (Finset.mem_union_left _ h1)
        (Finset.mem_union_right _
          (hJ.mpr ⟨i, by have := (Finset.mem_Icc.mp hi).2; omega, rfl⟩))
  have hA : (A + A).card ≤ (A - A).card := by
    calc (A + A).card ≤ (A + I).card + (J + J).card :=
          (Finset.card_le_card hsum).trans (Finset.card_union_le _ _)
      _ ≤ (A - I).card + (N₀.card + N₁.card) := by omega
      _ = ((A - I) ∪ (N₀ ∪ N₁)).card := by
          rw [Finset.card_union_of_disjoint hdisj, Finset.card_union_of_disjoint hdisj']
      _ ≤ (A - A).card := Finset.card_le_card hsub
  exact not_lt.mpr hA

/-- **Interval plus integer progression starting at $x \ge n + 1$ is not MSTD.** Let
$I_n = \{0, 1, \dots, n - 1\}$ and $J(x, m, d) = \{x + id : i = 0, 1, \dots, m\}$, as finite
sets of reals. For natural numbers $n \ge 3$, any $m \in \mathbb{N}$, $d \ge 2$, and
$x \ge n + 1$, the set
$I_n \cup J(x, m, d)$ is not an MSTD set.

The cited Lemma 1 of Kumar, Mohan, and Pandey assumes $m \ge 2$ and $x \le 2n - 2$; the general
case for arbitrary $m \in \mathbb{N}$ and $x \ge n + 1$ is proved here.

Source: Manish Kumar, Mohan, and Ram Krishna Pandey, *The Union of Two Arithmetic Progressions
with Different Common Differences Is Not an MSTD Set*, INTEGERS 26 (2026), Article A58, Lemma 1
(`integers-2026-A58-lem-1`). -/
public theorem not_isMSTDSet_intervalAP_nat_of_le_two_mul_sub_two (n m d x : ℕ) (hn : 3 ≤ n)
    (hd : 2 ≤ d) (hx₁ : n + 1 ≤ x) :
    ¬ IsMSTDSet (realIntervalSet n ∪ realAPSet (x : ℝ) m (d : ℝ)) := by
  have hnx : (n : ℝ) + 1 ≤ x := by exact_mod_cast hx₁
  exact not_isMSTDSet_intervalAP_of_lt (by omega) (by linarith)
    (by exact_mod_cast (by omega : 1 < d))

-- The proof does not need `hm`; the argument keeps the wanted statement's signature.
set_option linter.unusedVariables false in
/-- **Interval plus integer progression starting after the interval is not MSTD.** Let
$I_n = \{0, 1, \dots, n - 1\}$ and $J(x, m, d) = \{x + id : i = 0, 1, \dots, m\}$, as finite
sets of reals. For natural numbers $n \ge 3$, $m \ge 2$, $d \ge 2$ and $x > n - 1$, the set
$I_n \cup J(x, m, d)$ is not an MSTD set.

Source: Manish Kumar, Mohan, and Ram Krishna Pandey, *The Union of Two Arithmetic Progressions
with Different Common Differences Is Not an MSTD Set*, INTEGERS 26 (2026), Article A58, Theorem 1
(`integers-2026-A58-thm-1`), the case of natural $x$ and $d$ (Section 3.1); Lemmas 1 and 2
(`integers-2026-A58-lem-1`, `integers-2026-A58-lem-2`) treat $x \ge n + 1$, and the case $x = n$
is not treated separately. -/
public theorem not_isMSTDSet_intervalAP_nat_of_lt (n m d x : ℕ) (hn : 3 ≤ n) (hm : 2 ≤ m)
    (hd : 2 ≤ d)
    (hx : n - 1 < x) :
    ¬ IsMSTDSet (realIntervalSet n ∪ realAPSet (x : ℝ) m (d : ℝ)) := by
  have hnx : (n : ℝ) ≤ x := by exact_mod_cast (by omega : n ≤ x)
  exact not_isMSTDSet_intervalAP_of_lt (by omega) (by linarith)
    (by exact_mod_cast (by omega : 1 < d))

private theorem isMSTDSet_image_affine_iff (A : Finset ℝ) (c t : ℝ) (hc : c ≠ 0) :
    IsMSTDSet (A.image fun z => c * z + t) ↔ IsMSTDSet A := by
  have hinj (s : ℝ) : Function.Injective (fun z : ℝ => c * z + s) :=
    (add_left_injective s).comp (mul_right_injective₀ hc)
  have hadd : (A + A).image (fun z => c * z + (t + t)) =
      (A.image fun z => c * z + t) + (A.image fun z => c * z + t) :=
    Finset.image_image₂_distrib (f := (· + ·)) (f' := (· + ·)) fun a b => by ring
  have hsub : (A - A).image (fun z => c * z + 0) =
      (A.image fun z => c * z + t) - (A.image fun z => c * z + t) :=
    Finset.image_image₂_distrib (f := (· - ·)) (f' := (· - ·)) fun a b => by ring
  simp only [IsMSTDSet, ← hadd, ← hsub, Finset.card_image_of_injective _ (hinj _)]

private theorem image_affine_realAPSet (a d c t : ℝ) (m : ℕ) :
    (realAPSet a m d).image (fun z => c * z + t) = realAPSet (c * a + t) m (c * d) := by
  simp only [realAPSet, Finset.image_image]
  congr 1
  funext i
  dsimp only [Function.comp_apply]
  ring

private theorem realAPSet_neg_step (a d : ℝ) (m : ℕ) :
    realAPSet a m (-d) = realAPSet (a - m * d) m d := by
  ext z
  simp only [mem_realAPSet_iff]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨m - i, by omega, by rw [Nat.cast_sub hi]; ring⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨m - i, by omega, by rw [Nat.cast_sub hi]; ring⟩

private theorem realAPSet_zero_start_one_step (m : ℕ) :
    realAPSet 0 m 1 = realIntervalSet (m + 1) := by
  simp [realAPSet, realIntervalSet]

/-- The integer interval `[l, u]` translated by a real offset. -/
private noncomputable def unitBlock (a : ℝ) (l u : ℤ) : Finset ℝ :=
  (Finset.Icc l u).image (fun i : ℤ => a + (i : ℝ))

private theorem mem_unitBlock {a z : ℝ} {l u : ℤ} :
    z ∈ unitBlock a l u ↔ ∃ i : ℤ, l ≤ i ∧ i ≤ u ∧ a + (i : ℝ) = z := by
  simp only [unitBlock, Finset.mem_image, Finset.mem_Icc, and_assoc]

private theorem card_unitBlock (a : ℝ) (l u : ℤ) :
    (unitBlock a l u).card = (u + 1 - l).toNat := by
  have hinj : Function.Injective (fun i : ℤ => a + (i : ℝ)) :=
    (add_right_injective a).comp Int.cast_injective
  rw [unitBlock, Finset.card_image_of_injective _ hinj, Int.card_Icc]

private theorem realAPSet_one_eq_unitBlock (a : ℝ) (m : ℕ) :
    realAPSet a m 1 = unitBlock a 0 m := by
  ext z
  simp only [mem_realAPSet_iff, mem_unitBlock, mul_one]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, by omega, by omega, by simp⟩
  · rintro ⟨i, hi, him, rfl⟩
    exact ⟨i.toNat, by omega, by rw [← Int.cast_natCast, Int.toNat_of_nonneg hi]⟩

private theorem unitBlock_sub (a b : ℝ) {l u l' u' : ℤ} (h : l ≤ u) (h' : l' ≤ u') :
    unitBlock a l u - unitBlock b l' u' = unitBlock (a - b) (l - u') (u - l') := by
  ext z
  simp only [Finset.mem_sub, mem_unitBlock]
  constructor
  · rintro ⟨_, ⟨i, hil, hiu, rfl⟩, _, ⟨j, hjl, hju, rfl⟩, rfl⟩
    exact ⟨i - j, by omega, by omega, by push_cast; ring⟩
  · rintro ⟨k, hkl, hku, rfl⟩
    let i := max l (k + l')
    let j := i - k
    have hil : l ≤ i := by dsimp [i]; omega
    have hiu : i ≤ u := by dsimp [i]; omega
    have hjl : l' ≤ j := by dsimp [j, i]; omega
    have hju : j ≤ u' := by dsimp [j, i]; omega
    refine ⟨_, ⟨i, hil, hiu, rfl⟩, _, ⟨j, hjl, hju, rfl⟩, ?_⟩
    dsimp only [j]
    push_cast
    ring

-- Equal steps: the mixed differences have opposite signs. They are disjoint from the
-- central block unless the offset is integral and the blocks are close enough to meet.
private theorem not_isMSTDSet_unit_steps (x : ℝ) (p q : ℕ) (hx : (p : ℝ) < x) :
    ¬ IsMSTDSet (realAPSet 0 p 1 ∪ realAPSet x q 1) := by
  classical
  let I := realAPSet 0 p 1
  let J := realAPSet x q 1
  let A := I ∪ J
  let M : ℤ := max (p : ℤ) q
  let D := unitBlock 0 (-M) M
  let P := unitBlock x (-(p : ℤ)) q
  let N := unitBlock (-x) (-(q : ℤ)) p
  have hpM : (p : ℤ) ≤ M := le_max_left _ _
  have hqM : (q : ℤ) ≤ M := le_max_right _ _
  have hI : I = unitBlock 0 0 p := realAPSet_one_eq_unitBlock _ _
  have hJ : J = unitBlock x 0 q := realAPSet_one_eq_unitBlock _ _
  have hII : I - I = unitBlock 0 (-(p : ℤ)) p := by
    rw [hI, unitBlock_sub _ _ (by omega) (by omega)]
    simp
  have hJJ : J - J = unitBlock 0 (-(q : ℤ)) q := by
    rw [hJ, unitBlock_sub _ _ (by omega) (by omega)]
    simp
  have hP : J - I = P := by
    rw [hI, hJ, unitBlock_sub _ _ (by omega) (by omega)]
    simp [P]
  have hN : I - J = N := by
    rw [hI, hJ, unitBlock_sub _ _ (by omega) (by omega)]
    simp [N]
  have hDsub : D ⊆ A - A := by
    rcases le_total (p : ℤ) q with h | h
    · rw [show D = J - J by rw [hJJ]; simp [D, M, max_eq_right h]]
      exact Finset.sub_subset_sub Finset.subset_union_right Finset.subset_union_right
    · rw [show D = I - I by rw [hII]; simp [D, M, max_eq_left h]]
      exact Finset.sub_subset_sub Finset.subset_union_left Finset.subset_union_left
  have hPsub : P ⊆ A - A := by
    rw [← hP]
    exact Finset.sub_subset_sub Finset.subset_union_right Finset.subset_union_left
  have hNsub : N ⊆ A - A := by
    rw [← hN]
    exact Finset.sub_subset_sub Finset.subset_union_left Finset.subset_union_right
  change ¬ (A - A).card < (A + A).card
  apply not_lt.mpr
  by_cases hnear : ∃ z : ℤ, (z : ℝ) = x ∧ z ≤ M + p + 1
  · -- The three integer difference intervals cover the entire span.
    obtain ⟨z, rfl, hz⟩ := hnear
    have hpz : (p : ℤ) < z := by exact_mod_cast hx
    have hbounds {w : ℝ} (hw : w ∈ A) :
        ∃ i : ℤ, 0 ≤ i ∧ i ≤ z + q ∧ (i : ℝ) = w := by
      rcases Finset.mem_union.mp hw with hw | hw
      · rw [hI] at hw
        obtain ⟨i, hil, hiu, rfl⟩ := mem_unitBlock.mp hw
        exact ⟨i, hil, by omega, by simp⟩
      · rw [hJ] at hw
        obtain ⟨i, hil, hiu, rfl⟩ := mem_unitBlock.mp hw
        exact ⟨z + i, by omega, by omega, Int.cast_add _ _⟩
    have hsum : A + A ⊆ unitBlock 0 0 (2 * (z + q)) := by
      intro w hw
      obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp hw
      obtain ⟨i, hil, hiu, rfl⟩ := hbounds ha
      obtain ⟨j, hjl, hju, rfl⟩ := hbounds hb
      exact mem_unitBlock.mpr ⟨i + j, by omega, by omega, by simp⟩
    have hdiff : unitBlock 0 (-(z + q)) (z + q) ⊆ A - A := by
      intro w hw
      obtain ⟨i, hil, hiu, rfl⟩ := mem_unitBlock.mp hw
      by_cases hhi : M < i
      · exact hPsub (mem_unitBlock.mpr ⟨i - z, by omega, by omega, by push_cast; ring⟩)
      · by_cases hlo : i < -M
        · exact hNsub (mem_unitBlock.mpr ⟨i + z, by omega, by omega, by push_cast; ring⟩)
        · exact hDsub (mem_unitBlock.mpr ⟨i, by omega, by omega, rfl⟩)
    refine (Finset.card_le_card hsum).trans ((le_of_eq ?_).trans (Finset.card_le_card hdiff))
    rw [card_unitBlock, card_unitBlock]
    congr 1
    ring
  · -- No difference block overlaps, even when `2 * x` is an integer.
    have hDP : Disjoint D P := by
      refine Finset.disjoint_left.mpr fun w hw hw' => ?_
      obtain ⟨i, _, hi, rfl⟩ := mem_unitBlock.mp hw
      obtain ⟨j, hj, _, he⟩ := mem_unitBlock.mp hw'
      exact hnear ⟨i - j, by push_cast; linarith, by omega⟩
    have hDN : Disjoint D N := by
      refine Finset.disjoint_left.mpr fun w hw hw' => ?_
      obtain ⟨i, hi, _, rfl⟩ := mem_unitBlock.mp hw
      obtain ⟨j, _, hj, he⟩ := mem_unitBlock.mp hw'
      exact hnear ⟨j - i, by push_cast; linarith, by omega⟩
    have hPN : Disjoint P N := by
      refine Finset.disjoint_left.mpr fun w hw hw' => ?_
      obtain ⟨i, hi, _, rfl⟩ := mem_unitBlock.mp hw
      obtain ⟨j, _, hj, he⟩ := mem_unitBlock.mp hw'
      have hi' : -(p : ℝ) ≤ i := by exact_mod_cast hi
      have hj' : (j : ℝ) ≤ p := by exact_mod_cast hj
      linarith
    have hsum : (A + A).card ≤ (I + I).card + (J + I).card + (J + J).card := by
      have h : A + A = (I + I ∪ (J + I)) ∪ (J + J) := by
        simp only [A, Finset.union_add, Finset.add_union]
        rw [add_comm I J]
        simp [Finset.union_assoc, Finset.union_left_comm]
      rw [h]
      exact (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    have hmix : (J + I).card = P.card := by
      have hI' : I = realIntervalSet (p + 1) := realAPSet_zero_start_one_step p
      rw [hI', card_add_realIntervalSet_eq_card_sub, ← hI', hP]
    have hlow := Finset.card_le_card (Finset.union_subset (Finset.union_subset hDsub hPsub) hNsub)
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hDN, hPN⟩),
      Finset.card_union_of_disjoint hDP] at hlow
    rw [hmix] at hsum
    change (A + A).card ≤ (realAPSet 0 p 1 + realAPSet 0 p 1).card + P.card +
      (realAPSet x q 1 + realAPSet x q 1).card at hsum
    rw [card_realAPSet_add_self _ _ _ one_ne_zero,
      card_realAPSet_add_self _ _ _ one_ne_zero] at hsum
    have hcD : D.card = (2 * M + 1).toNat := by rw [card_unitBlock]; congr 1; ring
    have hcP : P.card = p + q + 1 := by rw [card_unitBlock]; omega
    have hcN : N.card = p + q + 1 := by rw [card_unitBlock]; omega
    rw [hcD, hcP, hcN] at hlow
    rw [hcP] at hsum
    omega

private theorem not_isMSTDSet_separated_ordered (a b d₁ d₂ : ℝ) (m₁ m₂ : ℕ)
    (hd₁ : 0 < d₁) (hstep : d₁ ≤ d₂) (hlen : 0 < m₁ ∨ d₁ = d₂)
    (hlt : a + m₁ * d₁ < b) : ¬ IsMSTDSet (realAPSet a m₁ d₁ ∪ realAPSet b m₂ d₂) := by
  let c := d₁⁻¹
  let x := c * b + -(c * a)
  have hc : 0 < c := inv_pos.mpr hd₁
  have hc₁ : c * d₁ = 1 := inv_mul_cancel₀ hd₁.ne'
  have hx : (m₁ : ℝ) < x := by
    have h := mul_lt_mul_of_pos_left hlt hc
    rw [mul_add, ← mul_assoc, mul_comm c (m₁ : ℝ), mul_assoc, hc₁, mul_one] at h
    dsimp [x]
    linarith
  have himage := isMSTDSet_image_affine_iff (realAPSet a m₁ d₁ ∪ realAPSet b m₂ d₂)
    c (-(c * a)) hc.ne'
  rw [Finset.image_union, image_affine_realAPSet, image_affine_realAPSet,
    add_neg_cancel, hc₁] at himage
  apply (not_congr himage).mp
  rcases lt_or_eq_of_le hstep with hd | hd
  · have hm := hlen.resolve_right hd.ne
    have hd' : 1 < c * d₂ := hc₁ ▸ mul_lt_mul_of_pos_left hd hc
    rw [realAPSet_zero_start_one_step]
    apply not_isMSTDSet_intervalAP_of_lt (by omega) _ hd'
    rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
    exact hx
  · rw [← hd, hc₁]
    exact not_isMSTDSet_unit_steps x m₁ m₂ hx

/-- **The union of two separated arithmetic progressions is not an MSTD set.** For real numbers
$x, d$ and a natural number $m$, write $J(x, m, d) = \{x + i d : i = 0, 1, \ldots, m\}$. Let
$a, b, d_1, d_2$ be real numbers with $d_1 > 0$ and $d_2 > 0$, and let $m_1, m_2$ be natural
numbers with $a + m_1 d_1 < b$, so that the largest element of $J(a, m_1, d_1)$ is less than the
smallest element of $J(b, m_2, d_2)$. Then $J(a, m_1, d_1) \cup J(b, m_2, d_2)$ is not an MSTD
set.

Source: Manish Kumar, Mohan, and Ram Krishna Pandey, *The Union of Two Arithmetic Progressions
with Different Common Differences Is Not an MSTD Set*, INTEGERS 26 (2026), Article A58, Theorem 1
(`integers-2026-A58-thm-1`). -/
public theorem not_isMSTDSet_union_two_ap (a b d₁ d₂ : ℝ) (m₁ m₂ : ℕ) (hd₁ : 0 < d₁)
    (hd₂ : 0 < d₂)
    (hlt : a + m₁ * d₁ < b) :
    ¬ IsMSTDSet (realAPSet a m₁ d₁ ∪ realAPSet b m₂ d₂) := by
  by_cases hm₁ : m₁ = 0
  · subst m₁
    rw [realAPSet_zero, ← realAPSet_zero a d₂]
    exact not_isMSTDSet_separated_ordered a b d₂ d₂ 0 m₂ hd₂ le_rfl (Or.inr rfl)
      (by simpa using hlt)
  rcases le_or_gt d₁ d₂ with hstep | hstep
  · exact not_isMSTDSet_separated_ordered a b d₁ d₂ m₁ m₂ hd₁ hstep (Or.inl (by omega)) hlt
  · by_cases hm₂ : m₂ = 0
    · subst m₂
      rw [realAPSet_zero, ← realAPSet_zero b d₁]
      exact not_isMSTDSet_separated_ordered a b d₁ d₁ m₁ 0 hd₁ le_rfl (Or.inr rfl) hlt
    -- Reflect across zero and exchange the progressions so the smaller step comes first.
    have h := isMSTDSet_image_affine_iff (realAPSet a m₁ d₁ ∪ realAPSet b m₂ d₂)
      (-1) 0 (by norm_num)
    rw [Finset.image_union, image_affine_realAPSet, image_affine_realAPSet] at h
    simp only [neg_mul, one_mul, add_zero, realAPSet_neg_step] at h
    rw [Finset.union_comm] at h
    exact (not_congr h).mp (not_isMSTDSet_separated_ordered _ _ _ _ _ _ hd₂ hstep.le
      (Or.inl (by omega)) (by linarith))

/-- For natural numbers $n \ge 1$, $m$, $s$, $p$, $q$ with $0 < p < q$, and real numbers
$x > n - 1$ and $d = s + p/q$, the set $I_n \cup J(x, m, d)$ is not an MSTD set. -/
private theorem not_isMSTDSet_intervalAP_real_rat_step {n m s p q : ℕ} {x d : ℝ} (hn : 1 ≤ n)
    (hp : 0 < p) (hpq : p < q) (hd : d = s + (p : ℝ) / q) (hx : (n : ℝ) - 1 < x) :
    ¬ IsMSTDSet (realIntervalSet n ∪ realAPSet x m d) := by
  have hq : 0 < q := hp.trans hpq
  have hd₀ : 0 < d := by rw [hd]; positivity
  have hI : realAPSet 0 (n - 1) 1 = realIntervalSet n := by
    rw [realAPSet_zero_start_one_step, Nat.sub_add_cancel hn]
  rw [← hI]
  apply not_isMSTDSet_union_two_ap 0 x 1 d (n - 1) m zero_lt_one hd₀
  simpa only [Nat.cast_sub hn, Nat.cast_one, mul_one, zero_add] using hx

/-- **An interval and a later rational-step progression with an integer term are not MSTD.** Let
$n \ge 3$ and $m$ be natural numbers, let $x > n - 1$ be a real number that is not a natural
number, and let $d = s + p/q$, where $s, p, q$ are natural numbers with $0 < p < q$ and
$\gcd(p, q) = 1$. Suppose that $x + jd$ is a natural number for some natural number $j$ with
$1 \le j \le q - 1$, and that either $2 \le m \le q - 1$, or $m \ge q$ and $qd > n - 1$. Write
$I_n = \{0, 1, \dots, n - 1\}$ and $J(x, m, d) = \{x + id : i = 0, 1, \dots, m\}$. Then
$I_n \cup J(x, m, d)$ is not an MSTD set.

Source: Manish Kumar, Mohan, and Ram Krishna Pandey, *The Union of Two Arithmetic Progressions
with Different Common Differences Is Not an MSTD Set*, INTEGERS 26 (2026), Article A58, Lemma 12
(`integers-2026-A58-lem-12`). -/
public theorem not_isMSTDSet_intervalAP_real_rat_diff_of_exists_nat (n m : ℕ) (x d : ℝ)
    (hn : 3 ≤ n) (hxN : x ∉ Set.range ((↑) : ℕ → ℝ))
    (s p q : ℕ) (hp : 0 < p) (hpq : p < q) (hcop : Nat.Coprime p q)
    (hd : d = s + (p : ℝ) / q)
    (hx : (n : ℝ) - 1 < x) (hnat : ∃ j, 1 ≤ j ∧ j ≤ q - 1 ∧ x + j * d ∈ Set.range ((↑) : ℕ → ℝ))
    (hm : (2 ≤ m ∧ m ≤ q - 1) ∨ (q ≤ m ∧ (n : ℝ) - 1 < q * d)) :
    ¬ IsMSTDSet (realIntervalSet n ∪ realAPSet x m d) := by
  -- Separation already suffices; keep the other hypotheses to state Lemma 12 verbatim.
  have _ := And.intro hxN (And.intro hcop (And.intro hnat hm))
  exact not_isMSTDSet_intervalAP_real_rat_step (by omega) hp hpq hd hx

/-- **An interval and a later progression with non-integer start and small step are not MSTD.**
Let $n \ge 3$ and $m$ be natural numbers, let $x > n - 1$ be a real number that is not a natural
number, and let $d = s + p/q$, where $s, p, q$ are natural numbers with $0 < p < q$ and
$\gcd(p, q) = 1$. Suppose that $m \ge q$ and $qd \le n - 1$. Write
$I_n = \{0, 1, \dots, n - 1\}$ and $J(x, m, d) = \{x + id : i = 0, 1, \dots, m\}$. Then
$I_n \cup J(x, m, d)$ is not an MSTD set.

Source: Manish Kumar, Mohan, and Ram Krishna Pandey, *The Union of Two Arithmetic Progressions
with Different Common Differences Is Not an MSTD Set*, INTEGERS 26 (2026), Article A58, Lemma 13
(`integers-2026-A58-lem-13`). -/
public theorem not_isMSTDSet_intervalAP_real_rat_diff_of_le (n m : ℕ) (x d : ℝ) (hn : 3 ≤ n)
    (hxN : x ∉ Set.range ((↑) : ℕ → ℝ))
    (s p q : ℕ) (hp : 0 < p) (hpq : p < q) (hcop : Nat.Coprime p q)
    (hd : d = s + (p : ℝ) / q)
    (hqd : q * d ≤ (n : ℝ) - 1) (hx : (n : ℝ) - 1 < x) (hm : q ≤ m) :
    ¬ IsMSTDSet (realIntervalSet n ∪ realAPSet x m d) := by
  -- Separation suffices; the other assumptions retain the statement of Lemma 13.
  have _ := And.intro hxN (And.intro hcop (And.intro hqd hm))
  exact not_isMSTDSet_intervalAP_real_rat_step (by omega) hp hpq hd hx

end MetaMathlibExt
