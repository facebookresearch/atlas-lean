/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.GroupWithZero.Units.Equiv
import Mathlib.Tactic

/-!
# Cyclic gaps determine minima under affine permutations

Sources: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5, Construction 3.23 and Proposition 3.24, p. 65, for the affine construction and its
pairwise independent outputs (there with all slopes; here nonzero slopes give permutations);
A. Z. Broder, M. Charikar, A. M. Frieze and M. Mitzenmacher, "Min-wise independent
permutations", STOC 1998, §4, proof of Theorem 11 and Theorem 12 (not read; unverified), and
T. Bohman, C. Cooper and A. Frieze, "Min-wise independent linear permutations", *Electron. J.
Combin.* 7 (2000), #R26, §2, eqs. (3)–(4) (not read; unverified), for minima under this family
and the cyclic gap law.
-/

open Finset Equiv

namespace MathlibExt.Probability.AffineMinimumGaps

variable {p : ℕ} [Fact p.Prime]

/-- **Affine permutation.** On the prime field of order $p$, take a nonzero slope $a$ and
an arbitrary offset $b$. Ranking inputs uses the canonical integer residues of their images.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2, Construction 3.23, p. 65, defines affine functions with all slopes. Here the zero slope
is excluded to avoid ties between distinct input ranks. -/
@[expose] public def affine (a : (ZMod p)ˣ) (b : ZMod p) : Perm (ZMod p) :=
  (Equiv.mulLeft₀ (a : ZMod p) a.ne_zero).trans (Equiv.addRight b)

private theorem app (a : (ZMod p)ˣ) (b x : ZMod p) : affine a b x = (a : ZMod p) * x + b := rfl

/-- **Affine minhash.** For a nonempty subset $T$ of the prime field, return the actual
member whose image has the smallest canonical residue, not the smallest field element of
$T$ before permutation. The inverse affine map converts the least rank back to its key.

Sources: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2, Construction 3.23, p. 65, for the affine maps; A. Z. Broder, M. Charikar, A. M. Frieze
and M. Mitzenmacher, "Min-wise independent permutations", STOC 1998, §4 (not read; unverified),
for the minimum of a set under this family. -/
@[expose] public def winner (a : (ZMod p)ˣ) (b : ZMod p) (T : Finset (ZMod p)) (h : T.Nonempty) :=
  let r (x : ZMod p) := (affine a b x).val
  (affine a b).symm (((T.image r).min' (h.image r) : ℕ) : ZMod p)

private theorem spec (a : (ZMod p)ˣ) (b : ZMod p) (T : Finset (ZMod p)) (h : T.Nonempty) :
    winner a b T h ∈ T ∧ ∀ y ∈ T, (affine a b (winner a b T h)).val ≤ (affine a b y).val := by
  let r (x : ZMod p) := (affine a b x).val
  obtain ⟨x, hx, he⟩ := mem_image.mp ((T.image r).min'_mem (h.image r))
  have hw : winner a b T h = x := by simp [winner, ← he, r]
  rw [hw]; refine ⟨hx, fun y hy ↦ ?_⟩
  exact he.trans_le ((T.image r).min'_le _ (mem_image_of_mem _ hy))

private theorem win_iff (a : (ZMod p)ˣ) (b : ZMod p) {T : Finset (ZMod p)} (h : T.Nonempty)
    {x : ZMod p} (hx : x ∈ T) : winner a b T h = x ↔ ∀ y ∈ T,
      (affine a b x).val ≤ (affine a b y).val := by
  have hw := spec a b T h; constructor
  · rintro rfl; exact hw.2
  · intro hm
    exact (affine a b).injective ((ZMod.val_injective p) (le_antisymm (hw.2 _ hx) (hm _ hw.1)))

/-- **Length of the preceding cyclic gap.** For $x∈T$, take the least positive backward
distance from $ax$ to another point of $aT$, using canonical residues modulo $p$. Including
$p$ as a candidate makes the singleton gap exactly $p$. The definition does not use the offset.

Sources: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2, Construction 3.23, p. 65, for the affine maps; T. Bohman, C. Cooper and A. Frieze,
"Min-wise independent linear permutations", *Electron. J. Combin.* 7 (2000), #R26, §2,
eqs. (3)–(4) (not read; unverified), and A. Z. Broder, M. Charikar, A. M. Frieze and
M. Mitzenmacher, "Min-wise independent permutations", STOC 1998, §4, proof of
Theorem 11 (not read; unverified), for these cyclic gaps. -/
@[expose] public def gap (a : (ZMod p)ˣ) (T : Finset (ZMod p)) (x : ZMod p) : ℕ :=
  (insert p ((T.erase x).image fun y ↦ ((a : ZMod p) * (x - y)).val)).min' (insert_nonempty ..)

private theorem before {u v : ZMod p} (hne : u ≠ v) : u.val ≤ v.val ↔ u.val < (u - v).val := by
  by_cases h : v.val ≤ u.val
  · rw [ZMod.val_sub h]; have hu : u.val ≠ v.val := (ZMod.val_injective p).ne hne; omega
  · rw [← neg_sub v u, ZMod.neg_val, ite_eq_right (sub_ne_zero.mpr hne.symm),
      ZMod.val_sub (by omega)]
    have := ZMod.val_lt v; omega

/-- **Winning offsets form one cyclic interval.** Fix $x$ in a nonempty set $T$ of prime
field elements and a unit slope $a$. The affine permutation with offset $b$ chooses $x$ if
and only if the shifted residue $ax+b$ lies strictly below the preceding gap at $ax$.

Sources: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2, Construction 3.23, p. 65, for the affine maps; T. Bohman, C. Cooper and A. Frieze,
"Min-wise independent linear permutations", *Electron. J. Combin.* 7 (2000), #R26, §2,
eqs. (3)–(4) (not read; unverified), and A. Z. Broder, M. Charikar, A. M. Frieze and
M. Mitzenmacher, "Min-wise independent permutations", STOC 1998, §4, proof of
Theorem 11 (not read; unverified), for this interval criterion. -/
public theorem interval (a : (ZMod p)ˣ) (b : ZMod p) {T : Finset (ZMod p)} {x : ZMod p}
    (hx : x ∈ T) : winner a b T ⟨x, hx⟩ = x ↔ (affine a b x).val < gap a T x := by
  rw [win_iff a b (show T.Nonempty from ⟨x, hx⟩) hx, gap, lt_min'_iff]; constructor
  · intro h j hj; rcases mem_insert.mp hj with rfl | hj
    · exact ZMod.val_lt _
    · obtain ⟨y, hy, rfl⟩ := mem_image.mp hj; obtain ⟨hn, hy⟩ := mem_erase.mp hy
      have hb := (before ((affine a b).injective.ne hn.symm)).mp (h y hy)
      simpa only [app, add_sub_add_right_eq_sub, mul_sub] using hb
  · intro h y hy; by_cases he : y = x
    · subst y; rfl
    · apply (before ((affine a b).injective.ne (Ne.symm he))).mpr
      simpa only [app, add_sub_add_right_eq_sub, mul_sub] using
        h _ (mem_insert_of_mem (mem_image_of_mem _ (mem_erase.mpr ⟨he, hy⟩)))

/-- **Exact conditional minimum probability.** At fixed nonzero slope $a$, exactly
$g_a(T,x)$ of the $p$ offsets choose $x∈T$. Thus its conditional probability is $g_a(T,x)/p$.

Sources: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2, Construction 3.23, p. 65, for the affine maps with uniform offsets; T. Bohman, C. Cooper
and A. Frieze, "Min-wise independent linear permutations", *Electron. J. Combin.* 7 (2000),
#R26, §2, eqs. (3)–(4) (not read; unverified), and A. Z. Broder, M. Charikar, A. M. Frieze and
M. Mitzenmacher, "Min-wise independent permutations", STOC 1998, §4, proof of
Theorem 11 (not read; unverified), for the gap count at each fixed slope. -/
public theorem offset_law (a : (ZMod p)ˣ) {T : Finset (ZMod p)} {x : ZMod p} (hx : x ∈ T) :
    let C := (univ.filter fun b ↦ winner a b T ⟨x, hx⟩ = x).card
    C = gap a T x ∧ (C : ℚ) / Fintype.card (ZMod p) = (gap a T x : ℚ) / p := by
  intro C
  have hg : gap a T x ≤ p := min'_le _ _ (mem_insert_self ..)
  have H : C = (range (gap a T x)).card := by
    apply card_bij (fun b _ ↦ (affine a b x).val)
    · intro b hb; exact mem_range.mpr ((interval a b hx).mp (mem_filter.mp hb).2)
    · intro b _ c _ he; have eqn := ZMod.val_injective p he
      exact add_left_cancel (show (a : ZMod p) * x + b = (a : ZMod p) * x + c from eqn)
    · intro j hj; have hjp := (mem_range.mp hj).trans_le hg
      let b : ZMod p := (j : ZMod p) - (a : ZMod p) * x
      have he : (affine a b x).val = j := by simp [app, b, ZMod.val_natCast_of_lt hjp]
      exact ⟨b, mem_filter.mpr ⟨mem_univ _, (interval a b hx).mpr (he ▸ mem_range.mp hj)⟩, he⟩
  rw [card_range] at H; exact ⟨H, by rw [H, ZMod.card]⟩

/-- **Agreement of two minima is an intersection event for the union.** For two nonempty
sets in a prime field and any unit slope and offset, their selected keys agree exactly when
the selected key of their union belongs to both. This identity does not assume minwise sampling.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2, Proposition 3.24, p. 65, gives fixed pair marginals. Here the event is identified using
the strict ordering supplied by each realized permutation. -/
public theorem agree_iff (a : (ZMod p)ˣ) (b : ZMod p) (A B : Finset (ZMod p))
    (hA : A.Nonempty) (hB : B.Nonempty) : winner a b A hA = winner a b B hB ↔
    winner a b (A ∪ B) (hA.mono subset_union_left) ∈ A ∩ B := by
  let u := winner a b (A ∪ B) (hA.mono subset_union_left)
  have su := spec a b (A ∪ B) (hA.mono subset_union_left)
  have sA := spec a b A hA; have sB := spec a b B hB
  constructor
  · intro h; have he : u = winner a b A hA := by
              apply (win_iff _ _ _ (mem_union_left B sA.1)).mpr
              intro y hy; rcases mem_union.mp hy with ha | hb
              · exact sA.2 y ha
              · rw [h]; exact sB.2 y hb
    change u ∈ A ∩ B; rw [he]; exact mem_inter.mpr ⟨sA.1, h ▸ sB.1⟩
  · intro hu; obtain ⟨ha, hb⟩ := mem_inter.mp hu
    exact ((win_iff _ _ _ ha).mpr (fun y hy ↦ su.2 y (mem_union_left _ hy))).trans
      ((win_iff _ _ _ hb).mpr (fun y hy ↦ su.2 y (mem_union_right _ hy))).symm

/-- **Affine minhash collision law.** Sample a unit slope and an offset uniformly over the
prime field. For nonempty sets $A,B$, the number of agreeing seeds is the sum, over all
slopes and all $x∈A∩B$, of the preceding gap at $ax$ in $a(A∪B)$. Divide by $p(p-1)$ for
the probability. Genuine minwise sampling would give each union member the same winning mass.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2, Proposition 3.24, p. 65, gives independent outputs for all slopes. This gap-weighted
intersection law for unit slopes is established separately. -/
public theorem collision (A B : Finset (ZMod p)) (hA : A.Nonempty) (hB : B.Nonempty) :
    let C := (univ.filter fun s : (ZMod p)ˣ × ZMod p ↦
      winner s.1 s.2 A hA = winner s.1 s.2 B hB).card
    let G := ∑ a : (ZMod p)ˣ, ∑ x ∈ A ∩ B, gap a (A ∪ B) x
    C = G ∧ (C : ℚ) / Fintype.card ((ZMod p)ˣ × ZMod p) = (G : ℚ) / (p * (p - 1)) := by
  intro C G; have count : C = G := by
    rw [show C = ∑ a : (ZMod p)ˣ, (univ.filter fun b ↦ winner a b A hA = winner a b B hB).card by
          simp only [C, card_filter, Fintype.sum_prod_type]]
    apply Finset.sum_congr rfl; intro a _
    simp_rw [agree_iff, ← sum_card_fiberwise_eq_card_filter]
    apply Finset.sum_congr rfl; intro x hx
    exact (offset_law a (mem_union_left B (mem_inter.mp hx).1)).1
  exact ⟨count, by rw [count, Fintype.card_prod, ZMod.card, ZMod.card_units, Nat.cast_mul,
    Nat.cast_sub (show 1 ≤ p from Nat.Prime.pos Fact.out), Nat.cast_one, mul_comm]⟩

/-- **Deviation from Jaccard.** For nonempty subsets $A,B$ of the prime field, the
collision probability minus $|A∩B|/|A∪B|$ is the sum over their common keys of individual
biases: the slope-averaged gap probability minus $1/|A∪B|$. In particular, the deviation
is zero exactly when these biases sum to zero.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2, Proposition 3.24, p. 65, gives a pair law, not uniform minima. This identity separates
those requirements for the nonzero-slope family. -/
public theorem bias (A B : Finset (ZMod p)) (hA : A.Nonempty) (hB : B.Nonempty) :
    let U := A ∪ B
    let I := A ∩ B
    let C := (univ.filter fun s : (ZMod p)ˣ × ZMod p ↦
      winner s.1 s.2 A hA = winner s.1 s.2 B hB).card
    (C : ℚ) / Fintype.card ((ZMod p)ˣ × ZMod p) - (I.card : ℚ) / U.card =
      ∑ x ∈ I, (((∑ a : (ZMod p)ˣ, gap a U x : ℕ) : ℚ) / (p * (p - 1)) - 1 / U.card) := by
  intro U I C; rw [(collision A B hA hB).2, sum_comm, Nat.cast_sum, sum_sub_distrib, sum_div]
  simp [I, U, div_eq_mul_inv]

/-- **Fixed-slope gaps partition all offsets.** For any nonempty subset of a prime field,
the preceding gaps in its slope-scaled image add to $p$, not to the number of keys. This
also verifies normalization of the conditional minimum law.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2, Construction 3.23, p. 65, uses additive offsets. Here the offsets partition by their
unique winning key, giving the cyclic gap identity. -/
public theorem total_gap (a : (ZMod p)ˣ) (T : Finset (ZMod p)) (ht : T.Nonempty) :
    ∑ x ∈ T, gap a T x = p := by
  calc _ = ∑ x ∈ T, (univ.filter fun b ↦ winner a b T ht = x).card :=
             Finset.sum_congr rfl fun x hx ↦ (offset_law a hx).1.symm
       _ = _ := by rw [sum_card_fiberwise_eq_card_filter]; simp [(spec a _ T ht).1, ZMod.card]

/-- **Two distinct prescribed images identify exactly one affine seed.** For two distinct
keys and two distinct targets in a prime field, interpolation gives a unit slope and a unique
offset. Hence all ordered noncollision pairs are equiprobable, even when minima are biased.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2, Proposition 3.24, p. 65, solves two prescribed images allowing equal targets and slope
zero. Here distinct targets give a permutation seed. -/
public theorem pair_uniform {x y u v : ZMod p} (h : x ≠ y) (hv : u ≠ v) :
    ∃! s : (ZMod p)ˣ × ZMod p, affine s.1 s.2 x = u ∧ affine s.1 s.2 y = v := by
  let a := (v - u) / (y - x)
  have hn : y - x ≠ 0 := sub_ne_zero.mpr h.symm
  have ha : a ≠ 0 := div_ne_zero (sub_ne_zero.mpr hv.symm) hn
  refine ⟨(Units.mk0 a ha, u - a * x), ⟨by simp [app], ?_⟩, ?_⟩
  · change a * y + (u - a * x) = v; dsimp [a]; field_simp; ring
  · rintro ⟨c, d⟩ ⟨hx, hy⟩; change (c : ZMod p) * x + d = u at hx
    change (c : ZMod p) * y + d = v at hy
    have hc : (c : ZMod p) = a := (eq_div_iff hn).mpr (by rw [← hx, ← hy]; ring)
    exact Prod.ext (Units.ext hc) (by change d = u - a * x; rw [← hx, hc]; ring)

private theorem midpoint_gap (a : (ZMod p)ˣ) :
    gap a {(-1 : ZMod p), 0, 1} 0 = min (a : ZMod p).val (p - (a : ZMod p).val) := by
  have he : ({(-1 : ZMod p), 0, 1} : Finset (ZMod p)).erase 0 = {-1, 1} := by ext; simp; grind
  unfold gap; simp only [he, image_insert, image_singleton, zero_sub, mul_one, mul_neg,
    ZMod.neg_val, ite_eq_right a.ne_zero]
  rw [min'_insert _ _ (insert_nonempty ..), min'_insert _ _ (singleton_nonempty _), min'_singleton]
  rw [ite_eq_right (neg_ne_zero.mpr a.ne_zero)]
  have := ZMod.val_lt (a : ZMod p); omega

private theorem triangle (m : ℕ) :
    (∑ i ∈ range (2 * m), min (i + 1) (2 * m + 1 - (i + 1))) = m * (m + 1) := by
  rw [two_mul, sum_range_add]
  have h1 : (∑ i ∈ range m, min (i + 1) (m + m + 1 - (i + 1))) = ∑ i ∈ range m, (i + 1) := by
    apply Finset.sum_congr rfl; intro i hi; have := mem_range.mp hi; omega
  have h2 : (∑ i ∈ range m, min (m + i + 1) (m + m + 1 - (m + i + 1))) =
      ∑ i ∈ range m, (m - 1 - i + 1) := by
    apply Finset.sum_congr rfl; intro i hi; have := mem_range.mp hi; omega
  rw [h1, h2, sum_range_reflect (fun i ↦ i + 1), sum_add_distrib, sum_const, card_range,
    nsmul_eq_mul]
  have hh := sum_range_id_mul_two m; cases m <;> simp_all; nlinarith

/-- **Bias at the center of a three-term progression.** For an odd prime $p=2m+1$, let
$T=\{-1,0,1\}$. Its middle key $0$ wins for exactly $m(m+1)$ of the $p(p-1)$ affine seeds.
The count sums the shorter of the two opposite arcs at each unit slope; after division the
probability is $(p+1)/(4p)$, not $1/3$ unless $p=3$.

Sources: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2, Construction 3.23, p. 65, for the affine maps; A. Z. Broder, M. Charikar, A. M. Frieze
and M. Mitzenmacher, "Min-wise independent permutations", STOC 1998, §4, Theorem 12 and its
proof (not read; unverified), for this setting: a symmetric progression with middle key $0$,
counted by the shorter of the two arcs. -/
public theorem middle (m : ℕ) (hp : p = 2 * m + 1) :
    let T : Finset (ZMod p) := {-1, 0, 1}
    let N := (univ.filter fun s : (ZMod p)ˣ × ZMod p ↦
      winner s.1 s.2 T (insert_nonempty ..) = 0).card
    N = m * (m + 1) ∧ (N : ℚ) / Fintype.card ((ZMod p)ˣ × ZMod p) = (p + 1) / (4 * p) := by
  intro T N
  have hx : (0 : ZMod p) ∈ T := by simp [T]
  have hsum : N = ∑ a : (ZMod p)ˣ, gap a T 0 := by
    calc _ = ∑ a : (ZMod p)ˣ, (univ.filter fun b ↦ winner a b T (insert_nonempty ..) = 0).card := by
               simp only [N, card_filter, Fintype.sum_prod_type]
         _ = _ := Finset.sum_congr rfl fun a _ ↦ (offset_law a hx).1
  have hn : N = m * (m + 1) := by
    rw [hsum, ← triangle]; apply sum_bij (fun (a : (ZMod p)ˣ) _ ↦ (a : ZMod p).val - 1)
    · intro a _; have := ZMod.val_lt (a : ZMod p)
      have ha := mt (ZMod.val_eq_zero _).mp a.ne_zero; rw [mem_range]; omega
    · intro a _ b _ hab; apply Units.ext; apply ZMod.val_injective p
      have ha := mt (ZMod.val_eq_zero _).mp a.ne_zero
      have hb := mt (ZMod.val_eq_zero _).mp b.ne_zero
      omega
    · intro j hj; have hjp : j + 1 < p := by have := mem_range.mp hj; omega
      let z := ((j + 1 : ℕ) : ZMod p)
      have hz : z.val = j + 1 := ZMod.val_natCast_of_lt hjp
      have ha : z ≠ 0 := fun he ↦ Nat.succ_ne_zero j (hz.symm.trans ((ZMod.val_eq_zero _).mpr he))
      exact ⟨Units.mk0 z ha, mem_univ _, by change z.val - 1 = j; omega⟩
    · intro a _; rw [midpoint_gap]; have ha := mt (ZMod.val_eq_zero _).mp a.ne_zero; omega
  have hm : m ≠ 0 := by have := (Fact.out : Nat.Prime p).one_lt; omega
  refine ⟨hn, ?_⟩; rw [hn, Fintype.card_prod, ZMod.card_units, ZMod.card, hp]
  simp only [Nat.add_sub_cancel, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  field_simp; ring

/-- **Strictly below Jaccard at every prime larger than three.** In $\mathbb F_p$ with $p>3$
use $A=\{-1,0\}$ and $B=\{0,1\}$. Their affine minhash agreement probability is
$(p+1)/(4p)$, and this is strictly less than their Jaccard similarity $|A∩B|/|A∪B|$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2, Proposition 3.24, p. 65, analyzes two fixed inputs, not ordered minima. This family of
biased two-set comparisons follows from the central gap count. -/
public theorem below_jaccard (hp : 3 < p) :
    let A : Finset (ZMod p) := {-1, 0}
    let B : Finset (ZMod p) := {0, 1}
    let C := (univ.filter fun s : (ZMod p)ˣ × ZMod p ↦
      winner s.1 s.2 A (insert_nonempty ..) = winner s.1 s.2 B (insert_nonempty ..)).card
    (C : ℚ) / Fintype.card ((ZMod p)ˣ × ZMod p) = (p + 1) / (4 * p) ∧
    (p + 1 : ℚ) / (4 * p) < ((A ∩ B).card : ℚ) / (A ∪ B).card := by
  intro A B C; let T : Finset (ZMod p) := {-1, 0, 1}
  have hn : (-1 : ZMod p) ≠ 1 := by
    intro hh; have hz : (2 : ZMod p) = 0 := by linear_combination -hh
    have hd := (ZMod.natCast_eq_zero_iff 2 p).mp hz
    have := Nat.le_of_dvd (by decide : 0 < 2) hd; omega
  have hu : A ∪ B = T := by ext; simp [T, A, B]
  have hi : A ∩ B = {0} := by ext; simp [A, B]; grind
  obtain ⟨m, hm⟩ := (Fact.out : Nat.Prime p).odd_of_ne_two (by omega)
  have hc : C = (univ.filter fun s : (ZMod p)ˣ × ZMod p ↦
      winner s.1 s.2 T (insert_nonempty ..) = 0).card := by
    dsimp only [C]; apply congrArg Finset.card; ext s
    simp only [mem_filter, mem_univ, true_and, agree_iff, hi, mem_singleton]; simp [hu]
  rw [hc, hi, hu]; refine ⟨(middle m (by omega)).2, ?_⟩
  have h3 : T.card = 3 := by simp [T, hn]
  rw [h3, card_singleton]; have hh : (3 : ℚ) < p := by exact_mod_cast hp
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]; push_cast; linarith

end MathlibExt.Probability.AffineMinimumGaps
