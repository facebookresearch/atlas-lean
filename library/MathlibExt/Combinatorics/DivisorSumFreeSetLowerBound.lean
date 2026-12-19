/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.Divisors
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Index
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathlibExt.Combinatorics.Additive.Freiman
import MathlibExt.Combinatorics.Additive.HamidouneAtom

/-!
# Divisor-sum-free sets (Erdős Problem 131)

We refute the proposed lower bound by finding a fixed natural number `D` such that, for
arbitrarily large powers of two `p`, every divisor-sum-free subset of `[1, p^(2D+9)]` has at
most `p^(D+4)` elements. This gives exponent `(D+4)/(2D+9) < 1/2` without needing the sharp
bound on non-averaging sets.

* Reduce the other elements modulo the largest element. No nonempty subset sums to zero.
  If the unused elements generate every residue in a small number of additions, greedy
  selection rapidly doubles the number of subset sums. Two disjoint collections covering
  more than half the residues each can cancel a reserved element. Descending to subgroups
  when necessary, we use Hamidoune's bound to find a large set with a small `p`-fold sumset.
* Lift back to integers, losing only a factor `p + 1`. At some dyadic scale the sumset
  has bounded doubling, so Freiman's theorem puts the reserve inside a box of bounded
  dimension and controlled volume. One long coordinate has a dense segment.
* On that segment, pigeonhole pairs having the same difference and residue. A two-stage
  approximation balances distinct terms on opposite sides of a centre. Switching pair
  endpoints repairs the remaining error exactly, giving an average and hence divisibility.

The greedy growth and box-fibre ideas are inspired by Conlon, Fox and Pham; the argument
here uses the extra divisibility hypothesis instead of their homogeneous structure theorem.
For related arguments in this library see the disjoint blocks in
`MathlibExt.Combinatorics.ZeroSubsetSumSqrtErdosProblem540` and the pairs with a common
spacing in `MathlibExt.NumberTheory.AvoidedSubsetSum`.

## References

* [D. Conlon, J. Fox and H. T. Pham, *Homogeneous structures in subset sums and non-averaging
  sets* (§§1.1–1.2 and 6, pp. 3–5 and 31–33)][conlon2023homogeneous].
* [H. T. Pham and D. Zakharov, *Sharp bound for the Erdős–Straus non-averaging set problem*
  (Theorem 1, p. 2)][pham2025nonaveraging].
-/

@[expose] public section

namespace MathlibExt.Combinatorics.DivisorSumFreeSetLowerBoundWanted

/-! Problem statement adapted from the UnsolvedMath dataset (ulamai/UnsolvedMath v1.8.0, record
`EP-131`), CC BY 4.0. -/

/-- **Divisor-sum-free sets.** A finite set $S$ of natural numbers is divisor-sum-free if no
element $x \in S$ divides the sum of the elements of any nonempty subset of $S \setminus \{x\}$. -/
def IsDivisorSumFree (S : Finset Nat) : Prop :=
  ∀ x ∈ S, ∀ T ∈ (S.erase x).powerset, T.Nonempty → ¬ (x ∣ T.sum id)

/-- **Erdős Problem 131: large divisor-sum-free sets.** The proposition that for every real
$\varepsilon > 0$ there is a natural number $N_0$ such that for every natural number $N \ge 1$ with
$N \ge N_0$ there is a set $S \subseteq \{1, \dots, N\}$ with $|S| > N^{1/2 - \varepsilon}$ that is
divisor-sum-free: no element $x \in S$ divides the sum of the elements of any nonempty subset of
$S \setminus \{x\}$. -/
def conjecture : Prop :=
  ∀ ε : Real, 0 < ε →
    ∃ N₀ : Nat, ∀ N : Nat, N₀ ≤ N → 1 ≤ N →
      ∃ S : Finset Nat, (∀ x ∈ S, 1 ≤ x ∧ x ≤ N) ∧
        IsDivisorSumFree S ∧
          (S.card : Real) > (N : Real) ^ ((1 / 2 : Real) - ε)

open Finset
open scoped Pointwise

/-! ## From zero-sum avoidance to a small repeated sumset -/

section Group

variable {G : Type} [AddCommGroup G] [DecidableEq G]

/-- Subset sums indexed by the original integers, so reductions need not be injective. -/
private def sums (f : ℤ → G) (A : Finset ℤ) : Finset G :=
  A.powerset.image fun U => ∑ a ∈ U, f a

private lemma mem_sums {f : ℤ → G} {A : Finset ℤ} {g : G} :
    g ∈ sums f A ↔ ∃ U ⊆ A, ∑ a ∈ U, f a = g := by
  simp only [sums, mem_image, mem_powerset]

/-- Count the points leaving a set under a translation. -/
private def exits (P : Finset G) (u : G) : ℕ := #{a ∈ P | a + u ∉ P}

private lemma exits_add (P : Finset G) (u v : G) :
    exits P (u + v) ≤ exits P u + exits P v := by
  let E := fun w => P.filter fun a => a + w ∉ P
  have h : E (u + v) ⊆ E u ∪ (E v).image (· - u) := by
    intro a ha
    obtain ⟨ha, hn⟩ := mem_filter.mp ha
    by_cases h : a + u ∈ P
    · exact mem_union_right _ (mem_image.mpr ⟨a + u, mem_filter.mpr ⟨h, by simpa [add_assoc]⟩,
        add_sub_cancel_right ..⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨ha, h⟩)
  exact (card_le_card h).trans ((card_union_le ..).trans (Nat.add_le_add_left card_image_le _))

variable [Fintype G]

private lemma exits_average {P : Finset G} (hP : 2 * #P ≤ Fintype.card G) :
    ∃ u : G, #P ≤ 2 * exits P u := by
  have total : ∑ u, exits P u = #P * (Fintype.card G - #P) := by
    simp only [exits, card_filter]
    rw [sum_comm]
    have ht (a : G) : (∑ u : G, if a + u ∉ P then 1 else 0 : ℕ) = Fintype.card G - #P := by
      refine (Fintype.sum_equiv (Equiv.addLeft a) _ (fun u => if u ∉ P then 1 else (0 : ℕ))
        (fun _ => rfl)).trans ?_
      rw [← card_filter, ← sdiff_eq_filter, card_sdiff_of_subset (subset_univ P), card_univ]
    simp only [ht, sum_const, smul_eq_mul]
  by_contra! h
  have hh := sum_lt_sum_of_nonempty (univ_nonempty (α := G)) (fun u _ => h u)
  rw [← mul_sum, total, sum_const, card_univ, smul_eq_mul] at hh
  have := Nat.mul_le_mul_left #P (show Fintype.card G ≤ 2 * (Fintype.card G - #P) by omega)
  nlinarith only [hh, this]

private lemma greedy_step {A B : Finset ℤ} {f : ℤ → G} {k : ℕ}
    (hs : 2 * #(sums f B) ≤ Fintype.card G)
    (hfull : k • insert 0 ((A \ B).image f) = univ) :
    ∃ a ∈ A \ B, #(sums f B) ≤ 2 * k * (#(sums f (insert a B)) - #(sums f B)) := by
  let P := sums f B
  have hp : 0 < #P := card_pos.mpr ⟨0, mem_sums.mpr ⟨∅, empty_subset _, sum_empty⟩⟩
  obtain ⟨u, hu⟩ := exits_average hs
  let R := insert 0 ((A \ B).image f)
  obtain ⟨v, hv, hmax⟩ := exists_max_image R (exits P) ⟨0, mem_insert_self ..⟩
  have hb (n : ℕ) : ∀ w ∈ n • R, exits P w ≤ n * exits P v := by
    induction n with
    | zero => simp [exits]
    | succ n ih =>
      intro w hw
      rw [succ_nsmul] at hw
      obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.mp hw
      rw [Nat.succ_mul]
      exact (exits_add _ _ _).trans (Nat.add_le_add (ih x hx) (hmax y hy))
  have he : #P ≤ 2 * k * exits P v := by
    rw [Nat.mul_assoc]
    exact hu.trans (Nat.mul_le_mul_left _ (hb k u (hfull.symm ▸ mem_univ u)))
  rcases mem_insert.mp hv with rfl | hv
  · have hz : exits P 0 = 0 := by
      simp [exits, filter_eq_empty_iff]
    rw [hz, Nat.mul_zero] at he
    omega
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hv
  refine ⟨a, ha, he.trans (Nat.mul_le_mul_left _ ?_)⟩
  have hsub : P ⊆ sums f (insert a B) := by
    intro g hg
    obtain ⟨U, hU, rfl⟩ := mem_sums.mp hg
    exact mem_sums.mpr ⟨_, hU.trans (subset_insert ..), rfl⟩
  rw [← card_sdiff_of_subset hsub]
  apply card_le_card_of_injOn (fun z => z + f a)
  · intro z hz
    obtain ⟨hz, hn⟩ := mem_filter.mp hz
    obtain ⟨U, hU, rfl⟩ := mem_sums.mp hz
    have hna : a ∉ U := fun h => (mem_sdiff.mp ha).2 (hU h)
    exact mem_sdiff.mpr ⟨mem_sums.mpr ⟨insert a U, insert_subset_insert a hU, by
      rw [sum_insert hna, add_comm]⟩, hn⟩
  · exact (add_left_injective _).injOn

-- In `2k` steps the number of sums at least doubles, unless it already passes half.
private lemma greedy_block {A : Finset ℤ} {f : ℤ → G} {k n : ℕ} (hk : 0 < k)
    (hn : Fintype.card G < 2 ^ n)
    (hfull : ∀ B ⊆ A, #B ≤ n * (2 * k) → k • insert 0 ((A \ B).image f) = univ) :
    ∃ B ⊆ A, #B ≤ n * (2 * k) ∧ Fintype.card G < 2 * #(sums f B) := by
  by_contra! hs
  have make (i : ℕ) (hi : i ≤ n) : ∃ B ⊆ A, #B ≤ i * (2 * k) ∧ 2 ^ i ≤ #(sums f B) := by
    induction i with
    | zero => exact ⟨∅, empty_subset _, by simp, by simp [sums]⟩
    | succ i ih =>
      have make' (j : ℕ) (hj : j ≤ 2 * k) : ∃ B ⊆ A, #B ≤ i * (2 * k) + j ∧
          (2 * k + j) * 2 ^ i ≤ 2 * k * #(sums f B) := by
        induction j with
        | zero =>
          obtain ⟨B, hB, hc, hb⟩ := ih (by omega)
          simp only [add_zero]
          exact ⟨B, hB, hc, Nat.mul_le_mul_left _ hb⟩
        | succ j ihj =>
          obtain ⟨B, hB, hc, hb⟩ := ihj (by omega)
          have hc' : #B ≤ n * (2 * k) := hc.trans
            ((Nat.add_le_add_left (show j ≤ 2 * k by omega) _).trans
              (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hi))
          obtain ⟨a, ha, ha'⟩ := greedy_step (hs B hB hc') (hfull B hB hc')
          refine ⟨insert a B, insert_subset (mem_sdiff.mp ha).1 hB, ?_, ?_⟩
          · have := card_insert_le a B
            omega
          · have hpos : 0 < 2 * k := by omega
            have hl : 2 ^ i ≤ #(sums f B) := Nat.le_of_mul_le_mul_left
              ((Nat.mul_le_mul_right _ (Nat.le_add_right _ _)).trans hb) hpos
            rw [Nat.mul_sub] at ha'
            rw [← Nat.add_assoc, Nat.succ_mul]
            have : 0 < 2 ^ i := by positivity
            omega
      obtain ⟨B, hB, hc, hb⟩ := make' (2 * k) le_rfl
      rw [Nat.succ_mul]
      refine ⟨B, hB, hc, Nat.le_of_mul_le_mul_left ?_ (by omega : 0 < 2 * k)⟩
      exact (by ring : 2 * k * 2 ^ (i + 1) = (2 * k + 2 * k) * 2 ^ i).le.trans hb
  obtain ⟨B, _, _, hb⟩ := make n le_rfl
  exact hn.not_ge (hb.trans (card_le_univ _))

-- Reserve one index to ensure that the zero sum found by intersection is nonempty.
private lemma incomplete_reserve {A : Finset ℤ} {f : ℤ → G} {k n : ℕ} (hk : 0 < k)
    (hn : Fintype.card G < 2 ^ n) (ha : 2 * (n * (2 * k)) + 1 < #A)
    (hz : ∀ U ⊆ A, U.Nonempty → ∑ a ∈ U, f a ≠ 0) :
    ∃ R ⊆ A, #A ≤ #R + (2 * (n * (2 * k)) + 1) ∧ k • insert 0 (R.image f) ≠ univ := by
  by_contra! h
  have build (D : Finset ℤ) (hd : #A ≤ #D + (n * (2 * k) + 1)) (hs : D ⊆ A) :
      ∃ B ⊆ D, #B ≤ n * (2 * k) ∧ Fintype.card G < 2 * #(sums f B) := by
    refine greedy_block hk hn fun B hB hc => h _ (sdiff_subset.trans hs) ?_
    rw [card_sdiff_of_subset hB]
    omega
  obtain ⟨a, haA⟩ := card_pos.mp (by omega : 0 < #A)
  have hc := card_erase_add_one haA
  obtain ⟨B, hB, hb, hbig⟩ := build (A.erase a) (by omega) (erase_subset ..)
  obtain ⟨C, hC, _, hbig'⟩ := build (A.erase a \ B) (by rw [card_sdiff_of_subset hB]; omega)
    (sdiff_subset.trans (erase_subset ..))
  let T := (sums f C).image (fun y => -(f a + y))
  have hT : #T = #(sums f C) := card_image_of_injective _ (by intro x y; simp)
  have hi : ¬ Disjoint (sums f B) T := by
    intro dis
    have := card_le_univ (sums f B ∪ T)
    rw [card_union_of_disjoint dis, hT] at this
    omega
  obtain ⟨z, hzB, hzT⟩ := not_disjoint_iff.mp hi
  obtain ⟨y, hyC, rfl⟩ := mem_image.mp hzT
  obtain ⟨U, hU, hu⟩ := mem_sums.mp hzB
  obtain ⟨V, hV, rfl⟩ := mem_sums.mp hyC
  have hUV : U ∪ V ⊆ A.erase a := union_subset (hU.trans hB) (hV.trans (hC.trans sdiff_subset))
  have hdis : Disjoint U V := disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp (hC (hV hy))).2 (hU hx)
  apply hz (insert a (U ∪ V)) (insert_subset haA (hUV.trans (erase_subset ..))) (insert_nonempty ..)
  rw [sum_insert (fun h => notMem_erase a A (hUV h)), sum_union hdis, hu, add_left_comm,
    neg_add_cancel]

-- A small sumset of a large reserve. Each time the reserve fails to generate, work in
-- its subgroup. The group order at least halves and the original indexing is unchanged.
private lemma small_multiple {A : Finset ℤ} {f : ℤ → G} {p L n : ℕ} (hp : 0 < p) (hL : 0 < L)
    (hn : Fintype.card G < 2 ^ n)
    (ha : n * (2 * (n * (2 * (L * p))) + 1) < #A)
    (hz : ∀ U ⊆ A, U.Nonempty → ∑ a ∈ U, f a ≠ 0) :
    ∃ B ⊆ A, #A ≤ #B + n * (2 * (n * (2 * (L * p))) + 1) ∧
      L * #(p • insert 0 (B.image f)) ≤ 2 * Fintype.card G := by
  classical
  induction n generalizing G A with
  | zero => simp at hn
  | succ n ih =>
    let cost (i : ℕ) := 2 * (i * (2 * (L * p))) + 1
    change (n + 1) * cost (n + 1) < #A at ha
    rw [Nat.succ_mul] at ha
    obtain ⟨R, hR, hc, hsmall⟩ := incomplete_reserve (Nat.mul_pos hL hp) hn
      (show cost (n + 1) < #A by omega) hz
    change #A ≤ #R + cost (n + 1) at hc
    let S := insert 0 (R.image f)
    let H := AddSubgroup.closure (S : Set G)
    have h0 : 0 ∈ S := mem_insert_self ..
    by_cases he : H = ⊤
    · refine ⟨R, hR, ?_, ?_⟩
      · change #A ≤ #R + (n + 1) * cost (n + 1)
        rw [Nat.succ_mul]; omega
      have hgen : AddSubgroup.closure (↑(p • S) : Set G) = ⊤ := by
        apply top_unique
        rw [← he]
        exact AddSubgroup.closure_mono (subset_nsmul h0 hp.ne')
      apply mul_card_le_two_mul_card_nsmul (zero_mem_nsmul h0) hgen (n := L) (by
        rw [← mul_nsmul, Nat.mul_comm p L]; exact hsmall) |>.trans
      exact Nat.mul_le_mul_left _ (card_le_univ _)
    let _ : Fintype H := Fintype.ofFinite _
    have hhalf : 2 * Fintype.card H ≤ Fintype.card G := by
      have h := Nat.mul_le_mul_right (Nat.card H) (AddSubgroup.one_lt_index_of_ne_top he)
      rw [H.index_mul_card] at h
      simpa [Nat.card_eq_fintype_card] using h
    have hn' : Fintype.card H < 2 ^ n := by rw [pow_succ] at hn; omega
    let g : ℤ → H := fun x => if h : f x ∈ H then ⟨f x, h⟩ else 0
    have hg (x : ℤ) (hx : x ∈ R) : H.subtype (g x) = f x := by
      have hh : f x ∈ H := AddSubgroup.subset_closure (show f x ∈ S from
        mem_insert_of_mem (mem_image_of_mem f hx))
      simp [g, hh]
    have hz' (U : Finset ℤ) (hU : U ⊆ R) (hne : U.Nonempty) (h : ∑ x ∈ U, g x = 0) : False := by
      apply hz U (hU.trans hR) hne
      rw [← sum_congr (s₁ := U) rfl (fun x hx => hg x (hU hx)), ← map_sum, h, map_zero]
    have hcost : n * cost n ≤ n * cost (n + 1) :=
      Nat.mul_le_mul_left n (Nat.add_le_add_right (Nat.mul_le_mul_left 2
        (Nat.mul_le_mul_right _ (Nat.le_succ n))) 1)
    obtain ⟨B, hB, hb, hsize⟩ := ih hn' (show n * cost n < #R by omega) hz'
    refine ⟨B, hB.trans hR, ?_, ?_⟩
    · change #R ≤ #B + n * cost n at hb
      change #A ≤ #B + (n + 1) * cost (n + 1)
      rw [Nat.succ_mul]; omega
    have hi : (p • insert 0 (B.image g)).image H.subtype = p • insert 0 (B.image f) := by
      rw [image_nsmul, image_insert, map_zero, image_image,
        image_congr (show ∀ x ∈ B, (H.subtype ∘ g) x = f x from fun x hx => hg x (hB hx))]
    rw [← hi]
    exact (Nat.mul_le_mul_left _ card_image_le).trans
      (hsize.trans (hhalf.trans (by omega)))

end Group

-- Quotient and residue distinguish integers in the p-fold sumset; each residue has
-- at most p + 1 lifts because all summands lie between 0 and the modulus.
private lemma lift_count {B : Finset ℤ} {m : ℕ} (hm : 0 < m)
    (hb : ∀ x ∈ B, 0 ≤ x ∧ x ≤ m) (p : ℕ) :
    #(p • insert 0 B) ≤ (p + 1) * #(p • insert 0 (B.image fun x : ℤ => (x : ZMod m))) := by
  let M : ℤ := m
  have hM : 0 < M := by unfold M; exact_mod_cast hm
  have hi (j : ℕ) : ∀ z ∈ j • insert 0 B, 0 ≤ z ∧ z ≤ j * M := by
    induction j with
    | zero => simp
    | succ j ih =>
      intro z hz
      rw [succ_nsmul] at hz
      obtain ⟨u, hu, v, hv, rfl⟩ := mem_add.mp hz
      obtain ⟨h₁, h₂⟩ := ih u hu
      have h : 0 ≤ v ∧ v ≤ M := (mem_insert.mp hv).elim (by rintro rfl; omega) (hb v)
      rw [Nat.cast_succ, add_mul, one_mul]
      omega
  have he : (p • insert 0 B).image (Int.castRingHom (ZMod m)) =
      p • insert 0 (B.image fun x : ℤ => (x : ZMod m)) := by
    rw [image_nsmul, image_insert, map_zero]; rfl
  rw [← he, ← card_range (p + 1), ← card_product]
  apply card_le_card_of_injOn (fun z : ℤ => ((z / M).toNat, (z : ZMod m)))
  · intro z hz
    refine mem_product.mpr ⟨mem_range.mpr ?_, mem_image_of_mem _ hz⟩
    change (z / M).toNat < p + 1
    have h := (hi p z hz).2
    have hlt : z / M < (p : ℤ) + 1 := (Int.ediv_lt_iff_lt_mul hM).mpr (by
      rw [add_mul, one_mul]; omega)
    omega
  · intro u hu v hv heq
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj heq
    have hr : u % M = v % M := (ZMod.intCast_eq_intCast_iff' ..).mp h₂
    have hq : u / M = v / M := by
      have := Int.ediv_nonneg (hi p u hu).1 hM.le
      have := Int.ediv_nonneg (hi p v hv).1 hM.le
      omega
    have h := Int.emod_add_mul_ediv u M
    rw [hr, hq, Int.emod_add_mul_ediv] at h
    exact h.symm

private lemma reserve_bound {A : Finset ℤ} {m L p n : ℕ} (hm : 0 < m)
    (hb : ∀ x ∈ A, 0 ≤ x ∧ x ≤ m) (hn : m < 2 ^ n) (hnp : n ≤ p)
    (hp : 20 ≤ p) (hL : 0 < L) (hm' : m ≤ L ^ 2 * p ^ 9) (ha : L * p ^ 4 ≤ #A)
    (hz : ∀ U ⊆ A, U.Nonempty → ∑ a ∈ U, (a : ZMod m) ≠ 0) :
    ∃ B ⊆ A, L * p ^ 4 ≤ 2 * #B ∧ #(p • insert 0 B) ≤ 4 * L * p ^ 10 := by
  let _ : NeZero m := ⟨hm.ne'⟩
  have hp' : 0 < p := by omega
  have hcost : 2 * (n * (2 * (n * (2 * (L * p))) + 1)) < L * p ^ 4 := by
    have he : n * (2 * (n * (2 * (L * p))) + 1) ≤ p * (2 * (p * (2 * (L * p))) + 1) := by
      exact Nat.mul_le_mul hnp (Nat.add_le_add_right
        (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ hnp)) 1)
    have h₁ := Nat.mul_le_mul_left (L * p ^ 3) hp
    have h₂ : p ≤ L * p ^ 3 := (Nat.le_self_pow (by decide : 3 ≠ 0) p).trans
      (Nat.le_mul_of_pos_left _ hL)
    nlinarith only [he, h₁, h₂, hp]
  have hn' : Fintype.card (ZMod m) < 2 ^ n := by rwa [ZMod.card]
  obtain ⟨B, hB, hc, hsize⟩ := small_multiple hp' hL hn' (by omega) hz
  refine ⟨B, hB, by omega, ?_⟩
  rw [ZMod.card] at hsize
  have hlift := lift_count hm (fun x hx => hb x (hB hx)) p
  apply Nat.le_of_mul_le_mul_left _ hL
  calc
    _ ≤ L * ((p + 1) * #(p • insert 0 (B.image fun x : ℤ => (x : ZMod m)))) :=
      Nat.mul_le_mul_left L hlift
    _ ≤ (2 * p) * (2 * (L ^ 2 * p ^ 9)) := by
      rw [Nat.mul_left_comm L]
      exact Nat.mul_le_mul (by omega) (hsize.trans (Nat.mul_le_mul_left 2 hm'))
    _ = _ := by ring

/-! ## Finding an average in a dense segment -/

-- Small pieces suffice to approximate a target from above with error at most one piece.
private lemma approximate {X : Finset ℕ} {c t b : ℕ} (h : t ≤ ∑ x ∈ X, (c - x))
    (hb : ∀ x ∈ X, c - x ≤ b) :
    ∃ U ⊆ X, t ≤ ∑ x ∈ U, (c - x) ∧ ∑ x ∈ U, (c - x) ≤ t + b := by
  let W := X.powerset.filter fun U => t ≤ ∑ x ∈ U, (c - x)
  obtain ⟨U, hu, hmin⟩ := W.exists_min_image card ⟨X, mem_filter.mpr ⟨mem_powerset_self _, h⟩⟩
  obtain ⟨hx, ht⟩ := mem_filter.mp hu
  have hs := mem_powerset.mp hx
  refine ⟨U, hs, ht, ?_⟩
  rcases U.eq_empty_or_nonempty with rfl | ⟨x, hxu⟩
  · simp
  have ht' : ∑ y ∈ U.erase x, (c - y) < t := by
    by_contra! hg
    have := hmin _ (mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset x U).trans hs), hg⟩)
    exact (card_erase_lt_of_mem hxu).not_ge this
  have := sum_erase_add U (fun y => c - y) hxu
  have := hb x (hs hxu)
  omega

private lemma enough_weight {X : Finset ℕ} {c m : ℕ} (hs : ∀ x ∈ X, x < c)
    (hc : 2 * m ≤ #X) : m ^ 2 ≤ ∑ x ∈ X, (c - x) := by
  let Y := X.filter fun x => c - x < m
  have hY : #Y ≤ m := by
    rw [← card_range m]
    apply card_le_card_of_injOn (fun x => c - x)
    · exact fun _ hx => mem_range.mpr (mem_filter.mp hx).2
    · intro x hx y hy he
      have := hs x (mem_filter.mp hx).1
      have := hs y (mem_filter.mp hy).1
      change c - x = c - y at he
      omega
  have hlarge : m ≤ #(X \ Y) := by have := card_le_card_sdiff_add_card (s := X) (t := Y); omega
  calc
    m ^ 2 ≤ #(X \ Y) * m := by rw [sq]; exact Nat.mul_le_mul_right _ hlarge
    _ = ∑ _ ∈ X \ Y, m := by simp
    _ ≤ ∑ x ∈ X \ Y, (c - x) := sum_le_sum fun x hx => Nat.le_of_not_gt fun h =>
      (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1, h⟩)
    _ ≤ _ := sum_le_sum_of_subset sdiff_subset

private lemma few_at_edge (X : Finset ℕ) (r : ℕ → ℕ → Prop) [DecidableRel r]
    (m : ℕ)
    (dir : (∀ x y, x < y → r x y) ∨ (∀ x y, x < y → r y x)) :
    #{y ∈ X | #{x ∈ X | r x y} < m} ≤ m := by
  let Y := X.filter fun y => #{x ∈ X | r x y} < m
  rcases Y.eq_empty_or_nonempty with he | hy
  · change #Y ≤ m
    simp [he]
  obtain ⟨c, hc, hr⟩ : ∃ c ∈ Y, ∀ x ∈ Y, x ≠ c → r x c := by
    rcases dir with d | d
    · exact ⟨_, Y.max'_mem hy, fun x hx hn => d _ _ (lt_of_le_of_ne (Y.le_max' x hx) hn)⟩
    · exact ⟨_, Y.min'_mem hy, fun x hx hn => d _ _ (lt_of_le_of_ne (Y.min'_le x hx) hn.symm)⟩
  have hs : Y.erase c ⊆ X.filter fun x => r x c := by
    intro x hx
    obtain ⟨hn, hx⟩ := mem_erase.mp hx
    exact mem_filter.mpr ⟨(mem_filter.mp hx).1, hr x hx hn⟩
  have := (card_le_card hs).trans_lt (mem_filter.mp hc).2
  change #Y ≤ m
  have := card_erase_add_one hc
  omega

-- Find many points on both sides and a large reserve immediately below the centre.
private lemma centre {X : Finset ℕ} {N j l r : ℕ} (hj : 0 < j)
    (hb : ∀ x ∈ X, x < N * j) (hn : 2 * r + N * l < #X) :
    ∃ c ∈ X, r ≤ #{x ∈ X | c < x} ∧ r ≤ #{x ∈ X | x < c} ∧
      ∃ V ⊆ X, #V = l ∧ ∀ x ∈ V, x < c ∧ c - x ≤ j := by
  let A := X.filter fun y => #{x ∈ X | x < y} < r
  let B := X.filter fun y => #{x ∈ X | y < x} < r
  have ha : #A ≤ r := few_at_edge X (· < ·) _ (.inl fun _ _ h => h)
  have hb' : #B ≤ r := few_at_edge X (· > ·) _ (.inr fun _ _ h => h)
  let Y := X \ (A ∪ B)
  have hy : N * l < #Y := by
    have := card_union_le A B
    have := card_le_card_sdiff_add_card (s := X) (t := A ∪ B)
    unfold Y; omega
  obtain ⟨a, _, hf⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to (s := Y) (t := range N)
    (f := fun x => x / j) (n := l) (fun x hx => mem_range.mpr
      ((Nat.div_lt_iff_lt_mul hj).mpr (hb x (mem_sdiff.mp hx).1))) (by simpa)
  let F := Y.filter fun x => x / j = a
  have hne : F.Nonempty := card_pos.mp (Nat.zero_le l |>.trans_lt hf)
  let c := F.max' hne
  have hc : c ∈ F := F.max'_mem hne
  obtain ⟨hcY, hh⟩ := mem_filter.mp hc
  obtain ⟨hcX, hno⟩ := mem_sdiff.mp hcY
  have hright : r ≤ #{x ∈ X | c < x} := Nat.le_of_not_gt fun h => hno
    (mem_union_right _ (mem_filter.mpr ⟨hcX, h⟩))
  have hleft : r ≤ #{x ∈ X | x < c} := Nat.le_of_not_gt fun h => hno
    (mem_union_left _ (mem_filter.mpr ⟨hcX, h⟩))
  have hv : l ≤ #(F.erase c) := by have := card_erase_add_one hc; change l < #F at hf; omega
  obtain ⟨V, hV, hv⟩ := exists_subset_card_eq hv
  refine ⟨c, hcX, hright, hleft, V, hV.trans ((erase_subset ..).trans
    ((filter_subset ..).trans sdiff_subset)), hv, ?_⟩
  intro x hx
  obtain ⟨hne, hx⟩ := mem_erase.mp (hV hx)
  have h₁ := Nat.div_add_mod c j
  have h₂ := Nat.div_add_mod x j
  rw [hh] at h₁
  rw [(mem_filter.mp hx).2] at h₂
  have := Nat.mod_lt c hj
  exact ⟨lt_of_le_of_ne (F.le_max' x hx) hne, by omega⟩

-- First use distant negative terms to get within the diameter; use the close ones to
-- overshoot by at most `j`, which can be repaired by changing endpoints of `j` pairs.
private lemma balance {X : Finset ℕ} {N j u v : ℕ} (hj : 0 < j)
    (hb : ∀ x ∈ X, x < N * j) (hv : N * j ≤ v ^ 2) (hu : j * (N * j) ≤ u ^ 2)
    (hr : j ≤ 2 * u + 2 * v) (hn : 2 * (2 * u + 2 * v) + N * (2 * v) < #X) :
    ∃ c ∈ X, ∃ T ⊆ X, T.Nonempty ∧ c ∉ T ∧
      ∃ d ≤ #T, (∑ x ∈ T, x) + d = #T * c := by
  obtain ⟨c, hc, hpos, hneg, V, hV, hv', hsmall⟩ := centre hj hb hn
  obtain ⟨P, hP, hp⟩ := exists_subset_card_eq (hr.trans hpos)
  have hP' (x) (hx : x ∈ P) := (mem_filter.mp (hP hx)).2
  let Q := X.filter fun x => x < c
  let W := Q \ V
  have hw : 2 * u ≤ #W := by
    have := card_le_card_sdiff_add_card (s := Q) (t := V)
    change _ ≤ #Q at hneg
    unfold W; omega
  let t := ∑ x ∈ P, (x - c)
  have ht : t ≤ ∑ x ∈ W, (c - x) := calc
    t ≤ ∑ _ ∈ P, N * j := sum_le_sum fun x hx => (Nat.sub_le _ _).trans
      (hb x (mem_filter.mp (hP hx)).1).le
    _ = j * (N * j) := by simp [hp]
    _ ≤ _ := hu.trans (enough_weight (fun _ hx => (mem_filter.mp (mem_sdiff.mp hx).1).2) hw)
  let w := ∑ x ∈ W, (c - x)
  obtain ⟨D, hD, hd, hd'⟩ := approximate (X := W) (c := c) (t := w - t) (b := N * j)
    (Nat.sub_le _ _) (fun _ _ => (Nat.sub_le _ _).trans (hb c hc).le)
  let U := W \ D
  let b := ∑ x ∈ U, (c - x)
  have hsum : b + ∑ x ∈ D, (c - x) = w := sum_sdiff hD
  change t ≤ w at ht
  have hb' : b ≤ t := by omega
  have hrest : t - b ≤ ∑ x ∈ V, (c - x) := (show t - b ≤ N * j by omega).trans
    (hv.trans (enough_weight (fun x hx => (hsmall x hx).1) hv'.ge))
  obtain ⟨E, hE, h₁, h₂⟩ := approximate hrest (fun x hx => (hsmall x hx).2)
  let R := U ∪ E
  have hU : U ⊆ Q := sdiff_subset.trans sdiff_subset
  have hR : R ⊆ Q := union_subset hU fun x hx =>
    mem_filter.mpr ⟨hV (hE hx), (hsmall x (hE hx)).1⟩
  have hR' (x) (hx : x ∈ R) := (mem_filter.mp (hR hx)).2
  have hdis : Disjoint U E := disjoint_left.mpr fun _ hx hy =>
    (mem_sdiff.mp (mem_sdiff.mp hx).1).2 (hE hy)
  have hdis' : Disjoint P R := disjoint_left.mpr fun x hx hy =>
    (hP' x hx).not_ge (hR' x hy).le
  have hpr : (∑ x ∈ P, x) = t + #P * c := by
    unfold t
    rw [← smul_eq_mul, ← sum_const, ← sum_add_distrib]
    exact sum_congr rfl fun x hx => (Nat.sub_add_cancel (hP' x hx).le).symm
  have hrr : (∑ x ∈ R, x) + (b + ∑ x ∈ E, (c - x)) = #R * c := by
    change (∑ x ∈ R, x) + ((∑ x ∈ U, (c - x)) + ∑ x ∈ E, (c - x)) = _
    rw [← sum_union hdis, ← sum_add_distrib, ← smul_eq_mul, ← sum_const]
    exact sum_congr rfl fun x hx => Nat.add_sub_of_le (hR' x hx).le
  refine ⟨c, hc, P ∪ R, union_subset (hP.trans (filter_subset ..)) (hR.trans (filter_subset ..)),
    (card_pos.mp (by omega : 0 < #P)).mono subset_union_left, ?_,
    b + (∑ x ∈ E, (c - x)) - t, ?_, ?_⟩
  · intro h
    exact (mem_union.mp h).elim (fun hx => (hP' c hx).false) (fun hx => (hR' c hx).false)
  · rw [card_union_of_disjoint hdis']; omega
  · rw [sum_union hdis', card_union_of_disjoint hdis', Nat.add_mul]; omega

-- Keep all but the last element of each width-`C` block. Record the gap to a
-- later element of the same block and the residue modulo twice that gap. A fibre
-- now consists of disjoint pairs with a common spacing and even starting indices.
private lemma paired {B : Finset ℕ} {M C t : ℕ} (hc : 0 < C)
    (hb : ∀ x ∈ B, x < M * C) (hsize : M + C * (2 * C) * t < #B) :
    ∃ (X : Finset ℕ) (r g : ℕ), t < #X ∧ 0 < g ∧ ∀ n ∈ X,
      n < M * C ∧ 2 ∣ n ∧ r + g * n ∈ B ∧ r + g * (n + 1) ∈ B := by
  let D (x : ℕ) := B.filter fun y => y / C = x / C
  let Y := B.filter fun x => ∃ y ∈ D x, x < y
  have hle : #(B \ Y) ≤ M := by
    rw [← card_range M]
    apply card_le_card_of_injOn (fun x => x / C)
    · exact fun x hx => mem_range.mpr ((Nat.div_lt_iff_lt_mul hc).mpr (hb x (mem_sdiff.mp hx).1))
    · intro x hx y hy hxy
      obtain ⟨hx, hn⟩ := mem_sdiff.mp hx
      obtain ⟨hy, hn'⟩ := mem_sdiff.mp hy
      rcases lt_trichotomy x y with h | h | h
      · exact (hn (mem_filter.mpr ⟨hx, y, mem_filter.mpr ⟨hy, hxy.symm⟩, h⟩)).elim
      · exact h
      · exact (hn' (mem_filter.mpr ⟨hy, x, mem_filter.mpr ⟨hx, hxy⟩, h⟩)).elim
  have hgap (x : ℕ) (hx : x ∈ Y) : ∃ d, 0 < d ∧ d < C ∧ x + d ∈ B := by
    obtain ⟨y, hy, hxy⟩ := (mem_filter.mp hx).2
    obtain ⟨hy, he⟩ := mem_filter.mp hy
    have h₁ := Nat.div_add_mod x C
    have h₂ := Nat.div_add_mod y C
    rw [he] at h₂
    have := Nat.mod_lt y hc
    exact ⟨y - x, by omega, by omega, by rwa [Nat.add_sub_of_le hxy.le]⟩
  choose! d hd using hgap
  let f := fun x => (d x, x % (2 * d x))
  have hm (x : ℕ) (hx : x ∈ Y) : f x ∈ range C ×ˢ range (2 * C) := by
    obtain ⟨hd₀, hd₁, _⟩ := hd x hx
    exact mem_product.mpr ⟨mem_range.mpr hd₁, mem_range.mpr ((Nat.mod_lt _
      (show 0 < 2 * d x by omega)).trans (by omega))⟩
  have hy : #(range C ×ˢ range (2 * C)) * t < #Y := by
    rw [card_product, card_range, card_range]
    have := card_le_card_sdiff_add_card (s := B) (t := Y)
    omega
  obtain ⟨⟨g, r⟩, _, he⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to hm hy
  let E := Y.filter fun x => f x = (g, r)
  let z := fun x => 2 * (x / (2 * g))
  have hs (x : ℕ) (hx : x ∈ E) : 0 < g ∧ x = r + g * z x ∧ x ∈ B ∧ x + g ∈ B := by
    obtain ⟨hx, h⟩ := mem_filter.mp hx
    obtain ⟨hg, hr⟩ := Prod.mk.inj h
    change d x = g at hg
    change x % (2 * d x) = r at hr
    rw [hg] at hr
    obtain ⟨hp, _, hh⟩ := hd x hx
    rw [hg] at hp hh
    refine ⟨hp, ?_, (mem_filter.mp hx).1, hh⟩
    rw [← hr]
    unfold z
    exact (Nat.div_add_mod x (2 * g)).symm.trans (by ring)
  obtain ⟨x, hx⟩ := card_pos.mp ((Nat.zero_le t).trans_lt he)
  have hg := (hs x hx).1
  refine ⟨E.image z, r, g, ?_, hg, ?_⟩
  · rw [card_image_of_injOn (show Set.InjOn z E from fun x hx y hy h =>
      (hs x hx).2.1.trans (by rw [h]; exact (hs y hy).2.1.symm))]
    exact he
  · intro n hn
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hn
    obtain ⟨_, h, hx, hx'⟩ := hs x hx
    have hzx : z x ≤ x := by have := Nat.le_mul_of_pos_left (z x) hg; omega
    refine ⟨hzx.trans_lt (hb x hx), dvd_mul_right .., by rwa [← h], ?_⟩
    rwa [Nat.mul_succ, ← Nat.add_assoc, ← h]

/-- Some element is the mean of a nonempty subset of the other elements. -/
private def ContainsMean (S : Finset ℤ) : Prop :=
  ∃ c ∈ S, ∃ T ⊆ S, T.Nonempty ∧ c ∉ T ∧ ∑ x ∈ T, x = (#T : ℤ) * c

private lemma mean_from_pairs {S : Finset ℤ} {a b : ℤ} {X T : Finset ℕ}
    {c d : ℕ} (hb : 0 < b) (he : ∀ x ∈ X, 2 ∣ x)
    (hp : ∀ x ∈ X, a + b * x ∈ S ∧ a + b * ((x : ℤ) + 1) ∈ S)
    (hc : c ∈ X) (ht : T ⊆ X) (hne : T.Nonempty) (hn : c ∉ T) (hd : d ≤ #T)
    (hs : (∑ x ∈ T, x) + d = #T * c) : ContainsMean S := by
  obtain ⟨U, hu, hU⟩ := exists_subset_card_eq hd
  let f (x : ℕ) : ℤ := a + b * ((x : ℤ) + if x ∈ U then 1 else 0)
  have hinj : Set.InjOn f (X : Set ℕ) := by
    intro x hx y hy h
    have h' := mul_left_cancel₀ hb.ne' (add_left_cancel h :
      b * ((x : ℤ) + if x ∈ U then 1 else 0) = b * ((y : ℤ) + if y ∈ U then 1 else 0))
    have := he x hx
    have := he y hy
    split_ifs at h' <;> omega
  have hfc : f c = a + b * c := by simp [f, show c ∉ U from fun h => hn (hu h)]
  refine ⟨f c, hfc.symm ▸ (hp c hc).1, T.image f, ?_, hne.image _, ?_, ?_⟩
  · intro z hz
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
    by_cases h : x ∈ U
    · simpa [f, h] using (hp x (ht hx)).2
    · simpa [f, h] using (hp x (ht hx)).1
  · intro h
    obtain ⟨x, hx, hxc⟩ := mem_image.mp h
    exact hn (hinj (ht hx) hc hxc ▸ hx)
  · have hs' : (∑ x ∈ T, (x : ℤ)) + (d : ℤ) = (#T : ℤ) * c := by
      have e := congrArg (fun x : ℕ => (x : ℤ)) hs
      simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_sum] using e
    have hi : (∑ x ∈ T, if x ∈ U then (1 : ℤ) else 0) = (d : ℤ) := by
      rw [sum_boole, filter_mem_eq_inter, inter_eq_right.mpr hu, hU]
    have hft : Set.InjOn f T := hinj.mono ht
    rw [sum_image hft, card_image_of_injOn hft, hfc]
    simp only [f, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum, hi, hs']
    ring

-- A power of slack between scales absorbs the fixed constants in the counts.
private lemma scale_gap {q i j : ℕ} (hq : 10 ≤ q) (h : i < j) : 10 * q ^ i ≤ q ^ j := by
  calc
    10 * q ^ i ≤ q * q ^ i := Nat.mul_le_mul_right _ hq
    _ = q ^ (i + 1) := (pow_succ' q i).symm
    _ ≤ _ := Nat.pow_le_pow_right (by omega) h

-- The weak one-dimensional estimate needed here. Work inside a line of length q^100,
-- with density greater than 1/q. The centres and their two scales are chosen in `balance`.
private lemma dense_line {S : Finset ℤ} {a b : ℤ} {B : Finset ℕ} {q : ℕ}
    (hq : 10 ≤ q) (hB : ∀ x ∈ B, x < q ^ 100) (hcard : q ^ 99 < #B)
    (hb : 0 < b) (hs : ∀ x ∈ B, a + b * x ∈ S) : ContainsMean S := by
  have hq' : 0 < q := by omega
  have h₁ : q ^ 98 + q ^ 2 * (2 * q ^ 2) * q ^ 90 < #B := by
    rw [show q ^ 2 * (2 * q ^ 2) * q ^ 90 = 2 * q ^ 94 by ring]
    have := scale_gap (i := 98) (j := 99) hq (by decide)
    have := scale_gap (i := 94) (j := 99) hq (by decide)
    omega
  obtain ⟨X, r, g, hx, hg, hp⟩ := paired (by positivity : 0 < q ^ 2)
    (fun x h => by rw [← pow_add]; exact hB x h) h₁
  have h₂ : 2 * (2 * q ^ 85 + 2 * q ^ 50) + q ^ 30 * (2 * q ^ 50) < #X := by
    rw [show q ^ 30 * (2 * q ^ 50) = 2 * q ^ 80 by ring]
    have := scale_gap (i := 85) (j := 90) hq (by decide)
    have := scale_gap (i := 50) (j := 90) hq (by decide)
    have := scale_gap (i := 80) (j := 90) hq (by decide)
    omega
  have h₃ : q ^ 70 ≤ 2 * q ^ 85 + 2 * q ^ 50 := by
    have := scale_gap (i := 70) (j := 85) hq (by decide)
    omega
  have hx' (x : ℕ) (h : x ∈ X) : x < q ^ 30 * q ^ 70 := by
    simpa only [← pow_add] using (hp x h).1
  have hv : q ^ 30 * q ^ 70 ≤ (q ^ 50) ^ 2 := by rw [← pow_add, ← pow_mul]
  have hu : q ^ 70 * (q ^ 30 * q ^ 70) ≤ (q ^ 85) ^ 2 := by
    rw [← pow_add, ← pow_add, ← pow_mul]
  obtain ⟨c, hc, T, ht, hne, hn, d, hd, he⟩ := balance (by positivity : 0 < q ^ 70)
    hx' hv hu h₃ h₂
  apply mean_from_pairs (a := a + b * r) (b := b * g) (by positivity)
    (fun x h => (hp x h).2.1) _ hc ht hne hn hd he
  intro x h
  obtain ⟨_, _, h₁, h₂⟩ := hp x h
  constructor
  · convert hs _ h₁ using 1; push_cast; ring
  · convert hs _ h₂ using 1; push_cast; ring

/-! ## Extracting a dense segment from a small repeated sumset -/

-- In a long coordinate of a box, group coordinates into blocks of length q^100.
-- The last, possibly short block costs at most a factor two. No properness is needed:
-- use one representation per integer and recover that integer from its coordinates.
private lemma mean_in_box {S : Finset ℤ} {d q : ℕ} {x₀ : ℤ}
    {x : Fin d → ℤ} {k : Fin d → ℕ} (hq : 10 ≤ q) (hx : ∀ i, 0 < x i)
    (hrep : ∀ y ∈ S, ∃ c : Fin d → ℕ, (∀ i, c i < k i) ∧ y = x₀ + ∑ i, (c i : ℤ) * x i)
    (hbig : (q ^ 100) ^ d < #S) (hdense : 2 * ∏ i, k i < #S * q) : ContainsMean S := by
  classical
  choose! c hc he using hrep
  let L := q ^ 100
  have hL : 0 < L := pow_pos (by omega) _
  have hex : ∃ i, L ≤ k i := by
    by_contra! h
    have hinj : Set.InjOn c S := by
      intro y hy z hz hcz
      exact (he y hy).trans (by rw [hcz]; exact (he z hz).symm)
    have hcard : #S ≤ #(Fintype.piFinset (fun _ : Fin d => range L)) := by
      exact card_le_card_of_injOn c (fun y hy => Fintype.mem_piFinset.mpr fun i =>
        mem_range.mpr ((hc y hy i).trans (h i))) hinj
    simp only [Fintype.card_piFinset, card_range, prod_const, card_univ, Fintype.card_fin] at hcard
    exact hbig.not_ge hcard
  obtain ⟨i, hi⟩ := hex
  let w := Function.update k i (k i / L + 1)
  let F := Fintype.piFinset fun j => range (w j)
  have hcount : #F * L ≤ 2 * ∏ j, k j := by
    have hw : (k i / L + 1) * L ≤ 2 * k i := by
      rw [Nat.succ_mul]
      have := Nat.div_mul_le_self (k i) L
      omega
    simp only [F, Fintype.card_piFinset, card_range, w, prod_update_of_mem (mem_univ i),
      sdiff_singleton_eq_erase]
    rw [← prod_erase_mul univ k (mem_univ i)]
    calc
      _ = (k i / L + 1) * L * ∏ j ∈ univ.erase i, k j := by ring
      _ ≤ 2 * k i * ∏ j ∈ univ.erase i, k j := Nat.mul_le_mul_right _ hw
      _ = _ := by ring
  let f := fun y => Function.update (c y) i (c y i / L)
  have hf (y : ℤ) (hy : y ∈ S) : f y ∈ F := by
    apply Fintype.mem_piFinset.mpr
    intro j
    apply mem_range.mpr
    by_cases hj : j = i
    · subst j
      simp only [f, w, Function.update_self, Nat.lt_succ_iff]
      exact Nat.div_le_div_right (hc y hy i).le
    · simpa [f, w, hj] using hc y hy j
  have hbound : #F * q ^ 99 < #S := by
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le q)
    rw [Nat.mul_assoc, ← pow_succ]
    exact hcount.trans_lt hdense
  obtain ⟨v, _, hv⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to hf hbound
  let A := S.filter fun y => f y = v
  let a := x₀ + (∑ j ∈ univ.erase i, (v j : ℤ) * x j) + (L : ℤ) * v i * x i
  let g := fun y => c y i % L
  have formula (y : ℤ) (hy : y ∈ A) : y = a + x i * g y := by
    obtain ⟨hy, hfy⟩ := mem_filter.mp hy
    have hvi : c y i / L = v i := by simpa [f] using congrFun hfy i
    have hsum : (∑ j ∈ univ.erase i, (c y j : ℤ) * x j) = ∑ j ∈ univ.erase i, (v j : ℤ) * x j := by
      refine sum_congr rfl fun j hj => ?_
      have h : c y j = v j := by simpa [f, (mem_erase.mp hj).1] using congrFun hfy j
      rw [h]
    have hcoord : (c y i : ℤ) = (L : ℤ) * v i + g y := by
      have h := Nat.div_add_mod (c y i) L
      rw [hvi] at h
      exact_mod_cast h.symm
    refine (he y hy).trans ?_
    rw [← sum_erase_add _ _ (mem_univ i), hsum, hcoord]
    unfold a; ring
  have hg : Set.InjOn g A := by
    intro y hy z hz h
    exact (formula y hy).trans (by rw [h]; exact (formula z hz).symm)
  apply dense_line (S := S) (a := a) (B := A.image g) hq _ _ (hx i)
  · intro n hn
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hn
    rw [← formula y hy]
    exact (mem_filter.mp hy).1
  · intro n hn
    obtain ⟨y, _, rfl⟩ := mem_image.mp hn
    exact Nat.mod_lt _ hL
  · rwa [card_image_of_injOn hg]

-- If the p-fold sumset has grown by less than p^7, one dyadic scale has bounded doubling.
private lemma dyadic {B : Finset ℤ} {r : ℕ} (hz : 0 ∈ B)
    (h : #((2 ^ r : ℕ) • B) < (2 ^ r) ^ 7 * #B) :
    ∃ A : Finset ℤ, B ⊆ A ∧ #A ≤ #((2 ^ r : ℕ) • B) ∧ #(A + A) ≤ 128 * #A := by
  by_contra! hbad
  have lower (j : ℕ) (hj : j ≤ r) : (2 ^ j) ^ 7 * #B ≤ #((2 ^ j : ℕ) • B) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hsub := subset_nsmul hz (by positivity : (2 ^ j : ℕ) ≠ 0)
      have hs := nsmul_subset_nsmul_right hz (Nat.pow_le_pow_right (by decide : 0 < 2)
        (show j ≤ r by omega))
      have hu := hbad _ hsub (card_le_card hs)
      rw [pow_succ' 2 j, mul_pow, mul_assoc, mul_smul, two_smul]
      exact (Nat.mul_le_mul_left (2 ^ 7) (ih (by omega))).trans hu.le
  exact h.not_ge (lower r le_rfl)

-- Freiman's constants need not be effective. We fix the dimension bound first,
-- then arrange that our large reserve has more elements than a box with all sides short.
private lemma mean_threshold : ∃ D K : ℕ, ∀ (B : Finset ℤ) (p L r : ℕ),
    20 ≤ p → K ≤ p → p = 2 ^ r → L = p ^ D → L * p ^ 4 ≤ 2 * #B →
    #(p • insert 0 B) ≤ 4 * L * p ^ 10 → ContainsMean B := by
  obtain ⟨d₀, C, hfreiman⟩ := MathlibExt.Combinatorics.Additive.FreimanBSGWanted.freiman 128
  obtain ⟨K, hK⟩ := exists_nat_gt C
  refine ⟨1000 * d₀, K, ?_⟩
  intro B p L r hp hkp hr hL hbig hsize
  have hp' : 0 < p := by omega
  have hl : 0 < L := hL.symm ▸ pow_pos hp' _
  have hlarge : L < #B := by
    have h := Nat.mul_le_mul_left L (show 20 ≤ p ^ 4 by
      exact hp.trans (Nat.le_self_pow (by decide) _))
    omega
  have hg : #(p • insert 0 B) < p ^ 7 * #(insert 0 B) := by
    have hc : L * p ^ 4 ≤ 2 * #(insert 0 B) := hbig.trans
      (Nat.mul_le_mul_left _ (card_le_card (subset_insert ..)))
    apply lt_of_mul_lt_mul_left _ (by decide : 0 ≤ (2 : ℕ))
    calc
      2 * #(p • insert 0 B) ≤ 2 * (4 * L * p ^ 10) := Nat.mul_le_mul_left _ hsize
      _ < p ^ 7 * (L * p ^ 4) := by
        have h := Nat.mul_lt_mul_of_pos_left (show 8 < p by omega)
          (show 0 < L * p ^ 10 by positivity)
        nlinarith only [h]
      _ ≤ _ := by rw [mul_left_comm 2]; exact Nat.mul_le_mul_left _ hc
  obtain ⟨A, hA, hc, hd⟩ := dyadic (mem_insert_self 0 B) (r := r) (by rwa [← hr])
  rw [← hr] at hc
  have hBA := (subset_insert 0 B).trans hA
  obtain ⟨d, x₀, x, k, hdim, hx, _, hprod, hrep⟩ :=
    hfreiman A ⟨0, hA (mem_insert_self ..)⟩ (by exact_mod_cast hd)
  have hvol : ∏ i, k i ≤ p * #A := by
    have hcp : C ≤ (p : ℝ) := hK.le.trans (by exact_mod_cast hkp)
    exact_mod_cast hprod.trans (mul_le_mul_of_nonneg_right hcp (Nat.cast_nonneg _))
  have hq : 10 ≤ p ^ 10 := (show 10 ≤ p by omega).trans (Nat.le_self_pow (by decide) _)
  refine mean_in_box (k := k) (x₀ := x₀) hq hx (fun y hy => hrep y (hBA hy)) ?_ ?_
  · refine lt_of_le_of_lt ?_ hlarge
    rw [hL, pow_mul, show (p ^ 10) ^ 100 = p ^ 1000 by rw [← pow_mul]]
    exact Nat.pow_le_pow_right (by positivity) hdim
  · have h' := Nat.mul_le_mul_left 2 (hvol.trans (Nat.mul_le_mul_left p (hc.trans hsize)))
    have hh := Nat.mul_le_mul_right (p ^ 10) hbig
    have hm := Nat.mul_le_mul_left (L * p ^ 10) (show 16 * p < p ^ 4 by
      have := Nat.pow_le_pow_right hp' (by decide : 2 ≤ 4)
      nlinarith [sq p])
    nlinarith only [h', hh, hm, Nat.mul_pos hl (pow_pos hp' 10)]

/-! ## The power saving for divisor-sum-free sets -/

-- Work with integers for Freiman's theorem, but exclude sums by the original
-- divisibility condition on naturals.
private lemma excludes {S : Finset ℕ} (hf : IsDivisorSumFree S)
    {z : ℤ} (hz : z ∈ S.image (Nat.cast : ℕ → ℤ)) {U : Finset ℤ}
    (hu : U ⊆ S.image (Nat.cast : ℕ → ℤ)) (hne : U.Nonempty) (hn : z ∉ U) :
    ¬ z ∣ ∑ x ∈ U, x := by
  intro hd
  obtain ⟨c, hc, rfl⟩ := mem_image.mp hz
  have hu' (x : ℤ) (hx : x ∈ U) : x.toNat ∈ S ∧ (x.toNat : ℤ) = x := by
    obtain ⟨y, hy, rfl⟩ := mem_image.mp (hu hx)
    simpa using hy
  have hi : Set.InjOn Int.toNat U := by
    intro x hx y hy h
    exact (hu' x hx).2.symm.trans (by rw [h, (hu' y hy).2])
  apply hf c hc (U.image Int.toNat) _ (hne.image _)
  · have he : (((U.image Int.toNat).sum id : ℕ) : ℤ) = ∑ x ∈ U, x := by
      rw [sum_image hi, Nat.cast_sum]
      exact sum_congr rfl fun x hx => (hu' x hx).2
    rw [← he] at hd
    exact_mod_cast hd
  · apply mem_powerset.mpr
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    refine mem_erase.mpr ⟨?_, (hu' x hx).1⟩
    intro he
    exact hn (by rw [← he, (hu' x hx).2]; exact hx)

private lemma power_bound {D K : ℕ} (hmean : ∀ (B : Finset ℤ) (p L r : ℕ),
    20 ≤ p → K ≤ p → p = 2 ^ r → L = p ^ D → L * p ^ 4 ≤ 2 * #B →
    #(p • insert 0 B) ≤ 4 * L * p ^ 10 → ContainsMean B)
    {p r : ℕ} (hp : 20 ≤ p) (hk : K ≤ p) (hr : p = 2 ^ r)
    (hn : r * (2 * D + 9) + 1 ≤ p) {S : Finset ℕ}
    (hb : ∀ x ∈ S, 1 ≤ x ∧ x ≤ p ^ (2 * D + 9)) (hf : IsDivisorSumFree S) :
    #S ≤ p ^ (D + 4) := by
  by_contra! hlarge
  have hne := card_pos.mp ((Nat.zero_le _).trans_lt hlarge)
  let m := S.max' hne
  have hm : m ∈ S := S.max'_mem hne
  obtain ⟨hm', hmN⟩ := hb m hm
  let A := (S.erase m).image (Nat.cast : ℕ → ℤ)
  have hA : A ⊆ S.image (Nat.cast : ℕ → ℤ) := image_mono _ (erase_subset ..)
  have hbound (x : ℤ) (hx : x ∈ A) : 0 ≤ x ∧ x ≤ m := by
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    exact ⟨Int.natCast_nonneg _, by exact_mod_cast S.le_max' y (mem_erase.mp hy).2⟩
  have hz (U : Finset ℤ) (hu : U ⊆ A) (hne : U.Nonempty) : ∑ x ∈ U, (x : ZMod m) ≠ 0 := by
    intro he
    have hnot : (m : ℤ) ∉ U := by
      intro h
      obtain ⟨y, hy, hym⟩ := mem_image.mp (hu h)
      exact (mem_erase.mp hy).1 (Int.ofNat_inj.mp hym)
    apply excludes hf (mem_image_of_mem (Nat.cast : ℕ → ℤ) hm) (hu.trans hA) hne hnot
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sum]
    exact he
  have ha : p ^ D * p ^ 4 ≤ #A := by
    unfold A
    rw [card_image_of_injective _ Nat.cast_injective, ← pow_add]
    have := card_erase_add_one hm
    omega
  have hpow : m < 2 ^ (r * (2 * D + 9) + 1) := by
    refine hmN.trans_lt ?_
    rw [hr, ← pow_mul]
    exact pow_lt_pow_right₀ (by decide) (Nat.lt_succ_self _)
  have hmax : m ≤ (p ^ D) ^ 2 * p ^ 9 := by
    rw [← pow_mul, ← pow_add, Nat.mul_comm D 2]; exact hmN
  obtain ⟨B, hBA, hbig, hsize⟩ := reserve_bound hm' hbound hpow hn hp (pow_pos (by omega) D)
    hmax ha hz
  obtain ⟨c, hc, T, ht, hne, hn, he⟩ := hmean B p _ r hp hk hr rfl hbig hsize
  exact excludes hf (hA (hBA hc)) (ht.trans (hBA.trans hA)) hne hn
    ⟨#T, he.trans (mul_comm ..)⟩

private lemma choose_scale (N K b : ℕ) :
    ∃ p r : ℕ, p = 2 ^ r ∧ 20 ≤ p ∧ K ≤ p ∧ N ≤ p ∧ r * b + 1 ≤ p := by
  let k := N + K + b + 20
  have hkr : k ≤ 2 ^ (2 * k) := (show k ≤ 2 * k by omega).trans Nat.lt_two_pow_self.le
  refine ⟨_, 2 * k, rfl, ?_, ?_, ?_, ?_⟩
  · exact le_trans (show 20 ≤ k by unfold k; omega) hkr
  · exact le_trans (show K ≤ k by unfold k; omega) hkr
  · exact le_trans (show N ≤ k by unfold k; omega) hkr
  · apply le_trans _ (Nat.two_mul_sq_add_one_le_two_pow_two_mul k)
    rw [sq, ← Nat.mul_assoc]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (by unfold k; omega)) _

-- Moved from `OpenConjectures/Combinatorics/DivisorSumFreeSetLowerBound`.
/--
**Negation of Erdős Problem 131, as a statement to prove.**
The statement that it is not the case that for every real $\varepsilon > 0$ there is a natural
number $N_0$ such that for every natural number $N \ge 1$ with $N \ge N_0$ there is a set
$S \subseteq \{1, \dots, N\}$ with $|S| > N^{1/2 - \varepsilon}$ that is divisor-sum-free, meaning
that no element $x \in S$ divides the sum of the elements of any nonempty subset of
$S \setminus \{x\}$.

Let $F(N)$ be the largest size of a divisor-sum-free subset of $\{1, \dots, N\}$. Pham and Zakharov
(arXiv:2410.14624) prove that the largest non-averaging subset of $\{1, \dots, N\}$ has size
$N^{1/4 + o(1)}$; erdosproblems.com/131 (checked 2026-10-22) notes that every divisor-sum-free set
is non-averaging, so that $F(N) \le N^{1/4 + o(1)}$, and records that this answers the question
negatively. The page also links a formal proof of $F(N) \le N^{1/5 + o(1)}$, which with Csaba's
$F(N) \gg N^{1/5}$ would give the order of growth.

Source: H. T.
Pham and D. Zakharov, Sharp bound for the Erdős-Straus non-averaging set problem,
arXiv:2410.14624 (2024), https://arxiv.org/abs/2410.14624.
-/
public theorem conjecture_refuted : ¬ conjecture := by
  obtain ⟨D, K, hmean⟩ := mean_threshold
  let a := D + 4
  let b := 2 * D + 9
  have hb : 0 < (b : ℝ) := by unfold b; positivity
  have he : 0 < (1 / 2 : ℝ) - (a : ℝ) / b := by
    rw [sub_pos, div_lt_div_iff₀ hb (by norm_num)]
    unfold a b; push_cast; linarith
  intro h
  obtain ⟨N₀, hS⟩ := h _ he
  obtain ⟨p, r, hr, hp, hkp, hNp, hn⟩ := choose_scale N₀ K b
  have hpN : p ≤ p ^ b := Nat.le_self_pow (by unfold b; omega) _
  obtain ⟨S, hbounds, hf, hlarge⟩ := hS (p ^ b) (hNp.trans hpN) (by omega)
  have hu : #S ≤ p ^ a := power_bound hmean hp hkp hr hn hbounds hf
  have heq : (((p ^ b : ℕ) : ℝ) ^ ((1 / 2 : ℝ) - (1 / 2 - (a : ℝ) / b))) =
      ((p ^ a : ℕ) : ℝ) := by
    rw [sub_sub_cancel, Nat.cast_pow, ← Real.rpow_natCast_mul (Nat.cast_nonneg p),
      mul_div_cancel₀ _ hb.ne', Real.rpow_natCast, Nat.cast_pow]
  rw [heq] at hlarge
  exact hlarge.not_ge (by exact_mod_cast hu)

end MathlibExt.Combinatorics.DivisorSumFreeSetLowerBoundWanted
