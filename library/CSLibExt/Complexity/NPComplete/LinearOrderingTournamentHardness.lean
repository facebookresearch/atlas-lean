/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Complexity.NPComplete.LinearOrderingTournamentDefs
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Correct
import MathlibExt.Computability.TuringMachine.Recursive.OfTM2
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArithMachine
import CSLibExt.Computability.Complexity.PolynomialEncoding.Range
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolyTime.Fold
import CSLibExt.Complexity.KeyTheorems.ImmermanVardi.Arith.Tuple
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-!
# SAT reduces to linear ordering of tournaments

Reduce via CLIQUE. Split each vertex into an input and an output. A nonedge gives a directed
four-cycle through the two split vertices. Replace each input and output by a block of copies;
complete the missing block pairs using binary dot products. The rectangle bound below controls
how much even an interleaved ordering can gain from these pairs.
-/

namespace MetaMathlibExt.Complexity.NPComplete.LinearOrderingTournament

open Finset
open Computability BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan BinaryNatArith
open Cslib.Complexity.DensestKSubgraph.Internal CliqueCorrect CliqueReduction

/-! ### Binary dot products -/

private def wal (a b : ℕ) : ℤ :=
  if a = 0 then 1 else
    (if a % 2 = 1 ∧ b % 2 = 1 then -1 else 1) * wal (a / 2) (b / 2)
termination_by a

private lemma wal_sign (a b : ℕ) : wal a b = 1 ∨ wal a b = -1 := by
  induction a using Nat.strong_induction_on generalizing b with
  | ind a ih =>
    rw [wal]
    split
    · exact .inl rfl
    have := ih (a / 2) (by omega) (b / 2)
    split <;> simp only [neg_mul, one_mul] <;> omega

private lemma wal_lo (a b : ℕ) : wal a (2 * b) = wal (a / 2) b := by
  by_cases ha : a = 0
  · subst a; simp [wal]
  rw [wal, ite_eq_right ha, ite_eq_right (by omega), one_mul, show 2 * b / 2 = b by omega]

private lemma wal_hi (a b : ℕ) :
    wal a (2 * b + 1) = (if a % 2 = 1 then -1 else 1) * wal (a / 2) b := by
  by_cases ha : a = 0
  · subst a; simp [wal]
  rw [wal, ite_eq_right ha, show (2 * b + 1) % 2 = 1 by omega, show (2 * b + 1) / 2 = b by omega]
  simp

private lemma byPairs (N : ℕ) (f : ℕ → ℤ) :
    ∑ i ∈ range (2 * N), f i = ∑ j ∈ range N, (f (2 * j) + f (2 * j + 1)) := by
  induction N with
  | zero => simp
  | succ n ih => rw [Nat.mul_succ, sum_range_succ, sum_range_succ, ih, sum_range_succ, add_assoc]

private lemma gram (d : ℕ) {a c : ℕ} (ha : a < 2 ^ d) (hc : c < 2 ^ d) :
    ∑ j ∈ range (2 ^ d), wal a j * wal c j = if a = c then (2 : ℤ) ^ d else 0 := by
  induction d generalizing a c with
  | zero =>
    simp only [pow_zero] at *
    have : a = 0 := by omega
    have : c = 0 := by omega
    subst a c; simp [wal]
  | succ d ih =>
    rw [pow_succ'] at ha hc ⊢
    rw [byPairs]
    have h := ih (a := a / 2) (c := c / 2) (by omega) (by omega)
    by_cases hp : a % 2 = c % 2
    · have he : a = c ↔ a / 2 = c / 2 := by omega
      calc
        _ = 2 * ∑ j ∈ range (2 ^ d), wal (a / 2) j * wal (c / 2) j := by
          rw [mul_sum]; apply sum_congr rfl; intro j _
          rw [wal_lo, wal_lo, wal_hi, wal_hi, hp]; split <;> ring
        _ = _ := by rw [h, pow_succ']; split <;> split <;> omega
    · rw [ite_eq_right (show a ≠ c by omega)]
      apply sum_eq_zero; intro j _
      rw [wal_lo, wal_lo, wal_hi, wal_hi]; split <;> split <;> first | omega | ring

private lemma rectangle (d : ℕ) (A C : Finset ℕ) (ha : A ⊆ range (2 ^ d))
    (hc : C ⊆ range (2 ^ d)) :
    (∑ j ∈ C, ∑ i ∈ A, wal i j) ^ 2 ≤ (C.card : ℤ) * (A.card * (2 : ℤ) ^ d) := by
  have energy : ∑ j ∈ range (2 ^ d), (∑ i ∈ A, wal i j) ^ 2 = (A.card : ℤ) * 2 ^ d := by
    simp_rw [sq, sum_mul, mul_sum]
    rw [sum_comm]
    calc
      _ = ∑ i ∈ A, (2 : ℤ) ^ d := by
        apply sum_congr rfl; intro i hi
        rw [sum_comm, sum_eq_single_of_mem i hi]
        · simp [gram d (mem_range.mp (ha hi)) (mem_range.mp (ha hi))]
        · intro c hcm hci
          rw [gram d (mem_range.mp (ha hi)) (mem_range.mp (ha hcm)), ite_eq_right (Ne.symm hci)]
      _ = _ := by simp
  have cut := sum_mul_sq_le_sq_mul_sq C (fun _ => (1 : ℤ)) (fun j => ∑ i ∈ A, wal i j)
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at cut
  refine cut.trans (mul_le_mul_of_nonneg_left ?_ (Int.natCast_nonneg _))
  rw [← energy]
  exact sum_le_sum_of_subset_of_nonneg hc (by intros; exact sq_nonneg _)

private lemma cut_bound {q : ℕ} (hq : 0 < q) {A C : Finset ℕ}
    (ha : A ⊆ range (q ^ 4)) (hc : C ⊆ range (q ^ 4)) :
    |∑ j ∈ C, ∑ i ∈ A, wal i j| ≤ 2 * (q : ℤ) ^ 6 := by
  let d := (q ^ 4).size
  have hd : 0 < d := Nat.size_pos.mpr (by positivity)
  have hle : 2 ^ d ≤ 2 * q ^ 4 := by
    have h : 2 ^ (d - 1) ≤ q ^ 4 := Nat.lt_size.mp (by change d - 1 < d; omega)
    calc
      _ = 2 * 2 ^ (d - 1) := by rw [← pow_succ', Nat.sub_add_cancel hd]
      _ ≤ _ := Nat.mul_le_mul_left _ h
  have sub : range (q ^ 4) ⊆ range (2 ^ d) := range_mono (Nat.lt_size_self _).le
  have ha' := (card_le_card ha).trans_eq (card_range _)
  have hc' := (card_le_card hc).trans_eq (card_range _)
  have b := rectangle d A C (ha.trans sub) (hc.trans sub)
  have h : (∑ j ∈ C, ∑ i ∈ A, wal i j) ^ 2 ≤ 2 * (q : ℤ) ^ 12 := by
    refine b.trans ?_
    calc
      _ ≤ (q : ℤ) ^ 4 * (q ^ 4 * (2 * q ^ 4)) := by
        exact_mod_cast Nat.mul_le_mul hc' (Nat.mul_le_mul ha' hle)
      _ = _ := by ring
  rw [← sq_abs] at h
  apply le_of_sq_le_sq _ (by positivity)
  nlinarith only [h, show (0 : ℤ) ≤ (q : ℤ) ^ 12 by positivity]

/- For each column, the rows before it form a prefix of the row order. Group columns by the
size of this prefix rounded down to a multiple of q³. The shortest prefix in a group gives
one rectangle, and fewer than q³ entries per column are left over. -/
private lemma staircase {q : ℕ} (hq : 2 ≤ q) (x y : ℕ → ℕ) :
    |∑ j ∈ range (q ^ 4), ∑ i ∈ range (q ^ 4), if x i < y j then wal i j else 0| ≤
      4 * (q : ℤ) ^ 7 := by
  let R := range (q ^ 4)
  let A (j : ℕ) := R.filter fun i => x i < y j
  let g (j : ℕ) := (A j).card / q ^ 3
  let F (j : ℕ) := ∑ i ∈ A j, wal i j
  have hpos : 0 < q := by omega
  have h3 : 0 < q ^ 3 := by positivity
  have hg (j : ℕ) (_ : j ∈ R) : g j ∈ range (q + 1) := by
    have h : (A j).card ≤ q ^ 4 := (card_le_card (filter_subset _ _)).trans_eq (card_range _)
    rw [mem_range, Nat.lt_succ_iff]
    exact (Nat.div_le_div_right h).trans (by rw [pow_succ', Nat.mul_div_cancel _ h3])
  have piece (C : Finset ℕ) (hc : C ⊆ R) (he : ∀ j ∈ C, ∀ l ∈ C, g j = g l) :
      |∑ j ∈ C, F j| ≤ 2 * (q : ℤ) ^ 6 + C.card * (q : ℤ) ^ 3 := by
    rcases C.eq_empty_or_nonempty with rfl | hC
    · simp
    obtain ⟨l, hl, hy⟩ := C.exists_min_image y hC
    have e (j : ℕ) (hj : j ∈ C) :
        |F j - ∑ i ∈ A l, wal i j| ≤ (q : ℤ) ^ 3 := by
      have sub : A l ⊆ A j := by
        intro i hi
        exact mem_filter.mpr ⟨(mem_filter.mp hi).1, lt_of_lt_of_le (mem_filter.mp hi).2 (hy j hj)⟩
      change |(∑ i ∈ A j, wal i j) - _| ≤ _
      rw [← sum_sdiff_eq_sub sub]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      have hsize : (A j).card - (A l).card ≤ q ^ 3 := by
        have hh := he j hj l hl
        unfold g at hh
        have h := Nat.mod_add_div (A j).card (q ^ 3)
        rw [hh] at h
        have hl' := Nat.mod_add_div (A l).card (q ^ 3)
        have hm := Nat.mod_lt (A j).card h3
        rw [Nat.sub_le_iff_le_add]
        exact le_trans h.ge (Nat.add_le_add hm.le (le_trans (Nat.le_add_left _ _) hl'.le))
      calc
        _ ≤ ∑ _i ∈ A j \ A l, (1 : ℤ) := by
          apply sum_le_sum; intro i _; rcases wal_sign i j with h | h <;> simp [h]
        _ ≤ _ := by simp only [sum_const, nsmul_eq_mul, mul_one, card_sdiff_of_subset sub]
                    exact_mod_cast hsize
    have errs := (abs_sum_le_sum_abs (fun j => F j - ∑ i ∈ A l, wal i j) C).trans
      (sum_le_sum e)
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul] at errs
    have hrect := cut_bound (q := q) (by omega) (show A l ⊆ R from filter_subset _ _) hc
    rw [abs_le] at errs hrect ⊢
    constructor <;> linarith
  suffices |∑ j ∈ R, F j| ≤ 4 * (q : ℤ) ^ 7 by simpa only [F, A, R, sum_filter] using this
  rw [← sum_fiberwise_of_maps_to hg]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ k ∈ range (q + 1), (2 * (q : ℤ) ^ 6 +
        ∑ _j ∈ R with g _j = k, (q : ℤ) ^ 3) := by
      apply sum_le_sum; intro k _
      rw [sum_const, nsmul_eq_mul]
      exact piece _ (filter_subset _ _) fun _ hj _ hl =>
        (mem_filter.mp hj).2.trans (mem_filter.mp hl).2.symm
    _ ≤ _ := by
      rw [sum_add_distrib, sum_fiberwise_of_maps_to hg, sum_const, sum_const]
      simp only [R, nsmul_eq_mul, card_range, Nat.cast_add, Nat.cast_one, Nat.cast_pow]
      have h : (2 : ℤ) ≤ q := by omega
      nlinarith [mul_le_mul_of_nonneg_right h (show (0 : ℤ) ≤ (q : ℤ) ^ 6 by positivity)]

/-! ### Filling the missing pairs of blocks -/

private abbrev Label := ℕ × ℕ
private def labels (B : ℕ) := range B ×ˢ range 2

private def direction (a b : Label) : Bool :=
  decide (wal a.1 b.1 = -1) == decide (a.2 = 1)

private def win (i j : ℕ) : ℤ := if i < j then 1 else 0

private def gain (d p : Bool) (i j : ℕ) : ℤ :=
  (if d then win i j else win j i) - if p then 1 else 0

private def hole (x y : Label → ℕ) (a b : Label) : ℤ :=
  gain (direction a b) (decide (a.2 = 0)) (x a) (y b)

private lemma paired_gain (x y : Label → ℕ) (r t z : ℕ) :
    hole x y (r, 0) (t, z) + hole x y (r, 1) (t, z) ≤
      (if x (r, 0) < y (t, z) then wal r t else 0) -
      (if x (r, 1) < y (t, z) then wal r t else 0) := by
  rcases wal_sign r t with h | h <;> simp [hole, gain, win, direction, h] <;> split_ifs <;> omega

private lemma sum_bits (f : ℕ → ℤ) : ∑ i ∈ range 2, f i = f 0 + f 1 := by
  simp [sum_range_succ]

private lemma hole_excess {q : ℕ} (hq : 2 ≤ q) (x y : Label → ℕ) :
    ∑ a ∈ labels (q ^ 4), ∑ b ∈ labels (q ^ 4), hole x y a b ≤ 16 * (q : ℤ) ^ 7 := by
  rw [sum_comm, labels, sum_product_right]
  have bound (z : ℕ) : (∑ t ∈ range (q ^ 4), ∑ a ∈ range (q ^ 4) ×ˢ range 2,
      hole x y a (t, z)) ≤ 8 * (q : ℤ) ^ 7 := by
    simp_rw [sum_product, sum_bits]
    refine (sum_le_sum fun t _ => sum_le_sum fun r _ => paired_gain x y r t z).trans ?_
    simp_rw [sum_sub_distrib]
    have h0 := (abs_le.mp (staircase hq (fun r => x (r, 0)) (fun t => y (t, z)))).2
    have h1 := (abs_le.mp (staircase hq (fun r => x (r, 1)) (fun t => y (t, z)))).1
    linarith
  rw [sum_bits]
  linarith [bound 0, bound 1]

private lemma hole_exact {B : ℕ} {x y : Label → ℕ}
    (h : (∀ a ∈ labels B, ∀ b ∈ labels B, x a < y b) ∨
         (∀ a ∈ labels B, ∀ b ∈ labels B, y b < x a)) :
    ∑ a ∈ labels B, ∑ b ∈ labels B, hole x y a b = 0 := by
  rw [sum_comm]
  apply sum_eq_zero; intro b hb
  rw [labels, sum_product]
  apply sum_eq_zero; intro r hr
  rw [sum_bits]
  have ha (s : ℕ) (hs : s < 2) : (r, s) ∈ labels B := mem_product.mpr ⟨hr, mem_range.mpr hs⟩
  rcases h with h | h <;>
    have h0 := h _ (ha 0 (by decide)) b hb <;>
    have h1 := h _ (ha 1 (by decide)) b hb <;>
    by_cases hw : wal r b.1 = -1 <;>
    simp [hole, gain, win, direction, hw, h0, h1, h0.not_gt, h1.not_gt]

/-! ### The directed pairs carrying the clique constraint -/

private abbrev Adj := ℕ → ℕ → Bool

private def HasClique (E : Adj) (n k : ℕ) : Prop :=
  ∃ S ⊆ range n, S.card = k ∧ ∀ i ∈ S, ∀ j ∈ S, i ≠ j → E i j = true

-- X and Y give positions of one representative each of the input and output blocks.
private def signal (E : Adj) (k : ℕ) (X Y : ℕ → ℕ) (i j : ℕ) : ℤ :=
  if i = j then gain true (decide (i < k)) (X i) (Y j)
  else if E i j then 0 else gain false true (X i) (Y j)

private lemma signal_bound {E : Adj} {n k : ℕ} (hk : k ≤ n)
    (hs : ∀ i j, E i j = E j i) (hc : ¬HasClique E n k) (X Y : ℕ → ℕ) :
    ∑ i ∈ range n, ∑ j ∈ range n, signal E k X Y i j ≤ -1 := by
  classical
  let good (i : ℕ) := X i < Y i ∧ ∀ j ∈ range n, i ≠ j → E i j ≠ true → Y j < X i
  let S := (range n).filter good
  have small : S.card < k := by
    by_contra! h
    obtain ⟨T, ht, htk⟩ := exists_subset_card_eq h
    refine hc ⟨T, ht.trans (filter_subset _ _), htk, ?_⟩
    intro i hi j hj hij
    obtain ⟨hi', hx, hy⟩ := mem_filter.mp (ht hi)
    obtain ⟨hj', hx', hy'⟩ := mem_filter.mp (ht hj)
    by_contra he
    exact (lt_irrefl (X i)) (hx.trans ((hy' i hi' hij.symm (by rwa [hs])).trans
      (hx'.trans (hy j hj' hij he))))
  have row (i : ℕ) (hi : i ∈ range n) :
      ∑ j ∈ range n, signal E k X Y i j ≤
        (if good i then (1 : ℤ) else 0) - if i < k then 1 else 0 := by
    rw [← add_sum_erase _ _ hi]
    have nonpos (j : ℕ) (hj : j ∈ (range n).erase i) : signal E k X Y i j ≤ 0 := by
      simp [signal, (mem_erase.mp hj).1.symm, gain, win]; split_ifs <;> omega
    have hn := sum_nonpos nonpos
    have diag : signal E k X Y i i =
        (if X i < Y i then 1 else 0) - if i < k then 1 else 0 := by simp [signal, gain, win]
    rw [diag]
    by_cases hg : good i
    · rw [ite_eq_left hg, ite_eq_left hg.1]; omega
    rw [ite_eq_right hg]
    by_cases hi' : X i < Y i
    · obtain ⟨j, hj, hne, he, hbad⟩ : ∃ j ∈ range n, i ≠ j ∧ E i j ≠ true ∧ ¬Y j < X i := by
        unfold good at hg
        push Not at hg ⊢
        exact hg hi'
      have hj' := mem_erase.mpr ⟨hne.symm, hj⟩
      have h := sum_nonpos (s := ((range n).erase i).erase j)
        (fun l hl => nonpos l (mem_erase.mp hl).2)
      rw [← add_sum_erase _ _ hj']
      have loss : signal E k X Y i j = -1 := by simp [signal, hne, he, gain, win, hbad]
      rw [ite_eq_left hi', loss]; omega
    · rw [ite_eq_right hi']; omega
  have h := sum_le_sum row
  rw [sum_sub_distrib, sum_boole, sum_boole, show (range n).filter (· < k) = range k by
    ext i; simp; omega, card_range] at h
  change _ ≤ (S.card : ℤ) - k at h
  omega

private lemma signal_attained {E : Adj} {n k : ℕ} {S : Finset ℕ}
    (hS : S ⊆ range n) (hs : S.card = k) (X Y : ℕ → ℕ)
    (hd : ∀ i ∈ S, X i < Y i)
    (he : ∀ i ∈ range n, ∀ j ∈ range n, i ≠ j → E i j ≠ true → Y j < X i) :
    0 ≤ ∑ i ∈ range n, ∑ j ∈ range n, signal E k X Y i j := by
  have hk : k ≤ n := by simpa [hs] using card_le_card hS
  have row (i : ℕ) (hi : i ∈ range n) :
      (if i ∈ S then (1 : ℤ) else 0) - (if i < k then 1 else 0) ≤
        ∑ j ∈ range n, signal E k X Y i j := by
    rw [sum_eq_single_of_mem i hi]
    · simp only [signal, ↓reduceIte, gain, win, decide_eq_true_eq]
      split_ifs <;> first | omega | exact (by have := hd i (by assumption); omega)
    · intro j hj hne
      by_cases h : E i j = true
      · simp [signal, hne.symm, h]
      simp [signal, hne.symm, h, gain, win, he i hi j hj hne.symm h]
  have h := sum_le_sum row
  rw [sum_sub_distrib, sum_boole, sum_boole, filter_mem_eq_inter, inter_eq_right.mpr hS, hs,
    show (range n).filter (· < k) = range k by ext i; simp; omega, card_range, sub_self] at h
  exact h

/-! ### A tournament on the numbered copies -/

private abbrev Block := ℕ × ℕ
private abbrev Vertex := Block × Label
private abbrev Pair := Vertex × Vertex

private def blocks (n : ℕ) := range 2 ×ˢ range n
private def vertices (n B : ℕ) := (List.range 2 ×ˢ List.range n) ×ˢ
  (List.range B ×ˢ List.range 2)
private def size (n B : ℕ) := 2 * n * B * 2
private def index (n : ℕ) (u : Block) := u.1 * n + u.2
private def code (n B : ℕ) (p : Vertex) := (index n p.1 * B + p.2.1) * 2 + p.2.2

private lemma mem_vertices {n B : ℕ} {p : Vertex} :
    p ∈ vertices n B ↔ p.1 ∈ blocks n ∧ p.2 ∈ labels B := by
  rcases p with ⟨⟨u, i⟩, r, s⟩; simp [vertices, blocks, labels]

open MetaMathlibExt.Complexity.KeyTheorems.ImmermanVardi.Arith (digit_lt_iff digit_unique)

private lemma index_inj {n : ℕ} {u v : Block} (hu : u ∈ blocks n) (hv : v ∈ blocks n)
    (h : index n u = index n v) : u = v := by
  rw [index, index, add_comm, add_comm _ v.2, mul_comm _ n, mul_comm _ n] at h
  obtain ⟨h₂, h₁⟩ := digit_unique (mem_range.mp (mem_product.mp hu).2)
    (mem_range.mp (mem_product.mp hv).2) h
  exact Prod.ext h₁ h₂

private lemma code_inj {n B : ℕ} {p q : Vertex} (hp : p ∈ vertices n B)
    (hq : q ∈ vertices n B) (h : code n B p = code n B q) : p = q := by
  obtain ⟨hu, ha⟩ := mem_vertices.mp hp
  obtain ⟨hv, hb⟩ := mem_vertices.mp hq
  simp only [labels, mem_product, mem_range] at ha hb
  rw [code, code, add_comm, add_comm _ q.2.2, mul_comm _ 2, mul_comm _ 2] at h
  obtain ⟨hs, h'⟩ := digit_unique ha.2 hb.2 h
  rw [add_comm, add_comm _ q.2.1, mul_comm _ B, mul_comm _ B] at h'
  obtain ⟨hr, hi⟩ := digit_unique ha.1 hb.1 h'
  exact Prod.ext (index_inj hu hv hi) (Prod.ext hr hs)

private lemma code_lt {n B : ℕ} {u v : Block} {a b : Label} (ha : a ∈ labels B)
    (h : index n u < index n v) : code n B (u, a) < code n B (v, b) := by
  simp only [labels, mem_product, mem_range] at ha
  have h₁ := (digit_lt_iff ha.1 (Nat.zero_lt_of_lt ha.1)).mpr (.inl h)
  have h₂ : index n u * B + a.1 < index n v * B + b.1 := by
    apply lt_of_lt_of_le _ (Nat.le_add_right _ _)
    simpa only [zero_add, add_comm, mul_comm] using h₁
  apply lt_of_lt_of_le _ (Nat.le_add_right ((index n v * B + b.1) * 2) b.2)
  simpa only [code, zero_add, add_comm, mul_comm] using
    (digit_lt_iff ha.2 (Nat.zero_lt_of_lt ha.2)).mpr (.inl h₂)

private lemma code_bound {n B : ℕ} {p : Vertex} (hp : p ∈ vertices n B) :
    code n B p < size n B := by
  rw [mem_vertices] at hp
  simp only [blocks, labels, mem_product, mem_range] at hp
  have hi := (digit_lt_iff hp.1.2 (Nat.zero_lt_of_lt hp.1.2)).mpr (.inl hp.1.1)
  have hr := (digit_lt_iff hp.2.1 (Nat.zero_lt_of_lt hp.2.1)).mpr (.inl hi)
  have hs := (digit_lt_iff hp.2.2 (Nat.zero_lt_of_lt hp.2.2)).mpr (.inl hr)
  simpa only [size, code, index, zero_add, add_comm, mul_comm] using hs

private lemma nodup_vertices (n B : ℕ) : (vertices n B).Nodup :=
  (List.nodup_range.product List.nodup_range).product
    (List.nodup_range.product List.nodup_range)

private lemma exists_code {n B x : ℕ} (hx : x < size n B) :
    ∃ p ∈ vertices n B, code n B p = x := by
  have eq : (vertices n B).toFinset.image (code n B) = range (size n B) := by
    apply eq_of_subset_of_card_le
    · intro i hi
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hi
      exact mem_range.mpr (code_bound (List.mem_toFinset.mp hp))
    rw [card_image_of_injOn, List.toFinset_card_of_nodup (nodup_vertices n B)]
    · simp [size, vertices, List.length_product, mul_assoc]
    exact fun _ hp _ hq => code_inj (List.mem_toFinset.mp hp) (List.mem_toFinset.mp hq)
  have hm := mem_range.mpr hx
  rw [← eq, mem_image] at hm
  simpa using hm

-- The first component of a block is its side (0 input, 1 output). In increasing code order
-- every mixed pair starts at the input. Nonedges reverse these pairs off the diagonal.
private def orient (E : Adj) (p : Pair) : Bool :=
  let u := p.1.1; let v := p.2.1
  if u.2 = v.2 then true else
    if u.1 = v.1 ∨ E u.2 v.2 then direction p.1.2 p.2.2 else false

private def token (E : Adj) (k : ℕ) (p : Pair) : Bool :=
  let u := p.1.1; let v := p.2.1
  if u.2 = v.2 then decide (u.1 = v.1 ∨ u.2 < k) else
    if u.1 = v.1 ∨ E u.2 v.2 then decide (p.1.2.2 = 0) else true

private def arc (n B : ℕ) (E : Adj) (p : Pair) : ℕ × ℕ :=
  let x := code n B p.1; let y := code n B p.2
  if orient E p then (x, y) else (y, x)

private def increasing (n B : ℕ) (p : Pair) := decide (code n B p.1 < code n B p.2)

private def pairs (n B : ℕ) : List Pair :=
  ((vertices n B) ×ˢ (vertices n B)).filter (increasing n B)

private def tournament (n B k : ℕ) (E : Adj) : LinearOrderingTournamentInstance :=
  (size n B, (pairs n B).map (arc n B E), ((pairs n B).filter (token E k)).length)

private lemma mem_pairs {n B : ℕ} {p : Pair} : p ∈ pairs n B ↔
    p.1 ∈ vertices n B ∧ p.2 ∈ vertices n B ∧ code n B p.1 < code n B p.2 := by
  cases p; simp [pairs, increasing, and_assoc]

private lemma same_pair {n B : ℕ} {E : Adj} {p q : Pair} (hp : p ∈ pairs n B)
    (hq : q ∈ pairs n B) (he : arc n B E p = arc n B E q ∨ arc n B E p = (arc n B E q).swap) :
    p = q := by
  obtain ⟨hp₁, hp₂, hp⟩ := mem_pairs.mp hp
  obtain ⟨hq₁, hq₂, hq⟩ := mem_pairs.mp hq
  refine Prod.ext (code_inj hp₁ hq₁ ?_) (code_inj hp₂ hq₂ ?_) <;>
    unfold arc at he <;> split_ifs at he <;> simp only [Prod.swap_prod_mk, Prod.mk.injEq] at he <;>
    omega

private lemma tournament_wf {n B : ℕ} (hn : 0 < n) (hB : 0 < B) (k : ℕ) (E : Adj) :
    WellFormed (tournament n B k E) := by
  unfold tournament WellFormed
  dsimp only
  have valid (p : Pair) (hp : p ∈ pairs n B) :
      (arc n B E p).1 < size n B ∧ (arc n B E p).2 < size n B ∧
      (arc n B E p).1 ≠ (arc n B E p).2 := by
    obtain ⟨hx, hy, hlt⟩ := mem_pairs.mp hp
    unfold arc; split
    · exact ⟨code_bound hx, code_bound hy, hlt.ne⟩
    · exact ⟨code_bound hy, code_bound hx, hlt.ne.symm⟩
  refine ⟨by unfold size; positivity, List.Nodup.map_on (fun _ hp _ hq h =>
    same_pair hp hq (.inl h)) (((nodup_vertices n B).product (nodup_vertices n B)).filter _),
    ?_, ?_⟩
  · intro e he
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
    obtain ⟨hx, hy, hne⟩ := valid p hp
    refine ⟨hx, hy, hne, fun hr => ?_⟩
    obtain ⟨q, hq, h⟩ := List.mem_map.mp hr
    obtain rfl := same_pair hq hp (E := E) (.inr h)
    exact hne (congrArg Prod.fst h)
  · intro x hx y hy hxy
    obtain ⟨p, hp, rfl⟩ := exists_code hx
    obtain ⟨q, hq, rfl⟩ := exists_code hy
    rcases lt_or_gt_of_ne hxy with h | h
    · have hm : (p, q) ∈ pairs n B := mem_pairs.mpr ⟨hp, hq, h⟩
      have := List.mem_map_of_mem (f := arc n B E) hm
      unfold arc at this; split at this <;> first | exact Or.inl this | exact Or.inr this
    · have hm : (q, p) ∈ pairs n B := mem_pairs.mpr ⟨hq, hp, h⟩
      have := List.mem_map_of_mem (f := arc n B E) hm
      unfold arc at this; split at this <;> first | exact Or.inr this | exact Or.inl this

/-! ### Scoring arbitrary orderings -/

private def margin (n B k : ℕ) (E : Adj) (f : ℕ → ℕ) (p : Pair) : ℤ :=
  if increasing n B p then gain (orient E p) (token E k p)
    (f (code n B p.1)) (f (code n B p.2)) else 0

private def blockScore (n B k : ℕ) (E : Adj) (f : ℕ → ℕ) (u v : Block) : ℤ :=
  ∑ a ∈ labels B, ∑ b ∈ labels B, margin n B k E f ((u, a), (v, b))

private def score (n B k : ℕ) (E : Adj) (f : ℕ → ℕ) : ℤ :=
  ∑ u ∈ blocks n, ∑ v ∈ blocks n, blockScore n B k E f u v

private def forward (f : ℕ → ℕ) (e : ℕ × ℕ) := decide (f e.1 < f e.2)

private lemma score_eq (n B k : ℕ) (E : Adj) (f : ℕ → ℕ) :
    score n B k E f = (((tournament n B k E).2.1.filter (forward f)).length : ℤ) -
      (tournament n B k E).2.2 := by
  let V := vertices n B
  have eq : (V ×ˢ V).toFinset = (blocks n ×ˢ labels B) ×ˢ (blocks n ×ˢ labels B) := by
    ext ⟨p, q⟩; simp only [V, List.mem_toFinset, List.mem_product, mem_vertices, mem_product]
  have count (l : List Pair) : (l.map (margin n B k E f)).sum =
      ((((l.filter (increasing n B)).map (arc n B E)).filter (forward f)).length : ℤ) -
      ((l.filter (increasing n B)).filter (token E k)).length := by
    induction l with
    | nil => simp
    | cons p l ih =>
      rw [List.map_cons, List.sum_cons, ih]
      by_cases h : increasing n B p = true
      · simp only [List.filter_cons, h, ↓reduceIte, List.map_cons, margin, gain, win, forward, arc,
          decide_eq_true_eq]
        split_ifs <;> first | omega | (simp only [List.length_cons]; omega)
      · simp [h, margin]
  have h := count (V ×ˢ V)
  rw [← List.sum_toFinset _ ((nodup_vertices n B).product (nodup_vertices n B)), eq,
    sum_product] at h
  simp_rw [sum_product] at h
  refine Eq.trans ?_ h
  unfold score blockScore
  apply sum_congr rfl; intro u _
  rw [sum_comm]

private lemma feasible_iff (n B k : ℕ) (E : Adj) :
    LinearOrderingTournamentFeasible (tournament n B k E) ↔
      ∃ l : List ℕ, l.Perm (List.range (size n B)) ∧ 0 ≤ score n B k E (fun x => l.idxOf x) := by
  constructor
  · rintro ⟨l, hl, es, he, hlen, hf⟩
    refine ⟨l, hl, ?_⟩
    rw [score_eq, sub_nonneg, Int.ofNat_le]
    have h := (he.filter (forward (fun x => l.idxOf x))).length_le
    have hfilter : es.filter (forward (fun x => l.idxOf x)) = es :=
      List.filter_eq_self.mpr (fun e he => decide_eq_true (hf e he))
    rw [hfilter] at h
    exact hlen.trans h
  · rintro ⟨l, hl, h⟩
    rw [score_eq, sub_nonneg, Int.ofNat_le] at h
    exact ⟨l, hl, _, List.filter_sublist, h,
      fun _ he => of_decide_eq_true (List.mem_filter.mp he).2⟩

/-! ### Separating the contributions of the signals -/

private def pos (n B : ℕ) (f : ℕ → ℕ) (u : Block) (a : Label) := f (code n B (u, a))

private def part (n B k : ℕ) (E : Adj) (f : ℕ → ℕ) (u v : Block) : ℤ :=
  if u.1 = 0 ∧ v.1 = 1 then
    ∑ a ∈ labels B, ∑ b ∈ labels B,
      signal E k (fun i => pos n B f (0, i) a) (fun j => pos n B f (1, j) b) u.2 v.2
  else 0

-- Use the same label on every input and the same label on every output. Summing over these
-- two choices counts each copy of every directed signal exactly once.
private lemma sum_part (n B k : ℕ) (E : Adj) (f : ℕ → ℕ) :
    ∑ u ∈ blocks n, ∑ v ∈ blocks n, part n B k E f u v =
      ∑ a ∈ labels B, ∑ b ∈ labels B, ∑ i ∈ range n, ∑ j ∈ range n,
        signal E k (fun i => pos n B f (0, i) a) (fun j => pos n B f (1, j) b) i j := by
  simp only [blocks, sum_product, sum_bits, part, ↓reduceIte, and_self, Nat.zero_ne_one,
    Nat.one_ne_zero, false_and, and_false, sum_const_zero, zero_add, add_zero]
  rw [← sum_product', sum_comm]
  apply sum_congr rfl; intro a _
  rw [sum_comm]
  simp only [sum_product]

private def Before (B : ℕ) (x y : Label → ℕ) : Prop :=
  ∀ a ∈ labels B, ∀ b ∈ labels B, x a < y b

private def Grouped (n B : ℕ) (f : ℕ → ℕ) : Prop :=
  (∀ u ∈ blocks n, ∀ a ∈ labels B, ∀ b ∈ labels B,
    code n B (u, a) < code n B (u, b) → pos n B f u a < pos n B f u b) ∧
  ∀ u ∈ blocks n, ∀ v ∈ blocks n, u ≠ v →
    Before B (pos n B f u) (pos n B f v) ∨ Before B (pos n B f v) (pos n B f u)

private lemma block_estimate {n q : ℕ} (hq : 2 ≤ q) (k : ℕ) (E : Adj) (f : ℕ → ℕ)
    (u : Block) (hu : u ∈ blocks n) (v : Block) (hv : v ∈ blocks n) :
    let B := q ^ 4
    let s := blockScore n B k E f u v
    let p := part n B k E f u v
    s ≤ p + 16 * (q : ℤ) ^ 7 ∧ (Grouped n B f → s = p) := by
  let B := q ^ 4
  have hn : 0 ≤ 16 * (q : ℤ) ^ 7 := by positivity
  have same (he : blockScore n B k E f u v = part n B k E f u v) :
      blockScore n B k E f u v ≤ part n B k E f u v + 16 * (q : ℤ) ^ 7 ∧
      (Grouped n B f → blockScore n B k E f u v = part n B k E f u v) :=
    ⟨he.le.trans (le_add_of_nonneg_right hn), fun _ => he⟩
  obtain ⟨hu₁, hu₂⟩ : u.1 < 2 ∧ u.2 < n := by simpa [blocks] using hu
  obtain ⟨hv₁, hv₂⟩ : v.1 < 2 ∧ v.2 < n := by simpa [blocks] using hv
  have up (h : u.1 < v.1) : index n u < index n v := by
    simpa only [index, add_comm, mul_comm] using (digit_lt_iff hu₂ hv₂).mpr (.inl h)
  have down (h : v.1 < u.1) : index n v < index n u := by
    simpa only [index, add_comm, mul_comm] using (digit_lt_iff hv₂ hu₂).mpr (.inl h)
  dsimp only
  rcases lt_trichotomy (index n u) (index n v) with h | h | h
  · have ne : u ≠ v := fun he => h.ne (congrArg (index n) he)
    have hs : u.1 = v.1 ∨ u.1 = 0 ∧ v.1 = 1 := by
      have := mt down h.not_gt; omega
    by_cases holePair : u.2 ≠ v.2 ∧ (u.1 = v.1 ∨ E u.2 v.2 = true)
    · have hp : part n B k E f u v = 0 := by
        unfold part; split
        · have he : E u.2 v.2 = true := holePair.2.resolve_left (by omega)
          simp [signal, holePair.1, he]
        · rfl
      have eq : blockScore n B k E f u v =
          ∑ a ∈ labels B, ∑ b ∈ labels B, hole (pos n B f u) (pos n B f v) a b := by
        apply sum_congr rfl; intro a ha
        apply sum_congr rfl; intro b _
        simp [margin, increasing, code_lt ha h, orient, token, holePair.1, holePair.2, hole, pos]
      rw [eq, hp, zero_add]
      refine ⟨hole_excess hq _ _, fun hg => hole_exact ?_⟩
      exact (hg.2 u hu v hv ne).imp_right fun hr a ha b hb => hr b hb a ha
    · apply same
      have hne : u.1 ≠ v.1 := fun he => holePair
        ⟨fun he' => ne (Prod.ext he he'), Or.inl he⟩
      obtain ⟨h₁, h₂⟩ := hs.resolve_left hne
      rw [part, ite_eq_left ⟨h₁, h₂⟩]
      apply sum_congr rfl; intro a ha
      apply sum_congr rfl; intro b _
      have hu' : (0, u.2) = u := Prod.ext h₁.symm rfl
      have hv' : (1, v.2) = v := Prod.ext h₂.symm rfl
      by_cases he : u.2 = v.2
      · have h₃ : (0, v.2) = u := Prod.ext h₁.symm he.symm
        simp only [margin, increasing, code_lt ha h, decide_true, ↓reduceIte, signal,
          orient, token, he, hne, false_or, pos, h₃, hv']
      · have hE : E u.2 v.2 ≠ true := fun e => holePair ⟨he, .inr e⟩
        simp [margin, increasing, code_lt ha h, signal, orient, token, he, hne, hE, pos, hu', hv']
  · obtain rfl := index_inj hu hv h
    have hp : part n B k E f u u = 0 := ite_eq_right (by omega)
    rw [hp, zero_add]
    constructor
    · refine le_trans (b := 0) ?_ hn
      apply sum_nonpos; intro a _; apply sum_nonpos; intro b _
      simp [margin, orient, token, gain, win]; split_ifs <;> omega
    · intro hg
      apply sum_eq_zero; intro a ha; apply sum_eq_zero; intro b hb
      by_cases he : code n (q ^ 4) (u, a) < code n (q ^ 4) (u, b)
      · have hf := hg.1 u hu a ha b hb he
        unfold pos at hf
        simp [margin, increasing, he, orient, token, gain, win, hf]
      · simp [margin, increasing, he]
  · apply same
    have hp : part n B k E f u v = 0 := ite_eq_right (fun hh => h.not_gt (up (by omega)))
    rw [hp]
    apply sum_eq_zero; intro a _; apply sum_eq_zero; intro b hb
    simp [margin, increasing, (code_lt (b := a) hb h).not_gt]

private lemma sound {n q k : ℕ} {E : Adj} (hk : k ≤ n) (hq : 2 ≤ q) (hn : 16 * n ^ 2 < q)
    (hs : ∀ i j, E i j = E j i) (hc : ¬HasClique E n k) (f : ℕ → ℕ) :
    score n (q ^ 4) k E f < 0 := by
  have h := sum_le_sum fun u hu => sum_le_sum fun v hv =>
    (block_estimate hq k E f u (n := n) hu v hv).1
  simp only [sum_add_distrib, sum_part, sum_const, nsmul_eq_mul] at h
  have hp : (∑ a ∈ labels (q ^ 4), ∑ b ∈ labels (q ^ 4), ∑ i ∈ range n, ∑ j ∈ range n,
      signal E k (fun i => pos n (q ^ 4) f (0, i) a)
        (fun j => pos n (q ^ 4) f (1, j) b) i j) ≤
      ∑ _a ∈ labels (q ^ 4), ∑ _b ∈ labels (q ^ 4), (-1 : ℤ) := by
    exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => signal_bound hk hs hc _ _
  have hq' : (0 : ℤ) < q := by omega
  have hn' : (16 : ℤ) * n ^ 2 < q := by exact_mod_cast hn
  refine lt_of_le_of_lt h ?_
  refine lt_of_le_of_lt (add_le_add_left hp _) ?_
  simp only [labels, blocks, card_product, card_range, sum_const, nsmul_eq_mul, Nat.cast_mul,
    Nat.cast_pow, Nat.cast_ofNat]
  linarith only [mul_lt_mul_of_pos_right hn' (show (0 : ℤ) < (q : ℤ) ^ 7 by positivity)]

private lemma sorted_order (N : ℕ) (w : ℕ → ℕ) :
    ∃ l : List ℕ, l.Perm (List.range N) ∧
      ∀ i < N, ∀ j < N, w i < w j → l.idxOf i < l.idxOf j := by
  let cmp := fun i j => decide (w i ≤ w j)
  let l := (List.range N).mergeSort cmp
  have hp : l.Perm (List.range N) := List.mergeSort_perm _ _
  have hs : l.Pairwise (fun i j => cmp i j = true) :=
    List.pairwise_mergeSort (by simp only [cmp, decide_eq_true_eq]; intros; omega)
      (by simp only [cmp, Bool.or_eq_true, decide_eq_true_eq]; intros; omega) _
  refine ⟨l, hp, fun i hi j hj hw => ?_⟩
  have hm (i : ℕ) (hi : i < N) : l.idxOf i < l.length :=
    List.idxOf_lt_length_of_mem (hp.mem_iff.mpr (List.mem_range.mpr hi))
  rcases lt_trichotomy (l.idxOf i) (l.idxOf j) with h | h | h
  · exact h
  · have eq : i = j := by
      rw [← List.getElem_idxOf (hm i hi), ← List.getElem_idxOf (hm j hj)]; simp [h]
    exact (hw.ne (congrArg w eq)).elim
  · have he := List.pairwise_iff_getElem.mp hs _ _ (hm j hj) (hm i hi) h
    rw [List.getElem_idxOf, List.getElem_idxOf] at he
    exact (hw.not_ge (of_decide_eq_true he)).elim

private lemma grouped_order (n B : ℕ) (phase : Block → ℕ) :
    ∃ l : List ℕ, l.Perm (List.range (size n B)) ∧
      Grouped n B (fun x => l.idxOf x) ∧ ∀ u ∈ blocks n, ∀ v ∈ blocks n,
        phase u < phase v → Before B (pos n B (fun x => l.idxOf x) u)
          (pos n B (fun x => l.idxOf x) v) := by
  classical
  let N := size n B
  let w (x : ℕ) := if h : ∃ p ∈ vertices n B, code n B p = x then phase h.choose.1 * N + x else 0
  have weight {p : Vertex} (hp : p ∈ vertices n B) :
      w (code n B p) = phase p.1 * N + code n B p := by
    have h : ∃ r ∈ vertices n B, code n B r = code n B p := ⟨p, hp, rfl⟩
    rw [show w _ = _ from dite_eq_left h, code_inj h.choose_spec.1 hp h.choose_spec.2]
  obtain ⟨l, hp, h⟩ := sorted_order N w
  let f := fun x : ℕ => l.idxOf x
  have ord (u : Block) (hu : u ∈ blocks n) (v : Block) (hv : v ∈ blocks n)
      (hlt : phase u < phase v ∨ phase u = phase v ∧ index n u < index n v) :
      Before B (pos n B f u) (pos n B f v) := by
    intro a ha b hb
    have h₁ : (u, a) ∈ vertices n B := mem_vertices.mpr ⟨hu, ha⟩
    have h₂ : (v, b) ∈ vertices n B := mem_vertices.mpr ⟨hv, hb⟩
    apply h _ (code_bound h₁) _ (code_bound h₂)
    rw [weight h₁, weight h₂]
    rcases hlt with hlt | ⟨he, hi⟩
    · simpa only [N, add_comm, mul_comm] using
        (digit_lt_iff (code_bound h₁) (code_bound h₂)).mpr (.inl hlt)
    · change phase u * N + _ < phase v * N + _
      rw [he]; exact Nat.add_lt_add_left (code_lt ha hi) _
  refine ⟨l, hp, ⟨?_, ?_⟩, fun u hu v hv hlt => ord u hu v hv (.inl hlt)⟩
  · intro u hu a ha b hb hlt
    have h₁ : (u, a) ∈ vertices n B := mem_vertices.mpr ⟨hu, ha⟩
    have h₂ : (u, b) ∈ vertices n B := mem_vertices.mpr ⟨hu, hb⟩
    apply h _ (code_bound h₁) _ (code_bound h₂)
    rw [weight h₁, weight h₂]
    exact Nat.add_lt_add_left hlt _
  · intro u hu v hv hne
    have hi : index n u ≠ index n v := fun he => hne (index_inj hu hv he)
    by_cases he : phase u < phase v ∨ phase u = phase v ∧ index n u < index n v
    · exact .inl (ord u hu v hv he)
    exact .inr (ord v hv u hu (by omega))

private lemma complete {n q k : ℕ} {E : Adj} (hq : 2 ≤ q) (hc : HasClique E n k) :
    LinearOrderingTournamentFeasible (tournament n (q ^ 4) k E) := by
  obtain ⟨S, hS, hs, he⟩ := hc
  -- Outputs outside S, inputs in S, outputs in S, inputs outside S.
  let phase (u : Block) := if u.2 ∈ S then u.1 + 1 else if u.1 = 1 then 0 else 3
  obtain ⟨l, hl, hg, h⟩ := grouped_order n (q ^ 4) phase
  refine (feasible_iff ..).mpr ⟨l, hl, ?_⟩
  have eq := sum_congr (s₁ := blocks n) rfl fun u hu => sum_congr (s₁ := blocks n) rfl
    fun v hv => (block_estimate hq k E _ u hu v hv).2 hg
  unfold score
  rw [eq, sum_part]
  apply sum_nonneg; intro a ha; apply sum_nonneg; intro b hb
  apply signal_attained hS hs
  · intro i hi
    exact h (0, i) (by simp [blocks, mem_range.mp (hS hi)]) (1, i)
      (by simp [blocks, mem_range.mp (hS hi)]) (by simp [phase, hi]) a ha b hb
  · intro i hi j hj hij hbad
    have hn : ¬(i ∈ S ∧ j ∈ S) := fun hh => hbad (he i hh.1 j hh.2 hij)
    refine h (1, j) (mem_product.mpr ⟨by simp, hj⟩) (0, i)
      (mem_product.mpr ⟨by simp, hi⟩) ?_ b hb a ha
    simp only [phase, Nat.zero_ne_one, ↓reduceIte]
    split_ifs <;> first | omega | tauto

/-! ### Computing the orientations by a finite-state scan -/

private abbrev Bits := List Bool

private def dotStep (q : Bool) (x y : Option Bool) : Bool × Bits :=
  (xor q (x.getD false && y.getD false), [])

private def finish (q : Bool) : Bits := if q then [true] else []

private lemma dot_left (q : Bool) (ys : Bits) : zipScan dotStep finish q [] ys = finish q := by
  rw [zipScan]
  induction ys with
  | nil => rfl
  | cons y ys ih => simp [zipScanRight, dotStep, ih]

private lemma dot_right (q : Bool) (xs : Bits) : zipScan dotStep finish q xs [] = finish q := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [zipScan, dotStep, ih]

open MetaMathlibExt.TM2Recursive (encodeNat_eq_cons encodeNat_zero)

private lemma dot_scan (a b : ℕ) (q : Bool) :
    zipScan dotStep finish q (encodeNat a) (encodeNat b) =
      finish (xor q (decide (wal a b = -1))) := by
  induction a using Nat.strong_induction_on generalizing b q with
  | ind a ih =>
    by_cases ha : a = 0
    · subst a; rw [encodeNat_zero, dot_left]; simp [wal]
    by_cases hb : b = 0
    · subst b
      have h : wal a 0 = 1 := by
        clear ih ha
        induction a using Nat.strong_induction_on with
        | ind a ih =>
          by_cases h : a = 0
          · simp [h, wal]
          exact (wal_lo a 0).trans (ih (a / 2) (by omega))
      rw [encodeNat_zero, dot_right, h]; simp
    rw [encodeNat_eq_cons ha, encodeNat_eq_cons hb, zipScan, wal, ite_eq_right ha, ih _ (by omega)]
    rcases wal_sign (a / 2) (b / 2) with h | h <;>
      by_cases h₁ : a % 2 = 1 <;> by_cases h₂ : b % 2 = 1 <;>
      simp [dotStep, h, h₁, h₂]

/-! ### The bit map

A loop pushes its index as a delimited binary numeral. The original CLIQUE word remains
on the stack, so both vertex loops have a unary bound even on malformed inputs.
-/

open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyDecode polyEncode)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

private structure Fast (α : Type) [BitstringEncoding α] where
  run : Bits → α
  poly : IsPolyTime run

private abbrev Word := Fast Bits
private abbrev Test := Fast Bool

private def input : Word := ⟨id, polyDecode polyEncode⟩
private def first (a : Word) : Word := ⟨fun s => firstFrame (a.run s), a.poly.comp polyFirstFrame⟩
private def rest (a : Word) : Word := ⟨fun s => afterFrame (a.run s), a.poly.comp polyAfterFrame⟩
private def lit (t : Bits) : Word := ⟨_, polyConst t⟩
private def plus (a b : Word) : Word := ⟨_, polyEncodeAdd a.poly b.poly⟩
private def times (a b : Word) : Word := ⟨_, polyEncodeMul a.poly b.poly⟩
private def eqn (a b : Word) : Test := ⟨_, polyNatEq a.poly b.poly⟩
private def lt (a b : Word) : Test := ⟨_, polyNatLt a.poly b.poly⟩
private def either (a b : Test) : Test := ⟨_, combine Bool.or a.poly b.poly⟩
private def both (a b : Test) : Test := ⟨_, combine Bool.and a.poly b.poly⟩
private def branch (b : Test) (x y : Word) : Word := ⟨_, polyIte b.poly x.poly y.poly⟩
private def choose (b x y : Test) : Test := ⟨_, polyIteB b.poly x.poly y.poly⟩
private def pack (a b : Word) : Word := ⟨_, polyPack a.poly b.poly⟩
private def len (a : Word) : Word := ⟨_, (PolyCount.length a.poly).binary⟩
private def empty := lit []
private def one := lit (encodeNat 1)
private def dbl (a : Word) := plus a a
private def tail : ℕ → Word
  | 0 => input
  | d + 1 => rest (tail d)
private def read (d : ℕ) := first (tail d)

private def oddDot (x y : Word) : Test :=
  let z : Word := ⟨_, (pack x y).poly.comp (polyZipScan dotStep finish false)⟩
  ⟨_, polyNotB (z.poly.comp polyIsEmpty)⟩

private lemma oddDot_eq (x y : Word) (s : Bits) {a b : ℕ} (hx : x.run s = encodeNat a)
    (hy : y.run s = encodeNat b) : (oddDot x y).run s = decide (wal a b = -1) := by
  simp only [oddDot, pack, Function.comp_apply, hx, hy, ZipXor.splitDelim_delimit_append,
    dot_scan, Bool.false_xor, finish]
  split <;> simp_all

private def adjacent (es : List (ℕ × ℕ)) (i j : ℕ) : Bool :=
  es.any fun e => (decide (i = e.1) && decide (j = e.2)) ||
    (decide (i = e.2) && decide (j = e.1))

private def endpointTest (c p : Bits) : Bool :=
  (decide (decodeNat (firstFrame c) = decodeNat (firstFrame p)) &&
    decide (decodeNat (afterFrame c) = decodeNat (afterFrame p))) ||
  (decide (decodeNat (firstFrame c) = decodeNat (afterFrame p)) &&
    decide (decodeNat (afterFrame c) = decodeNat (firstFrame p)))

private def hasEdge (es i j : Word) : Test :=
  let a := first (first input)
  let b := rest (first input)
  let u := first (rest input)
  let v := rest (rest input)
  let test := either (both (eqn a u) (eqn b v)) (both (eqn a v) (eqn b u))
  ⟨_, polyAnyF (P := endpointTest) test.poly (pack i j).poly es.poly⟩

private lemma hasEdge_eq (es i j : Word) (s : Bits) {E : List (ℕ × ℕ)}
    (he : es.run s = bitEncode E) :
    (hasEdge es i j).run s = adjacent E (decodeNat (i.run s)) (decodeNat (j.run s)) := by
  simp only [hasEdge, pack, he, adjacent]
  apply anyF_decode (bitDecode_bitEncode E)
  rintro b ⟨u, v⟩ hb
  obtain ⟨hu, hv⟩ := decode_pair_fields hb
  change some (decodeNat (firstFrame b)) = some u at hu
  change some (decodeNat (afterFrame b)) = some v at hv
  simp [endpointTest, Option.some.inj hu, Option.some.inj hv]

private structure Count where
  run : Bits → ℕ
  poly : PolyCount run

private def two : Count := ⟨_, PolyCount.const 2⟩
private def bound (d : ℕ) : Count := ⟨_, PolyCount.length (read d).poly⟩
private def scale (m : ℕ) := 16 * ((m + 1) * (m + 1))

private def copies (d : ℕ) : Count :=
  let r := (bound d).poly.add (PolyCount.const 1)
  let q := (PolyCount.const 16).mul (r.mul r)
  let z := q.mul q
  ⟨fun s => scale ((read d).run s).length ^ 4, by
    simp only [show ∀ a : ℕ, a ^ 4 = a * a * (a * a) by intro a; ring]
    exact z.mul z⟩

private def cap (d : ℕ) : Word := ⟨_, (copies d).poly.binary⟩
private def push (i : ℕ) (s : Bits) := delimit (encodeNat i) ++ s

private def loop (c : Count) (body : Word) : Word :=
  ⟨fun s => (List.range (c.run s)).flatMap (fun i => body.run (push i s)), by
    apply Cslib.Complexity.PolynomialEncoding.polyFlatMapRange
      (f := fun x i => body.run (push i x)) c.poly
    exact (polyPack (PolyCount.length polyFirstFrame).binary polyAfterFrame).comp body.poly⟩

private def num (n B u i r s : Word) : Word :=
  plus (dbl (plus (times (plus (times u n) i) B) r)) s

private def emitEdge (x y : Word) := pack (pack x y) empty

private def entry (count : Bool) : Word :=
  let u := read 7; let i := read 6; let r := read 5; let s := read 4
  let v := read 3; let j := read 2; let t := read 1; let z := read 0
  let x := num (read 9) (cap 8) u i r s
  let y := num (read 9) (cap 8) v j t z
  let fill := either (eqn u v) (hasEdge (read 10) i j)
  let direct := choose (oddDot r t) (eqn s one) ⟨_, polyNotB (eqn s one).poly⟩
  let dir := either (eqn i j) (both fill direct)
  let point := choose (eqn i j) (either (eqn u v) (lt i (read 11)))
    (choose fill (eqn s empty) (eqn i i))
  branch (lt x y) (if count then branch point (lit [true]) empty
    else branch dir (emitEdge x y) (emitEdge y x)) empty

private def forVertex (d : ℕ) (body : Word) : Word :=
  loop two (loop (bound (d + 1)) (branch (lt (read 0) (read (d + 3)))
    (loop (copies (d + 2)) (loop two body)) empty))

private def allPairs (count : Bool) := forVertex 0 (forVertex 4 (entry count))

private def main : Word :=
  let yes := lit (bitEncode ((1, [], 0) : LinearOrderingTournamentInstance))
  let bad : Test := ⟨_, (tail 1).poly.comp polyIsEmpty⟩
  let total := dbl (times (dbl (read 1)) (cap 0))
  branch (either bad (lt (read 1) (read 3))) empty (branch (eqn (read 3) empty) yes
    (pack total (pack (allPairs false) (len (allPairs true)))))

private def reduce (x : Bits) := main.run (delimit x ++ cliqueToDensest x)

private lemma poly_reduce : IsPolyTime reduce :=
  (polyPack input.poly isPolyTime_cliqueToDensest).comp main.poly

private def extend (p : Vertex) (s : Bits) := push p.2.2 (push p.2.1 (push p.1.2 (push p.1.1 s)))

private lemma tail_succ (d : ℕ) (s : Bits) :
    (tail (d + 1)).run s = (tail d).run (afterFrame s) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change afterFrame ((tail (d + 1)).run s) = afterFrame ((tail d).run (afterFrame s))
    rw [ih]

private lemma read_zero (a s : Bits) : (read 0).run (delimit a ++ s) = a := firstFrame_delimit _ _
private lemma read_succ (d : ℕ) (a s : Bits) :
    (read (d + 1)).run (delimit a ++ s) = (read d).run s := by
  simp only [read, first, tail_succ, afterFrame_delimit]

private lemma guard_range (n m : ℕ) (h : n ≤ m) (f : ℕ → Bits) :
    (List.range m).flatMap (fun i => if i < n then f i else []) = (List.range n).flatMap f := by
  induction m, h using Nat.le_induction with
  | base =>
    exact List.flatMap_congr fun i hi => ite_eq_left (List.mem_range.mp hi)
  | succ m hm ih => simp [List.range_succ (n := m), ih, hm.not_gt]

private lemma flat_product {α β : Type} (l : List α) (r : List β) (f : α × β → Bits) :
    (l ×ˢ r).flatMap f = l.flatMap (fun a => r.flatMap fun b => f (a, b)) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.product_cons, ih, List.flatMap_map]

private lemma forVertex_eq (d : ℕ) (body : Word) (s : Bits) (x : Bits) (n : ℕ)
    (hx : (read d).run s = x) (hn : (read (d + 1)).run s = encodeNat n) (hle : n ≤ x.length) :
    (forVertex d body).run s =
      (vertices n (scale x.length ^ 4)).flatMap fun p => body.run (extend p s) := by
  simp only [forVertex, loop, two, bound, copies, branch, lt, empty, lit, push, read_succ,
    read_zero, hx, hn, decode_encodeNat, decide_eq_true_eq, vertices, flat_product, extend]
  exact List.flatMap_congr fun _ _ => guard_range n _ hle _

private def state (x : Bits) (n : ℕ) (es : List (ℕ × ℕ)) (k m : ℕ) :=
  delimit x ++ (delimit (encodeNat n) ++ (delimit (bitEncode es) ++
    (delimit (encodeNat k) ++ encodeNat m)))

private def output (count : Bool) (n B k : ℕ) (E : Adj) (p : Pair) : Bits :=
  if increasing n B p then
    if count then (if token E k p then [true] else []) else bitEncode [arc n B E p]
  else []

private lemma entry_eq (count : Bool) (x : Bits) (n : ℕ) (es : List (ℕ × ℕ)) (k m : ℕ)
    (p q : Vertex) :
    (entry count).run (extend q (extend p (state x n es k m))) =
      output count n (scale x.length ^ 4) k (adjacent es) (p, q) := by
  rcases p with ⟨⟨u, i⟩, r, s⟩
  rcases q with ⟨⟨v, j⟩, t, z⟩
  let w := extend ((v, j), t, z) (extend ((u, i), r, s) (state x n es k m))
  have hdot : (oddDot (read 5) (read 1)).run w = decide (wal r t = -1) := by
    apply oddDot_eq <;> simp only [w, extend, push, read_zero, read_succ]
  have hedge : (hasEdge (read 10) (read 6) (read 2)).run w = adjacent es i j := by
    rw [hasEdge_eq _ _ _ _ (E := es)] <;>
      simp only [w, state, extend, push, read_zero, read_succ, decode_encodeNat]
  have orient_eq : (decide (i = j) || ((decide (u = v) || adjacent es i j) &&
      (if decide (wal r t = -1) then decide (s = 1) else !decide (s = 1)))) =
      orient (adjacent es) (((u, i), r, s), (v, j), t, z) := by
    simp only [orient, direction, decide_eq_true_eq]
    split_ifs <;> simp_all
  have token_eq : (if decide (i = j) then (decide (u = v) || decide (i < k))
      else if (decide (u = v) || adjacent es i j) then decide (s = 0) else true) =
      token (adjacent es) k (((u, i), r, s), (v, j), t, z) := by
    simp [token]
  change (entry count).run w = _
  cases count <;>
    simp only [entry, branch, choose, both, either, lt, eqn, emitEdge, pack, num, plus, times,
      dbl, cap, copies, one, empty, lit, Bool.false_eq_true, ↓reduceIte, hdot, hedge] <;>
    simp only [w, extend, state, push, read_zero, read_succ, BinaryNatEncoding.bitEncode_nat,
      decode_encodeNat,
      show decodeNat [] = 0 from rfl, decide_true, orient_eq, token_eq] <;>
    simp only [output, increasing, code, index, arc, Nat.mul_two, Bool.false_eq_true,
      ↓reduceIte, decide_eq_true_eq]
  split_ifs <;> rfl

private lemma allPairs_eq (count : Bool) (x : Bits) (n : ℕ) (es : List (ℕ × ℕ)) (k m : ℕ)
    (hn : n ≤ x.length) :
    let B := scale x.length ^ 4
    (allPairs count).run (state x n es k m) =
      (vertices n B ×ˢ vertices n B).flatMap (output count n B k (adjacent es)) := by
  dsimp only [allPairs]
  rw [forVertex_eq 0 _ _ x n (by simp [state, read_zero])
    (by simp [state, read_succ, read_zero]) hn, flat_product]
  apply List.flatMap_congr; intro p _
  rw [forVertex_eq 4 _ _ x n _ _ hn]
  · exact List.flatMap_congr fun q _ => entry_eq count x n es k m p q
  · simp only [extend, state, push, read_succ, read_zero]
  · simp only [extend, state, push, read_succ, read_zero]

private lemma output_arcs (l : List Pair) (n B k : ℕ) (E : Adj) :
    l.flatMap (output false n B k E) =
      bitEncode ((l.filter (increasing n B)).map (arc n B E)) := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    by_cases h : increasing n B p = true
    · rw [List.flatMap_cons, ih, List.filter_cons_of_pos h, List.map_cons]
      exact congrArg (· ++ _) (show output false n B k E p = bitEncode [arc n B E p] by
        simp [output, h]) |>.trans (PolyTime.bitEncode_append [arc n B E p] _).symm
    · simp [output, h, ih]

private lemma output_length (l : List Pair) (n B k : ℕ) (E : Adj) :
    (l.flatMap (output true n B k E)).length =
      ((l.filter (increasing n B)).filter (token E k)).length := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    rw [List.flatMap_cons, List.length_append, ih]
    by_cases h : increasing n B p = true <;> by_cases ht : token E k p = true <;>
      simp [output, h, ht, Nat.add_comm]

private lemma main_bad (x : Bits) : main.run (delimit x ++ []) = [] := by
  simp only [main, branch, either, tail, rest, input, Function.comp_apply, id_eq,
    afterFrame_delimit, List.isEmpty_nil, Bool.true_or, ↓reduceIte, empty, lit]

private lemma main_eq (x : Bits) (n : ℕ) (es : List (ℕ × ℕ)) (k m : ℕ) (hn : n ≤ x.length) :
    main.run (state x n es k m) =
      if n < k then [] else if k = 0 then bitEncode ((1, [], 0) : LinearOrderingTournamentInstance)
      else bitEncode (tournament n (scale x.length ^ 4) k (adjacent es)) := by
  have good : ((tail 1).run (state x n es k m)).isEmpty = false := by
    change (afterFrame (state x n es k m)).isEmpty = false
    rw [state, afterFrame_delimit]
    cases encodeNat n <;> rfl
  have h₁ : (read 1).run (state x n es k m) = encodeNat n := by simp [state, read_succ, read_zero]
  have h₃ : (read 3).run (state x n es k m) = encodeNat k := by simp [state, read_succ, read_zero]
  have h₀ : (read 0).run (state x n es k m) = x := read_zero _ _
  simp only [main, branch, either, lt, eqn, pack, empty, lit, len, times, dbl, plus, cap, copies,
    Function.comp_apply, good, h₀, h₁, h₃, BinaryNatEncoding.bitEncode_nat, decode_encodeNat,
    show decodeNat [] = 0 from rfl,
    Bool.false_or, decide_eq_true_eq, allPairs_eq _ _ _ _ _ _ hn, output_arcs, output_length]
  rw [← Nat.two_mul n, ← Nat.mul_two]
  rfl

/-! ### Acceptance, including malformed encodings -/

open Cslib.Complexity.Karp (cliqueDec decodeKG encodeKG kgDec kgDec_encodeKG_eq_true
  decodeKG_eq_some_iff kgDec_of_decodeKG_eq_none toGraph adjBits)

private lemma adjacent_iff (es : List (ℕ × ℕ)) (i j : ℕ) :
    adjacent es i j = true ↔ (i, j) ∈ es ∨ (j, i) ∈ es := by
  simp only [adjacent, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨a, b⟩, hm, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact .inl hm
    · exact .inr hm
  · rintro (h | h)
    · exact ⟨_, h, .inl ⟨rfl, rfl⟩⟩
    · exact ⟨_, h, .inr ⟨rfl, rfl⟩⟩

private lemma adjacent_symm (es : List (ℕ × ℕ)) (i j : ℕ) : adjacent es i j = adjacent es j i := by
  rw [Bool.eq_iff_iff, adjacent_iff, adjacent_iff, or_comm]

private lemma clique_iff {n k : ℕ} {bits : Bits}
    (hb : bits.length = (Cslib.Complexity.Karp.pairs n).length) :
    (∃ s, (toGraph n bits).IsNClique k s) ↔ HasClique (adjacent (edgesOfBits n bits)) n k := by
  rw [exists_natClique_iff]
  constructor
  · rintro ⟨S, hs, hk, he⟩
    refine ⟨S, fun i hi => mem_range.mpr (hs i hi), hk, ?_⟩
    intro i hi j hj hij
    rw [adjacent_iff]
    rcases lt_or_gt_of_ne hij with h | h
    · exact .inl ((mem_edges hb h (hs _ hj)).mpr (he i hi j hj h))
    · exact .inr ((mem_edges hb h (hs _ hi)).mpr (he j hj i hi h))
  · rintro ⟨S, hs, hk, he⟩
    refine ⟨S, fun i hi => mem_range.mp (hs hi), hk, ?_⟩
    intro i hi j hj hij
    apply (mem_edges hb hij (mem_range.mp (hs hj))).mp
    exact ((adjacent_iff ..).mp (he i hi j hj hij.ne)).resolve_right fun hr =>
      hij.not_gt (edge_increasing hr).1

private lemma good_input (x : Bits) (n : ℕ) (es : List (ℕ × ℕ)) (k m : ℕ) (hn : n ≤ x.length) :
    linearOrderingTournamentDec (main.run (state x n es k m)) = true ↔
      HasClique (adjacent es) n k := by
  rw [main_eq x n es k m hn]
  split
  · rename_i h
    have hno : ¬HasClique (adjacent es) n k := by
      rintro ⟨S, hs, he, -⟩
      have := card_le_card hs
      rw [card_range, he] at this; omega
    rw [show linearOrderingTournamentDec [] = false by rfl]; simp [hno]
  split
  · rename_i h; subst k
    have ht : HasClique (adjacent es) n 0 := ⟨∅, empty_subset _, rfl, by simp⟩
    have hw : WellFormed (1, [], 0) := by simp [WellFormed]
    have hf : LinearOrderingTournamentFeasible (1, [], 0) :=
      ⟨[0], by decide, [], by decide, le_rfl, by simp⟩
    simp [linearOrderingTournamentDec, bitDecode_bitEncode, hw, hf, ht]
  have hq : 2 ≤ scale x.length := by unfold scale; nlinarith
  have hlarge : 16 * n ^ 2 < scale x.length := by unfold scale; nlinarith
  have hpos : 0 < scale x.length := by omega
  have hw := tournament_wf (n := n) (B := scale x.length ^ 4) (by omega) (by positivity)
    k (adjacent es)
  simp only [linearOrderingTournamentDec, bitDecode_bitEncode, decide_eq_true_eq, hw, true_and]
  refine ⟨fun hf => ?_, complete hq⟩
  obtain ⟨l, _, hl⟩ := (feasible_iff ..).mp hf
  by_contra hc
  exact hl.not_gt (sound (by omega) hq hlarge (adjacent_symm es) hc _)

private lemma reduce_correct (x : Bits) : cliqueDec x = linearOrderingTournamentDec (reduce x) := by
  have no : linearOrderingTournamentDec [] = false := rfl
  unfold reduce
  cases h : decodeKG x with
  | none =>
    rw [cliqueToDensest, h, main_bad, no]
    exact kgDec_of_decodeKG_eq_none h
  | some v =>
    obtain ⟨k, n, bits⟩ := v
    rw [cliqueToDensest, h]
    have hx := decodeKG_eq_some_iff.mp h
    subst x
    apply Bool.eq_iff_iff.mpr
    change kgDec _ _ = true ↔ _
    rw [kgDec_encodeKG_eq_true]
    by_cases hb : bits.length = (Cslib.Complexity.Karp.pairs n).length
    · simp only [hb, true_and, ↓reduceIte, clique_iff hb]
      exact (good_input (encodeKG k n bits) n (edgesOfBits n bits) k (k.choose 2)
        (by simp [encodeKG]; omega)).symm
    · simp only [hb, ↓reduceIte, main_bad, no, false_and, Bool.false_eq_true]

/-- **SAT reduces to LINEAR ORDERING (TOURNAMENTS).** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: M. R. Garey and D. S. Johnson, *Computers and
Intractability* (1979), LINEAR ORDERING; N. Alon, "Ranking tournaments" (2006) and the feedback
arc set literature. -/
public theorem satDec_polyManyOneRed_linearOrderingTournament :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec linearOrderingTournamentDec :=
  Cslib.Complexity.PolyManyOneRed.trans Cslib.Complexity.Karp.satDec_polyManyOneRed_cliqueDec
    ⟨reduce, poly_reduce, reduce_correct⟩

end MetaMathlibExt.Complexity.NPComplete.LinearOrderingTournament
