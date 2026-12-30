/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.TriangleRamseyMinimal.Minimality
import MathlibExt.Combinatorics.TriangleRamseyMinimal.Control
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-!
# The upper bound for the least minimum degree

Sum the charges for vertices, ordered pairs of distinct vertices, blocks,
and disjoint cuts. Suppose the old mask `B` contains at most `k² / 100` pairs
in `S.sym2` for every `k`-set `S`. At each time `i ≤ steps` with total charge
below one, choosing an active cut in each such `S` in the current graph gives
at least `k² * q i / 50` fresh open pairs in `S`.
After a round, remove the old mask and keep the remaining pairs as a new
label class. The resulting pattern gives the required minimum degree bound.
-/

noncomputable section

namespace MathlibExt.Combinatorics.TriangleRamseyMinimal

namespace Scale

variable {V : Type} [Fintype V] [DecidableEq V] (s : Scale)

private abbrev Pair (V : Type) := {p : V × V // p.1 ≠ p.2}
private abbrev Local (V : Type) := V ⊕ V ⊕ Pair V ⊕ Pair V ⊕ Pair V
private abbrev Blocks (V : Type) [Fintype V] (k : ℕ) :=
  ↥((Finset.univ : Finset V).powersetCard k)
private abbrev Cuts (V : Type) [Fintype V] [DecidableEq V] (k : ℕ) :=
  {p : Blocks V k × Blocks V k // Disjoint p.1.val p.2.val}
private abbrev Global (V : Type) [Fintype V] [DecidableEq V] :=
  Blocks V s.k ⊕ Blocks V s.k ⊕ Blocks V s.k ⊕ Cuts V (s.k / 4)

private def localCost (i : ℕ) (A : Board V) : Local V → ℝ
  | .inl x => s.freeCost i x A
  | .inr (.inl x) => s.degreeCost i x A
  | .inr (.inr (.inl p)) => s.commonCost i p.val.1 p.val.2 A
  | .inr (.inr (.inr (.inl p))) => s.bothCost i p.val.1 p.val.2 A
  | .inr (.inr (.inr (.inr p))) => s.mixedCost i p.val.1 p.val.2 A

private def globalCost (B : Finset (Sym2 V)) (i : ℕ) (A : Board V) : s.Global V → ℝ
  | .inl S => s.openCost i S.val.sym2 A
  | .inr (.inl S) => s.keptCost i S.val.sym2 A
  | .inr (.inr (.inl S)) => s.freshCost i (S.val.sym2 \ B) A
  | .inr (.inr (.inr p)) =>
    let X := p.val.1.val
    let Y := p.val.2.val
    s.cutCost i (crossing X Y \ B) X Y A

private def cost (B : Finset (Sym2 V)) (i : ℕ) (A : Board V) : Local V ⊕ s.Global V → ℝ :=
  Sum.elim (s.localCost i A) (s.globalCost B i A)

variable {s} {B : Finset (Sym2 V)} {i : ℕ} {A : Board V}

private theorem each (h : ∑ t, s.cost B i A t < 1) (t : Local V ⊕ s.Global V) :
    s.cost B i A t < 1 := by
  refine lt_of_le_of_lt (Finset.single_le_sum (f := s.cost B i A) ?_ (Finset.mem_univ t)) h
  rintro ((x | x | p | p | p) | (S | S | S | p)) _
  all_goals try exact (Real.exp_pos _).le
  simp only [cost, Sum.elim_inr, globalCost, cutCost]
  split
  · exact (Real.exp_pos _).le
  · exact le_rfl

private theorem good (hi : i ≤ s.steps) (h : ∑ t, s.cost B i A t < 1) : s.Good i A := by
  have hl (t : Local V) : s.localCost i A t < 1 := each h (.inl t)
  constructor
  · intro x
    have he := (lt_of_charge_lt_one (s.slope_pos _) (hl (.inl x))).le.trans (s.open_limit hi)
    exact (div_le_iff₀ (s.q_pos i)).mp he
  · intro x
    exact (lt_of_charge_lt_one (s.slope_pos _) (hl (.inr (.inl x)))).le.trans (s.degree_limit hi)
  · intro x y hne
    have he := hl (.inr (.inr (.inl ⟨(x, y), hne⟩)))
    exact (lt_of_charge_lt_one (s.slope_pos _) he).le.trans (s.common_limit hi)
  · intro x y hne
    have he := hl (.inr (.inr (.inr (.inl ⟨(x, y), hne⟩))))
    exact (div_le_iff₀ (pow_pos (s.q_pos i) 2)).mp
      ((lt_of_charge_lt_one (s.slope_pos _) he).le.trans (s.open_limit hi))
  · intro x y hne
    have he := hl (.inr (.inr (.inr (.inr ⟨(x, y), hne⟩))))
    exact (div_le_iff₀ (s.q_pos i)).mp
      ((lt_of_charge_lt_one (s.slope_pos _) he).le.trans (s.mixed_limit hi))

private theorem next (hv : Fintype.card V = s.n)
    (hb : ∀ S : Finset V, S.card = s.k → ((B ∩ S.sym2).card : ℝ) ≤ (s.k : ℝ) ^ 2 / 100)
    (hi : i < s.steps) (hs : A.Legal) (h : ∑ t, s.cost B i A t < 1) :
    ∃ w, A.Balanced (s.pick i) s.rate w ∧
      ∀ t, w.mean (fun a ↦ s.cost B (i + 1) (A.play a) t) ≤ s.cost B i A t := by
  have hg := good hi.le h
  obtain ⟨w, hw⟩ := s.weights A hv hi.le hs hg
  refine ⟨w, hw, ?_⟩
  rintro ((x | x | p | p | p) | (S | S | S | p))
  · exact free_step hv hw hg hi x
  · exact degree_step hw hg hs x
  · exact common_step hw hg hs hi.le p.property
  · exact both_step hv hw hg hs hi p.property
  · exact mixed_step hw hg hs hi p.property
  · exact open_step hw hg hi (Finset.mem_powersetCard.mp S.property).2.le (Finset.Subset.refl _)
  · exact kept_step hw hs (open_bound hi.le (Finset.mem_powersetCard.mp S.property).2
      (each h (.inr (.inl S))))
  · have hS := (Finset.mem_powersetCard.mp S.property).2
    refine fresh_step hw hs (fresh_bound hi.le hg hS (hb _ hS) ?_)
    intro X Y hx hy hd
    exact each h (.inr (.inr (.inr (.inr ⟨(⟨X, Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, hx⟩⟩, ⟨Y, Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, hy⟩⟩), hd⟩))))
  · exact cut_step hw hg hi (Finset.mem_powersetCard.mp p.val.1.property).2
      (Finset.mem_powersetCard.mp p.val.2.property).2 p.property Finset.sdiff_subset

private theorem local_card (hv : Fintype.card V = s.n) :
    Fintype.card (Local V) ≤ 5 * s.n ^ 2 := by
  have hp : Fintype.card (Pair V) ≤ s.n ^ 2 := by
    refine (Fintype.card_subtype_le _).trans ?_
    rw [Fintype.card_prod, hv, sq]
  simp only [Local, Fintype.card_sum, hv]
  have h := Nat.le_self_pow (by decide : 2 ≠ (0 : ℕ)) s.n
  omega

private theorem global_card (hv : Fintype.card V = s.n) :
    Fintype.card (s.Global V) ≤ 4 * s.n ^ (2 * s.k) := by
  have hn : 1 ≤ s.n := by exact_mod_cast (show 1 ≤ (s.n : ℝ) by
    rw [s.size]; exact one_le_pow₀ s.m_one)
  have hh (j : ℕ) (hj : j ≤ s.k) : Fintype.card (Blocks V j) ≤ s.n ^ s.k := by
    unfold Blocks
    rw [Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, hv]
    exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_right hn hj)
  have hc : Fintype.card (Cuts V (s.k / 4)) ≤ s.n ^ (2 * s.k) := by
    refine (Fintype.card_subtype_le _).trans ?_
    rw [Fintype.card_prod, two_mul, pow_add]
    exact Nat.mul_le_mul (hh _ (Nat.div_le_self _ _)) (hh _ (Nat.div_le_self _ _))
  have hu := (hh _ le_rfl).trans (Nat.pow_le_pow_right hn (by omega : s.k ≤ 2 * s.k))
  simp only [Global, Fintype.card_sum]
  omega

private theorem total_exp {T : Type} [Fintype T] (f : T → ℝ) (n a k : ℕ)
    (hn : 0 < (n : ℝ)) (hc : Fintype.card T ≤ a * n ^ k)
    (h : ∀ t, f t ≤ Real.exp (-(20 + k * Real.log n))) :
    ∑ t, f t ≤ (a : ℝ) / 21 := by
  have he : Real.exp (-(20 + k * Real.log n)) = 1 / (Real.exp 20 * (n : ℝ) ^ k) := by
    rw [Real.exp_neg, Real.exp_add, Real.exp_nat_mul, Real.exp_log hn, one_div]
  have h' : (Fintype.card T : ℝ) ≤ a * (n : ℝ) ^ k := by exact_mod_cast hc
  refine (Finset.sum_le_card_nsmul _ _ _ (fun t _ ↦ h t)).trans ?_
  rw [nsmul_eq_mul, Finset.card_univ, he, ← mul_div_assoc, mul_one]
  rw [div_le_div_iff₀ (mul_pos (Real.exp_pos _) (pow_pos hn k)) (by norm_num)]
  linarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp 20)
    (show 0 ≤ (a : ℝ) * (n : ℝ) ^ k by positivity)]

private theorem initial {θ R b u v y z : ℝ} (hθ : 0 ≤ θ) (hy : y ≤ b) (hR : z ≤ θ * R) :
    charge θ (line 0 b R θ u v) y ≤ Real.exp (-z) := by
  rw [charge, Real.exp_le_exp, line, Nat.cast_zero, zero_mul]
  linarith [mul_le_mul_of_nonneg_left hy hθ]

private theorem log_bounds (s : Scale) :
    1 ≤ Real.log s.n ∧ Real.log s.n ≤ 100 * s.m := by
  rw [s.size, Real.log_pow]
  push_cast
  have he := Real.log_le_sub_one_of_pos (inv_pos.mpr s.m_pos)
  rw [Real.log_inv] at he
  have hi : (s.m : ℝ)⁻¹ ≤ 1 / 2 := by
    rw [inv_le_iff_one_le_mul₀ s.m_pos]
    linarith [s.big]
  constructor <;> linarith [Real.log_le_sub_one_of_pos s.m_pos]

private theorem local_penalty (s : Scale) {a b : ℕ} {x : ℝ}
    (hx : (s.m : ℝ) ^ b ≤ x) (ha : a + 2 ≤ b) :
    20 + 2 * Real.log s.n ≤ s.slope a * (x / 3) := by
  have he : 3 * (20 + 2 * Real.log s.n) ≤ (s.m : ℝ) ^ 2 := by
    linarith [s.log_bounds.2, s.big, s.absorb (a := 1) (b := 2) (c := 1000)
      (by norm_num) (by decide)]
  rw [slope, div_mul_eq_mul_div, one_mul, le_div_iff₀ (pow_pos s.m_pos _), le_div_iff₀
    (by norm_num)]
  have hu := mul_le_mul_of_nonneg_right he (pow_pos s.m_pos a).le
  rw [← pow_add] at hu
  linarith [(pow_le_pow_right₀ s.m_one (show 2 + a ≤ b by omega)).trans hx]

private theorem local_start (hv : Fintype.card V = s.n) (t : Local V) :
    s.localCost 0 (Board.start V) t ≤ Real.exp (-(20 + 2 * Real.log s.n)) := by
  have h (S : Finset V) : (S.card : ℝ) ≤ s.n :=
    Nat.cast_le.mpr ((Finset.card_le_univ S).trans_eq hv)
  rcases t with x | x | p | p | p
  · apply initial (s.slope_pos _).le _ (s.local_penalty s.size.ge (by decide))
    rw [q, pow_zero, div_one]
    exact h _
  · apply initial (s.slope_pos _).le _ (s.local_penalty s.low (by decide))
    simp [Board.start, nbr]
  · apply initial (s.slope_pos _).le _ (s.local_penalty le_rfl (by decide))
    simp [Board.common, Board.start, nbr]
  · apply initial (s.slope_pos _).le _ (s.local_penalty s.size.ge (by decide))
    rw [q, pow_zero, one_pow, div_one]
    exact h _
  · apply initial (s.slope_pos _).le _ (s.local_penalty s.low (by decide))
    simp [Board.mixed, Board.start, nbr]

private theorem global_penalty (s : Scale) :
    let z := 20 + 2 * s.k * Real.log s.n
    z ≤ s.slope 40 * ((s.k : ℝ) ^ 2 / 200) ∧ z ≤ s.p * (s.k : ℝ) ^ 2 / 200 := by
  intro z
  have hl := mul_le_mul_of_nonneg_left s.log_bounds.1 s.k_pos.le
  have hz : z ≤ 3 * s.k * Real.log s.n := by unfold z; linarith [s.k_large]
  constructor
  · have hh : 600 * Real.log s.n * (s.m : ℝ) ^ 40 ≤ s.k := by
      have he := mul_le_mul_of_nonneg_right s.log_bounds.2 (pow_pos s.m_pos 40).le
      have hu := s.absorb (a := 41) (b := 50) (by norm_num : (60000 : ℝ) ≤ 10 ^ 24)
        (by decide)
      linarith [s.k_low]
    rw [slope, div_mul_eq_mul_div, one_mul, le_div_iff₀ (pow_pos s.m_pos _),
      le_div_iff₀ (by norm_num)]
    linarith [mul_le_mul_of_nonneg_right hh s.k_pos.le,
      mul_le_mul_of_nonneg_right hz (pow_pos s.m_pos 40).le]
  · linarith [mul_le_mul_of_nonneg_right s.hits s.k_pos.le, s.k_large]

private theorem all_open {X Y : Finset V} (hd : Disjoint X Y) :
    (Board.start V).free ∩ (crossing X Y \ B) = crossing X Y \ B := by
  apply Finset.inter_eq_right.mpr
  intro e he
  induction e using Sym2.ind with | _ x y =>
  have h := mem_crossing.mp (Finset.mem_sdiff.mp he).1
  have hn : x ≠ y := by
    rintro rfl
    exact h.elim (fun g ↦ Finset.disjoint_left.mp hd g.1 g.2)
      (fun g ↦ Finset.disjoint_left.mp hd g.1 g.2)
  simp [Board.start, hn]

private theorem global_start (s : Scale) (B : Finset (Sym2 V)) (t : s.Global V) :
    s.globalCost B 0 (Board.start V) t ≤ Real.exp (-(20 + 2 * s.k * Real.log s.n)) := by
  obtain ⟨hp, hq⟩ := s.global_penalty
  rcases t with S | S | S | p
  · apply initial (s.slope_pos _).le _ hp
    rw [q, pow_zero, div_one]
    exact Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_right)
  · apply initial (by norm_num : (0 : ℝ) ≤ 1 / 2)
    · simp [Board.start]
    · have hn : 0 ≤ s.p := div_nonneg s.d_pos.le s.n_pos.le
      linarith [mul_nonneg hn (sq_nonneg (s.k : ℝ))]
  · simp only [globalCost, freshCost, Board.start, Finset.empty_inter, Finset.card_empty,
      Nat.cast_zero, target, zero_mul, charge, Real.exp_le_exp]
    linarith
  · simp only [globalCost, cutCost]
    split
    · apply initial (s.slope_pos _).le _ hp
      rw [q, pow_zero, div_one, all_open p.property]
    · exact (Real.exp_pos _).le

private theorem start_mass (hv : Fintype.card V = s.n) (B : Finset (Sym2 V)) :
    ∑ t, s.cost B 0 (Board.start V) t < 1 := by
  have hl := total_exp (s.localCost 0 (Board.start V)) s.n 5 2 s.n_pos
    (local_card hv) (by simpa using local_start hv)
  have hg := total_exp (s.globalCost B 0 (Board.start V)) s.n 4 (2 * s.k) s.n_pos
    (global_card hv) (by simpa using global_start s B)
  rw [Fintype.sum_sum_type]
  simp only [cost, Sum.elim_inl, Sum.elim_inr]
  push_cast at hl hg
  linarith

-- A fresh class is a triangle-free graph disjoint from the old mask. The
-- count bound is needed for the following rounds, even on blocks already hit.
private theorem one_round (hv : Fintype.card V = s.n)
    (hb : ∀ S : Finset V, S.card = s.k → ((B ∩ S.sym2).card : ℝ) ≤ (s.k : ℝ) ^ 2 / 100) :
    ∃ E : Finset (Sym2 V), Disjoint E B ∧
      (∀ x y z, s(x, y) ∈ E → s(y, z) ∈ E → s(z, x) ∈ E → False) ∧
      ∀ S : Finset V, S.card = s.k → (E ∩ S.sym2).Nonempty ∧
        ((E ∩ S.sym2).card : ℝ) ≤ 4 * s.p * (s.k : ℝ) ^ 2 := by
  have hrun := iterate_choice (Move V) s.steps Finset.univ (fun _ ↦ Board.Legal)
    (s.cost B) (Board.start V) Board.start_legal (start_mass hv B)
  have hfinal : ∃ A : Board V, A.Legal ∧ ∑ t, s.cost B s.steps A t < 1 := by
    apply hrun
    intro i hi A hs h
    obtain ⟨w, hw, hm⟩ := next hv hb hi hs h
    exact ⟨w, A.play, fun _ ↦ hw.legal hs, fun t _ ↦ hm t⟩
  obtain ⟨A, hs, h⟩ := hfinal
  refine ⟨A.kept \ B, Finset.disjoint_left.mpr (fun _ he ↦ (Finset.mem_sdiff.mp he).2),
    ?_, ?_⟩
  · intro x y z h1 h2 h3
    rw [Sym2.eq_swap] at h3
    exact hs.path x y z (.inl (Finset.mem_sdiff.mp h1).1)
      (Finset.mem_sdiff.mp h3).1 (Finset.mem_sdiff.mp h2).1
  · intro S hS
    let T : Blocks V s.k := ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS⟩⟩
    constructor
    · have hpos : 0 < ((A.kept ∩ (S.sym2 \ B)).card : ℝ) :=
        hit_pos s.target_end (each h (.inr (.inr (.inr (.inl T)))))
      have he : (A.kept \ B) ∩ S.sym2 = A.kept ∩ (S.sym2 \ B) := by
        ext
        simp only [Finset.mem_sdiff, Finset.mem_inter]
        tauto
      rw [he]
      exact Finset.card_pos.mp (Nat.cast_pos.mp hpos)
    · have he := each h (.inr (.inr (.inl T)))
      have hu := (lt_of_charge_lt_one (by norm_num : (0 : ℝ) < 1 / 2) he).le.trans
        (s.kept_limit le_rfl)
      exact (Nat.cast_le.mpr (Finset.card_le_card (Finset.inter_subset_inter
        Finset.sdiff_subset (Finset.Subset.refl S.sym2)))).trans hu

private theorem rounds (hv : Fintype.card V = s.n) (j : ℕ)
    (hj : j * s.p ≤ 1 / 10 ^ 4) :
    ∃ (B : Finset (Sym2 V)) (E : ℕ → Finset (Sym2 V)),
      (∀ S : Finset V, S.card = s.k →
        ((B ∩ S.sym2).card : ℝ) ≤ j * (4 * s.p * (s.k : ℝ) ^ 2)) ∧
      (∀ a < j, E a ⊆ B) ∧
      (∀ a < j, ∀ b < j, a ≠ b → Disjoint (E a) (E b)) ∧
      (∀ a < j, ∀ x y z, s(x, y) ∈ E a → s(y, z) ∈ E a → s(z, x) ∈ E a → False) ∧
      (∀ a < j, ∀ S : Finset V, S.card = s.k → (E a ∩ S.sym2).Nonempty) := by
  induction j with
  | zero => exact ⟨∅, fun _ ↦ ∅, by simp⟩
  | succ j ih =>
    have hp : 0 ≤ s.p := div_nonneg s.d_pos.le s.n_pos.le
    push_cast at hj
    have hj' : j * s.p ≤ 1 / 10 ^ 4 := by linarith
    obtain ⟨B, E, hb, hE, hd, ht, hh⟩ := ih hj'
    have hmask (S : Finset V) (hs : S.card = s.k) :
        ((B ∩ S.sym2).card : ℝ) ≤ (s.k : ℝ) ^ 2 / 100 := by
      linarith [hb S hs, mul_le_mul_of_nonneg_right hj' (sq_nonneg (s.k : ℝ)),
        sq_nonneg (s.k : ℝ)]
    obtain ⟨F, hf, hg, hs⟩ := one_round hv hmask
    refine ⟨B ∪ F, fun a ↦ if a = j then F else E a, ?_, ?_, ?_, ?_, ?_⟩
    · intro S hS
      have he : (B ∪ F) ∩ S.sym2 = (B ∩ S.sym2) ∪ (F ∩ S.sym2) := by
        ext
        simp only [Finset.mem_union, Finset.mem_inter]
        tauto
      rw [he]
      refine (Nat.cast_le.mpr (Finset.card_union_le _ _)).trans ?_
      push_cast
      linarith [hb S hS, (hs S hS).2]
    · intro a ha
      dsimp only
      split
      · exact Finset.subset_union_right
      · exact (hE a (by omega)).trans Finset.subset_union_left
    · intro a ha b hb hne
      dsimp only
      split_ifs with ha' hb'
      · exact (hne (ha'.trans hb'.symm)).elim
      · exact Finset.disjoint_of_subset_right (hE b (by omega)) hf
      · exact Finset.disjoint_of_subset_left (hE a (by omega)) hf.symm
      · exact hd a (by omega) b (by omega) hne
    · intro a ha
      dsimp only
      split
      · exact hg
      · exact ht a (by omega)
    · intro a ha S hS
      dsimp only
      split
      · exact (hs S hS).1
      · exact hh a (by omega) S hS

private theorem pattern_bound {r : ℕ} (hr : 0 < r) (s : Scale)
    (hk : r * s.k ≤ s.n) (hp : r * s.p ≤ 1 / 10 ^ 4) :
    TriangleRamseyMinimalThetaWanted.sRamsey r ≤ s.n := by
  classical
  let := Fin.pos_iff_nonempty.mp hr
  obtain ⟨_, E, _, _, hd, ht, hh⟩ := rounds (Fintype.card_fin s.n) r hp
  let P : Pattern (Fin s.n) (Fin r) := {
    edge := fun x y c ↦ s(x, y) ∈ E c.val
    symm := by
      intro x y c h
      rwa [Sym2.eq_swap]
    unique := by
      intro x y c d e f
      by_contra hn
      exact Finset.disjoint_left.mp (hd c c.isLt d d.isLt (fun h ↦ hn (Fin.ext h))) e f
    avoid := fun {x y z c} ↦ ht _ c.isLt x y z }
  rw [← Nat.card_fin s.n]
  apply TriangleRamseyMinimalThetaWanted.sRamsey_le_of_pattern hr P
  intro c
  obtain ⟨a, ha⟩ := Fintype.exists_le_card_fiber_of_mul_le_card c
    (by simpa using hk : Fintype.card (Fin r) * s.k ≤ Fintype.card (Fin s.n))
  obtain ⟨S, hS, he⟩ := Finset.exists_subset_card_eq ha
  obtain ⟨e, hf⟩ := hh _ a.isLt S he
  induction e using Sym2.ind with | _ x y =>
  obtain ⟨hg, hxy⟩ := Finset.mem_inter.mp hf
  obtain ⟨hx, hy⟩ := Finset.mk_mem_sym2_iff.mp hxy
  have h1 := (Finset.mem_filter.mp (hS hx)).2
  have h2 := (Finset.mem_filter.mp (hS hy)).2
  exact ⟨x, y, h1.symm ▸ hg, h1.trans h2.symm⟩

end Scale

end MathlibExt.Combinatorics.TriangleRamseyMinimal

namespace MathlibExt.Combinatorics.TriangleRamseyMinimalThetaWanted

/-- For all sufficiently large `r`, the least minimum degree of
a triangle-Ramsey-minimal graph is at most
`4 * 10 ^ 18 * r ^ 2 * log r`. -/
public theorem eventual_upper : ∀ᶠ r : ℕ in Filter.atTop,
    (sRamsey r : ℝ) ≤ 4 * 10 ^ 18 * (r : ℝ) ^ 2 * Real.log r := by
  filter_upwards [TriangleRamseyMinimal.Scale.eventually_scale,
    Filter.eventually_gt_atTop 0] with r hr hp
  obtain ⟨s, hk, hn, hq⟩ := hr
  exact (Nat.cast_le.mpr (s.pattern_bound hp hk hq)).trans hn

end MathlibExt.Combinatorics.TriangleRamseyMinimalThetaWanted
