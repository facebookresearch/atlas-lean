/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.NielsenLengths.Normalize
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation

/-!
# Correlations of moves at disjoint and adjacent pairs of labels

For a normalized cocycle on a finite alphabet and two moves on four
distinct indices, four times the inner product of
their displacements is a squared norm. Sum the eight oriented moves at each
unordered pair. By symmetry all correlations between sums on adjacent pairs
are equal. If positive, every correlation would be nonnegative and some
positive, contradicting the vanishing of the total. This gives a square-root
bound on sums over a star of distinct neighbors.
-/

@[expose] public noncomputable section

namespace MathlibExt.NielsenLengths

variable {G E : Type} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- For commuting elements, the inner product of the displacements summed
with their inverse partners is the squared norm of the change in the
second displacement under the first linear action. -/
theorem Displacement.defect (d : Displacement G E) (s t : G) (c : Commute s t) :
    inner ℝ (d.vec s + d.vec s⁻¹) (d.vec t + d.vec t⁻¹) =
      ‖d.vec t - d.act s (d.vec t)‖ ^ 2 := by
  have move (g : G) (v : E) :
      inner ℝ (d.vec g⁻¹) v = -inner ℝ (d.vec g) (d.act g v) := by
    rw [← (d.act g).inner_map_map, d.inverse, inner_neg_left]
  have move' (g : G) (v : E) :
      inner ℝ v (d.vec g⁻¹) = -inner ℝ (d.act g v) (d.vec g) := by
    rw [← (d.act g).inner_map_map, d.inverse, inner_neg_right]
  have eq : d.vec t - d.act s (d.vec t) = d.vec s - d.act t (d.vec s) := by
    apply sub_eq_sub_iff_add_eq_add.mpr
    rw [← d.mul, ← d.mul, c.eq]
  have both : inner ℝ (d.vec s⁻¹) (d.vec t⁻¹) =
      inner ℝ (d.act t (d.vec s)) (d.act s (d.vec t)) := by
    rw [← (d.act (s * t)).inner_map_map, d.act_mul s t (d.vec t⁻¹), d.inverse,
      map_neg,
      c.eq, d.act_mul, d.inverse, map_neg, inner_neg_left, inner_neg_right, neg_neg]
  rw [← real_inner_self_eq_norm_sq]
  conv_rhs => lhs; rw [eq]
  rw [inner_add_left, inner_add_right, inner_add_right, both, move, move',
    inner_sub_left, inner_sub_right, inner_sub_right]
  ring

variable {α : Type} [DecidableEq α]

/-- Four pairwise distinct labels, recorded in order. -/
def Four (i j k l : α) : Prop := i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l

private theorem fix_letter (x y z : α × Bool) (h : z.1 ≠ x.1) :
    move x y (letter z) = letter z := by
  unfold letter
  split <;> simp [move_other _ _ _ h]

/-- Two Nielsen moves on four distinct absolute indices commute, for any signs. -/
theorem commute_moves (x y z t : α × Bool) (h : Four x.1 y.1 z.1 t.1) :
    Commute (move x y) (move z t) := by
  obtain ⟨xy,xz,hxt,yz,_,zt⟩ := h
  change _ * _ = _ * _
  apply MulEquiv.toMonoidHom_injective
  apply FreeGroup.ext_hom
  intro i
  change move x y (move z t (FreeGroup.of i)) = move z t (move x y (FreeGroup.of i))
  by_cases hi : i = x.1
  · subst i
    have eq : move x y (move z t (letter x)) = move z t (move x y (letter x)) := by
      rw [fix_letter _ _ _ xz, move_self _ _ xy, map_mul, fix_letter _ _ _ xz,
        fix_letter _ _ _ yz]
    rcases x with ⟨a,s⟩
    cases s <;> simpa [letter] using eq
  by_cases hj : i = z.1
  · subst i
    have eq : move x y (move z t (letter z)) = move z t (move x y (letter z)) := by
      rw [fix_letter _ _ _ (Ne.symm xz), move_self _ _ zt, map_mul,
        fix_letter _ _ _ (Ne.symm xz), fix_letter _ _ _ (Ne.symm hxt)]
    rcases z with ⟨a,s⟩
    cases s <;> simpa [letter] using eq
  rw [move_other _ _ _ hj, move_other _ _ _ hi, move_other _ _ _ hj]

variable [Fintype α] {d : Displacement (MulAut (FreeGroup α)) E}

namespace Normalized

/-- For a normalized cocycle on a finite alphabet, suppose a signed
automorphism acts on every oriented letter by `relabel p`, with the
index map of `p` injective. Its linear part takes the displacement of a
move to the displacement of the relabeled move. -/
theorem map_move (h : Normalized d) (g : MulAut (FreeGroup α)) (p : α → α × Bool)
    (hg : Signed g) (inj : Function.Injective fun i => (p i).1)
    (act : ∀ z, g (letter z) = letter (relabel p z)) (x y : α × Bool) :
    d.act g (d.vec (move x y)) = d.vec (move (relabel p x) (relabel p y)) := by
  have eq := congrArg d.vec (transport _ _ inj act x y)
  rwa [d.mul, d.mul, h.fixed g hg, map_zero, zero_add, add_zero] at eq

omit [DecidableEq α] [Fintype α] in
private theorem inj4 (x y z t : α × Bool) (h : Four x.1 y.1 z.1 t.1) :
    Function.Injective fun i : Fin 4 => (![x,y,z,t] i).1 := by
  intro i j
  unfold Four at h
  fin_cases i <;> fin_cases j <;> simp <;> grind

/-- On a finite alphabet all ordered pairs of moves on four distinct labels have the same
displacement inner product for a normalized cocycle. -/
theorem disjoint_eq (h : Normalized d) (x y z t a b c f : α × Bool)
    (h₁ : Four x.1 y.1 z.1 t.1) (h₂ : Four a.1 b.1 c.1 f.1) :
    inner ℝ (d.vec (move x y)) (d.vec (move z t)) =
      inner ℝ (d.vec (move a b)) (d.vec (move c f)) := by
  obtain ⟨g,p,hg,inj,act,eq⟩ := match_letters ![x,y,z,t] ![a,b,c,f]
    (inj4 _ _ _ _ h₁) (inj4 _ _ _ _ h₂)
  rw [← (d.act g).inner_map_map, h.map_move g p hg inj act, h.map_move g p hg inj act,
    show relabel p x = a from eq 0, show relabel p y = b from eq 1,
    show relabel p z = c from eq 2, show relabel p t = f from eq 3]

/-- On four distinct labels the squared translation defect equals four
times the inner product of the move displacements for a normalized cocycle. -/
theorem disjoint_defect (h : Normalized d) (x y z t : α × Bool)
    (sep : Four x.1 y.1 z.1 t.1) :
    ‖d.vec (move z t) - d.act (move x y) (d.vec (move z t))‖ ^ 2 =
      4 * inner ℝ (d.vec (move x y)) (d.vec (move z t)) := by
  rw [← d.defect _ _ (commute_moves x y z t sep), move_inv, move_inv,
    inner_add_left, inner_add_right, inner_add_right,
    h.disjoint_eq x y z (t.1,!t.2) x y z t sep sep,
    h.disjoint_eq x (y.1,!y.2) z t x y z t sep sep,
    h.disjoint_eq x (y.1,!y.2) z (t.1,!t.2) x y z t sep sep]
  ring

/-- Sum of the four displacements with ordered absolute indices `i,j`. -/
def directed (d : Displacement (MulAut (FreeGroup α)) E) (i j : α) : E :=
  ∑ u : Bool, ∑ v : Bool, d.vec (move (i,u) (j,v))

/-- Sum over both orders and all signs of a pair of absolute indices. -/
def edge (d : Displacement (MulAut (FreeGroup α)) E) (i j : α) : E :=
  directed d i j + directed d j i

omit [Fintype α] in
private theorem diag (i : α) : edge d i i = 0 := by
  have m (u v : Bool) : move (i,u) (i,v) = 1 := move_same _ _ rfl
  simp [edge, directed, m]

private theorem total (h : Normalized d) : ∑ i, ∑ j, edge d i j = 0 := by
  have z : ∑ i, ∑ j, directed d i j = 0 := by
    have all := h.zero
    simp only [Fintype.sum_prod_type] at all
    rw [← all]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
  simp only [edge, Finset.sum_add_distrib, z, zero_add]
  rw [Finset.sum_comm]
  exact z

/-- For a normalized cocycle and four distinct absolute indices, the
inner product of a move displacement with the opposite edge sum is eight
times its inner product with any one move on that opposite edge. -/
theorem disjoint_edge (h : Normalized d) (x y z t : α × Bool)
    (sep : Four x.1 y.1 z.1 t.1) :
    inner ℝ (d.vec (move x y)) (edge d z.1 t.1) =
      8 * inner ℝ (d.vec (move x y)) (d.vec (move z t)) := by
  have aux (a b : α) (s : Four x.1 y.1 a b) :
      inner ℝ (d.vec (move x y)) (directed d a b) =
        4 * inner ℝ (d.vec (move x y)) (d.vec (move z t)) := by
    have eq (u v : Bool) := h.disjoint_eq x y (a,u) (b,v) x y z t s sep
    simp only [directed, inner_sum, eq, Finset.sum_const, Finset.card_univ, Fintype.card_bool,
      two_nsmul]
    ring
  rw [edge, inner_add_right, aux _ _ sep, aux _ _ (by unfold Four at *; grind)]
  ring

private theorem disjoint_nonneg (h : Normalized d) {i j k l : α} (sep : Four i j k l) :
    0 ≤ inner ℝ (edge d i j) (edge d k l) := by
  have aux (a b : α) (s : Four a b k l) : 0 ≤ inner ℝ (directed d a b) (edge d k l) := by
    simp only [directed, sum_inner]
    apply Finset.sum_nonneg
    intro u _
    apply Finset.sum_nonneg
    intro v _
    rw [h.disjoint_edge (a,u) (b,v) (k,true) (l,true) s]
    have ne := h.disjoint_defect (a,u) (b,v) (k,true) (l,true) s
    nlinarith [sq_nonneg ‖d.vec (move (k,true) (l,true)) -
      d.act (move (a,u) (b,v)) (d.vec (move (k,true) (l,true)))‖]
  rw [edge, inner_add_left]
  exact add_nonneg (aux i j sep) (aux j i (by unfold Four at *; grind))

/-- An unsigned permutation transports moves and edge sums simultaneously
by one linear isometry for a normalized cocycle. -/
theorem permute (h : Normalized d) (σ : Equiv.Perm α) :
    ∃ f : E ≃ₗᵢ[ℝ] E, (∀ i j u v, f (d.vec (move (i,u) (j,v))) =
      d.vec (move (σ i,u) (σ j,v))) ∧ ∀ i j, f (edge d i j) = edge d (σ i) (σ j) := by
  obtain ⟨g,p,hg,inj,act,eq⟩ := match_letters (fun i => (i,true)) (fun i => (σ i,true))
    Function.injective_id σ.injective
  have pe (i : α) : p i = (σ i,true) := eq i
  have e (i : α) (s : Bool) : relabel p (i,s) = (σ i,s) := by
    cases s <;> simp [relabel, pe]
  have m (i j : α) (u v : Bool) : d.act g (d.vec (move (i,u) (j,v))) =
      d.vec (move (σ i,u) (σ j,v)) := by rw [h.map_move g p hg inj act, e, e]
  exact ⟨d.act g, m, by intros; simp only [edge, directed, map_add, map_sum, m]⟩

omit [DecidableEq α] [Fintype α] in
private theorem inj3 (i j k : α) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    Function.Injective ![i,j,k] := by
  intro a b
  fin_cases a <;> fin_cases b <;> simp <;> grind

private theorem adjacent (h : Normalized d) (i j k a b c : α)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    inner ℝ (edge d i j) (edge d i k) = inner ℝ (edge d a b) (edge d a c) := by
  obtain ⟨σ,eq⟩ := Equiv.Perm.exists_extending_pair _ _ (inj3 i j k ij ik jk)
    (inj3 a b c ab ac bc)
  obtain ⟨f,_,hf⟩ := h.permute σ
  rw [← f.inner_map_map, hf, hf, show σ i = a from eq 0, show σ j = b from eq 1,
    show σ k = c from eq 2]

private theorem adjacent_nonpos (h : Normalized d) (i j k : α)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    inner ℝ (edge d i j) (edge d i k) ≤ 0 := by
  by_contra! pos
  have adj : ∀ a b c : α, a ≠ b → a ≠ c → b ≠ c →
      0 ≤ inner ℝ (edge d a b) (edge d a c) := by
    intro a b c ab ac bc
    rw [← h.adjacent i j k a b c ij ik jk ab ac bc]
    exact pos.le
  have flip (a b : α) : edge d a b = edge d b a := add_comm _ _
  have shares (a b c : α) (ab : a ≠ b) :
      0 ≤ inner ℝ (edge d a b) (edge d a c) := by
    by_cases ac : a = c
    · subst c
      rw [diag, inner_zero_right]
    by_cases bc : b = c
    · subst c
      rw [real_inner_self_eq_norm_sq]
      exact sq_nonneg _
    exact adj a b c ab ac bc
  have nonneg (a b : α) : 0 ≤ inner ℝ (edge d i j) (edge d a b) := by
    by_cases ab : a = b
    · subst b
      rw [diag, inner_zero_right]
    by_cases ia : i = a
    · subst a
      exact shares _ _ _ ij
    by_cases ib : i = b
    · subst b
      rw [flip a i]
      exact shares _ _ _ ij
    by_cases ja : j = a
    · subst a
      rw [flip i j]
      exact shares _ _ _ (Ne.symm ij)
    by_cases jb : j = b
    · subst b
      rw [flip i j, flip a j]
      exact shares _ _ _ (Ne.symm ij)
    exact h.disjoint_nonneg ⟨ij,ia,ib,ja,jb,ab⟩
  have zero := congrArg (inner ℝ (edge d i j)) h.total
  simp only [inner_sum, inner_zero_right] at zero
  have row := (Finset.sum_eq_zero_iff_of_nonneg
    (fun a _ => Finset.sum_nonneg fun b _ => nonneg a b)).mp zero i (Finset.mem_univ _)
  exact pos.ne' ((Finset.sum_eq_zero_iff_of_nonneg (fun b _ => nonneg i b)).mp
    row k (Finset.mem_univ _))

/-- Each move displacement has norm at most one for a normalized cocycle,
including the trivial moves with equal absolute indices. -/
theorem move_le (h : Normalized d) (x y : α × Bool) : ‖d.vec (move x y)‖ ≤ 1 := by
  by_cases eq : x.1 = y.1
  · simp [move_same x y eq]
  exact (h.unit x y eq).le

private theorem edge_le (h : Normalized d) (i j : α) : ‖edge d i j‖ ≤ 8 := by
  have aux (a b : α) : ‖directed d a b‖ ≤ 4 := by
    unfold directed
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _ : Bool, ∑ _ : Bool, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro u _
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun v _ => h.move_le _ _)
      _ = 4 := by simp; norm_num
  exact (norm_add_le _ _).trans (by linarith [aux i j, aux j i])

/-- For a normalized cocycle the squared norm of the sum of edge vectors
from `i` to a finite set of labels is at most 64 times its cardinality.
The term for `i` itself, if present, is zero. -/
theorem star (h : Normalized d) (i : α) (s : Finset α) :
    ‖∑ j ∈ s, edge d i j‖ ^ 2 ≤ 64 * s.card := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  calc
    _ ≤ ∑ _ ∈ s, (64 : ℝ) := by
      apply Finset.sum_le_sum
      intro j hj
      rw [inner_sum, ← Finset.add_sum_erase _ _ hj]
      apply add_le_of_le_of_nonpos
      · rw [real_inner_self_eq_norm_sq]
        nlinarith [h.edge_le i j, norm_nonneg (edge d i j)]
      · apply Finset.sum_nonpos
        intro k hk
        by_cases ij : i = j
        · subst j
          rw [diag, inner_zero_left]
        by_cases ik : i = k
        · subst k
          rw [diag, inner_zero_right]
        exact h.adjacent_nonpos _ _ _ ij ik (Ne.symm (Finset.mem_erase.mp hk).1)
    _ = _ := by simp [mul_comm]

end Normalized

end MathlibExt.NielsenLengths
