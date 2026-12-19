/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.Finiteness
import Mathlib.Data.Rat.Denumerable
import Mathlib.Data.Rat.Floor
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.Order.PiLex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MathlibExt.GroupTheory.RightOrderable

/-!
# A finitely generated perfect right-orderable group (Kourovka Notebook Problem 2.71)

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 2.71 (D. M.
Smirnov). UnsolvedMath record UM-00700141 (`KOU-2.71`), dataset ulamai/UnsolvedMath v1.8.0,
CC BY 4.0.

We give a piecewise affine witness on the rational line. Let `a` translate by one. Modulo four,
`b` cycles the intervals of lengths `2, 1, 1`, mapping each affinely onto the next. The product
`a * b` cyclically shifts the five intervals of lengths `1, 1, 1, 1/2, 1/2` by three places.
Thus `b ^ 3 = a ^ 4` and `(a * b) ^ 5 = a ^ 12` on the line itself. In the abelianization the
relation vectors `(4, -3)` and `(7, -5)` have determinant one. A right order is obtained by
comparing the inverse permutations lexicographically along an enumeration of the rationals.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.PerfectRightOrderableGroupKourovka2Problem71Wanted

/-- Kourovka 2.71 (D. M. Smirnov): there is a nontrivial finitely generated right-orderable group
that coincides with its derived subgroup; right-orderable means some linear order `≤` on `G`
satisfies `a ≤ b → a c ≤ b c`. -/
def perfectRightOrderableGroupExists : Prop :=
  ∃ (G : Type) (_ : Group G), Nontrivial G ∧ Group.FG G ∧
    (∃ o : LinearOrder G, ∀ a b c : G, o.le a b → o.le (a * c) (b * c)) ∧ commutator G = ⊤

private def cell (k : ℤ) (t : ℚ) : ℚ := 4 * k + t

private theorem cells_cover (x : ℚ) : ∃ k t, 0 ≤ t ∧ t < 4 ∧ x = cell k t := by
  let k := ⌊x / 4⌋
  have h₀ : (k : ℚ) ≤ x / 4 := Int.floor_le _
  have h₁ : x / 4 < (k : ℚ) + 1 := Int.lt_floor_add_one _
  exact ⟨k, x - 4 * k, by linarith, by linarith, by simp [cell]⟩

private def piece (t : ℚ) : ℚ :=
  if t < 2 then 2 + t / 2 else if t < 3 then t + 1 else 2 * t - 2

private def bend (x : ℚ) : ℚ :=
  let k := ⌊x / 4⌋
  cell k (piece (x - 4 * k))

private theorem bend_cell (k : ℤ) {t : ℚ} (h₀ : 0 ≤ t) (h₄ : t < 4) :
    bend (cell k t) = cell k (piece t) := by
  have hk : ⌊cell k t / 4⌋ = k := Int.floor_eq_iff.mpr (by
    dsimp [cell]
    constructor <;> linarith)
  rw [bend, hk]
  simp [cell]

private theorem bend_mono : StrictMono bend := by
  intro x y hxy
  obtain ⟨k, s, hs, hs', rfl⟩ := cells_cover x
  obtain ⟨l, t, ht, ht', rfl⟩ := cells_cover y
  rw [bend_cell k hs hs', bend_cell l ht ht']
  dsimp only [cell] at hxy ⊢
  rcases lt_trichotomy k l with h | rfl | h
  · have hgap : (k : ℚ) + 1 ≤ l := by exact_mod_cast (show k + 1 ≤ l by omega)
    unfold piece
    split_ifs <;> linarith
  · unfold piece
    split_ifs <;> linarith
  · have hgap : (l : ℚ) + 1 ≤ k := by exact_mod_cast (show l + 1 ≤ k by omega)
    linarith

-- `turn 0` is the bend, and `turn 1` is its composition with translation by one.
private def turn (d : ℤ) (x : ℚ) : ℚ := bend x + d

private theorem turn_first (d k : ℤ) {t : ℚ} (h₀ : 0 ≤ t) (h₂ : t < 2) :
    turn d (cell k t) = cell k (2 + t / 2 + d) := by
  rw [turn, bend_cell k h₀ (by linarith), piece, ite_eq_left h₂]
  dsimp only [cell]
  ring

private theorem turn_middle (d k : ℤ) {t : ℚ} (h₂ : 2 ≤ t) (h₃ : t < 3) :
    turn d (cell k t) = cell (k + d) (t + 1 - 3 * d) := by
  rw [turn, bend_cell k (by linarith) (by linarith), piece, ite_eq_right h₂.not_gt, ite_eq_left h₃]
  simp only [cell, Int.cast_add]
  ring

private theorem turn_last (d k : ℤ) {t : ℚ} (h₃ : 3 ≤ t) (h₄ : t < 4) :
    turn d (cell k t) = cell (k + 1) (2 * t - 6 + d) := by
  rw [turn, bend_cell k (by linarith) h₄, piece, ite_eq_right (by linarith), ite_eq_right h₃.not_gt]
  simp only [cell, Int.cast_add, Int.cast_one]
  ring

private theorem bend_cube (x : ℚ) : bend (bend (bend x)) = x + 4 := by
  obtain ⟨k, t, h₀, h₄, rfl⟩ := cells_cover x
  suffices turn 0 (turn 0 (turn 0 (cell k t))) = cell k t + 4 by simpa [turn] using this
  have partition : t < 2 ∨ (2 ≤ t ∧ t < 3) ∨ 3 ≤ t := by grind
  rcases partition with h | ⟨h, h'⟩ | h
  · rw [turn_first, turn_middle, turn_last] <;> norm_num [cell] <;> linarith
  · rw [turn_middle, turn_last, turn_first] <;> norm_num [cell] <;> linarith
  · rw [turn_last, turn_first, turn_middle] <;> norm_num [cell] <;> linarith

private theorem turn_fifth (x : ℚ) : turn 1 (turn 1 (turn 1 (turn 1 (turn 1 x)))) = x + 12 := by
  obtain ⟨k, t, h₀, h₄, rfl⟩ := cells_cover x
  have partition : t < 1 ∨ (1 ≤ t ∧ t < 2) ∨ (2 ≤ t ∧ t < 3) ∨
      (3 ≤ t ∧ t < 7 / 2) ∨ 7 / 2 ≤ t := by grind
  rcases partition with h | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | h
  · rw [turn_first, turn_last, turn_first, turn_last, turn_middle] <;> norm_num [cell] <;> linarith
  · rw [turn_first, turn_last, turn_middle, turn_first, turn_last] <;> norm_num [cell] <;> linarith
  · rw [turn_middle, turn_first, turn_last, turn_first, turn_last] <;> norm_num [cell] <;> linarith
  · rw [turn_last, turn_first, turn_last, turn_middle, turn_first] <;> norm_num [cell] <;> linarith
  · rw [turn_last, turn_middle, turn_first, turn_last, turn_first] <;> norm_num [cell] <;> linarith

private abbrev Perm := Equiv.Perm ℚ

private def shift : Perm := Equiv.addRight 1

private noncomputable def bent : Perm := Equiv.ofBijective bend ⟨bend_mono.injective, by
  intro y
  exact ⟨bend (bend (y - 4)), by simpa using bend_cube (y - 4)⟩⟩

private theorem shift_pow_apply (n : ℕ) (x : ℚ) : (shift ^ n) x = x + n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih]
    change x + n + 1 = x + (↑(n + 1) : ℚ)
    push_cast
    ring

private theorem first_relation : shift ^ 4 = bent ^ 3 := by
  ext x
  rw [shift_pow_apply]
  change x + 4 = bend (bend (bend x))
  exact (bend_cube x).symm

private theorem second_relation : (shift * bent) ^ 5 = shift ^ 12 := by
  ext x
  rw [shift_pow_apply]
  change turn 1 (turn 1 (turn 1 (turn 1 (turn 1 x)))) = x + 12
  exact turn_fifth x

private def increasing : Subgroup Perm where
  carrier := {f | StrictMono f}
  one_mem' := strictMono_id
  mul_mem' hf hg := hf.comp hg
  inv_mem' {f} hf := by
    intro x y h
    apply hf.lt_iff_lt.mp
    simpa using h

private noncomputable def generated : Subgroup Perm := Subgroup.closure {shift, bent}

private theorem generated_le {S : Subgroup Perm} (ha : shift ∈ S) (hb : bent ∈ S) :
    generated ≤ S :=
  (Subgroup.closure_le S).mpr (Set.insert_subset ha (Set.singleton_subset_iff.mpr hb))

private theorem right_order :
    ResiduallyTwoPrimesNotRightOrderableKourovka10Problem30Wanted.IsRightOrderable generated := by
  classical
  obtain ⟨e, he⟩ := exists_surjective_nat ℚ
  let coord (g : generated) : Lex (ℕ → ℚ) := toLex fun i => (g.val.symm) (e i)
  have hinj : Function.Injective coord := by
    intro g h eq
    have hinv : g.val.symm = h.val.symm := by
      ext x
      obtain ⟨i, rfl⟩ := he x
      exact congrFun eq i
    exact Subtype.ext (congrArg Equiv.symm hinv)
  let : LinearOrder generated := LinearOrder.lift' coord hinj
  refine ⟨inferInstance, ?_⟩
  intro g h c hle
  rcases lt_or_eq_of_le hle with hlt | rfl
  · apply le_of_lt
    obtain ⟨i, hprev, hi⟩ := hlt
    have hsub : generated ≤ increasing := generated_le (fun _ _ h => add_lt_add_left h 1) bend_mono
    have hm : StrictMono c.val.symm := increasing.inv_mem (hsub c.property)
    exact ⟨i, fun j hj => congrArg c.val.symm (hprev j hj), hm hi⟩
  · exact le_rfl

-- The two additive relation vectors in an abelian image form a unimodular matrix.
private theorem abelian_relations {Q : Type*} [CommGroup Q] (a b : Q)
    (h₁ : a ^ 4 = b ^ 3) (h₂ : (a * b) ^ 5 = a ^ 12) : a = 1 ∧ b = 1 := by
  have h₇ : b ^ 5 = a ^ 7 := mul_left_cancel (a := a ^ 5) (calc
    a ^ 5 * b ^ 5 = (a * b) ^ 5 := (mul_pow ..).symm
    _ = a ^ 12 := h₂
    _ = a ^ 5 * a ^ 7 := pow_add a 5 7)
  have ha : a ^ 20 * 1 = a ^ 20 * a := calc
    a ^ 20 * 1 = (a ^ 4) ^ 5 := by rw [mul_one, ← pow_mul]
    _ = (b ^ 3) ^ 5 := by rw [h₁]
    _ = (b ^ 5) ^ 3 := by rw [← pow_mul, ← pow_mul]
    _ = (a ^ 7) ^ 3 := by rw [h₇]
    _ = a ^ 20 * a := by rw [← pow_mul]; exact pow_succ a 20
  obtain rfl := (mul_left_cancel ha).symm
  simp only [one_pow] at h₁ h₇
  refine ⟨rfl, ?_⟩
  calc b = b ^ 5 * b := by rw [h₇, one_mul]
    _ = (b ^ 3) ^ 2 := by rw [← pow_succ, ← pow_mul]
    _ = 1 := by rw [← h₁, one_pow]

private def genA : generated := ⟨shift, Subgroup.subset_closure (by simp)⟩
private noncomputable def genB : generated := ⟨bent, Subgroup.subset_closure (by simp)⟩

private theorem perfect : commutator generated = ⊤ := by
  let q : generated →* Group.Abelianization generated := Group.Abelianization.of
  have h₁ : genA ^ 4 = genB ^ 3 := Subtype.ext first_relation
  have h₂ : (genA * genB) ^ 5 = genA ^ 12 := Subtype.ext second_relation
  have hab := abelian_relations (q genA) (q genB) (by simpa using congrArg q h₁)
    (by simpa using congrArg q h₂)
  have ha : genA ∈ commutator generated := by
    rw [← Group.Abelianization.ker_of, MonoidHom.mem_ker]; exact hab.1
  have hb : genB ∈ commutator generated := by
    rw [← Group.Abelianization.ker_of, MonoidHom.mem_ker]; exact hab.2
  have hsub : generated ≤ (commutator generated).map generated.subtype :=
    generated_le ⟨genA, ha, rfl⟩ ⟨genB, hb, rfl⟩
  apply top_unique
  intro x _
  obtain ⟨y, hy, he⟩ := hsub x.property
  exact generated.subtype_injective he ▸ hy

/--
Resolved true: Bergman (1991) shows that the universal covering group of `SL(2, ℝ)` is right
orderable and contains nontrivial finitely generated perfect subgroups, which are right orderable as
subgroups; the Kourovka Archive answers 2.71 "Yes, there does". Source: E. I. Khukhro and V. D.
Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka Notebook, 21st issue,
arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 2.71 (D. M. Smirnov); resolution: G.
M. Bergman, Right orderable groups that are not locally indicable, Pacific J. Math. 147 (1991), no.
2, 243-248, Abstract and Sections 5-6: the universal covering group of SL(2, R) is right orderable
and contains nontrivial finitely generated perfect subgroups; Kourovka Archive, Problem 2.71: Yes,
there does (Bergman), https://msp.org/pjm/1991/147-2/pjm-v147-n2-p04-p.pdf.
-/
public theorem perfectRightOrderableGroupExists_holds : perfectRightOrderableGroupExists := by
  refine ⟨generated, inferInstance, ⟨genA, 1, ?_⟩, (Group.fg_iff_subgroup_fg _).mpr ?_,
    right_order, perfect⟩
  · intro h
    have e := congrArg (fun g : generated => g.val 0) h
    norm_num [genA, shift] at e
  · exact (Subgroup.fg_iff _).mpr ⟨_, rfl, (Set.finite_singleton bent).insert shift⟩

end MathlibExt.GroupTheory.PerfectRightOrderableGroupKourovka2Problem71Wanted
