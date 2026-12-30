/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Commutator
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum.Prime
import MathlibExt.GroupTheory.CosetEnumerationReplay

/-!
# Groups with the spectrum of `L₂(7)` (Kourovka Notebook Problem 16.57)

The spectrum of a group is the set of orders of its elements. Every group, finite or infinite, with
spectrum `{1, 2, 3, 4, 7}` is isomorphic to `L₂(7) = PSL(2, 7)`. This is
`spectrumRecognizesPSL27_holds`, the affirmative answer to Kourovka Notebook Problem 16.57.

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue (2026), Archive of Solved Problems, Problem 16.57 (V. D. Mazurov) (not read;
unverified). UnsolvedMath record UM-00701249 (`KOU-16.57`), dataset ulamai/UnsolvedMath v1.8.0,
CC BY 4.0.

`G` is an arbitrary group in `Type`, possibly infinite; its spectrum is the set of element orders,
so an element of infinite order (`orderOf = 0`) is excluded by the hypothesis. `L₂(7) = PSL(2, 7)`
is Mathlib's `Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod 7)`.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.SpectrumRecognitionPSL27Kourovka16Problem57Wanted

open CosetReplay

/-- **Kourovka Problem 16.57: recognition of PSL(2, 7) by spectrum.** The statement that every
group $G$, finite or infinite, whose set of element orders $\{\operatorname{ord}(g) : g \in G\}$
equals $\{1, 2, 3, 4, 7\}$ is isomorphic to $L_2(7) = \mathrm{PSL}(2, 7)$, the projective special
linear group of $2 \times 2$ matrices over the field $\mathbb{Z}/7\mathbb{Z}$. -/
def spectrumRecognizesPSL27 : Prop :=
  ∀ (G : Type) [Group G], Set.range (orderOf : G → ℕ) = {1, 2, 3, 4, 7} →
    Nonempty (G ≃* Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod 7))

-- The letters `0, 1, 2, …` stand for the elements of the list `L`.
private def letter {G : Type*} [Group G] (L : List G) (l : ℕ) : G := L.getD l 1

-- Evaluate the words of a list of relators.
local macro "relators" : tactic => `(tactic|
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, List.map_cons,
    List.map_nil, List.prod_cons, List.prod_nil, mul_one, letter, List.getD_cons_zero,
    List.getD_cons_succ, ← mul_assoc, pow_one, true_and, and_true])

section Relations

variable {G : Type*} [Group G]

-- Every element has order 1, 2, 3, 4 or 7.
private def SmallOrders (G : Type*) [Group G] : Prop :=
  ∀ g : G, g ^ 4 = 1 ∨ g ^ 3 = 1 ∨ g ^ 7 = 1

-- No involution and element of order 3 have a product of order 7.
private def NoPair (G : Type*) [Group G] : Prop :=
  ∀ t x : G, t ^ 2 = 1 → x ^ 3 = 1 → (t * x) ^ 7 = 1 → t = 1

-- The defining relations of `L₂(7)`.
private structure Pair (t x : G) : Prop where
  two : t ^ 2 = 1
  three : x ^ 3 = 1
  seven : (t * x) ^ 7 = 1
  four : (t * x * t * x⁻¹) ^ 4 = 1

private theorem mul_self_of_sq {a : G} (h : a ^ 2 = 1) : a * a = 1 := by rw [← sq, h]

private theorem eq_one_of_sq_of_cube {a : G} (h2 : a ^ 2 = 1) (h3 : a ^ 3 = 1) : a = 1 := by
  rwa [pow_succ, h2, one_mul] at h3

private theorem eq_one_of_mem_zpowers {t x : G} (ht : t ^ 2 = 1) (hx : x ^ 3 = 1)
    (h : t ∈ Subgroup.zpowers x) : t = 1 := by
  obtain ⟨k, rfl⟩ := h
  refine eq_one_of_sq_of_cube ht ?_
  rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hx, one_zpow]

-- Coset enumerations in the letters `t, x, x⁻¹`, in `t, x, x⁻¹, s` and in `t, x, x⁻¹, s, s⁻¹`,
-- where `t` and, in the second case, `s` have order at most 2.
private theorem letters_three {t x : G} (ht : t ^ 2 = 1) : ∀ l < 8,
    [0, 2, 1].getD l l < 8 ∧
      letter [t, x, x⁻¹] ([0, 2, 1].getD l l) * letter [t, x, x⁻¹] l = 1 := by
  have ht' := mul_self_of_sq ht
  intro l hl
  interval_cases l <;> simp [letter, ht']

private theorem letters_four {t x s : G} (ht : t ^ 2 = 1) (hs : s ^ 2 = 1) : ∀ l < 8,
    [0, 2, 1, 3].getD l l < 8 ∧
      letter [t, x, x⁻¹, s] ([0, 2, 1, 3].getD l l) * letter [t, x, x⁻¹, s] l = 1 := by
  have ht' := mul_self_of_sq ht
  have hs' := mul_self_of_sq hs
  intro l hl
  interval_cases l <;> simp [letter, ht', hs']

private theorem letters_five {t x s : G} (ht : t ^ 2 = 1) : ∀ l < 8,
    [0, 2, 1, 4, 3].getD l l < 8 ∧ letter [t, x, x⁻¹, s, s⁻¹] ([0, 2, 1, 4, 3].getD l l) *
      letter [t, x, x⁻¹, s, s⁻¹] l = 1 := by
  have ht' := mul_self_of_sq ht
  intro l hl
  interval_cases l <;> simp [letter, ht']

-- An involution and an element of order 3 with product of order 7 generate `L₂(7)`: the
-- commutator has order 4, since orders 3 and 7 force `t = 1`.
private theorem pair_of_small (hG : SmallOrders G) {t x : G} (ht : t ^ 2 = 1) (hx : x ^ 3 = 1)
    (h : (t * x) ^ 7 = 1) : Pair t x := by
  suffices h1 : (t * x * t * x⁻¹) ^ 4 = 1 from ⟨ht, hx, h, h1⟩
  have leaf : ∀ (rels : List (List ℕ × ℕ)) (defs : List (ℕ × ℕ)) (deds : List (ℕ × ℕ × ℕ)),
      check (fun l => [0, 2, 1].getD l l) ([([1], 3), ([0, 1], 7)] ++ rels) [1] defs deds 0 = true →
      (∀ r ∈ rels, (r.1.map (letter [t, x, x⁻¹])).prod ^ r.2 = 1) →
      (t * x * t * x⁻¹) ^ 4 = 1 := by
    intro rels defs deds hc hrels
    have h1 : t ∈ Subgroup.zpowers x :=
      mem_of_check _ (letter [t, x, x⁻¹]) _ (letters_three ht) _
        (List.forall_mem_append.2 ⟨by relators; exact ⟨hx, h⟩, hrels⟩) [1] (by simp [letter])
        defs deds 0 hc
    simp [eq_one_of_mem_zpowers ht hx h1]
  rcases hG (t * x * t * x⁻¹) with h1 | h1 | h1
  · exact h1
  · exact leaf [([0, 1, 0, 2], 3)]
      [(0, 0), (1, 1), (1, 2), (2, 0), (3, 0), (5, 1), (6, 0), (4, 1), (4, 2), (7, 2), (7, 1),
       (11, 0), (12, 2), (12, 1)]
      [(3, 0, 0), (9, 0, 0), (9, 2, 10), (10, 0, 0), (13, 0, 0), (13, 1, 0), (7, 2, 10)]
        (by decide +kernel) (by relators; exact h1)
  · rcases hG (t * x⁻¹ * t * x⁻¹ * t * x * t * x) with h2 | h2 | h2
    · exact leaf [([0, 1, 0, 2], 7), ([0, 2, 0, 2, 0, 1, 0, 1], 4)]
        [(0, 0), (1, 1), (1, 2), (2, 0), (3, 0), (4, 1), (4, 2), (5, 2), (5, 1), (7, 0), (6, 0),
         (9, 0), (11, 1), (11, 2), (8, 0), (12, 2), (13, 0), (15, 1), (10, 1), (14, 0), (16, 0),
         (18, 0), (19, 0), (20, 1), (21, 1), (21, 2), (23, 2), (22, 1), (22, 2), (25, 0), (24, 0),
         (26, 0), (27, 0), (29, 0), (28, 0), (30, 2), (30, 1), (31, 1), (33, 2), (32, 2), (33, 1),
         (35, 1), (34, 2), (36, 0), (37, 0), (38, 0), (39, 0), (41, 0), (43, 0), (44, 1), (45, 2),
         (47, 1), (48, 2), (50, 0), (51, 0), (52, 0), (53, 0), (54, 1), (55, 2), (56, 1), (58, 0),
         (59, 0), (60, 0), (61, 1), (61, 2), (62, 2), (62, 1), (63, 1), (63, 2)]
        [(7, 0, 0), (8, 0, 0), (14, 0, 0), (15, 1, 13), (17, 0, 0), (26, 0, 0), (36, 0, 0),
         (39, 0, 0), (40, 1, 0), (49, 1, 1), (54, 2, 25), (57, 0, 0), (65, 0, 0), (66, 1, 0),
         (66, 0, 0), (65, 1, 0), (67, 3, 26), (69, 0, 0), (69, 1, 13)]
          (by decide +kernel) (by relators; exact ⟨h1, h2⟩)
    · exact leaf [([0, 1, 0, 2], 7), ([0, 2, 0, 2, 0, 1, 0, 1], 3)]
        [(0, 0), (1, 1), (2, 0), (3, 2), (4, 2), (4, 0), (5, 0), (6, 2), (6, 1), (8, 0), (9, 0),
         (7, 2), (10, 2), (13, 2), (11, 1), (15, 1), (12, 0), (13, 0), (14, 0), (16, 0), (15, 0),
         (17, 2), (19, 2), (23, 2), (20, 2), (21, 2), (21, 1), (22, 0), (28, 2), (28, 1), (23, 0),
         (24, 0), (32, 2), (32, 1), (25, 0), (26, 0), (34, 0)]
        [(5, 0, 0), (8, 0, 0), (14, 0, 0), (11, 0, 0), (24, 0, 0), (26, 0, 0), (29, 1, 0),
         (29, 0, 0), (30, 3, 18), (33, 0, 0), (35, 1, 1), (31, 3, 23), (37, 1, 1), (36, 2, 26)]
          (by decide +kernel) (by relators; exact ⟨h1, h2⟩)
    · exact leaf [([0, 1, 0, 2], 7), ([0, 2, 0, 2, 0, 1, 0, 1], 7)]
        [(0, 0), (1, 2), (2, 0), (1, 1), (3, 1), (4, 0), (5, 0), (7, 2), (6, 2), (9, 0), (8, 0),
         (10, 1), (12, 0), (13, 2), (14, 0), (11, 1), (16, 0), (15, 1), (17, 2), (18, 0), (20, 2),
         (21, 0), (22, 1), (19, 0), (23, 0), (6, 1), (3, 2), (26, 0), (28, 1), (29, 0), (27, 0),
         (10, 2), (32, 0), (33, 1), (34, 0), (35, 1), (36, 0), (37, 2), (38, 0), (39, 2), (40, 0),
         (31, 1), (42, 0), (43, 2), (44, 0), (7, 1), (33, 2), (46, 0), (47, 0), (43, 1), (50, 0),
         (51, 2), (52, 0), (11, 2), (54, 0), (55, 1), (56, 0), (57, 1), (58, 0), (45, 2), (60, 0),
         (35, 2), (61, 1), (63, 0), (62, 0), (64, 1), (66, 0), (65, 1), (67, 2), (69, 0), (70, 2),
         (71, 0), (72, 1), (68, 0), (74, 1), (75, 0), (73, 0), (77, 1), (76, 2), (79, 0), (78, 0),
         (81, 2), (80, 2), (82, 0), (84, 2), (85, 0), (86, 1), (83, 0), (88, 1), (87, 0), (89, 0),
         (91, 1), (90, 1), (92, 0), (93, 0), (95, 2), (96, 0), (97, 2), (98, 0), (94, 2), (100, 0),
         (55, 2), (102, 0), (39, 1), (104, 0), (57, 2), (106, 0), (107, 1), (105, 2), (109, 0),
         (108, 0), (111, 2), (112, 0), (110, 1), (113, 1), (15, 2), (116, 0), (117, 1), (118, 0),
         (53, 1), (74, 2), (120, 0), (122, 2), (121, 0), (123, 0), (125, 1), (124, 1), (117, 2),
         (128, 0), (119, 2), (130, 0), (24, 2), (132, 0), (107, 2), (134, 0), (135, 1), (136, 0),
         (133, 2), (138, 0), (131, 2), (140, 0), (141, 1), (142, 0), (113, 2), (144, 0), (124, 2),
         (146, 0), (147, 1), (145, 1), (148, 0), (149, 0), (150, 1), (152, 0), (151, 1), (153, 2),
         (155, 0), (156, 2), (157, 0), (154, 0), (159, 2), (160, 0), (161, 2), (162, 0), (163, 1),
         (158, 1), (164, 0), (166, 1), (167, 0), (168, 2), (76, 1), (170, 0), (141, 2), (172, 0),
         (154, 1), (91, 2), (166, 2), (176, 0), (177, 1), (178, 0), (179, 2), (135, 2), (181, 0),
         (145, 2), (183, 0)]
        [(2, 0, 0), (25, 2, 25), (9, 0, 0), (27, 0, 0), (31, 1, 13), (32, 0, 0), (30, 0, 0),
         (8, 0, 0), (47, 0, 0), (49, 1, 13), (54, 0, 0), (62, 0, 0), (101, 3, 55), (102, 0, 0),
         (103, 1, 13), (52, 0, 0), (40, 0, 0), (106, 0, 0), (115, 2, 0), (116, 0, 0), (127, 2, 0),
         (128, 0, 0), (129, 1, 13), (38, 0, 0), (132, 0, 0), (134, 0, 0), (139, 1, 13), (144, 0, 0),
         (146, 0, 0), (169, 3, 54), (79, 0, 0), (41, 1, 1), (172, 0, 0), (173, 1, 13), (109, 0, 0),
         (143, 1, 13), (160, 0, 0), (151, 0, 0), (176, 0, 0), (180, 2, 26), (181, 0, 0),
         (182, 1, 13), (123, 0, 0), (137, 1, 13), (155, 0, 0), (183, 0, 0), (184, 1, 13),
         (157, 0, 0), (151, 1, 13)] (by decide +kernel) (by relators; exact ⟨h1, h2⟩)

-- Without a pair, an involution `v` with `(v * x) ^ 3 = 1` for some `x` of order 3 has no product
-- of order 3 with another involution.
private theorem eq_of_mul_pow_three (hG : SmallOrders G) (hn : NoPair G) {v u x : G}
    (hv : v ^ 2 = 1) (hu : u ^ 2 = 1) (hx : x ^ 3 = 1) (hvx : (v * x) ^ 3 = 1)
    (huv : (u * v) ^ 3 = 1) : u = v := by
  have hv' := mul_self_of_sq hv
  have two : ∀ y : G, y ^ 3 = 1 → (u * y) ^ 4 = 1 ∨ (u * y) ^ 3 = 1 ∨ u = v := fun y hy => by
    rcases hG (u * y) with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · have h1 := hn u y hu hy h
      subst h1
      rw [one_mul] at huv
      exact Or.inr (Or.inr (eq_one_of_sq_of_cube hv huv).symm)
  have leaf : ∀ (a b c : ℕ) (defs : List (ℕ × ℕ)) (deds : List (ℕ × ℕ × ℕ)),
      check (fun l => [0, 2, 1, 3].getD l l) [([1], 3), ([0, 1], 3), ([3, 0], 3), ([3, 1], a),
        ([3, 1, 0], b), ([3, 0, 1, 0], c)] [1] defs deds 0 = true →
      (u * x) ^ a = 1 → (u * (x * v)) ^ b = 1 → (u * (v * x * v)) ^ c = 1 → u = v := by
    intro a b c defs deds hc ha hb hc'
    have h1 : v ∈ Subgroup.zpowers x :=
      mem_of_check _ (letter [v, x, x⁻¹, u]) _ (letters_four hv hu) _ (by
        relators
        exact ⟨hx, hvx, huv, ha, by simpa only [mul_assoc] using hb,
          by simpa only [mul_assoc] using hc'⟩) [1] (by simp [letter]) defs deds 0 hc
    have h2 := eq_one_of_mem_zpowers hv hx h1
    subst h2
    rw [mul_one] at huv
    exact eq_one_of_sq_of_cube hu huv
  have h2 : (x * v) ^ 3 = 1 := by
    have h := conj_pow (a := v⁻¹) (b := v * x) (i := 3)
    rwa [hvx, mul_one, inv_inv, inv_mul_cancel, inv_mul_cancel_left] at h
  have h1 : (v * x * v) ^ 3 = 1 := by
    have h := conj_pow (a := v) (b := x) (i := 3)
    rwa [inv_eq_of_mul_eq_one_right hv', hx, mul_one, hv'] at h
  rcases two x hx with a0 | a0 | a0
  · rcases two (x * v) h2 with a2 | a2 | a2
    · rcases two (v * x * v) h1 with a1 | a1 | a1
      · exact leaf 4 4 4
          [(0, 3), (0, 0), (2, 2), (1, 0), (4, 1), (5, 0), (6, 3), (7, 0), (3, 0), (8, 1), (9, 3),
           (10, 0), (12, 3), (11, 0), (14, 2), (5, 3), (16, 0), (2, 3), (18, 2), (19, 0), (17, 1),
           (18, 0), (3, 3), (23, 0), (4, 2), (25, 0), (19, 3), (27, 2), (28, 3), (6, 2), (21, 0),
           (31, 3), (30, 0), (33, 3), (34, 0), (27, 1), (36, 0), (37, 3), (38, 0), (8, 2), (13, 2),
           (38, 2), (42, 0)]
          [(9, 1, 1), (15, 5, 3), (8, 2, 0), (20, 4, 0), (4, 2, 0), (14, 2, 0), (25, 0, 0),
           (29, 3, 1), (27, 2, 5), (33, 1, 1), (28, 0, 0), (35, 5, 14), (40, 0, 0), (41, 1, 0),
           (43, 4, 0), (43, 1, 1), (33, 3, 7)] (by decide +kernel) a0 a2 a1
      · exact leaf 4 4 3
          [(0, 0), (1, 2), (1, 1), (0, 3), (4, 1), (4, 2), (5, 3), (7, 1), (6, 0), (3, 3), (10, 0),
           (11, 1), (12, 3), (9, 3), (13, 0), (4, 0), (2, 3), (12, 0), (17, 0), (18, 3), (19, 2),
           (19, 1), (16, 2), (22, 0), (24, 3), (5, 0), (8, 1), (13, 1), (28, 3)]
          [(2, 0, 0), (2, 1, 0), (6, 3, 0), (14, 4, 10), (11, 2, 0), (21, 5, 3), (21, 2, 0),
           (21, 0, 0), (23, 5, 11), (25, 1, 5), (7, 0, 0), (27, 4, 11), (15, 3, 7), (8, 1, 0),
           (27, 2, 0)] (by decide +kernel) a0 a2 a1
      · exact a1
    · rcases two (v * x * v) h1 with a1 | a1 | a1
      · exact leaf 4 3 4
          [(0, 3), (1, 1), (1, 2), (0, 0), (1, 0), (2, 3), (3, 3), (2, 0), (3, 0), (5, 1), (4, 3),
           (5, 3), (8, 2), (9, 1), (9, 2), (6, 0), (8, 3), (16, 3), (10, 3), (11, 2), (13, 3),
           (18, 1), (18, 2), (14, 3)]
          [(3, 0, 0), (7, 3, 1), (11, 2, 5), (13, 1, 0), (15, 0, 0), (15, 1, 0), (17, 2, 5),
           (20, 4, 2), (21, 5, 13), (23, 0, 0), (23, 4, 8), (23, 2, 0), (24, 4, 7), (23, 1, 5)]
            (by decide +kernel) a0 a2 a1
      · exact leaf 4 3 3
          [(0, 3), (1, 1), (2, 3), (3, 1), (1, 2), (1, 0), (6, 3), (0, 0), (7, 0), (7, 1), (7, 2),
           (11, 0), (10, 0), (13, 2)]
          [(5, 0, 0), (5, 3, 0), (9, 2, 0), (11, 0, 0), (12, 5, 0), (14, 4, 8), (3, 1, 5),
           (12, 0, 0), (14, 3, 0)] (by decide +kernel) a0 a2 a1
      · exact a1
    · exact a2
  · rcases two (x * v) h2 with a2 | a2 | a2
    · rcases two (v * x * v) h1 with a1 | a1 | a1
      · exact leaf 3 4 4
          [(0, 0), (1, 2), (2, 0), (1, 3), (0, 3), (5, 0), (6, 2), (7, 0), (8, 3), (9, 0), (2, 3),
           (10, 2), (12, 0), (13, 3), (14, 0), (11, 0), (4, 0), (4, 1), (11, 2), (19, 0), (20, 3),
           (15, 3), (21, 2), (9, 2), (24, 0), (20, 1)]
          [(3, 1, 1), (2, 0, 0), (15, 5, 14), (6, 2, 0), (19, 3, 0), (20, 1, 1), (23, 4, 2),
           (23, 2, 0), (25, 4, 0), (14, 0, 0), (12, 3, 1), (25, 0, 0), (10, 1, 0), (13, 1, 5),
           (8, 3, 0)] (by decide +kernel) a0 a2 a1
      · exact leaf 3 4 3
          [(0, 0), (1, 1), (2, 0), (1, 3), (4, 0), (5, 1), (6, 0), (7, 3), (8, 0), (2, 3), (10, 0),
           (10, 1), (3, 3), (13, 0), (13, 1), (15, 3), (6, 3), (17, 0), (18, 1), (19, 3)]
          [(1, 1, 1), (3, 0, 0), (5, 5, 10), (9, 0, 0), (14, 2, 0), (10, 3, 1), (16, 0, 0),
           (9, 2, 0), (16, 4, 2), (17, 3, 1), (12, 1, 0), (13, 5, 2)] (by decide +kernel) a0 a2 a1
      · exact a1
    · -- here `u` is a power of `v`
      have h : u ∈ Subgroup.zpowers v := by
        refine mem_of_check _ (letter [v, x, x⁻¹, u]) _ (letters_four hv hu)
            [([1], 3), ([0, 1], 3), ([3, 0], 3), ([3, 1], 3), ([3, 1, 0], 3)] ?_ [0]
          (by simp [letter])
          [(0, 2), (1, 3), (2, 2), (3, 3), (4, 2), (0, 1), (5, 0), (1, 0), (8, 2), (8, 1), (10, 3),
           (11, 0), (12, 1), (13, 3), (14, 1), (15, 3), (16, 0)]
          [(5, 3, 0), (1, 0, 0), (7, 2, 0), (9, 1, 0), (9, 0, 0), (10, 1, 0), (12, 2, 0), (3, 4, 8),
           (12, 3, 5), (16, 0, 0), (7, 4, 7), (13, 1, 0), (4, 2, 0)] 3 (by decide +kernel)
        relators
        exact ⟨hx, hvx, huv, a0, by simpa only [mul_assoc] using a2⟩
      obtain ⟨k, hk⟩ := h
      have hcomm : Commute u v := by rw [← hk]; exact (Commute.refl v).zpow_left k
      have := eq_one_of_sq_of_cube (by rw [hcomm.mul_pow, hu, hv, one_mul]) huv
      rw [← mul_left_inj v, this, hv']
    · exact a2
  · exact a0

-- If the involution `t` inverts `x`, the involution `s` has a product of order 3 with `x`, and the
-- products of `s` with the three involutions of `⟨t, x⟩` have odd order, then `s ∈ ⟨t, x⟩`.
private theorem mem_of_inverts (H : Subgroup G) {t x s : G} (htH : t ∈ H) (hxH : x ∈ H)
    (ht : t ^ 2 = 1) (hx : x ^ 3 = 1) (htx : (t * x) ^ 2 = 1) (hs : s ^ 2 = 1)
    (hsx : (s * x) ^ 3 = 1) (h0 : (s * t) ^ 3 = 1 ∨ (s * t) ^ 7 = 1)
    (h1 : (s * (t * x)) ^ 3 = 1 ∨ (s * (t * x)) ^ 7 = 1)
    (h2 : (s * (t * x * x)) ^ 3 = 1 ∨ (s * (t * x * x)) ^ 7 = 1) : s ∈ H := by
  have leaf : ∀ (a b c : ℕ) (defs : List (ℕ × ℕ)) (deds : List (ℕ × ℕ × ℕ)),
      check (fun l => [0, 2, 1, 3].getD l l) [([1], 3), ([0, 1], 2), ([3, 1], 3), ([3, 0], a),
        ([3, 0, 1], b), ([3, 0, 1, 1], c)] [0, 1] defs deds 3 = true →
      (s * t) ^ a = 1 → (s * (t * x)) ^ b = 1 → (s * (t * x * x)) ^ c = 1 → s ∈ H := by
    intro a b c defs deds hc ha hb hc'
    simp only [← mul_assoc] at hb hc'
    exact mem_of_check H (letter [t, x, x⁻¹, s]) _ (letters_four ht hs) _
      (by relators; exact ⟨hx, htx, hsx, ha, hb, hc'⟩) [0, 1] (by simp [letter, htH, hxH])
      defs deds 3 hc
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact leaf 3 3 3
      [(0, 3), (1, 0), (1, 1), (1, 2), (2, 1)]
      [(2, 3, 0), (4, 0, 0), (4, 2, 0), (4, 1, 0), (3, 4, 1)] (by decide +kernel) h0 h1 h2
  · exact leaf 3 3 7
      [(0, 3), (1, 0), (1, 1), (1, 2), (2, 1)]
      [(2, 3, 0), (4, 0, 0), (4, 2, 0), (4, 1, 0), (3, 4, 1)] (by decide +kernel) h0 h1 h2
  · exact leaf 3 7 3
      [(0, 3), (1, 0), (1, 1), (3, 0), (3, 1), (5, 0)]
      [(2, 3, 0), (1, 0, 0), (5, 2, 0), (6, 1, 3), (4, 1, 1), (6, 5, 10)]
        (by decide +kernel) h0 h1 h2
  · exact leaf 3 7 7
      [(0, 3), (1, 0), (1, 1), (1, 2), (2, 1), (2, 2), (5, 3), (6, 3)]
      [(2, 3, 0), (4, 0, 0), (4, 2, 0), (4, 1, 0), (6, 0, 0), (6, 1, 0), (8, 2, 1), (7, 3, 5),
       (4, 4, 1)] (by decide +kernel) h0 h1 h2
  · exact leaf 7 3 3
      [(0, 3), (1, 0), (2, 2), (3, 2), (1, 1), (4, 3), (5, 1)]
      [(3, 1, 0), (6, 5, 9), (1, 0, 0), (7, 2, 0), (5, 4, 0)] (by decide +kernel) h0 h1 h2
  · exact leaf 7 3 7
      [(0, 3), (1, 1), (1, 2), (1, 0), (2, 0), (5, 2), (4, 3), (6, 3)]
      [(3, 0, 0), (3, 2, 0), (4, 1, 1), (5, 4, 0), (6, 1, 0), (8, 2, 5), (8, 4, 7), (8, 3, 0)]
        (by decide +kernel) h0 h1 h2
  · exact leaf 7 7 3
      [(0, 3), (1, 0), (1, 2), (3, 2), (2, 1), (2, 2), (2, 3), (6, 3), (7, 1)]
      [(4, 0, 0), (3, 2, 0), (3, 1, 0), (6, 0, 0), (6, 1, 0), (5, 5, 0), (7, 2, 5), (7, 5, 9),
       (4, 4, 1)] (by decide +kernel) h0 h1 h2
  · exact leaf 7 7 7
      [(0, 3), (1, 0), (2, 3), (3, 0), (4, 3), (5, 0), (2, 2), (1, 1), (7, 3), (9, 0), (9, 1),
       (10, 2), (12, 3), (13, 1), (14, 0), (13, 0), (7, 2), (8, 1), (17, 3), (19, 0), (19, 1),
       (21, 1), (20, 2), (23, 2), (24, 3), (25, 0), (26, 2), (27, 2), (28, 3), (29, 0), (30, 2),
       (3, 1), (12, 2), (32, 1), (11, 1), (5, 1), (36, 0), (37, 3), (27, 3), (38, 1), (40, 0),
       (39, 0), (42, 2), (41, 3), (43, 3), (45, 0), (15, 2), (47, 3), (48, 0), (49, 2), (36, 1),
       (50, 2), (51, 0), (53, 3), (52, 3), (46, 1), (48, 1), (57, 1), (43, 0)]
      [(6, 3, 0), (7, 1, 0), (12, 1, 0), (16, 1, 3), (15, 4, 0), (17, 0, 0), (17, 1, 0), (19, 0, 0),
       (22, 2, 0), (23, 1, 0), (24, 1, 0), (31, 5, 27), (25, 0, 0), (29, 1, 1), (33, 0, 0),
       (3, 0, 0), (34, 2, 0), (32, 2, 0), (33, 1, 0), (6, 1, 3), (46, 4, 2), (47, 0, 0), (5, 0, 0),
       (53, 1, 3), (38, 2, 5), (54, 0, 0), (55, 5, 1), (50, 1, 0), (48, 0, 0), (52, 1, 0),
       (58, 2, 0), (57, 2, 0), (59, 1, 1), (26, 2, 0), (52, 3, 0), (46, 4, 19)]
        (by decide +kernel) h0 h1 h2

end Relations

section Table

-- The left regular action of `L₂(7)` on the numbers below 168: `actT` and `actX` list the images
-- of `0, 1, …, 167` under the two generators, `0` being the identity.
private def actT : List ℕ :=
  [1, 0, 6, 7, 8, 9, 2, 3, 4, 5, 18, 19, 20, 21, 22, 23, 24, 25, 10, 11, 12, 13, 14, 15, 16, 17, 42,
   43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 26, 27, 28, 29, 30, 31, 32, 33, 34,
   35, 36, 37, 38, 39, 40, 41, 84, 85, 86, 87, 75, 88, 65, 64, 89, 80, 90, 91, 92, 93, 94, 95, 96,
   62, 97, 78, 77, 98, 67, 99, 100, 101, 58, 59, 60, 61, 63, 66, 68, 69, 70, 71, 72, 73, 74, 76, 79,
   81, 82, 83, 132, 133, 134, 135, 107, 106, 136, 137, 138, 139, 140, 141, 115, 114, 142, 143, 144,
   145, 146, 122, 121, 147, 148, 149, 150, 151, 152, 130, 129, 153, 102, 103, 104, 105, 108, 109,
   110, 111, 112, 113, 116, 117, 118, 119, 120, 123, 124, 125, 126, 127, 128, 131, 167, 156, 155,
   165, 164, 162, 163, 166, 159, 160, 158, 157, 161, 154]

private def actX : List ℕ :=
  [2, 4, 3, 0, 5, 1, 10, 12, 14, 16, 11, 6, 13, 7, 15, 8, 17, 9, 26, 28, 30, 32, 34, 36, 38, 40, 27,
   18, 29, 19, 31, 20, 33, 21, 35, 22, 37, 23, 39, 24, 41, 25, 57, 59, 61, 63, 65, 67, 69, 71, 49,
   72, 74, 76, 78, 80, 82, 58, 42, 60, 43, 62, 44, 64, 45, 66, 46, 68, 47, 70, 48, 50, 73, 51, 75,
   52, 77, 53, 79, 54, 81, 55, 83, 56, 102, 104, 105, 107, 109, 111, 113, 115, 85, 117, 119, 120,
   122, 124, 126, 128, 130, 94, 103, 84, 92, 106, 86, 108, 87, 110, 88, 112, 89, 114, 90, 116, 91,
   118, 93, 101, 121, 95, 123, 96, 125, 97, 127, 98, 129, 99, 131, 100, 154, 150, 156, 158, 159,
   147, 132, 161, 162, 151, 146, 165, 139, 166, 164, 160, 136, 143, 155, 163, 140, 135, 138, 133,
   157, 134, 153, 148, 137, 144, 152, 141, 142, 149, 167, 145]

private def pack (l : List ℕ) : ℕ := l.foldr (fun v s => s * 256 + v) 0

private def rd (T i : ℕ) : ℕ := (T >>> (8 * i)) % 256

private def act : ℕ → ℕ → ℕ
  | 0, i => rd (pack actT) i
  | 1, i => rd (pack actX) i
  | _, i => rd (pack actX) (rd (pack actX) i)

-- The image of `i` under a word, whose last letter acts first.
private def tr (w : List ℕ) (i : ℕ) : ℕ := w.foldr act i

-- A shortest word leading from `0` to `i`, read off the neighbours of `i` with fuel `n`.
private def wd : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n + 1, i =>
    if i = 0 then [] else
      if act 0 i < act 2 i ∧ act 0 i < act 1 i then 0 :: wd n (act 0 i)
      else if act 2 i < act 1 i then 1 :: wd n (act 2 i) else 2 :: wd n (act 1 i)

private def tableDefs : List (ℕ × ℕ) :=
  (List.range 167).map fun n =>
    let i := n + 1
    if act 0 i < act 2 i ∧ act 0 i < act 1 i then (act 0 i, 0)
    else if act 2 i < act 1 i then (act 2 i, 1) else (act 1 i, 2)

private def tableDeds : List (ℕ × ℕ × ℕ) :=
  [(3, 0, 0), (5, 0, 0), (11, 0, 0), (13, 0, 0), (15, 0, 0), (17, 0, 0), (27, 0, 0), (29, 0, 0),
   (31, 0, 0), (33, 0, 0), (35, 0, 0), (37, 0, 0), (39, 0, 0), (41, 0, 0), (60, 0, 0), (62, 0, 0),
   (64, 0, 0), (66, 0, 0), (68, 0, 0), (70, 0, 0), (73, 0, 0), (75, 0, 0), (77, 0, 0), (79, 0, 0),
   (81, 0, 0), (83, 0, 0), (103, 0, 0), (106, 0, 0), (108, 0, 0), (110, 0, 0), (112, 0, 0),
   (114, 0, 0), (116, 0, 0), (118, 0, 0), (121, 0, 0), (123, 0, 0), (125, 0, 0), (127, 0, 0),
   (129, 0, 0), (131, 0, 0), (157, 0, 0), (167, 0, 0), (49, 1, 1), (57, 1, 1), (64, 1, 0),
   (77, 1, 0), (106, 1, 0), (114, 1, 0), (121, 1, 0), (129, 1, 0), (155, 1, 0), (62, 2, 2),
   (67, 2, 0), (85, 2, 1), (94, 2, 1), (132, 2, 1), (135, 2, 1), (139, 2, 1), (142, 2, 3),
   (159, 2, 0), (160, 2, 2), (50, 0, 0), (58, 0, 0), (92, 0, 0), (101, 0, 0), (138, 0, 0),
   (144, 0, 0), (153, 0, 0), (164, 0, 0), (136, 1, 1), (140, 1, 1), (147, 1, 1), (151, 1, 1),
   (152, 1, 1), (157, 1, 0), (158, 1, 0), (160, 1, 1), (161, 1, 0), (167, 1, 0), (133, 2, 3),
   (143, 2, 1), (148, 2, 1), (149, 2, 1), (150, 2, 3), (151, 2, 3)]

private def tableRels : List (List ℕ × ℕ) := [([1], 3), ([0, 1], 7), ([0, 1, 0, 2], 4)]

private theorem table_wf : wellFormed tableRels [] tableDefs = true := by decide +kernel

private theorem table_closed :
    ((List.range 168).all fun i => (List.range 3).all fun l =>
      getField (replay (fun l => [0, 2, 1].getD l l) tableRels [] tableDefs tableDeds).1
        (8 * i + l) == act l i + 1 && decide (act l i < 168)) = true := by
  decide +kernel

private theorem tr_wd : ((List.range 168).all fun i => tr (wd 20 i) 0 == i &&
    (wd 20 i).all (· < 3)) = true := by
  decide +kernel

variable {G : Type*} [Group G]

-- The value of a word in the letters `t, x, x⁻¹`.
private def ev (t x : G) (w : List ℕ) : G := (w.map (letter [t, x, x⁻¹])).prod

@[simp] private theorem ev_nil (t x : G) : ev t x [] = 1 := rfl

private theorem ev_append (t x : G) (v w : List ℕ) : ev t x (v ++ w) = ev t x v * ev t x w := by
  simp [ev]

private theorem ev_cons (t x : G) (l : ℕ) (w : List ℕ) :
    ev t x (l :: w) = letter [t, x, x⁻¹] l * ev t x w := by
  simp [ev]

private theorem ev_eq {t x : G} (h : Pair t x) (w : List ℕ) (hw : w.all (· < 3) = true) :
    tr w 0 < 168 ∧ ev t x w = ev t x (wd 20 (tr w 0)) := by
  obtain ⟨p, hp0, hp⟩ := exists_table (letter [t, x, x⁻¹]) (fun l => [0, 2, 1].getD l l)
    (letters_three h.two) tableRels (by
      simp only [tableRels]
      relators
      exact ⟨h.three, h.seven, h.four⟩) tableDefs table_wf tableDeds
  have hc := table_closed
  simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq] at hc
  have key : ∀ (w : List ℕ) (i : ℕ), i < 168 → (∀ l ∈ w, l < 3) →
      tr w i < 168 ∧ ev t x w * p i = p (tr w i) := by
    intro w i hi
    induction w with
    | nil => exact fun _ => ⟨hi, by simp [tr]⟩
    | cons l w ih =>
      intro hw
      obtain ⟨h1, h2⟩ := ih fun l hl => hw l (by simp [hl])
      have h3 := hc _ h1 l (hw l (by simp))
      refine ⟨h3.2, ?_⟩
      rw [ev_cons, mul_assoc, h2]
      exact hp _ _ _ (by have := hw l (by simp); omega) h3.1
  have hw' : ∀ l ∈ w, l < 3 := by simpa using hw
  obtain ⟨h1, h2⟩ := key w 0 (by norm_num) hw'
  have h3 := tr_wd
  simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq] at h3
  obtain ⟨-, h4⟩ := key _ 0 (by norm_num) (h3 _ h1).2
  rw [hp0, mul_one] at h2 h4
  rw [(h3 _ h1).1] at h4
  exact ⟨h1, h2.trans h4.symm⟩

-- Two words agree in every group with a pair as soon as they agree in `L₂(7)`.
private theorem ev_congr {t x : G} (h : Pair t x) {v w : List ℕ}
    (hvw : (v.all (· < 3) && w.all (· < 3) && tr v 0 == tr w 0) = true) :
    ev t x v = ev t x w := by
  simp only [Bool.and_eq_true, beq_iff_eq] at hvw
  rw [(ev_eq h v hvw.1.1).2, (ev_eq h w hvw.1.2).2, hvw.2]

private def iw (w : List ℕ) : List ℕ := (w.map fun l => [0, 2, 1].getD l l).reverse

private theorem ev_iw {t x : G} (ht : t ^ 2 = 1) (w : List ℕ) (hw : w.all (· < 3) = true) :
    ev t x (iw w) = (ev t x w)⁻¹ := by
  induction w with
  | nil => simp [iw]
  | cons l w ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hw
    have h1 : iw (l :: w) = iw w ++ [[0, 2, 1].getD l l] := by simp [iw]
    rw [h1, ev_append, ih hw.2, ev_cons t x l w, mul_inv_rev, ev_cons, ev_nil, mul_one]
    congr 1
    exact eq_inv_of_mul_eq_one_left (letters_three ht l (by omega)).2

private theorem map_ev {G' : Type*} [Group G'] (f : G →* G') (t x : G) (w : List ℕ) :
    f (ev t x w) = ev (f t) (f x) w := by
  have h : ∀ l, f (letter [t, x, x⁻¹] l) = letter [f t, f x, (f x)⁻¹] l := by
    intro l
    match l with
    | 0 => rfl
    | 1 => rfl
    | 2 => exact map_inv f x
    | l + 3 => exact map_one f
  induction w with
  | nil => exact map_one f
  | cons l w ih => rw [ev_cons, ev_cons, map_mul, ih, h]

-- Every nontrivial element of `L₂(7)`, or its square, is conjugate to one of the values of
-- `t`, `x`, `x⁻¹`, `t * x` and `x⁻¹ * t`; the list gives a conjugating element for each.
private def conjBy : List ℕ :=
  [0, 0, 0, 0, 1, 0, 0, 1, 1, 1, 3, 3, 2, 3, 112, 102, 103, 111, 111, 102, 103, 112, 7, 7, 6, 7, 84,
   5, 89, 5, 4, 89, 4, 84, 114, 42, 27, 26, 33, 32, 49, 113, 113, 26, 32, 42, 49, 27, 33, 114, 58,
   9, 66, 9, 8, 66, 8, 58, 13, 18, 13, 21, 11, 90, 13, 12, 90, 12, 18, 10, 21, 12, 30, 76, 49, 102,
   77, 20, 21, 78, 103, 46, 79, 33, 20, 46, 76, 33, 78, 77, 30, 79, 49, 21, 10, 21, 13, 68, 68, 10,
   18, 13, 53, 17, 84, 31, 17, 54, 15, 32, 15, 16, 31, 16, 53, 14, 32, 14, 54, 34, 39, 38, 25, 6,
   52, 2, 3, 55, 7, 22, 37, 36, 22, 38, 34, 55, 2, 36, 6, 7, 39, 3, 52, 37, 25, 58, 47, 23, 48, 23,
   24, 47, 24, 48, 12, 33, 11, 12, 0, 74, 27, 11, 32, 74, 0, 26, 49, 42]

private theorem table_conj :
    ((List.range 168).all fun i => i == 0 ||
      let w := wd 20 (conjBy.getD i 0)
      let a := tr (iw w ++ wd 20 i ++ w) 0
      w.all (· < 3) && (([[0], [1], [2], [0, 1], [2, 0]].any fun v => tr v 0 == a) ||
        tr (iw w ++ wd 20 i ++ wd 20 i ++ w) 0 == 1)) = true := by
  decide +kernel

private theorem wd_lt {i : ℕ} (hi : i < 168) :
    (wd 20 i).all (· < 3) = true ∧ tr (wd 20 i) 0 = i := by
  have h := tr_wd
  rw [List.all_eq_true] at h
  have h1 := h i (List.mem_range.2 hi)
  rw [Bool.and_eq_true, beq_iff_eq] at h1
  exact ⟨h1.2, h1.1⟩

private theorem iw_lt {w : List ℕ} (hw : w.all (· < 3) = true) : (iw w).all (· < 3) = true := by
  simp only [List.all_eq_true, decide_eq_true_eq, iw, List.mem_reverse, List.mem_map,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂] at hw ⊢
  intro l hl
  have := hw l hl
  interval_cases l <;> simp

-- A word that is trivial in some group with a pair is trivial in `L₂(7)`.
private theorem tr_eq_zero {t x : G} (h : Pair t x) (ht : t ≠ 1) {w : List ℕ}
    (hw : w.all (· < 3) = true) (h1 : ev t x w = 1) : tr w 0 = 0 := by
  obtain ⟨hi, h2⟩ := ev_eq h w hw
  rw [h1] at h2
  set i := tr w 0 with hidef
  by_contra h0
  have hc := table_conj
  rw [List.all_eq_true] at hc
  have h3 := hc i (List.mem_range.2 hi)
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, h0, false_or, List.any_eq_true] at h3
  generalize wd 20 (conjBy.getD i 0) = c at h3
  obtain ⟨hwj, h3⟩ := h3
  have hwi := (wd_lt hi).1
  have hx3 := h.three
  rcases h3 with ⟨v, hv, h3⟩ | h3
  · have hv3 : v.all (· < 3) = true := by
      have : ([[0], [1], [2], [0, 1], [2, 0]].all fun v => v.all (· < 3)) = true := by decide
      exact List.all_eq_true.1 this v hv
    have h4 := ev_congr h (v := v) (w := iw c ++ wd 20 i ++ c) (by
      simp only [List.all_append, hv3, iw_lt hwj, hwi, hwj, h3, beq_self_eq_true, Bool.and_self])
    rw [ev_append, ev_append, ← h2, ev_iw h.two _ hwj, mul_one, inv_mul_cancel] at h4
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    have h7 := h.seven
    have h22 := h.two
    refine ht ?_
    rcases hv with rfl | rfl | rfl | rfl | rfl
    · simpa [ev, letter] using h4
    · have h5 : x = 1 := by simpa [ev, letter] using h4
      rw [h5, mul_one, show 7 = 2 * 3 + 1 by norm_num, pow_succ, pow_mul, h22, one_pow,
        one_mul] at h7
      exact h7
    · have h5 : x = 1 := by simpa [ev, letter] using h4
      rw [h5, mul_one, show 7 = 2 * 3 + 1 by norm_num, pow_succ, pow_mul, h22, one_pow,
        one_mul] at h7
      exact h7
    · have h5 : t * x = 1 := by simpa [ev, letter] using h4
      refine eq_one_of_sq_of_cube h22 ?_
      rw [eq_inv_of_mul_eq_one_left h5, inv_pow, hx3, inv_one]
    · have h5 : x⁻¹ * t = 1 := by simpa [ev, letter] using h4
      refine eq_one_of_sq_of_cube h22 ?_
      rw [← inv_mul_eq_one.1 h5, hx3]
  · have h4 := ev_congr h (v := iw c ++ wd 20 i ++ wd 20 i ++ c) (w := [0]) (by
      have h5 : tr [0] 0 = 1 := by decide +kernel
      simp only [List.all_append, iw_lt hwj, hwi, hwj, h3, h5, beq_self_eq_true, Bool.and_self]
      simp)
    rw [ev_append, ev_append, ev_append, ← h2, ev_iw h.two _ hwj, mul_one, mul_one,
      inv_mul_cancel] at h4
    exact ht (by simpa [ev, letter] using h4.symm)

end Table

section Centralizers

variable {G : Type*} [Group G]

-- The words `wp` and `wq` generate, with `t`, a dihedral group of order 8; the words `wy` and `wz`
-- have order 3 and normalize the four-groups `{1, t, wp, t * wp}` and `{1, t, wq, t * wq}`.
private def wp (t x : G) : G := x⁻¹ * t * x * t * x⁻¹ * t * x
private def wq (t x : G) : G := x * t * x⁻¹ * t * x * t * x⁻¹
private def wy (t x : G) : G := x⁻¹ * t * x⁻¹ * t * x⁻¹ * t * x * t * x⁻¹
private def wz (t x : G) : G := x⁻¹ * t * x⁻¹ * t * x⁻¹ * t * x * t * x
-- An auxiliary element of order 3.
private def ww (t x : G) : G := t * x * t * x * t * x⁻¹ * t * x⁻¹

private theorem wp_mul_wp {t x : G} (ht : t ^ 2 = 1) : wp t x * wp t x = 1 := by
  have ht' := mul_self_of_sq ht
  have h (a : G) : t * (t * a) = a := by rw [← mul_assoc, ht', one_mul]
  simp [wp, mul_assoc, h]

private theorem wq_mul_wq {t x : G} (ht : t ^ 2 = 1) : wq t x * wq t x = 1 := by
  have ht' := mul_self_of_sq ht
  have h (a : G) : t * (t * a) = a := by rw [← mul_assoc, ht', one_mul]
  simp [wq, mul_assoc, h]

private theorem ww_pow_three {t x : G} (h : Pair t x) : ww t x ^ 3 = 1 := by
  have h1 := ev_congr h (v := (List.replicate 3 [0, 1, 0, 1, 0, 2, 0, 2]).flatten) (w := [])
    (by decide +kernel)
  simpa [ev, letter, ww, pow_succ, mul_assoc] using h1

-- An element `u` centralizing `t`, `wp t x` and `wq t x`, together with the consequences of its
-- action on the two four-groups.
private structure Cent (t x u : G) : Prop where
  comm : Commute u t
  commP : Commute u (wp t x)
  commQ : Commute u (wq t x)
  y : (u * wy t x) ^ 3 = 1
  z : (u * wz t x) ^ 3 = 1

-- If `u` and `u * t` satisfy `Cent` and `u ^ 2 = 1`, then `u` lies in every subgroup containing `t`
-- and `x`.
private theorem mem_of_centralizes_two (hG : SmallOrders G) (H : Subgroup G) {t x u : G}
    (h : Pair t x) (htH : t ∈ H) (hxH : x ∈ H) (hu : u ^ 2 = 1) (h1 : Cent t x u)
    (h2 : Cent t x (u * t)) : u ∈ H := by
  have ht := h.two
  have ht' := mul_self_of_sq ht
  have hw := ww_pow_three h
  have hut : (u * t) ^ 2 = 1 := by rw [h1.comm.mul_pow, hu, ht, one_mul]
  have hutt : u * t * t = u := by rw [mul_assoc, ht', mul_one]
  have back : u * t ∈ H → u ∈ H := fun h => by simpa using H.mul_mem h (H.inv_mem htH)
  have leaf : ∀ s : G, s ^ 2 = 1 → Cent t x s →
      ∀ (rels : List (List ℕ × ℕ)) (defs : List (ℕ × ℕ)) (deds : List (ℕ × ℕ × ℕ)),
      check (fun l => [0, 2, 1, 3].getD l l) ([([1], 3), ([0, 1], 7), ([0, 1, 0, 2], 4),
        ([3, 2, 0, 1, 0, 2, 0, 1], 2), ([3, 1, 0, 2, 0, 1, 0, 2], 2),
        ([3, 2, 0, 2, 0, 2, 0, 1, 0, 2], 3), ([3, 2, 0, 2, 0, 2, 0, 1, 0, 1], 3)] ++ rels)
        [0, 1] defs deds 3 = true →
      (∀ r ∈ rels, (r.1.map (letter [t, x, x⁻¹, s])).prod ^ r.2 = 1) → s ∈ H := by
    intro s hs hc rels defs deds hcheck hrels
    have hp : (s * wp t x) ^ 2 = 1 := by
      rw [hc.commP.mul_pow, hs, one_mul, sq, wp_mul_wp ht]
    have hq : (s * wq t x) ^ 2 = 1 := by
      rw [hc.commQ.mul_pow, hs, one_mul, sq, wq_mul_wq ht]
    have hy := hc.y
    have hz := hc.z
    simp only [wp, wq, wy, wz, ← mul_assoc] at hp hq hy hz
    exact mem_of_check H (letter [t, x, x⁻¹, s]) _ (letters_four ht hs) _
      (List.forall_mem_append.2 ⟨by
        relators
        exact ⟨h.three, h.seven, h.four, hp, hq, hy, hz⟩, hrels⟩) [0, 1]
      (by simp [letter, htH, hxH]) defs deds 3 hcheck
  have hwi : (ww t x)⁻¹ = x * t * x * t * x⁻¹ * t * x⁻¹ * t := by
    simp [ww, mul_assoc, inv_eq_of_mul_eq_one_right ht']
  -- the products of `s` and of `s * t` with `ww t x`
  have h3 : ∀ s, s ^ 2 = 1 → Cent t x s → (s * ww t x) ^ 3 = 1 → s ∈ H := fun s hs hc h0 =>
    leaf s hs hc [([3, 0, 1, 0, 1, 0, 2, 0, 2], 3)]
      [(0, 3), (1, 2), (2, 0), (3, 1), (1, 0), (3, 2), (5, 2), (6, 0), (8, 1), (7, 0), (10, 2),
       (11, 0), (9, 0), (12, 1), (14, 0), (15, 1), (16, 3), (13, 1), (1, 1), (19, 0), (20, 2),
       (18, 1), (4, 3), (22, 0), (24, 2), (23, 1), (12, 2), (27, 0)]
      [(4, 4, 12), (6, 0, 0), (17, 7, 1), (2, 0, 0), (21, 3, 12), (21, 1, 1), (17, 0, 0),
       (13, 0, 0), (25, 6, 28), (27, 0, 0), (28, 1, 13), (17, 2, 0), (13, 4, 0), (6, 3, 0),
       (19, 5, 0), (4, 7, 8)]
        (by decide +kernel) (by relators; simpa only [ww, ← mul_assoc] using h0)
  have h47 : ∀ s, s ^ 2 = 1 → Cent t x s → (s * t) ^ 2 = 1 → (s * ww t x) ^ 4 = 1 →
      (s * t * ww t x) ^ 7 = 1 → s ∈ H := by
    intro s hs hc hst h0 h1
    have h2 : (s * t * ww t x * (t * s) * (ww t x)⁻¹) ^ 4 = 1 := by
      rw [← hc.comm.eq]
      exact (pair_of_small hG hst hw h1).four
    rw [hwi] at h2
    simp only [ww, ← mul_assoc] at h0 h1 h2
    exact leaf s hs hc [([3, 0, 1, 0, 1, 0, 2, 0, 2], 4), ([3, 0, 0, 1, 0, 1, 0, 2, 0, 2], 7),
        ([3, 0, 0, 1, 0, 1, 0, 2, 0, 2, 0, 3, 1, 0, 1, 0, 2, 0, 2, 0], 4)]
      [(0, 3), (1, 0), (1, 2), (3, 0), (4, 2), (5, 0), (2, 2), (7, 0), (8, 2), (9, 0), (10, 1),
       (6, 1), (11, 0), (12, 0), (14, 1), (13, 1), (15, 0), (16, 3), (18, 0), (17, 3), (19, 2),
       (21, 0), (22, 2), (23, 0), (24, 1), (25, 0), (1, 1), (4, 1), (27, 0), (29, 1), (29, 2),
       (15, 1), (31, 3), (33, 2), (32, 0), (34, 0), (34, 2), (15, 3), (38, 0), (38, 2), (40, 0),
       (41, 2), (42, 0), (43, 1), (44, 0), (45, 1), (46, 0), (46, 3), (48, 2), (48, 0), (49, 0),
       (51, 2), (52, 0), (53, 1), (54, 0), (55, 1), (56, 3), (56, 0), (20, 0), (10, 3), (60, 2),
       (61, 0), (62, 2), (63, 0), (64, 1), (65, 0), (66, 1), (67, 0), (6, 2), (69, 0), (60, 1),
       (71, 0), (11, 3), (73, 1), (74, 0), (25, 1), (75, 1), (77, 0), (78, 1), (79, 0), (76, 0),
       (81, 2), (80, 2), (82, 0), (75, 2), (13, 3), (34, 3), (87, 2), (88, 0), (86, 2), (90, 0),
       (91, 2), (92, 0), (41, 1), (94, 0), (85, 0)]
      [(26, 7, 35), (3, 0, 0), (5, 0, 0), (28, 4, 12), (31, 0, 0), (31, 3, 12), (30, 1, 0),
       (14, 0, 0), (35, 5, 27), (33, 2, 0), (37, 0, 0), (55, 8, 69), (69, 0, 0), (35, 2, 15),
       (36, 0, 0), (27, 1, 13), (37, 1, 0), (61, 0, 0), (24, 0, 0), (73, 4, 9), (84, 0, 0),
       (85, 0, 0), (91, 4, 11), (92, 0, 0), (96, 1, 13), (34, 3, 0), (96, 3, 13), (18, 0, 0),
       (93, 4, 13), (88, 0, 0), (77, 1, 13), (40, 2, 15), (19, 8, 61)]
        (by decide +kernel) (by relators; exact ⟨h0, h1, h2⟩)
  rcases hG (u * ww t x) with a | a | a
  · rcases hG (u * t * ww t x) with b | b | b
    · simp only [ww, ← mul_assoc] at a b
      exact leaf u hu h1 [([3, 0, 1, 0, 1, 0, 2, 0, 2], 4), ([3, 0, 0, 1, 0, 1, 0, 2, 0, 2], 4)]
        [(0, 3), (1, 1), (2, 0), (3, 2), (1, 2), (5, 0), (6, 1), (4, 3), (8, 2), (9, 0), (10, 1),
         (11, 0), (12, 2), (13, 0), (9, 2), (15, 3), (16, 1), (17, 0), (18, 1), (19, 0), (1, 0),
         (13, 3), (22, 0), (22, 2), (24, 0), (25, 2), (14, 3), (27, 2), (28, 0), (29, 2), (30, 0),
         (31, 1), (32, 0), (33, 1), (34, 0), (35, 3), (36, 2), (37, 0), (38, 2), (39, 0), (40, 1),
         (41, 0), (39, 2), (43, 0), (24, 2), (45, 0), (46, 2), (18, 3), (48, 2), (49, 0), (50, 2),
         (51, 0), (52, 1), (53, 0), (54, 1), (55, 0), (50, 1), (57, 0), (58, 2), (59, 0), (60, 2),
         (61, 0), (62, 2), (9, 3)]
        [(4, 3, 12), (5, 0, 0), (7, 4, 12), (3, 5, 3), (4, 0, 0), (8, 2, 0), (15, 0, 0),
         (20, 6, 25), (20, 0, 0), (17, 1, 13), (6, 0, 0), (26, 8, 36), (21, 7, 2), (43, 0, 0),
         (44, 1, 13), (14, 2, 0), (10, 0, 0), (15, 1, 0), (45, 0, 0), (51, 0, 0), (64, 4, 9),
         (61, 0, 0), (47, 3, 12), (47, 1, 13), (56, 0, 0), (55, 2, 13), (52, 0, 0), (30, 1, 1),
         (49, 0, 0), (19, 4, 0), (18, 3, 0)] (by decide +kernel) (by relators; exact ⟨a, b⟩)
    · exact back (h3 _ hut h2 b)
    · exact h47 u hu h1 hut a b
  · exact h3 u hu h1 a
  · rcases hG (u * t * ww t x) with b | b | b
    · exact back (h47 _ hut h2 (by rwa [hutt]) b (by rwa [hutt]))
    · exact back (h3 _ hut h2 b)
    · have a' := (pair_of_small hG hu hw a).four
      have b' : (u * t * ww t x * (t * u) * (ww t x)⁻¹) ^ 4 = 1 := by
        rw [← h1.comm.eq]
        exact (pair_of_small hG hut hw b).four
      rw [hwi] at a' b'
      simp only [ww, ← mul_assoc] at a b a' b'
      exact leaf u hu h1 [([3, 0, 1, 0, 1, 0, 2, 0, 2], 7),
          ([3, 0, 1, 0, 1, 0, 2, 0, 2, 3, 1, 0, 1, 0, 2, 0, 2, 0], 4),
          ([3, 0, 0, 1, 0, 1, 0, 2, 0, 2], 7),
          ([3, 0, 0, 1, 0, 1, 0, 2, 0, 2, 0, 3, 1, 0, 1, 0, 2, 0, 2, 0], 4)]
        [(0, 3), (1, 2), (2, 0), (3, 2), (4, 0), (5, 1), (6, 0), (7, 1), (8, 0), (9, 3), (10, 2),
         (11, 0), (12, 2), (13, 0), (14, 1), (15, 0), (16, 1), (17, 0), (18, 3), (19, 2), (20, 0),
         (21, 2), (22, 0), (23, 1), (24, 0), (25, 1), (26, 0), (27, 3), (28, 2), (29, 0), (30, 2),
         (31, 0), (32, 1), (33, 0), (34, 1), (35, 0), (36, 3), (37, 2), (38, 0), (39, 2), (40, 0),
         (41, 1), (42, 0), (43, 1), (44, 0), (45, 3), (46, 2), (47, 0), (48, 2), (49, 0), (50, 1),
         (51, 0), (52, 1), (37, 0), (19, 0)]
        [(1, 7, 1), (0, 10, 62)] (by decide +kernel) (by relators; exact ⟨a, a', b, b'⟩)

-- The same for an element `u` with `u ^ 2 = t`.
private theorem mem_of_centralizes_four (hG : SmallOrders G) (H : Subgroup G) {t x u : G}
    (h : Pair t x) (htH : t ∈ H) (hxH : x ∈ H) (hu : u ^ 2 = t) (h1 : Cent t x u) : u ∈ H := by
  have ht := h.two
  have ht' := mul_self_of_sq ht
  have leaf : ∀ (k : ℕ) (defs : List (ℕ × ℕ)) (deds : List (ℕ × ℕ × ℕ)),
      check (fun l => [0, 2, 1, 4, 3].getD l l) [([1], 3), ([0, 1], 7), ([0, 1, 0, 2], 4),
        ([3, 3, 0], 1), ([3, 2, 0, 1, 0, 2, 0, 1, 4, 2, 0, 1, 0, 2, 0, 1], 1),
        ([3, 1, 0, 2, 0, 1, 0, 2, 4, 1, 0, 2, 0, 1, 0, 2], 1),
        ([3, 2, 0, 2, 0, 2, 0, 1, 0, 2], 3), ([3, 2, 0, 2, 0, 2, 0, 1, 0, 1], 3),
        ([3, 2, 0, 1], k)] [0, 1] defs deds 3 = true → (u * x⁻¹ * t * x) ^ k = 1 → u ∈ H := by
    intro k defs deds hc hk
    have cc : ∀ b : G, b * b = 1 → Commute u b → u * b * u⁻¹ * b = 1 := fun b hb hub => by
      rw [hub.eq, mul_inv_cancel_right, hb]
    have h0 : u * u * t = 1 := by rw [← sq, hu, ht']
    have hp := cc _ (wp_mul_wp ht) h1.commP
    have hq := cc _ (wq_mul_wq ht) h1.commQ
    have hy := h1.y
    have hz := h1.z
    simp only [wp, wq, wy, wz, ← mul_assoc] at hp hq hy hz
    exact mem_of_check H (letter [t, x, x⁻¹, u, u⁻¹]) _ (letters_five ht) _
      (by relators; exact ⟨h.three, h.seven, h.four, h0, hp, hq, hy, hz, hk⟩) [0, 1]
      (by simp [letter, htH, hxH]) defs deds 3 hc
  rcases hG (u * x⁻¹ * t * x) with a | a | a
  · exact leaf 4
      [(0, 3), (1, 1), (2, 0), (3, 2), (3, 1), (5, 0), (6, 1), (6, 2), (8, 0), (9, 2), (10, 0),
       (7, 0), (11, 2), (13, 3), (12, 2), (14, 1), (1, 2), (17, 0), (18, 1), (17, 3), (20, 1),
       (21, 0), (22, 1), (23, 0), (24, 2), (25, 0), (12, 1), (10, 2), (22, 2), (28, 3), (30, 2),
       (31, 0), (32, 1), (24, 1), (30, 1), (35, 0), (36, 1), (37, 0), (38, 2), (39, 0), (36, 2),
       (38, 1)]
      [(0, 3, 0), (1, 3, 2), (4, 4, 12), (4, 0, 0), (8, 0, 0), (15, 7, 8), (17, 0, 0), (13, 1, 0),
       (18, 5, 11), (18, 0, 0), (13, 3, 0), (18, 3, 0), (15, 0, 0), (28, 0, 0), (28, 1, 0),
       (29, 0, 0), (27, 3, 0), (34, 6, 26), (25, 0, 0), (17, 5, 8), (31, 0, 0), (41, 8, 0),
       (41, 0, 0), (41, 4, 12), (40, 1, 13), (39, 0, 0), (42, 2, 14), (28, 6, 0)]
        (by decide +kernel) a
  · exact leaf 3
      [(0, 3), (1, 2), (2, 0), (3, 1), (1, 1), (5, 0), (6, 2), (6, 1), (8, 0), (9, 2), (10, 0),
       (9, 1), (11, 2), (13, 0)]
      [(0, 3, 0), (4, 5, 12), (2, 0, 0), (7, 8, 0), (7, 4, 12), (7, 0, 0), (12, 6, 26), (10, 0, 0),
       (14, 1, 1), (3, 0, 0), (3, 2, 0)] (by decide +kernel) a
  · exact leaf 7
      [(0, 4), (1, 2), (2, 0), (3, 1), (2, 2), (5, 0), (6, 2), (7, 3), (8, 2), (9, 0), (10, 1),
       (11, 0), (12, 2), (13, 0), (13, 2), (15, 0), (16, 2), (17, 0), (4, 3)]
      [(1, 3, 1), (4, 5, 12), (5, 0, 0), (7, 4, 12), (7, 3, 0), (6, 6, 3), (7, 0, 0), (18, 1, 13),
       (9, 7, 9), (4, 3, 0), (19, 3, 2), (19, 0, 0), (19, 8, 26)] (by decide +kernel) a

end Centralizers

section Existence

universe u

open scoped commutatorElement

variable {G : Type*} [Group G]

-- If `y` of order 3 normalizes `K` and does not lie in `K`, then `k * y` has order 3 for `k ∈ K`.
private theorem pow_three_of_normalizes (hG : SmallOrders G) (K : Subgroup G) {k y : G}
    (hy : y ^ 3 = 1) (hyK : y ∉ K) (hn : ∀ g ∈ K, y * g * y⁻¹ ∈ K) (hk : k ∈ K) :
    (k * y) ^ 3 = 1 := by
  have h3 : (k * y) ^ 3 ∈ K := by
    have h : (k * y) ^ 3 = k * (y * k * y⁻¹) * (y * (y * k * y⁻¹) * y⁻¹) * y ^ 3 := by
      simp [pow_succ, mul_assoc]
    rw [h, hy, mul_one]
    exact K.mul_mem (K.mul_mem hk (hn _ hk)) (hn _ (hn _ hk))
  have h1 : k * y ∈ K → False := fun h => hyK (by simpa using K.mul_mem (K.inv_mem hk) h)
  rcases hG (k * y) with h | h | h
  · refine (h1 ?_).elim
    rw [pow_succ] at h
    exact (K.mul_mem_cancel_left h3).1 (h ▸ K.one_mem)
  · exact h
  · refine (h1 ?_).elim
    rw [show 7 = 3 + 3 + 1 by norm_num, pow_succ, pow_add] at h
    exact (K.mul_mem_cancel_left (K.mul_mem h3 h3)).1 (h ▸ K.one_mem)

-- A normal subgroup on which an element of order 3 acts without fixed points has class at most 2.
private theorem commutator_central (O : Subgroup G) {x : G} (hx : x ^ 3 = 1)
    (hO : ∀ g ∈ O, x * g * x⁻¹ ∈ O) (h3 : ∀ g ∈ O, (g * x) ^ 3 = 1)
    (hs : ∀ g ∈ O, g ^ 4 = 1 ∨ g ^ 7 = 1) {g h k : G} (hg : g ∈ O) (hh : h ∈ O) (hk : k ∈ O) :
    Commute ⁅g, h⁆ k := by
  set φ : MulAut G := MulAut.conj x with hφ
  have φ3 : ∀ g, φ (φ (φ g)) = g := fun g => by
    have : φ (φ (φ g)) = x ^ 3 * g * (x ^ 3)⁻¹ := by
      simp [hφ, MulAut.conj_apply, pow_succ, mul_assoc]
    rw [this, hx]
    simp
  have φO : ∀ g ∈ O, φ g ∈ O := hO
  have h0 : ∀ g ∈ O, g * φ g * φ (φ g) = 1 := fun g hg => by
    have : g * φ g * φ (φ g) = (g * x) ^ 3 * (x ^ 3)⁻¹ := by
      simp [hφ, MulAut.conj_apply, pow_succ, mul_assoc]
    rw [this, h3 g hg, hx]
    simp
  have h0' : ∀ g ∈ O, φ (φ g) = (φ g)⁻¹ * g⁻¹ := fun g hg => by
    rw [← mul_inv_rev]
    exact (inv_eq_of_mul_eq_one_right (h0 g hg)).symm
  have hc : ∀ g ∈ O, g * φ g = φ g * g := fun g hg => by
    have h1 := h0' g⁻¹ (O.inv_mem hg)
    simp only [map_inv, inv_inv] at h1
    rw [h0' g hg, mul_inv_rev, inv_inv, inv_inv] at h1
    exact h1
  have h4 : ∀ n ∈ O, ∀ m ∈ O, ⁅n, m⁆ = ⁅(φ (φ n))⁻¹, (φ m)⁻¹⁆ := by
    intro n hn m hm
    have e := h0 (n * m⁻¹) (O.mul_mem hn (O.inv_mem hm))
    simp only [map_mul, map_inv] at e
    rw [h0' n hn, h0' m hm] at e
    have e1 : φ n * (φ m)⁻¹ * (φ n)⁻¹ = m * n⁻¹ * m⁻¹ * (φ m)⁻¹ * n := by
      have : φ n * (φ m)⁻¹ * (φ n)⁻¹ = (n * m⁻¹)⁻¹ *
          (n * m⁻¹ * (φ n * (φ m)⁻¹) * ((φ n)⁻¹ * n⁻¹ * ((φ m)⁻¹ * m⁻¹)⁻¹)) *
          (m * φ m)⁻¹ * n := by
        group
      have hcm : (φ m)⁻¹ * m⁻¹ = m⁻¹ * (φ m)⁻¹ := by
        rw [← mul_inv_rev, ← mul_inv_rev, hc m hm]
      rw [this, e, mul_inv_rev m, hcm]
      simp [mul_assoc]
    rw [h0' n hn, commutatorElement_def, commutatorElement_def]
    simp only [mul_inv_rev, inv_inv]
    have : n * φ n * (φ m)⁻¹ * ((φ n)⁻¹ * n⁻¹) * φ m =
        n * (φ n * (φ m)⁻¹ * (φ n)⁻¹) * n⁻¹ * φ m := by group
    rw [this, e1]
    group
  have h5 : ∀ n ∈ O, ∀ m ∈ O, ⁅n, m⁆ = ⁅φ n, φ (φ m)⁆ := by
    intro n hn m hm
    rw [h4 n hn m hm, h4 _ (O.inv_mem (φO _ (φO _ hn))) _ (O.inv_mem (φO _ hm))]
    simp only [map_inv, inv_inv, φ3]
  have h6 : ∀ n ∈ O, ∀ m ∈ O, φ (φ ⁅n, m⁆) = ⁅n, φ m⁆ := by
    intro n hn m hm
    rw [map_commutatorElement, map_commutatorElement, h5 _ (φO _ (φO _ hn)) _ (φO _ (φO _ hm))]
    simp only [φ3]
  have hexp : ∀ n m k : G, ⁅n, m * k⁆ = ⁅n, m⁆ * (m * ⁅n, k⁆ * m⁻¹) := by
    intro n m k
    simp only [commutatorElement_def]
    group
  have h7 : ∀ n ∈ O, ∀ k ∈ O, ∀ m ∈ O, Commute ⁅n, φ k⁆ ((φ m)⁻¹ * φ (φ m)) := by
    intro n hn k hk m hm
    have e1 := h6 n hn (m * k) (O.mul_mem hm hk)
    simp only [hexp, map_mul, map_inv, h6 n hn m hm, h6 n hn k hk] at e1
    have e2 := mul_left_cancel e1
    rw [commute_iff_eq]
    calc ⁅n, φ k⁆ * ((φ m)⁻¹ * φ (φ m))
        = (φ m)⁻¹ * (φ m * ⁅n, φ k⁆ * (φ m)⁻¹) * φ (φ m) := by group
      _ = (φ m)⁻¹ * (φ (φ m) * ⁅n, φ k⁆ * (φ (φ m))⁻¹) * φ (φ m) := by rw [e2]
      _ = (φ m)⁻¹ * φ (φ m) * ⁅n, φ k⁆ := by group
  have h8 : ∀ m ∈ O, Commute ⁅g, h⁆ (m⁻¹ * φ m) := by
    intro m hm
    have := h7 g hg (φ (φ h)) (φO _ (φO _ hh)) (φ (φ m)) (φO _ (φO _ hm))
    simpa only [φ3] using this
  have h9 : ∀ m ∈ O, Commute ⁅g, h⁆ (m ^ 3) := by
    intro m hm
    have hm' := φO _ (φO _ hm)
    have e1 := h8 _ hm'
    have e2 := h8 _ hm
    rw [φ3] at e1
    have e3 := h0' _ hm'
    simp only [φ3] at e3
    have e4 := hc _ hm'
    rw [φ3] at e4
    have key : ∀ a b m : G, b = m⁻¹ * a⁻¹ → a * m = m * a → m ^ 3 = a⁻¹ * m * (m⁻¹ * b)⁻¹ := by
      intro a b m hb ham
      subst hb
      have : a⁻¹ * m * (m⁻¹ * (m⁻¹ * a⁻¹))⁻¹ = a⁻¹ * (m * a) * m * m := by
        simp [mul_assoc]
      rw [this, ← ham]
      simp [pow_succ, mul_assoc]
    rw [key _ _ m e3 e4]
    exact e1.mul_right e2.inv_right
  rcases hs k hk with hk' | hk'
  · have h1 := (h9 k hk).pow_right 3
    rwa [← pow_mul, show 3 * 3 = 4 * 2 + 1 by norm_num, pow_succ, pow_mul, hk', one_pow,
      one_mul] at h1
  · have h1 := (h9 k hk).pow_right 5
    rwa [← pow_mul, show 3 * 5 = 7 * 2 + 1 by norm_num, pow_succ, pow_mul, hk', one_pow,
      one_mul] at h1

-- Commuting elements of order 7 and of order 2 or 3 do not occur.
private theorem eq_one_of_commute (hG : SmallOrders G) {a b : G} (hab : Commute a b)
    (hb : b ^ 7 = 1) (ha : a ^ 2 = 1 ∨ a ^ 3 = 1) : a = 1 ∨ b = 1 := by
  have h4 : b ^ 4 = 1 → b = 1 := fun h => by
    have : b = (b ^ 4) ^ 2 * (b ^ 7)⁻¹ := by group
    rw [this, h, hb]; simp
  have h3 : b ^ 3 = 1 → b = 1 := fun h => by
    have : b = b ^ 7 * ((b ^ 3) ^ 2)⁻¹ := by group
    rw [this, h, hb]; simp
  rcases ha with ha | ha
  · rcases hG (a * b) with h | h | h
    · rw [hab.mul_pow, show 4 = 2 * 2 by norm_num, pow_mul, ha, one_pow, one_mul] at h
      exact Or.inr (h4 h)
    · refine Or.inr (h3 ?_)
      have h' : ((a * b) ^ 3) ^ 2 = 1 := by rw [h, one_pow]
      rw [hab.mul_pow, (hab.pow_pow 3 3).mul_pow, ← pow_mul, mul_comm 3 2, pow_mul, ha, one_pow,
        one_mul, ← pow_mul] at h'
      have h6 : b ^ 3 = (b ^ (3 * 2))⁻¹ ^ 4 * (b ^ 7) ^ 3 * b ^ 6 := by group
      rw [h6, hb, show b ^ 6 = b ^ (3 * 2) by norm_num, h']
      simp
    · rw [hab.mul_pow, hb, mul_one, show 7 = 2 * 3 + 1 by norm_num, pow_succ, pow_mul, ha, one_pow,
        one_mul] at h
      exact Or.inl h
  · rcases hG (a * b) with h | h | h
    · refine Or.inr (h4 ?_)
      have h' : ((a * b) ^ 4) ^ 3 = 1 := by rw [h, one_pow]
      rw [hab.mul_pow, (hab.pow_pow 4 4).mul_pow, ← pow_mul, mul_comm 4 3, pow_mul, ha, one_pow,
        one_mul, ← pow_mul] at h'
      have h6 : b ^ 4 = (b ^ (3 * 4)) ^ 5 * (b ^ 7)⁻¹ ^ 8 := by group
      rw [h6, hb, show b ^ (3 * 4) = b ^ (4 * 3) by norm_num, h']
      simp
    · rw [hab.mul_pow, ha, one_mul] at h
      exact Or.inr (h3 h)
    · rw [hab.mul_pow, hb, mul_one, show 7 = 3 * 2 + 1 by norm_num, pow_succ, pow_mul, ha, one_pow,
        one_mul] at h
      exact Or.inl h

-- Relations in the symmetric group of degree 4.
private theorem s4_rel {v z : G} (hv : v ^ 2 = 1) (hz : z ^ 3 = 1) (h : (v * z) ^ 4 = 1) :
    (z⁻¹ * v * z * v) ^ 3 = 1 ∧ (z⁻¹ * v * z * v * z⁻¹) ^ 2 = 1 ∧
      Commute v (z⁻¹ * v * z * v * z⁻¹) := by
  have hv' : v * v = 1 := mul_self_of_sq hv
  have hvi : v⁻¹ = v := inv_eq_of_mul_eq_one_right hv'
  have hz2 : z⁻¹ * z⁻¹ = z := by
    rw [← mul_inv_rev, ← sq]
    exact inv_eq_of_mul_eq_one_left (by rw [← pow_succ', hz])
  have hzz (a : G) : z⁻¹ * (z⁻¹ * a) = z * a := by rw [← mul_assoc, hz2]
  have h1 : v * z * v = z⁻¹ * v * z⁻¹ * v * z⁻¹ := by
    have : v * z * v = (v * z) ^ 4 * (z * v * z * v * z)⁻¹ := by
      simp [pow_succ, mul_assoc]
    rw [this, h]
    simp [mul_assoc, hvi]
  have h2 : z⁻¹ * v * z * v = z * v * z⁻¹ * (z * v)⁻¹ := by
    have : z⁻¹ * v * z * v = z⁻¹ * (v * z * v) := by simp [mul_assoc]
    rw [this, h1]
    simp [mul_assoc, hvi, hzz]
  have h3 : (z⁻¹ * v * z * v) ^ 3 = 1 := by
    rw [h2, conj_pow, inv_pow, hz]
    simp
  have hA : v * z⁻¹ * v = z * v * z * v * z := by
    have := congrArg (·⁻¹) h1
    simpa [mul_assoc, hvi] using this
  have hzz' : z * z = z⁻¹ := by
    rw [eq_inv_iff_mul_eq_one, ← sq, ← pow_succ, hz]
  have h4 : z⁻¹ * v * z * v * z⁻¹ * (z⁻¹ * v * z * v * z⁻¹) = 1 := by
    calc z⁻¹ * v * z * v * z⁻¹ * (z⁻¹ * v * z * v * z⁻¹)
        = z⁻¹ * (v * z * v) * (z⁻¹ * z⁻¹) * (v * z * v) * z⁻¹ := by simp only [mul_assoc]
      _ = z⁻¹ * z⁻¹ * v * z⁻¹ * (v * z⁻¹ * v) * z⁻¹ * v * z⁻¹ * z⁻¹ := by
          rw [hz2, h1]
          simp only [mul_assoc, inv_mul_cancel_left, hzz]
      _ = z⁻¹ * z⁻¹ * (v * v) * z * (v * v) * z⁻¹ * z⁻¹ := by
          rw [hA]
          simp only [mul_assoc, inv_mul_cancel_left, mul_inv_cancel_left]
      _ = z⁻¹ * z⁻¹ * z⁻¹ := by
          rw [hv']
          simp only [mul_assoc, mul_one, inv_mul_cancel_left]
      _ = 1 := by rw [hz2, mul_inv_cancel]
  refine ⟨h3, by rw [sq, h4], ?_⟩
  have h5 : v * (z⁻¹ * v * z * v * z⁻¹) * v = z⁻¹ * v * z * v * z⁻¹ := by
    calc v * (z⁻¹ * v * z * v * z⁻¹) * v = v * z⁻¹ * v * z * (v * z⁻¹ * v) := by
          simp only [mul_assoc]
      _ = z * v * z * v * (z * z * z) * v * z * v * z := by
          rw [hA]
          simp only [mul_assoc]
      _ = z * v * z * (v * v) * z * v * z := by
          rw [hzz', inv_mul_cancel, mul_one]
          simp only [mul_assoc]
      _ = z * v * (z * z) * v * z := by
          rw [hv', mul_one]
          simp only [mul_assoc]
      _ = (z⁻¹ * v * z * v * z⁻¹)⁻¹ := by
          rw [hzz']
          simp [mul_assoc, hvi]
      _ = z⁻¹ * v * z * v * z⁻¹ := inv_eq_of_mul_eq_one_right h4
  rw [commute_iff_eq]
  have h6 := congrArg (· * v) h5
  simpa only [mul_assoc, hv', mul_one] using h6

private theorem quotient_small (hG : SmallOrders G) (N : Subgroup G) [N.Normal] :
    SmallOrders (G ⧸ N) := by
  intro q
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N q
  rcases hG g with h | h | h
  · exact Or.inl (by rw [← map_pow, h, map_one])
  · exact Or.inr (Or.inl (by rw [← map_pow, h, map_one]))
  · exact Or.inr (Or.inr (by rw [← map_pow, h, map_one]))

-- In a group without pairs, an involution with one product of order 3 with elements of order 3
-- has all such products of order 3.
private theorem mul_pow_three_of_noPair (hG : SmallOrders G) (hn : NoPair G) {v z z' : G}
    (hv : v ^ 2 = 1) (hv1 : v ≠ 1) (hz : z ^ 3 = 1) (hvz : (v * z) ^ 3 = 1) (hz' : z' ^ 3 = 1)
    (hz1 : z' ≠ 1) : (v * z') ^ 3 = 1 ∧ v * z' ≠ 1 := by
  have hv' : v * v = 1 := mul_self_of_sq hv
  refine ⟨?_, fun h => hz1 ?_⟩
  · rcases hG (v * z') with h | h | h
    · exfalso
      have hu : (z'⁻¹ * v * z') ^ 2 = 1 := by
        have := conj_pow (a := z'⁻¹) (b := v) (i := 2)
        rw [hv] at this
        simpa using this
      have h1 := eq_of_mul_pow_three hG hn hv hu hz hvz (s4_rel hv hz' h).1
      have hc : Commute v z' := by
        rw [commute_iff_eq]
        have := congrArg (z' * ·) h1
        simpa [mul_assoc] using this
      rw [hc.mul_pow, show 4 = 2 * 2 by norm_num, pow_mul, hv, one_pow, one_mul,
        show 2 * 2 = 3 + 1 by norm_num, pow_succ, hz', one_mul] at h
      exact hz1 h
    · exact h
    · exact absurd (hn v z' hv hz' h) hv1
  · have : z' = v := by
      have := congrArg (v * ·) h
      simpa [← mul_assoc, hv'] using this
    subst this
    rw [pow_succ, hv, one_mul] at hz'
    exact hz'

-- If all products of an involution and an element of order 3 have order 2, then there is no
-- element of order 7.
private theorem false_of_all_invert (hG : SmallOrders G) {t x y : G} (ht : t ^ 2 = 1) (ht1 : t ≠ 1)
    (hx : x ^ 3 = 1) (hx1 : x ≠ 1) (hy : y ^ 7 = 1) (hy1 : y ≠ 1)
    (h : ∀ t z : G, t ^ 2 = 1 → t ≠ 1 → z ^ 3 = 1 → (t * z) ^ 2 = 1) : False := by
  have inv : ∀ t z : G, t ^ 2 = 1 → t ≠ 1 → z ^ 3 = 1 → t * z * t⁻¹ = z⁻¹ := by
    intro t z ht ht1 hz
    have h1 := h t z ht ht1 hz
    have ht' : t⁻¹ = t := inv_eq_of_mul_eq_one_right (by rw [← sq, ht])
    rw [ht']
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← h1, sq]
    simp only [mul_assoc]
  set A : Subgroup G := Subgroup.centralizer {z | z ^ 3 = 1} with hA
  have hAn : A.Normal := by
    refine ⟨fun a ha g => ?_⟩
    rw [hA, Subgroup.mem_centralizer_iff] at ha ⊢
    intro z hz
    have h1 := ha (g⁻¹ * z * g) (by
      have := conj_pow (a := g⁻¹) (b := z) (i := 3)
      rw [show z ^ 3 = 1 from hz] at this
      simpa using this)
    have h2 := congrArg (fun w => g * w * g⁻¹) h1
    simpa [mul_assoc] using h2
  have hyt : (y * t * y⁻¹) ^ 2 = 1 := by rw [conj_pow, ht]; simp
  have hyt1 : y * t * y⁻¹ ≠ 1 := by simpa using ht1
  have hmem : t⁻¹ * (y * t * y⁻¹) ∈ A := by
    rw [hA, Subgroup.mem_centralizer_iff]
    intro z hz
    have h1 := inv _ z hyt hyt1 hz
    have h2 := inv t z ht ht1 hz
    generalize y * t * y⁻¹ = s at h1
    have h3 : t * z * t⁻¹ = s * z * s⁻¹ := by rw [h1, h2]
    have h4 := congrArg (fun w => t⁻¹ * w * s) h3
    simpa [mul_assoc] using h4
  have hQ := quotient_small hG A
  have hcomm : Commute (QuotientGroup.mk' A t) (QuotientGroup.mk' A y) := by
    have h1 : t * y * (t⁻¹ * (y * t * y⁻¹)) = t * y * t⁻¹ * y * t * y⁻¹ := by
      simp only [mul_assoc]
    have h2 := hAn.conj_mem _ hmem y⁻¹
    rw [commute_iff_eq, ← map_mul, ← map_mul]
    refine QuotientGroup.eq.2 ?_
    simpa [mul_assoc] using h2
  have hxA : ∀ a ∈ A, x * a = a * x := fun a ha => (Subgroup.mem_centralizer_iff.1 ha) x hx
  rcases eq_one_of_commute hQ hcomm (by rw [← map_pow, hy, map_one])
    (Or.inl (by rw [← map_pow, ht, map_one])) with h1 | h1
  · have h2 := hxA t ((QuotientGroup.eq_one_iff t).1 h1)
    have h3 := inv t x ht ht1 hx
    rw [← h2, mul_inv_cancel_right] at h3
    have h4 : x ^ 2 = 1 := by rw [sq]; nth_rw 1 [h3]; simp
    rw [pow_succ, h4, one_mul] at hx
    exact hx1 hx
  · have h2 := hxA y ((QuotientGroup.eq_one_iff y).1 h1)
    rcases eq_one_of_commute hG h2 hy (Or.inr hx) with h3 | h3
    · exact hx1 h3
    · exact hy1 h3

-- Conjugation on an elementary abelian normal 2-subgroup, written in a ring of characteristic 2.
private theorem exists_ring_action {G : Type u} [Group G] (V : Subgroup G) [V.Normal] (hV : V ≠ ⊥)
    (h2 : ∀ v ∈ V, v ^ 2 = 1) :
    ∃ (R : Type u) (_ : Ring R) (ρ : G →* R), (1 : R) + 1 = 0 ∧ (1 : R) ≠ 0 ∧
      (∀ g, ρ g = 1 ↔ ∀ v ∈ V, g * v = v * g) ∧
      (∀ g : G, g ^ 3 = 1 → (∀ v ∈ V, (v * g) ^ 3 = 1) → 1 + ρ g + ρ g ^ 2 = 0) ∧
      (∀ g : G, g ^ 7 = 1 → (∀ v ∈ V, g * v = v * g → v = 1) →
        ∑ i ∈ Finset.range 7, ρ g ^ i = 0) := by
  have hc : ∀ v w : V, v * w = w * v := by
    intro v w
    have h (u : V) : u⁻¹ = u := inv_eq_of_mul_eq_one_right (Subtype.ext (by
      have := h2 u u.2
      rwa [sq] at this))
    rw [← h (v * w), mul_inv_rev, h, h]
  let _ : CommGroup V := { (inferInstance : Group V) with mul_comm := hc }
  let ρ : G →* AddMonoid.End (Additive V) :=
    { toFun := fun g =>
        { toFun := fun w => Additive.ofMul (MulAut.conjNormal g w.toMul)
          map_zero' := by simp
          map_add' := fun a b => by simp }
      map_one' := by
        refine AddMonoidHom.ext fun w => ?_
        change Additive.ofMul (MulAut.conjNormal (1 : G) w.toMul) = w
        simp
      map_mul' := fun a b => by
        refine AddMonoidHom.ext fun w => ?_
        change Additive.ofMul (MulAut.conjNormal (a * b) w.toMul) =
          Additive.ofMul (MulAut.conjNormal a (MulAut.conjNormal b w.toMul))
        simp }
  have hρ : ∀ (g : G) (w : Additive V), ((ρ g w).toMul : G) = g * (w.toMul : G) * g⁻¹ :=
    fun g w => MulAut.conjNormal_apply g w.toMul
  have ext' : ∀ a b : Additive V, (a.toMul : G) = b.toMul → a = b := fun a b h =>
    Additive.toMul.injective (Subtype.ext h)
  have hadd : ∀ a b : Additive V, ((a + b).toMul : G) = a.toMul * b.toMul := fun _ _ => rfl
  refine ⟨AddMonoid.End (Additive V), inferInstance, ρ, ?_, ?_, ?_, ?_, ?_⟩
  · refine AddMonoidHom.ext fun w => ext' _ _ ?_
    change ((w.toMul : G) * w.toMul) = 1
    rw [← sq]
    exact h2 _ w.toMul.2
  · intro h
    refine hV ((Subgroup.eq_bot_iff_forall V).2 fun v hv => ?_)
    have h1 := congrArg (fun f : AddMonoid.End (Additive V) =>
      ((f (Additive.ofMul ⟨v, hv⟩)).toMul : G)) h
    exact h1
  · intro g
    constructor
    · intro h v hv
      have h1 := hρ g (Additive.ofMul ⟨v, hv⟩)
      rw [h] at h1
      exact (eq_mul_inv_iff_mul_eq.1 h1).symm
    · intro h
      refine AddMonoidHom.ext fun w => ext' _ _ ((hρ g w).trans ?_)
      rw [h _ w.toMul.2]
      exact mul_inv_cancel_right _ _
  · intro g hg h
    refine AddMonoidHom.ext fun w => ext' _ _ ?_
    have h1 := h _ w.toMul.2
    change (w.toMul : G) * (ρ g w).toMul * (((ρ g ^ 2) w).toMul : G) = 1
    rw [← map_pow, hρ, hρ]
    have h3 : (w.toMul : G) * (g * w.toMul * g⁻¹) * (g ^ 2 * w.toMul * (g ^ 2)⁻¹) =
        ((w.toMul : G) * g) ^ 3 * (g ^ 3)⁻¹ := by
      simp [pow_succ, mul_assoc]
    rw [h3, h1, hg, inv_one, mul_one]
  · intro g hg h
    have h1 := mul_geom_sum (ρ g) 7
    rw [← map_pow, hg, map_one, sub_self, sub_mul, one_mul, sub_eq_zero] at h1
    refine AddMonoidHom.ext fun w => ext' _ _ ?_
    set N := ∑ i ∈ Finset.range 7, ρ g ^ i
    have h3 := hρ g (N w)
    have h4 : ρ g (N w) = N w := by
      change (ρ g * N) w = N w
      rw [h1]
    rw [h4] at h3
    exact h _ (N w).toMul.2 (eq_mul_inv_iff_mul_eq.1 h3).symm

-- The trace `X + X⁻¹` of an element of order 3, of order dividing 4 and of order 7.
private theorem trace_type {R : Type*} [Ring R] (two : ∀ X : R, X + X = 0) {X X' : R}
    (h' : X' * X = 1)
    (hX : X ^ 4 = 1 ∨ 1 + X + X ^ 2 = 0 ∨ ∑ i ∈ Finset.range 7, X ^ i = 0 ∧ X ^ 7 = 1) :
    X + X' = 1 ∨ (X + X') ^ 2 = 0 ∨ (X + X') ^ 3 + (X + X') ^ 2 + 1 = 0 := by
  have neg : ∀ X : R, -X = X := fun X => neg_eq_of_add_eq_zero_left (two X)
  have inv : ∀ n, X ^ (n + 1) = 1 → X' = X ^ n := fun n hn => by
    calc X' = X' * X ^ (n + 1) := by rw [hn, mul_one]
      _ = X' * X * X ^ n := by rw [pow_succ', mul_assoc]
      _ = X ^ n := by rw [h', one_mul]
  rcases hX with hX | hX | ⟨hX, h7⟩
  · refine Or.inr (Or.inl ?_)
    rw [inv 3 hX]
    have : (X + X ^ 3) ^ 2 = X ^ 2 + X ^ 4 * X ^ 2 + (X ^ 4 + X ^ 4) := by noncomm_ring
    rw [this, hX, one_mul, two, two, add_zero]
  · refine Or.inl ?_
    have h3 : X ^ 3 = 1 := by
      have h : X ^ 3 - 1 = (X - 1) * (1 + X + X ^ 2) := by noncomm_ring
      rwa [hX, mul_zero, sub_eq_zero] at h
    rw [inv 2 h3, ← neg 1, eq_neg_iff_add_eq_zero, ← hX]
    abel
  · refine Or.inr (Or.inr ?_)
    rw [inv 6 h7]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one] at hX
    have : (X + X ^ 6) ^ 3 + (X + X ^ 6) ^ 2 + 1 =
        (1 + X + X ^ 2 + X ^ 3 + X ^ 4 + X ^ 5 + X ^ 6) +
          (X ^ 7 - 1) * (X ^ 11 + X ^ 4 + 3 * X ^ 6 + X ^ 5 + 3 * X + 2) +
          ((X ^ 6 + X ^ 6) + (X + X) + (1 + 1)) := by noncomm_ring
    rw [this, hX, h7, sub_self, zero_mul, two (X ^ 6), two X, two 1]
    simp

private theorem one_eq_zero_of_trace {R : Type*} [Ring R] (two : ∀ X : R, X + X = 0) {u v : R}
    (h : u + v = 1) (hu : u ^ 2 = 0 ∨ u ^ 3 + u ^ 2 + 1 = 0)
    (hv : v ^ 2 = 0 ∨ v ^ 3 + v ^ 2 + 1 = 0) : (1 : R) = 0 := by
  have neg : ∀ X : R, -X = X := fun X => neg_eq_of_add_eq_zero_left (two X)
  have hv' : v = 1 + u := by
    rw [← h, add_comm u v, add_assoc, two, add_zero]
  subst hv'
  have e2 : (1 + u) ^ 2 = 1 + u ^ 2 := by
    have : (1 + u) ^ 2 = 1 + u ^ 2 + (u + u) := by noncomm_ring
    rw [this, two, add_zero]
  have e3 : (1 + u) ^ 3 = 1 + u + u ^ 2 + u ^ 3 := by
    have : (1 + u) ^ 3 = 1 + u + u ^ 2 + u ^ 3 + ((u + u) + (u ^ 2 + u ^ 2)) := by noncomm_ring
    rw [this, two, two, add_zero, add_zero]
  rw [e2, e3] at hv
  rcases hu with hu | hu <;> rcases hv with hv | hv
  · rwa [hu, add_zero] at hv
  · rw [pow_succ u 2, hu, zero_mul] at hv
    have h1 : u + 1 = 0 := by
      have : 1 + u + 0 + 0 + (1 + 0) + 1 = u + 1 + ((1 : R) + 1) := by abel
      rwa [this, two, add_zero] at hv
    rw [eq_neg_of_add_eq_zero_left h1, neg, one_pow] at hu
    exact hu
  · have h1 : u ^ 2 = 1 := by rw [eq_neg_of_add_eq_zero_right hv, neg]
    rw [pow_succ, h1, one_mul, add_assoc, two, add_zero] at hu
    rw [hu] at h1
    simpa using h1.symm
  · have h1 : u ^ 2 = u := by
      have : 1 + u + u ^ 2 + u ^ 3 + (1 + u ^ 2) + 1 =
          u ^ 3 + u ^ 2 + 1 + ((1 : R) + 1) + (u + u ^ 2) := by abel
      rw [this, hu, two, zero_add, zero_add] at hv
      rw [eq_neg_of_add_eq_zero_right hv, neg]
    rwa [pow_succ, h1, ← sq, h1, two, zero_add] at hu

-- The products of two elements of order 3 acting without fixed points in characteristic 2.
private theorem sq_eq_one_or {R : Type*} [Ring R] (h2 : (1 : R) + 1 = 0) {A B : R}
    (hA : 1 + A + A ^ 2 = 0) (hB : 1 + B + B ^ 2 = 0)
    (hC : (A * B) ^ 4 = 1 ∨ 1 + A * B + (A * B) ^ 2 = 0 ∨
      ∑ i ∈ Finset.range 7, (A * B) ^ i = 0 ∧ (A * B) ^ 7 = 1)
    (hD : (A * B ^ 2) ^ 4 = 1 ∨ 1 + A * B ^ 2 + (A * B ^ 2) ^ 2 = 0 ∨
      ∑ i ∈ Finset.range 7, (A * B ^ 2) ^ i = 0 ∧ (A * B ^ 2) ^ 7 = 1) :
    (A * B) ^ 2 = 1 ∨ (A * B ^ 2) ^ 2 = 1 := by
  have two : ∀ X : R, X + X = 0 := fun X => by
    have := congrArg (X * ·) h2
    simpa [mul_add] using this
  have neg : ∀ X : R, -X = X := fun X => neg_eq_of_add_eq_zero_left (two X)
  have hA3 : A ^ 3 = 1 := by
    have h : A ^ 3 - 1 = (A - 1) * (1 + A + A ^ 2) := by noncomm_ring
    rwa [hA, mul_zero, sub_eq_zero] at h
  have hB3 : B ^ 3 = 1 := by
    have h : B ^ 3 - 1 = (B - 1) * (1 + B + B ^ 2) := by noncomm_ring
    rwa [hB, mul_zero, sub_eq_zero] at h
  -- the inverses of the two products
  set C := A * B with hCdef
  set D := A * B ^ 2 with hDdef
  set C' := B ^ 2 * A ^ 2 with hC'
  set D' := B * A ^ 2 with hD'
  have cc : C * C' = 1 := by
    have : C * C' = A * B ^ 3 * A ^ 2 := by rw [hCdef, hC']; noncomm_ring
    rw [this, hB3, mul_one, ← pow_succ', hA3]
  have cc' : C' * C = 1 := by
    have : C' * C = B ^ 2 * A ^ 3 * B := by rw [hCdef, hC']; noncomm_ring
    rw [this, hA3, mul_one, ← pow_succ, hB3]
  have dd : D * D' = 1 := by
    have : D * D' = A * B ^ 3 * A ^ 2 := by rw [hDdef, hD']; noncomm_ring
    rw [this, hB3, mul_one, ← pow_succ', hA3]
  have dd' : D' * D = 1 := by
    have : D' * D = B * A ^ 3 * B ^ 2 := by rw [hDdef, hD']; noncomm_ring
    rw [this, hA3, mul_one, ← pow_succ', hB3]
  -- the sum of the two traces is 1
  have htr : C + C' + (D + D') = 1 := by
    have : C + C' + (D + D') =
        A * (1 + B + B ^ 2) + (1 + B + B ^ 2) * A ^ 2 - (1 + A + A ^ 2) + 1 := by
      rw [hCdef, hC', hDdef, hD']
      noncomm_ring
    rw [this, hA, hB]
    simp
  have cancel : ∀ X X' : R, X * X' = 1 → X + X' = 0 → X ^ 2 = 1 := fun X X' h h0 => by
    have e : X = X' := by rw [eq_neg_of_add_eq_zero_left h0, neg]
    calc X ^ 2 = X * X := sq X
      _ = X * X' := congrArg (X * ·) e
      _ = 1 := h
  have zero_of : ∀ a b : R, a + b = 1 → a = 1 → b = 0 := fun a b h h1 => by
    simpa [h1] using h
  rcases trace_type two cc' hC with h1 | h1
  · exact Or.inr (cancel D D' dd (zero_of _ _ htr h1))
  · rcases trace_type two dd' hD with h2 | h2
    · exact Or.inl (cancel C C' cc (zero_of _ _ (by rw [add_comm]; exact htr) h2))
    · have h0 := one_eq_zero_of_trace two htr h1 h2
      refine Or.inl ?_
      rw [← mul_one (C ^ 2), h0, mul_zero]

-- A group with elements of orders 2, 3 and 7 has an involution and an element of order 3 whose
-- product has order 7.
private theorem not_noPair {G : Type u} [Group G] (hG : SmallOrders G) {t x y : G} (ht : t ^ 2 = 1)
    (ht1 : t ≠ 1) (hx : x ^ 3 = 1) (hx1 : x ≠ 1) (hy : y ^ 7 = 1) (hy1 : y ≠ 1) : ¬ NoPair G := by
  intro hn
  by_cases hI : ∃ v z : G, v ^ 2 = 1 ∧ v ≠ 1 ∧ z ^ 3 = 1 ∧ (v * z) ^ 3 = 1
  swap
  · refine false_of_all_invert hG ht ht1 hx hx1 hy hy1 fun t z ht ht1 hz => ?_
    rcases hG (t * z) with h | h | h
    · obtain ⟨h3, h2, -⟩ := s4_rel ht hz h
      by_cases hw : z⁻¹ * t * z * t * z⁻¹ = 1
      · have : (t * z) ^ 2 = z * (z⁻¹ * t * z * t * z⁻¹) * z * z := by
          simp [sq, mul_assoc]
        rw [this, hw, mul_one, ← hz, pow_succ, sq]
      · exact absurd ⟨_, z, h2, hw, hz, by simpa [mul_assoc] using h3⟩ hI
    · exact absurd ⟨t, z, ht, ht1, hz, h⟩ hI
    · exact absurd (hn t z ht hz h) ht1
  obtain ⟨v, z, hv, hv1, hz, hvz⟩ := hI
  -- the normal subgroup of all `g` such that `g * z` has order 3 whenever `z` has
  let O₀ : Submonoid G :=
    { carrier := {g | ∀ z : G, z ^ 3 = 1 → z ≠ 1 → (g * z) ^ 3 = 1 ∧ g * z ≠ 1}
      mul_mem' := fun {a b} ha hb z hz hz1 => by
        rw [mul_assoc]
        exact ha _ (hb z hz hz1).1 (hb z hz hz1).2
      one_mem' := fun z hz hz1 => by simpa using ⟨hz, hz1⟩ }
  let O : Subgroup G :=
    { O₀ with
      inv_mem' := fun {g} hg => by
        have h1 : ∀ n, g ^ (n + 1) = 1 → g⁻¹ ∈ O₀ := fun n hn => by
          rw [inv_eq_of_mul_eq_one_right (by rw [← pow_succ', hn])]
          exact O₀.pow_mem hg n
        rcases hG g with h | h | h
        · exact h1 3 h
        · exact h1 2 h
        · exact h1 6 h }
  have hOv : v ∈ O := fun z' hz' hz1 => mul_pow_three_of_noPair hG hn hv hv1 hz hvz hz' hz1
  have hO3 : ∀ g ∈ O, g ^ 3 = 1 → g = 1 := fun g hg h => by
    by_contra h1
    exact (hg g⁻¹ (by rw [inv_pow, h, inv_one]) (by simpa using h1)).2 (mul_inv_cancel g)
  have hOn : O.Normal := ⟨fun g hg k z hz hz1 => by
    have h1 := hg (k⁻¹ * z * k) (by
      have := conj_pow (a := k⁻¹) (b := z) (i := 3)
      rw [hz] at this
      simpa using this) (by simpa [mul_assoc, mul_eq_one_iff_eq_inv] using hz1)
    have h2 : k * g * k⁻¹ * z = k * (g * (k⁻¹ * z * k)) * k⁻¹ := by simp [mul_assoc]
    rw [h2, conj_pow, h1.1]
    refine ⟨by simp, ?_⟩
    simpa using h1.2⟩
  have hOs : ∀ g ∈ O, g ^ 4 = 1 ∨ g ^ 7 = 1 := fun g hg => by
    rcases hG g with h | h | h
    · exact Or.inl h
    · exact Or.inl (by rw [hO3 g hg h, one_pow])
    · exact Or.inr h
  have hcen : ∀ g ∈ O, ∀ h ∈ O, ∀ k ∈ O, Commute ⁅g, h⁆ k := fun g hg h hh k hk =>
    commutator_central O hx (fun g hg => hOn.conj_mem g hg x) (fun g hg => (hg x hx hx1).1) hOs
      hg hh hk
  obtain ⟨w, hwO, hw2, hw1, hwc⟩ : ∃ w ∈ O, w ^ 2 = 1 ∧ w ≠ 1 ∧ ∀ g ∈ O, g * w = w * g := by
    by_cases h : ∀ g ∈ O, g * v = v * g
    · exact ⟨v, hOv, hv, hv1, h⟩
    · push Not at h
      obtain ⟨g, hg, hgv⟩ := h
      have hc := hcen v hOv g hg
      have hcO : ⁅v, g⁆ ∈ O :=
        O.mul_mem (O.mul_mem (O.mul_mem hOv hg) (O.inv_mem hOv)) (O.inv_mem hg)
      refine ⟨⁅v, g⁆, hcO, ?_, ?_, fun k hk => (hc k hk).eq.symm⟩
      · have h1 : v * g = ⁅v, g⁆ * g * v := by simp [commutatorElement_def, mul_assoc]
        have h2 : v ^ 2 * g = ⁅v, g⁆ ^ 2 * g * v ^ 2 := by
          calc v ^ 2 * g = v * (v * g) := by rw [sq, mul_assoc]
            _ = v * ⁅v, g⁆ * g * v := by rw [h1]; simp only [mul_assoc]
            _ = ⁅v, g⁆ * (v * g) * v := by rw [(hc v hOv).eq.symm]; simp only [mul_assoc]
            _ = ⁅v, g⁆ ^ 2 * g * v ^ 2 := by rw [h1]; simp only [sq, mul_assoc]
        rw [hv, one_mul, mul_one] at h2
        exact (mul_eq_right.1 h2.symm)
      · intro h1
        rw [commutatorElement_eq_one_iff_mul_comm] at h1
        exact hgv h1.symm
  -- the involutions of its centre
  let V : Subgroup G :=
    { carrier := {w | w ∈ O ∧ (∀ g ∈ O, g * w = w * g) ∧ w ^ 2 = 1}
      mul_mem' := fun {a b} ha hb => by
        refine ⟨O.mul_mem ha.1 hb.1, fun g hg => ?_, ?_⟩
        · rw [← mul_assoc, ha.2.1 g hg, mul_assoc, hb.2.1 g hg, mul_assoc]
        · rw [(show Commute a b from hb.2.1 a ha.1).mul_pow, ha.2.2, hb.2.2, one_mul]
      one_mem' := ⟨O.one_mem, fun g _ => by simp, one_pow 2⟩
      inv_mem' := fun {a} ha => by
        refine ⟨O.inv_mem ha.1, fun g hg => ?_, by rw [inv_pow, ha.2.2, inv_one]⟩
        exact ((show Commute g a from ha.2.1 g hg).inv_right).eq }
  have hVn : V.Normal := ⟨fun a ha k => by
    refine ⟨hOn.conj_mem _ ha.1 k, fun g hg => ?_, by rw [conj_pow, ha.2.2]; simp⟩
    have h1 := ha.2.1 (k⁻¹ * g * k) (by simpa using hOn.conj_mem g hg k⁻¹)
    have h2 := congrArg (fun u => k * u * k⁻¹) h1
    simpa [mul_assoc] using h2⟩
  have hVb : V ≠ ⊥ := fun h => hw1 ((Subgroup.eq_bot_iff_forall V).1 h w ⟨hwO, hwc, hw2⟩)
  obtain ⟨R, _, ρ, h11, h10, hker, hρ3, hρ7⟩ := exists_ring_action V hVb fun v hv => hv.2.2
  have r3 : ∀ z : G, z ^ 3 = 1 → z ≠ 1 → 1 + ρ z + ρ z ^ 2 = 0 := fun z hz hz1 =>
    hρ3 z hz fun v hv => (hv.1 z hz hz1).1
  have r7 : ∀ z : G, z ^ 7 = 1 → z ≠ 1 → ∑ i ∈ Finset.range 7, ρ z ^ i = 0 := fun z hz hz1 =>
    hρ7 z hz fun v hv hc => (eq_one_of_commute hG (show Commute v z from hc.symm) hz
      (Or.inl hv.2.2)).resolve_right hz1
  -- the kernel of the action
  let K : Subgroup G := ρ.ker
  have hKn : K.Normal := inferInstance
  have hKm : ∀ g, g ∈ K ↔ ρ g = 1 := fun g => MonoidHom.mem_ker
  have hK3 : ∀ z : G, z ^ 3 = 1 → z ≠ 1 → z ∉ K := fun z hz hz1 h => by
    have h1 := r3 z hz hz1
    rw [(hKm z).1 h, one_pow, h11, zero_add] at h1
    exact h10 h1
  have hKO : K ≤ O := fun k hk z hz hz1 => by
    refine ⟨pow_three_of_normalizes hG K hz (hK3 z hz hz1) (fun g hg => hKn.conj_mem g hg z) hk,
      fun h => hK3 z hz hz1 ?_⟩
    rw [← inv_eq_of_mul_eq_one_right h]
    exact K.inv_mem hk
  have lift3 : ∀ g : G, g ^ 3 ∈ K → g ∉ K → g ^ 3 = 1 ∧ g ≠ 1 := fun g h3 h => by
    refine ⟨?_, fun h1 => h (h1 ▸ K.one_mem)⟩
    rcases hG g with h4 | h4 | h4
    · refine (h ?_).elim
      have : g = g ^ 4 * (g ^ 3)⁻¹ := by group
      rw [this, h4, one_mul]
      exact K.inv_mem h3
    · exact h4
    · refine (h ?_).elim
      have : g = g ^ 7 * ((g ^ 3) ^ 2)⁻¹ := by group
      rw [this, h4, one_mul]
      exact K.inv_mem (K.pow_mem h3 2)
  have lift7 : ∀ g : G, g ^ 7 ∈ K → g ∉ K → g ^ 7 = 1 ∧ g ≠ 1 := fun g h7 h => by
    refine ⟨?_, fun h1 => h (h1 ▸ K.one_mem)⟩
    rcases hG g with h4 | h4 | h4
    · refine (h ?_).elim
      have : g = (g ^ 4) ^ 2 * (g ^ 7)⁻¹ := by group
      rw [this, h4, one_pow, one_mul]
      exact K.inv_mem h7
    · refine (h ?_).elim
      have : g = g ^ 7 * ((g ^ 3) ^ 2)⁻¹ := by group
      rw [this, h4, one_pow, inv_one, mul_one]
      exact h7
    · exact h4
  have hQ := quotient_small hG K
  have hρK : ∀ a b : G, (QuotientGroup.mk' K a) = QuotientGroup.mk' K b → ρ a = ρ b := by
    intro a b h
    have h1 := (hKm _).1 (QuotientGroup.eq.1 h)
    have h2 : b = a * (a⁻¹ * b) := by group
    rw [h2, map_mul, h1, mul_one]
  have hQn : NoPair (G ⧸ K) := by
    intro τ ξ hτ hξ hτξ
    by_contra hτ1
    have hp := pair_of_small hQ hτ hξ hτξ
    obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective K τ
    obtain ⟨b, rfl⟩ := QuotientGroup.mk'_surjective K ξ
    -- a Frobenius group of order 21 acts on `V`
    let W : List ℕ := [1, 0, 2, 0, 2, 0, 1, 0, 2]
    let U : ℕ → List ℕ := fun i => (List.replicate i [0, 1]).flatten
    have hU : ∀ i, ρ (ev a b (U i)) = ρ (a * b) ^ i := fun i => by
      rw [← map_pow]
      congr 1
      induction i with
      | zero => simp [U]
      | succ i ih =>
        have : U (i + 1) = [0, 1] ++ U i := by simp [U, List.replicate_succ]
        rw [this, ev_append, ih, pow_succ']
        simp [ev, letter]
    have rel : ∀ i < 7, 1 + ρ (ev a b W) * ρ (a * b) ^ i +
        ρ (ev a b W) * ρ (ev a b W) * ρ (a * b) ^ (3 * i % 7) = 0 := by
      intro i hi
      have hlet : (W ++ U i).all (· < 3) = true := by interval_cases i <;> decide
      have h1 : (ev a b (W ++ U i)) ^ 3 ∈ K := by
        rw [← QuotientGroup.eq_one_iff]
        change QuotientGroup.mk' K _ = 1
        rw [map_pow, map_ev, pow_succ, sq, ← ev_append, ← ev_append]
        refine (ev_congr hp (w := []) ?_).trans (ev_nil _ _)
        interval_cases i <;> decide +kernel
      have h2 : ev a b (W ++ U i) ∉ K := by
        rw [← QuotientGroup.eq_one_iff]
        intro h
        change QuotientGroup.mk' K _ = 1 at h
        rw [map_ev] at h
        have h3 := tr_eq_zero hp hτ1 hlet h
        revert h3
        interval_cases i <;> decide +kernel
      obtain ⟨h3, h4⟩ := lift3 _ h1 h2
      have h5 := r3 _ h3 h4
      have h6 : ρ (ev a b (W ++ U i)) ^ 2 =
          ρ (ev a b W) * ρ (ev a b W) * ρ (a * b) ^ (3 * i % 7) := by
        rw [← hU, ← map_mul, ← map_mul, ← map_pow, sq, ← ev_append, ← ev_append, ← ev_append]
        refine hρK _ _ ?_
        rw [map_ev, map_ev]
        refine ev_congr hp ?_
        interval_cases i <;> decide +kernel
      rw [h6, ev_append, map_mul, hU] at h5
      exact h5
    have hy7 : ∑ i ∈ Finset.range 7, ρ (a * b) ^ i = 0 := by
      have h1 : (a * b) ^ 7 ∈ K := by
        rw [← QuotientGroup.eq_one_iff]
        exact hτξ
      have h2 : a * b ∉ K := by
        rw [← QuotientGroup.eq_one_iff]
        intro h
        have h3 : (QuotientGroup.mk' K a) = (QuotientGroup.mk' K b)⁻¹ := eq_inv_of_mul_eq_one_left h
        refine hτ1 ?_
        have h4 : (QuotientGroup.mk' K a) ^ 3 = 1 := by rw [h3, inv_pow, hξ, inv_one]
        rwa [pow_succ, hτ, one_mul] at h4
      obtain ⟨h3, h4⟩ := lift7 _ h1 h2
      exact r7 _ h3 h4
    generalize ρ (ev a b W) = w at rel
    generalize ρ (a * b) = u at rel hy7
    have e0 := rel 0 (by norm_num)
    have e1 := rel 1 (by norm_num)
    have e2 := rel 2 (by norm_num)
    have e3 := rel 3 (by norm_num)
    have e4 := rel 4 (by norm_num)
    have e5 := rel 5 (by norm_num)
    have e6 := rel 6 (by norm_num)
    norm_num at e0 e1 e2 e3 e4 e5 e6
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one] at hy7
    have h1 : (1 : R) = (1 + w + w * w) + (1 + w * u + w * w * u ^ 3) +
        (1 + w * u ^ 2 + w * w * u ^ 6) + (1 + w * u ^ 3 + w * w * u ^ 2) +
        (1 + w * u ^ 4 + w * w * u ^ 5) + (1 + w * u ^ 5 + w * w * u) +
        (1 + w * u ^ 6 + w * w * u ^ 4) - w * (1 + u + u ^ 2 + u ^ 3 + u ^ 4 + u ^ 5 + u ^ 6) -
        w * w * (1 + u + u ^ 2 + u ^ 3 + u ^ 4 + u ^ 5 + u ^ 6) -
        ((1 + 1) + (1 + 1) + (1 + 1)) := by noncomm_ring
    rw [e0, e1, e2, e3, e4, e5, e6, hy7, h11] at h1
    exact h10 (by simpa using h1)
  -- elements acting as involutions, or trivially, lie in `O`
  have dmem : ∀ d z : G, d ^ 2 ∈ K → z ^ 3 = 1 → z ≠ 1 → (d * z) ^ 3 = 1 → d ∈ O := by
    intro d z hd hz hz1 hdz
    by_cases hdK : d ∈ K
    · exact hKO hdK
    intro z' hz' hz1'
    have h1 : (QuotientGroup.mk' K d) ^ 2 = 1 := (QuotientGroup.eq_one_iff (d ^ 2)).2 hd
    have h2 : QuotientGroup.mk' K d ≠ 1 := fun h => hdK ((QuotientGroup.eq_one_iff d).1 h)
    have h3 : (QuotientGroup.mk' K z') ≠ 1 := fun h =>
      hK3 z' hz' hz1' ((QuotientGroup.eq_one_iff z').1 h)
    obtain ⟨h4, h5⟩ := mul_pow_three_of_noPair hQ hQn h1 h2
      (z := QuotientGroup.mk' K z) (z' := QuotientGroup.mk' K z') (by rw [← map_pow, hz, map_one])
      (by rw [← map_mul, ← map_pow, hdz, map_one]) (by rw [← map_pow, hz', map_one]) h3
    rw [← map_mul] at h4 h5
    exact lift3 _ ((QuotientGroup.eq_one_iff ((d * z') ^ 3)).1 h4)
      fun h => h5 ((QuotientGroup.eq_one_iff (d * z')).2 h)
  have ptype : ∀ g : G, ρ g ^ 4 = 1 ∨ 1 + ρ g + ρ g ^ 2 = 0 ∨
      ∑ i ∈ Finset.range 7, ρ g ^ i = 0 ∧ ρ g ^ 7 = 1 := by
    intro g
    by_cases h1 : g = 1
    · exact Or.inl (by rw [h1, map_one, one_pow])
    rcases hG g with h | h | h
    · exact Or.inl (by rw [← map_pow, h, map_one])
    · exact Or.inr (Or.inl (r3 g h h1))
    · exact Or.inr (Or.inr ⟨r7 g h h1, by rw [← map_pow, h, map_one]⟩)
  have prod : ∀ a b : G, a ^ 3 = 1 → a ≠ 1 → b ^ 3 = 1 → b ≠ 1 → a * b ∈ O ∨ a * b ^ 2 ∈ O := by
    intro a b ha ha1 hb hb1
    have hbi : b ^ 2 = b⁻¹ := by rw [eq_inv_iff_mul_eq_one, ← pow_succ, hb]
    have h1 := ptype (a * b)
    have h2 := ptype (a * b ^ 2)
    simp only [map_mul, map_pow] at h1 h2
    rcases sq_eq_one_or h11 (r3 a ha ha1) (r3 b hb hb1) h1 h2 with h | h
    · refine Or.inl (dmem _ (b ^ 2) ((hKm _).2 (by rw [map_pow, map_mul, h])) ?_ ?_ ?_)
      · rw [hbi, inv_pow, hb, inv_one]
      · rw [hbi]
        simpa using hb1
      · rw [hbi, mul_inv_cancel_right, ha]
    · refine Or.inr (dmem _ b ((hKm _).2 (by rw [map_pow, map_mul, map_pow, h])) hb hb1 ?_)
      rw [hbi, inv_mul_cancel_right, ha]
  -- so an element of order 7 commutes with `x` modulo `O`
  have hc : Commute (QuotientGroup.mk' O x) (QuotientGroup.mk' O y) := by
    have hb : (y * x * y⁻¹) ^ 3 = 1 := by rw [conj_pow, hx]; simp
    have hb1 : y * x * y⁻¹ ≠ 1 := by simpa using hx1
    have hx3 : (QuotientGroup.mk' O x) ^ 3 = 1 := by rw [← map_pow, hx, map_one]
    have hy7 : (QuotientGroup.mk' O y) ^ 7 = 1 := by rw [← map_pow, hy, map_one]
    rcases prod x _ hx hx1 hb hb1 with h | h
    · have h1 : QuotientGroup.mk' O (x * (y * x * y⁻¹)) = 1 := (QuotientGroup.eq_one_iff _).2 h
      simp only [map_mul, map_inv] at h1
      generalize QuotientGroup.mk' O x = ξ at *
      generalize QuotientGroup.mk' O y = η at *
      have h2 : η * ξ * η⁻¹ = ξ⁻¹ := eq_inv_of_mul_eq_one_right h1
      have h3 : Commute (η ^ 2) ξ := by
        rw [commute_iff_eq]
        have h4 := congrArg (·⁻¹) h2
        simp only [mul_inv_rev, inv_inv, ← mul_assoc] at h4
        rw [sq, mul_assoc, mul_inv_eq_iff_eq_mul.1 h2, ← mul_assoc, mul_inv_eq_iff_eq_mul.1 h4,
          mul_assoc]
      have h4 := h3.pow_left 4
      rw [← pow_mul, show 2 * 4 = 7 + 1 by norm_num, pow_succ, hy7, one_mul] at h4
      exact h4.symm
    · have h1 : QuotientGroup.mk' O (x * (y * x * y⁻¹) ^ 2) = 1 := (QuotientGroup.eq_one_iff _).2 h
      have hbi : (y * x * y⁻¹) ^ 2 = (y * x * y⁻¹)⁻¹ := by
        rw [eq_inv_iff_mul_eq_one, ← pow_succ, hb]
      rw [hbi] at h1
      simp only [map_mul, map_inv] at h1
      rw [mul_inv_eq_one] at h1
      rw [commute_iff_eq]
      exact (eq_mul_inv_iff_mul_eq.1 h1)
  rcases eq_one_of_commute (quotient_small hG O) hc (by rw [← map_pow, hy, map_one])
    (Or.inr (by rw [← map_pow, hx, map_one])) with h | h
  · exact hx1 (hO3 x ((QuotientGroup.eq_one_iff x).1 h) hx)
  · have hyO := (QuotientGroup.eq_one_iff y).1 h
    rcases eq_one_of_commute hG (show Commute w y from (hwc y hyO).symm) hy (Or.inl hw2) with h | h
    · exact hw1 h
    · exact hy1 h

end Existence

section Generation

variable {G : Type*} [Group G]

private theorem ev_mem (t x : G) (w : List ℕ) : ev t x w ∈ Subgroup.closure {t, x} := by
  have ht : t ∈ Subgroup.closure {t, x} := Subgroup.subset_closure (by simp)
  have hx : x ∈ Subgroup.closure {t, x} := Subgroup.subset_closure (by simp)
  refine Subgroup.list_prod_mem _ fun g hg => ?_
  obtain ⟨l, -, rfl⟩ := List.mem_map.1 hg
  match l with
  | 0 => exact ht
  | 1 => exact hx
  | 2 => exact Subgroup.inv_mem _ hx
  | l + 3 => exact Subgroup.one_mem _

private theorem exists_word {t x : G} (h : Pair t x) {g : G} (hg : g ∈ Subgroup.closure {t, x}) :
    ∃ i < 168, g = ev t x (wd 20 i) := by
  have key : ∃ w : List ℕ, w.all (· < 3) = true ∧ g = ev t x w := by
    induction hg using Subgroup.closure_induction with
    | mem y hy =>
      rcases hy with rfl | rfl
      · exact ⟨[0], by decide, by simp [ev, letter]⟩
      · exact ⟨[1], by decide, by simp [ev, letter]⟩
    | one => exact ⟨[], by decide, rfl⟩
    | mul a b _ _ ha hb =>
      obtain ⟨v, hv, rfl⟩ := ha
      obtain ⟨w, hw, rfl⟩ := hb
      exact ⟨v ++ w, by rw [List.all_append, hv, hw]; rfl, (ev_append _ _ _ _).symm⟩
    | inv a _ ha =>
      obtain ⟨v, hv, rfl⟩ := ha
      exact ⟨iw v, iw_lt hv, (ev_iw h.two v hv).symm⟩
  obtain ⟨w, hw, rfl⟩ := key
  exact ⟨_, ev_eq h w hw⟩

private theorem wp_eq (t x : G) : wp t x = ev t x [2, 0, 1, 0, 2, 0, 1] := by
  simp [wp, ev, letter, mul_assoc]

private theorem wq_eq (t x : G) : wq t x = ev t x [1, 0, 2, 0, 1, 0, 2] := by
  simp [wq, ev, letter, mul_assoc]

private theorem wy_eq (t x : G) : wy t x = ev t x [2, 0, 2, 0, 2, 0, 1, 0, 2] := by
  simp [wy, ev, letter, mul_assoc]

private theorem wz_eq (t x : G) : wz t x = ev t x [2, 0, 2, 0, 2, 0, 1, 0, 1] := by
  simp [wz, ev, letter, mul_assoc]

private theorem t_eq (t x : G) : t = ev t x [0] := by
  simp [ev, letter]

private theorem x_eq (t x : G) : x = ev t x [1] := by
  simp [ev, letter]

private theorem tr_of_commute {t x : G} (h : Pair t x) (ht : t ≠ 1) {v w : List ℕ}
    (hv : v.all (· < 3) = true) (hw : w.all (· < 3) = true)
    (hvw : Commute (ev t x v) (ev t x w)) : tr (v ++ w ++ iw v ++ iw w) 0 = 0 := by
  refine tr_eq_zero h ht (by simp only [List.all_append, hv, hw, iw_lt hv, iw_lt hw]; rfl) ?_
  rw [ev_append, ev_append, ev_append, ev_iw h.two _ hv, ev_iw h.two _ hw, hvw.eq]
  simp

private theorem table_four : ((List.range 168).all fun i =>
    !(tr (wd 20 i ++ [0] ++ iw (wd 20 i) ++ iw [0]) 0 == 0) ||
    !(tr (wd 20 i ++ [2, 0, 1, 0, 2, 0, 1] ++ iw (wd 20 i) ++ iw [2, 0, 1, 0, 2, 0, 1]) 0 == 0) ||
    [[], [0], [2, 0, 1, 0, 2, 0, 1], [0, 2, 0, 1, 0, 2, 0, 1]].any fun v => tr v 0 == i) =
      true := by
  decide +kernel

private theorem table_eight : ((List.range 168).all fun i =>
    !(tr (wd 20 i ++ [0] ++ iw (wd 20 i) ++ iw [0]) 0 == 0) ||
    !(tr (wd 20 i ++ wd 20 i) 0 == 0) ||
    [[], [0], [2, 0, 1, 0, 2, 0, 1], [0, 2, 0, 1, 0, 2, 0, 1], [1, 0, 2, 0, 1, 0, 2],
      [0, 1, 0, 2, 0, 1, 0, 2]].any fun v => tr v 0 == i) = true := by
  decide +kernel

-- The elements of `⟨t, x⟩` commuting with `t` and `wp t x`.
private theorem mem_four {t x g : G} (h : Pair t x) (ht : t ≠ 1)
    (hg : g ∈ Subgroup.closure {t, x}) (h1 : Commute g t) (h2 : Commute g (wp t x)) :
    g = 1 ∨ g = t ∨ g = wp t x ∨ g = t * wp t x := by
  obtain ⟨i, hi, rfl⟩ := exists_word h hg
  replace h1 : Commute (ev t x (wd 20 i)) (ev t x [0]) := by rwa [← t_eq]
  rw [wp_eq] at h2 ⊢
  have e1 := tr_of_commute h ht (wd_lt hi).1 (by decide) h1
  have e2 := tr_of_commute h ht (wd_lt hi).1 (by decide) h2
  have e3 := List.all_eq_true.1 table_four i (List.mem_range.2 hi)
  simp only [e1, e2, beq_self_eq_true, Bool.not_true, Bool.false_or, List.any_eq_true,
    beq_iff_eq] at e3
  obtain ⟨v, hv, e3⟩ := e3
  have key : v.all (· < 3) = true → ev t x (wd 20 i) = ev t x v := fun hv3 =>
    ev_congr h (by simp only [(wd_lt hi).1, hv3, (wd_lt hi).2, e3, beq_self_eq_true, Bool.and_self])
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl
  · exact Or.inl (key (by decide))
  · exact Or.inr (Or.inl ((key (by decide)).trans (t_eq t x).symm))
  · exact Or.inr (Or.inr (Or.inl (key (by decide))))
  · exact Or.inr (Or.inr (Or.inr ((key (by decide)).trans (by simp [ev, letter]))))

-- The elements of `⟨t, x⟩` of order at most 2 commuting with `t`.
private theorem mem_eight {t x g : G} (h : Pair t x) (ht : t ≠ 1)
    (hg : g ∈ Subgroup.closure {t, x}) (h1 : Commute g t) (h2 : g ^ 2 = 1) :
    g = 1 ∨ g = t ∨ g = wp t x ∨ g = t * wp t x ∨ g = wq t x ∨ g = t * wq t x := by
  obtain ⟨i, hi, rfl⟩ := exists_word h hg
  replace h1 : Commute (ev t x (wd 20 i)) (ev t x [0]) := by rwa [← t_eq]
  rw [wp_eq, wq_eq]
  have e1 := tr_of_commute h ht (wd_lt hi).1 (by decide) h1
  have e2 := tr_eq_zero h ht (w := wd 20 i ++ wd 20 i)
    (by simp only [List.all_append, (wd_lt hi).1]; rfl) (by rw [ev_append, ← sq, h2])
  have e3 := List.all_eq_true.1 table_eight i (List.mem_range.2 hi)
  simp only [e1, e2, beq_self_eq_true, Bool.not_true, Bool.false_or, List.any_eq_true,
    beq_iff_eq] at e3
  obtain ⟨v, hv, e3⟩ := e3
  have key : v.all (· < 3) = true → ev t x (wd 20 i) = ev t x v := fun hv3 =>
    ev_congr h (by simp only [(wd_lt hi).1, hv3, (wd_lt hi).2, e3, beq_self_eq_true, Bool.and_self])
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl (key (by decide))
  · exact Or.inr (Or.inl ((key (by decide)).trans (t_eq t x).symm))
  · exact Or.inr (Or.inr (Or.inl (key (by decide))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ((key (by decide)).trans (by simp [ev, letter])))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (key (by decide))))))
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((key (by decide)).trans ?_)))))
    simp [ev, letter]

-- An element commuting with an involution has order dividing 4.
private theorem pow_four_of_commute (hG : SmallOrders G) {t g : G} (ht : t ^ 2 = 1) (ht1 : t ≠ 1)
    (h : Commute g t) : g ^ 4 = 1 := by
  have t4 : t ^ 4 = 1 := by rw [show 4 = 2 * 2 by norm_num, pow_mul, ht, one_pow]
  have t3 : t ^ 3 = t := by rw [pow_succ, ht, one_mul]
  have t7 : t ^ 7 = t := by
    rw [show 7 = 2 * 3 + 1 by norm_num, pow_succ, pow_mul, ht, one_pow, one_mul]
  rcases hG g with h1 | h1 | h1
  · exact h1
  · have g4 : g ^ 4 = g := by rw [pow_succ, h1, one_mul]
    have g7 : g ^ 7 = g := by
      rw [show 7 = 3 * 2 + 1 by norm_num, pow_succ, pow_mul, h1, one_pow, one_mul]
    rw [g4]
    rcases hG (g * t) with h2 | h2 | h2
    · rwa [h.mul_pow, g4, t4, mul_one] at h2
    · rw [h.mul_pow, h1, t3, one_mul] at h2
      exact absurd h2 ht1
    · rw [h.mul_pow, g7, t7] at h2
      have h3 : g = t := by
        rw [eq_inv_of_mul_eq_one_left h2]
        exact inv_eq_of_mul_eq_one_right (by rw [← sq, ht])
      rw [h3, t3] at h1
      exact absurd h1 ht1
  · rcases eq_one_of_commute hG h.symm h1 (Or.inl ht) with h2 | h2
    · exact absurd h2 ht1
    · rw [h2, one_pow]

-- Relations between the words above, read off the table.
private theorem word_relations {t x : G} (h : Pair t x) :
    wq t x * wp t x * wq t x = t * wp t x ∧ Commute (wp t x) t ∧ Commute (wq t x) t ∧
      (wy t x)⁻¹ * t * wy t x = t * wp t x ∧ (wy t x)⁻¹ * wp t x * wy t x = t ∧
      (wz t x)⁻¹ * t * wz t x = t * wq t x ∧ (wz t x)⁻¹ * wq t x * wz t x = t ∧
      wy t x ^ 3 = 1 ∧ wz t x ^ 3 = 1 := by
  have h2 := h.two
  have e0 : t = ev t x [0] := t_eq t x
  have key : ∀ v w : List ℕ, (v.all (· < 3) && w.all (· < 3) && tr v 0 == tr w 0) = true →
      ev t x v = ev t x w := fun v w => ev_congr h
  rw [wp_eq, wq_eq, wy_eq, wz_eq, ← ev_iw h2 _ (by decide), ← ev_iw h2 _ (by decide)]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := key ([1, 0, 2, 0, 1, 0, 2] ++ [2, 0, 1, 0, 2, 0, 1] ++ [1, 0, 2, 0, 1, 0, 2])
      ([0] ++ [2, 0, 1, 0, 2, 0, 1]) (by decide +kernel)
    simpa only [ev_append, ← e0] using this
  · have := key ([2, 0, 1, 0, 2, 0, 1] ++ [0]) ([0] ++ [2, 0, 1, 0, 2, 0, 1]) (by decide +kernel)
    simpa only [ev_append, ← e0, commute_iff_eq] using this
  · have := key ([1, 0, 2, 0, 1, 0, 2] ++ [0]) ([0] ++ [1, 0, 2, 0, 1, 0, 2]) (by decide +kernel)
    simpa only [ev_append, ← e0, commute_iff_eq] using this
  · have := key (iw [2, 0, 2, 0, 2, 0, 1, 0, 2] ++ [0] ++ [2, 0, 2, 0, 2, 0, 1, 0, 2])
      ([0] ++ [2, 0, 1, 0, 2, 0, 1]) (by decide +kernel)
    simpa only [ev_append, ← e0] using this
  · have := key (iw [2, 0, 2, 0, 2, 0, 1, 0, 2] ++ [2, 0, 1, 0, 2, 0, 1] ++
      [2, 0, 2, 0, 2, 0, 1, 0, 2]) [0] (by decide +kernel)
    simpa only [ev_append, ← e0] using this
  · have := key (iw [2, 0, 2, 0, 2, 0, 1, 0, 1] ++ [0] ++ [2, 0, 2, 0, 2, 0, 1, 0, 1])
      ([0] ++ [1, 0, 2, 0, 1, 0, 2]) (by decide +kernel)
    simpa only [ev_append, ← e0] using this
  · have := key (iw [2, 0, 2, 0, 2, 0, 1, 0, 1] ++ [1, 0, 2, 0, 1, 0, 2] ++
      [2, 0, 2, 0, 2, 0, 1, 0, 1]) [0] (by decide +kernel)
    simpa only [ev_append, ← e0] using this
  · have := key ([2, 0, 2, 0, 2, 0, 1, 0, 2] ++ [2, 0, 2, 0, 2, 0, 1, 0, 2] ++
      [2, 0, 2, 0, 2, 0, 1, 0, 2]) [] (by decide +kernel)
    simpa only [ev_append, ev_nil, ← sq, ← pow_succ] using this
  · have := key ([2, 0, 2, 0, 2, 0, 1, 0, 1] ++ [2, 0, 2, 0, 2, 0, 1, 0, 1] ++
      [2, 0, 2, 0, 2, 0, 1, 0, 1]) [] (by decide +kernel)
    simpa only [ev_append, ev_nil, ← sq, ← pow_succ] using this

private theorem distinct_words {t x : G} (h : Pair t x) (ht : t ≠ 1) :
    wp t x ≠ 1 ∧ wp t x ≠ t ∧ wq t x ≠ 1 ∧ wq t x ≠ t ∧ wp t x ≠ wq t x ∧
      wp t x ≠ t * wq t x := by
  have key : ∀ v w : List ℕ, v.all (· < 3) = true → w.all (· < 3) = true →
      (tr (v ++ iw w) 0 == 0) = false → ev t x v ≠ ev t x w := fun v w hv hw h0 h1 => by
    have h2 := tr_eq_zero h ht (w := v ++ iw w)
      (by simp only [List.all_append, hv, iw_lt hw]; rfl)
      (by rw [ev_append, ev_iw h.two _ hw, h1, mul_inv_cancel])
    rw [h2] at h0
    simp at h0
  have e0 : t = ev t x [0] := t_eq t x
  rw [wp_eq, wq_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact key _ [] (by decide) (by decide) (by decide +kernel)
  · have := key [2, 0, 1, 0, 2, 0, 1] [0] (by decide) (by decide) (by decide +kernel)
    rwa [← e0] at this
  · exact key _ [] (by decide) (by decide) (by decide +kernel)
  · have := key [1, 0, 2, 0, 1, 0, 2] [0] (by decide) (by decide) (by decide +kernel)
    rwa [← e0] at this
  · exact key _ _ (by decide) (by decide) (by decide +kernel)
  · have := key [2, 0, 1, 0, 2, 0, 1] ([0] ++ [1, 0, 2, 0, 1, 0, 2]) (by decide) (by decide)
      (by decide +kernel)
    rwa [ev_append, ← e0] at this

private theorem commute_conj {g a b y : G} (h : Commute g a) (hy : y⁻¹ * b * y = a) :
    Commute (y * g * y⁻¹) b := by
  have hb : b = y * a * y⁻¹ := by rw [← hy]; simp [mul_assoc]
  rw [hb]
  exact (Commute.conj_iff y).2 h

private theorem cent_of_commute (hG : SmallOrders G) {t x u : G} (h : Pair t x) (ht : t ≠ 1)
    (h1 : Commute u t) (h2 : Commute u (wp t x)) (h3 : Commute u (wq t x)) : Cent t x u := by
  obtain ⟨-, -, -, hy1, hy2, hz1, hz2, hy3, hz3⟩ := word_relations h
  obtain ⟨-, hpt, -, hqt, -⟩ := distinct_words h ht
  have key : ∀ y p : G, y ^ 3 = 1 → p ≠ t → y⁻¹ * t * y = t * p → y⁻¹ * p * y = t →
      Commute u p → (u * y) ^ 3 = 1 := by
    intro y p hy hp ha hb hu
    have mem : ∀ g, g ∈ Subgroup.centralizer {t, p} ↔ Commute g t ∧ Commute g p := fun g => by
      rw [Subgroup.mem_centralizer_iff]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq]
      exact ⟨fun h => ⟨h.1.symm, h.2.symm⟩, fun h => ⟨h.1.eq.symm, h.2.eq.symm⟩⟩
    refine pow_three_of_normalizes hG (Subgroup.centralizer {t, p}) hy (fun hK => hp ?_)
      (fun g hg => ?_) ((mem u).2 ⟨h1, hu⟩)
    · rw [← hb, mul_assoc, ((mem y).1 hK).2.eq.symm, inv_mul_cancel_left]
    · obtain ⟨g1, g2⟩ := (mem g).1 hg
      exact (mem _).2 ⟨commute_conj (g1.mul_right g2) ha, commute_conj g1 hb⟩
  exact ⟨h1, h2, h3, key _ _ hy3 hpt hy1 hy2 h2, key _ _ hz3 hqt hz1 hz2 h3⟩

-- An element commuting with `t` and `wp t x` lies in `⟨t, x⟩`.
private theorem mem_of_commute_four (hG : SmallOrders G) {t x : G} (h : Pair t x) (ht : t ≠ 1)
    {g : G} (h1 : Commute g t) (h2 : Commute g (wp t x)) : g ∈ Subgroup.closure {t, x} := by
  by_contra hg
  have p2 := wp_mul_wp (x := x) h.two
  have q2 := wq_mul_wq (x := x) h.two
  have t2 : t * t = 1 := mul_self_of_sq h.two
  obtain ⟨hqp, hpt, hqt, -⟩ := word_relations h
  have pH : wp t x ∈ Subgroup.closure {t, x} := by rw [wp_eq]; exact ev_mem _ _ _
  have qH : wq t x ∈ Subgroup.closure {t, x} := by rw [wq_eq]; exact ev_mem _ _ _
  have tH : t ∈ Subgroup.closure {t, x} := Subgroup.subset_closure (by simp)
  have xH : x ∈ Subgroup.closure {t, x} := Subgroup.subset_closure (by simp)
  have four := fun e he h1 h2 => mem_four (g := e) h ht he h1 h2
  have cent := fun u h1 h2 h3 => cent_of_commute (u := u) hG h ht h1 h2 h3
  have two := fun u => mem_of_centralizes_two (u := u) hG (Subgroup.closure {t, x}) h tH xH
  have fours := fun u => mem_of_centralizes_four (u := u) hG (Subgroup.closure {t, x}) h tH xH
  generalize wp t x = p at *
  generalize wq t x = q at *
  generalize Subgroup.closure {t, x} = H at *
  have qi : q⁻¹ = q := inv_eq_of_mul_eq_one_right q2
  have qq : ∀ a : G, q * (q * a) = a := fun a => by rw [← mul_assoc, q2, one_mul]
  have tt : ∀ a : G, t * (t * a) = a := fun a => by rw [← mul_assoc, t2, one_mul]
  -- the elements of `H` centralizing the four-group
  have cen : ∀ e ∈ H, Commute e t → Commute e p → ∀ k, Commute k t → Commute k p →
      Commute k e := by
    intro e he e1 e2 k k1 k2
    rcases four e he e1 e2 with rfl | rfl | rfl | rfl
    · exact Commute.one_right k
    · exact k1
    · exact k2
    · exact k1.mul_right k2
  have sqe : ∀ e ∈ H, Commute e t → Commute e p → e * e = 1 := by
    intro e he e1 e2
    rcases four e he e1 e2 with rfl | rfl | rfl | rfl
    · exact one_mul 1
    · exact t2
    · exact p2
    · rw [mul_assoc, ← mul_assoc p, hpt.eq, mul_assoc t p p, p2, mul_one, t2]
  -- conjugation by `q`
  have φK : ∀ k, Commute k t → Commute k p → Commute (q * k * q) t ∧ Commute (q * k * q) p := by
    intro k k1 k2
    have e1 := commute_conj (y := q) (b := t) k1 (by rw [qi, hqt.eq, mul_assoc, q2, mul_one])
    have e2 := commute_conj (y := q) (b := p) (k1.mul_right k2) (by rw [qi, hqp])
    rw [qi] at e1 e2
    exact ⟨e1, e2⟩
  have φH : ∀ k, q * k * q ∈ H → k ∈ H := fun k hk => by
    have := H.mul_mem (H.mul_mem qH hk) qH
    simpa [mul_assoc, qq, q2] using this
  have φH' : ∀ k, k ∈ H → q * k * q ∈ H := fun k hk => H.mul_mem (H.mul_mem qH hk) qH
  obtain ⟨g, h1, h2, hg, hgg⟩ : ∃ g, Commute g t ∧ Commute g p ∧ g ∉ H ∧ g * g ∈ H := by
    by_cases hgg : g * g ∈ H
    · exact ⟨g, h1, h2, hg, hgg⟩
    · refine ⟨g * g, h1.mul_left h1, h2.mul_left h2, hgg, ?_⟩
      have h4 := pow_four_of_commute hG h.two ht h1
      have : g * g * (g * g) = g ^ 4 := by simp [pow_succ, mul_assoc]
      rw [this, h4]
      exact H.one_mem
  obtain ⟨u, u1, u2, uH, uuH, e, eH, e1, e2, hu⟩ : ∃ u, Commute u t ∧ Commute u p ∧ u ∉ H ∧
      u * u ∈ H ∧ ∃ e ∈ H, Commute e t ∧ Commute e p ∧ q * u * q = u * e := by
    obtain ⟨g1, g2⟩ := φK g h1 h2
    have ga : (q * g * q) * (q * g * q) ∈ H := by
      have := φH' _ hgg
      simpa [mul_assoc, qq] using this
    have φw : q * (g * (q * g * q)) * q = q * g * q * g := by simp [mul_assoc, q2]
    generalize hg' : q * g * q = g' at *
    by_cases ha : g⁻¹ * g' ∈ H
    · exact ⟨g, h1, h2, hg, hgg, _, ha, h1.inv_left.mul_left g1, h2.inv_left.mul_left g2,
        by rw [hg', mul_inv_cancel_left]⟩
    have w1 : Commute (g * g') t := h1.mul_left g1
    have w2 : Commute (g * g') p := h2.mul_left g2
    have z1 : Commute (g' * g) t := g1.mul_left h1
    have z2 : Commute (g' * g) p := g2.mul_left h2
    have hw : g * g' ∉ H := fun hw => ha (by
      have : g⁻¹ * g' = (g * g)⁻¹ * (g * g') := by simp [mul_assoc]
      rw [this]
      exact H.mul_mem (H.inv_mem hgg) hw)
    have hc : g * g' * (g' * g) = g * g * (g' * g') := by
      have := cen _ ga (g1.mul_left g1) (g2.mul_left g2) g h1 h2
      calc g * g' * (g' * g) = g * (g' * g' * g) := by simp only [mul_assoc]
        _ = g * g * (g' * g') := by rw [← this.eq]; simp only [mul_assoc]
    have cH : g * g' * (g' * g) ∈ H := by rw [hc]; exact H.mul_mem hgg ga
    by_cases hww : g * g' * (g * g') ∈ H
    · refine ⟨g * g', w1, w2, hw, hww, (g * g')⁻¹ * (g' * g), ?_, w1.inv_left.mul_left z1,
        w2.inv_left.mul_left z2, by rw [φw, mul_inv_cancel_left]⟩
      have : (g * g')⁻¹ * (g' * g) = (g * g' * (g * g'))⁻¹ * (g * g' * (g' * g)) := by
        simp [mul_assoc]
      rw [this]
      exact H.mul_mem (H.inv_mem hww) cH
    · have w4 : g * g' * (g * g') * (g * g' * (g * g')) = 1 := by
        rw [← pow_four_of_commute hG h.two ht w1]
        simp only [pow_succ, pow_zero, one_mul, mul_assoc]
      refine ⟨g * g' * (g * g'), w1.mul_left w1, w2.mul_left w2, hww, w4 ▸ H.one_mem, 1, H.one_mem,
        Commute.one_left _, Commute.one_left _, ?_⟩
      have c1 := w1.mul_left z1
      have c2 := w2.mul_left z2
      have c3 := cen _ cH c1 c2 _ w1 w2
      have c4 := sqe _ cH c1 c2
      have e1 : q * (g * g' * (g * g')) * q = g' * g * (g' * g) := by
        have : q * (g * g' * (g * g')) * q = q * (g * g') * q * (q * (g * g') * q) := by
          simp only [mul_assoc, qq]
        rw [this, φw]
      rw [e1, mul_one, ← inv_eq_of_mul_eq_one_right w4]
      generalize g * g' = a at *
      generalize g' * g = b at *
      have e2 : b = a⁻¹ * (a * b) := by simp
      have e3 : b * b = a⁻¹ * (a * b * a⁻¹) * (a * b) := by
        nth_rw 1 [e2]
        nth_rw 2 [e2]
        simp only [mul_assoc]
      rw [e3, (c3.inv_left.eq).symm, mul_assoc, mul_assoc, c4, mul_one, mul_inv_rev]
  -- correct `u` so that it commutes with `q`
  obtain ⟨u, u1, u2, u3, uH, uuH⟩ : ∃ u, Commute u t ∧ Commute u p ∧ Commute u q ∧ u ∉ H ∧
      u * u ∈ H := by
    have fin : ∀ v, q * v * q = v → Commute v q := fun v hv => by
      have := congrArg (· * q) hv
      rw [commute_iff_eq]
      simpa [mul_assoc, q2] using this.symm
    have hee : e * (q * e * q) = 1 := by
      have h5 : q * (q * u * q) * q = u * e * (q * e * q) := by
        have : q * (u * e) * q = q * u * q * (q * e * q) := by simp only [mul_assoc, qq]
        rw [hu, this, hu]
      have h6 : q * (q * u * q) * q = u := by simp only [mul_assoc, qq, q2, mul_one]
      rw [h6, mul_assoc] at h5
      exact (mul_eq_left.1 h5.symm)
    have pt : p * (t * p) = t := by rw [← mul_assoc, hpt.eq, mul_assoc, p2, mul_one]
    rcases four e eH e1 e2 with rfl | rfl | rfl | rfl
    · exact ⟨u, u1, u2, fin u (by rw [hu, mul_one]), uH, uuH⟩
    · refine ⟨u * p, u1.mul_left hpt, u2.mul_left (Commute.refl p), fin _ ?_, fun hup => uH ?_, ?_⟩
      · have : q * (u * p) * q = q * u * q * (q * p * q) := by simp only [mul_assoc, qq]
        rw [this, hu, hqp, mul_assoc, tt]
      · simpa [mul_assoc, p2] using H.mul_mem hup pH
      · have : u * p * (u * p) = u * u * (p * p) := by
          rw [mul_assoc u p, ← mul_assoc p u, u2.eq.symm]
          simp only [mul_assoc]
        rw [this, p2, mul_one]
        exact uuH
    · rw [hqp, pt] at hee
      exact absurd hee ht
    · have : q * (t * p) * q = p := by
        rw [← mul_assoc, hqt.eq, mul_assoc t q p, mul_assoc t, hqp, tt]
      rw [this, mul_assoc, p2, mul_one] at hee
      exact absurd hee ht
  have hut : Commute (u * t) t ∧ Commute (u * t) p ∧ Commute (u * t) q :=
    ⟨u1.mul_left (Commute.refl t), u2.mul_left hpt.symm, u3.mul_left hqt.symm⟩
  have hpq : ¬ Commute p q := fun hc => ht (by
    have := hqp
    rw [hc.eq.symm, mul_assoc, q2, mul_one] at this
    exact (right_eq_mul.1 this))
  have hc := cent u u1 u2 u3
  rcases four _ uuH (u1.mul_left u1) (u2.mul_left u2) with h5 | h5 | h5 | h5
  · exact uH (two u (by rw [sq, h5]) hc (cent _ hut.1 hut.2.1 hut.2.2))
  · exact uH (fours u (by rw [sq, h5]) hc)
  · exact hpq (h5 ▸ u3.mul_left u3)
  · refine hpq ?_
    have h6 : Commute (t * p) q := h5 ▸ u3.mul_left u3
    have h7 := hqt.symm.mul_left h6
    rwa [tt] at h7

-- An element commuting with `t` outside `H` moves the four-group `{1, t, p, t * p}` to
-- `{1, t, q, t * q}`.
private theorem conj_eq_or (hG : SmallOrders G) (H : Subgroup G) {t p q : G} (ht2 : t ^ 2 = 1)
    (ht : t ≠ 1) (p2 : p * p = 1) (q2 : q * q = 1) (hqp : q * p * q = t * p) (hpt : Commute p t)
    (hqt : Commute q t) (qH : q ∈ H) (hp1 : p ≠ 1) (hp2 : p ≠ t)
    (hP : ∀ k, Commute k t → Commute k p → k ∈ H)
    (eight : ∀ s ∈ H, Commute s t → s ^ 2 = 1 →
      s = 1 ∨ s = t ∨ s = p ∨ s = t * p ∨ s = q ∨ s = t * q) {g : G} (h1 : Commute g t)
    (hg : g ∉ H) : g * p * g⁻¹ = q ∨ g * p * g⁻¹ = t * q := by
  have t2 : t * t = 1 := mul_self_of_sq ht2
  have tt : ∀ a : G, t * (t * a) = a := fun a => by rw [← mul_assoc, t2, one_mul]
  have qq : ∀ a : G, q * (q * a) = a := fun a => by rw [← mul_assoc, q2, one_mul]
  have npq : ¬ Commute q p := fun hc => ht (by
    have := hqp
    rw [hc.eq, mul_assoc, q2, mul_one] at this
    exact (right_eq_mul.1 this))
  have β : ∀ c, Commute c t → c * p * c⁻¹ = t * p → c ∈ H := by
    intro c c1 c2
    have h2 : q * c ∈ H := by
      refine hP _ (hqt.mul_left c1) ?_
      rw [mul_inv_eq_iff_eq_mul] at c2
      rw [commute_iff_eq, mul_assoc, c2]
      have h3 : q * (t * p * c) = t * (q * p * q) * q * c := by
        rw [mul_assoc t p c, ← mul_assoc q t, hqt.eq]
        simp only [mul_assoc, qq]
      rw [h3, hqp, tt, mul_assoc]
    simpa [qq] using H.mul_mem qH h2
  have r2 : g * p * g⁻¹ * (g * p * g⁻¹) = 1 := by
    have : g * p * g⁻¹ * (g * p * g⁻¹) = g * (p * p) * g⁻¹ := by simp [mul_assoc]
    rw [this, p2]
    simp
  have r1 : Commute (g * p * g⁻¹) t := (h1.mul_left hpt).mul_left h1.inv_left
  have hr : g * p * g⁻¹ ∈ H := by
    by_contra hr
    generalize g * p * g⁻¹ = r at *
    have rp : ¬ Commute r p := fun h => hr (hP r r1 h)
    have rr : ∀ a : G, r * (r * a) = a := fun a => by rw [← mul_assoc, r2, one_mul]
    have pp : ∀ a : G, p * (p * a) = a := fun a => by rw [← mul_assoc, p2, one_mul]
    have w4 : p * r * (p * r) * (p * r * (p * r)) = 1 := by
      rw [← pow_four_of_commute hG ht2 ht (hpt.mul_left r1)]
      simp only [pow_succ, pow_zero, one_mul, mul_assoc]
    have wi : p * r * (p * r) = r * p * (r * p) := by
      rw [← inv_eq_of_mul_eq_one_right w4]
      simp only [mul_inv_rev, inv_eq_of_mul_eq_one_right p2, inv_eq_of_mul_eq_one_right r2]
    have wp' : Commute (p * r * (p * r)) p := by
      rw [commute_iff_eq]
      nth_rw 1 [wi]
      simp only [mul_assoc, pp, p2, mul_one]
    have wr : Commute (p * r * (p * r)) r := by
      rw [commute_iff_eq]
      nth_rw 2 [wi]
      simp only [mul_assoc, rr, r2, mul_one]
    have wt : Commute (p * r * (p * r)) t := (hpt.mul_left r1).mul_left (hpt.mul_left r1)
    rcases eight _ (hP _ wt wp') wt (by rw [sq, w4]) with h | h | h | h | h | h
    · refine rp ?_
      have h2 := eq_inv_of_mul_eq_one_left h
      rw [mul_inv_rev, inv_eq_of_mul_eq_one_right p2, inv_eq_of_mul_eq_one_right r2] at h2
      exact h2.symm
    · refine hr (β r r1 ?_)
      rw [inv_eq_of_mul_eq_one_right r2]
      have h2 := congrArg (p * ·) h
      simp only [mul_assoc, pp] at h2
      rw [mul_assoc, h2, hpt.eq]
    · exact rp (h ▸ wr).symm
    · refine rp ?_
      have h2 : Commute (t * (t * p)) r := r1.symm.mul_left (h ▸ wr)
      rw [tt] at h2
      exact h2.symm
    · exact npq (h ▸ wp')
    · refine npq ?_
      have h2 : Commute (t * (t * q)) p := hpt.symm.mul_left (h ▸ wp')
      rwa [tt] at h2
  rcases eight _ hr r1 (by rw [sq, r2]) with h | h | h | h | h | h
  · refine absurd ?_ hp1
    simpa using h
  · refine absurd ?_ hp2
    rw [mul_inv_eq_iff_eq_mul, ← h1.eq] at h
    exact mul_left_cancel h
  · refine absurd (hP g h1 ?_) hg
    rwa [mul_inv_eq_iff_eq_mul] at h
  · exact absurd (β g h1 h) hg
  · exact Or.inl h
  · exact Or.inr h

private theorem pair_inv {t x : G} (h : Pair t x) : Pair t x⁻¹ := by
  refine ⟨h.two, by rw [inv_pow, h.three, inv_one], ?_, ?_⟩
  · have := ev_congr h (v := (List.replicate 7 [0, 2]).flatten) (w := []) (by decide +kernel)
    simpa [ev, letter, pow_succ, mul_assoc] using this
  · have := ev_congr h (v := (List.replicate 4 [0, 2, 0, 1]).flatten) (w := []) (by decide +kernel)
    simpa [ev, letter, pow_succ, mul_assoc] using this

-- An element commuting with `t` lies in `⟨t, x⟩`.
private theorem mem_of_commute (hG : SmallOrders G) {t x : G} (h : Pair t x) (ht : t ≠ 1) {g : G}
    (h1 : Commute g t) : g ∈ Subgroup.closure {t, x} := by
  by_contra hg
  have p2 := wp_mul_wp (x := x) h.two
  have q2 := wq_mul_wq (x := x) h.two
  have t2 : t * t = 1 := mul_self_of_sq h.two
  obtain ⟨hqp, hpt, hqt, -⟩ := word_relations h
  obtain ⟨hp1, hpt1, hq1, hqt1, hpq, hptq⟩ := distinct_words h ht
  have pH : wp t x ∈ Subgroup.closure {t, x} := by rw [wp_eq]; exact ev_mem _ _ _
  have qH : wq t x ∈ Subgroup.closure {t, x} := by rw [wq_eq]; exact ev_mem _ _ _
  have hP := fun k k1 k2 => mem_of_commute_four (g := k) hG h ht k1 k2
  have hQ : ∀ k, Commute k t → Commute k (wq t x) → k ∈ Subgroup.closure {t, x} := by
    intro k k1 k2
    have h3 : wp t x⁻¹ = wq t x := by simp [wp, wq]
    have h4 := mem_of_commute_four hG (pair_inv h) ht k1 (h3 ▸ k2)
    refine (Subgroup.closure_le _).2 ?_ h4
    intro y hy
    rcases hy with rfl | rfl
    · exact Subgroup.subset_closure (by simp)
    · exact Subgroup.inv_mem _ (Subgroup.subset_closure (by simp))
  have eight := fun s hs h1 h2 => mem_eight (g := s) h ht hs h1 h2
  have ht2 := h.two
  generalize wp t x = p at *
  generalize wq t x = q at *
  generalize Subgroup.closure {t, x} = H at *
  have tt : ∀ a : G, t * (t * a) = a := fun a => by rw [← mul_assoc, t2, one_mul]
  have pp : ∀ a : G, p * (p * a) = a := fun a => by rw [← mul_assoc, p2, one_mul]
  have qq : ∀ a : G, q * (q * a) = a := fun a => by rw [← mul_assoc, q2, one_mul]
  have hpq' : p * q * p = t * q := by
    have h2 : q * (p * q) = t * p := by rw [← mul_assoc, hqp]
    have h3 : p * q = q * (t * p) := by rw [← h2, qq]
    rw [h3, ← mul_assoc q, mul_assoc _ p p, p2, mul_one, hqt.eq]
  have npq : ¬ Commute p q := fun hc => ht (by
    have := hqp
    rw [← hc.eq, mul_assoc, q2, mul_one] at this
    exact (right_eq_mul.1 this))
  have cp := fun g => conj_eq_or (g := g) hG H ht2 ht p2 q2 hqp hpt hqt qH hp1 hpt1 hP eight
  have cq := fun g => conj_eq_or (g := g) hG H ht2 ht q2 p2 hpq' hqt hpt pH hq1 hqt1 hQ
    fun s hs h1 h2 => by
    rcases eight s hs h1 h2 with h | h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  have hr := cp g h1 hg
  have hr2 := cq g h1 hg
  -- `g` interchanges the two four-groups, so `g * g` lies in `H`
  have s1 : Commute (g * g) t := h1.mul_left h1
  have hs : g * g ∈ H := by
    by_contra hs
    have e1 : g * g * p * (g * g)⁻¹ = g * (g * p * g⁻¹) * g⁻¹ := by simp [mul_assoc]
    have e2 : g * g * p * (g * g)⁻¹ = p ∨ g * g * p * (g * g)⁻¹ = t * p := by
      rw [e1]
      rcases hr with h | h
      · rwa [h]
      · have h3 : g * (t * q) * g⁻¹ = t * (g * q * g⁻¹) := by
          rw [← mul_assoc g t, h1.eq]
          simp only [mul_assoc]
        rw [h, h3]
        rcases hr2 with h | h
        · exact Or.inr (by rw [h])
        · exact Or.inl (by rw [h, tt])
    have e4 : t * p ≠ q := fun h => hptq (by rw [← h, tt])
    have e5 : t * p ≠ t * q := fun h => hpq (mul_left_cancel h)
    rcases cp _ s1 hs with h | h <;> rcases e2 with h' | h' <;> rw [h] at h'
    · exact hpq h'.symm
    · exact e4 h'.symm
    · exact hptq h'.symm
    · exact e5 h'.symm
  have g4 := pow_four_of_commute hG ht2 ht h1
  have ss : (g * g) ^ 2 = 1 := by
    rw [← g4]
    simp only [pow_succ, pow_zero, one_mul, mul_assoc]
  have gg : Commute (g * g) g := (Commute.refl g).mul_left (Commute.refl g)
  have gp : ¬ Commute g p := fun h => hg (hP g h1 h)
  have gq : ¬ Commute g q := fun h => hg (hQ g h1 h)
  -- the element `g * p` would have order 8
  have big : g * g = 1 ∨ g * g = t → False := by
    intro h
    have h2 := pow_four_of_commute hG ht2 ht (h1.mul_left hpt)
    have h3 : (g * p) ^ 4 = g * p * g⁻¹ * (g * g) * p * (g * p * g⁻¹ * (g * g) * p) := by
      simp [pow_succ, mul_assoc]
    rw [h3] at h2
    have pt : ∀ a, p * (t * a) = t * (p * a) := fun a => by rw [← mul_assoc, hpt.eq, mul_assoc]
    have qt : ∀ a, q * (t * a) = t * (q * a) := fun a => by rw [← mul_assoc, hqt.eq, mul_assoc]
    have h4 : q * (p * (q * p)) = t := by
      rw [← mul_assoc, ← mul_assoc, hqp, mul_assoc, p2, mul_one]
    refine ht ?_
    rw [← h2, ← h4]
    rcases hr with h5 | h5 <;> rcases h with h6 | h6 <;> rw [h5, h6] <;>
      simp only [mul_assoc, pt, qt, tt, mul_one]
  rcases eight _ hs s1 ss with h | h | h | h | h | h
  · exact big (Or.inl h)
  · exact big (Or.inr h)
  · exact gp (h ▸ gg).symm
  · refine gp ?_
    have h2 : Commute (t * (t * p)) g := h1.symm.mul_left (h ▸ gg)
    rw [tt] at h2
    exact h2.symm
  · exact gq (h ▸ gg).symm
  · refine gq ?_
    have h2 : Commute (t * (t * q)) g := h1.symm.mul_left (h ▸ gg)
    rw [tt] at h2
    exact h2.symm

-- All involutions of `L₂(7)` are conjugate.
private theorem table_conj_two :
    ((List.range 168).all fun i => i == 0 || !(tr (wd 20 i ++ wd 20 i) 0 == 0) ||
      let w := wd 20 (conjBy.getD i 0)
      w.all (· < 3) && tr (iw w ++ wd 20 i ++ w) 0 == 1) = true := by
  decide +kernel

private theorem exists_conj {t x z : G} (h : Pair t x) (ht : t ≠ 1)
    (hz : z ∈ Subgroup.closure {t, x}) (hz2 : z ^ 2 = 1) (hz1 : z ≠ 1) :
    ∃ c ∈ Subgroup.closure {t, x}, c⁻¹ * z * c = t := by
  obtain ⟨i, hi, rfl⟩ := exists_word h hz
  have h0 : i ≠ 0 := by
    rintro rfl
    exact hz1 rfl
  have e2 := tr_eq_zero h ht (w := wd 20 i ++ wd 20 i)
    (by simp only [List.all_append, (wd_lt hi).1]; rfl) (by rw [ev_append, ← sq, hz2])
  have e3 := List.all_eq_true.1 table_conj_two i (List.mem_range.2 hi)
  simp only [e2, beq_self_eq_true, Bool.not_true, Bool.or_false, Bool.or_eq_true, beq_iff_eq, h0,
    false_or, Bool.and_eq_true] at e3
  generalize wd 20 (conjBy.getD i 0) = c at e3
  refine ⟨ev t x c, ev_mem _ _ _, ?_⟩
  have h5 : tr [0] 0 = 1 := by decide +kernel
  have h4 := ev_congr h (v := iw c ++ wd 20 i ++ c) (w := [0]) (by
    simp only [List.all_append, iw_lt e3.1, (wd_lt hi).1, e3.1, e3.2, h5, beq_self_eq_true,
      Bool.and_self]
    simp)
  rw [ev_append, ev_append, ev_iw h.two _ e3.1] at h4
  rw [h4, ← t_eq]

-- An element commuting with an involution of `⟨t, x⟩` lies in `⟨t, x⟩`.
private theorem mem_of_commute_involution (hG : SmallOrders G) {t x z s : G} (h : Pair t x)
    (ht : t ≠ 1) (hz : z ∈ Subgroup.closure {t, x}) (hz2 : z ^ 2 = 1) (hz1 : z ≠ 1)
    (hs : Commute s z) : s ∈ Subgroup.closure {t, x} := by
  obtain ⟨c, hc, hcz⟩ := exists_conj h ht hz hz2 hz1
  have h1 : Commute (c⁻¹ * s * c) t := by
    have := (Commute.conj_iff c⁻¹).2 hs
    rwa [inv_inv, hcz] at this
  have h2 := mem_of_commute hG h ht h1
  have h3 : s = c * (c⁻¹ * s * c) * c⁻¹ := by simp [mul_assoc]
  rw [h3]
  exact Subgroup.mul_mem _ (Subgroup.mul_mem _ hc h2) (Subgroup.inv_mem _ hc)

private theorem commute_dihedral {s z : G} (hs : s ^ 2 = 1) (hz : z ^ 2 = 1)
    (h : (s * z) ^ 4 = 1) :
    Commute (s * z * (s * z)) s ∧ Commute (s * z * (s * z)) z ∧ (s * z * (s * z)) ^ 2 = 1 := by
  have s2 : s * s = 1 := mul_self_of_sq hs
  have z2 : z * z = 1 := mul_self_of_sq hz
  have ss : ∀ a : G, s * (s * a) = a := fun a => by rw [← mul_assoc, s2, one_mul]
  have zz : ∀ a : G, z * (z * a) = a := fun a => by rw [← mul_assoc, z2, one_mul]
  have w4 : s * z * (s * z) * (s * z * (s * z)) = 1 := by
    rw [← h]
    simp only [pow_succ, pow_zero, one_mul, mul_assoc]
  have wi : s * z * (s * z) = z * s * (z * s) := by
    rw [← inv_eq_of_mul_eq_one_right w4]
    simp only [mul_inv_rev, inv_eq_of_mul_eq_one_right s2, inv_eq_of_mul_eq_one_right z2]
  refine ⟨?_, ?_, by rw [sq, w4]⟩
  · rw [commute_iff_eq]
    nth_rw 1 [wi]
    simp only [mul_assoc, ss, s2, mul_one]
  · rw [commute_iff_eq]
    nth_rw 2 [wi]
    simp only [mul_assoc, zz, z2, mul_one]

-- Every involution lies in `⟨t, x⟩`.
private theorem mem_of_sq_eq_one (hG : SmallOrders G) {t x : G} (h : Pair t x) (ht : t ≠ 1) {s : G}
    (hs : s ^ 2 = 1) : s ∈ Subgroup.closure {t, x} := by
  have cz := fun z s hz hz2 hz1 => mem_of_commute_involution (z := z) (s := s) hG h ht hz hz2 hz1
  have key : ∀ v w : List ℕ, (v.all (· < 3) && w.all (· < 3) && tr v 0 == tr w 0) = true →
      ev t x v = ev t x w := fun v w => ev_congr h
  have ne : ∀ v : List ℕ, v.all (· < 3) = true → (tr v 0 == 0) = false → ev t x v ≠ 1 :=
    fun v hv h0 h1 => by
      rw [tr_eq_zero h ht hv h1] at h0
      simp at h0
  have mem := ev_mem t x
  have xH : x ∈ Subgroup.closure {t, x} := Subgroup.subset_closure (by simp)
  have hx3 := h.three
  -- a product with an involution of `H` has odd order
  have odd : ∀ s ∉ Subgroup.closure {t, x}, s ^ 2 = 1 → ∀ z ∈ Subgroup.closure {t, x}, z ^ 2 = 1 →
      z ≠ 1 → (s * z) ^ 3 = 1 ∨ (s * z) ^ 7 = 1 := by
    intro s hsH hs z hz hz2 hz1
    rcases hG (s * z) with h4 | h4 | h4
    · exfalso
      obtain ⟨w1, w2, w3⟩ := commute_dihedral hs hz2 h4
      by_cases hw : s * z * (s * z) = 1
      · have s2 : s * s = 1 := mul_self_of_sq hs
        have z2 : z * z = 1 := mul_self_of_sq hz2
        have h5 := eq_inv_of_mul_eq_one_left hw
        rw [mul_inv_rev, inv_eq_of_mul_eq_one_right s2, inv_eq_of_mul_eq_one_right z2] at h5
        exact hsH (cz z s hz hz2 hz1 h5)
      · exact hsH (cz _ s (cz z _ hz hz2 hz1 w2) w3 hw w1.symm)
    · exact Or.inl h4
    · exact Or.inr h4
  -- the product with `x` does not have order 3
  have ex : ∀ v, ev t x v * x = ev t x (v ++ [1]) := fun v => by rw [ev_append, ← x_eq]
  have sq1 : ∀ v : List ℕ, ((v ++ v).all (· < 3) && ([] : List ℕ).all (· < 3) &&
      tr (v ++ v) 0 == tr [] 0) = true → ev t x v ^ 2 = 1 := fun v hv => by
    rw [sq, ← ev_append, key _ _ hv, ev_nil]
  have no3 : ∀ s ∉ Subgroup.closure {t, x}, s ^ 2 = 1 → (s * x) ^ 3 ≠ 1 := by
    intro s hsH hs h3
    refine hsH (mem_of_inverts (Subgroup.closure {t, x})
      (t := ev t x [0, 1, 0, 1, 0, 2, 0, 1, 0, 1, 0]) (x := x) (mem _) xH
      (sq1 _ (by decide +kernel)) hx3 ?_ hs h3 (odd s hsH hs _ (mem _)
        (sq1 _ (by decide +kernel)) (ne _ (by decide) (by decide +kernel))) ?_ ?_)
    · rw [ex]
      exact sq1 _ (by decide +kernel)
    · rw [ex]
      exact odd s hsH hs _ (mem _) (sq1 _ (by decide +kernel))
        (ne _ (by decide) (by decide +kernel))
    · rw [ex, ex]
      exact odd s hsH hs _ (mem _) (sq1 _ (by decide +kernel))
        (ne _ (by decide) (by decide +kernel))
  -- nor any other order, unless `s` inverts `x`
  have main : ∀ s ∉ Subgroup.closure {t, x}, s ^ 2 = 1 → (s * x) ^ 2 ≠ 1 → False := by
    intro s hsH hs h2
    rcases hG (s * x) with h4 | h4 | h4
    · obtain ⟨r1, r2, r3⟩ := s4_rel hs hx3 h4
      have hw : x⁻¹ * s * x * s * x⁻¹ ≠ 1 := fun hw => h2 (by
        have : (s * x) ^ 2 = x * (x⁻¹ * s * x * s * x⁻¹) * x * x := by simp [sq, mul_assoc]
        rw [this, hw, mul_one, ← hx3, pow_succ, sq])
      by_cases hwH : x⁻¹ * s * x * s * x⁻¹ ∈ Subgroup.closure {t, x}
      · exact hsH (cz _ s hwH r2 hw r3)
      · exact no3 _ hwH r2 (by simpa [mul_assoc] using r1)
    · exact no3 s hsH hs h4
    · have hp := pair_of_small hG hs hx3 h4
      have key' : ∀ v w : List ℕ, (v.all (· < 3) && w.all (· < 3) && tr v 0 == tr w 0) = true →
          ev s x v = ev s x w := fun v w => ev_congr hp
      have inH : ∀ v : List ℕ, ((v ++ v).all (· < 3) && ([] : List ℕ).all (· < 3) &&
          tr (v ++ v) 0 == tr [] 0) = true → ((v ++ [1] ++ (v ++ [1]) ++ (v ++ [1])).all (· < 3) &&
          ([] : List ℕ).all (· < 3) && tr (v ++ [1] ++ (v ++ [1]) ++ (v ++ [1])) 0 == tr [] 0) =
            true → ev s x v ∈ Subgroup.closure {t, x} := by
        intro v h5 h6
        by_contra h7
        refine no3 _ h7 (by rw [sq, ← ev_append, key' _ _ h5, ev_nil]) ?_
        have h8 : ev s x v * x = ev s x (v ++ [1]) := by rw [ev_append, ← x_eq]
        rw [h8, pow_succ, sq, ← ev_append, ← ev_append, key' _ _ h6, ev_nil]
      have w1 := inH [2, 0, 1, 0, 1, 0, 2, 0, 2, 0, 1] (by decide +kernel) (by decide +kernel)
      have w2 := inH [1, 0, 2, 0, 2, 0, 1, 0, 1, 0, 2] (by decide +kernel) (by decide +kernel)
      have h5 := key' [0] ([2, 0, 1, 0, 1, 0, 2, 0, 2, 0, 1] ++ [1, 0, 2, 0, 2, 0, 1, 0, 1, 0, 2] ++
        [2, 0, 1, 0, 1, 0, 2, 0, 2, 0, 1]) (by decide +kernel)
      rw [← t_eq, ev_append, ev_append] at h5
      exact hsH (h5 ▸ Subgroup.mul_mem _ (Subgroup.mul_mem _ w1 w2) w1)
  by_contra hsH
  by_cases h2 : (s * x) ^ 2 = 1
  swap
  · exact main s hsH hs h2
  -- if `s` inverts `x`, pass to a conjugate of `s`
  have v2 : ev t x [0, 2, 0, 2, 0, 1, 0, 1, 0] ^ 2 = 1 := sq1 _ (by decide +kernel)
  have v1 : ev t x [0, 2, 0, 2, 0, 1, 0, 1, 0] ≠ 1 := ne _ (by decide) (by decide +kernel)
  have vH := mem [0, 2, 0, 2, 0, 1, 0, 1, 0]
  have e1 := key [0, 2, 0, 2, 0, 1, 0, 1, 0]
    ([2] ++ ([0, 2, 0, 2, 0, 1, 0, 1, 0] ++ [1] ++ [0, 2, 0, 2, 0, 1, 0, 1, 0]) ++ [1] ++
      ([0, 2, 0, 2, 0, 1, 0, 1, 0] ++ [2] ++ [0, 2, 0, 2, 0, 1, 0, 1, 0])) (by decide +kernel)
  have e2 := key [0, 2, 0, 2, 0, 1, 0, 1, 0]
    ([1] ++ ([0, 2, 0, 2, 0, 1, 0, 1, 0] ++ [2] ++ [0, 2, 0, 2, 0, 1, 0, 1, 0]) ++ [2] ++
      ([0, 2, 0, 2, 0, 1, 0, 1, 0] ++ [1] ++ [0, 2, 0, 2, 0, 1, 0, 1, 0])) (by decide +kernel)
  have x2 : ev t x [2] = x⁻¹ := by simp [ev, letter]
  simp only [ev_append, ← x_eq, x2] at e1 e2
  generalize ev t x [0, 2, 0, 2, 0, 1, 0, 1, 0] = v at *
  have vv : v * v = 1 := by rw [← sq, v2]
  have vV : ∀ a : G, v * (v * a) = a := fun a => by rw [← mul_assoc, vv, one_mul]
  have ss : s * s = 1 := mul_self_of_sq hs
  have sS : ∀ a : G, s * (s * a) = a := fun a => by rw [← mul_assoc, ss, one_mul]
  refine main (v * s * v) (fun h3 => hsH ?_) ?_ fun h3 => hsH ?_
  · have := Subgroup.mul_mem _ (Subgroup.mul_mem _ vH h3) vH
    simpa [mul_assoc, vv, vV] using this
  · have : v * s * v * (v * s * v) = 1 := by simp [mul_assoc, vv, vV, sS]
    rw [sq, this]
  · refine cz v s vH v2 v1 ?_
    -- `s` inverts `x` and `v * x * v`, hence commutes with `v`
    have i1 : s * x * s = x⁻¹ := by
      refine eq_inv_of_mul_eq_one_left ?_
      rw [← h2, sq]
      simp only [mul_assoc]
    have i2 : s * (v * x * v) * s = v * x⁻¹ * v := by
      have h4 : v * (v * s * v * x) ^ 2 * v = 1 := by rw [h3, mul_one, vv]
      have h5 : v * (v * s * v * x) ^ 2 * v = s * (v * x * v) * s * (v * x * v) := by
        simp only [sq, mul_assoc, vV]
      rw [h5] at h4
      rw [eq_inv_of_mul_eq_one_left h4]
      simp only [mul_inv_rev, inv_eq_of_mul_eq_one_right vv, mul_assoc]
    have flip : ∀ a b : G, s * a * s = b → s * b * s = a := fun a b h => by
      rw [← h]
      simp only [mul_assoc, sS, ss, mul_one]
    have h6 : s * v * s = v := by
      have h7 : s * (x⁻¹ * (v * x * v) * x * (v * x⁻¹ * v)) * s =
          s * x⁻¹ * s * (s * (v * x * v) * s) * (s * x * s) * (s * (v * x⁻¹ * v) * s) := by
        simp only [mul_assoc, sS]
      rw [← e1, flip _ _ i1, i2, i1, flip _ _ i2, ← e2] at h7
      exact h7
    have h7 := congrArg (· * s) h6
    rw [commute_iff_eq]
    simpa only [mul_assoc, ss, mul_one] using h7

-- A pair generates the whole group.
private theorem closure_eq_top (hG : SmallOrders G) {t x : G} (h : Pair t x) (ht : t ≠ 1) :
    Subgroup.closure {t, x} = ⊤ := by
  refine (Subgroup.eq_top_iff' _).2 fun g => ?_
  have h1 : (g * t * g⁻¹) ^ 2 = 1 := by rw [conj_pow, h.two]; simp
  obtain ⟨c, hc, hcg⟩ := exists_conj h ht (mem_of_sq_eq_one hG h ht h1) h1 (by simpa using ht)
  have h2 : Commute (c⁻¹ * g) t := by
    rw [commute_iff_eq]
    nth_rw 2 [← hcg]
    simp [mul_assoc]
  have h3 := Subgroup.mul_mem _ hc (mem_of_commute hG h ht h2)
  rwa [mul_inv_cancel_left] at h3

-- A homomorphism maps the subgroup generated by a pair isomorphically onto the subgroup generated
-- by the images, if these are nontrivial.
private theorem bijective_of_pair {K : Type*} [Group K] {a b : K} (hp : Pair a b) (f : K →* G)
    (ha : f a ≠ 1) (htop : Subgroup.closure {f a, f b} = ⊤) :
    Function.Bijective (f.comp (Subgroup.closure {a, b}).subtype) := by
  have h : Pair (f a) (f b) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [← map_pow, hp.two, map_one]
    · rw [← map_pow, hp.three, map_one]
    · rw [← map_mul, ← map_pow, hp.seven, map_one]
    · rw [← map_inv, ← map_mul, ← map_mul, ← map_mul, ← map_pow, hp.four, map_one]
  constructor
  · rw [injective_iff_map_eq_one]
    rintro ⟨g, hg⟩ h1
    obtain ⟨i, hi, rfl⟩ := exists_word hp hg
    have h3 := tr_eq_zero h ha (wd_lt hi).1 ((map_ev f a b (wd 20 i)).symm.trans h1)
    rw [(wd_lt hi).2] at h3
    subst h3
    rfl
  · rw [← MonoidHom.range_eq_top, MonoidHom.range_comp, Subgroup.range_subtype,
      MonoidHom.map_closure, ← htop]
    congr 1
    simp [Set.image_insert_eq]

private theorem nonempty_mulEquiv {G' : Type*} [Group G'] {t x : G} {t' x' : G'} (h : Pair t x)
    (ht : t ≠ 1) (htop : Subgroup.closure {t, x} = ⊤) (h' : Pair t' x') (ht' : t' ≠ 1)
    (htop' : Subgroup.closure {t', x'} = ⊤) : Nonempty (G ≃* G') := by
  have hp : Pair ((t, t') : G × G') (x, x') :=
    ⟨Prod.ext h.two h'.two, Prod.ext h.three h'.three, Prod.ext h.seven h'.seven,
      Prod.ext h.four h'.four⟩
  have h1 := bijective_of_pair hp (MonoidHom.fst G G') ht htop
  have h2 := bijective_of_pair hp (MonoidHom.snd G G') ht' htop'
  exact ⟨(MulEquiv.ofBijective _ h1).symm.trans (MulEquiv.ofBijective _ h2)⟩

private theorem eq_top_of_transvection {F : Type*} [Field F]
    (H : Subgroup (Matrix.SpecialLinearGroup (Fin 2) F))
    (h : ∀ (i j : Fin 2) (hij : i ≠ j) (c : F),
      Matrix.SpecialLinearGroup.transvection hij c ∈ H) : H = ⊤ :=
  (Subgroup.eq_top_iff' H).2 fun A =>
    Matrix.SL2.transvection_induction (· ∈ H) h (fun _ _ => H.mul_mem) A

-- `PSL(2, 7)` is generated by a pair.
private theorem exists_pair_psl : ∃ t x : Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod 7),
    Pair t x ∧ t ≠ 1 ∧ Subgroup.closure {t, x} = ⊤ := by
  let S : Matrix.SpecialLinearGroup (Fin 2) (ZMod 7) := ⟨!![0, -1; 1, 0], by decide⟩
  let T : Matrix.SpecialLinearGroup (Fin 2) (ZMod 7) := ⟨!![1, 1; 0, 1], by decide⟩
  let π := QuotientGroup.mk' (Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) (ZMod 7)))
  have hπ : ∀ A : Matrix.SpecialLinearGroup (Fin 2) (ZMod 7), A = 1 ∨ A = -1 → π A = 1 := by
    rintro A (rfl | rfl)
    · exact map_one π
    · exact (QuotientGroup.eq_one_iff _).2 (Subgroup.mem_center_iff.2 fun B => by simp)
  refine ⟨π S, π (S * T), ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [← map_pow]
    exact hπ _ (by decide +kernel)
  · rw [← map_pow]
    exact hπ _ (by decide +kernel)
  · rw [← map_mul, ← map_pow]
    exact hπ _ (by decide +kernel)
  · rw [← map_inv, ← map_mul, ← map_mul, ← map_mul, ← map_pow]
    exact hπ _ (by decide +kernel)
  · intro h
    have h1 := Subgroup.mem_center_iff.1 ((QuotientGroup.eq_one_iff S).1 h) T
    revert h1
    decide +kernel
  · have hS : π S ∈ Subgroup.closure {π S, π (S * T)} := Subgroup.subset_closure (by simp)
    have hT : π T ∈ Subgroup.closure {π S, π (S * T)} := by
      have h1 : π T = π S * π (S * T) := by
        rw [← map_mul, ← mul_assoc, map_mul, hπ (S * S) (by decide +kernel), one_mul]
      rw [h1]
      exact Subgroup.mul_mem _ hS (Subgroup.subset_closure (by simp))
    generalize Subgroup.closure {π S, π (S * T)} = H at hS hT ⊢
    -- powers of `T` are the upper transvections, and conjugation by `S` gives the lower ones
    have hij : ∀ (i j : Fin 2) (hij : i ≠ j) (c : ZMod 7),
        Matrix.SpecialLinearGroup.transvection hij c = T ^ c.val ∨
          Matrix.SpecialLinearGroup.transvection hij c = S * T ^ (-c).val * S⁻¹ := by
      decide +kernel
    have hp : Fact (Nat.Prime 7) := ⟨by norm_num⟩
    have htop : H.comap π = ⊤ := eq_top_of_transvection _ fun i j h c => by
      rw [Subgroup.mem_comap]
      rcases hij i j h c with e | e
      · rw [e, map_pow]
        exact H.pow_mem hT _
      · rw [e, map_mul, map_mul, map_pow, map_inv]
        exact H.mul_mem (H.mul_mem hS (H.pow_mem hT _)) (H.inv_mem hS)
    refine (Subgroup.eq_top_iff' H).2 fun q => ?_
    obtain ⟨A, rfl⟩ := QuotientGroup.mk'_surjective _ q
    exact (Subgroup.eq_top_iff' (H.comap π)).1 htop A

end Generation

-- The hypothesis on the spectrum in terms of powers.
private theorem small_of_range {G : Type*} [Group G]
    (h : Set.range (orderOf : G → ℕ) = {1, 2, 3, 4, 7}) : SmallOrders G := by
  intro g
  have hg : orderOf g ∈ ({1, 2, 3, 4, 7} : Set ℕ) := h ▸ Set.mem_range_self g
  have key : ∀ n, orderOf g ∣ n → g ^ n = 1 := fun n hn => orderOf_dvd_iff_pow_eq_one.1 hn
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
  rcases hg with h | h | h | h | h
  · exact Or.inl (key 4 (by rw [h]; norm_num))
  · exact Or.inl (key 4 (by rw [h]; norm_num))
  · exact Or.inr (Or.inl (key 3 (by rw [h])))
  · exact Or.inl (key 4 (by rw [h]))
  · exact Or.inr (Or.inr (key 7 (by rw [h])))

/--
**Lytkina–Kuznetsov theorem: PSL(2, 7) is recognizable by spectrum.** Every group $G$, finite or
infinite, whose set of element orders $\{\operatorname{ord}(g) : g \in G\}$ equals
$\{1, 2, 3, 4, 7\}$ is isomorphic to $L_2(7) = \mathrm{PSL}(2, 7)$, the projective special linear
group of $2 \times 2$ matrices over the field $\mathbb{Z}/7\mathbb{Z}$.

Source:
E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka Notebook,
21st issue (2026), Archive of Solved Problems, Problem 16.57 (V. D. Mazurov) (not read; unverified);
resolution: D. V. Lytkina and A. A. Kuznetsov, Sib. Èlektron. Mat. Izv. 4 (2007), 136-140, Kourovka
Archive, Problem 16.57 (reported solved, with a positive answer) (not read; unverified).
-/
public theorem spectrumRecognizesPSL27_holds : spectrumRecognizesPSL27 := by
  intro G _ h
  have hG := small_of_range h
  have key : ∀ n ∈ ({1, 2, 3, 4, 7} : Set ℕ), ∃ g : G, orderOf g = n := fun n hn => by
    rw [← h] at hn
    exact hn
  obtain ⟨t, ht⟩ := key 2 (by simp)
  obtain ⟨x, hx⟩ := key 3 (by simp)
  obtain ⟨y, hy⟩ := key 7 (by simp)
  have ne : ∀ {g : G} {n : ℕ}, orderOf g = n → n ≠ 1 → g ≠ 1 := fun hg hn h1 =>
    hn (by rw [← hg, h1, orderOf_one])
  have hno := not_noPair hG (t := t) (x := x) (y := y) (ht ▸ pow_orderOf_eq_one t)
    (ne ht (by norm_num)) (hx ▸ pow_orderOf_eq_one x) (ne hx (by norm_num))
    (hy ▸ pow_orderOf_eq_one y) (ne hy (by norm_num))
  simp only [NoPair, not_forall] at hno
  obtain ⟨t, x, ht, hx, htx, ht1⟩ := hno
  have hp := pair_of_small hG ht hx htx
  obtain ⟨t', x', hp', ht', htop'⟩ := exists_pair_psl
  exact nonempty_mulEquiv hp ht1 (closure_eq_top hG hp ht1) hp' ht' htop'

end MathlibExt.GroupTheory.SpectrumRecognitionPSL27Kourovka16Problem57Wanted
