/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.FordAlphaModel
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Cherry and pitchfork densities under Ford's alpha model

The pitchfork count `Aₙ` and the cherry count `Cₙ` of Ford's alpha tree `Tₙ`, built from i.i.d.
uniform noise (`Domains.Biology.Phylogenetics.FordAlphaModel`), satisfy `Aₙ / n → ν` and
`Cₙ / n → μ` almost surely, where `ν = (1 - α) / (2 * (3 - 2 * α))` and
`μ = (1 - α) / (3 - 2 * α)`, for every `α ∈ [0, 1]` (`ford_alpha_pitchfork_density` and
`ford_alpha_cherry_density`). The first theorem also records that `ν` decreases strictly on
`[0, 1]` from `1 / 6` to `0`.

The proof does not use the extended Pólya urn of the source. A tree with `m = n + 2` leaves has
total edge weight `m - α`, and the new leaf goes to an edge with probability proportional to its
weight. An induction over the tree (the edge sums `S`) gives the expected one-step changes
`(1 - α) (m - 2 Cₙ) / (m - α)` of the cherry count and
`((2 - α) Cₙ - (3 - 2 α) Aₙ) / (m - α)` of the pitchfork count, and shows that a step changes
`Cₙ` by `0` or `1` and `Aₙ` by at most `1`. The noise of a step is independent of the tree, so the
means satisfy linear recursions and stay within a constant of `μ m` and `ν m`, and the variances
grow at most linearly. Chebyshev's inequality and the Borel–Cantelli lemma along the squares
`n = k ^ 2`, and the bounded increments in between, give the almost sure limits.

## References

* Gursharn Kaur, Kwok Pui Choi and Taoyang Wu, [*Distributions of cherries and pitchforks for the
  Ford model*](https://doi.org/10.1016/j.tpb.2022.12.002), Theoretical Population Biology 149
  (2023), 27–38; numbering as in arXiv:2110.02850.
-/

@[expose] public section

namespace Domains.Biology.FordAlphaCherryPitchfork

open MathlibExt.Biology.Phylogenetics.TreeCount (PlaneTree)
open Domains.Biology.Phylogenetics.FordAlphaModel

/-! ### Leaves, and the edges of a tree with the edge above it -/

private def lv (T : PlaneTree ℕ) : ℕ := Multiset.card T.leaves

private theorem lv_leaf (a : ℕ) : lv (.leaf a) = 1 := by simp [lv, PlaneTree.leaves]

private theorem lv_node (l r : PlaneTree ℕ) : lv (.node l r) = lv l + lv r := by
  simp [lv, PlaneTree.leaves]

private theorem lv_pos (T : PlaneTree ℕ) : 1 ≤ lv T := by
  induction T with
  | leaf a => simp [lv_leaf]
  | node l r hl hr => rw [lv_node]; omega

private theorem lv_eq_one {T : PlaneTree ℕ} (h : lv T = 1) : ∃ a, T = .leaf a := by
  cases T with
  | leaf a => exact ⟨a, rfl⟩
  | node l r =>
    have := lv_pos l
    have := lv_pos r
    rw [lv_node] at h
    omega

private def isLeafB : PlaneTree ℕ → Bool
  | .leaf _ => true
  | .node _ _ => false

/-- The pairs (pendant flag, tree after attaching a leaf) for the edges of `T`, the edge above
`T` first, then the edges of the left and of the right subtree. -/
private def ext (lab : ℕ) : PlaneTree ℕ → List (Bool × PlaneTree ℕ)
  | .leaf a => [(true, .node (.leaf a) (.leaf lab))]
  | .node l r => (false, .node (.node l r) (.leaf lab)) ::
      ((ext lab l).map (fun p => (p.1, PlaneTree.node p.2 r)) ++
        (ext lab r).map (fun p => (p.1, PlaneTree.node l p.2)))

/-- Shift an edge position by a path prefix. -/
private def shift (p : List Bool) : EdgePos → EdgePos
  | .root => .root
  | .down q => .down (p ++ q)

private theorem allEdgesAux_shift (T : PlaneTree ℕ) :
    ∀ p : List Bool, allEdgesAux p T = (allEdgesAux [] T).map (shift p) := by
  induction T with
  | leaf a => intro p; simp [allEdgesAux]
  | node l r hl hr =>
    intro p
    simp only [allEdgesAux, List.nil_append, List.map_append, List.map_cons, shift]
    rw [hl (p ++ [false]), hr (p ++ [true]), hl [false], hr [true]]
    simp only [List.map_map]
    congr 3 <;> (funext e; cases e <;> simp [shift])

private theorem allEdgesAux_down (T : PlaneTree ℕ) :
    ∀ e ∈ allEdgesAux [] T, ∃ q, q ≠ [] ∧ e = .down q := by
  induction T with
  | leaf a => simp [allEdgesAux]
  | node l r hl hr =>
    intro e he
    simp only [allEdgesAux, List.nil_append, List.mem_append, List.mem_cons] at he
    rcases he with (he | he) | (he | he)
    · exact ⟨[false], by simp, he⟩
    · rw [allEdgesAux_shift] at he
      obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
      obtain ⟨q, hq, rfl⟩ := hl e' he'
      exact ⟨false :: q, by simp, by simp [shift]⟩
    · exact ⟨[true], by simp, he⟩
    · rw [allEdgesAux_shift] at he
      obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
      obtain ⟨q, hq, rfl⟩ := hr e' he'
      exact ⟨true :: q, by simp, by simp [shift]⟩

private theorem isPendant_node_false (l r : PlaneTree ℕ) (q : List Bool) :
    isPendant (.node l r) (.down (false :: q)) = isPendant l (.down q) := rfl

private theorem isPendant_node_true (l r : PlaneTree ℕ) (q : List Bool) :
    isPendant (.node l r) (.down (true :: q)) = isPendant r (.down q) := rfl

private theorem attach_node_false (l r : PlaneTree ℕ) (lab : ℕ) {q : List Bool} (hq : q ≠ []) :
    attach (.node l r) (.down (false :: q)) lab = .node (attach l (.down q) lab) r := by
  cases q with
  | nil => exact absurd rfl hq
  | cons x q' => simp [attach, attachDown]

private theorem attach_node_true (l r : PlaneTree ℕ) (lab : ℕ) {q : List Bool} (hq : q ≠ []) :
    attach (.node l r) (.down (true :: q)) lab = .node l (attach r (.down q) lab) := by
  cases q with
  | nil => exact absurd rfl hq
  | cons x q' => simp [attach, attachDown]

private theorem ext_eq (lab : ℕ) (T : PlaneTree ℕ) :
    ext lab T = (isLeafB T, PlaneTree.node T (.leaf lab)) ::
      (allEdgesAux [] T).map (fun e => (isPendant T e, attach T e lab)) := by
  induction T with
  | leaf a => simp [ext, isLeafB, allEdgesAux]
  | node l r hl hr =>
    simp only [ext, isLeafB, allEdgesAux, List.nil_append, List.map_cons, List.map_append,
      List.cons.injEq, true_and]
    rw [allEdgesAux_shift l [false], allEdgesAux_shift r [true], hl, hr]
    simp only [List.map_cons, List.cons_append, List.map_map]
    have hL : (allEdgesAux [] l).map ((fun p : Bool × PlaneTree ℕ => (p.1, PlaneTree.node p.2 r)) ∘
          fun e => (isPendant l e, attach l e lab)) =
        (allEdgesAux [] l).map ((fun e => (isPendant (.node l r) e, attach (.node l r) e lab)) ∘
          shift [false]) := by
      refine List.map_congr_left fun e he => ?_
      obtain ⟨q, hq, rfl⟩ := allEdgesAux_down l e he
      simp [shift, isPendant_node_false, attach_node_false l r lab hq]
    have hR : (allEdgesAux [] r).map ((fun p : Bool × PlaneTree ℕ => (p.1, PlaneTree.node l p.2)) ∘
          fun e => (isPendant r e, attach r e lab)) =
        (allEdgesAux [] r).map ((fun e => (isPendant (.node l r) e, attach (.node l r) e lab)) ∘
          shift [true]) := by
      refine List.map_congr_left fun e he => ?_
      obtain ⟨q, hq, rfl⟩ := allEdgesAux_down r e he
      simp [shift, isPendant_node_true, attach_node_true l r lab hq]
    rw [hL, hR]
    cases l <;> cases r <;> simp [isLeafB, isPendant, childAt, attach, attachDown]

/-! ### Weighted sums over the edges of a tree -/

/-- The sum over the edges `e` of `T`, with the edge above `T` included, of the Ford weight of `e`
times `Ψ` of the tree obtained by attaching a leaf labelled `lab` at `e`. -/
private noncomputable def S (α : ℝ) (lab : ℕ) (T : PlaneTree ℕ) (Ψ : PlaneTree ℕ → ℝ) : ℝ :=
  ((ext lab T).map (fun p => edgeWeight p.1 α * Ψ p.2)).sum

private theorem S_leaf (α : ℝ) (lab a : ℕ) (Ψ : PlaneTree ℕ → ℝ) :
    S α lab (.leaf a) Ψ = (1 - α) * Ψ (.node (.leaf a) (.leaf lab)) := by
  simp [S, ext, edgeWeight]

private theorem S_node (α : ℝ) (lab : ℕ) (l r : PlaneTree ℕ) (Ψ : PlaneTree ℕ → ℝ) :
    S α lab (.node l r) Ψ = α * Ψ (.node (.node l r) (.leaf lab)) +
      S α lab l (fun l' => Ψ (.node l' r)) + S α lab r (fun r' => Ψ (.node l r')) := by
  simp only [S, ext, List.map_cons, List.map_append, List.sum_cons, List.sum_append,
    List.map_map, edgeWeight, Bool.false_eq_true, ite_false, Function.comp_def]
  ring

private theorem S_add (α : ℝ) (lab : ℕ) (T : PlaneTree ℕ) (Ψ₁ Ψ₂ : PlaneTree ℕ → ℝ) :
    S α lab T (fun T' => Ψ₁ T' + Ψ₂ T') = S α lab T Ψ₁ + S α lab T Ψ₂ := by
  simp only [S, mul_add]
  rw [← List.sum_map_add]

private theorem S_congr (α : ℝ) (lab : ℕ) (T : PlaneTree ℕ) {Ψ₁ Ψ₂ : PlaneTree ℕ → ℝ}
    (h : ∀ p ∈ ext lab T, Ψ₁ p.2 = Ψ₂ p.2) : S α lab T Ψ₁ = S α lab T Ψ₂ := by
  unfold S
  congr 1
  exact List.map_congr_left fun p hp => by rw [h p hp]

private theorem lv_ext (lab : ℕ) (T : PlaneTree ℕ) : ∀ p ∈ ext lab T, lv p.2 = lv T + 1 := by
  induction T with
  | leaf a =>
    intro p hp
    simp only [ext, List.mem_singleton] at hp
    subst hp
    simp [lv_node, lv_leaf]
  | node l r hl hr =>
    intro p hp
    simp only [ext, List.mem_cons, List.mem_append, List.mem_map] at hp
    rcases hp with rfl | ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
    · simp [lv_node, lv_leaf]
    · have := hl q hq; simp only [lv_node] at this ⊢; omega
    · have := hr q hq; simp only [lv_node] at this ⊢; omega

private theorem S_const (α : ℝ) (lab : ℕ) (T : PlaneTree ℕ) (c : ℝ) :
    S α lab T (fun _ => c) = c * ((lv T : ℝ) - α) := by
  induction T with
  | leaf a => rw [S_leaf, lv_leaf]; push_cast; ring
  | node l r hl hr => rw [S_node, hl, hr, lv_node]; push_cast; ring

private theorem S_lv (α : ℝ) (lab : ℕ) (T : PlaneTree ℕ) (h : ℕ → ℝ) :
    S α lab T (fun T' => h (lv T')) = ((lv T : ℝ) - α) * h (lv T + 1) := by
  rw [S_congr α lab T (Ψ₂ := fun _ => h (lv T + 1)) (fun p hp => by simp [lv_ext lab T p hp]),
    S_const]
  ring

/-- If attaching a leaf turns the statistic `Ψ` into `h` of the number of leaves, plus `g`, plus a
constant, then so does the edge sum. -/
private theorem S_split (α : ℝ) (lab : ℕ) (T : PlaneTree ℕ) {Ψ : PlaneTree ℕ → ℝ} (h : ℕ → ℝ)
    (g : PlaneTree ℕ → ℝ) (c : ℝ) (hΨ : ∀ p ∈ ext lab T, Ψ p.2 = h (lv p.2) + g p.2 + c) :
    S α lab T Ψ = ((lv T : ℝ) - α) * h (lv T + 1) + S α lab T g + ((lv T : ℝ) - α) * c := by
  rw [S_congr α lab T (Ψ₂ := fun T' => h (lv T') + g T' + c) hΨ, S_add, S_add, S_lv, S_const]
  ring

/-! ### The two identities: expected changes of the pitchfork and cherry counts -/

private theorem A_node_nat (l r : PlaneTree ℕ) :
    pitchforkCount (.node l r) =
      (if lv l + lv r = 3 then 1 else 0) + pitchforkCount l + pitchforkCount r := by
  simp only [pitchforkCount, ← lv_node]
  rfl

private theorem A_node (l r : PlaneTree ℕ) :
    ((pitchforkCount (.node l r) : ℕ) : ℝ) =
      (if lv l + lv r = 3 then 1 else 0) + (pitchforkCount l : ℝ) + (pitchforkCount r : ℝ) := by
  rw [A_node_nat]
  push_cast
  split_ifs <;> simp

private theorem C_node_of_ne (l r : PlaneTree ℕ) (h : lv l + lv r ≠ 2) :
    cherryCount (.node l r) = cherryCount l + cherryCount r := by
  cases l with
  | leaf a =>
    cases r with
    | leaf b => simp [lv_leaf] at h
    | node r1 r2 => simp [cherryCount]
  | node l1 l2 => cases r <;> simp [cherryCount]

private theorem C_cherry (a b : ℕ) : cherryCount (.node (.leaf a) (.leaf b)) = 1 := by
  simp [cherryCount]

private theorem leaf_of_lv_two {l r : PlaneTree ℕ} (h : lv l + lv r = 2) :
    (∃ a, l = .leaf a) ∧ ∃ b, r = .leaf b := by
  have := lv_pos l
  have := lv_pos r
  exact ⟨lv_eq_one (by omega), lv_eq_one (by omega)⟩

/-- Exchanging the two subtrees at the root changes none of the three counts. -/
private theorem node_comm (l r : PlaneTree ℕ) :
    lv (.node l r) = lv (.node r l) ∧
      pitchforkCount (.node l r) = pitchforkCount (.node r l) ∧
      cherryCount (.node l r) = cherryCount (.node r l) := by
  refine ⟨by rw [lv_node, lv_node, add_comm], ?_, ?_⟩
  · rw [A_node_nat, A_node_nat, add_comm (lv l), add_right_comm]
  · cases l <;> cases r <;> simp [cherryCount, add_comm]

/-- A leaf attached above the root of a tree with at least two leaves creates no cherry. -/
private theorem C_node_leaf (l r : PlaneTree ℕ) (lab : ℕ) :
    cherryCount (.node (.node l r) (.leaf lab)) = cherryCount (.node l r) := by
  simp [cherryCount]

private theorem S_pitchfork_left (α : ℝ) (lab : ℕ) (l r : PlaneTree ℕ) :
    S α lab l (fun l' => (pitchforkCount (.node l' r) : ℝ)) =
      ((lv l : ℝ) - α) * (if lv l + 1 + lv r = 3 then 1 else 0) +
        S α lab l (fun l' => (pitchforkCount l' : ℝ)) + ((lv l : ℝ) - α) * pitchforkCount r :=
  S_split α lab l (fun x => if x + lv r = 3 then 1 else 0) _ _ fun p _ => A_node p.2 r

private theorem S_pitchfork_right (α : ℝ) (lab : ℕ) (l r : PlaneTree ℕ) :
    S α lab r (fun r' => (pitchforkCount (.node l r') : ℝ)) =
      ((lv r : ℝ) - α) * (if lv l + (lv r + 1) = 3 then 1 else 0) +
        S α lab r (fun r' => (pitchforkCount r' : ℝ)) + ((lv r : ℝ) - α) * pitchforkCount l :=
  S_split α lab r (fun x => if lv l + x = 3 then 1 else 0) _ _ fun p _ => by
    rw [A_node, add_right_comm]

/-- The weighted sum `S` of the pitchfork counts after the attachment is
`(2 - α) C(T) + (m + α - 3) A(T)`, where `m` is the number of leaves of `T`. Dividing by the total
weight `m - α` and subtracting `A(T)` gives the expected change of the pitchfork count. -/
private theorem S_pitchfork (α : ℝ) (lab : ℕ) (T : PlaneTree ℕ) :
    S α lab T (fun T' => (pitchforkCount T' : ℝ)) =
      (2 - α) * cherryCount T + ((lv T : ℝ) + α - 3) * pitchforkCount T := by
  induction T with
  | leaf a =>
    rw [S_leaf, lv_leaf]
    simp [pitchforkCount, cherryCount, PlaneTree.leaves]
  | node l r hl hr =>
    rw [S_node, S_pitchfork_left, S_pitchfork_right, hl, hr]
    have hA := A_node l r
    have hlv := lv_node l r
    have hl1 := lv_pos l
    have hr1 := lv_pos r
    have hApf : ((pitchforkCount (PlaneTree.node (.node l r) (.leaf lab)) : ℕ) : ℝ) =
        (if lv l + lv r + 1 = 3 then 1 else 0) + pitchforkCount (.node l r) := by
      rw [A_node, lv_node, lv_leaf]
      simp [pitchforkCount]
    rw [hApf, hA]
    by_cases h2 : lv l + lv r = 2
    · obtain ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩ := leaf_of_lv_two h2
      simp only [lv_leaf] at h2 ⊢
      simp [cherryCount, pitchforkCount]
      ring
    · rw [C_node_of_ne l r h2]
      by_cases h3 : lv l + lv r = 3
      · have : lv l + 1 + lv r ≠ 3 := by omega
        have : lv l + (lv r + 1) ≠ 3 := by omega
        have : lv l + lv r + 1 ≠ 3 := by omega
        have h3r : (lv l : ℝ) + lv r = 3 := by exact_mod_cast h3
        simp only [*, ite_true, ite_false, Nat.cast_add]
        push_cast [hlv]
        linear_combination ((pitchforkCount l : ℝ) + pitchforkCount r) * h3r
      · have : lv l + 1 + lv r ≠ 3 := by omega
        have : lv l + (lv r + 1) ≠ 3 := by omega
        have : lv l + lv r + 1 ≠ 3 := by omega
        simp only [*, ite_false, Nat.cast_add]
        ring

private theorem S_cherry_left (α : ℝ) (lab : ℕ) (l r : PlaneTree ℕ) :
    S α lab l (fun l' => (cherryCount (.node l' r) : ℝ)) =
      S α lab l (fun l' => (cherryCount l' : ℝ)) + ((lv l : ℝ) - α) * cherryCount r := by
  rw [S_split α lab l (fun _ => 0) (fun l' => (cherryCount l' : ℝ)) (cherryCount r) fun p hp => ?_]
  · ring
  · have hlv := lv_ext lab l p hp
    have hl := lv_pos l
    have hr := lv_pos r
    rw [C_node_of_ne p.2 r (by omega)]
    push_cast
    ring

private theorem S_cherry_right (α : ℝ) (lab : ℕ) (l r : PlaneTree ℕ) :
    S α lab r (fun r' => (cherryCount (.node l r') : ℝ)) =
      S α lab r (fun r' => (cherryCount r' : ℝ)) + ((lv r : ℝ) - α) * cherryCount l := by
  simp only [(node_comm l _).2.2]
  exact S_cherry_left α lab r l

/-- The weighted sum `S` of the cherry counts after the attachment is
`(1 - α) (m - 2 C(T)) + (m - α) C(T)`, where `m` is the number of leaves of `T`. Dividing by the
total weight `m - α` and subtracting `C(T)` gives the expected change of the cherry count. -/
private theorem S_cherry (α : ℝ) (lab : ℕ) (T : PlaneTree ℕ) :
    S α lab T (fun T' => (cherryCount T' : ℝ)) =
      (1 - α) * ((lv T : ℝ) - 2 * cherryCount T) + ((lv T : ℝ) - α) * cherryCount T := by
  induction T with
  | leaf a =>
    rw [S_leaf, lv_leaf]
    simp [cherryCount]
  | node l r hl hr =>
    rw [S_node, S_cherry_left, S_cherry_right, hl, hr, lv_node, C_node_leaf]
    by_cases h2 : lv l + lv r = 2
    · obtain ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩ := leaf_of_lv_two h2
      simp [cherryCount, lv_leaf]
      ring
    · rw [C_node_of_ne l r h2]
      push_cast
      ring

/-! ### Pointwise facts about one attachment -/

/-- How the counts of `T'` compare with those of `T` when `T'` is `T` with one more leaf. -/
private def OneLeaf (T T' : PlaneTree ℕ) : Prop :=
  lv T' = lv T + 1 ∧
    ((pitchforkCount T' : ℤ) - pitchforkCount T ≤ 1 ∧
      -1 ≤ (pitchforkCount T' : ℤ) - pitchforkCount T) ∧
    (lv T = 1 → pitchforkCount T' = pitchforkCount T ∧ cherryCount T' = 1) ∧
    (lv T = 2 → pitchforkCount T' = pitchforkCount T + 1) ∧
    (cherryCount T ≤ cherryCount T' ∧ cherryCount T' ≤ cherryCount T + 1)

private theorem OneLeaf.node_left {l l' : PlaneTree ℕ} (h : OneLeaf l l') (r : PlaneTree ℕ) :
    OneLeaf (.node l r) (.node l' r) := by
  obtain ⟨hlv, ⟨hA1, hA2⟩, h1, h2, hC1, hC2⟩ := h
  have hl1 := lv_pos l
  have hr1 := lv_pos r
  have eA1 := A_node_nat l' r
  have eA2 := A_node_nat l r
  have eC1 : cherryCount (.node l' r) = cherryCount l' + cherryCount r :=
    C_node_of_ne _ _ (by omega)
  have eC2 : lv l + lv r = 2 → cherryCount (.node l r) = 1 ∧ cherryCount r = 0 := by
    intro h
    obtain ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩ := leaf_of_lv_two h
    exact ⟨C_cherry a b, rfl⟩
  have eC3 : lv l + lv r ≠ 2 → cherryCount (.node l r) = cherryCount l + cherryCount r :=
    C_node_of_ne l r
  unfold OneLeaf
  rw [lv_node l' r, lv_node l r]
  split_ifs at eA1 eA2 <;> omega

private theorem OneLeaf.node_right {r r' : PlaneTree ℕ} (h : OneLeaf r r') (l : PlaneTree ℕ) :
    OneLeaf (.node l r) (.node l r') := by
  have := h.node_left l
  unfold OneLeaf at this ⊢
  obtain ⟨e1, e2, e3⟩ := node_comm l r
  obtain ⟨e1', e2', e3'⟩ := node_comm l r'
  rwa [e1, e2, e3, e1', e2', e3']

private theorem ext_facts (lab : ℕ) (T : PlaneTree ℕ) : ∀ p ∈ ext lab T, OneLeaf T p.2 := by
  induction T with
  | leaf a =>
    intro p hp
    simp only [ext, List.mem_singleton] at hp
    subst hp
    simp [OneLeaf, lv_leaf, lv_node, pitchforkCount, cherryCount, PlaneTree.leaves]
  | node l r hl hr =>
    intro p hp
    simp only [ext, List.mem_cons, List.mem_append, List.mem_map] at hp
    rcases hp with rfl | ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
    · -- the edge above `T`
      have hA := A_node_nat (.node l r) (.leaf lab)
      have hA0 : pitchforkCount (.leaf lab) = 0 := rfl
      have hn := lv_node l r
      have hl1 := lv_pos l
      have hr1 := lv_pos r
      unfold OneLeaf
      rw [C_node_leaf, lv_node _ (.leaf lab), lv_leaf]
      rw [lv_leaf] at hA
      dsimp only
      split_ifs at hA <;> omega
    · exact (hl q hq).node_left r
    · exact (hr q hq).node_right l

/-! ### The edge selection rule: integral over the threshold -/

private theorem selectFrom_cons_cons (w : ℝ) (e : EdgePos) (q : ℝ × EdgePos)
    (rest : List (ℝ × EdgePos)) (c t : ℝ) :
    selectFrom ((w, e) :: q :: rest) c t =
      if c + w > t then e else selectFrom (q :: rest) (c + w) t := rfl

open MeasureTheory in
private theorem sel_measurable {β : Type*} [MeasurableSpace β] (g : EdgePos → β)
    (L : List (ℝ × EdgePos)) :
    ∀ c : ℝ, Measurable (fun t : ℝ => g (selectFrom L c t)) := by
  induction L with
  | nil => intro c; simp only [selectFrom]; exact measurable_const
  | cons p rest ih =>
    intro c
    obtain ⟨w, e⟩ := p
    cases rest with
    | nil => simp only [selectFrom]; exact measurable_const
    | cons q rest' =>
      have h := ih (c + w)
      have : (fun t : ℝ => g (selectFrom ((w, e) :: q :: rest') c t)) =
          fun t => if t < c + w then g e else g (selectFrom (q :: rest') (c + w) t) := by
        funext t
        rw [selectFrom_cons_cons]
        by_cases hc : t < c + w <;> simp [hc]
      rw [this]
      exact Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const h

private theorem sel_bounded (g : EdgePos → ℝ) (L : List (ℝ × EdgePos)) :
    ∀ c : ℝ, ∃ K : ℝ, ∀ t : ℝ, |g (selectFrom L c t)| ≤ K := by
  induction L with
  | nil => intro c; exact ⟨|g .root|, fun t => by simp [selectFrom]⟩
  | cons p rest ih =>
    intro c
    obtain ⟨w, e⟩ := p
    cases rest with
    | nil => exact ⟨|g e|, fun t => by simp [selectFrom]⟩
    | cons q rest' =>
      obtain ⟨K, hK⟩ := ih (c + w)
      refine ⟨max |g e| K, fun t => ?_⟩
      simp only [selectFrom]
      split_ifs
      · exact le_max_left _ _
      · exact (hK t).trans (le_max_right _ _)

private theorem sel_intervalIntegrable (g : EdgePos → ℝ) (L : List (ℝ × EdgePos)) (c a b : ℝ) :
    IntervalIntegrable (fun t : ℝ => g (selectFrom L c t)) MeasureTheory.volume a b := by
  obtain ⟨K, hK⟩ := sel_bounded g L c
  refine (intervalIntegrable_const (c := K)).mono_fun' (sel_measurable g L c).aestronglyMeasurable
    (Filter.Eventually.of_forall fun t => ?_)
  simpa using hK t

/-- For nonnegative weights `w₁, …, w_k` and a function `g` of the selected edge, the integral over
the thresholds `t ∈ [c, c + ∑ wᵢ]` of `g` at the edge `selectFrom` picks is `∑ wᵢ g(eᵢ)`. -/
private theorem sel_integral (g : EdgePos → ℝ) (L : List (ℝ × EdgePos))
    (hL : ∀ p ∈ L, 0 ≤ p.1) :
    ∀ c : ℝ, ∫ t in c..(c + (L.map Prod.fst).sum), g (selectFrom L c t) =
      (L.map (fun p => p.1 * g p.2)).sum := by
  induction L with
  | nil => intro c; simp [selectFrom]
  | cons p rest ih =>
    intro c
    obtain ⟨w, e⟩ := p
    have hw : 0 ≤ w := hL (w, e) (by simp)
    cases rest with
    | nil => simp [selectFrom]
    | cons q rest' =>
      have hrest : ∀ p ∈ q :: rest', 0 ≤ p.1 := fun p hp => hL p (by simp [hp])
      have hW : 0 ≤ ((q :: rest').map Prod.fst).sum := by
        refine List.sum_nonneg fun x hx => ?_
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
        exact hrest p hp
      have e1 : c + (((w, e) :: q :: rest').map Prod.fst).sum =
          (c + w) + ((q :: rest').map Prod.fst).sum := by simp [add_assoc]
      rw [e1, ← intervalIntegral.integral_add_adjacent_intervals
        (sel_intervalIntegrable g _ c c (c + w)) (sel_intervalIntegrable g _ c (c + w) _)]
      have h1 : ∫ t in c..(c + w), g (selectFrom ((w, e) :: q :: rest') c t) = w * g e := by
        have : ∫ t in c..(c + w), g (selectFrom ((w, e) :: q :: rest') c t) =
            ∫ t in c..(c + w), g e := by
          refine intervalIntegral.integral_congr_ae ?_
          have hne : ∀ᵐ t ∂MeasureTheory.volume, t ≠ c + w :=
            MeasureTheory.measure_eq_zero_iff_ae_notMem.1 (MeasureTheory.measure_singleton _)
          filter_upwards [hne] with t ht hmem
          rw [Set.uIoc_of_le (by linarith)] at hmem
          have hc : t < c + w := lt_of_le_of_ne hmem.2 ht
          rw [selectFrom_cons_cons]
          simp [hc]
        rw [this]
        simp
      have h2 : ∫ t in (c + w)..((c + w) + ((q :: rest').map Prod.fst).sum),
          g (selectFrom ((w, e) :: q :: rest') c t) =
            ((q :: rest').map (fun p => p.1 * g p.2)).sum := by
        rw [← ih hrest (c + w)]
        refine intervalIntegral.integral_congr_ae ?_
        refine Filter.Eventually.of_forall fun t hmem => ?_
        rw [Set.uIoc_of_le (by linarith)] at hmem
        have hc : ¬ t < c + w := not_lt.2 hmem.1.le
        rw [selectFrom_cons_cons]
        simp [hc]
      rw [h1, h2]
      simp

/-- For nonnegative weights with positive sum `W`, the integral over `u ∈ [0, 1]` of `g` at the edge
that `selectFrom` picks for the threshold `u W` is `(∑ wᵢ g(eᵢ)) / W`. -/
private theorem sel_uniform (g : EdgePos → ℝ) (L : List (ℝ × EdgePos))
    (hL : ∀ p ∈ L, 0 ≤ p.1) (htot : 0 < (L.map Prod.fst).sum) :
    ∫ u in (0 : ℝ)..1, g (selectFrom L 0 (u * (L.map Prod.fst).sum)) =
      (L.map (fun p => p.1 * g p.2)).sum / (L.map Prod.fst).sum := by
  have h := sel_integral g L hL 0
  rw [zero_add] at h
  have h2 : ∫ u in (0 : ℝ)..1, g (selectFrom L 0 (u * (L.map Prod.fst).sum)) =
      ((L.map Prod.fst).sum)⁻¹ • ∫ t in (0 : ℝ)..(L.map Prod.fst).sum, g (selectFrom L 0 t) := by
    have := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := 1)
      (fun t => g (selectFrom L 0 t)) (c := (L.map Prod.fst).sum) htot.ne'
    simp only [mul_zero, mul_one] at this
    simpa [mul_comm] using this
  rw [h2, h]
  simp [div_eq_inv_mul]

/-! ### One attachment step: expectation over the noise -/

/-- The tree after the Ford step with noise `u`, labelling the new leaf `lab`. -/
private noncomputable abbrev stepTree (α : ℝ) (lab : ℕ) (T : PlaneTree ℕ) (u : ℝ) :
    PlaneTree ℕ := attach T (selectEdge T α u) lab

private theorem selectFrom_mem (L : List (ℝ × EdgePos)) :
    L ≠ [] → ∀ c t : ℝ, selectFrom L c t ∈ L.map Prod.snd := by
  induction L with
  | nil => intro h; exact absurd rfl h
  | cons p rest ih =>
    intro _ c t
    obtain ⟨w, e⟩ := p
    cases rest with
    | nil => simp [selectFrom]
    | cons q rest' =>
      rw [selectFrom_cons_cons]
      by_cases hc : t < c + w
      · simp [hc]
      · have := ih (by simp) (c + w) t
        simp only [gt_iff_lt, hc, ↓reduceIte]
        simp only [List.map_cons, List.mem_cons] at this ⊢
        tauto

private theorem ext_allEdges (lab : ℕ) (l r : PlaneTree ℕ) :
    ext lab (.node l r) = (allEdges (.node l r)).map
      (fun e => (isPendant (.node l r) e, attach (.node l r) e lab)) := by
  rw [ext_eq]
  simp [allEdges, isLeafB, isPendant, attach]

private theorem stepTree_mem (α : ℝ) (lab : ℕ) (l r : PlaneTree ℕ) (u : ℝ) :
    ∃ b, (b, stepTree α lab (.node l r) u) ∈ ext lab (.node l r) := by
  have hmem := selectFrom_mem
    ((allEdges (.node l r)).map (fun e => (edgeWeight (isPendant (.node l r) e) α, e)))
    (by simp [allEdges]) 0 (u * ((Multiset.card (PlaneTree.node l r).leaves : ℝ) - α))
  simp only [List.map_map] at hmem
  obtain ⟨e, he, hee⟩ := List.mem_map.1 hmem
  refine ⟨isPendant (.node l r) e, ?_⟩
  rw [ext_allEdges]
  refine List.mem_map.2 ⟨e, he, ?_⟩
  have : selectEdge (.node l r) α u = e := by
    simpa [selectEdge, Function.comp_def] using hee.symm
  simp [stepTree, this]

private theorem edgeWeight_nonneg {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) (b : Bool) :
    0 ≤ edgeWeight b α := by
  unfold edgeWeight
  split_ifs <;> linarith [hα.1, hα.2]

/-- For `T = node l r` and noise uniform on `[0, 1]`, the integral of `Ψ` at the tree after one
Ford step is `S α lab T Ψ / (m - α)`: the edge is chosen with probability proportional to its
weight. -/
private theorem step_integral (α : ℝ) (hα : α ∈ Set.Icc (0 : ℝ) 1) (lab : ℕ) (l r : PlaneTree ℕ)
    (Ψ : PlaneTree ℕ → ℝ) :
    ∫ u in (0 : ℝ)..1, Ψ (stepTree α lab (.node l r) u) =
      S α lab (.node l r) Ψ / ((lv (.node l r) : ℝ) - α) := by
  have hlv : 2 ≤ lv (.node l r) := by rw [lv_node]; have := lv_pos l; have := lv_pos r; omega
  have hlvR : (2 : ℝ) ≤ lv (.node l r) := by exact_mod_cast hlv
  set L : List (ℝ × EdgePos) := (allEdges (.node l r)).map
    (fun e => (edgeWeight (isPendant (.node l r) e) α, e)) with hL
  set g : EdgePos → ℝ := fun e => Ψ (attach (.node l r) e lab) with hg
  have hS1 : (L.map Prod.fst).sum = (lv (.node l r) : ℝ) - α := by
    have := S_const α lab (.node l r) 1
    simp only [S, ext_allEdges, List.map_map, mul_one, one_mul] at this
    simpa [hL, List.map_map, Function.comp_def] using this
  have hS2 : (L.map (fun p => p.1 * g p.2)).sum = S α lab (.node l r) Ψ := by
    simp only [S, ext_allEdges, List.map_map, hL, hg, Function.comp_def]
  have hL' : ∀ p ∈ L, 0 ≤ p.1 := by
    intro p hp
    obtain ⟨e, _, rfl⟩ := List.mem_map.1 hp
    exact edgeWeight_nonneg hα _
  have htot : 0 < (L.map Prod.fst).sum := by rw [hS1]; linarith [hα.2]
  have key := sel_uniform g L hL' htot
  rw [hS1, hS2] at key
  exact key

/-! ### Measurability and independence -/

open MeasureTheory ProbabilityTheory

@[instance_reducible] private def treeMeas : MeasurableSpace (PlaneTree ℕ) := ⊤
attribute [local instance] treeMeas

private instance : DiscreteMeasurableSpace (PlaneTree ℕ) := ⟨fun _ => trivial⟩

/-- An injective code of the trees by natural numbers. -/
private def code : PlaneTree ℕ → ℕ
  | .leaf a => 2 * a
  | .node l r => 2 * Nat.pair (code l) (code r) + 1

private theorem code_injective : Function.Injective code := by
  intro T
  induction T with
  | leaf a => intro T' h; cases T' <;> simp only [code] at h <;> [(congr 1; omega); omega]
  | node l r hl hr =>
    intro T' h
    cases T' with
    | leaf a => simp only [code] at h; omega
    | node l' r' =>
      obtain ⟨h1, h2⟩ := Nat.pair_eq_pair.1 (by simpa [code] using h)
      rw [hl h1, hr h2]

private theorem countable_trees : Countable (PlaneTree ℕ) := code_injective.countable

attribute [local instance] countable_trees

private theorem stepTree_measurable_u (α : ℝ) (lab : ℕ) (T : PlaneTree ℕ) :
    Measurable (fun u : ℝ => stepTree α lab T u) :=
  (sel_measurable (fun e => attach T e lab) _ 0).comp (measurable_id.mul_const _)

private theorem stepTree_measurable (α : ℝ) (lab : ℕ) :
    Measurable (fun p : PlaneTree ℕ × unitInterval => stepTree α lab p.1 (p.2 : ℝ)) := by
  refine measurable_from_prod_countable_right fun T => ?_
  exact (stepTree_measurable_u α lab T).comp measurable_subtype_coe

/-! ### The Ford tree process -/

section Process

variable {Ω : Type*} (U : ℕ → Ω → unitInterval)

private theorem fordTreeAux_succ (α : ℝ) (n : ℕ) (ω : Ω) :
    fordTreeAux α U (n + 1) ω = stepTree α (n + 3) (fordTreeAux α U n ω) (U (n + 2) ω : ℝ) := rfl

private theorem ext_node (lab : ℕ) (T : PlaneTree ℕ) :
    ∀ p ∈ ext lab T, ∃ l r, p.2 = .node l r := by
  cases T with
  | leaf a => intro p hp; simp only [ext, List.mem_singleton] at hp; subst hp; exact ⟨_, _, rfl⟩
  | node l r =>
    intro p hp
    simp only [ext, List.mem_cons, List.mem_append, List.mem_map] at hp
    rcases hp with rfl | ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩ <;> exact ⟨_, _, rfl⟩

private theorem fordTreeAux_node (α : ℝ) (n : ℕ) (ω : Ω) :
    ∃ l r, fordTreeAux α U n ω = .node l r := by
  induction n with
  | zero => exact ⟨_, _, rfl⟩
  | succ n ih =>
    obtain ⟨l, r, h⟩ := ih
    rw [fordTreeAux_succ, h]
    obtain ⟨b, hb⟩ := stepTree_mem α (n + 3) l r (U (n + 2) ω : ℝ)
    exact ext_node (n + 3) (.node l r) _ hb

/-- Every step of the process attaches one leaf, changes the pitchfork count by at most one and
the cherry count by `0` or `1`. -/
private theorem fordTreeAux_step (α : ℝ) (n : ℕ) (ω : Ω) :
    ∃ b, (b, fordTreeAux α U (n + 1) ω) ∈ ext (n + 3) (fordTreeAux α U n ω) := by
  obtain ⟨l, r, h⟩ := fordTreeAux_node U α n ω
  rw [fordTreeAux_succ, h]
  exact stepTree_mem α (n + 3) l r _

private theorem lv_fordTreeAux (α : ℝ) (n : ℕ) (ω : Ω) : lv (fordTreeAux α U n ω) = n + 2 := by
  induction n with
  | zero => simp [fordTreeAux, initTree, lv_node, lv_leaf]
  | succ n ih =>
    obtain ⟨b, hb⟩ := fordTreeAux_step U α n ω
    have := (ext_facts (n + 3) _ _ hb).1
    dsimp only at this
    omega

end Process

/-! ### Independence of the next noise variable and the current tree -/

section Prob

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {U : ℕ → Ω → unitInterval}

/-- The σ-algebra generated by the noise variables `U₀, …, U_{n+1}`. -/
@[instance_reducible] private noncomputable def Fsig (U : ℕ → Ω → unitInterval) (n : ℕ) :
    MeasurableSpace Ω :=
  ⨆ i ∈ Set.Iio (n + 2), MeasurableSpace.comap (U i) inferInstance

omit mΩ in
private theorem Fsig_mono : Monotone (Fsig U) := by
  intro n m hnm
  exact biSup_mono fun i hi => by simp only [Set.mem_Iio] at hi ⊢; omega

private theorem Fsig_le (hUm : ∀ n, Measurable (U n)) (n : ℕ) : Fsig U n ≤ mΩ :=
  iSup₂_le fun i _ => (hUm i).comap_le

omit mΩ in
private theorem measurable_U_Fsig (n : ℕ) : Measurable[Fsig U (n + 1)] (U (n + 2)) := by
  refine (comap_measurable (U (n + 2))).mono ?_ le_rfl
  exact le_iSup₂ (f := fun i (_ : i ∈ Set.Iio (n + 1 + 2)) =>
    MeasurableSpace.comap (U i) inferInstance) (n + 2) (by simp)

omit mΩ in
private theorem measurable_aux_Fsig (α : ℝ) (n : ℕ) : Measurable[Fsig U n] (fordTreeAux α U n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have h1 : Measurable[Fsig U (n + 1)] (fordTreeAux α U n) :=
      ih.mono (Fsig_mono (Nat.le_succ n)) le_rfl
    have h2 := (stepTree_measurable α (n + 3)).comp (h1.prodMk (measurable_U_Fsig (U := U) n))
    exact h2

private theorem measurable_aux (hUm : ∀ n, Measurable (U n)) (α : ℝ) (n : ℕ) :
    Measurable (fordTreeAux α U n) :=
  (measurable_aux_Fsig α n).mono (Fsig_le hUm n) le_rfl

omit [IsProbabilityMeasure P] in
private theorem indep_aux (hUm : ∀ n, Measurable (U n)) (hU : iIndepFun U P) (α : ℝ) (n : ℕ) :
    IndepFun (fordTreeAux α U n) (U (n + 2)) P := by
  have hind : iIndep (fun i => MeasurableSpace.comap (U i) inferInstance) P :=
    (iIndepFun_iff_iIndep (fun _ => inferInstance) U P).1 hU
  have hdisj : Disjoint (Set.Iio (n + 2)) ({n + 2} : Set ℕ) :=
    Set.disjoint_left.2 fun a ha hb => by simp at ha hb; omega
  have h := indep_iSup_of_disjoint (fun i => (hUm i).comap_le) hind hdisj
  rw [IndepFun_iff_Indep]
  refine indep_of_indep_of_le_right (indep_of_indep_of_le_left h ?_) ?_
  · exact (measurable_aux_Fsig α n).comap_le
  · simp

end Prob

/-! ### Expectation of a one-step change -/

private theorem integral_unitInterval (f : ℝ → ℝ) :
    ∫ u : unitInterval, f u = ∫ u in (0 : ℝ)..1, f u := by
  have h : ∫ u : unitInterval, f u ∂(volume : Measure unitInterval) =
      ∫ u in Set.Icc (0 : ℝ) 1, f u := by
    rw [unitInterval.volume_def]
    exact integral_subtype_comap (μ := (volume : Measure ℝ)) measurableSet_Icc (fun x => f x)
  rw [h, intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc]

section Prob2

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private theorem integral_indep_step {X : Ω → PlaneTree ℕ} {V : Ω → unitInterval}
    (hX : Measurable X) (hV : Measurable V) (hind : IndepFun X V P)
    (hlaw : P.map V = volume) (H : PlaneTree ℕ → unitInterval → ℝ)
    (hH : Measurable (Function.uncurry H)) (K : ℝ) (hbd : ∀ T u, |H T u| ≤ K) :
    ∫ ω, H (X ω) (V ω) ∂P = ∫ ω, (∫ u, H (X ω) u ∂(volume : Measure unitInterval)) ∂P := by
  have hmap := (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hV.aemeasurable).1 hind
  rw [hlaw] at hmap
  have h1 : ∫ ω, H (X ω) (V ω) ∂P =
      ∫ z, Function.uncurry H z ∂(P.map (fun ω => (X ω, V ω))) := by
    rw [integral_map (hX.prodMk hV).aemeasurable hH.aestronglyMeasurable]
    rfl
  have : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).2 inferInstance
  rw [h1, hmap]
  have hint : Integrable (Function.uncurry H) ((P.map X).prod volume) := by
    refine Integrable.mono' (integrable_const K) hH.aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => ?_)
    rcases z with ⟨T, u⟩
    simpa [Function.uncurry] using hbd T u
  rw [integral_prod _ hint]
  rw [integral_map hX.aemeasurable (Measurable.of_discrete).aestronglyMeasurable]
  rfl

end Prob2

private theorem stepTree_intervalIntegrable (α : ℝ) (lab : ℕ) (T : PlaneTree ℕ)
    (Ψ : PlaneTree ℕ → ℝ) :
    IntervalIntegrable (fun u : ℝ => Ψ (stepTree α lab T u)) volume 0 1 := by
  obtain ⟨K, hK⟩ := sel_bounded (fun e => Ψ (attach T e lab))
    ((allEdges T).map (fun e => (edgeWeight (isPendant T e) α, e))) 0
  exact (intervalIntegrable_const (c := K)).mono_fun'
    ((measurable_from_top (f := Ψ)).comp (stepTree_measurable_u α lab T)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun u => hK _)

/-- `Y` is a tree statistic of at most linear growth, one attachment changes it by at most `1`, and
`a` is its expected one-step change. -/
private structure Drift (α : ℝ) (Y a : PlaneTree ℕ → ℝ) : Prop where
  jump : ∀ lab l r, ∀ p ∈ ext lab (.node l r), |Y p.2 - Y (.node l r)| ≤ 1
  mean : ∀ lab l r, a (.node l r) =
    S α lab (.node l r) Y / ((lv (.node l r) : ℝ) - α) - Y (.node l r)
  growth : ∀ T, |Y T| ≤ lv T

private noncomputable def cC (T : PlaneTree ℕ) : ℝ := (cherryCount T : ℝ)
private noncomputable def pA (T : PlaneTree ℕ) : ℝ := (pitchforkCount T : ℝ)

/-- The expected one-step change of the cherry count, as a function of the tree. -/
private noncomputable def aC (α : ℝ) (T : PlaneTree ℕ) : ℝ :=
  (1 - α) * ((lv T : ℝ) - 2 * cC T) / ((lv T : ℝ) - α)

/-- The expected one-step change of the pitchfork count, as a function of the tree. -/
private noncomputable def aA (α : ℝ) (T : PlaneTree ℕ) : ℝ :=
  ((2 - α) * cC T - (3 - 2 * α) * pA T) / ((lv T : ℝ) - α)

private theorem lv_node_sub_ne {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) (l r : PlaneTree ℕ) :
    (lv (.node l r) : ℝ) - α ≠ 0 := by
  have hl : (1 : ℝ) ≤ lv l := by exact_mod_cast lv_pos l
  have hr : (1 : ℝ) ≤ lv r := by exact_mod_cast lv_pos r
  rw [lv_node, Nat.cast_add]
  linarith [hα.2]

private theorem counts_lv (T : PlaneTree ℕ) :
    2 * cherryCount T ≤ lv T ∧ 3 * pitchforkCount T ≤ lv T := by
  induction T with
  | leaf a => simp [lv_leaf, cherryCount, pitchforkCount]
  | node l r hl hr =>
    have hl1 := lv_pos l
    have hr1 := lv_pos r
    rw [lv_node, A_node_nat]
    by_cases h2 : lv l + lv r = 2
    · obtain ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩ := leaf_of_lv_two h2
      simp [cherryCount, pitchforkCount, lv_leaf]
    · rw [C_node_of_ne l r h2]
      split_ifs <;> omega

private theorem drift_C {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) : Drift α cC (aC α) where
  jump lab l r p hp := by
    obtain ⟨h1, h2⟩ := (ext_facts lab _ p hp).2.2.2.2
    have : |(cherryCount p.2 : ℤ) - cherryCount (.node l r)| ≤ 1 := by rw [abs_le]; omega
    simpa [cC] using (Int.cast_le (R := ℝ)).2 this
  mean lab l r := by
    have hne := lv_node_sub_ne hα l r
    rw [show S α lab (.node l r) cC = _ from S_cherry α lab _, aC, cC]
    field_simp
    ring
  growth T := by
    have := (counts_lv T).1
    rw [cC, Nat.abs_cast]
    exact_mod_cast (by omega : cherryCount T ≤ lv T)

private theorem drift_A {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) : Drift α pA (aA α) where
  jump lab l r p hp := by
    have : |(pitchforkCount p.2 : ℤ) - pitchforkCount (.node l r)| ≤ 1 :=
      abs_le.2 (ext_facts lab _ p hp).2.1.symm
    simpa [pA] using (Int.cast_le (R := ℝ)).2 this
  mean lab l r := by
    have hne := lv_node_sub_ne hα l r
    rw [show S α lab (.node l r) pA = _ from S_pitchfork α lab _, aA, cC, pA]
    field_simp
    ring
  growth T := by
    have := (counts_lv T).2
    rw [pA, Nat.abs_cast]
    exact_mod_cast (by omega : pitchforkCount T ≤ lv T)

private theorem Drift.abs_mean_le {α : ℝ} {Y a : PlaneTree ℕ → ℝ} (h : Drift α Y a)
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (l r : PlaneTree ℕ) : |a (.node l r)| ≤ 1 := by
  have h2 : a (.node l r) =
      ∫ u in (0 : ℝ)..1, (Y (stepTree α 0 (.node l r) u) - Y (.node l r)) := by
    rw [intervalIntegral.integral_sub (stepTree_intervalIntegrable α 0 _ Y)
      intervalIntegrable_const, step_integral α hα 0 l r Y, h.mean 0]
    simp
  rw [h2]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1) (C := 1)
    (f := fun u => Y (stepTree α 0 (.node l r) u) - Y (.node l r)) (fun u _ => by
      obtain ⟨b, hb⟩ := stepTree_mem α 0 l r u
      simpa using h.jump 0 l r _ hb)
  simpa using this

section Prob3

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {U : ℕ → Ω → unitInterval} {α : ℝ}

/-- The hypotheses on the noise and on the parameter `α`. -/
private structure Good (P : Measure Ω) (U : ℕ → Ω → unitInterval) (α : ℝ) : Prop where
  meas : ∀ n, Measurable (U n)
  indep : iIndepFun U P
  law : ∀ n, P.map (U n) = volume
  hα : α ∈ Set.Icc (0 : ℝ) 1

private theorem step_expect (G : Good P U α) (n : ℕ) {Y a : PlaneTree ℕ → ℝ} (h : Drift α Y a)
    (Θ : PlaneTree ℕ → ℝ) (K : ℝ) (hΘ : ∀ T, lv T = n + 2 → |Θ T| ≤ K) :
    ∫ ω, Θ (fordTreeAux α U n ω) *
        (Y (fordTreeAux α U (n + 1) ω) - Y (fordTreeAux α U n ω)) ∂P =
      ∫ ω, Θ (fordTreeAux α U n ω) * a (fordTreeAux α U n ω) ∂P := by
  set H : PlaneTree ℕ → unitInterval → ℝ := fun T u =>
    if lv T = n + 2 then Θ T * (Y (stepTree α (n + 3) T (u : ℝ)) - Y T) else 0 with hH
  have hHm : Measurable (Function.uncurry H) := by
    refine measurable_from_prod_countable_right fun T => ?_
    simp only [Function.uncurry, hH]
    by_cases hT : lv T = n + 2
    · simp only [hT, ite_true]
      exact (((measurable_from_top (f := Y)).comp
        ((stepTree_measurable_u α (n + 3) T).comp measurable_subtype_coe)).sub_const _).const_mul _
    · simp only [hT, ite_false]
      exact measurable_const
  have hbd : ∀ T u, |H T u| ≤ max K 0 := by
    intro T u
    simp only [hH]
    by_cases hT : lv T = n + 2
    · simp only [hT, ite_true]
      have h2 : 2 ≤ lv T := by omega
      cases T with
      | leaf a => simp [lv_leaf] at h2
      | node l r =>
        obtain ⟨b, hb⟩ := stepTree_mem α (n + 3) l r (u : ℝ)
        have h1 := h.jump _ l r _ hb
        rw [abs_mul]
        calc |Θ (.node l r)| * |Y (stepTree α (n + 3) (.node l r) u) - Y (.node l r)|
            ≤ |Θ (.node l r)| * 1 := by gcongr
          _ ≤ max K 0 := by rw [mul_one]; exact (hΘ _ hT).trans (le_max_left _ _)
    · simp [hT]
  have key := integral_indep_step (P := P) (measurable_aux G.meas α n) (G.meas (n + 2))
    (indep_aux G.meas G.indep α n) (G.law (n + 2)) H hHm (max K 0) hbd
  have hL : ∀ ω, H (fordTreeAux α U n ω) (U (n + 2) ω) =
      Θ (fordTreeAux α U n ω) * (Y (fordTreeAux α U (n + 1) ω) - Y (fordTreeAux α U n ω)) := by
    intro ω
    simp only [hH, lv_fordTreeAux U α n ω, ite_true, fordTreeAux_succ]
  have hR : ∀ ω, ∫ u, H (fordTreeAux α U n ω) u ∂(volume : Measure unitInterval) =
      Θ (fordTreeAux α U n ω) * a (fordTreeAux α U n ω) := by
    intro ω
    obtain ⟨l, r, hlr⟩ := fordTreeAux_node U α n ω
    have hlv := lv_fordTreeAux U α n ω
    rw [hlr] at hlv ⊢
    simp only [hH, hlv, ite_true]
    rw [integral_unitInterval (fun x => Θ (.node l r) * (Y (stepTree α (n + 3) (.node l r) x) -
      Y (.node l r)))]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
      (stepTree_intervalIntegrable α (n + 3) _ Y) intervalIntegrable_const,
      step_integral α G.hα (n + 3) l r Y, h.mean (n + 3)]
    simp
  simp only [hL, hR] at key
  exact key

end Prob3

/-! ### Bounded random variables and the first moments -/

section Moments

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- A bounded measurable real random variable. -/
private def BM (f : Ω → ℝ) : Prop := Measurable f ∧ ∃ K : ℝ, ∀ ω, |f ω| ≤ K

private theorem BM.const (c : ℝ) : BM (fun _ : Ω => c) := ⟨measurable_const, |c|, fun _ => le_rfl⟩

private theorem BM.add {f g : Ω → ℝ} (hf : BM f) (hg : BM g) : BM (fun ω => f ω + g ω) := by
  obtain ⟨hfm, Kf, hKf⟩ := hf
  obtain ⟨hgm, Kg, hKg⟩ := hg
  exact ⟨hfm.add hgm, Kf + Kg, fun ω => (abs_add_le _ _).trans (add_le_add (hKf ω) (hKg ω))⟩

private theorem BM.sub {f g : Ω → ℝ} (hf : BM f) (hg : BM g) : BM (fun ω => f ω - g ω) := by
  obtain ⟨hfm, Kf, hKf⟩ := hf
  obtain ⟨hgm, Kg, hKg⟩ := hg
  exact ⟨hfm.sub hgm, Kf + Kg, fun ω => (abs_sub _ _).trans (add_le_add (hKf ω) (hKg ω))⟩

private theorem BM.mul {f g : Ω → ℝ} (hf : BM f) (hg : BM g) : BM (fun ω => f ω * g ω) := by
  obtain ⟨hfm, Kf, hKf⟩ := hf
  obtain ⟨hgm, Kg, hKg⟩ := hg
  refine ⟨hfm.mul hgm, Kf * Kg, fun ω => ?_⟩
  rw [abs_mul]
  exact mul_le_mul (hKf ω) (hKg ω) (abs_nonneg _) ((abs_nonneg _).trans (hKf ω))

private theorem BM.const_mul (c : ℝ) {f : Ω → ℝ} (hf : BM f) : BM (fun ω => c * f ω) :=
  (BM.const c).mul hf

private theorem BM.integrable {f : Ω → ℝ} (hf : BM f) : Integrable f P := by
  obtain ⟨hm, K, hK⟩ := hf
  exact Integrable.of_bound hm.aestronglyMeasurable K (Filter.Eventually.of_forall fun ω => by
    simpa using hK ω)

/-- A function of the tree `Tₙ` is a bounded measurable random variable. -/
private theorem BM.of_tree {U : ℕ → Ω → unitInterval} (hUm : ∀ n, Measurable (U n)) (α : ℝ)
    (n : ℕ) (F : PlaneTree ℕ → ℝ) (K : ℝ) (hK : ∀ T, lv T = n + 2 → |F T| ≤ K) :
    BM (fun ω => F (fordTreeAux α U n ω)) :=
  ⟨(Measurable.of_discrete (f := F)).comp (measurable_aux hUm α n), K,
    fun ω => hK _ (lv_fordTreeAux U α n ω)⟩

end Moments

section Moments2

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  {U : ℕ → Ω → unitInterval} {α : ℝ} {Y a : PlaneTree ℕ → ℝ}

private theorem Drift.bm (h : Drift α Y a) (G : Good P U α) (n : ℕ) :
    BM (fun ω => Y (fordTreeAux α U n ω)) :=
  BM.of_tree G.meas α n Y ((n + 2 : ℕ) : ℝ) fun T hT => hT ▸ h.growth T

omit mΩ in
private theorem Drift.abs_step_le (h : Drift α Y a) (n : ℕ) (ω : Ω) :
    |Y (fordTreeAux α U (n + 1) ω) - Y (fordTreeAux α U n ω)| ≤ 1 := by
  obtain ⟨l, r, hlr⟩ := fordTreeAux_node U α n ω
  obtain ⟨b, hb⟩ := fordTreeAux_step U α n ω
  rw [hlr] at hb ⊢
  exact h.jump _ l r _ hb

private theorem Drift.bm_mean (h : Drift α Y a) (G : Good P U α) (n : ℕ) :
    BM (fun ω => a (fordTreeAux α U n ω)) :=
  ⟨(Measurable.of_discrete (f := a)).comp (measurable_aux G.meas α n), 1, fun ω => by
    obtain ⟨l, r, hlr⟩ := fordTreeAux_node U α n ω
    simpa only [hlr] using h.abs_mean_le G.hα l r⟩

variable [IsProbabilityMeasure P]

/-- The noise of step `n` is orthogonal to every function `Θ` of the tree `Tₙ` of at most linear
growth. Assume that `P` is a probability measure, that the noise `U` is measurable, independent and
uniform on `[0, 1]` with `0 ≤ α ≤ 1` (`Good P U α`), that `Y` has at most linear growth, changes by
at most `1` in one attachment and has expected one-step change `a` (`Drift α Y a`), and that
`|Θ T| ≤ cΘ * lv T` for every tree `T`, where `lv T` is its number of leaves. Then
`E[Θ(Tₙ) (Y(Tₙ₊₁) - Y(Tₙ) - a(Tₙ))] = 0`. -/
private theorem orth (G : Good P U α) (n : ℕ) (h : Drift α Y a) {Θ : PlaneTree ℕ → ℝ} {cΘ : ℝ}
    (hΘ : ∀ T, |Θ T| ≤ cΘ * lv T) :
    ∫ ω, Θ (fordTreeAux α U n ω) *
      ((Y (fordTreeAux α U (n + 1) ω) - Y (fordTreeAux α U n ω)) - a (fordTreeAux α U n ω)) ∂P
        = 0 := by
  have hK : ∀ T, lv T = n + 2 → |Θ T| ≤ cΘ * ((n + 2 : ℕ) : ℝ) := fun T hT => hT ▸ hΘ T
  have bΘ := BM.of_tree G.meas α n Θ _ hK
  simp only [mul_sub _ (_ - _) (a _)]
  rw [integral_sub (bΘ.mul ((h.bm G (n + 1)).sub (h.bm G n))).integrable
    (bΘ.mul (h.bm_mean G n)).integrable, step_expect G n h Θ _ hK, sub_self]

/-- One step of a second moment. Assume that `P` is a probability measure, that the noise `U` is
measurable, independent and uniform on `[0, 1]` with `0 ≤ α ≤ 1` (`Good P U α`), that `Y` has at
most linear growth, changes by at most `1` in one attachment and has expected one-step change `a`
(`Drift α Y a`), and that `|Θ T| ≤ cΘ * lv T` for every tree `T`, where `lv T` is its number of
leaves. If `Y(Tₙ) + a(Tₙ) - m = Θ(Tₙ)` for every outcome, then
`E[(Y(Tₙ₊₁) - m)²] ≤ E[Θ(Tₙ)²] + 4`. -/
private theorem second_moment_step (G : Good P U α) (n : ℕ) (h : Drift α Y a)
    {Θ : PlaneTree ℕ → ℝ} {cΘ m : ℝ} (hΘ : ∀ T, |Θ T| ≤ cΘ * lv T)
    (hm : ∀ ω, Y (fordTreeAux α U n ω) + a (fordTreeAux α U n ω) - m =
      Θ (fordTreeAux α U n ω)) :
    ∫ ω, (Y (fordTreeAux α U (n + 1) ω) - m) ^ 2 ∂P ≤
      ∫ ω, Θ (fordTreeAux α U n ω) ^ 2 ∂P + 4 := by
  have horth := orth G n h hΘ
  have bΘ := BM.of_tree G.meas α n Θ (cΘ * ((n + 2 : ℕ) : ℝ)) fun T hT => hT ▸ hΘ T
  have bξ := ((h.bm G (n + 1)).sub (h.bm G n)).sub (h.bm_mean G n)
  obtain ⟨ξ, hξ⟩ : ∃ ξ : Ω → ℝ, ξ = fun ω => (Y (fordTreeAux α U (n + 1) ω) -
    Y (fordTreeAux α U n ω)) - a (fordTreeAux α U n ω) := ⟨_, rfl⟩
  rw [← hξ] at bξ
  have hb : ∀ ω, ξ ω * ξ ω ≤ 4 := by
    intro ω
    obtain ⟨l, r, hlr⟩ := fordTreeAux_node U α n ω
    have h1 := abs_le.1 (h.abs_step_le (U := U) n ω)
    have h2 := abs_le.1 (hlr.symm ▸ h.abs_mean_le G.hα l r : |a (fordTreeAux α U n ω)| ≤ 1)
    simp only [hξ]
    nlinarith
  have hξ2 : ∫ ω, ξ ω * ξ ω ∂P ≤ 4 := by
    simpa using integral_mono (μ := P) (bξ.mul bξ).integrable (integrable_const 4) hb
  have e : (fun ω => (Y (fordTreeAux α U (n + 1) ω) - m) ^ 2) = fun ω =>
      Θ (fordTreeAux α U n ω) * Θ (fordTreeAux α U n ω) +
        2 * (Θ (fordTreeAux α U n ω) * ξ ω) + ξ ω * ξ ω := by
    funext ω
    simp only [← hm ω, hξ]
    ring
  have i1 := (bΘ.mul bΘ).integrable (P := P)
  have i2 := ((bΘ.mul bξ).const_mul 2).integrable (P := P)
  have i12 : Integrable (fun ω => Θ (fordTreeAux α U n ω) * Θ (fordTreeAux α U n ω) +
      2 * (Θ (fordTreeAux α U n ω) * ξ ω)) P := i1.add i2
  have h0 : ∫ ω, Θ (fordTreeAux α U n ω) * ξ ω ∂P = 0 := by simpa only [hξ] using horth
  rw [e, integral_add i12 (bξ.mul bξ).integrable, integral_add i1 i2, integral_const_mul,
    h0]
  simp only [sq]
  linarith

end Moments2

private theorem abs_mul_sub_le {f : PlaneTree ℕ → ℝ} (hf : ∀ T, |f T| ≤ lv T) (φ c : ℝ)
    (T : PlaneTree ℕ) : |φ * (f T - c)| ≤ |φ| * (1 + |c|) * (lv T : ℝ) := by
  have h1 : (1 : ℝ) ≤ lv T := by exact_mod_cast lv_pos T
  rw [abs_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg φ)
  calc |f T - c| ≤ |f T| + |c| := abs_sub _ _
    _ ≤ (1 + |c|) * (lv T : ℝ) := by nlinarith [hf T, abs_nonneg c]

private theorem integral_aff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} (hf : Integrable f P) (a b : ℝ) :
    ∫ ω, (a + b * f ω) ∂P = a + b * ∫ ω, f ω ∂P := by
  rw [integral_add (integrable_const a) (hf.const_mul b), integral_const, integral_const_mul]
  simp

section Moments5

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {U : ℕ → Ω → unitInterval} {α : ℝ}

private theorem mean_step (G : Good P U α) (n : ℕ) {Y a : PlaneTree ℕ → ℝ} (h : Drift α Y a) :
    ∫ ω, Y (fordTreeAux α U (n + 1) ω) ∂P =
      ∫ ω, Y (fordTreeAux α U n ω) ∂P + ∫ ω, a (fordTreeAux α U n ω) ∂P := by
  have key := step_expect G n h (fun _ => 1) 1 (fun _ _ => by simp)
  simp only [one_mul] at key
  rw [integral_sub (h.bm G (n + 1)).integrable (h.bm G n).integrable] at key
  linarith

omit [IsProbabilityMeasure P] in
private theorem lv_Tn_sub_pos (G : Good P U α) (n : ℕ) : 0 < ((n : ℝ) + 2) - α := by
  have := G.hα.2
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith

omit [IsProbabilityMeasure P] in
private theorem aC_Tn (G : Good P U α) (n : ℕ) (ω : Ω) :
    aC α (fordTreeAux α U n ω) = ((1 - α) * ((n : ℝ) + 2) / (((n : ℝ) + 2) - α)) +
      (-2 * (1 - α) / (((n : ℝ) + 2) - α)) * cC (fordTreeAux α U n ω) := by
  have hne := (lv_Tn_sub_pos G n).ne'
  unfold aC
  rw [lv_fordTreeAux U α n ω]
  push_cast
  field_simp
  ring

omit [IsProbabilityMeasure P] in
private theorem aA_Tn (G : Good P U α) (n : ℕ) (ω : Ω) :
    aA α (fordTreeAux α U n ω) = (((2 - α) / (((n : ℝ) + 2) - α)) * cC (fordTreeAux α U n ω)) +
      (-(3 - 2 * α) / (((n : ℝ) + 2) - α)) * pA (fordTreeAux α U n ω) := by
  have hne := (lv_Tn_sub_pos G n).ne'
  unfold aA
  rw [lv_fordTreeAux U α n ω]
  push_cast
  field_simp
  ring

/-- `E Cₙ₊₁ = E Cₙ + (1 - α) (n + 2 - 2 E Cₙ) / (n + 2 - α)`. -/
private theorem mean_C (G : Good P U α) (n : ℕ) :
    ∫ ω, cC (fordTreeAux α U (n + 1) ω) ∂P = ∫ ω, cC (fordTreeAux α U n ω) ∂P +
      (1 - α) * (((n : ℝ) + 2) - 2 * ∫ ω, cC (fordTreeAux α U n ω) ∂P) / (((n : ℝ) + 2) - α) := by
  have hne := (lv_Tn_sub_pos G n).ne'
  simp only [mean_step G n (drift_C G.hα), aC_Tn G n]
  rw [integral_aff ((drift_C G.hα).bm G n).integrable]
  field_simp
  ring

/-- `E Aₙ₊₁ = E Aₙ + ((2 - α) E Cₙ - (3 - 2 α) E Aₙ) / (n + 2 - α)`. -/
private theorem mean_A (G : Good P U α) (n : ℕ) :
    ∫ ω, pA (fordTreeAux α U (n + 1) ω) ∂P = ∫ ω, pA (fordTreeAux α U n ω) ∂P +
      ((2 - α) * ∫ ω, cC (fordTreeAux α U n ω) ∂P -
        (3 - 2 * α) * ∫ ω, pA (fordTreeAux α U n ω) ∂P) / (((n : ℝ) + 2) - α) := by
  have hne := (lv_Tn_sub_pos G n).ne'
  simp only [mean_step G n (drift_A G.hα), aA_Tn G n]
  rw [integral_add (((drift_C G.hα).bm G n).const_mul _).integrable
    (((drift_A G.hα).bm G n).const_mul _).integrable, integral_const_mul, integral_const_mul]
  field_simp
  ring

end Moments5

section Variance

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {U : ℕ → Ω → unitInterval} {α : ℝ}

/-- `Var Cₙ₊₁ ≤ Var Cₙ + 4`. -/
private theorem var_C_step (G : Good P U α) (n : ℕ) :
    ∫ ω, (cC (fordTreeAux α U (n + 1) ω) - ∫ ω', cC (fordTreeAux α U (n + 1) ω') ∂P) ^ 2 ∂P ≤
      ∫ ω, (cC (fordTreeAux α U n ω) - ∫ ω', cC (fordTreeAux α U n ω') ∂P) ^ 2 ∂P + 4 := by
  have hpos := lv_Tn_sub_pos G n
  have hne := hpos.ne'
  set c : ℝ := ∫ ω', cC (fordTreeAux α U n ω') ∂P with hc
  set φ : ℝ := 1 - 2 * (1 - α) / (((n : ℝ) + 2) - α) with hφ
  have key := second_moment_step G n (drift_C G.hα)
    (m := ∫ ω', cC (fordTreeAux α U (n + 1) ω') ∂P)
    (abs_mul_sub_le (drift_C G.hα).growth φ c) fun ω => by
      rw [mean_C G n, aC_Tn G n ω, hφ, ← hc]
      field_simp
      ring
  simp only [mul_pow, integral_const_mul] at key
  have hφ0 : 0 ≤ φ := by
    rw [hφ, sub_nonneg, div_le_one hpos]
    linarith [G.hα.1, Nat.cast_nonneg (α := ℝ) n]
  have hφ1 : φ ≤ 1 := sub_le_self _ (div_nonneg (by linarith [G.hα.2]) hpos.le)
  have hD0 : 0 ≤ ∫ ω, (cC (fordTreeAux α U n ω) - c) ^ 2 ∂P := integral_nonneg fun ω => sq_nonneg _
  exact key.trans (add_le_add_left (mul_le_of_le_one_left hD0 (pow_le_one₀ hφ0 hφ1)) 4)

end Variance

section Variance2

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {U : ℕ → Ω → unitInterval} {α : ℝ}

omit mΩ [IsProbabilityMeasure P] in
private theorem cC_zero (ω : Ω) : cC (fordTreeAux α U 0 ω) = 1 := by
  simp [cC, fordTreeAux, initTree, cherryCount]

omit mΩ [IsProbabilityMeasure P] in
private theorem pA_zero (ω : Ω) : pA (fordTreeAux α U 0 ω) = 0 := by
  simp [pA, fordTreeAux, initTree, pitchforkCount, PlaneTree.leaves]

private theorem var_C_le (G : Good P U α) (n : ℕ) :
    ∫ ω, (cC (fordTreeAux α U n ω) - ∫ ω', cC (fordTreeAux α U n ω') ∂P) ^ 2 ∂P ≤ 4 * n := by
  induction n with
  | zero => simp [cC_zero]
  | succ n ih =>
    have := var_C_step G n
    push_cast
    linarith

private theorem young_aux (x y s : ℝ) (hs : 0 < s) :
    (x + y) ^ 2 ≤ (1 + s) * x ^ 2 + (1 + 1 / s) * y ^ 2 := by
  have h : 0 ≤ (s * x - y) ^ 2 / s := by positivity
  have e : (1 + s) * x ^ 2 + (1 + 1 / s) * y ^ 2 - (x + y) ^ 2 = (s * x - y) ^ 2 / s := by
    field_simp
    ring
  linarith

private theorem coeff_bound (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 3 / 2) :
    (1 + t) * (1 - t) ^ 2 ≤ 1 := by
  nlinarith [mul_nonneg ht0 (sub_nonneg.2 ht1), sq_nonneg t, mul_nonneg ht0 ht0]

end Variance2

section Variance3

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Young's inequality for the second moment of `φ DA + ψ DC`: if `P` is a probability measure,
`DA` and `DC` are bounded measurable real random variables (`BM DA` and `BM DC`) and `t > 0`, then
`E[(φ DA + ψ DC)²] ≤ (1 + t) φ² E[DA²] + (1 + 1 / t) ψ² E[DC²]`. -/
private theorem integral_young {DA DC : Ω → ℝ} (bDA : BM DA) (bDC : BM DC) (φ ψ : ℝ) {t : ℝ}
    (ht : 0 < t) :
    ∫ ω, (φ * DA ω + ψ * DC ω) ^ 2 ∂P ≤
      (1 + t) * φ ^ 2 * ∫ ω, DA ω ^ 2 ∂P + (1 + 1 / t) * ψ ^ 2 * ∫ ω, DC ω ^ 2 ∂P := by
  have bE := (bDA.const_mul φ).add (bDC.const_mul ψ)
  have iA := ((bDA.mul bDA).const_mul ((1 + t) * φ ^ 2)).integrable (P := P)
  have iC := ((bDC.mul bDC).const_mul ((1 + 1 / t) * ψ ^ 2)).integrable (P := P)
  simp only [sq (DA _), sq (DC _), sq (_ + _)]
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add iA iC]
  refine integral_mono (bE.mul bE).integrable (iA.add iC) fun ω => ?_
  linarith [young_aux (φ * DA ω) (ψ * DC ω) t ht]

/-- The coefficients of the pitchfork variance recursion: if `0 ≤ α ≤ 1`, `n` is a natural number,
`0 ≤ IA` and `0 ≤ IC ≤ 4 n`, then with `M = n + 2 - α` and `t = (3 - 2 α) / M`,
`(1 + t) (1 - t)² IA + (1 + 1 / t) ((2 - α) / M)² IC ≤ IA + 32`. -/
private theorem var_coeffs {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) (IA IC : ℝ) (hIA : 0 ≤ IA)
    (hIC : 0 ≤ IC) (hIC4 : IC ≤ 4 * n) :
    (1 + (3 - 2 * α) / (((n : ℝ) + 2) - α)) * (1 - (3 - 2 * α) / (((n : ℝ) + 2) - α)) ^ 2 * IA +
      (1 + 1 / ((3 - 2 * α) / (((n : ℝ) + 2) - α))) *
        ((2 - α) / (((n : ℝ) + 2) - α)) ^ 2 * IC ≤ IA + 32 := by
  have hα0 := hα.1
  have hα1 := hα.2
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hpos : 0 < ((n : ℝ) + 2) - α := by linarith
  have hκ1 : (1 : ℝ) ≤ 3 - 2 * α := by linarith
  have hM1 : (1 : ℝ) ≤ ((n : ℝ) + 2) - α := by linarith
  have hMn : (n : ℝ) ≤ ((n : ℝ) + 2) - α := by linarith
  set M : ℝ := ((n : ℝ) + 2) - α with hM
  have htpos : 0 < (3 - 2 * α) / M := div_pos (by linarith) hpos
  have ht1 : (3 - 2 * α) / M ≤ 3 / 2 := by
    rw [div_le_iff₀ hpos, hM]
    linarith
  have hc1 := coeff_bound _ htpos.le ht1
  have hcoef2 : (1 + 1 / ((3 - 2 * α) / M)) * ((2 - α) / M) ^ 2 * IC ≤ 32 := by
    have h1 : 1 + 1 / ((3 - 2 * α) / M) ≤ 1 + M := by
      rw [one_div_div]
      have : M / (3 - 2 * α) ≤ M := div_le_self (by linarith) hκ1
      linarith
    have h2 : ((2 - α) / M) ^ 2 ≤ 4 / M ^ 2 := by
      rw [div_pow]
      exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
    have h3 : (1 + 1 / ((3 - 2 * α) / M)) * ((2 - α) / M) ^ 2 ≤ (1 + M) * (4 / M ^ 2) :=
      mul_le_mul h1 h2 (by positivity) (by linarith)
    calc (1 + 1 / ((3 - 2 * α) / M)) * ((2 - α) / M) ^ 2 * IC
        ≤ (1 + M) * (4 / M ^ 2) * (4 * M) :=
          mul_le_mul h3 (hIC4.trans (by nlinarith)) hIC (by positivity)
      _ = 16 * (1 + M) / M := by field_simp; ring
      _ ≤ 32 := by rw [div_le_iff₀ hpos]; nlinarith
  nlinarith [mul_nonneg (sub_nonneg.2 hc1) hIA]

end Variance3

section Variance4

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {U : ℕ → Ω → unitInterval} {α : ℝ}

/-- `Var Aₙ₊₁ ≤ Var Aₙ + 36`. -/
private theorem var_A_step (G : Good P U α) (n : ℕ) :
    ∫ ω, (pA (fordTreeAux α U (n + 1) ω) - ∫ ω', pA (fordTreeAux α U (n + 1) ω') ∂P) ^ 2 ∂P ≤
      ∫ ω, (pA (fordTreeAux α U n ω) - ∫ ω', pA (fordTreeAux α U n ω') ∂P) ^ 2 ∂P + 36 := by
  have hpos := lv_Tn_sub_pos G n
  have hne := hpos.ne'
  have dC := drift_C G.hα
  have dA := drift_A G.hα
  have hC4 := var_C_le G n
  set cm : ℝ := ∫ ω', cC (fordTreeAux α U n ω') ∂P with hcm
  set am : ℝ := ∫ ω', pA (fordTreeAux α U n ω') ∂P with ham
  have key := second_moment_step G n dA (m := ∫ ω', pA (fordTreeAux α U (n + 1) ω') ∂P)
    (Θ := fun T => (1 - (3 - 2 * α) / (((n : ℝ) + 2) - α)) * (pA T - am) +
      (2 - α) / (((n : ℝ) + 2) - α) * (cC T - cm))
    (fun T => (abs_add_le _ _).trans ((add_le_add (abs_mul_sub_le dA.growth _ am T)
      (abs_mul_sub_le dC.growth _ cm T)).trans_eq (add_mul _ _ _).symm)) fun ω => by
      rw [mean_A G n, aA_Tn G n ω, ← hcm, ← ham]
      field_simp
      ring
  have hY := integral_young (P := P) ((dA.bm G n).sub (BM.const am))
    ((dC.bm G n).sub (BM.const cm)) (1 - (3 - 2 * α) / (((n : ℝ) + 2) - α))
    ((2 - α) / (((n : ℝ) + 2) - α)) (div_pos (by linarith [G.hα.2] : 0 < 3 - 2 * α) hpos)
  have hco := var_coeffs G.hα n (∫ ω, (pA (fordTreeAux α U n ω) - am) ^ 2 ∂P) _
    (integral_nonneg fun ω => sq_nonneg _) (integral_nonneg fun ω => sq_nonneg _) hC4
  linarith

end Variance4

/-! ### The means: bounded distance from the linear asymptotics -/

/-- A sequence with `d (n + 1) = (1 - t n) d n + t n e n`, for weights `t n ≥ 0`, at most `1` from
`n = 1` on, and bounded `e`, is bounded. -/
private theorem bound_rec (d t e : ℕ → ℝ) (R : ℝ) (ht0 : ∀ n, 0 ≤ t n) (ht1 : ∀ n, t (n + 1) ≤ 1)
    (he : ∀ n, |e n| ≤ R) (h : ∀ n, d (n + 1) = (1 - t n) * d n + t n * e n) :
    ∃ B : ℝ, ∀ n, |d n| ≤ B := by
  have key : ∀ n, |d (n + 1)| ≤ max |d 1| R := by
    intro n
    induction n with
    | zero => exact le_max_left _ _
    | succ n ih =>
      have h1 := sub_nonneg.2 (ht1 n)
      calc |d (n + 1 + 1)| ≤ (1 - t (n + 1)) * |d (n + 1)| + t (n + 1) * |e (n + 1)| := by
            rw [h (n + 1)]
            refine (abs_add_le _ _).trans_eq ?_
            rw [abs_mul, abs_mul, abs_of_nonneg h1, abs_of_nonneg (ht0 _)]
        _ ≤ (1 - t (n + 1)) * max |d 1| R + t (n + 1) * max |d 1| R :=
            add_le_add (mul_le_mul_of_nonneg_left ih h1)
              (mul_le_mul_of_nonneg_left ((he _).trans (le_max_right _ _)) (ht0 _))
        _ = max |d 1| R := by ring
  refine ⟨max |d 0| (max |d 1| R), fun n => ?_⟩
  cases n with
  | zero => exact le_max_left _ _
  | succ n => exact (key n).trans (le_max_right _ _)

private theorem cm_bound {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) (c : ℕ → ℝ)
    (hrec : ∀ n : ℕ, c (n + 1) = c n + (1 - α) * (((n : ℝ) + 2) - 2 * c n) / (((n : ℝ) + 2) - α)) :
    ∃ B : ℝ, ∀ n : ℕ, |c n - fordMu α * ((n : ℝ) + 2)| ≤ B := by
  have hα0 := hα.1
  have hα1 := hα.2
  have hκne : 3 - 2 * α ≠ 0 := by linarith
  have hM : ∀ n : ℕ, 0 < ((n : ℝ) + 2) - α := fun n => by linarith [Nat.cast_nonneg (α := ℝ) n]
  refine bound_rec (fun n => c n - fordMu α * ((n : ℝ) + 2))
    (fun n => 2 * (1 - α) / (((n : ℝ) + 2) - α)) (fun _ => α / (2 * (3 - 2 * α))) _
    (fun n => div_nonneg (by linarith) (hM n).le)
    (fun n => (div_le_one (hM _)).2 (by linarith [Nat.cast_nonneg (α := ℝ) (n + 1)]))
    (fun _ => le_rfl) fun n => ?_
  have hne := (hM n).ne'
  have hμ : fordMu α * (3 - 2 * α) = 1 - α := div_mul_cancel₀ _ hκne
  have hs : 2 * (1 - α) / (((n : ℝ) + 2) - α) * (α / (2 * (3 - 2 * α))) =
      fordMu α * α / (((n : ℝ) + 2) - α) := by
    unfold fordMu
    field_simp
  rw [hs, hrec n]
  push_cast
  field_simp
  linear_combination (-(n : ℝ) - 2) * hμ

private theorem am_bound {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) (c a : ℕ → ℝ) (BC : ℝ)
    (hc : ∀ n : ℕ, |c n - fordMu α * ((n : ℝ) + 2)| ≤ BC)
    (hrec : ∀ n : ℕ, a (n + 1) = a n +
      ((2 - α) * c n - (3 - 2 * α) * a n) / (((n : ℝ) + 2) - α)) :
    ∃ B : ℝ, ∀ n : ℕ, |a n - fordNu α * ((n : ℝ) + 2)| ≤ B := by
  have hα0 := hα.1
  have hα1 := hα.2
  have hκ : 0 < 3 - 2 * α := by linarith
  have hκne : 3 - 2 * α ≠ 0 := hκ.ne'
  have hfix : (2 - α) * fordMu α - (3 - 2 * α) * fordNu α = fordNu α := by
    unfold fordMu fordNu
    field_simp
    ring
  have hM : ∀ n : ℕ, 0 < ((n : ℝ) + 2) - α := fun n => by linarith [Nat.cast_nonneg (α := ℝ) n]
  refine bound_rec (fun n => a n - fordNu α * ((n : ℝ) + 2))
    (fun n => (3 - 2 * α) / (((n : ℝ) + 2) - α))
    (fun n => ((2 - α) * (c n - fordMu α * ((n : ℝ) + 2)) + fordNu α * α) / (3 - 2 * α))
    (((2 - α) * BC + |fordNu α * α|) / (3 - 2 * α)) (fun n => div_nonneg hκ.le (hM n).le)
    (fun n => (div_le_one (hM _)).2 (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]))
    (fun n => ?_) fun n => ?_
  · rw [abs_div, abs_of_pos hκ]
    refine div_le_div_of_nonneg_right ((abs_add_le _ _).trans (add_le_add_left ?_ _)) hκ.le
    rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 2 - α)]
    exact mul_le_mul_of_nonneg_left (hc n) (by linarith)
  · have hne := (hM n).ne'
    rw [hrec n]
    push_cast
    field_simp
    linear_combination (↑n + 2) * hfix

/-! ### From the subsequence of squares to all indices -/

private theorem step_sum_le (y : ℕ → ℝ) (hstep : ∀ n, |y (n + 1) - y n| ≤ 1) (m j : ℕ) :
    |y (m + j) - y m| ≤ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    calc |y (m + (j + 1)) - y m| = |(y (m + j + 1) - y (m + j)) + (y (m + j) - y m)| := by
          rw [← add_assoc]; ring_nf
      _ ≤ |y (m + j + 1) - y (m + j)| + |y (m + j) - y m| := abs_add_le _ _
      _ ≤ 1 + j := add_le_add (hstep _) ih
      _ = ((j + 1 : ℕ) : ℝ) := by push_cast; ring

private theorem interp_squares (y : ℕ → ℝ) (hstep : ∀ n, |y (n + 1) - y n| ≤ 1) (x : ℝ)
    (hsub : Filter.Tendsto (fun k : ℕ => y (k ^ 2) / (((k ^ 2 : ℕ) : ℝ) + 2)) Filter.atTop
      (nhds x)) :
    Filter.Tendsto (fun n : ℕ => y n / ((n : ℝ) + 2)) Filter.atTop (nhds x) := by
  rw [Metric.tendsto_atTop] at hsub ⊢
  intro ε hε
  obtain ⟨K1, hK1⟩ := hsub (ε / 3) (by positivity)
  obtain ⟨K2, hK2⟩ := exists_nat_gt (6 * (1 + |x|) / ε)
  refine ⟨(max K1 K2 + 1) ^ 2, fun n hn => ?_⟩
  obtain ⟨k, hk⟩ : ∃ k, k = Nat.sqrt n := ⟨_, rfl⟩
  have hkK : max K1 K2 + 1 ≤ k := hk ▸ Nat.le_sqrt'.2 hn
  have hk1 : k ≥ K1 := by omega
  have hk2 : (K2 : ℝ) ≤ k := by exact_mod_cast (by omega : K2 ≤ k)
  have hkn : k ^ 2 ≤ n := hk ▸ Nat.sqrt_le' n
  have hnk : n < (k + 1) ^ 2 := hk ▸ Nat.lt_succ_sqrt' n
  have hsub_k := hK1 k hk1
  rw [Real.dist_eq] at hsub_k ⊢
  have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hs2 : (0 : ℝ) < ((k ^ 2 : ℕ) : ℝ) + 2 := by positivity
  have hd := step_sum_le y hstep (k ^ 2) (n - k ^ 2)
  rw [show k ^ 2 + (n - k ^ 2) = n by omega] at hd
  have hnk' : ((n - k ^ 2 : ℕ) : ℝ) ≤ 2 * k := by
    have : n - k ^ 2 ≤ 2 * k := by
      have : (k + 1) ^ 2 = k ^ 2 + 2 * k + 1 := by ring
      omega
    exact_mod_cast this
  have hkn' : ((k ^ 2 : ℕ) : ℝ) ≤ n := by exact_mod_cast hkn
  have hcast : ((n - k ^ 2 : ℕ) : ℝ) = (n : ℝ) - ((k ^ 2 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hkn]
  have hε6 : 6 * (1 + |x|) / ε < k := lt_of_lt_of_le hK2 hk2
  have h6 : 6 * (1 + |x|) < ε * k := by
    rw [div_lt_iff₀ hε] at hε6
    linarith
  have hkpos : (0 : ℝ) < k := by
    have : 0 < 6 * (1 + |x|) / ε := by positivity
    linarith
  -- the estimate at the square
  have h1 : |y (k ^ 2) - x * (((k ^ 2 : ℕ) : ℝ) + 2)| < ε / 3 * (((k ^ 2 : ℕ) : ℝ) + 2) := by
    have : y (k ^ 2) / (((k ^ 2 : ℕ) : ℝ) + 2) - x =
        (y (k ^ 2) - x * (((k ^ 2 : ℕ) : ℝ) + 2)) / (((k ^ 2 : ℕ) : ℝ) + 2) := by
      field_simp
    rw [this, abs_div, abs_of_pos hs2, div_lt_iff₀ hs2] at hsub_k
    exact hsub_k
  obtain ⟨j, hj⟩ : ∃ j : ℝ, j = ((n - k ^ 2 : ℕ) : ℝ) := ⟨_, rfl⟩
  rw [← hj] at hd hnk' hcast
  have hj0 : 0 ≤ j := by rw [hj]; exact Nat.cast_nonneg _
  have hdiff : y n - x * ((n : ℝ) + 2) = (y (k ^ 2) - x * (((k ^ 2 : ℕ) : ℝ) + 2)) +
      (y n - y (k ^ 2)) - x * j := by
    rw [hcast]; ring
  have h4 : (1 + |x|) * (2 * k) < ε / 3 * (k : ℝ) ^ 2 := by nlinarith
  have hk2n : ((k : ℝ)) ^ 2 ≤ n := by exact_mod_cast hkn
  have hmain : |y n - x * ((n : ℝ) + 2)| < ε * ((n : ℝ) + 2) := by
    rw [hdiff]
    calc _ ≤ |y (k ^ 2) - x * (((k ^ 2 : ℕ) : ℝ) + 2)| + |y n - y (k ^ 2)| + |x * j| := by
          refine (abs_sub _ _).trans ?_
          exact add_le_add (abs_add_le _ _) le_rfl
      _ ≤ ε / 3 * (((k ^ 2 : ℕ) : ℝ) + 2) + j + |x| * j := by
          rw [abs_mul, abs_of_nonneg hj0]
          exact add_le_add (add_le_add h1.le hd) le_rfl
      _ ≤ ε / 3 * (((k ^ 2 : ℕ) : ℝ) + 2) + (1 + |x|) * (2 * k) := by
          have := mul_le_mul_of_nonneg_left hnk' (by positivity : (0 : ℝ) ≤ 1 + |x|)
          nlinarith [abs_nonneg x]
      _ < ε * ((n : ℝ) + 2) := by
          push_cast at *
          nlinarith
  rw [show y n / ((n : ℝ) + 2) - x = (y n - x * ((n : ℝ) + 2)) / ((n : ℝ) + 2) by
    field_simp, abs_div, abs_of_pos hn2, div_lt_iff₀ hn2]
  exact hmain

/-! ### The strong law along the squares -/

section SLLN

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private theorem cheb {g : Ω → ℝ} (hg : BM g) {c V : ℝ} (hc : 0 < c)
    (hV : ∫ ω, g ω ^ 2 ∂P ≤ V) : P {ω | c ^ 2 ≤ g ω ^ 2} ≤ ENNReal.ofReal (V / c ^ 2) := by
  have e : (fun ω => g ω ^ 2) = fun ω => g ω * g ω := by funext ω; ring
  have hint : Integrable (fun ω => g ω ^ 2) P := by rw [e]; exact (hg.mul hg).integrable
  have h := mul_meas_ge_le_integral_of_nonneg (μ := P) (f := fun ω => g ω ^ 2)
    (ae_of_all _ fun ω => sq_nonneg _) hint (c ^ 2)
  have h2 : P.real {ω | c ^ 2 ≤ g ω ^ 2} ≤ V / c ^ 2 := by
    rw [le_div_iff₀ (pow_pos hc 2)]
    linarith
  rw [← ofReal_measureReal (μ := P) (s := {ω | c ^ 2 ≤ g ω ^ 2})]
  exact ENNReal.ofReal_le_ofReal h2

private theorem slln_eps (X : ℕ → Ω → ℝ) (hX : ∀ n, BM (X n)) (x B K : ℝ)
    (hmean : ∀ n : ℕ, |∫ ω, X n ω ∂P - x * ((n : ℝ) + 2)| ≤ B)
    (hvar : ∀ n : ℕ, ∫ ω, (X n ω - ∫ ω', X n ω' ∂P) ^ 2 ∂P ≤ K * n) (ε : ℝ) (hε : 0 < ε) :
    ∀ᵐ ω ∂P, ∀ᶠ k : ℕ in Filter.atTop,
      |X (k ^ 2) ω - x * (((k ^ 2 : ℕ) : ℝ) + 2)| < ε * (((k ^ 2 : ℕ) : ℝ) + 2) := by
  have hK : 0 ≤ K := by
    have := hvar 1
    have h0 : 0 ≤ ∫ ω, (X 1 ω - ∫ ω', X 1 ω' ∂P) ^ 2 ∂P :=
      integral_nonneg fun ω => sq_nonneg _
    simpa using h0.trans this
  set A : ℕ → Set Ω := fun k => {ω | ((ε / 2) * (((k ^ 2 : ℕ) : ℝ) + 2)) ^ 2 ≤
    (X (k ^ 2) ω - ∫ ω', X (k ^ 2) ω' ∂P) ^ 2} with hA
  set b : ℕ → ℝ := fun k => (4 * K / ε ^ 2) * (2 / ((k : ℝ) + 1) ^ 2) with hb
  have hbnn : ∀ k, 0 ≤ b k := fun k => by simp only [hb]; positivity
  have hbsum : Summable b := by
    have h1 : Summable (fun k : ℕ => 1 / ((k : ℝ)) ^ 2) :=
      Real.summable_one_div_nat_pow.2 (by norm_num)
    have h2 : Summable (fun k : ℕ => 1 / ((k + 1 : ℕ) : ℝ) ^ 2) :=
      (summable_nat_add_iff 1).2 h1
    have h3 := (h2.mul_left (4 * K / ε ^ 2 * 2))
    refine h3.congr fun k => ?_
    simp only [hb]
    push_cast
    ring
  have hAk : ∀ k, P (A k) ≤ ENNReal.ofReal (b k) := by
    intro k
    have hc : 0 < (ε / 2) * (((k ^ 2 : ℕ) : ℝ) + 2) := by positivity
    have hg : BM (fun ω => X (k ^ 2) ω - ∫ ω', X (k ^ 2) ω' ∂P) := (hX _).sub (BM.const _)
    refine (cheb hg hc (hvar (k ^ 2))).trans (ENNReal.ofReal_le_ofReal ?_)
    simp only [hb]
    rw [div_le_iff₀ (by positivity)]
    push_cast
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have : (K * (k : ℝ) ^ 2) ≤ 4 * K / ε ^ 2 * (2 / ((k : ℝ) + 1) ^ 2) *
        ((ε / 2 * ((k : ℝ) ^ 2 + 2)) ^ 2) := by
      have hk1 : (0 : ℝ) < ((k : ℝ) + 1) ^ 2 := by positivity
      have h1 : (k : ℝ) ^ 2 * ((k : ℝ) + 1) ^ 2 ≤ 2 * ((k : ℝ) ^ 2 + 2) ^ 2 := by
        nlinarith [sq_nonneg ((k : ℝ) - 1), sq_nonneg ((k : ℝ) ^ 2 - 1), mul_nonneg hk0 hk0]
      have e : 4 * K / ε ^ 2 * (2 / ((k : ℝ) + 1) ^ 2) * ((ε / 2 * ((k : ℝ) ^ 2 + 2)) ^ 2) =
          K * (2 * ((k : ℝ) ^ 2 + 2) ^ 2) / ((k : ℝ) + 1) ^ 2 := by
        field_simp
        ring
      rw [e, le_div_iff₀ hk1]
      nlinarith [mul_le_mul_of_nonneg_left h1 hK]
    exact this
  have hsum : ∑' k, P (A k) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum fun k => hAk k)
    rw [← ENNReal.ofReal_tsum_of_nonneg hbnn hbsum]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_eventually_notMem hsum] with ω hω
  filter_upwards [hω, Filter.eventually_atTop.2 ⟨⌈2 * B / ε⌉₊, fun k hk => hk⟩] with k hk hk2
  have hs : (0 : ℝ) < ((k ^ 2 : ℕ) : ℝ) + 2 := by positivity
  simp only [hA, Set.mem_ofPred_eq, not_le] at hk
  have h1 : |X (k ^ 2) ω - ∫ ω', X (k ^ 2) ω' ∂P| < ε / 2 * (((k ^ 2 : ℕ) : ℝ) + 2) :=
    abs_lt_of_sq_lt_sq hk (by positivity)
  have h2 := hmean (k ^ 2)
  have h3 : 2 * B / ε ≤ (k : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hk2)
  have h4 : B ≤ ε / 2 * (((k ^ 2 : ℕ) : ℝ) + 2) := by
    have : (k : ℝ) ≤ ((k ^ 2 : ℕ) : ℝ) + 2 := by
      have : k ≤ k ^ 2 + 2 := by nlinarith
      exact_mod_cast this.trans (by omega)
    rw [div_le_iff₀ hε] at h3
    nlinarith
  calc |X (k ^ 2) ω - x * (((k ^ 2 : ℕ) : ℝ) + 2)|
      = |(X (k ^ 2) ω - ∫ ω', X (k ^ 2) ω' ∂P) + (∫ ω', X (k ^ 2) ω' ∂P -
          x * (((k ^ 2 : ℕ) : ℝ) + 2))| := by ring_nf
    _ ≤ |X (k ^ 2) ω - ∫ ω', X (k ^ 2) ω' ∂P| + |∫ ω', X (k ^ 2) ω' ∂P -
          x * (((k ^ 2 : ℕ) : ℝ) + 2)| := abs_add_le _ _
    _ < ε * (((k ^ 2 : ℕ) : ℝ) + 2) := by nlinarith


private theorem slln_squares (X : ℕ → Ω → ℝ) (hX : ∀ n, BM (X n)) (x B K : ℝ)
    (hmean : ∀ n : ℕ, |∫ ω, X n ω ∂P - x * ((n : ℝ) + 2)| ≤ B)
    (hvar : ∀ n : ℕ, ∫ ω, (X n ω - ∫ ω', X n ω' ∂P) ^ 2 ∂P ≤ K * n) :
    ∀ᵐ ω ∂P, Filter.Tendsto (fun k : ℕ => X (k ^ 2) ω / (((k ^ 2 : ℕ) : ℝ) + 2)) Filter.atTop
      (nhds x) := by
  have hall : ∀ᵐ ω ∂P, ∀ j : ℕ, ∀ᶠ k : ℕ in Filter.atTop,
      |X (k ^ 2) ω - x * (((k ^ 2 : ℕ) : ℝ) + 2)| < (1 / ((j : ℝ) + 1)) * (((k ^ 2 : ℕ) : ℝ) + 2) :=
    ae_all_iff.2 fun j => slln_eps X hX x B K hmean hvar _ (by positivity)
  filter_upwards [hall] with ω hω
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε
  obtain ⟨k0, hk0⟩ := Filter.eventually_atTop.1 (hω j)
  refine ⟨k0, fun k hk => ?_⟩
  have hs : (0 : ℝ) < ((k ^ 2 : ℕ) : ℝ) + 2 := by positivity
  have := hk0 k hk
  rw [Real.dist_eq, show X (k ^ 2) ω / (((k ^ 2 : ℕ) : ℝ) + 2) - x =
    (X (k ^ 2) ω - x * (((k ^ 2 : ℕ) : ℝ) + 2)) / (((k ^ 2 : ℕ) : ℝ) + 2) by field_simp,
    abs_div, abs_of_pos hs, div_lt_iff₀ hs]
  calc _ < 1 / ((j : ℝ) + 1) * (((k ^ 2 : ℕ) : ℝ) + 2) := this
    _ < ε * (((k ^ 2 : ℕ) : ℝ) + 2) := mul_lt_mul_of_pos_right hj hs

end SLLN

/-! ### The strong laws for the two counts -/

section Main

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {U : ℕ → Ω → unitInterval} {α : ℝ}

private theorem var_A_le (G : Good P U α) (n : ℕ) :
    ∫ ω, (pA (fordTreeAux α U n ω) - ∫ ω', pA (fordTreeAux α U n ω') ∂P) ^ 2 ∂P ≤ 36 * n := by
  induction n with
  | zero => simp [pA_zero]
  | succ n ih =>
    have := var_A_step G n
    push_cast
    linarith

private theorem cC_mean_bound (G : Good P U α) :
    ∃ B : ℝ, ∀ n : ℕ, |∫ ω, cC (fordTreeAux α U n ω) ∂P - fordMu α * ((n : ℝ) + 2)| ≤ B :=
  cm_bound G.hα (fun n => ∫ ω, cC (fordTreeAux α U n ω) ∂P) (mean_C G)

/-- Almost surely `Cₙ / (n + 2) → μ` and `Aₙ / (n + 2) → ν`, for the process built from a
measurable noise satisfying `Good`. -/
private theorem main_aux (G : Good P U α) :
    (∀ᵐ ω ∂P, Filter.Tendsto (fun n : ℕ => cC (fordTreeAux α U n ω) / ((n : ℝ) + 2))
      Filter.atTop (nhds (fordMu α))) ∧
    (∀ᵐ ω ∂P, Filter.Tendsto (fun n : ℕ => pA (fordTreeAux α U n ω) / ((n : ℝ) + 2))
      Filter.atTop (nhds (fordNu α))) := by
  obtain ⟨BC, hBC⟩ := cC_mean_bound G
  obtain ⟨BA, hBA⟩ := am_bound G.hα (fun n => ∫ ω, cC (fordTreeAux α U n ω) ∂P)
    (fun n => ∫ ω, pA (fordTreeAux α U n ω) ∂P) BC hBC (mean_A G)
  constructor
  · have h := slln_squares (P := P) (fun n ω => cC (fordTreeAux α U n ω)) ((drift_C G.hα).bm G)
      (fordMu α) BC 4 hBC (fun n => by simpa using var_C_le G n)
    filter_upwards [h] with ω hω
    exact interp_squares (fun n => cC (fordTreeAux α U n ω))
      (fun n => (drift_C G.hα).abs_step_le n ω) _ hω
  · have h := slln_squares (P := P) (fun n ω => pA (fordTreeAux α U n ω)) ((drift_A G.hα).bm G)
      (fordNu α) BA 36 hBA (fun n => var_A_le G n)
    filter_upwards [h] with ω hω
    exact interp_squares (fun n => pA (fordTreeAux α U n ω))
      (fun n => (drift_A G.hα).abs_step_le n ω) _ hω

end Main

/-! ### Passing from a measurable modification of the noise to the given noise -/

private theorem fordTreeAux_congr {Ω : Type*} {U U' : ℕ → Ω → unitInterval} (α : ℝ) (ω : Ω)
    (h : ∀ n, U' n ω = U n ω) (n : ℕ) : fordTreeAux α U' n ω = fordTreeAux α U n ω := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [fordTreeAux, ih, h]

private theorem exists_good {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {U : ℕ → Ω → unitInterval} (hU : iIndepFun U P)
    (hunif : ∀ n, HasLaw (U n) volume P) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    ∃ U' : ℕ → Ω → unitInterval, Good P U' α ∧ ∀ᵐ ω ∂P, ∀ n, U' n ω = U n ω := by
  refine ⟨fun n => (hunif n).aemeasurable.mk (U n), ⟨?_, ?_, ?_, hα⟩, ?_⟩
  · intro n
    exact (hunif n).aemeasurable.measurable_mk
  · exact hU.congr fun n => (hunif n).aemeasurable.ae_eq_mk
  · intro n
    exact ((hunif n).congr (hunif n).aemeasurable.ae_eq_mk.symm).map_eq
  · refine ae_all_iff.2 fun n => ?_
    filter_upwards [(hunif n).aemeasurable.ae_eq_mk] with ω h
    exact h.symm

private theorem tendsto_of_aux {Ω : Type*} {U : ℕ → Ω → unitInterval} (α : ℝ) (ω : Ω)
    (F : PlaneTree ℕ → ℕ) (x : ℝ)
    (h : Filter.Tendsto (fun n : ℕ => (F (fordTreeAux α U n ω) : ℝ) / ((n : ℝ) + 2))
      Filter.atTop (nhds x)) :
    Filter.Tendsto (fun n : ℕ => (F (fordTree α U n ω) : ℝ) / (n : ℝ)) Filter.atTop (nhds x) := by
  refine (Filter.tendsto_add_atTop_iff_nat 2).1 ?_
  refine h.congr fun n => ?_
  simp [fordTree]

/-! ### The theorems -/

open MeasureTheory ProbabilityTheory Filter Topology

/-- **Cherry density under Ford's alpha model.** For `α ∈ [0, 1]`, with `Cₙ` the cherry count of
the Ford tree `Tₙ` built from i.i.d. uniform noise, `Cₙ / n → μ` almost surely, where
`μ = (1 - α) / (3 - 2 * α)`.

Source: Gursharn Kaur, Kwok Pui Choi and Taoyang Wu, "Distributions of cherries
and pitchforks for the Ford model", Theoretical Population Biology 149 (2023),
27–38, https://doi.org/10.1016/j.tpb.2022.12.002; numbering as in
arXiv:2110.02850: Theorem 3.2, the second coordinate `μ` of the almost sure limit `(ν, μ)`. The
proof here is a direct second-moment argument, not the source's urn argument. -/
public theorem ford_alpha_cherry_density {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (U : ℕ → Ω → unitInterval)
    (hU : iIndepFun U P) (hunif : ∀ n, HasLaw (U n) volume P)
    (α : ℝ) (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => (cherryCount (fordTree α U n ω) : ℝ) / (n : ℝ))
      atTop (𝓝 (fordMu α)) := by
  obtain ⟨U', G, hae⟩ := exists_good hU hunif hα
  filter_upwards [(main_aux G).1, hae] with ω h1 h2
  have h3 : ∀ n, fordTreeAux α U' n ω = fordTreeAux α U n ω := fordTreeAux_congr α ω h2
  simp only [h3] at h1
  exact tendsto_of_aux α ω cherryCount _ h1

end Domains.Biology.FordAlphaCherryPitchfork

namespace WantedExt.Biology.FordAlphaCherryPitchforkWanted

open MeasureTheory ProbabilityTheory Filter Topology
open Domains.Biology.Phylogenetics.FordAlphaModel
open Domains.Biology.FordAlphaCherryPitchfork

/-- **Pitchfork density under Ford's alpha model.** For `α ∈ [0, 1]`, with `Aₙ` the
pitchfork count of the Ford tree `Tₙ` built from i.i.d. uniform noise, `Aₙ / n → ν`
almost surely, where `ν = (1 - α) / (2 * (3 - 2 * α))` decreases strictly on `[0, 1]`
from `1 / 6` (Yule) to `0` (comb).

Source: Gursharn Kaur, Kwok Pui Choi and Taoyang Wu, "Distributions of cherries
and pitchforks for the Ford model", Theoretical Population Biology 149 (2023),
27–38, https://doi.org/10.1016/j.tpb.2022.12.002; numbering as in
arXiv:2110.02850: Corollary 3.3 (ii). -/
public theorem ford_alpha_pitchfork_density {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (U : ℕ → Ω → unitInterval)
    (hU : iIndepFun U P) (hunif : ∀ n, HasLaw (U n) volume P)
    (α : ℝ) (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    ((∀ᵐ ω ∂P, Tendsto
        (fun n : ℕ => (pitchforkCount (fordTree α U n ω) : ℝ) / (n : ℝ))
        atTop (𝓝 (fordNu α))) ∧
      StrictAntiOn fordNu (Set.Icc (0 : ℝ) 1) ∧ fordNu 0 = 1 / 6 ∧ fordNu 1 = 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨U', G, hae⟩ := exists_good hU hunif hα
    filter_upwards [(main_aux G).2, hae] with ω h1 h2
    have h3 : ∀ n, fordTreeAux α U' n ω = fordTreeAux α U n ω := fordTreeAux_congr α ω h2
    simp only [h3] at h1
    exact tendsto_of_aux α ω pitchforkCount _ h1
  · intro a ha b hb hab
    have ha1 := ha.2
    have hb1 := hb.2
    unfold fordNu
    rw [div_lt_div_iff₀ (by linarith [hb.1, hb.2]) (by linarith [ha.1, ha.2])]
    nlinarith
  · unfold fordNu
    norm_num
  · unfold fordNu
    norm_num

end WantedExt.Biology.FordAlphaCherryPitchforkWanted
