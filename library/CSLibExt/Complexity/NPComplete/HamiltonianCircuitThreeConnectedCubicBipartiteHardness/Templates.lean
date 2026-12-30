/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.HamiltonianCircuitThreeConnectedCubicBipartiteHardness.Cubic
public import CSLibExt.Complexity.NPComplete.HamiltonianCircuitThreeConnectedCubicBipartiteHardness.Ports
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Range

/-!
# Two equal-size templates for white vertices

Labels 2 through 66 form the white fragment. Its three contacts are in the larger
color class. The unrestricted graph is a path with antipodal chords, obtained from
the even cycle with these chords by removing vertex 1.
-/

namespace MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitThreeConnectedCubicBipartite

namespace Fragment

/-- The color of the contacts, with the opposite color denoted by `false`. -/
@[expose] public def positive (ban : Bool) (p : ℕ) : Bool :=
  if ban ∧ p ≤ 33 then decide (p % 2 = 1) else decide (p % 2 = 0)

/-- Membership in a fragment. -/
@[expose] public def inside (p : ℕ) : Prop := 2 ≤ p ∧ p ≤ 66

/-- Each index below three selects a valid label of positive color. -/
public theorem terminal_mem (ban : Bool) {c : ℕ} (hc : c < 3) :
    inside (terminal ban c) ∧ positive ban (terminal ban c) = true := by
  have : c = 0 ∨ c = 1 ∨ c = 2 := by omega
  rcases this with rfl | rfl | rfl <;> cases ban <;> unfold inside <;> decide

/-- The three contacts have distinct labels. -/
public theorem terminal_inj {ban : Bool} {c d : ℕ} (hc : c < 3) (hd : d < 3)
    (e : terminal ban c = terminal ban d) : c = d := by
  cases ban <;> simp only [terminal, Bool.false_eq_true, ↓reduceIte] at e <;>
    split_ifs at e <;> omega

/-- Internal edges are symmetric. -/
public theorem internal_symm {ban : Bool} {i j : ℕ} (h : internal ban i j) : internal ban j i := by
  cases ban with
  | false => simp only [internal, Bool.false_eq_true, ↓reduceIte] at h ⊢; omega
  | true =>
    change DoubleStep i j at h
    change DoubleStep j i
    rcases h with ⟨hu, hv, h⟩ | ⟨hu, hv, h⟩ | h | h | h | h
    · exact .inl ⟨hv, hu, h.2, h.1⟩
    · exact .inr (.inl ⟨hv, hu, h.2, h.1⟩)
    all_goals exact .inr (.inr (by omega))

/-- Internal adjacency is decidable from the fixed template and the two labels. -/
public instance instDecInternal (ban : Bool) : DecidableRel (internal ban) := fun i j => by
  cases ban <;> simp only [internal, Bool.false_eq_true, ↓reduceIte] <;>
    first | infer_instance | (unfold DoubleStep Step; infer_instance)

set_option maxHeartbeats 2000000 in
-- The finite check covers all 65 by 65 pairs for the two-copy fragment.
/-- All internal edges between fragment labels join opposite colors. -/
public theorem internal_color {ban : Bool} {i j : ℕ} (hi : inside i) (hj : inside j)
    (h : internal ban i j) : positive ban i ≠ positive ban j := by
  unfold inside at hi hj
  cases ban with
  | false =>
    simp only [internal, positive, Bool.false_eq_true, false_and, ↓reduceIte] at h ⊢
    intro eq
    have eq' := decide_eq_decide.mp eq
    omega
  | true =>
    have check : ∀ a b : Fin 65, internal true (a.val + 2) (b.val + 2) →
        positive true (a.val + 2) ≠ positive true (b.val + 2) := by decide +kernel
    specialize check ⟨i - 2, by omega⟩ ⟨j - 2, by omega⟩
    simp only [Nat.sub_add_cancel hi.1, Nat.sub_add_cancel hj.1] at check
    exact check h

/-- Both fragments have one more positive vertex than negative vertex. -/
public theorem surplus (ban : Bool) :
    ((List.range' 2 65).map fun p => if positive ban p then (1 : ℤ) else -1).sum = 1 := by
  cases ban <;> decide +kernel

/-- The output labels enumerate the fragment without repetitions. -/
public theorem labels : Lists inside (List.range' 2 65) := by
  refine ⟨List.nodup_range' _, fun i => ?_⟩
  simp only [List.mem_range', Nat.one_mul, inside]
  exact ⟨by rintro ⟨x, hx, rfl⟩; omega, fun h => ⟨i - 2, by omega, by omega⟩⟩

/-- Each pair of distinct terminals allowed by the lock has a spanning path. -/
public theorem passage {ban : Bool} {c d : ℕ} (hc : c < 3) (hd : d < 3) (hne : c ≠ d)
    (h₁ : ¬ (ban = true ∧ c = 2)) (h₂ : ¬ (ban = true ∧ d = 2)) :
    ∃ p : List ℕ, Lists inside p ∧ p.IsChain (internal ban) ∧
      p.head? = some (terminal ban c) ∧ p.getLast? = some (terminal ban d) := by
  let P (u v : ℕ) := ∃ p : List ℕ, Lists inside p ∧ p.IsChain (internal ban) ∧
      p.head? = some (terminal ban u) ∧ p.getLast? = some (terminal ban v)
  have rev {u v} (h : P u v) : P v u := by
    obtain ⟨p, hp, h, hu, hv⟩ := h
    refine ⟨p.reverse, ⟨List.nodup_reverse.mpr hp.1, by simpa using hp.2⟩,
      List.isChain_reverse.mpr (h.imp fun _ _ he => internal_symm he), by simpa using hv,
      by simpa using hu⟩
  have forward (u v : ℕ) (hu : u < 3) (hv : v < 3) (h : u < v)
      (hl : ¬ (ban = true ∧ v = 2)) : P u v := by
    unfold P
    cases ban with
    | true =>
      have : u = 0 ∧ v = 1 := by simp only [true_and] at hl; omega
      obtain ⟨rfl, rfl⟩ := this
      obtain ⟨p, hd, he, hm, hs, ht⟩ := (terminal_pair (s := 33) (t := 66) (.inl rfl)
        (.inr rfl) (by decide)).mpr rfl
      exact ⟨p, ⟨hd, hm⟩, he, hs, ht⟩
    | false =>
      have list {p} (hp : List.Perm p (List.range' 2 65)) : Lists inside p :=
        ⟨hp.nodup_iff.mpr labels.1, fun i => hp.mem_iff.trans (labels.2 i)⟩
      have : (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 2) := by omega
      rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨_, labels, by decide +kernel, rfl, by decide +kernel⟩
      · refine ⟨List.range' 2 32 ++ (List.range' 34 33).reverse, list ?_,
          by decide +kernel, rfl, by decide +kernel⟩
        exact (List.reverse_perm _).append_left _
      · refine ⟨(List.range' 35 32).reverse ++ List.range' 2 33, list ?_,
          by decide +kernel, by decide +kernel, by decide +kernel⟩
        exact List.perm_append_comm.trans ((List.reverse_perm _).append_left _)
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact forward c d hc hd h h₂
  · exact rev (forward d c hd hc h h₁)

end Fragment

end MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitThreeConnectedCubicBipartite
