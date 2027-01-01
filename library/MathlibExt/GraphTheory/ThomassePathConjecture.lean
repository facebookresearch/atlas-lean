/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Lattice.Nat
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.SuccPred
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Counterexamples to Thomassé's path bound

For girth `n + 4`, take `d + 2` towers. Each has a single root at level zero and `d + 1`
vertices at every level from one to `n + 1`. Arcs go up one level in the same tower, or from
the top to the root of any other tower. Tower zero also allows such exits from every positive
level. Thus a shortest cycle takes two steps through tower zero and `n + 2` through another.

A path can enter each tower at its root at most once. Even allowing an initial climb before
the first root, this saves enough steps to contradict the bound when `d = 2 * n + 3`.

Problem statement adapted from the UnsolvedMath dataset (ulamai/UnsolvedMath v1.8.0, record
UM-20001079, `AIM-COMBINATORICS-0204`), CC BY 4.0 (not read; unverified). Original problem:
B. Sullivan, *A summary of problems and results related to the Caccetta-Häggkvist conjecture*,
AIM workshop problem list, https://aimath.org/WWN/caccetta/caccetta.pdf, Conjecture 6.34
(Thomassé) (not read; unverified).
-/

public section

namespace MathlibExt.GraphTheory.ThomassePathConjectureAIMCombinatoricsProblem204Wanted

/-- The digraph `G` has a directed cycle through `m + 1` distinct vertices: an injective
`c : Fin (m + 1) → V` with an arc from `c i` to `c (i + 1)` for every `i`, indices taken mod
`m + 1`. For `m = 0` this is a loop, for `m = 1` a pair of opposite arcs. -/
@[expose] def HasDirCycle {V : Type} (G : Digraph V) (m : ℕ) : Prop :=
  ∃ c : Fin (m + 1) → V, Function.Injective c ∧ ∀ i : Fin (m + 1), G.Adj (c i) (c (i + 1))

/-- The digraph `G` has girth `g`: it has a directed cycle with `g` vertices (so `g ≥ 1`) and no
directed cycle with fewer vertices. -/
@[expose] def HasGirth {V : Type} (G : Digraph V) (g : ℕ) : Prop :=
  1 ≤ g ∧ HasDirCycle G (g - 1) ∧ ∀ m : ℕ, m + 1 < g → ¬ HasDirCycle G m

/-- The digraph `G` has a directed path with `l` arcs: distinct vertices `p 0, …, p l` with an arc
from `p i` to `p (i + 1)` for every `i < l`. -/
@[expose] def HasDirPath {V : Type} (G : Digraph V) (l : ℕ) : Prop :=
  ∃ p : Fin (l + 1) → V, Function.Injective p ∧ ∀ i : Fin l, G.Adj (p i.castSucc) (p i.succ)

/-- Thomassé's path bound for girth `g`: every finite digraph `G` of girth `g` has a directed path
with `δ⁺ (g - 1)` arcs, where `δ⁺ = min_v |{w | v → w}|` is its minimum out-degree. -/
@[expose] def ThomasseBoundForGirth (g : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] (G : Digraph V), HasGirth G g →
    HasDirPath G ((⨅ v : V, {w : V | G.Adj v w}.ncard) * (g - 1))

/-- The proposition that Thomassé's path bound holds at some girth `g ≥ 4`. -/
@[expose] def thomassePathBoundForSomeGirthAtLeastFour : Prop :=
  ∃ g : ℕ, 4 ≤ g ∧ ThomasseBoundForGirth g

open Finset

private abbrev Vertex (n d : ℕ) :=
  {v : Fin (d + 2) × Fin (n + 2) × Fin (d + 1) // v.2.1 = 0 → v.2.2 = 0}

variable {n d : ℕ}

private def tower (v : Vertex n d) : Fin (d + 2) := v.val.1

private def level (v : Vertex n d) : ℕ := v.val.2.1.val

private def cost (n : ℕ) (r : Fin (d + 2)) : ℕ := if r = 0 then 2 else n + 2

private def towerGraph (n d : ℕ) : Digraph (Vertex n d) where
  Adj v w := tower v = tower w ∧ level w = level v + 1 ∨
    tower v ≠ tower w ∧ level w = 0 ∧ cost n (tower v) ≤ level v + 1

private lemma outDegreeBound (v : Vertex n d) :
    d + 1 ≤ {w | (towerGraph n d).Adj v w}.ncard := by
  have h : ∃ f : Fin (d + 1) → Vertex n d, Function.Injective f ∧
      ∀ i, (towerGraph n d).Adj v (f i) := by
    by_cases htop : level v + 1 < n + 2
    · let k : Fin (n + 2) := ⟨level v + 1, htop⟩
      have hk : k ≠ 0 := Fin.ne_of_val_ne (Nat.succ_ne_zero _)
      refine ⟨fun i ↦ ⟨(tower v, k, i), fun h ↦ (hk h).elim⟩, ?_, fun i ↦ Or.inl ⟨rfl, rfl⟩⟩
      exact fun _ _ h ↦ congrArg (fun w : Vertex n d ↦ w.val.2.2) h
    · refine ⟨fun i ↦ ⟨((tower v).succAbove i, 0, 0), fun _ ↦ rfl⟩, ?_, ?_⟩
      · exact fun _ _ h ↦ Fin.succAbove_right_injective (congrArg tower h)
      · intro i
        exact Or.inr ⟨Fin.ne_succAbove _ _, rfl, by unfold cost; split <;> omega⟩
  obtain ⟨f, hf, ha⟩ := h
  simpa using Set.ncard_le_ncard_of_injOn (s := Set.univ)
    (t := {w | (towerGraph n d).Adj v w}) f (fun i _ ↦ ha i) hf.injOn

-- Visit the first two levels of tower zero, then all levels of tower one.
private lemma girthCycle (n d : ℕ) : HasDirCycle (towerGraph n d) (n + 3) := by
  let c (i : Fin (n + 4)) : Vertex n d :=
    ⟨(if i.val < 2 then 0 else 1, ⟨if i.val < 2 then i.val else i.val - 2, by split <;> omega⟩,
      0), fun _ ↦ rfl⟩
  have h01 : (0 : Fin (d + 2)) ≠ 1 := zero_ne_one
  have hlast : (Fin.last (n + 3)).val = n + 3 := rfl
  refine ⟨c, ?_, ?_⟩
  · intro i j h
    have ht := congrArg tower h
    have hl := congrArg level h
    simp only [tower, level, c] at ht hl
    apply Fin.ext
    split_ifs at ht hl <;> omega
  · intro i
    simp only [towerGraph, cost, tower, level, c, Fin.val_add_one]
    split_ifs <;> omega

-- An edge entering tower r from another tower loses at least n + 4 units relative to
-- the usual one-step increase, if we credit vertices outside r with the cost of leaving r.
private lemma cycleBound {m : ℕ} (h : HasDirCycle (towerGraph n d) m) : n + 4 ≤ m + 1 := by
  obtain ⟨c, _, ha⟩ := h
  obtain ⟨j, _, hj⟩ := exists_max_image univ (fun i ↦ level (c i)) univ_nonempty
  have hdrop := hj (j + 1) (mem_univ _)
  let r := tower (c (j + 1))
  let f (v : Vertex n d) := level v + if tower v = r then 0 else cost n r
  have step (i : Fin (m + 1)) :
      f (c (i + 1)) + (if i = j then n + 4 else 0) ≤ f (c i) + 1 := by
    rcases ha i with ⟨he, hl⟩ | ⟨hne, hl, hc⟩
    · have hij : i ≠ j := by rintro rfl; omega
      simp only [f, he, hl, ite_eq_right hij]
      omega
    · by_cases hij : i = j
      · subst i
        change tower (c j) ≠ r at hne
        simp only [f, ite_eq_left (show tower (c (j + 1)) = r from rfl), ite_eq_right hne,
          ite_true, hl]
        unfold cost at hc ⊢
        split_ifs at hc ⊢ <;> omega
      · simp only [f, hl, ite_eq_right hij]
        by_cases hi : tower (c i) = r
        · rw [hi] at hc ⊢
          split_ifs <;> omega
        · rw [ite_eq_right hi]
          split <;> omega
  have hs := sum_le_sum (s := univ) (fun i _ ↦ step i)
  have hr := Equiv.sum_comp (finRotate (m + 1)) (fun i ↦ f (c i))
  simp only [finRotate_apply] at hr
  simpa [sum_add_distrib, hr] using hs

private lemma pathLengthBound {l : ℕ} (h : HasDirPath (towerGraph n d) l) :
    l ≤ (d + 2) * (n + 2) + (n + 1) := by
  obtain ⟨p, hp, ha⟩ := h
  let roots := univ.filter (fun i : Fin l ↦ level (p i.succ) = 0)
  have hroots : roots.card ≤ d + 2 := by
    rw [← Fintype.card_fin (d + 2), ← card_univ]
    refine card_le_card_of_injOn (fun i : Fin l ↦ tower (p i.succ)) (by simp [Set.MapsTo]) ?_
    intro i hi j hj he
    have hi' : (p i.succ).val.2.1 = 0 := Fin.ext (mem_filter.mp hi).2
    have hj' : (p j.succ).val.2.1 = 0 := Fin.ext (mem_filter.mp hj).2
    apply Fin.succ_injective l
    apply hp
    exact Subtype.ext (Prod.ext he (Prod.ext (hi'.trans hj'.symm)
      (((p i.succ).property hi').trans ((p j.succ).property hj').symm)))
  -- Each step increases the level by one except for the bounded losses at root visits.
  have step (i : Fin l) : level (p i.castSucc) + 1 ≤
      level (p i.succ) + (if level (p i.succ) = 0 then n + 2 else 0) := by
    have htop : level (p i.castSucc) < n + 2 := (p i.castSucc).val.2.1.isLt
    rcases ha i with ⟨_, h⟩ | ⟨_, h, _⟩ <;> split <;> omega
  have hs := sum_le_sum (s := univ) (fun i _ ↦ step i)
  rw [sum_add_distrib, sum_add_distrib, ← sum_filter] at hs
  simp only [sum_const, smul_eq_mul, card_univ, Fintype.card_fin, mul_one] at hs
  have ht := (Fin.sum_univ_castSucc (fun i ↦ level (p i))).symm.trans
    (Fin.sum_univ_succ (fun i ↦ level (p i)))
  have hend : level (p (Fin.last l)) < n + 2 := (p (Fin.last l)).val.2.1.isLt
  have hmul := Nat.mul_le_mul_right (n + 2) hroots
  unfold roots at hmul
  omega

/-- For every `g ≥ 4` there is a finite digraph of girth `g` with no directed path of length
`δ⁺ (g - 1)`, where `δ⁺` is the minimum out-degree.

Source: [B. Sullivan, *A summary of problems and results related to the Caccetta-Häggkvist
conjecture* (Conjecture 6.34, Thomassé)][sullivanCaccetta] (not read; unverified).
For the refutation, see [Y. Cheng and P. Keevash, *On the length of directed paths in digraphs*
(abstract and Proposition 2)][chengKeevash2024paths] (not read; unverified); for even girth,
see [Y. Bai and Y. Manoussakis, *On the number of vertex-disjoint cycles in digraphs*
(pp. 2444–2451)][baiManoussakis2019cycles] (not read; unverified). -/
theorem thomassePathBoundForSomeGirthAtLeastFour_refuted :
    ¬ thomassePathBoundForSomeGirthAtLeastFour := by
  rintro ⟨g, hg, h⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hg
  rw [Nat.add_comm] at h
  let d := 2 * n + 3
  have hgirth : HasGirth (towerGraph n d) (n + 4) :=
    ⟨by omega, girthCycle n d, fun _ hm hc ↦ hm.not_ge (cycleBound hc)⟩
  have hpath := pathLengthBound (h _ _ hgirth)
  have : Nonempty (Vertex n d) := ⟨⟨(0, 0, 0), fun _ ↦ rfl⟩⟩
  have hdeg : d + 1 ≤ ⨅ v : Vertex n d, {w | (towerGraph n d).Adj v w}.ncard :=
    le_ciInf outDegreeBound
  have hle := (Nat.mul_le_mul_right (n + 4 - 1) hdeg).trans hpath
  change (d + 1) * (n + 2 + 1) ≤ (d + 1 + 1) * (n + 2) + (n + 1) at hle
  rw [Nat.mul_add, Nat.mul_one, Nat.add_mul (d + 1) 1, Nat.one_mul] at hle
  omega

end MathlibExt.GraphTheory.ThomassePathConjectureAIMCombinatoricsProblem204Wanted
