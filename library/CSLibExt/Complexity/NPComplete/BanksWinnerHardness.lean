/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.BanksWinnerDefs
public import CSLibExt.Computability.Complexity.Karp.ThreeSat
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.CookLevin.Hardness
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Computability.Complexity.PolynomialEncoding.FlatMapRange
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.Karp.CardinalitySubsetSum
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.PairEncodingConverter

/-!
# 3SAT reduces to BANKS WINNER

This module proves that 3SAT has a polynomial-time many-one reduction to BANKS WINNER
(`sat3Dec_polyManyOneRed_banksWinner`). The reduction is derived here.

## References

* [F. Brandt, F. Fischer and P. Harrenstein, *Recognizing Members of the Tournament Equilibrium
  Set is NP-hard* (Section 4, Definition 4 and Theorem 1, pp. 4-6)][brandt2008teq]
* [G. J. Woeginger, *Banks winners in tournaments are difficult to recognize*][woeginger2003banks]
  (not read; unverified)
-/

namespace MetaMathlibExt.Complexity.NPComplete.BanksWinner

open Cslib.Complexity.DenseSAT

private abbrev Bits := List Bool

/-! ### The tournament -/

section Construction

variable (w : Bits)

-- Reduction overview (derived here): 3SAT belongs to NP, so it first reduces to dense SAT
-- (`Cslib.Complexity.CookLevin.Hardness.denseSatDec_npHard`), whose formulas give each variable
-- `x_k` a slot in every clause. From a dense formula with clauses `C_0, ..., C_{m-1}` and slot
-- bound `V` (one more than the input length), we build a tournament whose vertices are the
-- candidate `d` (`0`), a forced vertex `g` (`1`), a guard `o` (`2`), a vertex `c_j` (`3 + j`) for
-- each clause and a vertex `s_{j,k}` (`3 + m + j * V + k`) for each clause `j` and slot `k < V`:
-- - `d` beats `g` and every slot vertex; `o` and every clause vertex beat `d`.
-- - `g` beats `o`; the slot vertices of clause `j` holding a literal beat `c_j`; every other pair
--   of a vertex beaten by `d` and a vertex beating `d` goes the other way. Among `o` and the
--   clause vertices, the lower number wins.
-- - Among `g` and the slot vertices, positive and empty slots come first, then `g`, then negative
--   slots, each group in increasing order, except that a negative slot beats a positive slot of
--   the same variable. Thus a positive slot, `g` and a negative slot of one variable form a
--   3-cycle.
private def nV : ℕ := w.length + 1
private def nC : ℕ := (decodeCNF w).length
private def size : ℕ := 3 + nC w + nC w * nV w

private def cl (u : ℕ) : ℕ := (u - (3 + nC w)) / nV w
private def var (u : ℕ) : ℕ := (u - (3 + nC w)) % nV w
private def lit (u : ℕ) : Option Bool := ((decodeCNF w)[cl w u]?.bind fun c => c[var w u]?).join

private def isSlot (u : ℕ) : Bool := decide (3 + nC w ≤ u)
-- The vertices that the candidate beats: the forced vertex and the slots.
private def inD (u : ℕ) : Bool := u == 1 || isSlot w u
private def rank (u : ℕ) : ℕ := if u = 1 then 1 else if lit w u = some false then 2 else 0
-- A positive slot and a negative slot of the same variable.
private def comp (u v : ℕ) : Bool :=
  isSlot w u && isSlot w v && lit w u == some true && lit w v == some false && var w u == var w v
private def less (u v : ℕ) : Bool := decide (rank w u < rank w v ∨ (rank w u = rank w v ∧ u < v))
private def beatsD (u v : ℕ) : Bool :=
  if comp w u v then false else if comp w v u then true else less w u v
-- The arcs from a vertex the candidate beats to a vertex that beats the candidate.
private def toOut (y z : ℕ) : Bool :=
  (z == 2 && y == 1) ||
    (decide (3 ≤ z) && decide (z < 3 + nC w) && isSlot w y && cl w y == z - 3 && (lit w y).isSome)
private def beats (u v : ℕ) : Bool :=
  if u = 0 then inD w v
  else if v = 0 then !inD w u
  else if inD w u then (if inD w v then beatsD w u v else toOut w u v)
  else (if inD w v then !toOut w v u else decide (u < v))

private def arcs : List (ℕ × ℕ) :=
  (List.range (size w) ×ˢ List.range (size w)).filter fun e => e.1 != e.2 && beats w e.1 e.2

private def target : BanksWinnerInstance := (size w, arcs w, 0)

end Construction

/-! ### The tournament is well formed -/

section Tournament

variable {w : Bits}

private theorem inD_zero : inD w 0 = false := by simp [inD, isSlot]

private theorem beatsD_antisymm {u v : ℕ} (h : u ≠ v) : beatsD w u v = !beatsD w v u := by
  have hc : ¬ (comp w u v = true ∧ comp w v u = true) := by
    simp only [comp, Bool.and_eq_true, beq_iff_eq]
    rintro ⟨⟨⟨⟨⟨_, _⟩, h1⟩, _⟩, _⟩, ⟨⟨⟨⟨_, _⟩, _⟩, h2⟩, _⟩⟩
    rw [h1] at h2; cases h2
  unfold beatsD
  by_cases h1 : comp w u v = true
  · have h2 : comp w v u = false := by simpa [h1] using hc
    simp [h1, h2]
  · by_cases h2 : comp w v u = true
    · simp [h1, h2]
    · simp only [h1, h2, Bool.false_eq_true, ite_false]
      unfold less
      rcases Nat.lt_or_gt_of_ne h with h4 | h4 <;>
        rcases lt_trichotomy (rank w u) (rank w v) with h3 | h3 | h3 <;>
        simp [h3, h4, Nat.ne_of_lt, Nat.ne_of_gt, Nat.not_lt_of_gt]

private theorem beats_antisymm {u v : ℕ} (h : u ≠ v) : beats w u v = !beats w v u := by
  unfold beats
  by_cases hu : u = 0 <;> by_cases hv : v = 0
  · omega
  · subst hu; simp [hv]
  · subst hv; simp [hu]
  · have hlt : decide (u < v) = !decide (v < u) := by
      rcases Nat.lt_or_gt_of_ne h with h4 | h4 <;> simp [h4, Nat.not_lt_of_gt]
    simp only [hu, hv, ite_false]
    cases hdu : inD w u <;> cases hdv : inD w v <;> simp [beatsD_antisymm h, hlt]

private theorem mem_arcs {u v : ℕ} :
    (u, v) ∈ arcs w ↔ u < size w ∧ v < size w ∧ u ≠ v ∧ beats w u v = true := by
  simp [arcs, List.mem_filter, List.mem_product, and_assoc]

private theorem target_wellFormed : WellFormed (target w) := by
  refine ⟨((List.nodup_range).product List.nodup_range).filter _, ?_, ?_, ?_⟩
  · rintro ⟨u, v⟩ he
    obtain ⟨hu, hv, huv, hb⟩ := mem_arcs.mp he
    refine ⟨hu, hv, huv, fun h => ?_⟩
    obtain ⟨-, -, -, hb'⟩ := mem_arcs.mp h
    rw [beats_antisymm huv, hb'] at hb
    simp at hb
  · intro a ha b hb hab
    change (a, b) ∈ arcs w ∨ (b, a) ∈ arcs w
    rw [mem_arcs, mem_arcs]
    by_cases h : beats w a b = true
    · exact Or.inl ⟨ha, hb, hab, h⟩
    · right
      rw [beats_antisymm hab, Bool.not_eq_true'] at h
      exact ⟨hb, ha, Ne.symm hab, by simpa using h⟩
  · change 0 < size w
    unfold size; omega

private theorem dominates_iff {a b : Fin (target w).1} :
    Dominates (target w) a b ↔ a ≠ b ∧ beats w a b = true := by
  change ((a : ℕ), (b : ℕ)) ∈ arcs w ↔ _
  rw [mem_arcs]
  have ha : (a : ℕ) < size w := a.isLt
  have hb : (b : ℕ) < size w := b.isLt
  simp [ha, hb, Fin.val_ne_iff]

end Tournament

/-! ### Slots, clauses and the forced vertex -/

section Vertices

variable {w : Bits}

private theorem nV_pos : 0 < nV w := Nat.succ_pos _

private theorem slot_lt {j k : ℕ} (hj : j < nC w) (hk : k < nV w) :
    3 + nC w + j * nV w + k < size w := by
  have : (j + 1) * nV w ≤ nC w * nV w := Nat.mul_le_mul_right _ hj
  rw [Nat.add_one_mul] at this
  unfold size; omega

private theorem slot_cl {j k : ℕ} (hk : k < nV w) : cl w (3 + nC w + j * nV w + k) = j := by
  unfold cl
  rw [show 3 + nC w + j * nV w + k - (3 + nC w) = k + nV w * j by rw [Nat.mul_comm]; omega,
    Nat.add_mul_div_left _ _ nV_pos, Nat.div_eq_of_lt hk, Nat.zero_add]

private theorem slot_var {j k : ℕ} (hk : k < nV w) : var w (3 + nC w + j * nV w + k) = k := by
  unfold var
  rw [show 3 + nC w + j * nV w + k - (3 + nC w) = k + nV w * j by rw [Nat.mul_comm]; omega,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hk]

private theorem lit_eq_some {u : ℕ} {b : Bool} (h : lit w u = some b) :
    ∃ c, (decodeCNF w)[cl w u]? = some c ∧ c[var w u]? = some (some b) := by
  unfold lit at h
  cases hc : (decodeCNF w)[cl w u]? with
  | none => simp [hc] at h
  | some c =>
    refine ⟨c, rfl, ?_⟩
    simp only [hc, Option.bind_some] at h
    cases hk : c[var w u]? with
    | none => simp [hk] at h
    | some o => simp [hk] at h; simp [h]

private theorem rank_one : rank w 1 = 1 := by simp [rank]

private theorem rank_pos {u : ℕ} (h1 : u ≠ 1) (hl : lit w u = some true) : rank w u = 0 := by
  simp [rank, h1, hl]

private theorem rank_neg {u : ℕ} (h1 : u ≠ 1) (hl : lit w u = some false) : rank w u = 2 := by
  simp [rank, h1, hl]

private theorem isSlot_one : isSlot w 1 = false := by
  simp only [isSlot, decide_eq_false_iff_not]; omega

private theorem inD_one : inD w 1 = true := by simp [inD]

private theorem inD_two : inD w 2 = false := by
  simp only [inD, isSlot, Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]
  omega

private theorem inD_of_isSlot {u : ℕ} (h : isSlot w u = true) : inD w u = true := by
  simp [inD, h]

private theorem ne_one_of_isSlot {u : ℕ} (h : isSlot w u = true) : u ≠ 1 := by
  rintro rfl; simp [isSlot_one] at h

private theorem ne_zero_of_inD {u : ℕ} (h : inD w u = true) : u ≠ 0 := by
  rintro rfl; simp [inD_zero] at h

-- A positive slot beats the forced vertex, which beats a negative slot.
private theorem beats_pos_one {u : ℕ} (hs : isSlot w u = true) (hl : lit w u = some true) :
    beats w u 1 = true := by
  have hu := ne_zero_of_inD (inD_of_isSlot hs)
  simp [beats, hu, inD_of_isSlot hs, inD_one, beatsD, comp, isSlot_one, less,
    rank_pos (ne_one_of_isSlot hs) hl, rank_one]

private theorem beats_one_neg {u : ℕ} (hs : isSlot w u = true) (hl : lit w u = some false) :
    beats w 1 u = true := by
  have hu := ne_zero_of_inD (inD_of_isSlot hs)
  simp [beats, hu, inD_of_isSlot hs, inD_one, beatsD, comp, isSlot_one, less,
    rank_neg (ne_one_of_isSlot hs) hl, rank_one]

end Vertices

/-! ### Maximal transitive sets topped by the candidate -/

section Feasible

variable {w : Bits}

-- Correctness overview: a set topped by `d` holds `d` and vertices that `d` beats. It is a maximal
-- transitive set exactly when it is maximal among those vertices and every vertex beating `d` is
-- beaten by one of its members. The guard `o` forces `g` into the set, the 3-cycles keep both
-- signs of a variable out of it, and the clause vertices force one literal of each clause into it.
-- Thus `d` tops a maximal transitive set exactly when the formula is satisfiable.

private theorem dominates_asymm {a b : Fin (target w).1} (h : Dominates (target w) a b) :
    ¬ Dominates (target w) b a := by
  intro h'
  rw [dominates_iff] at h h'
  rw [beats_antisymm (Fin.val_ne_iff.mpr h.1), h'.2] at h
  simp at h

private theorem dominates_or {a b : Fin (target w).1} (h : a ≠ b) :
    Dominates (target w) a b ∨ Dominates (target w) b a := by
  rw [dominates_iff, dominates_iff]
  by_cases hb : beats w a b = true
  · exact Or.inl ⟨h, hb⟩
  · right
    rw [beats_antisymm (Fin.val_ne_iff.mpr h)] at hb
    exact ⟨Ne.symm h, by simpa using hb⟩

-- A vertex that beats every member of a transitive set can be added to it.
private theorem transitive_insert {X : Finset (Fin (target w).1)} {z : Fin (target w).1}
    (hX : IsTransitiveSet (target w) X) (hz : ∀ y ∈ X, Dominates (target w) z y) :
    IsTransitiveSet (target w) (insert z X) := by
  have hzz : ¬ Dominates (target w) z z := fun h => dominates_asymm h h
  intro a ha b hb c hc hab hbc
  rw [Finset.mem_insert] at ha hb hc
  rcases hb with rfl | hb
  · rcases ha with rfl | ha
    · exact (hzz hab).elim
    · exact (dominates_asymm (hz a ha) hab).elim
  rcases hc with rfl | hc
  · exact (dominates_asymm (hz b hb) hbc).elim
  rcases ha with rfl | ha
  · exact hz c hc
  · exact hX a ha b hb c hc hab hbc

private theorem blocked {X : Finset (Fin (target w).1)}
    (hX : Maximal (IsTransitiveSet (target w)) X) {z : Fin (target w).1} (hz : z ∉ X) :
    ∃ y ∈ X, ¬ Dominates (target w) z y := by
  by_contra! h
  exact hz (hX.2 (transitive_insert hX.1 h) (Finset.subset_insert z X) (Finset.mem_insert_self z X))

private def vtx (u : ℕ) (h : u < size w) : Fin (target w).1 := ⟨u, h⟩

private theorem zero_lt : 0 < size w := by unfold size; omega
private theorem one_lt : 1 < size w := by unfold size; omega
private theorem two_lt : 2 < size w := by unfold size; omega

private theorem clause_length_le {c : Clause} (hc : c ∈ decodeCNF w) : c.length < nV w := by
  have := length_le_of_mem_decodeAux w [] c hc
  unfold nV; simpa using Nat.lt_succ_of_le this

-- A satisfying assignment gives a maximal transitive set topped by the candidate.
private theorem feasible_of_sat {a : List Bool} (ha : cnfSat (decodeCNF w) a) :
    BanksWinnerFeasible (target w) := by
  classical
  let S : Finset (Fin (target w).1) := Finset.univ.filter fun x =>
    (x : ℕ) = 0 ∨ (x : ℕ) = 1 ∨ (isSlot w x = true ∧ ∃ b, lit w x = some b ∧ a[var w x]? = some b)
  have hin {x : Fin (target w).1} (hx : x ∈ S) (h0 : (x : ℕ) ≠ 0) : inD w x = true := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rcases hx with h | h | ⟨h, -⟩
    · exact (h0 h).elim
    · rw [h]; exact inD_one
    · exact inD_of_isSlot h
  have hnc {x y : Fin (target w).1} (hx : x ∈ S) (hy : y ∈ S) : comp w x y = false := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    by_contra hc
    simp only [comp, Bool.not_eq_false, Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨⟨⟨⟨hsx, hsy⟩, hlx⟩, hly⟩, hv⟩ := hc
    rcases hx with h | h | ⟨-, bx, hbx, hax⟩
    · simp [isSlot, h] at hsx
    · simp [isSlot, h] at hsx; omega
    rcases hy with h | h | ⟨-, by', hby, hay⟩
    · simp [isSlot, h] at hsy
    · simp [isSlot, h] at hsy; omega
    rw [hlx] at hbx; rw [hly] at hby
    cases hbx; cases hby
    rw [hv, hay] at hax
    cases hax
  have hS : IsTransitiveSet (target w) S := by
    intro x hx y hy z hz hxy hyz
    rw [dominates_iff] at hxy hyz ⊢
    obtain ⟨hxy, bxy⟩ := hxy
    obtain ⟨hyz, byz⟩ := hyz
    have hy0 : (y : ℕ) ≠ 0 := by
      intro h0
      have hx0 : (x : ℕ) ≠ 0 := fun h => hxy (Fin.ext (h.trans h0.symm))
      simp [beats, h0, hx0, hin hx hx0] at bxy
    have hz0 : (z : ℕ) ≠ 0 := by
      intro h0
      simp [beats, h0, hy0, hin hy hy0] at byz
    by_cases hx0 : (x : ℕ) = 0
    · refine ⟨fun h => hz0 (h ▸ hx0), ?_⟩
      simp [beats, hx0, hin hz hz0]
    simp only [beats, hx0, hy0, hz0, hin hx hx0, hin hy hy0, hin hz hz0, ite_false, ite_true,
      beatsD, hnc hx hy, hnc hy hx, hnc hy hz, hnc hz hy, hnc hx hz, hnc hz hx,
      Bool.false_eq_true] at bxy byz ⊢
    simp only [less, decide_eq_true_eq] at bxy byz ⊢
    refine ⟨fun h => ?_, by omega⟩
    subst h; omega
  obtain ⟨X, hSX, hX⟩ := Finite.exists_le_maximal (p := IsTransitiveSet (target w)) hS
  let d := vtx (w := w) 0 zero_lt
  let g := vtx (w := w) 1 one_lt
  have hd : d ∈ X := hSX (by simp [S, d, vtx])
  have hg : g ∈ X := hSX (by simp [S, g, vtx])
  refine ⟨X, hX, d, hd, rfl, fun v hv hvd => ?_⟩
  have hv0 : (v : ℕ) ≠ 0 := fun h => hvd (Fin.ext h)
  rw [dominates_iff]
  refine ⟨Ne.symm hvd, ?_⟩
  change beats w 0 v = true
  simp only [beats, ite_true]
  by_contra hD
  rw [Bool.not_eq_true] at hD
  -- `v` beats the candidate.
  have hvd' : Dominates (target w) v d := by
    rw [dominates_iff]; exact ⟨hvd, by simp [d, vtx, beats, hv0, hD]⟩
  have hvlt : (v : ℕ) < 3 + nC w := by
    by_contra h; simp [inD, isSlot, Nat.le_of_not_lt h] at hD
  by_cases h2 : (v : ℕ) = 2
  · rw [h2] at hD
    have hdg : Dominates (target w) d g := by
      rw [dominates_iff]
      exact ⟨fun h => by simp [d, g, vtx, Fin.ext_iff] at h, by simp [d, g, vtx, beats, inD_one]⟩
    have hvg := hX.1 v hv d hd g hg hvd' hdg
    rw [dominates_iff] at hvg
    simp [g, vtx, beats, h2, hD, inD_one, toOut] at hvg
  · have h1 : (v : ℕ) ≠ 1 := by intro h; simp [inD, h] at hD
    obtain ⟨j, hj⟩ : ∃ j, (v : ℕ) = 3 + j := ⟨(v : ℕ) - 3, by omega⟩
    have hjm : j < nC w := by omega
    obtain ⟨k, b, hk, hb⟩ := ha _ (List.getElem_mem hjm)
    have hkV : k < nV w :=
      lt_of_lt_of_le (List.getElem?_eq_some_iff.mp hk).1
        (Nat.le_of_lt (clause_length_le (List.getElem_mem hjm)))
    let y := vtx (w := w) _ (slot_lt hjm hkV)
    have hys : isSlot w y = true := by
      simp only [y, vtx, isSlot, decide_eq_true_eq]; omega
    have hyl : lit w y = some b := by
      simp [y, vtx, lit, slot_cl hkV, slot_var hkV, List.getElem?_eq_getElem hjm, hk]
    have hy : y ∈ X := hSX (by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      exact Or.inr (Or.inr ⟨hys, b, hyl, by simpa [y, vtx, slot_var hkV] using hb⟩))
    have hdy : Dominates (target w) d y := by
      rw [dominates_iff]
      refine ⟨fun h => ?_, by simp [d, vtx, beats, inD_of_isSlot hys]⟩
      have := congrArg Fin.val h
      simp [d, y, vtx] at this; omega
    have hvy := hX.1 v hv d hd y hy hvd' hdy
    rw [dominates_iff] at hvy
    have hy0 : (y : ℕ) ≠ 0 := ne_zero_of_inD (inD_of_isSlot hys)
    have hto : toOut w y v = true := by
      have hcl : cl w y = j := slot_cl hkV
      simp only [toOut, hys, hyl, hcl, Option.isSome_some, Bool.and_true, Bool.or_eq_true,
        Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
      right; omega
    have hb : beats w v y = !toOut w y v := by
      simp [beats, hv0, hy0, hD, inD_of_isSlot hys]
    rw [hb, hto] at hvy
    simp at hvy

-- A maximal transitive set topped by the candidate gives a satisfying assignment.
private theorem sat_of_feasible (h : BanksWinnerFeasible (target w)) :
    ∃ a, cnfSat (decodeCNF w) a := by
  classical
  obtain ⟨X, hX, c, hc, hc0, htop⟩ := h
  have hc0' : (c : ℕ) = 0 := hc0
  have hin {y : Fin (target w).1} (hy : y ∈ X) (hyc : y ≠ c) : inD w y = true := by
    have := (dominates_iff.mp (htop y hy hyc)).2
    simpa [beats, hc0'] using this
  have hout {z : Fin (target w).1} (hz : inD w z = false) (hz0 : (z : ℕ) ≠ 0) : z ∉ X := by
    intro hzX
    by_cases hzc : z = c
    · exact hz0 (hzc ▸ hc0')
    · simp [hin hzX hzc] at hz
  -- A vertex beating the candidate is blocked by a member `y` of `X` that it does not beat.
  have hblock {z : Fin (target w).1} (hz : inD w z = false) (hz0 : (z : ℕ) ≠ 0) :
      ∃ y ∈ X, inD w y = true ∧ beats w z y = false := by
    obtain ⟨y, hy, hny⟩ := blocked hX (hout hz hz0)
    have hyz : y ≠ z := fun h => hout hz hz0 (h ▸ hy)
    by_cases hy0 : (y : ℕ) = 0
    · exfalso; apply hny; rw [dominates_iff]
      exact ⟨Ne.symm hyz, by simp [beats, hy0, hz0, hz]⟩
    have hyD := hin hy (fun h => hy0 (h ▸ hc0'))
    refine ⟨y, hy, hyD, ?_⟩
    by_contra hb
    exact hny (dominates_iff.mpr ⟨Ne.symm hyz, by simpa using hb⟩)
  -- The guard is blocked, so the forced vertex is in `X`.
  have hgX : vtx (w := w) 1 one_lt ∈ X := by
    have h2 : inD w 2 = false := inD_two
    obtain ⟨y, hy, hyD, hb⟩ := hblock (z := vtx (w := w) 2 two_lt) h2 (by simp [vtx])
    have hy0 := ne_zero_of_inD hyD
    have hto : toOut w y 2 = true := by
      have : beats w 2 y = !toOut w y 2 := by simp [beats, hy0, h2, hyD]
      simpa [vtx, this] using hb
    have hy1 : (y : ℕ) = 1 := by
      simp only [toOut, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hto
      omega
    have : y = vtx (w := w) 1 one_lt := Fin.ext hy1
    exact this ▸ hy
  -- Every clause is blocked by a slot of that clause in `X`.
  have hclause (j : ℕ) (hj : j < nC w) :
      ∃ y ∈ X, isSlot w y = true ∧ cl w y = j ∧ (lit w y).isSome = true := by
    have hlt : 3 + j < size w := by unfold size; omega
    have hz : inD w (3 + j) = false := by
      simp only [inD, isSlot, Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]
      omega
    obtain ⟨y, hy, hyD, hb⟩ := hblock (z := vtx (w := w) (3 + j) hlt) hz (by simp [vtx])
    have hy0 := ne_zero_of_inD hyD
    have hto : toOut w y (3 + j) = true := by
      have : beats w (3 + j) y = !toOut w y (3 + j) := by simp [beats, hy0, hz, hyD]
      simpa [vtx, this] using hb
    simp only [toOut, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hto
    rcases hto with ⟨h, -⟩ | ⟨⟨⟨⟨-, -⟩, hs⟩, hcl⟩, hl⟩
    · omega
    · exact ⟨y, hy, hs, by omega, hl⟩
  let a : List Bool := List.ofFn fun k : Fin (nV w) =>
    decide (∃ y ∈ X, isSlot w y = true ∧ var w y = k ∧ lit w y = some true)
  refine ⟨a, fun cl' hcl' => ?_⟩
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hcl'
  obtain ⟨y, hy, hys, hcy, hly⟩ := hclause j hj
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hly
  obtain ⟨c', hc', hk⟩ := lit_eq_some hb
  rw [hcy, List.getElem?_eq_getElem hj] at hc'
  cases hc'
  have hkV : var w y < nV w := Nat.mod_lt _ nV_pos
  refine ⟨var w y, b, hk, ?_⟩
  simp only [a, List.getElem?_ofFn, hkV, dite_true, Option.some.injEq]
  cases b
  · simp only [decide_eq_false_iff_not, not_exists, not_and]
    intro y' hy' hys' hv' hl'
    let g := vtx (w := w) 1 one_lt
    have hy'g : Dominates (target w) y' g :=
      dominates_iff.mpr ⟨fun h => ne_one_of_isSlot hys' (congrArg Fin.val h),
        beats_pos_one hys' hl'⟩
    have hgy : Dominates (target w) g y :=
      dominates_iff.mpr ⟨fun h => ne_one_of_isSlot hys (congrArg Fin.val h).symm,
        beats_one_neg hys hb⟩
    have hy'y := (dominates_iff.mp (hX.1 y' hy' g hgX y hy hy'g hgy)).2
    have hcomp : comp w y' y = true := by simp [comp, hys', hys, hl', hb, hv']
    have hy'0 := ne_zero_of_inD (inD_of_isSlot hys')
    have hy0 := ne_zero_of_inD (inD_of_isSlot hys)
    simp [beats, hy'0, hy0, inD_of_isSlot hys', inD_of_isSlot hys, beatsD, hcomp] at hy'y
  · exact decide_eq_true ⟨y, hy, hys, rfl, hb⟩

end Feasible

/-! ### Vertex descriptors -/

section Descriptors

-- A descriptor `(tag, j, k, l)` of a vertex: the tag is `0` for the candidate, `1` for the
-- forced vertex, `2` for the guard, `3` for clause `j` and `4` for slot `k` of clause `j`, whose
-- literal code `l` is `0` (empty), `1` (positive) or `2` (negative).
private abbrev Desc := ℕ × ℕ × ℕ × ℕ

private def litCode : Option Bool → ℕ
  | none => 0
  | some true => 1
  | some false => 2

private def desc (w : Bits) (u : ℕ) : Desc :=
  if u = 0 then (0, 0, 0, 0) else if u = 1 then (1, 0, 0, 0) else if u = 2 then (2, 0, 0, 0)
  else if u < 3 + nC w then (3, u - 3, 0, 0) else (4, cl w u, var w u, litCode (lit w u))

private def inD' (d : Desc) : Bool := d.1 == 1 || d.1 == 4
private def r1 (d : Desc) : Bool := d.1 == 1
private def r2 (d : Desc) : Bool := !(d.1 == 1) && d.2.2.2 == 2
private def r0 (d : Desc) : Bool := !r1 d && !r2 d
private def comp' (d e : Desc) : Bool :=
  d.1 == 4 && e.1 == 4 && d.2.2.2 == 1 && e.2.2.2 == 2 && d.2.2.1 == e.2.2.1
private def less' (lt : Bool) (d e : Desc) : Bool :=
  (r0 d && !r0 e) || (r1 d && r2 e) ||
    (((r0 d && r0 e) || (r1 d && r1 e) || (r2 d && r2 e)) && lt)
private def toOut' (y z : Desc) : Bool :=
  (z.1 == 2 && y.1 == 1) || (z.1 == 3 && y.1 == 4 && y.2.1 == z.2.1 && !(y.2.2.2 == 0))
private def beats' (lt : Bool) (d e : Desc) : Bool :=
  if d.1 == 0 then inD' e
  else if e.1 == 0 then !inD' d
  else if inD' d then
    (if inD' e then (if comp' d e then false else if comp' e d then true else less' lt d e)
      else toOut' d e)
  else (if inD' e then !toOut' e d else lt)

variable {w : Bits}

private theorem desc_tag_zero {u : ℕ} : ((desc w u).1 == 0) = decide (u = 0) := by
  by_cases h : u = 0 <;> simp [desc, h]; split_ifs <;> simp

private theorem inD'_desc (u : ℕ) : inD' (desc w u) = inD w u := by
  unfold desc inD' inD isSlot
  split_ifs <;> simp_all
  omega

private theorem comp'_desc (u v : ℕ) : comp' (desc w u) (desc w v) = comp w u v := by
  have hs (x : ℕ) : ((desc w x).1 == 4) = isSlot w x := by
    unfold desc isSlot; split_ifs <;> simp_all <;> omega
  have hl (x : ℕ) (hx : isSlot w x = true) :
      desc w x = (4, cl w x, var w x, litCode (lit w x)) := by
    unfold isSlot at hx; unfold desc; split_ifs <;> simp_all <;> omega
  unfold comp' comp
  rw [hs u, hs v]
  cases hu : isSlot w u <;> cases hv : isSlot w v <;> simp only [Bool.false_and, Bool.and_false,
    Bool.true_and]
  rw [hl u hu, hl v hv]
  rcases hlu : lit w u with _ | _ | _ <;> rcases hlv : lit w v with _ | _ | _ <;>
    simp [litCode]

private theorem toOut'_desc (y z : ℕ) : toOut' (desc w y) (desc w z) = toOut w y z := by
  have t1 (x : ℕ) : ((desc w x).1 == 1) = (x == 1) := by
    unfold desc; split_ifs <;> simp_all
  have t2 (x : ℕ) : ((desc w x).1 == 2) = (x == 2) := by
    unfold desc; split_ifs <;> simp_all
  have t3 (x : ℕ) : ((desc w x).1 == 3) = (decide (3 ≤ x) && decide (x < 3 + nC w)) := by
    unfold desc
    split_ifs <;> simp_all
    omega
  have t4 (x : ℕ) : ((desc w x).1 == 4) = isSlot w x := by
    unfold desc isSlot; split_ifs <;> simp_all <;> omega
  have j3 {x : ℕ} (h1 : 3 ≤ x) (h2 : x < 3 + nC w) : (desc w x).2.1 = x - 3 := by
    simp [desc, show x ≠ 0 by omega, show x ≠ 1 by omega, show x ≠ 2 by omega, h2]
  have js {x : ℕ} (hx : isSlot w x = true) :
      desc w x = (4, cl w x, var w x, litCode (lit w x)) := by
    unfold isSlot at hx; unfold desc; split_ifs <;> simp_all <;> omega
  unfold toOut' toOut
  rw [t1, t2, t3, t4]
  cases hs : isSlot w y
  · simp
  cases hz : (decide (3 ≤ z) && decide (z < 3 + nC w))
  · simp
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hz
    rw [j3 hz.1 hz.2, js hs]
    rcases lit w y with _ | _ | _ <;> simp [litCode]

private theorem less'_desc {u v : ℕ} (hu : inD w u = true) (hv : inD w v = true) :
    less' (decide (u < v)) (desc w u) (desc w v) = less w u v := by
  have hr (x : ℕ) (hx : inD w x = true) :
      (r1 (desc w x) = decide (rank w x = 1)) ∧ (r2 (desc w x) = decide (rank w x = 2)) ∧
        (r0 (desc w x) = decide (rank w x = 0)) := by
    unfold inD isSlot at hx
    unfold r0 r1 r2 rank desc
    rcases o : lit w x with _ | _ | _ <;> split_ifs <;> simp_all [litCode] <;> omega
  obtain ⟨hu1, hu2, hu0⟩ := hr u hu
  obtain ⟨hv1, hv2, hv0⟩ := hr v hv
  have hb (x : ℕ) : rank w x = 0 ∨ rank w x = 1 ∨ rank w x = 2 := by
    unfold rank; split_ifs <;> simp
  unfold less'
  rw [hu1, hu2, hu0, hv1, hv2, hv0]
  unfold less
  rcases hb u with h | h | h <;> rcases hb v with h' | h' | h' <;> simp [h, h']

private theorem beats_eq (u v : ℕ) :
    beats w u v = beats' (decide (u < v)) (desc w u) (desc w v) := by
  unfold beats beats'
  rw [desc_tag_zero, desc_tag_zero, inD'_desc, inD'_desc]
  by_cases hu : u = 0
  · simp [hu]
  by_cases hv : v = 0
  · simp [hu, hv]
  simp only [hu, hv, decide_false, Bool.false_eq_true, ite_false]
  cases hdu : inD w u <;> cases hdv : inD w v <;>
    simp only [ite_true, ite_false, Bool.false_eq_true, toOut'_desc]
  unfold beatsD
  rw [comp'_desc, comp'_desc, less'_desc hdu hdv]

end Descriptors

/-! ### Bit-string forms of the slots, descriptors and arcs -/

section Lists

open BitstringEncoding Computability
open Cslib.Complexity.PolynomialEncoding.FrameLoop Cslib.Complexity.PolynomialEncoding.StreamScan

-- Each slot of a dense clause as the frame of its literal, each clause as the frame of its slot
-- frames; the scan closes the final, unterminated clause too.
private def quoteBits (p : Bits) : Bits := p.flatMap ([true, ·])
private def framed (xs : List Bits) : Bits := (xs.map delimit).flatten
private def rowBits (c : Clause) : Bits := framed (c.map Option.toList)
private def readTok (q : Option Bool) (b : Bool) : Option Bool × Bits :=
  match q, b with
  | none, _ => (some b, [])
  | some true, _ => (none, quoteBits (delimit [!b]))
  | some false, true => (none, quoteBits [false])
  | some false, false => (none, [false])
private def clauseTable : Bits → Bits := scan readTok (fun _ => [false]) none

private theorem delimit_eq_quote (p : Bits) : delimit p = quoteBits p ++ [false] := by
  induction p with
  | nil => rfl
  | cons b p ih => simp [delimit, quoteBits, ih]

private theorem clauseTable_aux (r : Bits) (cur : Clause) :
    ∃ t, quoteBits (rowBits cur.reverse) ++ clauseTable r =
      framed ((decodeAux r cur).map rowBits ++ [t]) := by
  induction r, cur using decodeAux.induct with
  | case1 r cur ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨t, ?_⟩
    have hr : clauseTable (false :: false :: r) = false :: clauseTable r := rfl
    rw [hr, decodeAux]
    simp only [rowBits, framed, List.reverse_nil, List.map_nil, List.flatten_nil, quoteBits,
      List.flatMap_nil, List.nil_append] at ht
    simp only [framed, List.map_cons, List.cons_append, List.flatten_cons, ← ht]
    rw [delimit_eq_quote]
    simp
  | case2 r cur ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨t, ?_⟩
    have hr : clauseTable (false :: true :: r) = quoteBits [false] ++ clauseTable r := rfl
    rw [hr, decodeAux, ← ht]
    simp [rowBits, framed, quoteBits, delimit]
  | case3 b r cur ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨t, ?_⟩
    have hr : clauseTable (true :: b :: r) = quoteBits (delimit [!b]) ++ clauseTable r := rfl
    rw [hr, decodeAux, ← ht]
    simp [rowBits, framed, quoteBits]
  | case4 r cur h₁ h₂ h₃ =>
    refine ⟨rowBits cur.reverse, ?_⟩
    have hd : decodeAux r cur = [] := by
      rcases r with _ | ⟨b, _ | ⟨b', r⟩⟩
      · rfl
      · cases b <;> rfl
      · cases b <;> cases b' <;> simp_all
    have ht : clauseTable r = [false] := by
      rcases r with _ | ⟨b, _ | ⟨b', r⟩⟩
      · rfl
      · cases b <;> rfl
      · cases b <;> cases b' <;> simp_all
    rw [hd, ht, ← delimit_eq_quote]
    simp [framed]

private theorem frameAt_framed (xs : List Bits) (j : ℕ) :
    frameAt (encodeNat j) (framed xs) = xs.getD j [] := by
  simp [frameAt, framed, undelimitBlocks_flatten_delimit, decode_encodeNat]

-- The code of slot `k` of clause `j`, read from the clause table.
private def slotBits (w : Bits) (j k : ℕ) : Bits :=
  frameAt (encodeNat k) (frameAt (encodeNat j) (clauseTable w))

private theorem slotBits_eq {w : Bits} {j : ℕ} (hj : j < nC w) (k : ℕ) :
    slotBits w j k = ((decodeCNF w)[j]?.bind fun c => c[k]?).join.toList := by
  obtain ⟨t, ht⟩ := clauseTable_aux w []
  simp only [List.reverse_nil, rowBits, List.map_nil, framed, List.flatten_nil, quoteBits,
    List.flatMap_nil, List.nil_append] at ht
  unfold slotBits
  rw [ht]
  change frameAt (encodeNat k) (frameAt (encodeNat j)
    (framed ((decodeCNF w).map rowBits ++ [t]))) = _
  have hj' : j < (decodeCNF w).length := hj
  have e : (List.map rowBits (decodeCNF w) ++ [t])[j]? = some (rowBits (decodeCNF w)[j]) := by
    rw [List.getElem?_append_left (by simp [hj']), List.getElem?_map,
      List.getElem?_eq_getElem hj']
    rfl
  rw [frameAt_framed, List.getD_eq_getElem?_getD, e, Option.getD_some, rowBits, frameAt_framed,
    List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj', Option.bind_some]
  cases (decodeCNF w)[j][k]? with
  | none => rfl
  | some o => cases o <;> rfl

-- The descriptors of all vertices, framed.
private def descBits (d : Desc) : Bits := delimit (bitEncode d)
private def descList (w : Bits) : Bits :=
  (List.range (size w)).flatMap fun u => descBits (desc w u)

private def codeOf (sb : Bits) : ℕ := if sb.isEmpty then 0 else if sb.headD false then 1 else 2

private theorem codeOf_toList (o : Option Bool) : codeOf o.toList = litCode o := by
  rcases o with _ | _ | _ <;> rfl

private def headPart : Bits :=
  descBits (0, 0, 0, 0) ++ (descBits (1, 0, 0, 0) ++ descBits (2, 0, 0, 0))
private def clausePart (w : Bits) : Bits :=
  (List.range (nC w)).flatMap fun j => descBits (3, j, 0, 0)
private def slotPart (w : Bits) : Bits :=
  (List.range (nC w)).flatMap fun j =>
    (List.range (nV w)).flatMap fun k => descBits (4, j, k, codeOf (slotBits w j k))

private theorem flatMap_range_mul (m V : ℕ) (f : ℕ → Bits) :
    (List.range (m * V)).flatMap f =
      (List.range m).flatMap fun j => (List.range V).flatMap fun k => f (j * V + k) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, List.range_add, List.flatMap_append, ih, List.range_succ,
      List.flatMap_append, List.flatMap_map]
    simp

private theorem descList_eq {w : Bits} : descList w = headPart ++ (clausePart w ++ slotPart w) := by
  unfold descList size
  rw [List.range_add, List.range_add, List.flatMap_append, List.flatMap_append, List.flatMap_map,
    List.flatMap_map, flatMap_range_mul, List.append_assoc]
  refine congrArg₂ (· ++ ·) ?_ (congrArg₂ (· ++ ·) ?_ ?_)
  · simp [List.range_succ, desc, headPart]
  · refine List.flatMap_congr fun j hj => ?_
    have hj' : j < nC w := List.mem_range.mp hj
    congr 1
    simp [desc, show 3 + j ≠ 1 by omega, show 3 + j ≠ 2 by omega,
      show 3 + j < 3 + nC w by omega]
  · refine List.flatMap_congr fun j hj => List.flatMap_congr fun k hk => ?_
    have hj' : j < nC w := List.mem_range.mp hj
    have hk' : k < nV w := List.mem_range.mp hk
    congr 1
    rw [← Nat.add_assoc]
    have h0 : 3 + nC w + j * nV w + k ≠ 0 := by omega
    have h1 : 3 + nC w + j * nV w + k ≠ 1 := by omega
    have h2 : 3 + nC w + j * nV w + k ≠ 2 := by omega
    have h3 : ¬ 3 + nC w + j * nV w + k < 3 + nC w := by omega
    simp only [desc, h0, h1, h2, h3, ite_false, slot_cl hk', slot_var hk', slotBits_eq hj',
      codeOf_toList, lit]

-- The arcs, written out.
private def arcBits (w : Bits) : Bits :=
  (List.range (size w)).flatMap fun u => (List.range (size w)).flatMap fun v =>
    if (u != v && beats w u v) then delimit (delimit (encodeNat u) ++ encodeNat v) else []

private theorem bitEncode_arcs {w : Bits} : bitEncode (arcs w) = arcBits w := by
  rw [Cslib.Complexity.DenseSAT.Converter.bitEncode_eq_flatMap]
  unfold arcs arcBits
  generalize List.range (size w) = l
  have inner (u : ℕ) (l' : List ℕ) :
      ((l'.map (u, ·)).filter fun e => e.1 != e.2 && beats w e.1 e.2).flatMap
          (fun a => delimit (bitEncode a)) =
        l'.flatMap fun v => if (u != v && beats w u v) then
          delimit (delimit (encodeNat u) ++ encodeNat v) else [] := by
    induction l' with
    | nil => rfl
    | cons v l' ih =>
      simp only [List.map_cons, List.filter_cons, List.flatMap_cons]
      rw [← ih]
      split_ifs <;> simp_all
      rfl
  have outer (l₁ : List ℕ) :
      ((l₁ ×ˢ l).filter fun e => e.1 != e.2 && beats w e.1 e.2).flatMap
          (fun a => delimit (bitEncode a)) =
        l₁.flatMap fun u => l.flatMap fun v => if (u != v && beats w u v) then
          delimit (delimit (encodeNat u) ++ encodeNat v) else [] := by
    induction l₁ with
    | nil => simp [List.nil_product]
    | cons u l₁ ih =>
      rw [List.product_cons, List.filter_append, List.flatMap_append, ih, inner,
        List.flatMap_cons]
  exact outer l

end Lists

/-! ### Polynomial time -/

section Poly

-- Encoding overview: the tournament is written from a table of the dense clauses, framed by a
-- finite-state scan, and a list of vertex descriptors, so that each arc is decided from two
-- descriptors (`Cslib.Complexity.PolynomialEncoding.FrameLoop.polyFlatMapRange` concatenates the
-- outputs).

open BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameMap
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

private theorem polyBinLength : IsPolyTime fun s : Bits => encodeNat s.length := by
  have h := CardinalitySubsetSum.polyFramedLength.comp polyFirstFrame
  simpa only [Function.comp_def, show ∀ b, firstFrame (delimit b) = b from
    fun b => by simpa using firstFrame_delimit b []] using h

private def falses : Bits → Bits :=
  scan (fun (_ : Unit) (_ : Bool) => ((), [false])) (fun _ => []) ()

private theorem falses_eq (s : Bits) : falses s = List.replicate s.length false := by
  induction s with
  | nil => rfl
  | cons b s ih =>
    change false :: falses s = _
    rw [ih]
    rfl

private theorem polyFalses : IsPolyTime falses := polyScan _ _ _

private theorem polyTable : IsPolyTime clauseTable := polyScan _ _ _

private theorem clauseTable_eq (w : Bits) :
    ∃ t, clauseTable w = framed ((decodeCNF w).map rowBits ++ [t]) := by
  obtain ⟨t, ht⟩ := clauseTable_aux w []
  exact ⟨t, by simpa [rowBits, framed, quoteBits, decodeCNF] using ht⟩

private theorem polyNC : IsPolyTime fun w : Bits => List.replicate (nC w) false := by
  have h := ((polyTable.comp (polyScan marksStep (fun _ => []) false)).comp polyTail).comp
    polyFalses
  convert h using 2 with w
  obtain ⟨t, ht⟩ := clauseTable_eq w
  simp only [Function.comp_apply, falses_eq]
  change _ = List.replicate (frameMarks (clauseTable w)).tail.length false
  rw [ht, framed, frameMarks_frames]
  simp [nC]

private theorem polyNV : IsPolyTime fun w : Bits => List.replicate (nV w) false := by
  have h := polyScan (fun (_ : Unit) (_ : Bool) => ((), [false])) (fun _ => [false]) ()
  convert h using 2 with w
  induction w with
  | nil => rfl
  | cons b w ih =>
    change List.replicate (nV (b :: w)) false =
      false :: scan (fun (_ : Unit) (_ : Bool) => ((), [false])) (fun _ => [false]) () w
    rw [← ih]
    rfl

private theorem bitEncode_desc (d : Desc) : bitEncode d =
    delimit (encodeNat d.1) ++ (delimit (encodeNat d.2.1) ++
      (delimit (encodeNat d.2.2.1) ++ encodeNat d.2.2.2)) := rfl

private theorem polyDescBits {a b c e : Bits → ℕ} (ha : IsPolyTime fun s => encodeNat (a s))
    (hb : IsPolyTime fun s => encodeNat (b s)) (hc : IsPolyTime fun s => encodeNat (c s))
    (he : IsPolyTime fun s => encodeNat (e s)) :
    IsPolyTime fun s => descBits (a s, b s, c s, e s) := by
  simp only [descBits, bitEncode_desc]
  exact (polyPack ha (polyPack hb (polyPack hc he))).comp polyDelimit

private theorem polyClausePart : IsPolyTime clausePart := by
  have hj : IsPolyTime fun s : Bits => encodeNat (firstFrame s).length :=
    polyFirstFrame.comp polyBinLength
  exact polyFlatMapRange polyNC
    (polyDescBits (polyConst _) hj (polyConst (encodeNat 0)) (polyConst (encodeNat 0)))

private theorem polyCode {sb : Bits → Bits} (h : IsPolyTime sb) :
    IsPolyTime fun s => encodeNat (codeOf (sb s)) := by
  have h' := polyIte (h.comp polyIsEmpty) (polyConst (encodeNat 0))
    (polyIte (polyHead h) (polyConst (encodeNat 1)) (polyConst (encodeNat 2)))
  convert h' using 2 with s
  simp only [codeOf, Function.comp_apply]
  split_ifs <;> rfl

private theorem polySlotPart : IsPolyTime slotPart := by
  have hx : IsPolyTime fun t : Bits => afterFrame (afterFrame t) :=
    polyAfterFrame.comp polyAfterFrame
  have hj : IsPolyTime fun t : Bits => encodeNat (firstFrame (afterFrame t)).length :=
    (polyAfterFrame.comp polyFirstFrame).comp polyBinLength
  have hk : IsPolyTime fun t : Bits => encodeNat (firstFrame t).length :=
    polyFirstFrame.comp polyBinLength
  have hsb : IsPolyTime fun t : Bits =>
      slotBits (afterFrame (afterFrame t)) (firstFrame (afterFrame t)).length
        (firstFrame t).length :=
    polyFrameAt hk (polyFrameAt hj (hx.comp polyTable))
  have hin := polyFlatMapRange (n := fun s => nV (afterFrame s))
    (f := fun s k => descBits (4, (firstFrame s).length, k,
      codeOf (slotBits (afterFrame s) (firstFrame s).length k)))
    (polyAfterFrame.comp polyNV)
    (polyDescBits (polyConst (encodeNat 4)) hj hk (polyCode hsb))
  exact polyFlatMapRange polyNC hin

private theorem polyDescList : IsPolyTime descList := by
  have h := polyAppend (polyConst headPart) (polyAppend polyClausePart polySlotPart)
  convert h using 2 with w
  exact descList_eq

private theorem descList_framed (w : Bits) :
    descList w = framed ((List.range (size w)).map fun u => bitEncode (desc w u)) := by
  simp only [descList, framed, descBits, List.map_map]
  rfl

private theorem frameMarks_descList (w : Bits) :
    frameMarks (descList w) = List.replicate (size w) true := by
  rw [descList_framed, framed, frameMarks_frames, List.length_map, List.length_range]

private theorem frameAt_descList {w : Bits} {u : ℕ} (hu : u < size w) :
    frameAt (encodeNat u) (descList w) = bitEncode (desc w u) := by
  rw [descList_framed, frameAt_framed, List.getD_eq_getElem _ _ (by simpa using hu)]
  simp

private theorem polySize : IsPolyTime fun w : Bits => List.replicate (size w) false := by
  have h := (polyDescList.comp (polyScan marksStep (fun _ => []) false)).comp polyFalses
  convert h using 2 with w
  simp only [Function.comp_apply, falses_eq]
  change _ = List.replicate (frameMarks (descList w)).length false
  rw [frameMarks_descList, List.length_replicate]

private theorem polySizeBin : IsPolyTime fun w : Bits => encodeNat (size w) := by
  have h := (polyDescList.comp (polyScan marksStep (fun _ => []) false)).comp polyBinLength
  convert h using 2 with w
  change _ = encodeNat (frameMarks (descList w)).length
  rw [frameMarks_descList, List.length_replicate]

private def decodeDesc (b : Bits) : Desc :=
  (decodeNat (firstFrame b), decodeNat (firstFrame (afterFrame b)),
    decodeNat (firstFrame (afterFrame (afterFrame b))),
    decodeNat (afterFrame (afterFrame (afterFrame b))))

private theorem decodeDesc_bitEncode (d : Desc) : decodeDesc (bitEncode d) = d := by
  simp [decodeDesc, bitEncode_desc, decode_encodeNat]

private theorem polyEqC {a : Bits → Bits} (ha : IsPolyTime a) (c : ℕ) :
    IsPolyTime fun s => decide (decodeNat (a s) = c) := by
  simpa [decode_encodeNat] using polyNatEq ha (polyConst (encodeNat c))

private theorem polyBeats' {L : Bits → Bool} {D E : Bits → Bits} (hL : IsPolyTime L)
    (hD : IsPolyTime D) (hE : IsPolyTime E) :
    IsPolyTime fun t => beats' (L t) (decodeDesc (D t)) (decodeDesc (E t)) := by
  have tag {F : Bits → Bits} (hF : IsPolyTime F) (c : ℕ) :
      IsPolyTime fun t => ((decodeDesc (F t)).1 == c) := by
    convert polyEqC (hF.comp polyFirstFrame) c using 2 with t
    rw [Bool.eq_iff_iff]
    simp [decodeDesc]
  have lc {F : Bits → Bits} (hF : IsPolyTime F) (c : ℕ) :
      IsPolyTime fun t => ((decodeDesc (F t)).2.2.2 == c) := by
    convert polyEqC (((hF.comp polyAfterFrame).comp polyAfterFrame).comp polyAfterFrame) c
      using 2 with t
    rw [Bool.eq_iff_iff]
    simp [decodeDesc]
  have jq {F G : Bits → Bits} (hF : IsPolyTime F) (hG : IsPolyTime G) :
      IsPolyTime fun t => ((decodeDesc (F t)).2.1 == (decodeDesc (G t)).2.1) := by
    convert polyNatEq ((hF.comp polyAfterFrame).comp polyFirstFrame)
        ((hG.comp polyAfterFrame).comp polyFirstFrame) using 2 with t
    rw [Bool.eq_iff_iff]
    simp [decodeDesc]
  have kq {F G : Bits → Bits} (hF : IsPolyTime F) (hG : IsPolyTime G) :
      IsPolyTime fun t => ((decodeDesc (F t)).2.2.1 == (decodeDesc (G t)).2.2.1) := by
    convert polyNatEq (((hF.comp polyAfterFrame).comp polyAfterFrame).comp polyFirstFrame)
        (((hG.comp polyAfterFrame).comp polyAfterFrame).comp polyFirstFrame) using 2 with t
    rw [Bool.eq_iff_iff]
    simp [decodeDesc]
  have ind {F : Bits → Bits} (hF : IsPolyTime F) : IsPolyTime fun t => inD' (decodeDesc (F t)) :=
    combine Bool.or (tag hF 1) (tag hF 4)
  have hr1 {F : Bits → Bits} (hF : IsPolyTime F) : IsPolyTime fun t => r1 (decodeDesc (F t)) :=
    tag hF 1
  have hr2 {F : Bits → Bits} (hF : IsPolyTime F) : IsPolyTime fun t => r2 (decodeDesc (F t)) :=
    combine Bool.and (polyNotB (tag hF 1)) (lc hF 2)
  have hr0 {F : Bits → Bits} (hF : IsPolyTime F) : IsPolyTime fun t => r0 (decodeDesc (F t)) :=
    combine Bool.and (polyNotB (hr1 hF)) (polyNotB (hr2 hF))
  have hcomp {F G : Bits → Bits} (hF : IsPolyTime F) (hG : IsPolyTime G) :
      IsPolyTime fun t => comp' (decodeDesc (F t)) (decodeDesc (G t)) :=
    combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and (tag hF 4) (tag hG 4))
      (lc hF 1)) (lc hG 2)) (kq hF hG)
  have hless : IsPolyTime fun t => less' (L t) (decodeDesc (D t)) (decodeDesc (E t)) :=
    combine Bool.or (combine Bool.or (combine Bool.and (hr0 hD) (polyNotB (hr0 hE)))
      (combine Bool.and (hr1 hD) (hr2 hE)))
      (combine Bool.and (combine Bool.or (combine Bool.or
        (combine Bool.and (hr0 hD) (hr0 hE)) (combine Bool.and (hr1 hD) (hr1 hE)))
        (combine Bool.and (hr2 hD) (hr2 hE))) hL)
  have hto {F G : Bits → Bits} (hF : IsPolyTime F) (hG : IsPolyTime G) :
      IsPolyTime fun t => toOut' (decodeDesc (F t)) (decodeDesc (G t)) :=
    combine Bool.or (combine Bool.and (tag hG 2) (tag hF 1))
      (combine Bool.and (combine Bool.and (combine Bool.and (tag hG 3) (tag hF 4)) (jq hF hG))
        (polyNotB (lc hF 0)))
  have hT : IsPolyTime fun _ : Bits => true := by
    exact (polyConst []).comp polyIsEmpty
  have hF : IsPolyTime fun _ : Bits => false := by simpa using polyNotB hT
  exact polyIteB (tag hD 0) (ind hE) (polyIteB (tag hE 0) (polyNotB (ind hD))
    (polyIteB (ind hD)
      (polyIteB (ind hE) (polyIteB (hcomp hD hE) hF
        (polyIteB (hcomp hE hD) hT hless)) (hto hD hE))
      (polyIteB (ind hE) (polyNotB (hto hE hD)) hL)))

private def arcBody (t : Bits) : Bits :=
  if (!decide (decodeNat (encodeNat (firstFrame (afterFrame t)).length) =
        decodeNat (encodeNat (firstFrame t).length)) &&
      beats' (decide (decodeNat (encodeNat (firstFrame (afterFrame t)).length) <
          decodeNat (encodeNat (firstFrame t).length)))
        (decodeDesc (frameAt (encodeNat (firstFrame (afterFrame t)).length)
          (descList (afterFrame (afterFrame t)))))
        (decodeDesc (frameAt (encodeNat (firstFrame t).length)
          (descList (afterFrame (afterFrame t))))))
  then delimit (delimit (encodeNat (firstFrame (afterFrame t)).length) ++
    encodeNat (firstFrame t).length)
  else []

private theorem polyArcBody : IsPolyTime arcBody := by
  have hx : IsPolyTime fun t : Bits => afterFrame (afterFrame t) :=
    polyAfterFrame.comp polyAfterFrame
  have hu : IsPolyTime fun t : Bits => encodeNat (firstFrame (afterFrame t)).length :=
    (polyAfterFrame.comp polyFirstFrame).comp polyBinLength
  have hv : IsPolyTime fun t : Bits => encodeNat (firstFrame t).length :=
    polyFirstFrame.comp polyBinLength
  have hD := polyFrameAt hu (hx.comp polyDescList)
  have hE := polyFrameAt hv (hx.comp polyDescList)
  exact polyIte (combine Bool.and (polyNotB (polyNatEq hu hv)) (polyBeats' (polyNatLt hu hv) hD hE))
    ((polyPack hu hv).comp polyDelimit) (polyConst [])

private def bodyR (x : Bits) (u v : ℕ) : Bits :=
  arcBody (delimit (List.replicate v false) ++ (delimit (List.replicate u false) ++ x))

private theorem bodyR_eq {x : Bits} {u v : ℕ} (hu : u < size x) (hv : v < size x) :
    bodyR x u v =
      if (u != v && beats x u v) then delimit (delimit (encodeNat u) ++ encodeNat v) else [] := by
  simp only [bodyR, arcBody, firstFrame_delimit, afterFrame_delimit, List.length_replicate,
    decode_encodeNat, frameAt_descList hu, frameAt_descList hv, decodeDesc_bitEncode, beats_eq]
  simp [bne_iff_ne]

private theorem polyArcs : IsPolyTime arcBits := by
  have hin := polyFlatMapRange (n := fun s => size (afterFrame s))
    (f := fun s v => bodyR (afterFrame s) (firstFrame s).length v) (polyAfterFrame.comp polySize)
    (by
      convert polyArcBody using 2 with t
      simp [bodyR, arcBody])
  have h := polyFlatMapRange (n := size) (f := fun x u => (List.range (size x)).flatMap (bodyR x u))
    polySize hin
  convert h using 2 with x
  refine List.flatMap_congr fun u hu => List.flatMap_congr fun v hv => ?_
  exact (bodyR_eq (List.mem_range.mp hu) (List.mem_range.mp hv)).symm

private theorem polyTarget : IsPolyTime fun w : Bits => bitEncode (target w) := by
  have h := polyPack polySizeBin (polyPack polyArcs (polyConst (encodeNat 0)))
  convert h using 2 with w
  change delimit (encodeNat (size w)) ++ (delimit (bitEncode (arcs w)) ++ encodeNat 0) = _
  rw [bitEncode_arcs]

end Poly

/-- **3SAT reduces to BANKS WINNER.** The reduction is polynomial-time and preserves the decision
on every bit string.

For the underlying NP-hardness result: Woeginger (2003); Brandt, Fischer and Harrenstein (2007).
-/
public theorem sat3Dec_polyManyOneRed_banksWinner :
    Cslib.Complexity.PolyManyOneRed
      Cslib.Complexity.Karp.sat3Dec banksWinnerDec := by
  apply (Cslib.Complexity.CookLevin.Hardness.denseSatDec_npHard _
    Cslib.Complexity.SatVerifier.Machine.sat3Dec_mem_NP).trans
  refine ⟨fun w => BitstringEncoding.bitEncode (target w), polyTarget, fun w => ?_⟩
  simp only [Cslib.Complexity.DenseSAT.denseSatDec, banksWinnerDec,
    BitstringEncoding.bitDecode_bitEncode]
  rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_eq]
  change (∃ a, cnfSat (decodeCNF w) a) ↔ _
  exact ⟨fun ⟨_, ha⟩ => ⟨target_wellFormed, feasible_of_sat ha⟩, fun ⟨_, h⟩ => sat_of_feasible h⟩

end MetaMathlibExt.Complexity.NPComplete.BanksWinner
