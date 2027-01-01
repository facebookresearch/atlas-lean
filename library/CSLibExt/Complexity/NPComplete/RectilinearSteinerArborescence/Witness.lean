/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RectilinearSteinerArborescence.Refine
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import Mathlib.Data.Finset.Prod

/-!
# Certificates on terminal grid lines

A certificate lists incoming edges. For a grid tree on the axes through the origin and terminals
of a decoded instance, the endpoints lie on these axes and the targets are distinct. This bounds
the number of edges quadratically in the input length and the encoded certificate length
cubically. The adjacency test scans the coordinate list without sorting it.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearSteinerArborescence.Witness

open BitstringEncoding ComplexityTheory Computability
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MinimumEquivalentDigraph (length_encode_list_le size_decodeNat_le)

/-- A list of terminal points paired with the length budget. -/
abbrev Inst := RectilinearSteinerArborescenceInstance

/-- A proposed list of directed edges on the terminal grid. -/
abbrev Cert := List GridEdge

/-- An instance paired with a candidate certificate. -/
abbrev Input := Inst × Cert

/-- Zero followed by the horizontal coordinates of all terminals. -/
def xs (i : Inst) : List ℕ := 0 :: i.1.map Prod.fst

/-- Zero followed by the vertical coordinates of all terminals. -/
def ys (i : Inst) : List ℕ := 0 :: i.1.map Prod.snd

/-- The origin followed by all edge targets in certificate order. -/
def nodes (es : Cert) : List Point := (0, 0) :: es.map Prod.snd

/-- Test that `a < b` and that the axis list has no entry strictly between them. -/
def next (axis : List ℕ) (a b : ℕ) : Bool :=
  decide (a < b) && axis.all fun t => !(decide (a < t) && decide (t < b))

/-- Check that the edge starts at a listed node and advances horizontally or vertically with no
intervening coordinate on the corresponding axis. -/
def good (q : Input) (e : GridEdge) : Bool :=
  decide (e.1 ∈ nodes q.2) &&
    ((decide (e.1.2 = e.2.2) && next (xs q.1) e.1.1 e.2.1) ||
     (decide (e.1.1 = e.2.1) && next (ys q.1) e.1.2 e.2.2))

/-- Test for a positive budget, coverage of all terminals, distinct nodes on the terminal grid,
valid directed steps and total length within budget. -/
def check (q : Input) : Bool :=
  decide (0 < q.1.2) &&
  (q.1.1.all fun p => decide (p ∈ nodes q.2)) &&
  ((nodes q.2).all fun p => decide (p.1 ∈ xs q.1) && decide (p.2 ∈ ys q.1)) &&
  decide (nodes q.2).Nodup && q.2.all (good q) && !decide (q.1.2 < (q.2.map distStep).sum)

private theorem next_iff (axis : List ℕ) (a b : ℕ) :
    next axis a b = true ↔ adjacent axis.toFinset a b := by
  simp only [next, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true',
    ← Bool.not_eq_true, adjacent, List.mem_toFinset]
  exact and_congr_right fun _ => forall_congr' fun _ => imp_congr_right fun _ => by omega

/-- The checker accepts an instance and edge list exactly when the instance is well formed and
the edges form a grid tree on its terminal axes with zero included. -/
theorem check_iff (i : Inst) (es : Cert) : check (i, es) = true ↔
    WellFormed i ∧ GridTree (xs i).toFinset (ys i).toFinset i es := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, good, Bool.or_eq_true,
    next_iff, Bool.not_eq_true', decide_eq_false_iff_not, not_lt, WellFormed, GridTree,
    List.mem_toFinset, and_assoc]
  rfl

/-- An instance is feasible exactly when some edge list forms a grid tree within budget on the
axes through the origin and terminals. -/
theorem feasible_iff (i : Inst) : RectilinearSteinerArborescenceFeasible i ↔
    ∃ es, GridTree (xs i).toFinset (ys i).toFinset i es := by
  exact grid_iff _ _ _ (List.mem_toFinset.mpr List.mem_cons_self)
    (List.mem_toFinset.mpr List.mem_cons_self) fun p hp =>
      ⟨List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_map_of_mem hp)),
       List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_map_of_mem hp))⟩

private theorem sizes {x : List Bool} {i : Inst} (hi : bitDecode x = some i) :
    (∀ a ∈ xs i, Nat.size a ≤ x.length) ∧ (∀ b ∈ ys i, Nat.size b ≤ x.length) := by
  have hpart (w : List Bool) (p : Point) (h : bitDecode w = some p) :
      max p.1.size p.2.size ≤ w.length := by
    obtain ⟨a, b⟩ := p
    obtain ⟨u, v, rfl, hu, hv⟩ := decoded_pair_parts h
    have ha := size_decodeNat_le u
    have hb := size_decodeNat_le v
    rw [Option.some.inj hu] at ha
    rw [Option.some.inj hv] at hb
    simp only [List.length_append, length_delimit]
    omega
  obtain ⟨P, k⟩ := i
  obtain ⟨u, v, rfl, hu, _⟩ := decoded_pair_parts hi
  have hsum := sum_le_of_decode (fun p : Point => max p.1.size p.2.size) hpart hu
  have hz (p : Point) (hp : p ∈ P) : max p.1.size p.2.size ≤ (delimit u ++ v).length := by
    refine (List.le_sum_of_mem (List.mem_map_of_mem hp)).trans (hsum.trans ?_)
    simp only [List.length_append, length_delimit]
    omega
  constructor
  · intro a ha
    rcases List.mem_cons.mp ha with rfl | h
    · simp
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
    exact (le_max_left _ _).trans (hz p hp)
  · intro b hb
    rcases List.mem_cons.mp hb with rfl | h
    · simp
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
    exact (le_max_right _ _).trans (hz p hp)

/-- If `x` decodes to `i` and `es` is a grid tree for `i` on its terminal axes including zero,
the encoded edge list has length at most `(n + 1) ^ 2 * (18 * n + 9)` for `n = x.length`. -/
theorem short {x : List Bool} {i : Inst} {es : Cert} (hi : bitDecode x = some i)
    (ht : GridTree (xs i).toFinset (ys i).toFinset i es) :
    (bitEncode es).length ≤ (x.length + 1) ^ 2 * (18 * x.length + 9) := by
  obtain ⟨_, hb, hn, hp, _⟩ := ht
  obtain ⟨hx, hy⟩ := sizes hi
  have hcard : es.length ≤ (x.length + 1) ^ 2 := by
    have hle : (nodes es).toFinset ⊆ (xs i).toFinset ×ˢ (ys i).toFinset := by
      intro p h
      exact Finset.mem_product.mpr (hb p (List.mem_toFinset.mp h))
    have hcount := Finset.card_le_card hle
    rw [List.toFinset_card_of_nodup (show (nodes es).Nodup from hn), Finset.card_product]
      at hcount
    have hm : i.1.length ≤ x.length := decoded_fst_list_length_le hi
    have hL : (xs i).toFinset.card ≤ x.length + 1 := by
      refine le_trans (List.toFinset_card_le _) ?_
      simpa only [xs, List.length_cons, List.length_map] using Nat.succ_le_succ hm
    have hR : (ys i).toFinset.card ≤ x.length + 1 := by
      refine le_trans (List.toFinset_card_le _) ?_
      simpa only [ys, List.length_cons, List.length_map] using Nat.succ_le_succ hm
    rw [pow_two]
    exact le_trans (by simp [nodes] : es.length ≤ (nodes es).length)
      (hcount.trans (Nat.mul_le_mul hL hR))
  have hnode (p : Point) (h : p ∈ nodes es) : (bitEncode p).length ≤ 3 * x.length + 1 := by
    have ha := hx _ (List.mem_toFinset.mp (hb _ h).1)
    have hb' := hy _ (List.mem_toFinset.mp (hb _ h).2)
    rw [PolyRaw.encode_prod, List.length_append, length_delimit, PolyRaw.encode_nat,
      PolyRaw.encode_nat, BinaryNatEncoding.length_encodeNat, BinaryNatEncoding.length_encodeNat]
    omega
  have hedge (e) (h : e ∈ es) : (bitEncode e).length ≤ 9 * x.length + 4 := by
    have ha := hnode _ (hp _ h).1
    have hb' := hnode e.2 (List.mem_cons_of_mem _ (List.mem_map_of_mem h))
    rw [PolyRaw.encode_prod, List.length_append, length_delimit]
    omega
  exact (length_encode_list_le es _ hedge).trans (Nat.mul_le_mul hcard (by omega))

end MetaMathlibExt.Complexity.NPComplete.RectilinearSteinerArborescence.Witness
