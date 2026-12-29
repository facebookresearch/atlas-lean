/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Nodup

/-!
# Local transitions for the geometric traveling salesman reduction

A tile with a single left connection has the same single right connection. Both
vertical detours can be taken only at a matching literal.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.GeometricTravelingSalesman.Layout

-- The last four vertex numbers denote the left, right, upper and lower interfaces.
-- An edge of the tile is listed at both endpoints, smaller number first.
def incident : List (ℕ × List (ℕ × ℕ)) := [
  (0, [(0, 1), (0, 4)]),
  (1, [(0, 1), (1, 2), (1, 5), (1, 38)]),
  (2, [(1, 2), (2, 3), (2, 6), (2, 38)]),
  (3, [(2, 3), (3, 7)]),
  (4, [(0, 4), (4, 5), (4, 8)]),
  (5, [(1, 5), (4, 5), (5, 6), (5, 9)]),
  (6, [(2, 6), (5, 6), (6, 7), (6, 10)]),
  (7, [(3, 7), (6, 7), (7, 11)]),
  (8, [(4, 8), (8, 9), (8, 13)]),
  (9, [(5, 9), (8, 9), (9, 10), (9, 14)]),
  (10, [(6, 10), (9, 10), (10, 11), (10, 15)]),
  (11, [(7, 11), (10, 11), (11, 16)]),
  (12, [(12, 13), (12, 18), (12, 36)]),
  (13, [(8, 13), (12, 13), (13, 14), (13, 19)]),
  (14, [(9, 14), (13, 14), (14, 20)]),
  (15, [(10, 15), (15, 16), (15, 21)]),
  (16, [(11, 16), (15, 16), (16, 17), (16, 22)]),
  (17, [(16, 17), (17, 23), (17, 37)]),
  (18, [(12, 18), (18, 19), (18, 36)]),
  (19, [(13, 19), (18, 19), (19, 20), (19, 24)]),
  (20, [(14, 20), (19, 20), (20, 25)]),
  (21, [(15, 21), (21, 22), (21, 26)]),
  (22, [(16, 22), (21, 22), (22, 23), (22, 27)]),
  (23, [(17, 23), (22, 23), (23, 37)]),
  (24, [(19, 24), (24, 25), (24, 28)]),
  (25, [(20, 25), (24, 25), (25, 26), (25, 29)]),
  (26, [(21, 26), (25, 26), (26, 27), (26, 30)]),
  (27, [(22, 27), (26, 27), (27, 31)]),
  (28, [(24, 28), (28, 29), (28, 32)]),
  (29, [(25, 29), (28, 29), (29, 30), (29, 33)]),
  (30, [(26, 30), (29, 30), (30, 31), (30, 34)]),
  (31, [(27, 31), (30, 31), (31, 35)]),
  (32, [(28, 32), (32, 33)]),
  (33, [(29, 33), (32, 33), (33, 34), (33, 39)]),
  (34, [(30, 34), (33, 34), (34, 35), (34, 39)]),
  (35, [(31, 35), (34, 35)])]

def cuts : List (List ℕ × List (ℕ × ℕ)) := [
  ([5, 6, 9, 10],
   [(1, 5), (2, 6), (4, 5), (6, 7), (8, 9), (9, 14), (10, 11), (10, 15)]),
  ([25, 26, 29, 30],
   [(20, 25), (21, 26), (24, 25), (26, 27), (28, 29), (29, 33), (30, 31), (30, 34)])]

def countB : ℕ → List Bool → Bool
  | 0, [] => true
  | _ + 1, [] => false
  | 0, x :: l => !x && countB 0 l
  | n + 1, x :: l => (x && countB n l) || (!x && countB (n + 1) l)

theorem countB_iff (n : ℕ) (l : List Bool) : countB n l = true ↔ l.count true = n := by
  induction l generalizing n with
  | nil => cases n <;> simp [countB]
  | cons x l ih => cases n <;> cases x <;> simp [countB, ih]

-- The four contacts between a cap and the middle band. Equal adjacent pairs cost
-- no information; a mismatch with a detour requires both outer contacts and a gate.
private def signature (a b c d active gate : Bool) : Prop :=
  (a = b ∧ c = d) ∨ (a = d ∧ b = c ∧ (active = true → a = true ∧ gate = true))

private def degrees (e : ℕ → ℕ → Bool) (l : List (ℕ × List (ℕ × ℕ))) : Bool :=
  l.all fun r => countB 2 (r.2.map fun p => e p.1 p.2)

private theorem upper_signature (e : ℕ → ℕ → Bool) (neg : Bool)
    (hd : degrees e (incident.take 12) = true)
    (hc : (cuts.take 1 |>.all fun r => r.2.any fun p => e p.1 p.2) = true)
    (hneg : (e 4 5 || e 6 7) = true → neg = true) (ht : e 1 38 = e 2 38) :
    signature (e 8 13) (e 9 14) (e 10 15) (e 11 16) (e 1 38) neg := by
  simp only [degrees, incident, cuts, List.take_succ_cons, List.take_zero, List.all_cons,
    List.all_nil, List.map_cons, List.map_nil, countB, List.any_cons, List.any_nil, Bool.and_false,
    Bool.and_true, Bool.or_false, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hd hc
  unfold signature
  grind (splits := 48) only

private theorem lower_signature (e : ℕ → ℕ → Bool) (pos : Bool)
    (hd : degrees e (incident.drop 24) = true)
    (hc : (cuts.drop 1 |>.all fun r => r.2.any fun p => e p.1 p.2) = true)
    (hpos : (e 28 29 || e 30 31) = true → pos = true) (hb : e 33 39 = e 34 39) :
    signature (e 19 24) (e 20 25) (e 21 26) (e 22 27) (e 33 39) pos := by
  simp only [degrees, incident, cuts, List.drop_succ_cons, List.drop_zero, List.all_cons,
    List.all_nil, List.map_cons, List.map_nil, countB, List.any_cons, List.any_nil, Bool.and_false,
    Bool.and_true, Bool.or_false, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hd hc
  unfold signature
  grind (splits := 48) only

-- The upper gate may open only for a negative literal, the lower only for a positive one.
theorem tile_logic (e : ℕ → ℕ → Bool) (neg pos state : Bool)
    (hd : (incident.all fun r => countB 2 (r.2.map fun p => e p.1 p.2)) = true)
    (hc : (cuts.all fun r => r.2.any fun p => e p.1 p.2) = true)
    (hneg : (e 4 5 || e 6 7) = true → neg = true)
    (hpos : (e 28 29 || e 30 31) = true → pos = true)
    (hl : e 12 36 = !state) (hl' : e 18 36 = state)
    (ht : e 1 38 = e 2 38) (hb : e 33 39 = e 34 39) :
    e 17 37 = (!state) ∧ e 23 37 = state ∧
      (e 1 38 = true → e 33 39 = true → (if state then pos else neg) = true) := by
  have hs : incident = (incident.take 12 ++ (incident.drop 12).take 12) ++ incident.drop 24 :=
    by rfl
  rw [hs, List.all_append, List.all_append, Bool.and_eq_true, Bool.and_eq_true] at hd
  rw [show cuts = cuts.take 1 ++ cuts.drop 1 by rfl, List.all_append, Bool.and_eq_true] at hc
  have hu := upper_signature e neg hd.1.1 hc.1 hneg ht
  have hlw := lower_signature e pos hd.2 hc.2 hpos hb
  have hm := hd.1.2
  clear hd hc hneg hpos ht hb hs
  simp only [incident, List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero,
    List.all_cons, List.all_nil, List.map_cons, List.map_nil, countB, Bool.and_false, Bool.and_true,
    Bool.or_false, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hm
  unfold signature at hu hlw
  grind (splits := 48) only

end MetaMathlibExt.Complexity.NPComplete.GeometricTravelingSalesman.Layout
