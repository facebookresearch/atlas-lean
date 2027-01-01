/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Order.RunningMinimum.PrefixArea

/-!
# Purchases and tank replay on a prescribed route

A row `(p,d)` is the unit price at a station and the fuel consumed on the immediately
following leg. There is no choice of route, no purchase size quantum, no stop fee and
no terminal resale. Initial fuel is already on board and incurs no purchase charge.
-/

@[expose] public section
namespace Cslib.Algorithms.Lean.RouteFuel
open RunningMinimum
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **A valid initial tank and a traversable sequence of priced legs.** Negative prices
or consumptions are outside this model. A zero-length leg is allowed, and stations at
the same position retain their individual prices and positions in the list.

Source: fixed-route purchasing model defined here. -/
def Valid (C f : K) (r : List (K × K)) :=
  0 ≤ f ∧ f ≤ C ∧ ∀ s ∈ r, 0 ≤ s.1 ∧ 0 ≤ s.2 ∧ s.2 ≤ C

/-- **Feasibility of an entire list of fuel purchases with the given terminal fuel.**
`Trip C f r qs t` holds when `qs` has exactly one entry per row of `r` (zeros included)
and, going through the rows in order with the stock starting at `f`, at each row `(p, d)`
with purchase `q` and arrival stock `g`: `0 ≤ g ≤ C`, `0 ≤ p`, `0 ≤ d`, `0 ≤ q`,
`g + q ≤ C` and `d ≤ g + q`, the next arrival stock being `g + q - d`; and the stock left
after the last row lies in `[0, C]` and equals `t`. In particular every price, every
consumption and every purchase is nonnegative and the initial stock lies in `[0, C]`.

Source: defined here. -/
def Trip (C f : K) : List (K × K) → List K → K → Prop
  | [],[],t => 0 ≤ f ∧ f ≤ C ∧ t = f
  | (p,d)::l,q::qs,t => 0 ≤ f ∧ f ≤ C ∧ 0 ≤ p ∧ 0 ≤ d ∧ 0 ≤ q ∧ f+q ≤ C ∧
      d ≤ f+q ∧ Trip C (f+q-d) l qs t
  | _,_,_ => False

/-- **Total amount paid in money.** Prices are multiplied by quantities at the original
station positions, not by the number of stations at which a purchase occurs. Theorems
about feasible plans use complete lists. This function alone sums only the paired prefix if
the lengths differ; `replay` rejects such a plan.

Source: fixed-route additive purchasing objective here. -/
def bill : List (K × K) → List K → K
  | (p,_)::r,q::qs => p*q + bill r qs
  | _,_ => 0

omit [IsStrictOrderedRing K] in
/-- **A feasible replay certifies traversability, aligned lengths and terminal bounds.**
A leg longer than the whole tank is impossible regardless of earlier purchases.

Source: immediate consequences of the tank constraints proved here. -/
theorem trip_spec {C f t : K} {r qs} (h : Trip C f r qs t) :
    Valid C f r ∧ qs.length = r.length ∧ 0 ≤ t ∧ t ≤ C := by
  induction r generalizing f qs with
  | nil => cases qs with
           | nil => obtain ⟨lo,hi,rfl⟩ := h; exact ⟨⟨lo,hi,by simp⟩,rfl,lo,hi⟩
           | cons => contradiction
  | cons s l ih =>
    obtain ⟨p,d⟩ := s; cases qs with
    | nil => contradiction
    | cons q qs =>
      obtain ⟨lo,hi,hp,hd,_,cap,enough,tail⟩ := h
      obtain ⟨ok,len,tl,th⟩ := ih tail
      refine ⟨⟨lo,hi,?_⟩,by simp [len],tl,th⟩; intro a ma
      rcases List.mem_cons.mp ma with rfl|m
      · exact ⟨hp,hd,enough.trans cap⟩
      · exact ok.2.2 _ m

/-- **Check a proposed purchase list and return its terminal fuel and total bill.**
`replay C f r qs` goes through the rows of `r` and the entries of `qs` in order with the
stock starting at `f`. At each row `(p, d)` with purchase `q` and arrival stock `g` it
checks `0 ≤ g ≤ C`, `0 ≤ p`, `0 ≤ d`, `0 ≤ q`, `g + q ≤ C` and `d ≤ g + q`, and moves on
with stock `g + q - d`; after the last row it checks that the stock `t` lies in `[0, C]`.
It returns `some (t, v)`, where `v` is the sum of `p * q` over the rows, when every check
passes and the two lists have the same length, and `none` otherwise. No optimization is
run by this verifier.

Source: defined here. -/
def replay (C f : K) : List (K × K) → List K → Option (K × K)
  | [],[] => if 0 ≤ f ∧ f ≤ C then some (f,0) else none
  | (p,d)::l,q::qs =>
    if 0 ≤ f ∧ f ≤ C ∧ 0 ≤ p ∧ 0 ≤ d ∧ 0 ≤ q ∧ f+q ≤ C ∧ d ≤ f+q then
      (replay C (f+q-d) l qs).map (fun (t,v) => (t,p*q+v)) else none
  | _,_ => none

omit [IsStrictOrderedRing K] in
/-- **The independent verifier accepts exactly the feasible schedule with its real
terminal state and complete monetary bill.**

Source: induction on replay of purchases, proved here. -/
theorem replay_iff {C f t v : K} {r qs} :
    replay C f r qs = some (t,v) ↔ Trip C f r qs t ∧ bill r qs = v := by
  induction r generalizing f qs v with
  | nil => cases qs with
           | nil => by_cases ok : 0 ≤ f ∧ f ≤ C <;> simp [Trip,replay,bill,ok] <;> grind
           | cons => simp [replay,Trip]
  | cons s l ih =>
    obtain ⟨p,d⟩ := s; cases qs with
    | nil => simp [replay,Trip]
    | cons q qs =>
      rw [replay]; split
      next ok =>
        constructor
        · intro eq; obtain ⟨⟨z,u⟩,ret,pair⟩ := Option.map_eq_some_iff.mp eq
          obtain ⟨rfl,rfl⟩ := Prod.mk.inj pair; obtain ⟨ht,hv⟩ := ih.mp ret
          exact ⟨⟨ok.1,ok.2.1,ok.2.2.1,ok.2.2.2.1,ok.2.2.2.2.1,ok.2.2.2.2.2.1,ok.2.2.2.2.2.2,ht⟩,
            congrArg (p*q+·) hv⟩
        · rintro ⟨⟨_,_,_,_,_,_,_,ht⟩,rfl⟩; rw [ih.mpr ⟨ht,rfl⟩]; rfl
      next no => simp [Trip,bill]; grind

end Cslib.Algorithms.Lean.RouteFuel
