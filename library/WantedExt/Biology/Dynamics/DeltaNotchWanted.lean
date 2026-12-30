/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.SystemsBiology.AsynchronousBooleanNetwork
public import Mathlib.Combinatorics.SimpleGraph.VertexCover
public import Mathlib.Data.Fin.Tuple.Basic

/-!
# Fixed points of Boolean Delta–Notch networks

The target pairs elimination of one Boolean coordinate with the fixed-point characterisations
for lateral inhibition on a graph of cells.
-/

public section

namespace DeltaNotch

open AsynchronousBooleanNetwork (transitionGraph)
open Function (IsFixedPt)
open Relation (ReflTransGen)
open WantedExt.Biology.AttractorsReachabilityWanted (IsAttractor)

/-- **Delta–Notch fixed points are minimal vertex covers.** The roadmap attributes the following
claims to Tonello and Siebert.

* In a Boolean network on `m + 1` bits whose last output is independent of the last input,
  append that output (evaluated with last bit zero) to lift a state on `m` bits. The reduced
  map takes the first `m` outputs on this lift. A state is fixed exactly when its lift is fixed,
  and asynchronous reachability lifts between the two lifted endpoints. Each step changes one
  bit to its prescribed value; zero steps are allowed.
* On any finite simple cell graph, Delta updates to the complement of Notch. Notch turns on
  exactly when at least one neighbour has high Delta. In the reduced map Delta is replaced by
  the complement of Notch. A Notch state is fixed for this map exactly when its high set is an
  inclusion-minimal vertex cover; the low set is then independent. Full fixed points are exactly
  these states paired with their complements.
* For any natural threshold `k` in place of one, a reduced fixed point is exactly a state whose
  high set `Q` meets every set consisting of a cell and `k` of its neighbours and satisfies
  `|S(i) ∩ Q| + k ≤ |S(i)|` for each `i ∈ Q`, where `S(i)` is the neighbour set of `i`.
  Full fixed points are exactly these states paired with their complements. This includes
  `k = 0` and thresholds above a cell's degree. Every asynchronous attractor of the reduced
  threshold map (a nonempty set equal to the reachable set of each member) is a singleton
  fixed point.

Source: [E. Tonello and H. Siebert, *Boolean analysis of lateral inhibition*
(§2.1, Theorem 2.1, §3, Theorems 3.1 and 5.1)][tonello2020boolean] (not read; unverified). -/
theorem_wanted fixedPoints_and_elimination :
    (∀ (m : ℕ) (f : (Fin (m + 1) → Bool) → Fin (m + 1) → Bool),
      let appendBit (x : Fin m → Bool) (b : Bool) := Fin.snoc (α := fun _ => Bool) x b
      let lastBit (x : Fin m → Bool) (b : Bool) := f (appendBit x b) (Fin.last m)
      let liftState (x : Fin m → Bool) := appendBit x (lastBit x false)
      let reduced (x : Fin m → Bool) (i : Fin m) := f (liftState x) i.castSucc
      (∀ x, lastBit x false = lastBit x true) →
        (∀ x, IsFixedPt reduced x ↔ IsFixedPt f (liftState x)) ∧
        (∀ x y, ReflTransGen (transitionGraph reduced).Adj x y →
          ReflTransGen (transitionGraph f).Adj (liftState x) (liftState y))) ∧
    (∀ (L : ℕ) (G : SimpleGraph (Fin L)),
      let high (x : Fin L → Bool) := {i | x i = true}
      let flipBits (x : Fin L → Bool) (i : Fin L) := !x i
      let activate (k : ℕ) (d : Fin L → Bool) (i : Fin L) :=
        decide (k ≤ (G.neighborSet i ∩ high d).ncard)
      let full (k : ℕ) (s : (Fin L → Bool) × (Fin L → Bool)) :=
        (activate k s.2, flipBits s.1)
      let reduced (k : ℕ) (n : Fin L → Bool) := activate k (flipBits n)
      (∀ n, (IsFixedPt (reduced 1) n ↔ Minimal G.IsVertexCover (high n)) ∧
        (IsFixedPt (reduced 1) n → G.IsIndepSet (high n)ᶜ) ∧
        (∀ d, IsFixedPt (full 1) (n, d) ↔ d = flipBits n ∧ Minimal G.IsVertexCover (high n))) ∧
      (∀ k : ℕ,
        let transversal (Q : Set (Fin L)) :=
          (∀ i, ∀ H ⊆ G.neighborSet i, H.ncard = k → (insert i H ∩ Q).Nonempty) ∧
          (∀ i ∈ Q, (G.neighborSet i ∩ Q).ncard + k ≤ (G.neighborSet i).ncard)
        (∀ n, (IsFixedPt (reduced k) n ↔ transversal (high n)) ∧
          (∀ d, IsFixedPt (full k) (n, d) ↔ d = flipBits n ∧ transversal (high n))) ∧
        (∀ A, IsAttractor (transitionGraph (reduced k)).Adj A →
          ∃ n, A = {n} ∧ IsFixedPt (reduced k) n)))

end DeltaNotch
