/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.FreeCellDefs

/-!
# GENERALIZED FREECELL: the task built from a 3-CNF formula

For a formula with `k` variables `0, …, k - 1` and `m` clauses of three literals, this module
builds a task with no free cell whose piles are named by `PileId`.

* The clock pile holds the unnamed cards below the pairs `z j`, `b j` for successive clauses,
  with the pair for clause zero on top when `m > 0`. The `z` cards are the lowest spades. The
  aces of the other suits are unnamed.
* Variable `i` has two literal piles topped by the red twins `p i` and `q i`. Below each top lie
  the resources for that literal. The sink `s i` is exposed initially; its twin lies under the
  spade `guard i`.
* During the clause phase (`m > 0`, before the last `z` reaches the foundations), only the `z`
  cards can go home. A blocker leaving the clock must land on the first resource of its clause
  or on `y j`. The card `g j` initially covering `y j` can land only on the second or third
  resource. When a literal pile loses its top, the top must be on the variable's sink.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.FreeCell.Internal.Gadget

variable (k m : ℕ)

/-! ### Cards -/

def zC (j : ℕ) : Card := (3, j + 1)
def guardC (i : ℕ) : Card := (3, m + 1 + i)
def wv (i : ℕ) : ℕ := m + k + 2 + 3 * i
def pC (i : ℕ) : Card := (0, wv k m i)
def qC (i : ℕ) : Card := (1, wv k m i)
def sC (i : ℕ) : Card := (2, wv k m i + 1)
def stC (i : ℕ) : Card := (3, wv k m i + 1)
def cv (j : ℕ) : ℕ := m + 4 * k + 2 + 6 * j
def bC (j : ℕ) : Card := (2, cv k m j)
def r1C (j : ℕ) : Card := (0, cv k m j + 1)
def yC (j : ℕ) : Card := (1, cv k m j + 1)
def d1C (j : ℕ) : Card := (2, cv k m j + 2)
def gC (j : ℕ) : Card := (2, cv k m j + 3)
def r2C (j : ℕ) : Card := (0, cv k m j + 4)
def r3C (j : ℕ) : Card := (1, cv k m j + 4)
def d2C (j : ℕ) : Card := (2, cv k m j + 5)
def d3C (j : ℕ) : Card := (3, cv k m j + 5)
def iv : ℕ := 7 * m + 4 * k + 3
def inertC (t : ℕ) : Card := (0, iv k m + t)
/- The suit length of the task. -/
def suitLen : ℕ := iv k m + 2 * k + m

/- The top card of the literal pile of variable `i` with sign `σ`. -/
def topC (i : ℕ) (σ : Bool) : Card := if σ then pC k m i else qC k m i

/- The resource of the literal at position `pos` of clause `j`. -/
def resC (j pos : ℕ) : Card :=
  if pos = 0 then r1C k m j else if pos = 1 then r2C k m j else r3C k m j

/- The dump of the resource at position `pos` of clause `j`. -/
def dumpC (j pos : ℕ) : Card :=
  if pos = 0 then d1C k m j else if pos = 1 then d2C k m j else d3C k m j

/-! ### Roles of the named cards -/

/- The roles of the named cards. -/
inductive Role
  | z (j : ℕ) | b (j : ℕ) | r1 (j : ℕ) | y (j : ℕ) | d1 (j : ℕ) | g (j : ℕ) | r2 (j : ℕ)
  | r3 (j : ℕ) | d2 (j : ℕ) | d3 (j : ℕ) | guard (i : ℕ) | p (i : ℕ) | q (i : ℕ) | s (i : ℕ)
  | st (i : ℕ) | inert (t : ℕ)
  deriving DecidableEq

/- The card of a role. -/
def Role.card : Role → Card
  | .z j => zC j | .b j => bC k m j | .r1 j => r1C k m j | .y j => yC k m j
  | .d1 j => d1C k m j | .g j => gC k m j | .r2 j => r2C k m j | .r3 j => r3C k m j
  | .d2 j => d2C k m j | .d3 j => d3C k m j | .guard i => guardC m i | .p i => pC k m i
  | .q i => qC k m i | .s i => sC k m i | .st i => stC k m i | .inert t => inertC k m t

/- The roles that occur for `k` variables and `m` clauses. -/
def Role.Valid : Role → Prop
  | .z j | .b j | .r1 j | .y j | .d1 j | .g j | .r2 j | .r3 j | .d2 j | .d3 j => j < m
  | .guard i | .p i | .q i | .s i | .st i => i < k
  | .inert t => t < 2 * k + m

theorem Role.card_inj {r r' : Role} (hr : r.Valid k m) (hr' : r'.Valid k m)
    (h : r.card k m = r'.card k m) : r = r' := by
  cases r <;> cases r' <;>
    simp only [Role.card, Role.Valid, zC, bC, r1C, yC, d1C, gC, r2C, r3C, d2C, d3C, guardC, pC,
      qC, sC, stC, inertC, cv, wv, iv, Prod.mk.injEq, Role.z.injEq, Role.b.injEq, Role.r1.injEq,
      Role.y.injEq, Role.d1.injEq, Role.g.injEq, Role.r2.injEq, Role.r3.injEq, Role.d2.injEq,
      Role.d3.injEq, Role.guard.injEq, Role.p.injEq, Role.q.injEq, Role.s.injEq, Role.st.injEq,
      Role.inert.injEq, reduceCtorEq, false_and, true_and] at h hr hr' ⊢ <;> omega

/- The roles listed pile by pile: literal piles without their resources, clause piles, dumps,
sinks and their twins, the clock part of the clock pile, then the resources. -/
def allRoles : List Role :=
  (List.range k).flatMap (fun i => [.inert (2 * i), .p i, .inert (2 * i + 1), .q i]) ++
    (List.range m).flatMap (fun j => [.inert (2 * k + j), .y j, .g j]) ++
    (List.range m).flatMap (fun j => [.d1 j, .d2 j, .d3 j]) ++
    (List.range k).flatMap (fun i => [.s i, .st i, .guard i]) ++
    (List.range m).reverse.flatMap (fun j => [.z j, .b j]) ++
    (List.range m).reverse.flatMap (fun j => [.r1 j, .r2 j, .r3 j])

/- Every named card. -/
def named : List Card := (allRoles k m).map (Role.card k m)

/- The unnamed cards of the `suitLen`-deck, highest value first and, within a value, highest
suit first. -/
def fillers : List Card :=
  ((List.range (suitLen k m)).reverse.flatMap fun v =>
    [(3, v + 1), (2, v + 1), (1, v + 1), (0, v + 1)]).filter fun c => decide (c ∉ named k m)

/-! ### Piles -/

/- The names of the piles. -/
inductive PileId
  | lit (i : ℕ) (σ : Bool)
  | gp (j : ℕ)
  | dump (j pos : ℕ)
  | sink (i : ℕ)
  | twin (i : ℕ)
  | clock
  deriving DecidableEq

open PileId

/- The pile names of a formula with `k` variables and `m` clauses. -/
def ids : List PileId :=
  (List.range k).flatMap (fun i => [lit i true, lit i false]) ++ (List.range m).map gp ++
    (List.range m).flatMap (fun j => [dump j 0, dump j 1, dump j 2]) ++
    (List.range k).flatMap (fun i => [sink i, twin i]) ++ [clock]

variable (φ : List (List (ℕ × Bool)))

/- The resources of the occurrences of the literal `(i, σ)` in `φ`, latest clause first. -/
def resList (i : ℕ) (σ : Bool) : List Card :=
  (List.range φ.length).reverse.flatMap fun j =>
    ((List.range 3).filter fun pos => (φ.getD j []).getD pos (0, false) = (i, σ)).map
      (resC k φ.length j)

/- The initial piles. -/
def pile0 : PileId → List Card
  | lit i σ => inertC k φ.length (2 * i + if σ then 0 else 1) :: resList k φ i σ ++
      [topC k φ.length i σ]
  | gp j => [inertC k φ.length (2 * k + j), yC k φ.length j, gC k φ.length j]
  | dump j pos => [dumpC k φ.length j pos]
  | sink i => [sC k φ.length i]
  | twin i => [stC k φ.length i, guardC φ.length i]
  | clock => fillers k φ.length ++
      (List.range φ.length).reverse.flatMap fun j => [zC j, bC k φ.length j]

/- The task built from the formula `φ` with `k` variables. -/
def task : FreeCellInstance :=
  (suitLen k φ.length, (ids k φ.length).length, 0, (ids k φ.length).map (pile0 k φ))

end MetaMathlibExt.Complexity.NPComplete.FreeCell.Internal.Gadget
