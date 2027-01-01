/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Order.Int.ConditionallyCompleteOrder
import Mathlib.Tactic

/-! # Integer retiming of registered wires subject to capacity limits -/

@[expose] public section
namespace WirePhase

/-- **A retiming is legal if every wire's adjusted integer count lies between zero and its cap.**
The adjusted count adds the destination phase and subtracts the source phase. Wires
are indexed separately, so parallel wires and self-loops retain their own limits.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §6.1, circuit gates and wires, pp. 101–102,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source supplies gates and directed
wires. The registers and phases are local. Defined here. -/
def Legal {V E : Type*} (src dst : E → V) (w cap : E → Nat) (r : V → Int) := ∀ e,
  0 ≤ (w e:Int)+r (dst e)-r (src e) ∧ (w e:Int)+r (dst e)-r (src e) ≤ cap e

/-- **A signed walk charges spare capacity going forward and the current count going backward.**
Its total is an upper bound on the phase gain along the walk under any legal retiming.
The empty walk at every gate has cost zero.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §6.1, circuit gates and wires, pp. 101–102,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source gives circuit wires. The
signed costs are local. Defined here. -/
inductive Walk {V E : Type*} (src dst : E → V) (w cap : E → Nat) : V → V → Int → Prop where
  | nil (x) : Walk src dst w cap x x 0
  | forward {x c} (e) : Walk src dst w cap x (src e) c →
      Walk src dst w cap x (dst e) (c+((cap e:Int)-w e))
  | backward {x c} (e) : Walk src dst w cap x (dst e) c →
      Walk src dst w cap x (src e) (c+w e)

private theorem append {V E : Type*} {s d : E → V} {w b : E → Nat} {x y z : V} {a c : Int}
    (p : Walk s d w b x y a) (q : Walk s d w b y z c) : Walk s d w b x z (a+c) := by
  induction q with
  | nil => simpa using p
  | forward e _ ih => simpa [Int.add_assoc] using Walk.forward e ih
  | backward e _ ih => simpa [Int.add_assoc] using Walk.backward e ih

/-- **Closed-walk nonnegativity decides retiming feasibility and shortest signed costs are sharp.**
Assume every pair of gates is joined by a signed walk; the directed circuit need not
be strongly connected. A feasible integer retiming exists exactly when there is no
negative-cost closed signed walk. When there is no negative-cost closed signed walk, from any
reference gate the minimum walk cost to each gate is integral and attained. One feasible
retiming attains all these upper
bounds on relative phase simultaneously, including at the reference gate itself.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §6.1, circuit gates and wires, pp. 101–102,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text gives circuits. The timing
model and extremal statement are local. Proved here. -/
theorem capTest {V E : Type*} (src dst : E → V) (w cap : E → Nat)
    (connected : ∀ x y, ∃ c, Walk src dst w cap x y c) :
    let W := Walk src dst w cap; let ok := Legal src dst w cap
    let noNegative := ∀ x c,W x x c → 0 ≤ c
    ((∃ r,ok r) ↔ noNegative) ∧ (noNegative → ∀ root : V,∃ phase : V → Int,
      ok phase ∧ phase root=0 ∧ ∀ x,IsLeast {c | W root x c} (phase x) ∧
        IsGreatest {a | ∃ r,ok r ∧ r x-r root=a} (phase x)) := by
  classical
  intro W ok noNegative
  have along (r) (good : ok r) {x y c} (walk : W x y c) : r y-r x ≤ c := by
    induction walk with
    | nil => omega
    | forward e _ ih => have v := good e; omega
    | backward e _ ih => have v := good e; omega
  have phaseAt (nonneg : noNegative) (root : V) : ∃ p : V → Int,
      ok p ∧ p root=0 ∧ ∀ x,IsLeast {c | W root x c} (p x) := by
    have least (x : V) : ∃ a,IsLeast {c | W root x c} a := by
      obtain ⟨back,path⟩ := connected x root
      apply Int.exists_least_of_bdd (P:=fun c => W root x c) _ (connected root x)
      refine ⟨-back,?_⟩; intro z walk; have h := nonneg root (z+back) (append walk path); omega
    let p (x) := (least x).choose; have spec (x) := (least x).choose_spec
    refine ⟨p,?_,?_,spec⟩
    · intro e; have upper := (spec (dst e)).2 (.forward e (spec (src e)).1)
      have lower := (spec (src e)).2 (.backward e (spec (dst e)).1)
      change p (dst e) ≤ p (src e)+_ at upper; change p (src e) ≤ p (dst e)+_ at lower; omega
    · have u := (spec root).2 (.nil root); have v := nonneg root _ (spec root).1
      change p root ≤ 0 at u; change 0 ≤ p root at v; omega
  constructor
  · constructor
    · rintro ⟨r,h⟩ x c walk; simpa using along r h walk
    · intro h; by_cases e : Nonempty V
      · obtain ⟨p,good,_⟩ := phaseAt h (Classical.choice e); exact ⟨p,good⟩
      · exact ⟨fun _ => 0,fun k => (e ⟨src k⟩).elim⟩
  · intro h root; obtain ⟨p,legal,z,spec⟩ := phaseAt h root
    refine ⟨p,legal,z,fun x => ⟨spec x,⟨p,legal,by simp [z]⟩,?_⟩⟩
    rintro _ ⟨r,ok,rfl⟩; exact along r ok (spec x).1

end WirePhase
