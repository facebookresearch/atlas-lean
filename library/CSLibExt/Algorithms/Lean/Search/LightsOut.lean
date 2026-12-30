/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.LightsOut
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.Coset.Basic
import Mathlib.Tactic

/-!
# Lights Out: a list of presses acts through its parities, and $2^k$ sets of presses win

In the Lights Out puzzle on a finite simple graph, each vertex has a light, on or off, and pressing
a vertex switches its light and the lights of its neighbors. With lights and presses counted in
$\mathbb{Z}/2$ and $A$ the adjacency matrix of the graph, a plan, a list of presses, turns the
lights $c$ into $c + (I + A)p$, where $p(u)$ is the number of presses of $u$ modulo $2$. When some
plan switches off every light of a pattern, the sets of vertices whose presses switch it off number
$2^k$, $k$ being the dimension of the patterns of presses $x$ that change nothing, $(I + A)x = 0$.
The press `SimpleGraph.pressLight`, the matrix `SimpleGraph.lightsMatrix` $= I + A$ and the relation
`SimpleGraph.LightsReachable`, that some plan turns one pattern into another, are those of
`MathlibExt.Combinatorics.SimpleGraph.LightsOut`, which also decides when a plan exists.

* `foldl_pressLight`: a plan acts through the parities of its presses.
* `lightsReachable_zero_iff`: a pattern can be switched off exactly when it meets every pattern of
  presses that changes nothing in an even number of vertices.
* `lightsReachable_one_zero`: every finite simple graph with all lights on can be switched off.
* `card_eq_pow`: the sets of presses that switch off a pattern that can be switched off number
  $2^k$.

**Reading.** On the $3 \times 3$ grid, starting with every light on, pressing the corners and the
center switches every light off. On the $5 \times 5$ grid, a nonzero pattern of presses changes
nothing, and the pattern with a single light next to a corner cannot be switched off (tests).

## References

* K. Sutner, *Linear cellular automata and the Garden-of-Eden*, The Mathematical Intelligencer 11
  (1989), 49–53.
* M. Anderson and T. Feil, *Turning lights out with linear algebra*, Mathematics Magazine 71
  (1998), 300–303.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.LightsOut

open Matrix SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

omit [Fintype V] in
-- The sum of the unit vectors of a list counts the occurrences of each vertex modulo 2.
private lemma sum_single_eq_count (l : List V) :
    (l.map fun v => (Pi.single v 1 : V → ZMod 2)).sum = fun u => (l.count u : ZMod 2) := by
  induction l with
  | nil => funext u; simp
  | cons v l ih =>
    funext u
    rw [List.map_cons, List.sum_cons, ih, Pi.add_apply]
    by_cases h : u = v
    · subst h; simp [add_comm]
    · simp [h, Ne.symm h]

/-- **A plan acts through the parities of its presses: the lights $c$ become $c + (I + A)p$, $p(u)$
being the number of presses of $u$ modulo $2$.** Lights and presses are counted in $\mathbb{Z}/2$: a
pattern of lights $c$ gives each vertex $1$ (on) or $0$ (off), and $A$ is the adjacency matrix of
the graph over $\mathbb{Z}/2$. For every finite simple graph, every list $l$ of vertices, pressed
from the first to the last, and every pattern $c$, the lights after the presses of $l$ are
$c + (I + A)p$, where $p(u)$ is the number of occurrences of $u$ in $l$, taken in $\mathbb{Z}/2$. So
they depend only on the number of presses of each vertex modulo $2$.

Source: in substance, M. Anderson and T. Feil, *Turning lights out with linear algebra*, Mathematics
Magazine 71 (1998), 300–303; derived here: the formulation with lists of presses. -/
theorem foldl_pressLight (l : List V) (c : V → ZMod 2) :
    l.foldl G.pressLight c = c + G.lightsMatrix *ᵥ fun u => (l.count u : ZMod 2) := by
  rw [G.fold_press, sum_single_eq_count]

/-- **A pattern of lights can be switched off exactly when it meets every pattern of presses that
changes nothing in an even number of vertices.** Lights and presses are counted in $\mathbb{Z}/2$: a
pattern of lights $c$ gives each vertex $1$ (on) or $0$ (off), and $A$ is the adjacency matrix of
the graph over $\mathbb{Z}/2$. For every finite simple graph and every pattern $c$, some list of
presses turns $c$ into the pattern with every light off if and only if $\sum_u c(u) x(u) = 0$ in
$\mathbb{Z}/2$ for every $x$ with $(I + A) x = 0$. This is the case of the target with every light
off in the criterion for two patterns of the Lights Out module on simple graphs.

Source: in substance, M. Anderson and T. Feil, *Turning lights out with linear algebra*, Mathematics
Magazine 71 (1998), 300–303. -/
theorem lightsReachable_zero_iff (c : V → ZMod 2) :
    G.LightsReachable c 0 ↔ ∀ x : V → ZMod 2, G.lightsMatrix *ᵥ x = 0 → c ⬝ᵥ x = 0 := by
  have h : (0 : V → ZMod 2) - c = c := funext fun u => (by decide : ∀ a : ZMod 2, 0 - a = a) (c u)
  rw [G.lightsReachable_iff_quiet, h]
  exact forall₂_congr fun x _ => by rw [dotProduct_comm]

/-- **Every finite simple graph with all lights on can be switched off.** For every finite simple
graph, some list of presses turns the pattern with every light on into the pattern with every light
off: the list that turns every light on from the pattern with every light off, given by the Lights
Out module on simple graphs, also does this.

Source: in substance, K. Sutner, *Linear cellular automata and the Garden-of-Eden*, The Mathematical
Intelligencer 11 (1989), 49–53. -/
theorem lightsReachable_one_zero : G.LightsReachable 1 0 := by
  obtain ⟨l, -, hl⟩ := G.exists_nodup_presses_all_on
  refine ⟨l, ?_⟩
  rw [foldl_pressLight, zero_add] at hl
  rw [foldl_pressLight, hl]
  exact funext fun _ => (by decide : (1 : ZMod 2) + 1 = 0)

/-- **When a pattern of lights can be switched off, the sets of vertices whose presses switch it off
number $2^k$, $k$ being the dimension of the patterns of presses that change nothing.** Lights and
presses are counted in $\mathbb{Z}/2$: a pattern of lights $c$ gives each vertex $1$ (on) or $0$
(off), and $A$ is the adjacency matrix of the graph over $\mathbb{Z}/2$. For every finite simple
graph and every pattern $c$ that some list of presses switches off, the number of
$s \in (\mathbb{Z}/2)^V$ with $c + (I + A)s = 0$ is $2^k$, where $k$ is the dimension over
$\mathbb{Z}/2$ of the kernel of $I + A$.

Source: in substance, M. Anderson and T. Feil, *Turning lights out with linear algebra*, Mathematics
Magazine 71 (1998), 300–303; derived here: this statement. -/
theorem card_eq_pow (c : V → ZMod 2) (h : G.LightsReachable c 0) :
    Nat.card {s : V → ZMod 2 // c + G.lightsMatrix *ᵥ s = 0} =
      2 ^ Module.finrank (ZMod 2) (LinearMap.ker G.lightsMatrix.mulVecLin) := by
  obtain ⟨l, hl⟩ := h
  rw [foldl_pressLight] at hl
  set M := G.lightsMatrix
  set s₀ : V → ZMod 2 := fun u => (l.count u : ZMod 2)
  set f := M.mulVecLin.toAddMonoidHom
  -- the press vectors that switch `c` off are the fiber of the press map over the effect of `s₀`
  have hfib : ∀ s, c + M *ᵥ s = 0 ↔ s ∈ f ⁻¹' {f s₀} := by
    intro s
    simp only [Set.mem_preimage, Set.mem_singleton_iff, f, LinearMap.toAddMonoidHom_coe,
      mulVecLin_apply]
    exact ⟨fun hs => add_left_cancel (hs.trans hl.symm), fun hs => by rw [hs, hl]⟩
  have hker : ∀ x, x ∈ f.ker ↔ x ∈ LinearMap.ker M.mulVecLin := fun x => by
    rw [AddMonoidHom.mem_ker, LinearMap.mem_ker]; rfl
  have e := ((Equiv.subtypeEquivRight hfib).trans (f.fiberEquivKer s₀)).trans
    (Equiv.subtypeEquivRight hker)
  rw [Nat.card_congr e, Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod]

end Cslib.Algorithms.Lean.LightsOut
