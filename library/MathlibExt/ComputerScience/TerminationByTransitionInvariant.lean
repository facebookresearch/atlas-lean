/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Notation
public import Mathlib.Logic.Relation
import Mathlib.Order.WellFounded
import MathlibExt.ComputerScience.FiniteUnionNoTransitiveChain

/-!
# Termination by disjunctively well-founded transition invariants

Let `R` be a transition relation on a type `S` of states, and call a state reachable when zero or
more `R`-steps lead to it from a state of a set `init`. There is no infinite `R`-path from a
reachable state if and only if the transitive closure of `R`, restricted to pairs of reachable
states, is contained in a finite union of well-founded relations.

## Main results

- `not_exists_infinite_path_iff_exists_transitionInvariant`: a program terminates from its
  reachable states exactly when it has a disjunctively well-founded transition invariant.

## Conventions

- A relation `T` is well-founded in the page's sense, with no infinite chain `x₀ T x₁ T x₂ ⋯`,
  when `WellFounded (Function.swap T)` holds.
-/

public section

namespace MathlibExt.ComputerScience.TransitionInvariant

open Relation

/-- **Termination by disjunctively well-founded transition invariants.** Let $R$ be a transition
relation on a set $S$ of states, let $I \subseteq S$ be a set of initial states, and let
$\mathit{Reach}$ be the set of states reachable from $I$ by zero or more $R$-steps. With $R^+$ the
transitive closure of $R$, a transition invariant is a relation $T$ with
$R^+ \cap (\mathit{Reach} \times \mathit{Reach}) \subseteq T$, and a relation is disjunctively
well-founded if it is a finite, possibly empty, union $T_1 \cup \dots \cup T_k$ of well-founded
relations. Then there is no sequence $s_0, s_1, s_2, \dots$ with $s_0 \in \mathit{Reach}$ and
$s_n \mathrel{R} s_{n+1}$ for every $n$ (an infinite $R$-path from a reachable state) if and only
if some disjunctively well-founded relation is a transition invariant.

A relation $T_l$ is well-founded when no infinite sequence $x_0, x_1, \dots$ has $x_n \mathrel{T_l}
x_{n+1}$ for every $n$.

Source: Derived here from the repository page
[Termination by disjunctively well-founded transition invariants](https://github.com/facebookresearch/atlas-lean/blob/e3648d35d4c993659114d5283ebf8d0992403219/graph/roadmap/ComputerScience/program-logics-and-verification/safety-verification/termination-by-disjunctively-well-founded.md),
which credits A. Podelski and A. Rybalchenko, *Transition invariants*, Proceedings of the 19th
IEEE LICS, 2004 (not read; unverified); D. Kroening, N. Sharygina, A. Tsitovich and
C. M. Wintersteiger, *Termination analysis with compositional transition invariants*, CAV 2010,
LNCS 6174, Springer, 2010 (Section 2, Definitions 2 and 3 and Theorem 1, restating Podelski and
Rybalchenko) (not read; unverified); and S. Berardi, P. Oliva and S. Steila, *Proving termination
of programs having transition invariants of height ω*, Proceedings of the 15th Italian Conference
on Theoretical Computer Science (ICTCS 2014), CEUR Workshop Proceedings 1231, 2014, pp. 237–240
(Section 1) (not read; unverified). -/
public theorem not_exists_infinite_path_iff_exists_transitionInvariant {S : Type*}
    (R : S → S → Prop) (init : Set S) :
    (¬ ∃ s : ℕ → S, (∃ a ∈ init, ReflTransGen R a (s 0)) ∧ ∀ n, R (s n) (s (n + 1))) ↔
      ∃ (k : ℕ) (T : Fin k → S → S → Prop), (∀ l, WellFounded (Function.swap (T l))) ∧
        ∀ x y, (∃ a ∈ init, ReflTransGen R a x) → (∃ a ∈ init, ReflTransGen R a y) →
          TransGen R x y → ∃ l, T l x y := by
  have reach_of_reflTransGen {x y : S} (hx : ∃ a ∈ init, ReflTransGen R a x)
      (hxy : ReflTransGen R x y) : ∃ a ∈ init, ReflTransGen R a y :=
    let ⟨a, ha, hax⟩ := hx
    ⟨a, ha, hax.trans hxy⟩
  constructor
  · intro hterm
    -- The single relation `R⁺ ∩ (Reach × Reach)` is a transition invariant. Its swap lies in the
    -- transitive closure of the swap of `R` restricted to reachable sources, which is well-founded
    -- since no infinite `R`-path starts at a reachable state.
    have hwf : WellFounded
        (Function.swap fun x y => (∃ a ∈ init, ReflTransGen R a x) ∧ R x y) := by
      rw [wellFounded_iff_isEmpty_descending_chain]
      exact ⟨fun ⟨f, hf⟩ => hterm ⟨f, (hf 0).1, fun n => (hf n).2⟩⟩
    have hsub {x y : S} (hx : ∃ a ∈ init, ReflTransGen R a x) (hxy : TransGen R x y) :
        TransGen (fun x y => (∃ a ∈ init, ReflTransGen R a x) ∧ R x y) x y := by
      induction hxy with
      | single h => exact TransGen.single ⟨hx, h⟩
      | tail hxb hbc ih => exact ih.tail ⟨reach_of_reflTransGen hx hxb.to_reflTransGen, hbc⟩
    refine ⟨1, fun _ x y => (∃ a ∈ init, ReflTransGen R a x) ∧
      (∃ a ∈ init, ReflTransGen R a y) ∧ TransGen R x y, fun _ => ?_,
      fun x y hx hy hxy => ⟨0, hx, hy, hxy⟩⟩
    exact Subrelation.wf (fun h => transGen_swap.mpr (hsub h.1 h.2.2)) hwf.transGen
  · rintro ⟨k, T, hT, hinv⟩ ⟨s, hs0, hs⟩
    -- Every state of the path is reachable and `R⁺` relates each earlier state to each later
    -- one, so the path is an infinite all-pairs chain in the union of the `T l`.
    have hreach (n : ℕ) : ∃ a ∈ init, ReflTransGen R a (s n) := by
      induction n with
      | zero => exact hs0
      | succ n ih => exact reach_of_reflTransGen ih (ReflTransGen.single (hs n))
    have hchain (i d : ℕ) : TransGen R (s i) (s (i + d + 1)) := by
      induction d with
      | zero => exact TransGen.single (hs i)
      | succ d ih => exact ih.tail (hs (i + d + 1))
    refine FiniteUnionNoTransitiveChain.no_infinite_transitive_chain_of_finite_union_wellFounded
      k T hT ⟨s, fun i j hij => ?_⟩
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hij
    exact hinv _ _ (hreach i) (hreach _) (hchain i d)

end MathlibExt.ComputerScience.TransitionInvariant
