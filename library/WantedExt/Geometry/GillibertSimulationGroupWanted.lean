/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.GroupTheory.AutomatonGroup
public import MathlibExt.GroupTheory.FiniteStateConjugacyProblem

public section

namespace WantedExt.Geometry.GillibertSimulationGroupWanted

open MathlibExt.GroupTheory
open MathlibExt.GroupTheory.FiniteStateConjugacyProblemKourovka16Problem34Wanted
  (IsTreeAut wordValue)

open Classical in
/-- **Gillibert's cellular-automaton simulation group.** Let $T$ be finite, let
$t:T^3\to T$, let $e\in T$, and let $F\subseteq T$. Put $D=T\sqcup\{\#\}$ and
$\Sigma=D\times\{0,1\}$. The group $G(T,t,e,F)$ is the subgroup of the permutations of
$\Sigma^*$ generated, under ordinary function composition, by the following state actions.
The distinct states are $\nu$, $C_{ab}$ for $a\in T$ and $b\in D$, $W_{ab}$ for
$a,b\in T$, and $P_a$ for $a\in T$.
The finiteness of $T$ guarantees that the simulating automaton has finitely many states.

Each state fixes the empty word. On first letter $(d,i)$, the states $\nu$ and $C_{ab}$
emit $(d,1-i)$; all others emit $(d,i)$. The successor state acts on the remaining word.
The successor is $\nu$ if the current state is $\nu$ or if $d\in F$. Otherwise:
* For $d\in T$, the successor of $C_{ab}$ is $C_{db}$ if $i=1$, $W_{ad}$ if
  $i=0$ and $b=d$, and $\nu$ otherwise. The successors of $W_{ab}$ and $P_a$ are
  $P_{t(a,b,d)}$ and $P_a$, respectively.
* For $d=\#$, the successor of $C_{a\#}$ is $C_{e,t(a,e,e)}$ if $i=0$ and
  $C_{e,\#}$ if $i=1$. The successor of $C_{ab}$ with $b\ne\#$ is $\nu$.
  The successors of $W_{ab}$ and $P_a$ are $C_{e,t(a,b,e)}$ and $C_{ea}$, respectively.

Thus a state word $s_1\cdots s_m$ acts as
$\sigma_{s_m}\circ\cdots\circ\sigma_{s_1}$, with the empty state word acting as the identity.

Source: Pierre Gillibert, *An automaton group with undecidable order and Engel problems*,
Journal of Algebra 497 (2018), 363–392, doi:10.1016/j.jalgebra.2017.11.049; arXiv:1710.09733v2,
§2, equations (2.1)–(2.4), and §3, equations (3.1)–(3.11). -/
def_wanted gillibertSimulationGroup (T : Type*) [_h : Finite T]
    (t : T → T → T → T) (e : T) (F : Set T) :
    {G : Subgroup (Equiv.Perm (List (Option T × Bool))) //
      let Letter := Option T × Bool
      let S := (Unit ⊕ (T × Option T)) ⊕ ((T × T) ⊕ T)
      let ν : S := .inl (.inl ())
      let C : T → Option T → S := fun a b => .inl (.inr (a, b))
      let W : T → T → S := fun a b => .inr (.inl (a, b))
      let P : T → S := fun a => .inr (.inr a)
      let out : S → Letter → Letter := fun s z =>
        match s with
        | .inl _ => (z.1, !z.2)
        | .inr _ => z
      let step : S → Letter → S := fun s z =>
        if (∃ a ∈ F, z.1 = some a) then ν else
          match s, z.1 with
          | .inl (.inl _), _ => ν
          | .inl (.inr (a, b)), some d =>
              if z.2 then C d b else if b = some d then W a d else ν
          | .inl (.inr (a, none)), none =>
              if z.2 then C e none else C e (some (t a e e))
          | .inl (.inr (_, some _)), none => ν
          | .inr (.inl (a, b)), none => C e (some (t a b e))
          | .inr (.inl (a, b)), some d => P (t a b d)
          | .inr (.inr a), none => C e (some a)
          | .inr (.inr a), some _ => P a
      ∃ (q d : ℕ) (st : S ≃ Fin q) (enc : Letter ≃ Fin d) (A : InvertibleMealy q d),
        (∀ (s : S) (z : Letter), A.output (st s) (enc z) = enc (out s z)) ∧
        (∀ (s : S) (z : Letter), A.next (st s) (enc z) = st (step s z)) ∧
        (∀ s : S, IsTreeAut (A.statePerm (st s))) ∧
        ∃ ρ : A.group ≃* G, ∀ p : List S,
          let v : A.group := wordValue A.statePerm (p.reverse.map fun s => (st s, true))
          ∀ w : List Letter,
            ((ρ v).val w).map (fun z => enc z) = v.val (w.map (fun z => enc z)) }

end WantedExt.Geometry.GillibertSimulationGroupWanted
