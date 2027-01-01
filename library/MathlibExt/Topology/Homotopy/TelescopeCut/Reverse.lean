/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Homotopy.TelescopeCut.Restriction
import Mathlib.Tactic

/-!
# Reverse telescopes with a terminal space
-/

@[expose] public noncomputable section
open ContinuousMap
open scoped unitInterval
namespace Topology.ReverseTelescope
universe u
variable {X : ℕ → TopCat.{u}} (f : ∀ n, C(X (n + 1), X n))

/-- **The reverse telescope retains its terminal vertex space.** Index the space at integer
$-n$ by $X_n$. For each $n$ attach the strip on $X_{n+1}$ to $X_n$ at its far end by the
specified bonding map. There is no outgoing strip at $X_0$.

Source: Posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.F, Exercise 1, printed p. 320. -/
abbrev diagram : StripDiagram ℕ where
  space := X
  next := Nat.pred
  active n := n ≠ 0
  bond
    | 0, h => (h rfl).elim
    | n + 1, _ => f n

def toTerminal : ∀ n, C(X n, X 0)
  | 0 => .id _
  | n + 1 => (toTerminal n).comp (f n)

private def cut : (diagram f).Cut where
  depth := id
  active _ h := h
  decreases := by rintro (_|n) h; exacts [False.elim (h rfl), Nat.lt_succ_self n]
  closed := by rintro (_|n) h; exacts [rfl, False.elim (Nat.succ_ne_zero n h)]

/-- **Retraction to the terminal space is the finite composite on each reverse strip.**
On a strip starting at $X_{n+1}$, send $(u,x)$ to $f_0(f_1(\cdots f_n(x)))$ in $X_0$,
independently of $u$. On the terminal space take the identity.

Source: Posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.F, Exercise 1, printed p. 320, for the reverse telescope retraction. Its formula on
representatives is derived here. -/
def projection : C((diagram f).Telescope, X 0) :=
  (diagram f).desc (toTerminal f) (fun i _ => (toTerminal f i).comp .snd)
    (fun _ _ _ => rfl) (by rintro (_|n) h x; exacts [False.elim (h rfl), rfl])

lemma projection_vertex (n) (x : X n) :
    projection f ((diagram f).vertex n x) = toTerminal f n x := rfl
lemma projection_strip (n) (u : I) (x : X (n + 1)) :
    projection f ((diagram f).strip (n + 1) (Nat.succ_ne_zero n) (u, x)) =
      toTerminal f n (f n x) := rfl

private lemma end_vertex (n : ℕ) (x : X n) : (cut f).motion (1, (diagram f).vertex n x) =
    (diagram f).vertex 0 (toTerminal f n x) := by
  induction n with
  | zero => exact (cut f).motion_fixed _ (Or.inl ⟨0, rfl, x, rfl⟩) _
  | succ n ih => exact ((cut f).final_vertex_step _ (Nat.succ_ne_zero n) x).trans (ih _)

/-- **The reverse mapping telescope strongly deformation retracts onto its terminal space.**
For arbitrary spaces and continuous bonding maps $X_{n+1}\to X_n$, the terminal copy of
$X_0$ embeds. The finite-composite retraction is the identity there, and the homotopy from
the identity of the telescope to inclusion after retraction fixes its terminal copy throughout.

Source: Posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.F, Exercise 1, printed p. 320. -/
theorem terminal_deformation : IsEmbedding ((diagram f).vertex 0) ∧
    Function.LeftInverse (projection f) ((diagram f).vertex 0) ∧
    (ContinuousMap.id _).HomotopicRel (((diagram f).vertex 0).comp (projection f))
      (Set.range ((diagram f).vertex 0)) := by
  have e : Function.LeftInverse (projection f) ((diagram f).vertex 0) := fun _ => rfl
  refine ⟨e.isEmbedding (projection f).continuous ((diagram f).vertex 0).continuous, e, ⟨?_⟩⟩
  refine { toContinuousMap := (cut f).motion, map_zero_left := (cut f).motion_initial,
           map_one_left := ?_, prop' := ?_ }
  · intro z; apply (diagram f).induction (P := fun z => (cut f).motion (1, z) =
      (diagram f).vertex 0 (projection f z)) (end_vertex f) _ z
    rintro (_|n) h u x
    · exact (h rfl).elim
    · exact ((cut f).final_strip_step _ h (Nat.succ_ne_zero n) u x).trans (end_vertex f n _)
  · rintro t _ ⟨x, rfl⟩; exact (cut f).motion_fixed _ (Or.inl ⟨0, rfl, x, rfl⟩) t

end Topology.ReverseTelescope
