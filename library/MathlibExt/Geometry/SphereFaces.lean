/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Logic.Function.Iterate

/-!
# Face two-coloring of Eulerian spherical maps

A dart carries both the vertex at which it starts and the face on its side of the edge.
The two darts of a loop remain distinct. Over the two-element field, differences of face
colors give edge labels with zero vertex boundary. Euler's equality makes every such
labeling a difference of face colors.
-/

open Finset Matrix Module

@[expose] public section

namespace SphereFaces

local notation "K" => ZMod 2

private abbrev D (E : Type*) := E × Bool

variable {E V F : Type*}

private def rev (d : D E) : D E := (d.1, !d.2)

-- A face labeling constant across edges descends to a labeling of the vertices.
private lemma dualConnected (v : D E → V) (f : D E → F) (turn : Equiv.Perm (D E))
    (ft : ∀ d, f (turn d) = f (rev d))
    (orbit : ∀ d e, v d = v e → ∃ k : ℕ, (turn ^ k) d = e)
    (pc : ∀ c : V → K, (∀ e, c (v (e, false)) = c (v (e, true))) → ∀ a b, c a = c b)
    (faces : Function.Surjective f) (c : F → K)
    (same : ∀ e, c (f (e, false)) = c (f (e, true))) : ∀ a b, c a = c b := by
  have inv : (c ∘ f) ∘ turn = c ∘ f := by
    funext d
    simp only [Function.comp_apply, ft]
    obtain ⟨e, b⟩ := d
    cases b
    · exact (same e).symm
    · exact same e
  have factors : Function.FactorsThrough (c ∘ f) v := by
    intro d e h
    obtain ⟨k, rfl⟩ := orbit d e h
    exact (congrFun (Function.iterate_invariant inv k) d).symm
  obtain ⟨g, hg⟩ := (Function.factorsThrough_iff _).mp factors
  have atDart (d : D E) : c (f d) = g (v d) := congrFun hg d
  have edge (e : E) : g (v (e, false)) = g (v (e, true)) := by rw [← atDart, ← atDart, same]
  intro a b
  obtain ⟨d, rfl⟩ := faces a
  obtain ⟨e, rfl⟩ := faces b
  rw [atDart, atDart]
  exact pc g edge _ _

private def incidence [DecidableEq V] (v : D E → V) : Matrix E V K :=
  fun e a => (if v (e, false) = a then 1 else 0) + (if v (e, true) = a then 1 else 0)

private lemma applyInc [Fintype V] [DecidableEq V] (v : D E → V) (c : V → K) (e : E) :
    (incidence v *ᵥ c) e = c (v (e, false)) + c (v (e, true)) := by
  simp [Matrix.mulVec_apply_eq_sum, incidence, add_mul, sum_add_distrib, ite_mul]

private lemma boundary [Fintype E] [DecidableEq V] (v : D E → V) (w : E → K) (a : V) :
    ((incidence v)ᵀ *ᵥ w) a = ∑ d : D E, if v d = a then w d.1 else 0 := by
  simp [Matrix.mulVec_apply_eq_sum, incidence, add_mul, sum_add_distrib, ite_mul,
    Fintype.sum_prod_type, add_comm]

-- Evaluation at any one vertex is injective on the kernel of a connected incidence matrix.
private lemma lower [Fintype V] [Nonempty V] [DecidableEq V] (v : D E → V)
    (con : ∀ c : V → K, (∀ e, c (v (e, false)) = c (v (e, true))) → ∀ a b, c a = c b) :
    Fintype.card V ≤ (incidence v).rank + 1 := by
  let L := (incidence v).mulVecLin
  let a : V := Classical.arbitrary _
  let p : LinearMap.ker L →ₗ[K] K := (LinearMap.proj a).comp (LinearMap.ker L).subtype
  have const (x : LinearMap.ker L) (b : V) : x.val b = p x := by
    apply con x.val _ b a
    intro e
    have t := congrFun (show L x.val = 0 from x.property) e
    change (incidence v *ᵥ x.val) e = 0 at t
    rwa [applyInc, CharTwo.add_eq_zero] at t
  have inj : Function.Injective p := by
    intro x y h
    apply Subtype.ext
    funext b
    rw [const x b, const y b, h]
  have ub := LinearMap.finrank_le_finrank_of_injective inj
  have dim := L.finrank_range_add_finrank_ker
  rw [Module.finrank_self] at ub
  rw [Module.finrank_pi] at dim
  change Fintype.card V ≤ finrank K (LinearMap.range L) + 1
  omega

variable [Fintype E] [Fintype V] [Fintype F] [DecidableEq V] [Nonempty V] [Nonempty F]

private lemma color (v : D E → V) (f : D E → F) (turn : Equiv.Perm (D E))
    (vt : ∀ d, v (turn d) = v d) (ft : ∀ d, f (turn d) = f (rev d))
    (pc : ∀ c : V → K, (∀ e, c (v (e, false)) = c (v (e, true))) → ∀ a b, c a = c b)
    (dc : ∀ c : F → K, (∀ e, c (f (e, false)) = c (f (e, true))) → ∀ a b, c a = c b)
    (euler : Fintype.card V + Fintype.card F = Fintype.card E + 2)
    (even : ∀ a, Even (univ.filter (fun d => v d = a)).card) :
    ∃ c : F → K, ∀ e, c (f (e, false)) ≠ c (f (e, true)) := by
  classical
  let L := (incidence f).mulVecLin
  let B := (incidence v)ᵀ.mulVecLin
  -- At each vertex the two sums of incident face colors differ only by rotation.
  have le : LinearMap.range L ≤ LinearMap.ker B := by
    rintro _ ⟨c, rfl⟩
    apply LinearMap.mem_ker.mpr
    funext a
    change ((incidence v)ᵀ *ᵥ (incidence f *ᵥ c)) a = 0
    rw [boundary]
    let w (d : D E) := if v d = a then c (f d) else 0
    have pair (d : D E) :
        (if v d = a then (incidence f *ᵥ c) d.1 else 0) = w d + w (turn d) := by
      unfold w
      rw [vt, ft, applyInc]
      rcases d with ⟨e, b⟩
      cases b <;> simp [rev, add_comm, ite_add_ite]
    simp_rw [pair]
    rw [sum_add_distrib, Equiv.sum_comp turn w, CharTwo.add_self_eq_zero]
  -- The two rank bounds and the Euler equality leave no room for a larger kernel.
  have same : LinearMap.range L = LinearMap.ker B := by
    have dim := B.finrank_range_add_finrank_ker
    rw [Module.finrank_pi] at dim
    have rk : finrank K (LinearMap.range B) = (incidence v).rank := Matrix.rank_transpose _
    have l : Fintype.card F ≤ finrank K (LinearMap.range L) + 1 := lower f dc
    have r := lower v pc
    exact Submodule.eq_of_le_of_finrank_le le (by omega)
  have ones : (fun _ : E => (1 : K)) ∈ LinearMap.ker B := by
    apply LinearMap.mem_ker.mpr
    funext a
    change ((incidence v)ᵀ *ᵥ (fun _ => 1)) a = 0
    rw [boundary, sum_boole, ZMod.natCast_eq_zero_iff_even]
    exact even a
  rw [← same] at ones
  obtain ⟨c, hc⟩ := ones
  refine ⟨c, fun e h => ?_⟩
  have he := congrFun hc e
  change (incidence f *ᵥ c) e = 1 at he
  rw [applyInc, h, CharTwo.add_self_eq_zero] at he
  exact zero_ne_one he

/-- **Face two-coloring of Eulerian spherical maps.** In a finite connected graph cellularly
embedded in the sphere, suppose every degree is even, counting both ends of a loop. The faces
admit a coloring by $\mathbb F_2$ that gives different colors to the two sides of every edge.
Both colors need not occur. With no edges the condition is vacuous.

The finite incidence data used here have nonempty vertex and face sets. Each edge gives two
darts, distinguished by a Boolean. A dart $d$ starts at $v(d)$ and has incident face $f(d)$.
The permutation `turn` cycles through all darts at each vertex. Reversing a dart and then
turning preserves its face label. Every face occurs when there is an edge. Connectedness means
that every binary vertex labeling constant across edges is constant on the vertices. The
sphere supplies $|V|+|F|=|E|+2$. No connectivity hypothesis on face labels is needed.

Source: Bojan Mohar, *Bar-Magnet Polyhedra and NS-Orientations of Maps*, Discrete &
Computational Geometry 35 (2006), §2, dual and Eulerian maps on p. 483 and face two-colorability
in the proof of Corollary 2.3 on p. 484 (not read; unverified) -/
theorem spherical (v : E × Bool → V) (f : E × Bool → F) (turn : Equiv.Perm (E × Bool))
    (vt : ∀ d, v (turn d) = v d) (ft : ∀ d, f (turn d) = f (d.1, !d.2))
    (orbit : ∀ d e, v d = v e → ∃ k : ℕ, (turn ^ k) d = e)
    (pc : ∀ c : V → K, (∀ e, c (v (e, false)) = c (v (e, true))) → ∀ a b, c a = c b)
    (faces : Nonempty E → Function.Surjective f)
    (euler : Fintype.card V + Fintype.card F = Fintype.card E + 2)
    (even : ∀ a, Even (univ.filter (fun d => v d = a)).card) :
    ∃ c : F → ZMod 2, ∀ e, c (f (e, false)) ≠ c (f (e, true)) := by
  rcases isEmpty_or_nonempty E with h | h
  · exact ⟨0, fun i => isEmptyElim i⟩
  · exact color v f turn vt ft pc (dualConnected v f turn ft orbit pc (faces h)) euler even

end SphereFaces
