/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.USTCON.PortWords
import Mathlib.Tactic

/-! # Counting visits within the starting component of a walk

Suppose each of the $d>0$ ports acts by an involution and the source component lies in a set of
$a$ vertices. By $3(a-1)ad$ steps at least two thirds of port words visit any reachable target.
No word visits an unreachable vertex; vertices outside the component need not be finite.
-/

@[expose] public section

namespace Cslib.Complexity.USTCON

open Finset MathlibExt.Probability.EulerianHitting

variable {V W C : Type*} [DecidableEq V] [Fintype C]

private theorem mult_symmetric (f : V → C → V) (hf : ∀ c, Function.Involutive (f · c))
    (u v : V) : portMult f u v = portMult f v u := by
  have h (c : C) : f u c = v ↔ f v c = u := (hf c).eq_iff.trans eq_comm
  simp [portMult, h]

private theorem adj_or_eq (f : V → C → V) (u : V) (c : C) :
    (weakSupport (portMult f)).Adj u (f u c) ∨ u = f u c := by
  by_cases h : u = f u c
  · exact Or.inr h
  · exact Or.inl ⟨h, Or.inl (Finset.card_pos.mpr ⟨c, by simp⟩)⟩

omit [Fintype C] in
private theorem walkHits_map [DecidableEq W] (q : W → V) (hq : Function.Injective q)
    (f : V → C → V) (g : W → C → W) (hg : ∀ w c, q (g w c) = f (q w) c)
    (z v : W) (t : ℕ) (r : Fin t → C) : walkHits g z v t r = walkHits f (q z) (q v) t r := by
  induction t generalizing v with
  | zero => simp [walkHits, hq.eq_iff]
  | succ t ih => simp [walkHits, hq.eq_iff, ih, hg]

/-- **Port-word counts in a single component.** Let every port act by an involution. If the
target is reachable and the starting component is contained in a set of $a$ vertices, then
at least two thirds of words hit the target by $3(a-1)ad$ steps, where $d>0$ counts ports.
Vertices outside the starting component need not be finite. -/
theorem count_hits_in_component [Nonempty C] (f : V → C → V)
    (hf : ∀ c, Function.Involutive (f · c)) (s z : V)
    (hz : (weakSupport (portMult f)).Reachable s z) (active : Finset V)
    (ha : ∀ u, (weakSupport (portMult f)).Reachable s u → u ∈ active) (t : ℕ)
    (ht : 3 * ((active.card - 1) * (active.card * Fintype.card C)) ≤ t) :
    2 * Fintype.card C ^ t ≤ 3 * #{r : Fin t → C | walkHits f z s t r} := by
  classical
  let G := weakSupport (portMult f)
  let K := G.connectedComponentMk s
  let incl (v : K) : active :=
    ⟨v.val, ha v.val (SimpleGraph.ConnectedComponent.exact v.property).symm⟩
  have hi : Function.Injective incl := fun _ _ h =>
    Subtype.ext (congrArg (fun a : active => a.val) h)
  let ft : Fintype K := Fintype.ofInjective incl hi
  have hcard : Fintype.card K ≤ active.card := by simpa using Fintype.card_le_of_injective incl hi
  let g (v : K) (c : C) : K := ⟨f v.val c, by
    rcases adj_or_eq f v.val c with h | h
    · exact (K.mem_supp_congr_adj h).mp v.property
    · exact h ▸ v.property⟩
  have hg (v : K) (c : C) : (g v c).val = f v.val c := rfl
  have hinv (c : C) : Function.Involutive (g · c) := fun u => Subtype.ext (hf c u.val)
  have hm (v w : K) : portMult g v w = portMult f v.val w.val := by
    unfold portMult
    congr 1
    ext c
    simp [← Subtype.val_inj, hg]
  have hgraph : weakSupport (portMult g) = K.toSimpleGraph := by
    ext u v
    change (_ ≠ _ ∧ (0 < portMult g u v ∨ 0 < portMult g v u)) ↔
      (u.val ≠ v.val ∧ (0 < portMult f u.val v.val ∨ 0 < portMult f v.val u.val))
    simp [hm]
  let zs : K := ⟨z, SimpleGraph.ConnectedComponent.sound hz.symm⟩
  let ss : K := ⟨s, rfl⟩
  have htime : 3 * ((Fintype.card K - 1) * (Fintype.card K * Fintype.card C)) ≤ t := by
    exact le_trans (by gcongr) ht
  have hcount := two_thirds_port_words g zs ss (mult_symmetric g hinv)
    (hgraph ▸ K.connected_toSimpleGraph) t htime
  simpa only [walkHits_map Subtype.val Subtype.val_injective f g hg, zs, ss] using hcount

/-- **Every visit gives reachability.** A target visited by any port word is reachable from
its starting vertex in the undirected support, even when a port leaves the vertex unchanged. -/
theorem reachable_of_walkHits (f : V → C → V) (z v : V) (t : ℕ) (r : Fin t → C)
    (h : walkHits f z v t r = true) : (weakSupport (portMult f)).Reachable v z := by
  induction t generalizing v with
  | zero =>
    have hv : v = z := by simpa [walkHits] using h
    exact hv ▸ .rfl
  | succ t ih =>
    rcases (show v = z ∨ _ by simpa [walkHits] using h) with hv | h'
    · exact hv ▸ .rfl
    · rcases adj_or_eq f v (r 0) with ha | he
      · exact ha.reachable.trans (ih _ _ h')
      · exact he.symm ▸ ih _ _ h'

end Cslib.Complexity.USTCON
