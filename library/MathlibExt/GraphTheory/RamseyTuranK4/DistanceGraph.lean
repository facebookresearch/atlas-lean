/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GraphTheory.RamseyTuranK4.CliqueGeometry
public import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Tactic.NormNum

/-!
# A geometric graph with two vertex classes

Positions need not be distinct. Any vertex reserved for densification has no neighbors on
its own side and all possible neighbors on the other side.

## References

* [J. Fox, P.-S. Loh and Y. Zhao, *The critical window for the classical Ramsey–Turán problem*
  (§8, Claims 8.2–8.3, and §9, Lemma 9.1)][foxLohZhao2015criticalWindow].
-/

namespace MathlibExt.GraphTheory.RamseyTuranK4

variable {V E : Type*}

section Metric

variable [PseudoMetricSpace E]

/-- **Two-class distance graph with reserved vertices.** Give each vertex $v$ a side, a
position $p(v)$ in a pseudometric space, and a flag indicating whether it is reserved.
Distinct vertices on the same side are adjacent when neither is reserved and their distance
exceeds $2-\mu$. Vertices on opposite sides are adjacent when at least one is reserved or
their distance is less than $\sqrt 2-\mu$. Here distances are between the assigned positions. -/
@[expose] public def distanceGraph (side reserved : V → Bool) (p : V → E) (μ : ℝ) :
    SimpleGraph V where
  Adj x y := x ≠ y ∧ if side x = side y then
      reserved x = false ∧ reserved y = false ∧ 2 - μ < dist (p x) (p y)
    else reserved x = true ∨ reserved y = true ∨ dist (p x) (p y) < √2 - μ
  symm.symm x y h := by
    obtain ⟨hne, h⟩ := h
    refine ⟨hne.symm, ?_⟩
    rw [dist_comm (p y) (p x)]
    by_cases hs : side x = side y
    · rw [ite_eq_left hs] at h
      exact (ite_eq_left hs.symm).mpr ⟨h.2.1, h.1, h.2.2⟩
    · rw [ite_eq_right hs] at h
      rw [ite_eq_right (Ne.symm hs)]
      tauto
  loopless.irrefl _ h := h.1 rfl

variable {side reserved : V → Bool} {p : V → E} {μ : ℝ}

private theorem onSide {a b : V} (h : (distanceGraph side reserved p μ).Adj a b)
    (hs : side a = side b) : reserved a = false ∧ reserved b = false ∧ 2 - μ < dist (p a) (p b) :=
  (ite_eq_left hs).mp h.2

private theorem across {a b : V} (h : (distanceGraph side reserved p μ).Adj a b)
    (hs : side a ≠ side b) (ha : reserved a = false) (hb : reserved b = false) :
    dist (p a) (p b) < √2 - μ := by
  have hd := (ite_eq_right hs).mp h.2
  simpa [ha, hb] using hd

end Metric

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {side reserved : V → Bool} {p : V → E} {μ : ℝ}

private theorem side_cases (a b c d : Bool) :
    (a = b ∧ a = c) ∨ (a = b ∧ a = d) ∨ (a = c ∧ a = d) ∨ (b = c ∧ b = d) ∨
    (a = b ∧ c = d ∧ a ≠ c) ∨ (a = c ∧ b = d ∧ a ≠ b) ∨ (a = d ∧ b = c ∧ a ≠ b) := by
  decide +revert

/-- **Four-clique exclusion for the two-class distance graph.** Assign points of the closed unit
ball of a real inner product space to any collection of vertices, each assigned one of two sides
and optionally reserved. For $0<\mu\le1/4$, the resulting distance graph has no four-clique. -/
public theorem distanceGraph_cliqueFree (hp : ∀ v, ‖p v‖ ≤ 1) (hμ : 0 < μ) (hm : μ ≤ 1 / 4) :
    (distanceGraph side reserved p μ).CliqueFree 4 := by
  rw [SimpleGraph.cliqueFree_iff_isEmpty_copy_top_fin]
  constructor
  intro f
  have adj {i j : Fin 4} (hij : i ≠ j) := f.toHom.map_adj hij
  have tri (i j k : Fin 4) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
      (hij : side (f i) = side (f j)) (hik : side (f i) = side (f k)) : False :=
    not_longTriangle (hp _) (hp _) (hp _) hm (onSide (adj ij) hij).2.2
      (onSide (adj ik) hik).2.2 (onSide (adj jk) (hij.symm.trans hik)).2.2
  have quad (i j k l : Fin 4) (ij : i ≠ j) (kl : k ≠ l) (ik : i ≠ k) (il : i ≠ l)
      (jk : j ≠ k) (jl : j ≠ l) (hij : side (f i) = side (f j))
      (hkl : side (f k) = side (f l)) (hik : side (f i) ≠ side (f k)) : False := by
    obtain ⟨ri, rj, hdij⟩ := onSide (adj ij) hij
    obtain ⟨rk, rl, hdkl⟩ := onSide (adj kl) hkl
    apply not_shortCross hμ hm hdij hdkl (across (adj ik) hik ri rk)
    · exact across (adj il) (hkl ▸ hik) ri rl
    · exact across (adj jk) (hij ▸ hik) rj rk
    · exact across (adj jl) (hkl ▸ hij ▸ hik) rj rl
  rcases side_cases (side (f 0)) (side (f 1)) (side (f 2)) (side (f 3)) with
    h | h | h | h | h | h | h
  · exact tri 0 1 2 (by decide) (by decide) (by decide) h.1 h.2
  · exact tri 0 1 3 (by decide) (by decide) (by decide) h.1 h.2
  · exact tri 0 2 3 (by decide) (by decide) (by decide) h.1 h.2
  · exact tri 1 2 3 (by decide) (by decide) (by decide) h.1 h.2
  · exact quad 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      h.1 h.2.1 h.2.2
  · exact quad 0 2 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      h.1 h.2.1 h.2.2
  · exact quad 0 3 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      h.1 h.2.1 h.2.2

end MathlibExt.GraphTheory.RamseyTuranK4
