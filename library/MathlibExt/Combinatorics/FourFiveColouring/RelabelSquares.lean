/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.FourFiveColouring.TrajectoryCenters
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-! Simultaneously permute graph vertices and ink names. The catalogue of all rooted
alternating squares is invariant, and the action on marked roots is transitive. -/

@[expose] public section

namespace FourFiveColouring

namespace RelabelSquares

open Finset MarkedTriangleIncidence MarkedTriangleDegrees FiniteNibble AlternatingSquare RequestRows

/-- **Transporting a marked triangle by permutations.** A vertex permutation $p$ and colour
permutation $q$ send $(V_e,x,i,j)$ to $(p[V_e],p(x),q(i),q(j))$, preserving the marking and the
order of the two colours.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
def send {V C : Type*} (p : Equiv.Perm V) (q : Equiv.Perm C) (e : Label V C) : Label V C :=
  ⟨e.triangle.map p.toEmbedding, p e.mark, q e.primary, q e.secondary, (card_map ..).trans e.three,
    mem_map.mpr ⟨_,e.inside,rfl⟩, q.injective.ne e.different⟩

private theorem field_ext {V C : Type*} {e f : Label V C} (h : e.triangle = f.triangle)
    (hm : e.mark = f.mark) (a : e.primary = f.primary) (b : e.secondary = f.secondary) : e = f := by
  cases e; cases f; simp_all

/-- **Inverting the transport of a marked triangle.** Transport by $p,q$ followed by transport by
$p^{-1},q^{-1}$ fixes every marked triangle.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
theorem revert_send {V C : Type*} (p : Equiv.Perm V) (q : Equiv.Perm C) (e : Label V C) :
    send p.symm q.symm (send p q e) = e := by
  apply field_ext <;> simp [send, map_map]

/-- **Permutation induced on all marked triangles.** Simultaneously transport vertices and colours
by $p,q$. This gives a permutation of marked labels whose inverse transports by $p^{-1},q^{-1}$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
def onLabels {V C : Type*} (p : Equiv.Perm V) (q : Equiv.Perm C) : Equiv.Perm (Label V C) where
  toFun := send p q
  invFun := send p.symm q.symm
  left_inv := revert_send p q
  right_inv := revert_send p.symm q.symm

/-- **Transitivity of the action on marked triangles.** For any two marked labels $e,f$ there are
vertex and colour permutations carrying $e$ to $f$, including their distinguished vertices and
ordered colours.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
theorem transitive {V C : Type*} (e f : Label V C) :
    ∃ p : Equiv.Perm V, ∃ q : Equiv.Perm C, send p q e = f := by
  classical
  have orient (g : Label V C) : ∃ v : Fin 3 ↪ V, v 0 = g.mark ∧ univ.image v = g.triangle := by
    obtain ⟨a,b,ne,eq⟩ := card_eq_two.mp (show (g.triangle.erase g.mark).card = 2 by
      rw [card_erase_of_mem g.inside, g.three])
    have ht : ({g.mark,a,b} : Finset V) = g.triangle := eq ▸ insert_erase g.inside
    let v : Fin 3 → V := ![g.mark,a,b]
    have im : univ.image v = g.triangle := by
      simpa [v, show (univ : Finset (Fin 3)) = {0,1,2} by decide] using ht
    have inj : Function.Injective v := fun i j h => card_image_iff.mp
      (show (univ.image v).card = (univ : Finset (Fin 3)).card by rw [im, g.three]; rfl)
      (mem_univ i) (mem_univ j) h
    exact ⟨⟨v,inj⟩, rfl, im⟩
  obtain ⟨v, hv, hv'⟩ := orient e
  obtain ⟨w, hw, hw'⟩ := orient f
  obtain ⟨p, hp⟩ := Equiv.Perm.exists_extending_pair v w v.injective w.injective
  let ink (g : Label V C) : Fin 2 ↪ C := ⟨![g.primary,g.secondary], by
    intro a b h; fin_cases a <;> fin_cases b <;> simp_all [g.different, g.different.symm]⟩
  obtain ⟨q,hq⟩ := Equiv.Perm.exists_extending_pair (ink e) (ink f)
    (ink e).injective (ink f).injective
  refine ⟨p,q,field_ext ?_ ((congrArg p hv.symm).trans ((hp 0).trans hw)) (hq 0) (hq 1)⟩
  change e.triangle.map p.toEmbedding = f.triangle
  rw [← hv', ← hw', map_eq_image, image_image]
  exact image_congr (fun i _ => hp i)

/-- **Retention cells inspected by a marked label.** If $e$ has carrier $V_e$ and colours $i,j$,
its inspected cells form the six-element set $V_e\times\{i,j\}$, including the single cell
required to be absent.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
def cells {V C : Type*} [DecidableEq C] (e : Label V C) := e.triangle ×ˢ {e.primary,e.secondary}

/-- **Relabelling preserves membership of support copies.** For permutations $p,q$, the
transported copy $(p(v),q(i))$ belongs to the copy support of the transported label if and only if
$(v,i)$ belongs to the original copy support.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
theorem copies {V C : Type*} [DecidableEq V] [DecidableEq C] (p : Equiv.Perm V) (q : Equiv.Perm C)
    {g : Label V C} {z : V × C} : (p z.1, q z.2) ∈ (chart V C).copies (send p q g) ↔
      z ∈ (chart V C).copies g := by
  rcases z with ⟨a,i⟩
  simp [chart, send, keptCopies]

private theorem graph {V C : Type*} (p : Equiv.Perm V) (q : Equiv.Perm C)
    {g : Label V C} {u : Finset V} : u.map p.toEmbedding ∈ (send p q g).triangle.powersetCard 2 ↔
      u ∈ g.triangle.powersetCard 2 := by classical simp [send]

private theorem disjoint_iff {V C : Type*} [DecidableEq V] [DecidableEq C]
    (p : Equiv.Perm V) (q : Equiv.Perm C) {g f : Label V C} :
    Disjoint ((chart V C).support (send p q g)) ((chart V C).support (send p q f)) ↔
      Disjoint ((chart V C).support g) ((chart V C).support f) := by
  rw [disjoint_left, disjoint_left]
  constructor
  · intro h z hg hf
    cases z with
    | inl a =>
      exact h (inl_mem_disjSum.mpr ((graph p q (g := g) (u := a)).mpr (inl_mem_disjSum.mp hg)))
        (inl_mem_disjSum.mpr ((graph p q (g := f) (u := a)).mpr (inl_mem_disjSum.mp hf)))
    | inr a =>
      exact h (inr_mem_disjSum.mpr ((copies p q (g := g) (z := a)).mpr (inr_mem_disjSum.mp hg)))
        (inr_mem_disjSum.mpr ((copies p q (g := f) (z := a)).mpr (inr_mem_disjSum.mp hf)))
  · intro h z hg hf
    cases z with
    | inl a =>
      let b := a.map p.symm.toEmbedding
      have eq : b.map p.toEmbedding = a := by simp [b, map_map]
      exact h (inl_mem_disjSum.mpr ((graph p q (g := g) (u := b)).mp (eq ▸ inl_mem_disjSum.mp hg)))
        (inl_mem_disjSum.mpr ((graph p q (g := f) (u := b)).mp (eq ▸ inl_mem_disjSum.mp hf)))
    | inr a =>
      let b := (p.symm a.1, q.symm a.2)
      have eq : (p b.1, q b.2) = a := by simp [b]
      exact h (inr_mem_disjSum.mpr ((copies p q (g := g) (z := b)).mp (eq ▸ inr_mem_disjSum.mp hg)))
        (inr_mem_disjSum.mpr ((copies p q (g := f) (z := b)).mp (eq ▸ inr_mem_disjSum.mp hf)))

private theorem paints_map {V C : Type*} [DecidableEq V] [DecidableEq C]
    (p : Equiv.Perm V) (q : Equiv.Perm C) {g : Label V C} {a b : V} {i : C}
    (h : paints g a b i) : paints (send p q g) (p a) (p b) (q i) := by
  obtain ⟨ab, ag, bg, rfl⟩ := h
  refine ⟨p.injective.ne ab, mem_map.mpr ⟨a,ag,rfl⟩, mem_map.mpr ⟨b,bg,rfl⟩, ?_⟩
  simp [chart, send, apply_ite q]

/-- **Relabelling preserves alternating squares.** If $S$ is an alternating square, simultaneously
applying any vertex permutation $p$ and colour permutation $q$ to all its labels again gives an
alternating square.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
theorem square_map {V C : Type*} [DecidableEq V] [DecidableEq C] (p : Equiv.Perm V)
    (q : Equiv.Perm C)
    {S : Finset (Label V C)} (hs : IsSquare S) : IsSquare (S.map (onLabels p q).toEmbedding) := by
  classical
  obtain ⟨v,g,i,j,ne,eq,mat,ha,hb,hc,hd⟩ := hs
  let L := onLabels p q
  refine ⟨v.trans p.toEmbedding, g.trans L.toEmbedding, q i, q j, q.injective.ne ne, ?_, ?_,
    paints_map p q ha, paints_map p q hb, paints_map p q hc, paints_map p q hd⟩
  · rw [eq, map_eq_image, image_image]; rfl
  · intro a ha b hb ne
    obtain ⟨f,hf,rfl⟩ := mem_map.mp ha
    obtain ⟨g,hg,rfl⟩ := mem_map.mp hb
    exact (disjoint_iff p q).mpr (mat _ hf _ hg (fun eq => ne (congrArg _ eq)))

end RelabelSquares

attribute [inherit_doc RelabelSquares.send] RelabelSquares.send.eq_1
attribute [inherit_doc RelabelSquares.cells] RelabelSquares.cells.eq_1

end FourFiveColouring
