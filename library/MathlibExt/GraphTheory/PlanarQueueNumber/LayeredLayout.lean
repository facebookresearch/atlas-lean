/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GraphTheory.PlanarQueueNumber.TreewidthQueues
import Mathlib.Data.Finset.Max
import MathlibExt.GraphTheory.PlanarQueueNumber.LayeredArithmetic

/-! # Lifting a queue layout through a layered partition of width one -/

namespace PlanarQueueNumber

open SimpleGraph

/-- **Lifting through a width-one partition.** Let $G$ have finitely many vertices. Suppose each
part contains at most one vertex per layer, edges stay in the same or consecutive layers, and an
edge between distinct parts projects to an edge of $H$. A strict $k$-queue layout of $H$ then
gives a $(3k+1)$-queue layout of $G$. -/
public theorem lift_layout {V W : Type} [Finite V] {G : SimpleGraph V} {H : SimpleGraph W}
    (layer : V → ℕ) (part : V → W)
    (hwidth : ∀ {u v}, layer u = layer v → part u = part v → u = v)
    (hspan : ∀ {u v}, G.Adj u v → layer v ≤ layer u + 1)
    (hproj : ∀ {u v}, G.Adj u v → part u ≠ part v → H.Adj (part u) (part v))
    {k : ℕ} (hH : StrictQueues H k) :
    ∃ (ord : V → ℕ) (q : G.edgeSet → Fin (3*k+1)), Function.Injective ord ∧
      ∀ v w x y (hvw : G.Adj v w) (hxy : G.Adj x y), ord v < ord x → ord x < ord y → ord y < ord w →
      q ⟨s(v,w),G.mem_edgeSet.mpr hvw⟩ ≠ q ⟨s(x,y),G.mem_edgeSet.mpr hxy⟩ := by
  classical
  let finiteV : Fintype V := Fintype.ofFinite V
  let rank := hH.pos
  have hrank := hH.inj
  obtain ⟨q,hn,_⟩ := hH.edge_assignment
  let r v := rank (part v)
  let b := Finset.univ.sup r + 1
  have rb (u : V) : r u < b :=
    Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ u))
  let o v := layer v * b + r v
  have ol {u v : V} : o u < o v ↔ layer u < layer v ∨ layer u = layer v ∧ r u < r v :=
    packed_lt (rb u) (rb v)
  have oi : Function.Injective o := by
    intro u v huv
    have h₁ := ol (u := u) (v := v)
    have h₂ := ol (u := v) (v := u)
    exact hwidth (by omega) (hrank (show r u = r v by omega))
  let col (e : Sym2 W) := if he : e ∈ H.edgeSet then (q ⟨e, he⟩).val else 0
  let c (u v : V) := col s(part u, part v)
  have ce {u v : V} (h : H.Adj (part u) (part v)) :
      c u v = (q ⟨s(part u, part v), H.mem_edgeSet.mpr h⟩).val :=
    dite_eq_left (H.mem_edgeSet.mpr h)
  have cp {u v : V} (h : G.Adj u v) (h' : r u ≠ r v) : H.Adj (part u) (part v) :=
    hproj h (fun he => h' (congrArg rank he))
  have cb {u v : V} (h : G.Adj u v) (h' : r u ≠ r v) : c u v < k := by
    rw [ce (cp h h')]
    exact Fin.isLt _
  have cn {u v x y : V} (huv : G.Adj u v) (hxy : G.Adj x y)
      (h₁ : r u < r x) (h₂ : r x < r y) (h₃ : r y < r v) : c u v ≠ c x y := by
    have ha := cp huv (h₁.trans (h₂.trans h₃)).ne
    have hb := cp hxy h₂.ne
    rw [ce ha, ce hb]
    exact fun he => hn _ _ _ _ ha hb h₁ h₂ h₃ (Fin.ext he)
  let f u v := blockColor k (layer u) (layer v) (r u) (r v) (c u v)
  let color := sortPair o oi f
  have bounded (e : Sym2 V) (h : e ∈ G.edgeSet) : color e < 3 * k + 1 := by
    induction e using Sym2.ind with
    | _ u v =>
      rcases le_total (o u) (o v) with hle | hle
      · rw [show color s(u, v) = f u v from sortPair_of_le oi f hle]
        exact blockColor_lt (cb (G.mem_edgeSet.mp h))
      · rw [Sym2.eq_swap, show color s(v, u) = f v u from sortPair_of_le oi f hle]
        exact blockColor_lt (cb (G.mem_edgeSet.mp h).symm)
  refine ⟨o, fun e => ⟨color e.val, bounded _ e.property⟩, oi, ?_⟩
  intro u v x y huv hxy hux hxy' hyv he
  have he' : color s(u, v) = color s(x, y) := congrArg Fin.val he
  change sortPair o oi f _ = sortPair o oi f _ at he'
  rw [sortPair_of_le oi f (hux.trans (hxy'.trans hyv)).le, sortPair_of_le oi f hxy'.le] at he'
  apply blockColor_ne (ol.mp hux) (ol.mp hxy') (ol.mp hyv) (hspan huv) (hspan hxy)
    (cb huv) (cb hxy) (cn huv hxy) ?_ he'
  intro h₁ h₂ h₃
  have hne := (cn hxy.symm huv.symm h₁ h₂ h₃).symm
  change col s(part v, part u) ≠ col s(part y, part x) at hne
  simpa only [c, Sym2.eq_swap (a := part u) (b := part v),
    Sym2.eq_swap (a := part x) (b := part y)] using hne

/-- **The 766-queue bound from a partition.** For a finite graph with a width-one layered
partition and a finite quotient of treewidth at most eight, the unordered edges admit a layout
with at most $766$ queues. -/
public theorem layout_766_of_partition {V W : Type} [Finite V] [Finite W] {G : SimpleGraph V}
    {H : SimpleGraph W} (layer : V → ℕ) (part : V → W)
    (hwidth : ∀ {u v}, layer u = layer v → part u = part v → u = v)
    (hspan : ∀ {u v}, G.Adj u v → layer v ≤ layer u + 1)
    (hproj : ∀ {u v}, G.Adj u v → part u ≠ part v → H.Adj (part u) (part v))
    (hH : H.HasTreewidthAtMost 8) : ∃ (ord : V → ℕ) (q : G.edgeSet → Fin 766),
    Function.Injective ord ∧ ∀ v w x y (hvw : G.Adj v w) (hxy : G.Adj x y),
      ord v < ord x → ord x < ord y → ord y < ord w →
      q ⟨s(v,w),G.mem_edgeSet.mpr hvw⟩ ≠ q ⟨s(x,y),G.mem_edgeSet.mpr hxy⟩ := by
  let finiteV : Fintype V := Fintype.ofFinite V
  let finiteW : Fintype W := Fintype.ofFinite W
  obtain ⟨Q⟩ := strictQueues_of_treewidth hH
  exact lift_layout layer part hwidth hspan hproj Q

end PlanarQueueNumber
