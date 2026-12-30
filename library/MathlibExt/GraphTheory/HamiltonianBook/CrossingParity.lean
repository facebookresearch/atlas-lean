/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.HamiltonianBook.Arc

/-!
# Opposite parities for alternating chords

In a straight-line planar drawing with distinct vertex abscissae, take a simple cycle
and two chords with alternating endpoints. Split at the ends of the first chord and
close each piece with a copy of that chord. Its two orientations cancel. Transport
the two counts from the second chord to the two cycle edges incident to the first
vertex. The remaining contributions from three incident edges have odd sum.
-/

namespace MetaMathlibExt.FiveColor.HamiltonianBook

variable {V : Type*} {G : SimpleGraph V} {D : Drawing G} {a b c d u v : V}

private theorem corner (hu : G.Adj a u) (hv : G.Adj a v) (hc : G.Adj a c)
    (huv : u ≠ v) (huc : u ≠ c) (hvc : v ≠ c) {x y z : ℝ}
    (hx : Near D a u x) (hy : Near D a v y) (hz : Near D a c z) :
    (rayEdge D a v x (D.height a u x) + rayEdge D a u y (D.height a v y) +
      (rayEdge D a c x (D.height a u x) + rayEdge D a u z (D.height a c z)) +
      (rayEdge D a c y (D.height a v y) + rayEdge D a v z (D.height a c z))) % 2 = 1 := by
  rw [paired_rays hu hv huv hx hy, paired_rays hu hc huc hx hz, paired_rays hv hc hvc hy hz]
  rcases lt_or_gt_of_ne (D.xinj.ne hu.ne) with su | su <;>
    rcases lt_or_gt_of_ne (D.xinj.ne hv.ne) with sv | sv <;>
    rcases lt_or_gt_of_ne (D.xinj.ne hc.ne) with sc | sc <;>
    simp [tick, su, sv, sc, su.not_gt, sv.not_gt, sc.not_gt]

/-- The parity of `W` at abscissa `τ a b` and ordinate `D.height a b (τ a b)`. -/
@[expose] public noncomputable def pageAt (D : Drawing G) (τ : V → V → ℝ)
    (W : ℝ → ℝ → ℤ) (a b : V) : Fin 2 :=
  ⟨(W (τ a b) (D.height a b (τ a b)) % 2).toNat, by omega⟩

/-- Take an arc from `u` to `c` in `S` and another from `c` to `v` in `T`, closed by
edges `au` and `va` at an outside vertex `a` with distinct neighbors `u`, `v`, and `c`.
Assume `b` connects to `u` outside `insert a T`, and `d` to `v` outside `insert a S`.
In a straight-line planar drawing with distinct vertex abscissae, let `τ` assign near
abscissae to all ordered pairs of distinct vertices. For edges `ac` and `bd` the probes
at `a` and `b` give different parities of the closed walk's signed ray sum `W`. -/
public theorem opposite_pages {S T P Q : Set V} {X Y W U Z : ℝ → ℝ → ℤ}
    {τ : V → V → ℝ} (near : ∀ i j, i ≠ j → Near D i j (τ i j))
    (hau : G.Adj a u) (hav : G.Adj a v) (hac : G.Adj a c) (hbd : G.Adj b d)
    (huv : u ≠ v) (huc : u ≠ c) (hvc : v ≠ c)
    (haS : a ∉ S) (haT : a ∉ T)
    (hX : Arc D S u c X) (hY : Arc D T c v Y)
    (hU : Arc D P u b U) (hZ : Arc D Q d v Z)
    (hP : ∀ i ∈ P, i ∉ insert a T) (hQ : ∀ i ∈ Q, i ∉ insert a S)
    (hW : W = rayEdge D a u + X + Y + rayEdge D v a) :
    pageAt D τ W a c ≠ pageAt D τ W b d := by
  obtain ⟨hu, hc⟩ := hX.endpoints
  obtain ⟨hc', hv⟩ := hY.endpoints
  have hb := hP b hU.endpoints.2
  have hd := hQ d hZ.endpoints.1
  let F := rayEdge D a u + X + rayEdge D c a
  let H := rayEdge D a c + Y + rayEdge D v a
  have hF : Arc D (insert a S) a a F :=
    .join (.join (.edge (by simp) (Set.mem_insert_of_mem a hu) hau)
      (hX.mono (Set.subset_insert ..))) (.edge (Set.mem_insert_of_mem a hc) (by simp) hac.symm)
  have hH : Arc D (insert a T) a a H :=
    .join (.join (.edge (by simp) (Set.mem_insert_of_mem a hc') hac)
      (hY.mono (Set.subset_insert ..))) (.edge (Set.mem_insert_of_mem a hv) (by simp) hav.symm)
  have nx := near a u hau.ne
  have ny := near a v hav.ne
  have nz := near a c hac.ne
  have nt := near b d hbd.ne
  have hf := (hF.to_far_end hbd hd nt).trans
    ((hF.across hZ hQ).trans (hF.to_far_end hav (hQ _ hZ.endpoints.2) ny).symm)
  have hh := (hH.at_near hbd hb nt).trans
    ((hH.across hU hP).symm.trans (hH.to_far_end hau (hP _ hU.endpoints.1) nx).symm)
  have odd := corner hau hav hac huv huc hvc nx ny nz
  subst W
  intro e
  have he := congrArg Fin.val e
  simp only [F, H, pageAt, Pi.add_apply, rayEdge_rev D hav.ne, rayEdge_rev D hac.ne,
    hX.at_near hav haS ny, hX.at_near hac haS nz, hY.at_near hau haT nx,
    hY.at_near hac haT nz] at hf hh he
  omega

end MetaMathlibExt.FiveColor.HamiltonianBook
