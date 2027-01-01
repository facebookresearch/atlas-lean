/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.AlgebraicTopology.TopologicalSimplex
import MathlibExt.Topology.Convenient.StdSimplexMinimalFace
import MathlibExt.Topology.Convenient.StdSimplexProductCellGluing

/-!
# Gluing compatible singular simplices on a product of simplices

Each pair of ordinal maps out of `[d]` parametrizes a simplex in the product of two standard
simplices. A family of continuous maps from these simplices to a space `Z`, compatible with
ordinal reindexing, glues to a continuous map from the product to `Z`. Its restriction to
every parametrized simplex is the given map.
-/

public noncomputable section

open CategoryTheory Convexity Simplicial

namespace SimplexCategory.Prism

local notation "Bary" => fun (d : SimplexCategory) => StdSimplex ℝ (Fin (SimplexCategory.len d + 1))

private lemma sublevel_mass {d n : SimplexCategory} (w : Bary d) (f : d ⟶ n)
    (i : Fin (n.len + 1)) :
    ∑ k ∈ Finset.univ.filter (· ≤ i), (w.map f).weights k =
      ∑ j ∈ Finset.univ.filter (fun j => f j ≤ i), w.weights j := by
  simp only [StdSimplex.weights_map_apply]
  rw [Finset.sum_fiberwise_eq_sum_filter]
  simp

private lemma eq_of_map_eq {d n : SimplexCategory} (w : Bary d) (hw : ∀ i, 0 < w.weights i)
    (f g : d ⟶ n) (h : w.map f = w.map g) : f = g := by
  have bound (a b : d ⟶ n) (hab : w.map a = w.map b) (i : Fin (d.len + 1)) : b i ≤ a i := by
    by_contra! hi
    let s := Finset.univ.filter (fun j => b j ≤ a i)
    let t := Finset.univ.filter (fun j => a j ≤ a i)
    have hst : s ⊆ t := by
      intro j hj
      have hj' : b j ≤ a i := (Finset.mem_filter.mp hj).2
      have hji : j ≤ i := le_of_not_ge fun hij =>
        (hi.trans_le (b.toOrderHom.monotone hij)).not_ge hj'
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.toOrderHom.monotone hji⟩
    have hlt : ∑ j ∈ s, w.weights j < ∑ j ∈ t, w.weights j := by
      exact Finset.sum_lt_sum_of_subset hst (i := i) (by simp [t]) (by simp [s, hi.not_ge])
        (hw i) (fun j _ _ => (hw j).le)
    apply hlt.ne
    change _ = ∑ j ∈ Finset.univ.filter (fun j => a j ≤ a i), w.weights j
    rw [← sublevel_mass, ← hab, sublevel_mass]
  ext i
  exact le_antisymm (bound g f h.symm i) (bound f g h i)

variable {n m : SimplexCategory} {Z : Type*} [TopologicalSpace Z]
  (F : ∀ {d : SimplexCategory}, (d ⟶ n) → (d ⟶ m) → C(Bary d, Z))
  (hF : ∀ {d e : SimplexCategory} (r : e ⟶ d) (a : d ⟶ n) (b : d ⟶ m) (w : Bary e),
    F (r ≫ a) (r ≫ b) w = F a b (w.map r))

include hF

private lemma compatible {d e : SimplexCategory} (a : d ⟶ n) (b : d ⟶ m) (x : Bary d)
    (c : e ⟶ n) (f : e ⟶ m) (y : Bary e) (ha : x.map a = y.map c)
    (hb : x.map b = y.map f) : F a b x = F c f y := by
  obtain ⟨S, w, he⟩ := exists_shuffleCell_mem_range x y
  obtain ⟨k, r, _, z, hz, rfl⟩ := StdSimplex.exists_support_face_mono w
  let p : ⦋k⦌ ⟶ d := r ≫ SimplexCategory.Hom.mk ⟨S.projA, S.monoA⟩
  let q : ⦋k⦌ ⟶ e := r ≫ SimplexCategory.Hom.mk ⟨S.projB, S.monoB⟩
  have hp : z.map p = x := (StdSimplex.map_comp z r S.projA).trans (congrArg Prod.fst he)
  have hq : z.map q = y := (StdSimplex.map_comp z r S.projB).trans (congrArg Prod.snd he)
  have eqComp {l : SimplexCategory} (u : d ⟶ l) (v : e ⟶ l) (h : x.map u = y.map v) :
      p ≫ u = q ≫ v := by
    apply eq_of_map_eq z hz
    change z.map (u ∘ p) = z.map (v ∘ q)
    simpa only [StdSimplex.map_comp, Function.comp_apply, hp, hq] using h
  rw [← hp, ← hq, ← hF, ← hF, eqComp a c ha, eqComp b f hb]

/-- Glue a compatible family of singular simplices on a product of two standard simplices.
The resulting map agrees with the family on every pair of ordinal maps, not only shuffles. -/
theorem exists_gluing : ∃ G : C(Bary n × Bary m, Z),
    ∀ {d : SimplexCategory} (a : d ⟶ n) (b : d ⟶ m) (w : Bary d),
      G (w.map a, w.map b) = F a b w := by
  let π := shuffleGluingCoverMap n.len m.len
  let sec := Function.surjInv (surjective_shuffleGluingCoverMap n.len m.len)
  have hs : Function.RightInverse sec π := Function.rightInverse_surjInv _
  let val (p : Bary n × Bary m) :=
    F (SimplexCategory.Hom.mk ⟨(sec p).1.projA, (sec p).1.monoA⟩ : ⦋n.len + m.len⦌ ⟶ n)
      (SimplexCategory.Hom.mk ⟨(sec p).1.projB, (sec p).1.monoB⟩) (sec p).2
  have hv {d : SimplexCategory} (a : d ⟶ n) (b : d ⟶ m) (w : Bary d) :
      val (w.map a, w.map b) = F a b w :=
    compatible F hF _ _ _ _ _ _ (congrArg Prod.fst (hs _)) (congrArg Prod.snd (hs _))
  refine ⟨⟨val, (isQuotientMap_shuffleGluingCoverMap n.len m.len).continuous_iff.mpr ?_⟩, hv⟩
  rw [continuous_sigma_iff]
  intro S
  let a : ⦋n.len + m.len⦌ ⟶ n := .mk ⟨S.projA, S.monoA⟩
  let b : ⦋n.len + m.len⦌ ⟶ m := .mk ⟨S.projB, S.monoB⟩
  exact (F a b).continuous.congr fun w => (hv a b w).symm

end SimplexCategory.Prism
