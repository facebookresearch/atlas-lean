/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Order.SaddlePoint
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Attainment of pure security levels

The row player maximizes the payoff and the column player minimizes it. Compactness yields
optimal security strategies for each player; it does not by itself yield a pure saddle.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, §2.6, Lemma 2.6.3, pp. 46–47 (attained inequality in Euclidean spaces). The compact-space formulation and the saddle criterion are proved here.
-/

@[expose] public section

namespace MathlibExt.GameTheory.AttainedSecurityLevels

open Set

/-- **The pure maximin is attained and cannot exceed the attained pure minimax.** Let $f$ be a
continuous real payoff on a product of two nonempty compact strategy spaces. The worst payoff
$g(x)=\inf_y f(x,y)$ for row $x$ and the largest concession $h(y)=\sup_x f(x,y)$ for column $y$
depend continuously on the selected action. Each inner extremum has a realizing reply, and
both outer extrema have realizing actions. The two security levels coincide exactly when there
are pure actions $(a,b)$ with $f(x,b)\le f(a,y)$ for all $x,y$.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, §2.6, Lemma 2.6.3 and its proof, pp. 46–47 (inequality and attainment for Euclidean strategy sets). The extension to compact topological spaces and the equivalence with a pure saddle are proved here. -/
theorem attained_pure_security_levels {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [CompactSpace Y] [Nonempty X] [Nonempty Y] (f : C(X × Y, ℝ)) :
    let g (x : X) := ⨅ y, f (x, y)
    let h (y : Y) := ⨆ x, f (x, y)
    Continuous g ∧ Continuous h ∧
      (∀ x, ∃ y, f (x, y) = g x) ∧ (∀ y, ∃ x, f (x, y) = h y) ∧
      (∃ a, g a = ⨆ x, g x) ∧ (∃ b, h b = ⨅ y, h y) ∧
      (⨆ x, g x) ≤ ⨅ y, h y ∧
      ((⨆ x, g x) = ⨅ y, h y ↔ ∃ a b, IsSaddlePointOn univ univ (fun y x => f (x, y)) b a) := by
  intro g h
  have cg : Continuous g := by
    simpa only [g, iInf, image_univ] using isCompact_univ.continuous_sInf
      (f := fun (x : X) (y : Y) => f (x, y)) f.continuous
  have ch : Continuous h := by
    simpa only [h, iSup, image_univ] using isCompact_univ.continuous_sSup
      (f := fun (y : Y) (x : X) => f (x, y)) (f.continuous.comp continuous_swap)
  have row (x : X) : IsLeast (range fun y => f (x, y)) (g x) :=
    (isCompact_range (f.continuous.comp (Continuous.prodMk_right x))).isLeast_sInf
      (range_nonempty _)
  have col (y : Y) : IsGreatest (range fun x => f (x, y)) (h y) :=
    (isCompact_range (f.continuous.comp (Continuous.prodMk_left y))).isGreatest_sSup
      (range_nonempty _)
  have low := (isCompact_range cg).isGreatest_sSup (range_nonempty g)
  have high := (isCompact_range ch).isLeast_sInf (range_nonempty h)
  obtain ⟨a, ha⟩ := low.1
  obtain ⟨b, hb⟩ := high.1
  have hlo (x y) := (row x).2 (mem_range_self y)
  have hhi (x y) := (col y).2 (mem_range_self x)
  have gap : (⨆ x, g x) ≤ ⨅ y, h y := calc
    _ = g a := ha.symm
    _ ≤ f (a, b) := hlo a b
    _ ≤ h b := hhi a b
    _ = _ := hb
  refine ⟨cg, ch, fun x => (row x).1, fun y => (col y).1, ⟨a, ha⟩, ⟨b, hb⟩, gap, ?_⟩
  constructor
  · intro eq
    have hab : h b = g a := hb.trans (eq.symm.trans ha.symm)
    exact ⟨a, b, fun y _ x _ => (hhi x b).trans (hab ▸ hlo a y)⟩
  · rintro ⟨u, v, hs⟩
    obtain ⟨y, hy⟩ := (row u).1
    obtain ⟨x, hx⟩ := (col v).1
    have huv : h v ≤ g u := hx ▸ hy ▸ hs y (mem_univ _) x (mem_univ _)
    exact le_antisymm gap ((high.2 (mem_range_self v)).trans (huv.trans (low.2 (mem_range_self u))))

end MathlibExt.GameTheory.AttainedSecurityLevels
