/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Quasiconvex
public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Order.ConditionallyCompleteLattice.Indexed
import Mathlib.Tactic.Linarith

/-!
# Real-valued quasiconcave fits to prescribed bands

At each level, take the convex hull of the points whose lower bound reaches that level.
A feasible upper bound must clear every such hull. When the levels reaching each point are
bounded above there, their pointwise supremum is the least quasiconcave majorant. A highest
level need not exist.
-/

public section

open Set

namespace QuasiconcaveFit

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

private abbrev levels (l : E → ℝ) (x : E) : Set ℝ := {t | x ∈ convexHull ℝ {z | t ≤ l z}}

private lemma base_mem (l : E → ℝ) (x : E) : l x ∈ levels l x := by
  apply subset_convexHull ℝ; exact le_refl (l x)

private lemma level_mono {l : E → ℝ} {x : E} {s t : ℝ} (h : s ≤ t) (hl : t ∈ levels l x) :
    s ∈ levels l x := convexHull_mono (fun _ hz ↦ h.trans hz) hl

private lemma hull_le {f l : E → ℝ} (hf : QuasiconcaveOn ℝ univ f) (hl : l ≤ f) (t : ℝ) :
    convexHull ℝ {z | t ≤ l z} ⊆ {z | t ≤ f z} := by
  apply convexHull_min
  · intro z hz; exact (show t ≤ l z from hz).trans (hl z)
  · simpa using hf t

/-- **Convex upper level hulls characterize quasiconcave band fits.**
For real lower and upper bounds $l,u$ on a real vector space, a quasiconcave function
lies between them everywhere exactly when, at every real level $t$, the convex hull of
$\{l\ge t\}$ lies inside $\{u\ge t\}$. The bounds need not be continuous or bounded.

Source: proved here. -/
theorem exists_between_iff_level_hulls (l u : E → ℝ) :
    (∃ f : E → ℝ, QuasiconcaveOn ℝ univ f ∧ l ≤ f ∧ f ≤ u) ↔
      ∀ t : ℝ, convexHull ℝ {z | t ≤ l z} ⊆ {z | t ≤ u z} := by
  constructor
  · rintro ⟨f,hf,hl,hu⟩ t z hz; exact (hull_le hf hl t hz).trans (hu z)
  · intro H
    have bd (z : E) : BddAbove (levels l z) := ⟨u z,fun t ht ↦ H t ht⟩
    let f (z : E) := sSup (levels l z)
    refine ⟨f, ?_, fun z ↦ le_csSup (bd z) (base_mem l z),
      fun z ↦ csSup_le ⟨l z,base_mem l z⟩ (fun t ht ↦ H t ht)⟩
    apply convex_univ.quasiconcaveOn_of_convex_ge
    intro t x hx y hy a b ha hb hab
    change t ≤ f (a • x + b • y)
    by_contra! hh
    obtain ⟨s,hs₀,hs⟩ := exists_between hh
    have mem (z : E) (hz : t ≤ f z) : s ∈ levels l z := by
      obtain ⟨r,hr,hsr⟩ := exists_lt_of_lt_csSup ⟨l z,base_mem l z⟩ (hs.trans_le hz)
      exact level_mono hsr.le hr
    exact hs₀.not_ge (le_csSup (bd _) ((convex_convexHull ℝ _) (mem x hx) (mem y hy) ha hb hab))

/-- **Least quasiconcave majorant from the levels reaching each point.**
For a real function $l$, suppose that at each point $x$ the real levels $t$ for which
$x$ belongs to the convex hull of $\{l\ge t\}$ are bounded above. Their pointwise
supremum defines the least quasiconcave majorant of $l$. No common upper bound is needed.

Source: proved here. -/
theorem isLeast_quasiconcave_majorant (l : E → ℝ)
    (h : ∀ x, BddAbove {t : ℝ | x ∈ convexHull ℝ {z | t ≤ l z}}) :
    IsLeast {f : E → ℝ | QuasiconcaveOn ℝ univ f ∧ l ≤ f}
      (fun x ↦ sSup {t : ℝ | x ∈ convexHull ℝ {z | t ≤ l z}}) := by
  let u (x : E) := sSup (levels l x)
  have least (f : E → ℝ) (hf : QuasiconcaveOn ℝ univ f) (hl : l ≤ f) : u ≤ f :=
    fun x ↦ csSup_le ⟨l x,base_mem l x⟩ (fun t ht ↦ hull_le hf hl t ht)
  obtain ⟨f,hf,hl,hu⟩ := (exists_between_iff_level_hulls l u).mpr (fun _ x hx ↦ le_csSup (h x) hx)
  have he : u = f := le_antisymm (least f hf hl) hu
  change IsLeast _ u; exact ⟨he ▸ And.intro hf hl, fun g hg ↦ least g hg.1 hg.2⟩

private lemma local_necessity {l u f : E → ℝ} {s : Finset E} {z : E} {t : ℝ}
    (hf : QuasiconcaveOn ℝ univ f) (hl : ∀ x ∈ s, l x ≤ f x) (hu : f z ≤ u z)
    (ht : ∀ x ∈ s, t ≤ l x) (hz : z ∈ convexHull ℝ (s : Set E)) : t ≤ u z := by
  have hs : (s : Set E) ⊆ {x | t ≤ f x} := fun x hx ↦ (ht x hx).trans (hl x hx)
  have H : Convex ℝ {x | t ≤ f x} := by simpa using hf t
  exact (show t ≤ f z from convexHull_min hs H hz).trans hu

/-- **A finite-dimensional quasiconcave band fit is determined by small subsamples.**
In dimension $d$, lower and upper value bounds on the entire space admit a quasiconcave
fit if and only if every set of at most $d+2$ points admits a fit on those points. The
locally chosen quasiconcave functions need not agree away from their subsamples.

Source: proved here. -/
theorem exists_between_iff_small_samples [FiniteDimensional ℝ E] (l u : E → ℝ) :
    (∃ f : E → ℝ, QuasiconcaveOn ℝ univ f ∧ l ≤ f ∧ f ≤ u) ↔
      ∀ s : Finset E, s.card ≤ Module.finrank ℝ E + 2 → ∃ f : E → ℝ,
        QuasiconcaveOn ℝ univ f ∧ ∀ z ∈ s, f z ∈ Icc (l z) (u z) := by
  classical
  constructor
  · rintro ⟨f,hf,h₁,h₂⟩ s _; exact ⟨f,hf,fun z _ ↦ ⟨h₁ z,h₂ z⟩⟩
  · intro H; apply (exists_between_iff_level_hulls l u).mpr
    intro t z hz; rw [convexHull_eq_union] at hz; simp only [mem_iUnion, exists_prop] at hz
    obtain ⟨s,hs,hi,hz⟩ := hz
    have hc : s.card ≤ Module.finrank ℝ E + 1 := by
      simpa using hi.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
    obtain ⟨f,hf,h⟩ := H (insert z s) ((Finset.card_insert_le ..).trans (by omega))
    exact local_necessity hf (fun x hx ↦ (h x (Finset.mem_insert_of_mem hx)).1)
      (h z (Finset.mem_insert_self ..)).2 (fun x hx ↦ hs hx) hz

/-- **Least uniform error of approximation by a quasiconcave function.**
For each real level $t$ and each point $x$ in the convex hull of $\{g\ge t\}$, form the
level deficit $t-g(x)$. If these deficits are bounded above, half their supremum is the
least nonnegative uniform error of a quasiconcave approximation. The minimum is attained
without assuming the original function is bounded or continuous.

Source: proved here. -/
theorem isLeast_quasiconcave_uniform_error (g : E → ℝ) :
    let D := {d : ℝ | ∃ (t : ℝ) (x : E), x ∈ convexHull ℝ {z | t ≤ g z} ∧ d = t - g x}
    BddAbove D → IsLeast {r : ℝ | 0 ≤ r ∧ ∃ f : E → ℝ, QuasiconcaveOn ℝ univ f ∧
      ∀ x, |f x - g x| ≤ r} (sSup D / 2) := by
  intro D hD
  have hz : (0 : ℝ) ∈ D := ⟨g 0,0,base_mem g 0,(sub_self _).symm⟩
  have equiv (r : ℝ) : (∃ f : E → ℝ, QuasiconcaveOn ℝ univ f ∧ ∀ x, |f x - g x| ≤ r) ↔
      ∀ d ∈ D, d ≤ 2*r := by
    constructor
    · rintro ⟨f,hf,h⟩ _ ⟨t,z,ht,rfl⟩
      have hs : {x | t ≤ g x} ⊆ {x | t-r ≤ f x} := by
        intro x hx; change t ≤ g x at hx; change t-r ≤ f x; linarith only [(abs_le.mp (h x)).1,hx]
      have H : Convex ℝ {x | t-r ≤ f x} := by simpa using hf (t-r)
      have hh : t-r ≤ f z := convexHull_min hs H ht
      linarith only [hh,(abs_le.mp (h z)).2]
    · intro H
      have hh (t : ℝ) : {z : E | t ≤ g z - r} = {z | t+r ≤ g z} := by ext; simp [le_sub_iff_add_le]
      obtain ⟨f,hf,hl,hu⟩ := (exists_between_iff_level_hulls (fun z ↦ g z-r) (fun z ↦ g z+r)).mpr
        (by intro t x hx; rw [hh] at hx; change t ≤ g x+r
            linarith only [H _ ⟨t+r,x,hx,rfl⟩])
      exact ⟨f,hf,fun x ↦ abs_le.mpr ⟨by linarith only [hl x],by linarith only [hu x]⟩⟩
  constructor
  · exact ⟨by linarith only [le_csSup hD hz], (equiv _).mpr (fun d hd ↦ by
      linarith only [le_csSup hD hd])⟩
  · rintro r ⟨_,hr⟩; linarith only [csSup_le ⟨0,hz⟩ ((equiv r).mp hr)]

end QuasiconcaveFit
