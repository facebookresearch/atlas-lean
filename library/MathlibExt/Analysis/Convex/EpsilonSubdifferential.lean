/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Convex.Subdifferential
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Tactic.Linarith

/-!
# The ε-subdifferential

For a function $f$ on a real normed space with values in the extended reals, a point $x$ where
$f(x)$ is finite and a real number $\varepsilon$, the ε-subdifferential $\partial_\varepsilon f(x)$
is the set of continuous real linear functionals that give an affine lower bound of $f$ through
$f(x) - \varepsilon$ at $x$; it is empty where $f(x)$ is infinite. Each such set is convex and
closed in the weak* topology, the sets grow with $\varepsilon$, and their intersection over
$\varepsilon > 0$ is the convex subdifferential `MetaMathlibExt.convexSubdifferential`.

## Main definitions

* `epsilonSubdifferential`: the ε-subdifferential, in the conventions of
  `MetaMathlibExt.convexSubdifferential`.

## Main results

* `isClosed_convex_monotone_iInter_epsilonSubdifferential`: weak*-closedness, convexity,
  monotonicity in $\varepsilon$, and the intersection over $\varepsilon > 0$.

## Implementation notes

* The weak* topology is the topology of `WeakDual ℝ E`; the closedness statement is about the image
  of the set under `StrongDual.toWeakDual`.
* As for `MetaMathlibExt.convexSubdifferential`, the definition needs no convexity of $f$, and the
  set is empty when $f(x)$ is $-\infty$ or $+\infty$.

## References

* A. Hantoute, M. A. López and C. Zălinescu, *Subdifferential calculus rules in convex analysis:
  a unifying approach via pointwise supremum functions*, SIAM J. Optim. 19(2) (2008), 863–882,
  Section 2, p. 868; read in the version posted in the University of Alicante's repository,
  https://rua.ua.es/server/api/core/bitstreams/31efa132-2d6b-4a33-b577-9771c75b67eb/content.
* A. Brøndsted and R. T. Rockafellar, *On the subdifferentiability of convex functions*,
  Proc. Amer. Math. Soc. 16(4) (1965), 605–611, Section 3 (not read).
-/

@[expose] public section

namespace MathlibExt.Analysis.Convex.EpsilonSubdifferential

open MetaMathlibExt

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **ε-subdifferential of a convex function.** Let $E$ be a real normed space, let
$f : E \to [-\infty, +\infty]$ be a function with values in the extended reals, let $x \in E$, and
let $\varepsilon$ be a real number. When $f(x)$ is finite, the ε-subdifferential of $f$ at $x$ is
the set

$$\partial_\varepsilon f(x) = \{x^* : f(z) \ge f(x) - \varepsilon + x^*(z - x)
\text{ for all } z \in E\}$$

of continuous real linear functionals $x^*$ on $E$, the ε-subgradients of $f$ at $x$. When
$f(x)$ is $-\infty$ or $+\infty$, the set is empty. The definition requires neither convexity of
$f$ nor $\varepsilon > 0$.

Sources:
- For the inequality defining ε-subgradients (also called approximate subgradients here) and the
  empty set at infinite values, see [A. Hantoute, M. A. López and C. Zălinescu, *Subdifferential
  calculus rules in convex analysis: a unifying approach via pointwise supremum functions*,
  SIAM J. Optim. 19(2) (2008) (University of Alicante copy, Section 2,
  pp. 866, 868) (not read; unverified)][hantoute2008subdifferential].
  There the space is real, locally convex and Hausdorff, $f$ is convex and $\varepsilon \ge 0$.
  Here $E$ is normed, $f$ need not be convex and $\varepsilon$ is any real number.
- For the ε-subdifferential, see also [A. Brøndsted and R. T. Rockafellar, *On the
  subdifferentiability of convex functions*, Proc. Amer. Math. Soc. 16(4) (1965)
  (Section 3, definition (3.1) and the following remarks, p. 608)
  (not read; unverified)][brondsted1965subdifferentiability]. -/
def epsilonSubdifferential (f : E → EReal) (x : E) (ε : ℝ) : Set (E →L[ℝ] ℝ) :=
  {g | f x ≠ ⊥ ∧ f x ≠ ⊤ ∧ ∀ y, f x - ε + (g (y - x) : EReal) ≤ f y}

-- At a point where `f x` is the real number `c`, membership in the ε-subdifferential is a
-- family of inequalities between extended reals with real left-hand sides.
private theorem mem_iff_of_eq_coe {f : E → EReal} {x : E} {c : ℝ} (hc : f x = c) (ε : ℝ)
    (g : E →L[ℝ] ℝ) :
    g ∈ epsilonSubdifferential f x ε ↔ ∀ y, ((c - ε + g (y - x) : ℝ) : EReal) ≤ f y := by
  simp only [epsilonSubdifferential, Set.mem_ofPred_eq, hc, ne_eq, EReal.coe_ne_bot,
    EReal.coe_ne_top, not_false_eq_true, true_and]
  refine forall_congr' fun y => ?_
  rw [EReal.coe_add, EReal.coe_sub]

-- At a point where `f x` is infinite, the ε-subdifferential is empty.
private theorem eq_empty_of_not_finite {f : E → EReal} {x : E} (h : ¬ (f x ≠ ⊥ ∧ f x ≠ ⊤))
    (ε : ℝ) : epsilonSubdifferential f x ε = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ hg => h ⟨hg.1, hg.2.1⟩

-- An extended real number lying above every `a - δ` with `δ > 0` lies above `a`.
private theorem le_of_forall_pos_coe_sub_le {a : ℝ} {t : EReal}
    (h : ∀ δ : ℝ, 0 < δ → ((a - δ : ℝ) : EReal) ≤ t) : (a : EReal) ≤ t := by
  induction t using EReal.rec with
  | bot => exact absurd (le_bot_iff.mp (h 1 one_pos)) (EReal.coe_ne_bot _)
  | coe d =>
    have h' : ∀ δ : ℝ, 0 < δ → a ≤ d + δ := fun δ hδ => by
      have := h δ hδ
      norm_cast at this
      linarith
    exact_mod_cast le_of_forall_pos_le_add h'
  | top => exact le_top

/-- **Weak*-closedness, convexity and monotonicity of the ε-subdifferential, and its
intersection.** Let $E$ be a real normed space, let $f : E \to [-\infty, +\infty]$ be any
function with values in the extended reals, and let $x \in E$. For a real number
$\varepsilon$, let $\partial_\varepsilon f(x)$ be the ε-subdifferential of $f$ at $x$: when $f(x)$
is finite, the set of continuous real linear functionals $x^*$ on $E$ with
$f(z) \ge f(x) - \varepsilon + x^*(z - x)$ for all $z \in E$, and the empty set otherwise. Let
$\partial f(x)$ be the subdifferential of $f$ at $x$: when $f(x)$ is finite, the set of
continuous real linear functionals $x^*$ on $E$ with $f(z) \ge f(x) + x^*(z - x)$ for all
$z \in E$, and the empty set otherwise. Then:

1. for every real $\varepsilon$, the set $\partial_\varepsilon f(x)$ is convex, and it is closed in
   the weak* topology, the topology of pointwise convergence on $E$;
2. $\partial_\varepsilon f(x) \subseteq \partial_{\varepsilon'} f(x)$ whenever
   $\varepsilon \le \varepsilon'$;
3. the intersection of the sets $\partial_\varepsilon f(x)$ over all $\varepsilon > 0$ is
   $\partial f(x)$.

The convexity of $f$, which the source assumes, is not used.

Source: derived here, for the properties of the ε-subdifferential in A. Hantoute, M. A. López
and C. Zălinescu, "Subdifferential calculus rules in convex analysis: a unifying approach via
pointwise supremum functions", SIAM J. Optim. 19(2) (2008), 863–882, Section 2, p. 868 (the
version posted in the University of Alicante's repository), which are stated there for convex
functions with values in the extended reals on a separated locally convex space and for
$\varepsilon \ge 0$: the set $\partial_\varepsilon f(x)$ is weak*-closed and convex, and
$\partial f(x)$ is the intersection of the sets $\partial_\varepsilon f(x)$ over
$\varepsilon > 0$. Part 2, the proofs, and the statements for every real $\varepsilon$ and without
convexity are derived here. -/
theorem isClosed_convex_monotone_iInter_epsilonSubdifferential (f : E → EReal) (x : E) :
    (∀ ε : ℝ, IsClosed (StrongDual.toWeakDual '' epsilonSubdifferential f x ε) ∧
      Convex ℝ (epsilonSubdifferential f x ε)) ∧
    Monotone (epsilonSubdifferential f x) ∧
    ⋂ ε > 0, epsilonSubdifferential f x ε = convexSubdifferential f x := by
  by_cases hfin : f x ≠ ⊥ ∧ f x ≠ ⊤
  swap
  · -- Where `f x` is infinite, every set in sight is empty.
    have hempty := eq_empty_of_not_finite hfin
    refine ⟨fun ε => ?_, fun ε ε' _ => by simp [hempty], ?_⟩
    · simp only [hempty, Set.image_empty]
      exact ⟨isClosed_empty, convex_empty⟩
    · ext g
      simp only [Set.mem_iInter, hempty, Set.mem_empty_iff_false, mem_convexSubdifferential_iff]
      exact ⟨fun h => (h 1 one_pos).elim, fun h => (hfin ⟨h.1, h.2.1⟩).elim⟩
  -- Write `f x = c` with `c` real.
  set c : ℝ := (f x).toReal with hc_def
  have hc : f x = c := (EReal.coe_toReal hfin.2 hfin.1).symm
  refine ⟨fun ε => ⟨?_, ?_⟩, ?_, ?_⟩
  · -- The image in the weak* dual is an intersection of closed sets, one for each `y`.
    have himage : StrongDual.toWeakDual '' epsilonSubdifferential f x ε =
        ⋂ y, {φ : WeakDual ℝ E | ((c - ε + φ (y - x) : ℝ) : EReal) ≤ f y} := by
      ext φ
      rw [LinearEquiv.image_eq_preimage_symm, Set.mem_preimage, mem_iff_of_eq_coe hc,
        Set.mem_iInter]
      rfl
    rw [himage]
    refine isClosed_iInter fun y => isClosed_le ?_ continuous_const
    exact continuous_coe_real_ereal.comp (continuous_const.add (WeakDual.eval_continuous _))
  · -- Each defining inequality is affine in the functional.
    intro g₁ hg₁ g₂ hg₂ a b ha hb hab
    rw [mem_iff_of_eq_coe hc] at hg₁ hg₂ ⊢
    intro y
    have h₁ := hg₁ y
    have h₂ := hg₂ y
    have happ : (a • g₁ + b • g₂) (y - x) = a * g₁ (y - x) + b * g₂ (y - x) := by simp
    rw [happ]
    generalize g₁ (y - x) = u₁ at h₁ ⊢
    generalize g₂ (y - x) = u₂ at h₂ ⊢
    generalize f y = t at h₁ h₂ ⊢
    induction t using EReal.rec with
    | bot => exact absurd (le_bot_iff.mp h₁) (EReal.coe_ne_bot _)
    | coe d =>
      have h₁' : c - ε + u₁ ≤ d := EReal.coe_le_coe_iff.mp h₁
      have h₂' : c - ε + u₂ ≤ d := EReal.coe_le_coe_iff.mp h₂
      refine EReal.coe_le_coe_iff.mpr ?_
      have hd : a * d + b * d = d := by rw [← add_mul, hab, one_mul]
      have hce : a * (c - ε) + b * (c - ε) = c - ε := by rw [← add_mul, hab, one_mul]
      linarith [mul_le_mul_of_nonneg_left h₁' ha, mul_le_mul_of_nonneg_left h₂' hb]
    | top => exact le_top
  · -- A larger `ε` weakens every defining inequality.
    intro ε ε' hεε' g hg
    rw [mem_iff_of_eq_coe hc] at hg ⊢
    intro y
    refine le_trans ?_ (hg y)
    exact_mod_cast (by linarith : c - ε' + g (y - x) ≤ c - ε + g (y - x))
  · -- Letting `ε` tend to zero in each defining inequality.
    ext g
    simp only [Set.mem_iInter, mem_convexSubdifferential_iff]
    constructor
    · intro h
      refine ⟨hfin.1, hfin.2, fun y => ?_⟩
      rw [hc, ← EReal.coe_add]
      refine le_of_forall_pos_coe_sub_le fun δ hδ => ?_
      have := (mem_iff_of_eq_coe hc δ g).1 (h δ hδ) y
      calc ((c + g (y - x) - δ : ℝ) : EReal) = ((c - δ + g (y - x) : ℝ) : EReal) := by
            congr 1
            ring
        _ ≤ f y := this
    · rintro ⟨-, -, h⟩ ε hε
      rw [mem_iff_of_eq_coe hc]
      intro y
      refine le_trans ?_ (h y)
      rw [hc, ← EReal.coe_add]
      exact_mod_cast (by linarith : c - ε + g (y - x) ≤ c + g (y - x))

end MathlibExt.Analysis.Convex.EpsilonSubdifferential
