/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MonotoneGame
public import MathlibExt.Analysis.InnerProductSpace.ConvexProjection
public import Mathlib.Analysis.Convex.Cone.InnerDual
public import Mathlib.Topology.MetricSpace.Bounded
import MathlibExt.Analysis.Convex.FirstOrderCondition
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Topology.Order.Compact

/-!
# Extragradient, optimistic gradient, the gap function and the tangent residual

For an operator $F$ on a real Hilbert space $E$, a set $Z \subseteq E$ and a step size $\eta$, with
$\Pi_Z$ the nearest-point projection onto $Z$:

* the extragradient method moves from $z$ to $\Pi_Z(z - \eta F(z_{1/2}))$, where
  $z_{1/2} = \Pi_Z(z - \eta F(z))$;
* optimistic gradient descent-ascent moves a pair $(w, z)$ to $(w', \Pi_Z(w' - \eta F(z)))$, where
  $w' = \Pi_Z(w - \eta F(z))$, evaluating $F$ once per step;
* the gap function of $z$ is $\sup_{z' \in Z} \langle F(z), z - z' \rangle$;
* the normal cone of $Z$ at $z$ is the set of $c$ with $\langle c, z' - z \rangle \le 0$ for all
  $z' \in Z$, and the tangent residual of $z$ is $\inf_c \lVert F(z) + c \rVert$ over it.

## Main definitions

* `extragradientStep`, `optimisticStep`: one step of each method.
* `gap`, `normalCone`, `tangentResidual`.

## Main results

* `extragradientStep_apply_and_optimisticStep_apply`: on a product of sets in `PiLp 2`, each
  block of either step uses only that block and that block of the operator: in a game, each player
  updates its own action with its own gradient.
* `gap_nonneg_and_gap_eq_zero_iff`: for compact $Z$ and $z \in Z$, the gap is nonnegative and is
  zero exactly when $z$ solves the variational inequality.
* `exists_eq_gap_and_exists_eq_tangentResidual`: the supremum and the infimum are attained.
* `sum_sub_sInf_le_gap`: in a continuous game, the players' unilateral improvements at a joint
  action sum to at most its gap for the game's gradient operator.
* `gap_le_diam_mul_tangentResidual`: for compact $Z$ and $z \in Z$, the gap is at most the
  diameter of $Z$ times the tangent residual.

## Implementation notes

* The projection is main's `convexProjection`, which is the nearest point for a nonempty complete
  convex set. The normal cone is Mathlib's inner dual cone `ProperCone.innerDual` of the
  differences $z - z'$, $z' \in Z$, a closed convex cone. The normal cone of `WantedExt`'s
  continuous-time mirror descent is not reused: it is a set of vectors of a Euclidean space
  `EuclideanSpace ℝ (Fin N)`, and is empty at points outside $Z$.
* The gap is the real supremum `sSup` of the values $\langle F(z), z - z' \rangle$, which is $0$
  when $Z$ is empty or the values are unbounded above, and the tangent residual the real infimum
  `sInf` of the norms over the normal cone, which contains $0$: for compact nonempty $Z$, and in a
  complete space, they are a maximum and a minimum.
* Optimistic gradient descent-ascent follows the page's indexing: from $(w_t, z_t)$ it computes
  $w_{t+1} = \Pi_Z(w_t - \eta F(z_t))$ and then $z_{t+1} = \Pi_Z(w_{t+1} - \eta F(z_t))$. The
  source's updates (6)–(7) are the same method with the names of the two sequences exchanged and
  the secondary sequence indexed one step later: the source's pair $(w_k, z_k)$ is the pair
  $(z_k, w_{k+1})$ here.

## References

* Y. Cai, A. Oikonomou and W. Zheng, *Tight last-iterate convergence of the extragradient and the
  optimistic gradient descent-ascent algorithm for constrained monotone variational inequalities*,
  arXiv:2204.09228v3 (the version read): Section 2, Definition 1 (the gap function, p. 7), the
  updates (4)–(5) of the extragradient method (p. 7) and (6)–(7) of optimistic gradient
  descent-ascent (p. 8); Section 3, Definitions 2 and 3 (the normal cone and the tangent residual,
  p. 9) and Lemma 2 (p. 11); Appendix A, the monotone games and Lemma 7 (p. 27).
* G. M. Korpelevich, *The extragradient method for finding saddle points and other problems*,
  Ekonomika i Matematicheskie Metody 12 (1976) (not read).
* L. D. Popov, *A modification of the Arrow–Hurwicz method for search of saddle points*,
  Mathematical Notes of the Academy of Sciences of the USSR 28(5) (1980) (not read).
-/

@[expose] public section

open Set
open scoped InnerProductSpace

namespace MathlibExt.GameTheory.MonotoneGame

open MathlibExt.Analysis.InnerProductSpace.ConvexProjection (convexProjection convexProjection_mem
  convexProjection_variational convexProjection_eq_of_isNearestPoint)

section Operator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### The two methods -/

-- The half step `Π_Z(z - η F z)` of the extragradient method.
@[nolint docBlame]
noncomputable def extragradientHalfStep (F : E → E) (Z : Set E) (η : ℝ) (z : E) : E :=
  convexProjection Z (z - η • F z)

/-- **Extragradient step.** For an operator $F$ on a real inner product space $E$, a set
$Z \subseteq E$, a step size $\eta$ and a point $z$, with $\Pi_Z$ the nearest-point projection
onto $Z$ (the nearest point of $Z$ when $Z$ is nonempty, complete and convex), the point
$\Pi_Z(z - \eta F(z_{1/2}))$, where $z_{1/2} = \Pi_Z(z - \eta F(z))$. Iterating it from a
starting point is the extragradient method.

Source: introduced here, for the extragradient method of Y. Cai, A. Oikonomou and W. Zheng,
arXiv:2204.09228v3 (the version read): Section 2, the updates (4)–(5) (p. 7), which are stated
there for a closed convex set $Z \subseteq \mathbb{R}^n$; the method is G. M. Korpelevich's (1976,
not read). -/
noncomputable def extragradientStep (F : E → E) (Z : Set E) (η : ℝ) (z : E) : E :=
  convexProjection Z (z - η • F (extragradientHalfStep F Z η z))

/-- **Optimistic gradient descent-ascent step.** For an operator $F$ on a real inner product space
$E$, a set $Z \subseteq E$, a step size $\eta$ and a pair $(w, z)$ of points, with $\Pi_Z$ the
nearest-point projection onto $Z$ (the nearest point of $Z$ when $Z$ is nonempty, complete and
convex), the pair $(w', \Pi_Z(w' - \eta F(z)))$, where $w' = \Pi_Z(w - \eta F(z))$; it evaluates
$F$ only at $z$. Iterating it from a starting pair $(w_0, z_0)$ gives the pairs $(w_t, z_t)$ of
optimistic gradient descent-ascent.

Source: introduced here, for optimistic gradient descent-ascent of Y. Cai, A. Oikonomou and
W. Zheng, arXiv:2204.09228v3 (the version read): Section 2, the updates (6)–(7) (p. 8), which are
stated there for a closed convex set $Z \subseteq \mathbb{R}^n$, with the names of the two sequences
exchanged and the secondary sequence indexed one step later: the source's pair $(w_k, z_k)$ is the
pair $(z_k, w_{k+1})$ here; the method is L. D. Popov's (1980, not read). -/
noncomputable def optimisticStep (F : E → E) (Z : Set E) (η : ℝ) (p : E × E) : E × E :=
  (convexProjection Z (p.1 - η • F p.2),
    convexProjection Z (convexProjection Z (p.1 - η • F p.2) - η • F p.2))

/-! ### The gap function and the tangent residual -/

/-- **Gap function of a variational inequality.** For an operator $F$ on a real inner product
space $E$, a set $Z \subseteq E$ and a point $z$, the supremum of $\langle F(z), z - z' \rangle$
over $z' \in Z$, taken to be $0$ when $Z$ is empty or these values are unbounded above; it is a
maximum when $Z$ is compact and nonempty.

Source: introduced here, for the gap function of Y. Cai, A. Oikonomou and W. Zheng,
arXiv:2204.09228v3 (the version read): Section 2, Definition 1 (p. 7), which is stated there as
the maximum over $z' \in Z \cap B(z, D)$ for a closed convex set $Z \subseteq \mathbb{R}^n$ and a
radius $D > 0$. -/
noncomputable def gap (F : E → E) (Z : Set E) (z : E) : ℝ :=
  sSup ((fun z' => ⟪F z, z - z'⟫_ℝ) '' Z)

variable [CompleteSpace E]

/-- **Normal cone of a set.** For a set $Z$ in a real Hilbert space $E$ and a point $z$, the closed
convex cone $N_Z(z)$ of the vectors $c$ with $\langle c, z' - z \rangle \le 0$ for every
$z' \in Z$.

Source: introduced here, for the normal cone of Y. Cai, A. Oikonomou and W. Zheng,
arXiv:2204.09228v3 (the version read): Section 3, Definition 2 (p. 9), which is stated there for a
closed convex set $Z \subseteq \mathbb{R}^n$ and $z \in Z$. -/
noncomputable def normalCone (Z : Set E) (z : E) : ProperCone ℝ E :=
  ProperCone.innerDual ((fun z' => z - z') '' Z)

/-- **Tangent residual of an operator.** For an operator $F$ on a real Hilbert space $E$, a set
$Z \subseteq E$ and a point $z$, the infimum of $\lVert F(z) + c \rVert$ over the vectors $c$ of
the normal cone $N_Z(z)$, those with $\langle c, z' - z \rangle \le 0$ for every $z' \in Z$ (a
minimum).

Source: introduced here, for the tangent residual of Y. Cai, A. Oikonomou and W. Zheng,
arXiv:2204.09228v3 (the version read): Section 3, Definition 3 (p. 9), in the form
$\min_{a \in N_Z(z)} \lVert F(z) + a \rVert$ of Appendix A, Lemma 7 (p. 27), which are stated there
for a closed convex set $Z \subseteq \mathbb{R}^n$ and $z \in Z$. -/
noncomputable def tangentResidual (F : E → E) (Z : Set E) (z : E) : ℝ :=
  sInf ((fun c => ‖F z + c‖) '' (normalCone Z z : Set E))

-- Membership in the normal cone.
theorem mem_normalCone {Z : Set E} {z c : E} :
    c ∈ normalCone Z z ↔ ∀ z' ∈ Z, ⟪c, z' - z⟫_ℝ ≤ 0 := by
  have key : ∀ z', ⟪z - z', c⟫_ℝ = -⟪c, z' - z⟫_ℝ := fun z' => by
    rw [real_inner_comm, ← inner_neg_right, neg_sub]
  rw [normalCone, ProperCone.mem_innerDual]
  constructor
  · intro h z' hz'
    have := h (mem_image_of_mem (fun z' => z - z') hz')
    rw [key] at this
    linarith
  · rintro h _ ⟨z', hz', rfl⟩
    change 0 ≤ ⟪z - z', c⟫_ℝ
    rw [key]
    linarith [h z' hz']

end Operator

/-! ### The claims on the gap function and the tangent residual -/

section Claims

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

-- On a compact set the values defining the gap are bounded above.
private theorem bddAbove_gap {F : E → E} {Z : Set E} (hZ : IsCompact Z) (z : E) :
    BddAbove ((fun z' => ⟪F z, z - z'⟫_ℝ) '' Z) :=
  hZ.bddAbove_image (continuous_const.inner (continuous_const.sub continuous_id)).continuousOn

/-- **The gap function is nonnegative and vanishes exactly at solutions.** Let $F$ be an operator
on a real inner product space $E$, let $Z \subseteq E$ be compact and let $z \in Z$, and let
$\mathrm{Gap}(z)$ be the supremum of $\langle F(z), z - z' \rangle$ over $z' \in Z$. Then
$\mathrm{Gap}(z) \ge 0$, and $\mathrm{Gap}(z) = 0$ if and only if $z$ solves the variational
inequality: $\langle F(z), z' - z \rangle \ge 0$ for every $z' \in Z$.

Source: derived here, for the gap function of Y. Cai, A. Oikonomou and W. Zheng,
arXiv:2204.09228v3 (the version read): Section 2, Definition 1 (p. 7) and the variational
inequality (3), which are stated there for a closed convex set $Z \subseteq \mathbb{R}^n$, with the
maximum over $Z \cap B(z, D)$. -/
theorem gap_nonneg_and_gap_eq_zero_iff {F : E → E} {Z : Set E} (hZ : IsCompact Z) {z : E}
    (hz : z ∈ Z) :
    0 ≤ gap F Z z ∧ (gap F Z z = 0 ↔ ∀ z' ∈ Z, 0 ≤ ⟪F z, z' - z⟫_ℝ) := by
  have hbdd := bddAbove_gap (F := F) hZ z
  have h0 : 0 ≤ gap F Z z := by
    have := le_csSup hbdd (mem_image_of_mem (fun z' => ⟪F z, z - z'⟫_ℝ) hz)
    simpa [gap] using this
  refine ⟨h0, ⟨fun h z' hz' => ?_, fun h => ?_⟩⟩
  · have := le_csSup hbdd (mem_image_of_mem (fun z' => ⟪F z, z - z'⟫_ℝ) hz')
    rw [← gap, h] at this
    rw [← neg_sub, inner_neg_right]
    linarith
  · refine le_antisymm (csSup_le (Set.Nonempty.image _ ⟨z, hz⟩) ?_) h0
    rintro _ ⟨z', hz', rfl⟩
    have := h z' hz'
    rw [← neg_sub, inner_neg_right] at this
    linarith

/-- **The gap function and the tangent residual are attained.** Let $F$ be an operator on a real
Hilbert space $E$, let $Z \subseteq E$ and let $z$ be a point. If $Z$ is compact and nonempty,
some $z' \in Z$ has $\langle F(z), z - z' \rangle = \mathrm{Gap}(z)$, the supremum of these values
over $Z$. Some vector $c$ of the normal cone $N_Z(z)$, the vectors with
$\langle c, z' - z \rangle \le 0$ for every $z' \in Z$, has $\lVert F(z) + c \rVert = r^{\tan}(z)$,
the infimum of these norms over $N_Z(z)$.

Source: derived here, for the gap function and the tangent residual of Y. Cai, A. Oikonomou and
W. Zheng, arXiv:2204.09228v3 (the version read): Section 2, Definition 1 (p. 7), and Appendix A,
Lemma 7 (p. 27), which define them as a maximum and a minimum, for a closed convex set
$Z \subseteq \mathbb{R}^n$. -/
theorem exists_eq_gap_and_exists_eq_tangentResidual [CompleteSpace E] (F : E → E) {Z : Set E}
    (z : E) :
    (IsCompact Z → Z.Nonempty → ∃ z' ∈ Z, gap F Z z = ⟪F z, z - z'⟫_ℝ) ∧
      ∃ c ∈ normalCone Z z, tangentResidual F Z z = ‖F z + c‖ := by
  refine ⟨fun hZ hne => ?_, ?_⟩
  · obtain ⟨z', hz', hmax⟩ := hZ.exists_isMaxOn hne (f := fun z' => ⟪F z, z - z'⟫_ℝ)
      (continuous_const.inner (continuous_const.sub continuous_id)).continuousOn
    refine ⟨z', hz', IsGreatest.csSup_eq ⟨mem_image_of_mem _ hz', ?_⟩⟩
    rintro _ ⟨y, hy, rfl⟩
    exact hmax hy
  · have hne : (normalCone Z z : Set E).Nonempty := ⟨0, (normalCone Z z).zero_mem⟩
    have hcl : IsComplete (normalCone Z z : Set E) := (normalCone Z z).isClosed.isComplete
    have hcv : Convex ℝ (normalCone Z z : Set E) := (normalCone Z z).convex
    obtain ⟨c, hc, hmin⟩ := exists_norm_eq_iInf_of_complete_convex hne hcl hcv (-F z)
    refine ⟨c, hc, ?_⟩
    have hnorm : ∀ w : E, ‖-F z - w‖ = ‖F z + w‖ := fun w => by
      rw [← norm_neg, neg_sub, sub_neg_eq_add, add_comm]
    rw [tangentResidual, sInf_image']
    simp only [← hnorm] at hmin ⊢
    exact hmin.symm

/-- **The gap function is at most the diameter times the tangent residual.** Let $F$ be an
operator on a real Hilbert space $E$, let $Z \subseteq E$ be compact with diameter $D$, and let
$z \in Z$. With $\mathrm{Gap}(z)$ the supremum of $\langle F(z), z - z' \rangle$ over $z' \in Z$,
and $r^{\tan}(z)$ the infimum of $\lVert F(z) + c \rVert$ over the vectors $c$ with
$\langle c, z' - z \rangle \le 0$ for every $z' \in Z$, $\mathrm{Gap}(z) \le D \cdot r^{\tan}(z)$.

Source: derived here, for Lemma 2 (p. 11) of Y. Cai, A. Oikonomou and W. Zheng,
arXiv:2204.09228v3 (the version read), Section 3, which is stated there for a closed convex set
$Z \subseteq \mathbb{R}^n$, with the gap over $Z \cap B(z, D)$ for a radius $D > 0$. -/
theorem gap_le_diam_mul_tangentResidual [CompleteSpace E] {F : E → E} {Z : Set E}
    (hZ : IsCompact Z) {z : E} (hz : z ∈ Z) :
    gap F Z z ≤ Metric.diam Z * tangentResidual F Z z := by
  have hD : 0 ≤ Metric.diam Z := Metric.diam_nonneg
  -- For each normal vector `c`, the gap is at most `D ‖F z + c‖`.
  have hbound : ∀ c ∈ normalCone Z z, gap F Z z ≤ Metric.diam Z * ‖F z + c‖ := by
    intro c hc
    refine csSup_le (Set.Nonempty.image _ ⟨z, hz⟩) ?_
    rintro _ ⟨z', hz', rfl⟩
    have hcz := mem_normalCone.1 hc z' hz'
    have hsplit : ⟪F z, z - z'⟫_ℝ = ⟪F z + c, z - z'⟫_ℝ + ⟪c, z' - z⟫_ℝ := by
      have : ⟪c, z - z'⟫_ℝ = -⟪c, z' - z⟫_ℝ := by rw [← inner_neg_right, neg_sub]
      rw [inner_add_left]
      linarith
    have hle := real_inner_le_norm (F z + c) (z - z')
    have hdist : ‖z - z'‖ ≤ Metric.diam Z := by
      rw [← dist_eq_norm]
      exact Metric.dist_le_diam_of_mem hZ.isBounded hz hz'
    have := mul_le_mul_of_nonneg_left hdist (norm_nonneg (F z + c))
    nlinarith
  have hne : ((fun c => ‖F z + c‖) '' (normalCone Z z : Set E)).Nonempty :=
    ⟨_, mem_image_of_mem _ (normalCone Z z).zero_mem⟩
  rcases hD.lt_or_eq with hD | hD
  · have : gap F Z z / Metric.diam Z ≤ tangentResidual F Z z := by
      refine le_csInf hne ?_
      rintro _ ⟨c, hc, rfl⟩
      rw [div_le_iff₀ hD, mul_comm]
      exact hbound c hc
    rwa [div_le_iff₀ hD, mul_comm] at this
  · have := hbound 0 (normalCone Z z).zero_mem
    rw [← hD] at this ⊢
    simpa using this

end Claims

/-! ### Games -/

section Game

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {E : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)] [∀ i, CompleteSpace (E i)]

omit [DecidableEq ι] in
-- The projection onto a product of sets in `PiLp 2` acts block by block.
private theorem convexProjection_pi_apply {X : ∀ i, Set (E i)} (hne : ∀ i, (X i).Nonempty)
    (hc : ∀ i, IsComplete (X i)) (hv : ∀ i, Convex ℝ (X i)) (x : PiLp 2 E) (i : ι) :
    convexProjection {z : PiLp 2 E | ∀ i, z i ∈ X i} x i = convexProjection (X i) (x i) := by
  set p : PiLp 2 E := WithLp.toLp 2 fun i => convexProjection (X i) (x i) with hp
  have hpK : p ∈ {z : PiLp 2 E | ∀ i, z i ∈ X i} := fun i => by
    simpa [hp] using convexProjection_mem (hne i) (hc i) (hv i) (x i)
  have hvar : ∀ w ∈ {z : PiLp 2 E | ∀ i, z i ∈ X i}, ⟪x - p, w - p⟫_ℝ ≤ 0 := by
    intro w hw
    rw [PiLp.inner_apply]
    refine Finset.sum_nonpos fun j _ => ?_
    simpa [hp] using convexProjection_variational (hne j) (hc j) (hv j) (x j) (w j) (hw j)
  -- The product set is nonempty, complete and convex, and `p` is its nearest point to `x`.
  have hKne : ({z : PiLp 2 E | ∀ i, z i ∈ X i}).Nonempty := ⟨p, hpK⟩
  have hKv : Convex ℝ {z : PiLp 2 E | ∀ i, z i ∈ X i} := by
    intro a ha b hb s t hs ht hst j
    simpa using (hv j) (ha j) (hb j) hs ht hst
  have hKc : IsComplete {z : PiLp 2 E | ∀ i, z i ∈ X i} := by
    have hcl : IsClosed {z : PiLp 2 E | ∀ i, z i ∈ X i} := by
      have : {z : PiLp 2 E | ∀ i, z i ∈ X i} = ⋂ j, (fun z : PiLp 2 E => z j) ⁻¹' X j := by
        ext z
        simp
      rw [this]
      exact isClosed_iInter fun j => ((hc j).isClosed).preimage
        ((continuous_apply j).comp (PiLp.continuous_ofLp 2 E))
    exact hcl.isComplete
  have hnear := (norm_eq_iInf_iff_real_inner_le_zero hKv hpK).2 hvar
  rw [convexProjection_eq_of_isNearestPoint hKne hKc hKv hpK hnear]

omit [DecidableEq ι] in
/-- **Extragradient and optimistic steps on a product of sets are uncoupled.** Let finitely many
real Hilbert spaces $E_i$ carry nonempty complete convex sets $X_i$, and let $F$ be an operator on
their product with the sum of the inner products, the set $Z$ of points $z$ with $z_i \in X_i$ for
every $i$, a step size $\eta$, a point $z$ and a pair $(w, y)$. With $\Pi$ the nearest-point
projection onto a set, the block $i$ of each update projects block $i$ alone onto $X_i$, using the
block $i$ of $F$ only:

1. the extragradient half step $z_{1/2} = \Pi_Z(z - \eta F(z))$ has
   $(z_{1/2})_i = \Pi_{X_i}(z_i - \eta F(z)_i)$, and the extragradient step
   $\Pi_Z(z - \eta F(z_{1/2}))$ has block $i$ equal to $\Pi_{X_i}(z_i - \eta F(z_{1/2})_i)$;
2. the optimistic step, the pair $(w', \Pi_Z(w' - \eta F(y)))$ with $w' = \Pi_Z(w - \eta F(y))$,
   has $w'_i = \Pi_{X_i}(w_i - \eta F(y)_i)$ and second component with block $i$ equal to
   $\Pi_{X_i}(w'_i - \eta F(y)_i)$.

In a game, with $F$ the players' own-action cost gradients, this says that player $i$ updates its
own action using only its own gradient: both methods are uncoupled learning dynamics.

Source: derived here, for the extragradient method and optimistic gradient descent-ascent of
Y. Cai, A. Oikonomou and W. Zheng, arXiv:2204.09228v3 (the version read): Section 2, the updates
(4)–(7) (pp. 7–8), which are stated there for a closed convex set $Z \subseteq \mathbb{R}^n$. -/
theorem extragradientStep_apply_and_optimisticStep_apply {X : ∀ i, Set (E i)}
    (hne : ∀ i, (X i).Nonempty) (hc : ∀ i, IsComplete (X i)) (hv : ∀ i, Convex ℝ (X i))
    (F : PiLp 2 E → PiLp 2 E) (η : ℝ) (z : PiLp 2 E) (p : PiLp 2 E × PiLp 2 E) (i : ι) :
    (extragradientHalfStep F {z | ∀ i, z i ∈ X i} η z i =
        convexProjection (X i) (z i - η • F z i) ∧
      extragradientStep F {z | ∀ i, z i ∈ X i} η z i =
        convexProjection (X i)
          (z i - η • F (extragradientHalfStep F {z | ∀ i, z i ∈ X i} η z) i)) ∧
    ((optimisticStep F {z | ∀ i, z i ∈ X i} η p).1 i =
        convexProjection (X i) (p.1 i - η • F p.2 i) ∧
      (optimisticStep F {z | ∀ i, z i ∈ X i} η p).2 i =
        convexProjection (X i)
          ((optimisticStep F {z | ∀ i, z i ∈ X i} η p).1 i - η • F p.2 i)) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [extragradientHalfStep, convexProjection_pi_apply hne hc hv]
    simp
  · rw [extragradientStep, convexProjection_pi_apply hne hc hv]
    simp
  · simp only [optimisticStep]
    rw [convexProjection_pi_apply hne hc hv]
    simp
  · simp only [optimisticStep]
    rw [convexProjection_pi_apply hne hc hv]
    simp

/-- **Players' unilateral improvements are at most the gap.** Consider a continuous game: finitely
many players $i$ with nonempty compact convex action sets $X_i$ in real Hilbert spaces $E_i$, and
continuously differentiable costs $f_i$ on the product of the $E_j$, each convex on $X_i$ in the
player's own action. Let $F(x) = (\nabla_{x_i} f_i(x))_i$ be its gradient operator on the product
with the sum of the inner products, and let $Z$ be the set of joint actions. For every joint action
$z$,
$$
\sum_i \Bigl( f_i(z) - \min_{x_i' \in X_i} f_i(x_i', z_{-i}) \Bigr) \le \mathrm{Gap}(z),
$$
where $(x_i', z_{-i})$ replaces player $i$'s action by $x_i'$ and $\mathrm{Gap}(z)$ is the supremum
of $\langle F(z), z - z' \rangle$ over $z' \in Z$.

Source: derived here, for the gap function of Y. Cai, A. Oikonomou and W. Zheng,
arXiv:2204.09228v3 (the version read): Section 2, Definition 1 (p. 7), and Appendix A, the
monotone games (p. 27), which are stated there for players with closed convex action sets in
$\mathbb{R}^{n_i}$. -/
theorem sum_sub_sInf_le_gap {X : ∀ i, Set (E i)} {f : ι → (∀ i, E i) → ℝ}
    (hG : IsContinuousGame X f) {z : ∀ i, E i} (hz : z ∈ univ.pi X) :
    ∑ i, (f i z - sInf ((fun a => f i (Function.update z i a)) '' X i)) ≤
      gap (fun y : PiLp 2 E => gradientOperator f (WithLp.ofLp y))
        {y : PiLp 2 E | WithLp.ofLp y ∈ univ.pi X} (WithLp.toLp 2 z) := by
  -- Each player's cost, as a function of its own action, is continuous and differentiable.
  have hsec : ∀ i, Continuous fun a => f i (Function.update z i a) := fun i =>
    (hG.contDiff i).continuous.comp (continuous_const.update i continuous_id)
  have hderiv : ∀ i, HasFDerivAt (fun a => f i (Function.update z i a))
      (fderiv ℝ (fun a => f i (Function.update z i a)) (z i)) (z i) := fun i =>
    (((hG.contDiff i).differentiable one_ne_zero (Function.update z i (z i))).comp (z i)
      (hasFDerivAt_update z (z i)).differentiableAt).hasFDerivAt
  -- A minimizer of each player's cost over its action set.
  have hmin : ∀ i, ∃ a ∈ X i, IsMinOn (fun a => f i (Function.update z i a)) (X i) a := fun i =>
    (hG.isCompact i).exists_isMinOn (hG.nonempty i) (hsec i).continuousOn
  choose a ha hamin using hmin
  have hsInf : ∀ i, sInf ((fun b => f i (Function.update z i b)) '' X i) =
      f i (Function.update z i (a i)) := fun i =>
    IsLeast.csInf_eq ⟨mem_image_of_mem _ (ha i), by
      rintro _ ⟨b, hb, rfl⟩
      exact hamin i hb⟩
  -- The joint action `a` lies in `Z`, and the gap bounds the inner product at `a`.
  set Z : Set (PiLp 2 E) := {y : PiLp 2 E | WithLp.ofLp y ∈ univ.pi X}
  have hZc : IsCompact Z := by
    have : Z = WithLp.toLp 2 '' univ.pi X := by
      ext y
      simp only [Z, mem_ofPred_eq, mem_image]
      exact ⟨fun h => ⟨WithLp.ofLp y, h, by simp⟩, by rintro ⟨x, hx, rfl⟩; simpa using hx⟩
    rw [this]
    exact (isCompact_univ_pi hG.isCompact).image (PiLp.continuous_toLp 2 E)
  have haZ : WithLp.toLp 2 a ∈ Z := by
    simp only [Z, mem_ofPred_eq]
    exact fun i _ => ha i
  have hgap := le_csSup (bddAbove_gap (F := fun y : PiLp 2 E => gradientOperator f (WithLp.ofLp y))
    hZc (WithLp.toLp 2 z)) (mem_image_of_mem _ haZ)
  refine le_trans ?_ hgap
  simp only
  rw [PiLp.inner_apply]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [hsInf i]
  -- First-order inequality of the convex own-action cost at `z i`.
  have h1 := MathlibExt.Analysis.Convex.FirstOrderCondition.add_fderiv_le_of_convexOn
    (hG.convexOn i z hz) (hz i (mem_univ i)) (ha i) (hderiv i)
  simp only [Function.update_eq_self] at h1
  have hlin : fderiv ℝ (fun b => f i (Function.update z i b)) (z i) (a i - z i) =
      -⟪gradientOperator f z i, z i - a i⟫_ℝ := by
    simp only [gradientOperator, PiLp.toLp_apply]
    rw [inner_gradient_left, ← map_neg, neg_sub]
  simp only [PiLp.sub_apply]
  linarith

end Game

end MathlibExt.GameTheory.MonotoneGame
