/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.ODE.PlanarLimitCycles
public import MathlibExt.Dynamics.PolynomialNetworks.Deficiency
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Set.Card
import MathlibExt.Algebra.MvPolynomial.PDerivAeval
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-!
# Planar mass-action systems and algebraic limit cycles

A reaction network on the two species `X` and `Y` (indexed by `0` and `1`), with rate constants
`k`, gives the planar polynomial vector field of its mass-action equations,
`ReactionNetwork.planarField`. This module defines:

* `ReactionNetwork.IsNondegenerate`: no two reactions with the same source and product, no
  reaction whose product is its source, and every species occurring in some reaction;
* `ReactionNetwork.IsReversible` and `ReactionNetwork.order` (the largest source size);
* `PlanarMassAction.polynomialField f g`: the vector field of the planar system `ẋ = f`,
  `ẏ = g` with polynomial right-hand sides;
* `PlanarMassAction.IsMassActionRealisable f g`: that system is the mass-action system of a
  nondegenerate network with positive rate constants;
* `PlanarMassAction.HasNoNegativeCrossEffects f g`: every monomial with a negative coefficient
  in `f` contains `x`, and every monomial with a negative coefficient in `g` contains `y`;
* `PlanarMassAction.ovalSystem h ε`: the system `ẋ = -xyh ∂ₓh - εxy ∂ᵧh`,
  `ẏ = -xyh ∂ᵧh + εxy ∂ₓh` built from a polynomial `h`;
* `PlanarMassAction.reversibleAlgebraicLimitCycleNumber n`: the supremum, over the reversible
  networks of order at most `n` and over positive rate constants, of the number of algebraic limit
  cycles of the mass-action system;
* `PlanarMassAction.weaklyReversibleAlgebraicLimitCycleNumber n`: the source's variant, the
  supremum over the nondegenerate weakly reversible networks whose reactions have at most `n`
  molecules on each side, counting the limit cycles that are algebraic in the sense of Craciun and
  Erban.

## Main results

* `isMassActionRealisable_iff`: a planar polynomial system is mass-action realisable exactly when
  it has no negative cross-effects;
* `isMassActionRealisable_X_mul`: every system `ẋ = x P`, `ẏ = y Q` is mass-action realisable;
* `isMassActionRealisable_ovalSystem`, `totalDegree_ovalSystem` and `pderiv_mul_ovalSystem_add`:
  for every `ε` the oval system is mass-action realisable, its degree is `2 deg h + 1` when `h` is
  not constant, and `-xy |∇h|²` is a cofactor of `h` for it;
* `le_reversibleAlgebraicLimitCycleNumber`: a reversible network of order at most `n` with
  positive rate constants whose mass-action system has `K` algebraic limit cycles gives
  `K ≤ reversibleAlgebraicLimitCycleNumber n`; `le_weaklyReversibleAlgebraicLimitCycleNumber` is
  the corresponding bound for the source's variant, for nondegenerate networks.

## Implementation notes

* `reversibleAlgebraicLimitCycleNumber` follows the ATLAS roadmap page *Algebraic limit cycles in
  planar mass-action systems*: reversible networks of order at most `n`, and the algebraic limit
  cycles of `IsAlgebraicLimitCycle`. `weaklyReversibleAlgebraicLimitCycleNumber` is the source's
  variant (Definitions 2, 3 and 5, pp. 4, 6 and 8): nondegenerate weakly reversible networks with
  at most `n` molecules on each side of every reaction, and the limit cycles of
  `IsComponentAlgebraicLimitCycle`.
* The source counts limit cycles of the systems in its classes `Wₙ` (Definitions 4 and 5, pp. 6
  and 8); here the count of the algebraic limit cycles of one system is the number of distinct
  ranges, an element of `ℕ∞`.

## References

* G. Craciun and R. Erban, *Planar chemical reaction systems with algebraic and non-algebraic
  limit cycles*, arXiv:2406.05057v2 (2025).
-/

public section

open Set MvPolynomial MathlibExt.Analysis.ODE.PlanarLimitCycles

namespace MathlibExt.Biology.Dynamics.ComplexBalanced.ReactionNetwork

variable {S ρ : Type*}

/-- **Nondegenerate reaction networks.** Let a reaction network on a set of species $S$ have
reactions $r$, each turning its source complex $y_r$ into its product complex $y'_r$, where
complexes are vectors $S \to \mathbb{N}$ of stoichiometric coefficients. The network is
nondegenerate if no two reactions have both the same source and the same product, no reaction has
$y'_r = y_r$, and every species has a nonzero coefficient in the source or in the product of some
reaction.

Source: G. Craciun and R. Erban, *Planar chemical reaction systems with algebraic and non-algebraic
limit cycles*, arXiv:2406.05057v2 (2025), §2, p. 2, which assumes these conditions for the reaction
networks on two species that it considers. -/
def IsNondegenerate (N : ReactionNetwork S ρ) : Prop :=
  Function.Injective (fun r => (N.src r, N.prod r)) ∧ (∀ r, N.src r ≠ N.prod r) ∧
    ∀ s, ∃ r, N.src r s ≠ 0 ∨ N.prod r s ≠ 0

/-- **Reversible reaction networks.** Let a reaction network have reactions $r$, each turning its
source complex $y_r$ into its product complex $y'_r$. The network is reversible if the reverse of
every reaction is a reaction: for every reaction $r$ some reaction $r'$ has source $y'_r$ and
product $y_r$.

Source: G. Craciun and R. Erban, *Planar chemical reaction systems with algebraic and non-algebraic
limit cycles*, arXiv:2406.05057v2 (2025), §4 and §4.1, p. 11, where the reversible networks form a
subclass of the weakly reversible ones. -/
def IsReversible (N : ReactionNetwork S ρ) : Prop :=
  ∀ r, ∃ r', N.src r' = N.prod r ∧ N.prod r' = N.src r

/-- **Order of a reaction network.** Let a reaction network have finitely many species $s$ and
finitely many reactions $r$, reaction $r$ having the source complex $y_r$, a vector of
stoichiometric coefficients $y_r(s) \in \mathbb{N}$. Its order is the largest number of molecules
in a source complex, $\max_r \sum_s y_r(s)$, read as $0$ when there is no reaction.

Source: G. Craciun and R. Erban, *Planar chemical reaction systems with algebraic and non-algebraic
limit cycles*, arXiv:2406.05057v2 (2025), §2, (2.2), p. 2, which defines it for networks on two
species. -/
def order [Fintype S] [Fintype ρ] (N : ReactionNetwork S ρ) : ℕ :=
  Finset.univ.sup fun r => ∑ s, N.src r s

/-- **Planar mass-action vector field of a reaction network.** Let a reaction network on the two
species $X$ and $Y$ have finitely many reactions $r$, reaction $r$ turning $\alpha_r X + \beta_r Y$
into $\gamma_r X + \delta_r Y$ with $\alpha_r, \beta_r, \gamma_r, \delta_r \in \mathbb{N}$, and let
$k_r \in \mathbb{R}$ be rate constants. The planar mass-action vector field maps
$(x, y) \in \mathbb{R}^2$ to

$$\left(\sum_r k_r (\gamma_r - \alpha_r)\, x^{\alpha_r} y^{\beta_r}, \quad
\sum_r k_r (\delta_r - \beta_r)\, x^{\alpha_r} y^{\beta_r}\right),$$

the right-hand side of the mass-action equations of the network.

Source: G. Craciun and R. Erban, *Planar chemical reaction systems with algebraic and non-algebraic
limit cycles*, arXiv:2406.05057v2 (2025), §2, (2.3)–(2.4), p. 3. -/
noncomputable def planarField [Fintype ρ] (N : ReactionNetwork (Fin 2) ρ) (k : ρ → ℝ)
    (p : ℝ × ℝ) : ℝ × ℝ :=
  (N.massActionField k ![p.1, p.2] 0, N.massActionField k ![p.1, p.2] 1)

-- Unfolds `ReactionNetwork.IsNondegenerate`.
theorem isNondegenerate_def {N : ReactionNetwork S ρ} :
    N.IsNondegenerate ↔ Function.Injective (fun r => (N.src r, N.prod r)) ∧
      (∀ r, N.src r ≠ N.prod r) ∧ ∀ s, ∃ r, N.src r s ≠ 0 ∨ N.prod r s ≠ 0 := by
  rw [IsNondegenerate]

-- Unfolds `ReactionNetwork.IsReversible`.
theorem isReversible_def {N : ReactionNetwork S ρ} :
    N.IsReversible ↔ ∀ r, ∃ r', N.src r' = N.prod r ∧ N.prod r' = N.src r := by
  rw [IsReversible]

-- Unfolds `ReactionNetwork.order`.
theorem order_def [Fintype S] [Fintype ρ] (N : ReactionNetwork S ρ) :
    N.order = Finset.univ.sup fun r => ∑ s, N.src r s := by
  rw [ReactionNetwork.order]

-- Unfolds `ReactionNetwork.planarField`.
theorem planarField_apply [Fintype ρ] (N : ReactionNetwork (Fin 2) ρ) (k : ρ → ℝ) (p : ℝ × ℝ) :
    N.planarField k p =
      (N.massActionField k ![p.1, p.2] 0, N.massActionField k ![p.1, p.2] 1) := by
  rw [ReactionNetwork.planarField]

end MathlibExt.Biology.Dynamics.ComplexBalanced.ReactionNetwork

namespace MathlibExt.Dynamics.PolynomialNetworks.PlanarMassAction

open MathlibExt.Biology.Dynamics.ComplexBalanced

/-- **Planar polynomial vector fields.** For real polynomials $f$ and $g$ in the two variables
$x, y$, the vector field of the planar system $\dot x = f(x, y)$, $\dot y = g(x, y)$: it maps
$(x, y) \in \mathbb{R}^2$ to $(f(x, y), g(x, y))$.

Source: G. Craciun and R. Erban, *Planar chemical reaction systems with algebraic and non-algebraic
limit cycles*, arXiv:2406.05057v2 (2025), §1, (1.1)–(1.2), p. 1. -/
noncomputable def polynomialField (f g : MvPolynomial (Fin 2) ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (eval ![p.1, p.2] f, eval ![p.1, p.2] g)

/-- **Mass-action realisable planar systems.** Let $f$ and $g$ be real polynomials in the two
variables $x, y$. The planar system $\dot x = f(x, y)$, $\dot y = g(x, y)$ is mass-action
realisable if, for some $m \in \mathbb{N}$, there are a reaction network on the two species $X$
and $Y$ with $m$ reactions, reaction $r$ turning $\alpha_r X + \beta_r Y$ into
$\gamma_r X + \delta_r Y$ with $\alpha_r, \beta_r, \gamma_r, \delta_r \in \mathbb{N}$, and rate
constants $k_r > 0$, such that no two reactions have the same source and the same product, no
reaction has its product equal to its source, each of $X$ and $Y$ has a nonzero coefficient in the
source or the product of some reaction, and for all real $x, y$

$$f(x, y) = \sum_r k_r (\gamma_r - \alpha_r)\, x^{\alpha_r} y^{\beta_r}, \qquad
g(x, y) = \sum_r k_r (\delta_r - \beta_r)\, x^{\alpha_r} y^{\beta_r}.$$

Source: G. Craciun and R. Erban, *Planar chemical reaction systems with algebraic and non-algebraic
limit cycles*, arXiv:2406.05057v2 (2025), §2, (2.1)–(2.4), pp. 2–3. -/
def IsMassActionRealisable (f g : MvPolynomial (Fin 2) ℝ) : Prop :=
  ∃ (m : ℕ) (N : ReactionNetwork (Fin 2) (Fin m)) (k : Fin m → ℝ),
    N.IsNondegenerate ∧ (∀ r, 0 < k r) ∧ N.planarField k = polynomialField f g

/-- **No negative cross-effects.** Let $f$ and $g$ be real polynomials in the two variables
$x, y$. The planar system $\dot x = f(x, y)$, $\dot y = g(x, y)$ has no negative cross-effects if
every monomial $x^i y^j$ whose coefficient in $f$ is negative has $i \ge 1$, and every monomial
$x^i y^j$ whose coefficient in $g$ is negative has $j \ge 1$.

Source: G. Craciun and R. Erban, *Planar chemical reaction systems with algebraic and non-algebraic
limit cycles*, arXiv:2406.05057v2 (2025), Lemma 1, (2.9), p. 3, which writes the condition as the
nonnegativity of the coefficients of the monomials $y^j$ in $f$ and $x^i$ in $g$. -/
def HasNoNegativeCrossEffects (f g : MvPolynomial (Fin 2) ℝ) : Prop :=
  (∀ d, f.coeff d < 0 → d 0 ≠ 0) ∧ ∀ d, g.coeff d < 0 → d 1 ≠ 0

-- Unfolds `polynomialField`.
theorem polynomialField_apply (f g : MvPolynomial (Fin 2) ℝ) (p : ℝ × ℝ) :
    polynomialField f g p = (eval ![p.1, p.2] f, eval ![p.1, p.2] g) := by
  rw [polynomialField]

-- Unfolds `IsMassActionRealisable`.
theorem isMassActionRealisable_def {f g : MvPolynomial (Fin 2) ℝ} :
    IsMassActionRealisable f g ↔
      ∃ (m : ℕ) (N : ReactionNetwork (Fin 2) (Fin m)) (k : Fin m → ℝ),
        N.IsNondegenerate ∧ (∀ r, 0 < k r) ∧ N.planarField k = polynomialField f g := by
  rw [IsMassActionRealisable]

-- Unfolds `HasNoNegativeCrossEffects`.
theorem hasNoNegativeCrossEffects_def {f g : MvPolynomial (Fin 2) ℝ} :
    HasNoNegativeCrossEffects f g ↔
      (∀ d, f.coeff d < 0 → d 0 ≠ 0) ∧ ∀ d, g.coeff d < 0 → d 1 ≠ 0 := by
  rw [HasNoNegativeCrossEffects]

section Realisation

/-! ### Mass-action systems have no negative cross-effects -/

/-- The polynomial whose values are the coordinate `s` of the mass-action field. -/
private noncomputable def coordPoly {ρ : Type*} [Fintype ρ] (N : ReactionNetwork (Fin 2) ρ)
    (k : ρ → ℝ) (s : Fin 2) : MvPolynomial (Fin 2) ℝ :=
  ∑ r, monomial (Finsupp.equivFunOnFinite.symm (N.src r)) (k r * ((N.prod r s : ℝ) - N.src r s))

private theorem eval_coordPoly {ρ : Type*} [Fintype ρ] (N : ReactionNetwork (Fin 2) ρ)
    (k : ρ → ℝ) (s : Fin 2) (x : Fin 2 → ℝ) :
    eval x (coordPoly N k s) = N.massActionField k x s := by
  simp only [coordPoly, map_sum, eval_monomial, ReactionNetwork.massActionField]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finsupp.prod_fintype _ _ fun i => pow_zero (x i)]
  simp only [Finsupp.coe_equivFunOnFinite_symm]
  ring

private theorem coeff_coordPoly_nonneg {ρ : Type*} [Fintype ρ] (N : ReactionNetwork (Fin 2) ρ)
    {k : ρ → ℝ} (hk : ∀ r, 0 ≤ k r) (s : Fin 2) {d : Fin 2 →₀ ℕ} (hd : d s = 0) :
    0 ≤ (coordPoly N k s).coeff d := by
  classical
  simp only [coordPoly, coeff_sum, coeff_monomial]
  refine Finset.sum_nonneg fun r _ => ?_
  split_ifs with h
  · have hsrc : N.src r s = 0 := by
      rw [h] at hd
      simpa only [Finsupp.coe_equivFunOnFinite_symm] using hd
    rw [hsrc, Nat.cast_zero, sub_zero]
    exact mul_nonneg (hk r) (Nat.cast_nonneg _)
  · exact le_rfl

private theorem hasNoNegativeCrossEffects_of_isMassActionRealisable
    {f g : MvPolynomial (Fin 2) ℝ} (hfg : IsMassActionRealisable f g) :
    HasNoNegativeCrossEffects f g := by
  obtain ⟨m, N, k, -, hk, hF⟩ := hfg
  have hx : ∀ x : Fin 2 → ℝ, ![x 0, x 1] = x := fun x => by
    ext i; fin_cases i <;> rfl
  have hf : f = coordPoly N k 0 := MvPolynomial.funext fun x => by
    have h := congrArg Prod.fst (congrFun hF (x 0, x 1))
    simp only [ReactionNetwork.planarField, polynomialField, hx] at h
    rw [eval_coordPoly, h]
  have hg : g = coordPoly N k 1 := MvPolynomial.funext fun x => by
    have h := congrArg Prod.snd (congrFun hF (x 0, x 1))
    simp only [ReactionNetwork.planarField, polynomialField, hx] at h
    rw [eval_coordPoly, h]
  refine ⟨fun d hd h0 => ?_, fun d hd h1 => ?_⟩
  · rw [hf] at hd
    exact (coeff_coordPoly_nonneg N (fun r => (hk r).le) 0 h0).not_gt hd
  · rw [hg] at hd
    exact (coeff_coordPoly_nonneg N (fun r => (hk r).le) 1 h1).not_gt hd

/-! ### Systems without negative cross-effects are mass-action systems -/

-- As in the source's proof of its Lemma 1: one reaction `iX + jY → (i ± 1)X + jY` with rate `|a|`
-- for each monomial `a xⁱ yʲ` of `f`, the sign being that of `a`, and likewise for `g`. The two
-- reactions `2X + 2Y → 4X + 4Y` and `2X + 2Y → ∅` with rate `1` cancel each other and make both
-- species occur even when `f` or `g` vanishes.

/-- Reactions of the realisation: one for each monomial of `f`, one for each monomial of `g`,
and two that cancel each other. -/
private abbrev RealisationIndex (f g : MvPolynomial (Fin 2) ℝ) : Type :=
  ({d // d ∈ f.support} ⊕ {d // d ∈ g.support}) ⊕ Fin 2

/-- The new exponent of the changed species: one less for a negative coefficient, one more
otherwise. -/
private noncomputable def step (c : ℝ) (a : ℕ) : ℕ :=
  if c < 0 then a - 1 else a + 1

private theorem step_ne {c : ℝ} {a : ℕ} (hc : c < 0 → a ≠ 0) : step c a ≠ a := by
  unfold step
  split_ifs with h
  · have := hc h
    omega
  · omega

private theorem abs_mul_step_sub {c : ℝ} {a : ℕ} (hc : c < 0 → a ≠ 0) :
    |c| * ((step c a : ℝ) - a) = c := by
  unfold step
  split_ifs with h
  · rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr (hc h)), abs_of_neg h]
    push_cast
    ring
  · rw [abs_of_nonneg (not_lt.mp h)]
    push_cast
    ring

/-- The reaction network of the realisation. -/
private noncomputable def realisingNetwork (f g : MvPolynomial (Fin 2) ℝ) :
    ReactionNetwork (Fin 2) (RealisationIndex f g) where
  src := Sum.elim (Sum.elim (fun d => ⇑d.1) (fun d => ⇑d.1)) (fun _ _ => 2)
  prod := Sum.elim
    (Sum.elim (fun d => Function.update (⇑d.1) 0 (step (f.coeff d.1) (d.1 0)))
      (fun d => Function.update (⇑d.1) 1 (step (g.coeff d.1) (d.1 1))))
    (fun j _ => if j = 0 then 4 else 0)

/-- The rate constants of the realisation. -/
private noncomputable def realisingRates (f g : MvPolynomial (Fin 2) ℝ) :
    RealisationIndex f g → ℝ :=
  Sum.elim (Sum.elim (fun d => |f.coeff d.1|) (fun d => |g.coeff d.1|)) (fun _ => 1)

private theorem realisingRates_pos (f g : MvPolynomial (Fin 2) ℝ) (r : RealisationIndex f g) :
    0 < realisingRates f g r := by
  rcases r with (⟨d, hd⟩ | ⟨d, hd⟩) | j
  · exact abs_pos.mpr (mem_support_iff.mp hd)
  · exact abs_pos.mpr (mem_support_iff.mp hd)
  · exact one_pos

private theorem realisingNetwork_isNondegenerate {f g : MvPolynomial (Fin 2) ℝ}
    (hc : HasNoNegativeCrossEffects f g) : (realisingNetwork f g).IsNondegenerate := by
  have hf : ∀ d, step (f.coeff d) (d 0) ≠ d 0 := fun d => step_ne (hc.1 d)
  have hg : ∀ d, step (g.coeff d) (d 1) ≠ d 1 := fun d => step_ne (hc.2 d)
  refine ⟨?_, ?_, fun s => ⟨Sum.inr 0, Or.inl (by simp [realisingNetwork])⟩⟩
  · rintro ((⟨d, hd⟩ | ⟨d, hd⟩) | j) ((⟨e, he⟩ | ⟨e, he⟩) | j') hEq <;>
      simp only [realisingNetwork, Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq] at hEq <;>
      obtain ⟨hs, hp⟩ := hEq
    · obtain rfl : d = e := DFunLike.coe_injective hs
      rfl
    · have h0 := congrFun hp 0
      simp only [Function.update_self, ne_eq, zero_ne_one, not_false_eq_true,
        Function.update_of_ne] at h0
      exact absurd (h0.trans (congrFun hs 0).symm) (hf d)
    · have := congrFun hp 1
      have h1 := congrFun hs 1
      simp only [ne_eq, one_ne_zero, not_false_eq_true, Function.update_of_ne] at this h1
      split_ifs at this <;> omega
    · have h0 := congrFun hp 0
      simp only [Function.update_self, ne_eq, zero_ne_one, not_false_eq_true,
        Function.update_of_ne] at h0
      exact absurd (h0.symm.trans (congrFun hs 0)) (hf e)
    · obtain rfl : d = e := DFunLike.coe_injective hs
      rfl
    · have := congrFun hp 0
      have h0 := congrFun hs 0
      simp only [ne_eq, zero_ne_one, not_false_eq_true, Function.update_of_ne] at this h0
      split_ifs at this <;> omega
    · have := congrFun hp 1
      have h1 := congrFun hs 1
      simp only [ne_eq, one_ne_zero, not_false_eq_true, Function.update_of_ne] at this h1
      split_ifs at this <;> omega
    · have := congrFun hp 0
      have h0 := congrFun hs 0
      simp only [ne_eq, zero_ne_one, not_false_eq_true, Function.update_of_ne] at this h0
      split_ifs at this <;> omega
    · have := congrFun hp 0
      fin_cases j <;> fin_cases j' <;> simp_all
  · rintro ((⟨d, hd⟩ | ⟨d, hd⟩) | j) h <;>
      simp only [realisingNetwork, Sum.elim_inl, Sum.elim_inr] at h
    · have := congrFun h 0
      simp only [Function.update_self] at this
      exact hf d this.symm
    · have := congrFun h 1
      simp only [Function.update_self] at this
      exact hg d this.symm
    · have := congrFun h 0
      split_ifs at this
      omega

private theorem massActionField_realisingNetwork {f g : MvPolynomial (Fin 2) ℝ}
    (hc : HasNoNegativeCrossEffects f g) (x : Fin 2 → ℝ) :
    (realisingNetwork f g).planarField (realisingRates f g) (x 0, x 1) =
      polynomialField f g (x 0, x 1) := by
  have hx : ![x 0, x 1] = x := by
    ext i; fin_cases i <;> rfl
  simp only [ReactionNetwork.planarField, polynomialField, hx, ReactionNetwork.massActionField,
    Fintype.sum_sum_type, realisingNetwork, realisingRates, Sum.elim_inl, Sum.elim_inr,
    Fin.sum_univ_two, eval_eq', ← Finset.sum_coe_sort f.support, ← Finset.sum_coe_sort g.support]
  have h10 : (if (1 : Fin 2) = 0 then 4 else 0 : ℕ) = 0 := rfl
  refine Prod.ext ?_ ?_
  · simp only [Function.update_self, ne_eq, zero_ne_one, not_false_eq_true, Function.update_of_ne,
      sub_self, mul_zero, Finset.sum_const_zero, Fin.isValue, ite_true, h10]
    have hterm : ∀ d : {d // d ∈ f.support}, (|f.coeff d.1| * ∏ s', x s' ^ d.1 s') *
        ((step (f.coeff d.1) (d.1 0) : ℝ) - (d.1 0 : ℝ)) = f.coeff d.1 * ∏ s', x s' ^ d.1 s' :=
      fun d => by linear_combination (∏ s', x s' ^ d.1 s') * abs_mul_step_sub (hc.1 d.1)
    rw [Finset.sum_congr rfl fun d _ => hterm d]
    push_cast
    ring
  · simp only [Function.update_self, ne_eq, one_ne_zero, not_false_eq_true, Function.update_of_ne,
      sub_self, mul_zero, Finset.sum_const_zero, Fin.isValue, ite_true]
    have hterm : ∀ d : {d // d ∈ g.support}, (|g.coeff d.1| * ∏ s', x s' ^ d.1 s') *
        ((step (g.coeff d.1) (d.1 1) : ℝ) - (d.1 1 : ℝ)) = g.coeff d.1 * ∏ s', x s' ^ d.1 s' :=
      fun d => by linear_combination (∏ s', x s' ^ d.1 s') * abs_mul_step_sub (hc.2 d.1)
    rw [Finset.sum_congr rfl fun d _ => hterm d]
    push_cast
    ring

/-- Mass-action realisability with reactions indexed by any finite type. -/
private theorem isMassActionRealisable_of_fintype {f g : MvPolynomial (Fin 2) ℝ} {ρ : Type*}
    [Fintype ρ] (N : ReactionNetwork (Fin 2) ρ) (k : ρ → ℝ) (hN : N.IsNondegenerate)
    (hk : ∀ r, 0 < k r) (hF : N.planarField k = polynomialField f g) :
    IsMassActionRealisable f g := by
  let e := (Fintype.equivFin ρ).symm
  refine ⟨Fintype.card ρ, ⟨N.src ∘ e, N.prod ∘ e⟩, k ∘ e, ⟨?_, fun r => hN.2.1 (e r), ?_⟩,
    fun r => hk (e r), ?_⟩
  · exact fun a b hab => e.injective (hN.1 hab)
  · intro s
    obtain ⟨r, hr⟩ := hN.2.2 s
    exact ⟨e.symm r, by simpa using hr⟩
  · rw [← hF]
    funext p
    simp only [ReactionNetwork.planarField, ReactionNetwork.massActionField, Function.comp_apply]
    exact Prod.ext (Fintype.sum_equiv e _ _ fun _ => rfl) (Fintype.sum_equiv e _ _ fun _ => rfl)

private theorem isMassActionRealisable_of_hasNoNegativeCrossEffects
    {f g : MvPolynomial (Fin 2) ℝ} (hc : HasNoNegativeCrossEffects f g) :
    IsMassActionRealisable f g := by
  refine isMassActionRealisable_of_fintype (realisingNetwork f g) (realisingRates f g)
    (realisingNetwork_isNondegenerate hc) (realisingRates_pos f g) ?_
  funext p
  exact massActionField_realisingNetwork hc ![p.1, p.2]

end Realisation

/-- **Mass-action realisability criterion.** Let $f$ and $g$ be real polynomials in the two
variables $x, y$. The planar system $\dot x = f(x, y)$, $\dot y = g(x, y)$ is mass-action
realisable, that is, for some $m \in \mathbb{N}$ it is the system of mass-action equations
$\dot x = \sum_r k_r (\gamma_r - \alpha_r) x^{\alpha_r} y^{\beta_r}$,
$\dot y = \sum_r k_r (\delta_r - \beta_r) x^{\alpha_r} y^{\beta_r}$ of a reaction network on the
two species $X, Y$ with $m$ reactions $\alpha_r X + \beta_r Y \to \gamma_r X + \delta_r Y$ and
rate constants $k_r > 0$, in which no two reactions have the same source and product, no reaction
has its product equal to its source, and both species occur, if and only if it has no negative
cross-effects: every monomial $x^i y^j$ with a negative coefficient in $f$ has $i \ge 1$, and every
monomial $x^i y^j$ with a negative coefficient in $g$ has $j \ge 1$.

Source: G. Craciun and R. Erban, *Planar chemical reaction systems with algebraic and non-algebraic
limit cycles*, arXiv:2406.05057v2 (2025), Lemma 1, p. 3, which states this characterisation for
systems of degree at most $n$ and networks of order at most $n$. -/
theorem isMassActionRealisable_iff {f g : MvPolynomial (Fin 2) ℝ} :
    IsMassActionRealisable f g ↔ HasNoNegativeCrossEffects f g :=
  ⟨hasNoNegativeCrossEffects_of_isMassActionRealisable,
    isMassActionRealisable_of_hasNoNegativeCrossEffects⟩

private theorem hasNoNegativeCrossEffects_X_mul (p q : MvPolynomial (Fin 2) ℝ) :
    HasNoNegativeCrossEffects (X 0 * p) (X 1 * q) := by
  classical
  refine ⟨fun d hd h0 => ?_, fun d hd h1 => ?_⟩
  · rw [coeff_X_mul'] at hd
    simp [Finsupp.mem_support_iff, h0] at hd
  · rw [coeff_X_mul'] at hd
    simp [Finsupp.mem_support_iff, h1] at hd

/-- **Kolmogorov systems are mass-action realisable.** For real polynomials $P$ and $Q$ in the two
variables $x, y$, the planar system $\dot x = x P(x, y)$, $\dot y = y Q(x, y)$ is mass-action
realisable: for some $m \in \mathbb{N}$ it is the system of mass-action equations of a reaction
network on the two species $X, Y$ with $m$ reactions and positive rate constants, in which no two
reactions have the same source and product, no reaction has its product equal to its source, and
both species occur.

Source: derived here. -/
theorem isMassActionRealisable_X_mul (p q : MvPolynomial (Fin 2) ℝ) :
    IsMassActionRealisable (X 0 * p) (X 1 * q) :=
  isMassActionRealisable_iff.mpr (hasNoNegativeCrossEffects_X_mul p q)

/-- **The oval system of a polynomial.** For a real polynomial $h$ in the two variables $x, y$ and
a real number $\varepsilon$, the pair of polynomials

$$f = -x y\, h\, \frac{\partial h}{\partial x} - \varepsilon\, x y\, \frac{\partial h}{\partial y},
\qquad g = -x y\, h\, \frac{\partial h}{\partial y} + \varepsilon\, x y\,
\frac{\partial h}{\partial x},$$

the right-hand side of the planar system $\dot x = f(x, y)$, $\dot y = g(x, y)$.

Source: G. Craciun and R. Erban, *Planar chemical reaction systems with algebraic and non-algebraic
limit cycles*, arXiv:2406.05057v2 (2025), Theorem 3, (5.13)–(5.14), p. 17. -/
noncomputable def ovalSystem (h : MvPolynomial (Fin 2) ℝ) (ε : ℝ) :
    MvPolynomial (Fin 2) ℝ × MvPolynomial (Fin 2) ℝ :=
  (-(X 0 * X 1 * h * pderiv 0 h) - C ε * X 0 * X 1 * pderiv 1 h,
    -(X 0 * X 1 * h * pderiv 1 h) + C ε * X 0 * X 1 * pderiv 0 h)

-- Unfolds `ovalSystem`.
theorem ovalSystem_def (h : MvPolynomial (Fin 2) ℝ) (ε : ℝ) :
    ovalSystem h ε = (-(X 0 * X 1 * h * pderiv 0 h) - C ε * X 0 * X 1 * pderiv 1 h,
      -(X 0 * X 1 * h * pderiv 1 h) + C ε * X 0 * X 1 * pderiv 0 h) := by
  rw [ovalSystem]

/-- **The oval system is mass-action realisable.** Let $h$ be a real polynomial in the two
variables $x, y$ and $\varepsilon$ a real number. The planar system
$\dot x = -xy\, h\, \partial h / \partial x - \varepsilon\, xy\, \partial h / \partial y$,
$\dot y = -xy\, h\, \partial h / \partial y + \varepsilon\, xy\, \partial h / \partial x$ is
mass-action realisable: for some $m \in \mathbb{N}$ it is the system of mass-action equations of
a reaction network on the two species $X, Y$ with $m$ reactions and positive rate constants, in
which no two reactions have the same source and product, no reaction has its product equal to its
source, and both species occur.

Source: G. Craciun and R. Erban, *Planar chemical reaction systems with algebraic and non-algebraic
limit cycles*, arXiv:2406.05057v2 (2025), Theorem 3, p. 17, which states it for polynomials $h$
whose zero set contains ovals in the open positive quadrant and whose gradient does not vanish on
its zero set; the statement for every polynomial $h$ is derived here. -/
theorem isMassActionRealisable_ovalSystem (h : MvPolynomial (Fin 2) ℝ) (ε : ℝ) :
    IsMassActionRealisable (ovalSystem h ε).1 (ovalSystem h ε).2 := by
  have h1 : (ovalSystem h ε).1 = X 0 * (-(X 1 * h * pderiv 0 h) - C ε * X 1 * pderiv 1 h) := by
    simp only [ovalSystem]
    ring
  have h2 : (ovalSystem h ε).2 = X 1 * (-(X 0 * h * pderiv 1 h) + C ε * X 0 * pderiv 0 h) := by
    simp only [ovalSystem]
    ring
  rw [h1, h2]
  exact isMassActionRealisable_X_mul _ _

section Degree

-- The degree comes from a monomial `xⁱ yʲ` of `h` of top degree: if `i ≥ 1`, the monomial
-- `xⁱ⁻¹ yʲ` of `∂ₓh` has a nonzero coefficient, so `∂ₓh` has degree `deg h - 1` and `x y h ∂ₓh`
-- has degree `2 deg h + 1`, while the terms with `ε` have smaller degree.

private theorem totalDegree_pderiv_le (h : MvPolynomial (Fin 2) ℝ) (i : Fin 2) :
    (pderiv i h).totalDegree ≤ h.totalDegree - 1 := by
  by_cases hi : pderiv i h = 0
  · simp [hi]
  · have := totalDegree_pderiv_lt h i hi
    omega

private theorem exists_pderiv_totalDegree (h : MvPolynomial (Fin 2) ℝ) (hh : h.totalDegree ≠ 0) :
    ∃ i, pderiv i h ≠ 0 ∧ (pderiv i h).totalDegree = h.totalDegree - 1 := by
  classical
  have hne : h.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h0
    exact hh (by rw [totalDegree, h0, Finset.sup_empty]; rfl)
  obtain ⟨d, hd, hdeg⟩ := h.support.exists_mem_eq_sup hne fun s => s.sum fun _ e => e
  have htd : h.totalDegree = d.sum fun _ e => e := hdeg
  obtain ⟨i, hi⟩ : ∃ i, d i ≠ 0 := by
    by_contra! H
    exact hh (by rw [htd, show d = 0 from Finsupp.ext H, Finsupp.sum_zero_index])
  have hle : Finsupp.single i 1 ≤ d := Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hi)
  have hmem : d - Finsupp.single i 1 ∈ (pderiv i h).support := by
    rw [mem_support_iff, coeff_pderiv, tsub_add_cancel_of_le hle]
    exact mul_ne_zero (mem_support_iff.mp hd) (by positivity)
  refine ⟨i, fun h0 => by simp [h0] at hmem, le_antisymm (totalDegree_pderiv_le h i) ?_⟩
  have hsum : ((d - Finsupp.single i 1).sum fun _ e => e) + 1 = d.sum fun _ e => e := by
    conv_rhs => rw [← tsub_add_cancel_of_le hle]
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]
  have := le_totalDegree hmem
  omega

private theorem totalDegree_neg_X_mul_X_mul (Q : MvPolynomial (Fin 2) ℝ) (hQ : Q ≠ 0) :
    (-(X 0 * X 1) * Q).totalDegree = Q.totalDegree + 2 := by
  have hX : (X 0 * X 1 : MvPolynomial (Fin 2) ℝ) ≠ 0 := mul_ne_zero (X_ne_zero _) (X_ne_zero _)
  rw [neg_mul, totalDegree_neg, totalDegree_mul_of_isDomain hX hQ,
    totalDegree_mul_of_isDomain (X_ne_zero _) (X_ne_zero _), totalDegree_X, totalDegree_X]
  ring

private theorem totalDegree_neg_X_mul_X_mul_le (Q : MvPolynomial (Fin 2) ℝ) :
    (-(X 0 * X 1) * Q).totalDegree ≤ Q.totalDegree + 2 := by
  by_cases hQ : Q = 0
  · simp [hQ]
  · exact (totalDegree_neg_X_mul_X_mul Q hQ).le

private theorem totalDegree_C_mul_pderiv_le (h : MvPolynomial (Fin 2) ℝ) (j : Fin 2) (c : ℝ) :
    (C c * pderiv j h).totalDegree ≤ h.totalDegree - 1 :=
  (totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add]; exact totalDegree_pderiv_le h j)

private theorem totalDegree_mul_pderiv_add_le (h : MvPolynomial (Fin 2) ℝ) (i j : Fin 2) (c : ℝ) :
    (h * pderiv i h + C c * pderiv j h).totalDegree ≤ 2 * h.totalDegree - 1 := by
  have h1 := (totalDegree_mul h (pderiv i h)).trans (Nat.add_le_add_left
    (totalDegree_pderiv_le h i) _)
  have h2 := totalDegree_C_mul_pderiv_le h j c
  have := totalDegree_add (h * pderiv i h) (C c * pderiv j h)
  omega

private theorem totalDegree_mul_pderiv_add (h : MvPolynomial (Fin 2) ℝ) (hh : h.totalDegree ≠ 0)
    {i : Fin 2} (hi : pderiv i h ≠ 0) (hdi : (pderiv i h).totalDegree = h.totalDegree - 1)
    (j : Fin 2) (c : ℝ) :
    (h * pderiv i h + C c * pderiv j h).totalDegree = 2 * h.totalDegree - 1 := by
  have h0 : h ≠ 0 := fun h0 => hh (by simp [h0])
  have hmul : (h * pderiv i h).totalDegree = 2 * h.totalDegree - 1 := by
    rw [totalDegree_mul_of_isDomain h0 hi, hdi]
    omega
  have hlt : (C c * pderiv j h).totalDegree < (h * pderiv i h).totalDegree := by
    have := totalDegree_C_mul_pderiv_le h j c
    omega
  rw [totalDegree_add_eq_left_of_totalDegree_lt hlt, hmul]

end Degree

/-- **Degree of the oval system.** Let $h$ be a nonconstant real polynomial in the two variables
$x, y$, of total degree $n_h$, and let $\varepsilon$ be a real number. The larger of the total
degrees of $f = -xy\, h\, \partial h / \partial x - \varepsilon\, xy\, \partial h / \partial y$ and
$g = -xy\, h\, \partial h / \partial y + \varepsilon\, xy\, \partial h / \partial x$ is
$2 n_h + 1$.

Source: G. Craciun and R. Erban, *Planar chemical reaction systems with algebraic and non-algebraic
limit cycles*, arXiv:2406.05057v2 (2025), Theorem 3, p. 17, which states it for polynomials $h$
whose zero set contains ovals in the open positive quadrant and whose gradient does not vanish on
its zero set; the statement for every nonconstant polynomial $h$ is derived here. -/
theorem totalDegree_ovalSystem (h : MvPolynomial (Fin 2) ℝ) (hh : h.totalDegree ≠ 0) (ε : ℝ) :
    max (ovalSystem h ε).1.totalDegree (ovalSystem h ε).2.totalDegree =
      2 * h.totalDegree + 1 := by
  have hf : (ovalSystem h ε).1 = -(X 0 * X 1) * (h * pderiv 0 h + C ε * pderiv 1 h) := by
    simp only [ovalSystem]
    ring
  have hg : (ovalSystem h ε).2 = -(X 0 * X 1) * (h * pderiv 1 h + C (-ε) * pderiv 0 h) := by
    simp only [ovalSystem, map_neg]
    ring
  rw [hf, hg]
  obtain ⟨i, hi, hdi⟩ := exists_pderiv_totalDegree h hh
  have bound : ∀ (a b : Fin 2) (c : ℝ),
      (-(X 0 * X 1) * (h * pderiv a h + C c * pderiv b h)).totalDegree ≤
        2 * h.totalDegree + 1 := fun a b c => by
    have h1 := totalDegree_neg_X_mul_X_mul_le (h * pderiv a h + C c * pderiv b h)
    have h2 := totalDegree_mul_pderiv_add_le h a b c
    omega
  have exact : ∀ (b : Fin 2) (c : ℝ),
      (-(X 0 * X 1) * (h * pderiv i h + C c * pderiv b h)).totalDegree =
        2 * h.totalDegree + 1 := fun b c => by
    have hQ := totalDegree_mul_pderiv_add h hh hi hdi b c
    have hQ0 : h * pderiv i h + C c * pderiv b h ≠ 0 := by
      intro h0
      rw [h0, totalDegree_zero] at hQ
      omega
    rw [totalDegree_neg_X_mul_X_mul _ hQ0, hQ]
    omega
  fin_cases i
  · exact le_antisymm (max_le (exact 1 ε).le (bound 1 0 (-ε))) (le_max_of_le_left (exact 1 ε).ge)
  · exact le_antisymm (max_le (bound 0 1 ε) (exact 0 (-ε)).le)
      (le_max_of_le_right (exact 0 (-ε)).ge)

/-- **A cofactor of $h$ for the oval system.** Let $h$ be a real polynomial in the two variables
$x, y$, let $\varepsilon$ be a real number and let
$f = -xy\, h\, \partial h / \partial x - \varepsilon\, xy\, \partial h / \partial y$ and
$g = -xy\, h\, \partial h / \partial y + \varepsilon\, xy\, \partial h / \partial x$. Then

$$\frac{\partial h}{\partial x} f + \frac{\partial h}{\partial y} g =
-x y \left(\left(\frac{\partial h}{\partial x}\right)^2 +
\left(\frac{\partial h}{\partial y}\right)^2\right) h.$$

Source: G. Craciun and R. Erban, *Planar chemical reaction systems with algebraic and non-algebraic
limit cycles*, arXiv:2406.05057v2 (2025), Theorem 3 and its proof, pp. 17–18, which states it for
polynomials $h$ whose zero set contains ovals in the open positive quadrant and whose gradient does
not vanish on its zero set; the identity for every polynomial $h$ and every real $\varepsilon$ is
derived here. -/
theorem pderiv_mul_ovalSystem_add (h : MvPolynomial (Fin 2) ℝ) (ε : ℝ) :
    pderiv 0 h * (ovalSystem h ε).1 + pderiv 1 h * (ovalSystem h ε).2 =
      -(X 0 * X 1 * (pderiv 0 h ^ 2 + pderiv 1 h ^ 2)) * h := by
  simp only [ovalSystem]
  ring

/-- **Maximal number of algebraic limit cycles of reversible systems.** For $n \in \mathbb{N}$,
$W^a(n) \in \mathbb{N} \cup \{\infty\}$ is the supremum of the number of algebraic limit cycles
in $\mathbb{R}^2$ (counted by their ranges) of the mass-action system
$\dot x = \sum_r k_r (\gamma_r - \alpha_r) x^{\alpha_r} y^{\beta_r}$,
$\dot y = \sum_r k_r (\delta_r - \beta_r) x^{\alpha_r} y^{\beta_r}$, over all $m \in \mathbb{N}$,
all reaction networks on the two species $X, Y$ with $m$ reactions
$\alpha_r X + \beta_r Y \to \gamma_r X + \delta_r Y$ that are reversible (the reverse of every
reaction is a reaction) and of order $\max_r (\alpha_r + \beta_r) \le n$ (the order being $0$ when
there is no reaction), and all rate constants $k_r > 0$. A limit cycle in $\mathbb{R}^2$ of a
vector field $F$ is a nonconstant periodic solution $c : \mathbb{R} \to \mathbb{R}^2$ of
$c' = F(c)$ with an open set containing $c(\mathbb{R})$ such that every nonconstant periodic
solution whose range lies in that set has range $c(\mathbb{R})$; it is algebraic if
$c(\mathbb{R})$ is contained in the zero set of some nonzero real polynomial in $x, y$.

Source: the ATLAS roadmap page *Algebraic limit cycles in planar mass-action systems*, which
credits G. Craciun and R. Erban, *Planar chemical reaction systems with algebraic and
non-algebraic limit cycles*, Journal of Mathematical Biology 90(6) (2025), 64,
Theorems 1–3 (not read; unverified). -/
noncomputable def reversibleAlgebraicLimitCycleNumber (n : ℕ) : ℕ∞ :=
  ⨆ (m : ℕ) (N : ReactionNetwork (Fin 2) (Fin m)) (k : Fin m → ℝ)
    (_ : (∀ r, 0 < k r) ∧ N.IsReversible ∧ N.order ≤ n),
    {C : Set (ℝ × ℝ) | ∃ γ, IsAlgebraicLimitCycle (N.planarField k) univ γ ∧ range γ = C}.encard

/-- **Maximal number of algebraic limit cycles of weakly reversible systems (Craciun–Erban).** For
$n \in \mathbb{N}$, $W^a(n) \in \mathbb{N} \cup \{\infty\}$ is the supremum of the number of
limit cycles in $\mathbb{R}^2$ that are algebraic in the sense of Craciun and Erban (counted by
their ranges) of the mass-action system
$\dot x = \sum_r k_r (\gamma_r - \alpha_r) x^{\alpha_r} y^{\beta_r}$,
$\dot y = \sum_r k_r (\delta_r - \beta_r) x^{\alpha_r} y^{\beta_r}$, over all $m \in \mathbb{N}$,
all reaction networks on the two species $X, Y$ with $m$ reactions
$\alpha_r X + \beta_r Y \to \gamma_r X + \delta_r Y$ such that no two reactions have the same
source and product, no reaction has its product equal to its source, both species occur, every
reaction lies on a directed cycle of reactions (weak reversibility) and every reaction has
$\alpha_r + \beta_r \le n$ and $\gamma_r + \delta_r \le n$, and all rate constants $k_r > 0$. A
limit cycle in $\mathbb{R}^2$ of a vector field $F$ is a nonconstant periodic solution
$c : \mathbb{R} \to \mathbb{R}^2$ of $c' = F(c)$ with an open set containing $c(\mathbb{R})$ such
that every nonconstant periodic solution whose range lies in that set has range $c(\mathbb{R})$;
it is algebraic in the sense of Craciun and Erban if $c(\mathbb{R})$ is a connected component of
the zero set of a real polynomial in $x, y$.

Source: G. Craciun and R. Erban, *Planar chemical reaction systems with algebraic and non-algebraic
limit cycles*, arXiv:2406.05057v2 (2025), Definitions 2, 3 and 5, pp. 4, 6 and 8. -/
noncomputable def weaklyReversibleAlgebraicLimitCycleNumber (n : ℕ) : ℕ∞ :=
  ⨆ (m : ℕ) (N : ReactionNetwork (Fin 2) (Fin m)) (k : Fin m → ℝ)
    (_ : N.IsNondegenerate ∧ (∀ r, 0 < k r) ∧ N.IsWeaklyReversible ∧
      ∀ r, ∑ s, N.src r s ≤ n ∧ ∑ s, N.prod r s ≤ n),
    {C : Set (ℝ × ℝ) |
      ∃ γ, IsComponentAlgebraicLimitCycle (N.planarField k) univ γ ∧ range γ = C}.encard

-- Unfolds `reversibleAlgebraicLimitCycleNumber`.
theorem reversibleAlgebraicLimitCycleNumber_def (n : ℕ) :
    reversibleAlgebraicLimitCycleNumber n =
      ⨆ (m : ℕ) (N : ReactionNetwork (Fin 2) (Fin m)) (k : Fin m → ℝ)
        (_ : (∀ r, 0 < k r) ∧ N.IsReversible ∧ N.order ≤ n),
        {C : Set (ℝ × ℝ) |
          ∃ γ, IsAlgebraicLimitCycle (N.planarField k) univ γ ∧ range γ = C}.encard := by
  rw [reversibleAlgebraicLimitCycleNumber]

-- Unfolds `weaklyReversibleAlgebraicLimitCycleNumber`.
theorem weaklyReversibleAlgebraicLimitCycleNumber_def (n : ℕ) :
    weaklyReversibleAlgebraicLimitCycleNumber n =
      ⨆ (m : ℕ) (N : ReactionNetwork (Fin 2) (Fin m)) (k : Fin m → ℝ)
        (_ : N.IsNondegenerate ∧ (∀ r, 0 < k r) ∧ N.IsWeaklyReversible ∧
          ∀ r, ∑ s, N.src r s ≤ n ∧ ∑ s, N.prod r s ≤ n),
        {C : Set (ℝ × ℝ) |
          ∃ γ, IsComponentAlgebraicLimitCycle (N.planarField k) univ γ ∧ range γ = C}.encard := by
  rw [weaklyReversibleAlgebraicLimitCycleNumber]

/-- **Reversible systems bound $W^a$.** Let $n, m, K \in \mathbb{N}$. Suppose a reaction network on
the two species $X, Y$ with $m$ reactions $\alpha_r X + \beta_r Y \to \gamma_r X + \delta_r Y$ is
reversible (the reverse of each reaction is a reaction) and has order
$\max_r (\alpha_r + \beta_r) \le n$, and that for rate constants $k_r > 0$ its mass-action system
$\dot x = \sum_r k_r (\gamma_r - \alpha_r) x^{\alpha_r} y^{\beta_r}$,
$\dot y = \sum_r k_r (\delta_r - \beta_r) x^{\alpha_r} y^{\beta_r}$ has algebraic limit cycles
$c_1, \dots, c_K$ in $\mathbb{R}^2$ with pairwise distinct ranges. Then $K \le W^a(n)$, the
supremum of the numbers of algebraic limit cycles (counted by their ranges) of the mass-action
systems with positive rate constants of the reversible reaction networks on $X, Y$ of order at
most $n$. Here a limit cycle in $\mathbb{R}^2$ of a vector field $F$ is a nonconstant periodic
solution $c : \mathbb{R} \to \mathbb{R}^2$ of $c' = F(c)$ with an open set containing
$c(\mathbb{R})$ such that every nonconstant periodic solution whose range lies in that set has
range $c(\mathbb{R})$; it is algebraic if $c(\mathbb{R})$ is contained in the zero set of some
nonzero real polynomial in $x, y$.

Source: derived here. -/
theorem le_reversibleAlgebraicLimitCycleNumber {n m K : ℕ}
    (N : ReactionNetwork (Fin 2) (Fin m)) (k : Fin m → ℝ) (hk : ∀ r, 0 < k r)
    (hrev : N.IsReversible) (hord : N.order ≤ n)
    (γ : Fin K → ℝ → ℝ × ℝ) (hγ : ∀ i, IsAlgebraicLimitCycle (N.planarField k) univ (γ i))
    (hinj : Function.Injective fun i => range (γ i)) :
    (K : ℕ∞) ≤ reversibleAlgebraicLimitCycleNumber n := by
  have hmaps : MapsTo (fun i => range (γ i)) (univ : Set (Fin K))
      {C : Set (ℝ × ℝ) | ∃ γ, IsAlgebraicLimitCycle (N.planarField k) univ γ ∧ range γ = C} :=
    fun i _ => ⟨γ i, hγ i, rfl⟩
  refine le_trans ?_ (le_iSup₂_of_le m N (le_iSup₂_of_le k ⟨hk, hrev, hord⟩ le_rfl))
  simpa using encard_le_encard_of_injOn hmaps hinj.injOn

/-- **Reversible systems bound $W^a$ (Craciun–Erban).** Let $n, m, K \in \mathbb{N}$. Suppose a
reaction network on the two species $X, Y$ with $m$ reactions
$\alpha_r X + \beta_r Y \to \gamma_r X + \delta_r Y$ is reversible (the reverse of each reaction is
a reaction), has no two reactions with the same source and product, no reaction with its product
equal to its source, both species occurring, and order $\max_r (\alpha_r + \beta_r) \le n$, and
that for rate constants $k_r > 0$ its mass-action system
$\dot x = \sum_r k_r (\gamma_r - \alpha_r) x^{\alpha_r} y^{\beta_r}$,
$\dot y = \sum_r k_r (\delta_r - \beta_r) x^{\alpha_r} y^{\beta_r}$ has limit cycles
$c_1, \dots, c_K$ in $\mathbb{R}^2$ with pairwise distinct ranges that are algebraic in the sense
of Craciun and Erban. Then $K \le W^a(n)$, the supremum of the numbers of such limit cycles
(counted by their ranges) of the mass-action systems with positive rate constants of the reaction
networks on $X, Y$ with no two reactions having the same source and product, no reaction with its
product equal to its source and both species occurring, that are weakly reversible (every reaction
lies on a directed cycle of reactions) and whose reactions have at most $n$ molecules in the
source and at most $n$ in the product. Here a limit cycle in $\mathbb{R}^2$ of a vector field $F$
is a nonconstant periodic solution $c : \mathbb{R} \to \mathbb{R}^2$ of $c' = F(c)$ with an open
set containing $c(\mathbb{R})$ such that every nonconstant periodic solution whose range lies in
that set has range $c(\mathbb{R})$; it is algebraic in the sense of Craciun and Erban if
$c(\mathbb{R})$ is a connected component of the zero set of a real polynomial in $x, y$.

Source: derived here. -/
theorem le_weaklyReversibleAlgebraicLimitCycleNumber {n m K : ℕ}
    (N : ReactionNetwork (Fin 2) (Fin m)) (k : Fin m → ℝ) (hN : N.IsNondegenerate)
    (hk : ∀ r, 0 < k r) (hrev : N.IsReversible) (hord : N.order ≤ n)
    (γ : Fin K → ℝ → ℝ × ℝ)
    (hγ : ∀ i, IsComponentAlgebraicLimitCycle (N.planarField k) univ (γ i))
    (hinj : Function.Injective fun i => range (γ i)) :
    (K : ℕ∞) ≤ weaklyReversibleAlgebraicLimitCycleNumber n := by
  have hsrc : ∀ r, ∑ s, N.src r s ≤ n := fun r =>
    (Finset.le_sup (f := fun r => ∑ s, N.src r s) (Finset.mem_univ r)).trans hord
  have hwr : N.IsWeaklyReversible := fun r => by
    obtain ⟨r', h1, h2⟩ := hrev r
    exact Relation.ReflTransGen.single ⟨r', h1, h2⟩
  have hmol : ∀ r, ∑ s, N.src r s ≤ n ∧ ∑ s, N.prod r s ≤ n := fun r => by
    obtain ⟨r', h1, -⟩ := hrev r
    exact ⟨hsrc r, h1 ▸ hsrc r'⟩
  have hmaps : MapsTo (fun i => range (γ i)) (univ : Set (Fin K)) {C : Set (ℝ × ℝ) |
      ∃ γ, IsComponentAlgebraicLimitCycle (N.planarField k) univ γ ∧ range γ = C} :=
    fun i _ => ⟨γ i, hγ i, rfl⟩
  refine le_trans ?_ (le_iSup₂_of_le m N (le_iSup₂_of_le k ⟨hN, hk, hwr, hmol⟩ le_rfl))
  simpa using encard_le_encard_of_injOn hmaps hinj.injOn

end MathlibExt.Dynamics.PolynomialNetworks.PlanarMassAction
