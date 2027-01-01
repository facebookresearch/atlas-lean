/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Probability.Process.Adapted
public import Mathlib.Topology.Compactness.Compact

/-! # Affiliated auctions and linear incentive contracts

The Milgrom–Weber linkage principle and revenue ranking, and the Holmström–Milgrom theorem on
linear contracts under Brownian moral hazard.
-/

set_option autoImplicit false

namespace WantedExt.Economics.AffiliatedAuctionsLinkageWanted

/-! ## The symmetric affiliated-signals model -/

-- Symmetric affiliated-signals model with k + 1 bidders. Hidden variables S and bidder signals
-- X i on a probability space; the value to bidder i is u(S, X i, (X j)_{j ≠ i}) with u
-- symmetric in the other signals, nonnegative, continuous, nondecreasing and integrable. The
-- joint law of (S, X) has a density f that is symmetric in the signals, affiliated (f (z ⊔ z')
-- f (z ⊓ z') ≥ f z f z'), and positive and continuous exactly on a product of intervals.
private structure AffiliatedModel (Ω : Type*) [MeasurableSpace Ω] (m k : ℕ) where
  -- The probability measure.
  P : MeasureTheory.Measure Ω
  isProb : MeasureTheory.IsProbabilityMeasure P
  -- The hidden variables.
  S : Ω → Fin m → ℝ
  -- The bidders' signals.
  X : Fin (k + 1) → Ω → ℝ
  -- The common value function.
  u : (Fin m → ℝ) → ℝ → (Fin k → ℝ) → ℝ
  u_symm : ∀ (σ : Equiv.Perm (Fin k)) s x y, u s x (y ∘ σ) = u s x y
  u_nonneg : ∀ s x y, 0 ≤ u s x y
  u_cont : Continuous (fun q : (Fin m → ℝ) × ℝ × (Fin k → ℝ) => u q.1 q.2.1 q.2.2)
  u_mono : Monotone (fun q : (Fin m → ℝ) × ℝ × (Fin k → ℝ) => u q.1 q.2.1 q.2.2)
  integrable_value : ∀ i, MeasureTheory.Integrable
    (fun ω => u (S ω) (X i ω) (fun j => X (i.succAbove j) ω)) P
  -- The joint density of (S, X).
  f : (Fin m ⊕ Fin (k + 1) → ℝ) → ℝ
  measurable_joint : Measurable (fun ω => Sum.elim (S ω) (fun i => X i ω))
  law_eq : P.map (fun ω => Sum.elim (S ω) (fun i => X i ω)) =
    MeasureTheory.volume.withDensity (fun z => ENNReal.ofReal (f z))
  affiliated : ∀ z z', f z * f z' ≤ f (z ⊔ z') * f (z ⊓ z')
  symmetric : ∀ (σ : Equiv.Perm (Fin (k + 1))) z, f (fun j => z (Sum.map id σ j)) = f z
  support_box : ∃ lo hi : Fin m ⊕ Fin (k + 1) → ℝ, (∀ j, lo j < hi j) ∧
    (∀ z, 0 < f z ↔ ∀ j, z j ∈ Set.Icc (lo j) (hi j)) ∧
    ContinuousOn f {z | ∀ j, z j ∈ Set.Icc (lo j) (hi j)}

-- Seller's signal X0 for the model M: the joint law of (S, X0, X) has a density g that is
-- symmetric in the bidder signals, affiliated, and positive and continuous exactly on a product
-- of intervals.
private structure SellerSignal {Ω : Type*} [MeasurableSpace Ω] {m k : ℕ}
    (M : AffiliatedModel Ω m k) where
  -- The seller's signal.
  X0 : Ω → ℝ
  -- The joint density of (S, X0, X).
  g : (Fin m ⊕ Option (Fin (k + 1)) → ℝ) → ℝ
  measurable_joint : Measurable
    (fun ω => Sum.elim (M.S ω) (fun o => Option.elim o (X0 ω) (fun i => M.X i ω)))
  law_eq : M.P.map
      (fun ω => Sum.elim (M.S ω) (fun o => Option.elim o (X0 ω) (fun i => M.X i ω))) =
    MeasureTheory.volume.withDensity (fun z => ENNReal.ofReal (g z))
  affiliated : ∀ z z', g z * g z' ≤ g (z ⊔ z') * g (z ⊓ z')
  symmetric : ∀ (σ : Equiv.Perm (Fin (k + 1))) z,
    g (fun j => z (Sum.map id (Option.map σ) j)) = g z
  support_box : ∃ lo hi : Fin m ⊕ Option (Fin (k + 1)) → ℝ, (∀ j, lo j < hi j) ∧
    (∀ z, 0 < g z ↔ ∀ j, z j ∈ Set.Icc (lo j) (hi j)) ∧
    ContinuousOn g {z | ∀ j, z j ∈ Set.Icc (lo j) (hi j)}

namespace AffiliatedModel

variable {Ω : Type*} [MeasurableSpace Ω] {m k : ℕ}

-- Value to bidder i, Vᵢ = u(S, Xᵢ, (Xⱼ)_{j ≠ i}).
private noncomputable def value (M : AffiliatedModel Ω m k) (i : Fin (k + 1)) (ω : Ω) : ℝ :=
  M.u (M.S ω) (M.X i ω) (fun j => M.X (i.succAbove j) ω)

-- Highest rival signal Y₁ = max_{j ≠ 0} Xⱼ of bidder 0.
private noncomputable def maxRival (M : AffiliatedModel Ω m k) (ω : Ω) : ℝ :=
  ⨆ j : {j : Fin (k + 1) // j ≠ 0}, M.X j ω

-- v(x, y) = E[V₁ | X₁ = x, Y₁ = y], characterized on rectangles: E[V₁; X₁ ∈ (a, b], Y₁ ∈ (c,
-- d]] = E[v(X₁, Y₁); X₁ ∈ (a, b], Y₁ ∈ (c, d]].
private def IsConditionalValue (M : AffiliatedModel Ω m k) (v : ℝ → ℝ → ℝ) : Prop :=
  ∀ a b c d : ℝ, MeasureTheory.integral
      (M.P.restrict {ω | M.X 0 ω ∈ Set.Ioc a b ∧ M.maxRival ω ∈ Set.Ioc c d}) (M.value 0) =
    MeasureTheory.integral
      (M.P.restrict {ω | M.X 0 ω ∈ Set.Ioc a b ∧ M.maxRival ω ∈ Set.Ioc c d})
      (fun ω => v (M.X 0 ω) (M.maxRival ω))

end AffiliatedModel

-- Bidding strategy s n x r D: the planned exit (or bid) of a bidder with signal x after the
-- public announcement r, once n rivals have dropped out at the prices D (newest first). Sealed-
-- bid and Dutch formats use s 0 x r [].
private abbrev Strategy : Type := ℕ → ℝ → ℝ → List ℝ → ℝ

-- Auction formats.
private inductive Format
  -- The first-price sealed-bid auction.
  | firstPrice
  -- The Dutch auction: the price falls until a bidder stops it, so the bidder with the highest
  -- stopping price s 0 x r [] wins and pays that price.
  | dutch
  -- The second-price sealed-bid auction.
  | secondPrice
  -- The English (button) auction.
  | english

open Classical in
-- One English-auction exit: among the active bidders, one with the lowest planned exit price
-- (at least the last exit price) drops out at that price.
private noncomputable def englishStep {k : ℕ} (plan : Fin (k + 1) → ℕ → List ℝ → ℝ) :
    Finset (Fin (k + 1)) × List ℝ → Finset (Fin (k + 1)) × List ℝ := fun st =>
  if h : st.1.Nonempty then
    (st.1.erase (Classical.epsilon (fun j => j ∈ st.1 ∧ max (plan j st.2.length st.2)
        (st.2.headD 0) = st.1.inf' h (fun l => max (plan l st.2.length st.2) (st.2.headD 0)))),
      st.1.inf' h (fun l => max (plan l st.2.length st.2) (st.2.headD 0)) :: st.2)
  else st

open Classical in
-- Allocation and payment of bidder i in a format, given the profile, the signals x and the
-- announcement r. Sealed bids and Dutch stopping prices split ties equally; the first price and
-- the Dutch auction charge the winner's own bid or stopping price, the second price the highest
-- rival bid; the English auction runs k exits and charges the last exit price to the remaining
-- bidder.
private noncomputable def outcome {k : ℕ} (F : Format) (s : Fin (k + 1) → Strategy)
    (x : Fin (k + 1) → ℝ) (r : ℝ) (i : Fin (k + 1)) : ℝ × ℝ :=
  match F with
  | .english =>
    let fin := (englishStep (fun j n D => s j n (x j) r D))^[k] (Finset.univ, [])
    if i ∈ fin.1 then (1, fin.2.headD 0) else (0, 0)
  | .firstPrice =>
    let w := Finset.univ.filter (fun j => ∀ l, s l 0 (x l) r [] ≤ s j 0 (x j) r [])
    if i ∈ w then (1 / w.card, s i 0 (x i) r [] / w.card) else (0, 0)
  | .dutch =>
    let w := Finset.univ.filter (fun j => ∀ l, s l 0 (x l) r [] ≤ s j 0 (x j) r [])
    if i ∈ w then (1 / w.card, s i 0 (x i) r [] / w.card) else (0, 0)
  | .secondPrice =>
    let w := Finset.univ.filter (fun j => ∀ l, s l 0 (x l) r [] ≤ s j 0 (x j) r [])
    if i ∈ w then (1 / w.card, (⨆ j : {j // j ≠ i}, s j 0 (x j) r []) / w.card) else (0, 0)

namespace AffiliatedModel

variable {Ω : Type*} [MeasurableSpace Ω] {m k : ℕ}

-- Expected payoff of bidder i when the public announcement is the random variable r.
private noncomputable def expectedPayoff (M : AffiliatedModel Ω m k) (F : Format) (r : Ω → ℝ)
    (s : Fin (k + 1) → Strategy) (i : Fin (k + 1)) : ℝ :=
  MeasureTheory.integral M.P (fun ω =>
    (outcome F s (fun j => M.X j ω) (r ω) i).1 * M.value i ω -
      (outcome F s (fun j => M.X j ω) (r ω) i).2)

-- Expected selling price (expected revenue).
private noncomputable def expectedPrice (M : AffiliatedModel Ω m k) (F : Format) (r : Ω → ℝ)
    (s : Fin (k + 1) → Strategy) : ℝ :=
  MeasureTheory.integral M.P (fun ω => ∑ i, (outcome F s (fun j => M.X j ω) (r ω) i).2)

-- Regular profile: measurable strategies whose payoffs and price are integrable.
private def IsRegularProfile (M : AffiliatedModel Ω m k) (F : Format) (r : Ω → ℝ)
    (s : Fin (k + 1) → Strategy) : Prop :=
  (∀ j n D, Measurable (fun q : ℝ × ℝ => s j n q.1 q.2 D)) ∧
    (∀ i, MeasureTheory.Integrable (fun ω =>
      (outcome F s (fun j => M.X j ω) (r ω) i).1 * M.value i ω -
        (outcome F s (fun j => M.X j ω) (r ω) i).2) M.P) ∧
    MeasureTheory.Integrable (fun ω => ∑ i, (outcome F s (fun j => M.X j ω) (r ω) i).2) M.P

-- Symmetric equilibrium in nondecreasing strategies: every bidder uses b, b is nondecreasing in
-- the signal, the profile is regular, and no bidder gains by any regular unilateral deviation.
private def IsSymmetricEquilibrium (M : AffiliatedModel Ω m k) (F : Format) (r : Ω → ℝ)
    (b : Strategy) : Prop :=
  (∀ n r' D, Monotone (fun x => b n x r' D)) ∧ M.IsRegularProfile F r (fun _ => b) ∧
    ∀ i (b' : Strategy), M.IsRegularProfile F r (Function.update (fun _ => b) i b') →
      M.expectedPayoff F r (Function.update (fun _ => b) i b') i ≤
        M.expectedPayoff F r (fun _ => b) i

end AffiliatedModel

open AffiliatedModel in
/-- **Milgrom–Weber linkage principle and auction revenue ranking.**

On a probability space, let $S\in\mathbb{R}^m$ collect hidden variables and let $X_1,\dots,X_n$,
$n\ge 2$, be the bidders' real signals. The value of the object to bidder $i$ is
$V_i=u(S,X_i,(X_j)_{j\ne i})$, where $u$ is symmetric in its last $n-1$ arguments, nonnegative,
continuous and nondecreasing in all arguments, and each $V_i$ is integrable. The law of
$(S,X_1,\dots,X_n)$ has a density $f$ with respect to Lebesgue measure that is symmetric in the
signals, affiliated, that is $f(z)f(z')\le f(z\vee z')f(z\wedge z')$ for all $z,z'$ (componentwise
maximum and minimum), positive exactly on a product of compact intervals with nonempty interior,
and continuous there. A seller's signal is a real random variable $X_0$ such that
$(S,X_0,X_1,\dots,X_n)$ has a density with the same four properties (symmetric in
$X_1,\dots,X_n$). Before bidding the seller publicly announces a real random variable $r$. A
bidding strategy $b$ gives a bidder's planned exit price or bid as a function of the number of
rivals that have dropped out, her signal $x$, the announcement and the list of drop-out prices
so far; the sealed-bid and Dutch formats use the planned bid $b(x)$ before any drop-out. In the
first-price, second-price and Dutch formats the bidders with the highest bid win with equal
probability; the winner pays her own bid in the first-price and Dutch formats and the highest
rival bid in the second-price format. In the English format, $n-1$ times an active bidder with
the lowest planned exit price, at least the last exit price, drops out at that price, and the
remaining bidder wins and pays the last exit price. A bidder's payoff is her probability of
winning times her value minus her payment, and the expected price is the expected sum of the
payments. A symmetric equilibrium in nondecreasing strategies, for a given format and
announcement, is a strategy $b$ used by every bidder that is nondecreasing in the signal, is
measurable in the signal and the announcement for each fixed number of drop-outs and list of
drop-out prices, and gives integrable payoffs and price, and from which no bidder gains in
expected payoff by any unilateral deviation that keeps these measurability and integrability
properties. Let $Y_1=\max_{j\ne 1}X_j$. Assume that $\underline x<\bar x$, that every signal lies
in $[\underline x,\bar x]$ almost surely and every point of $[\underline x,\bar x]$ lies in the
support of every signal, and that $v$ is a version of
$v(x,y)=\mathbb{E}[V_1\mid X_1=x,Y_1=y]$, determined by
$\mathbb{E}[V_1;X_1\in(a,b],Y_1\in(c,d]]=\mathbb{E}[v(X_1,Y_1);X_1\in(a,b],Y_1\in(c,d]]$ for all
reals $a,b,c,d$, that is continuous on $[\underline x,\bar x]^2$ and strictly increasing in $x$ on
$[\underline x,\bar x]$ for every $y\in[\underline x,\bar x]$. Then the following hold, without
announcement (the announcement $r=0$) in items 1 and 2.

1. (Equilibria.) The first-price, second-price and English formats have symmetric equilibria in
   nondecreasing strategies, and the second-price format has one whose bid is $v(x,x)$ for every
   signal $x\in[\underline x,\bar x]$.
2. (Revenue ranking.) There are such equilibria of the first-price, second-price and English
   formats, the second-price one bidding $v(x,x)$ on $[\underline x,\bar x]$, whose expected
   prices satisfy first-price $\le$ second-price $\le$ English.
3. (Dutch and first-price.) For every strategy profile, signals, announcement and bidder, the
   Dutch and the first-price formats give the same probability of winning and the same payment.
4. (Linkage and revelation.) For every seller's signal $X_0$ and every format, there are
   symmetric equilibria in nondecreasing strategies without announcement and with announcement
   $X_0$ whose expected prices satisfy without $\le$ with; and there is a symmetric equilibrium
   with announcement $X_0$ whose expected price is at least that of every symmetric equilibrium
   under the announcement $\varphi(X_0)$, for every measurable
   $\varphi\colon\mathbb{R}\to\mathbb{R}$.

Source: Paul R. Milgrom and Robert J. Weber, *A Theory of Auctions and Competitive Bidding*,
*Econometrica* 50(5):1089–1122, 1982, https://doi.org/10.2307/1911865, Section 1, p. 1090, and
Section 2.3, p. 1095 (strategic equivalence of the Dutch and first-price auctions); Section 4,
Theorem 6, p. 1100, Theorem 8, p. 1102, and Theorem 9, p. 1103 (second-price auction); Section 5,
Theorems 10 and 11, p. 1105, and Theorems 12 and 13, p. 1106 (English auction); Section 6,
Theorem 14, p. 1107, Theorems 15 and 16, p. 1109, and Theorem 17, p. 1110 (first-price auction).
-/
public theorem_wanted milgrom_weber_linkage_principle {Ω : Type*} [MeasurableSpace Ω]
    (m k : ℕ) (M : AffiliatedModel Ω m k) (v : ℝ → ℝ → ℝ) (xlo xhi : ℝ) :
    1 ≤ k → xlo < xhi → (∀ i, ∀ᶠ ω in MeasureTheory.ae M.P, M.X i ω ∈ Set.Icc xlo xhi) →
    (∀ i, ∀ x ∈ Set.Icc xlo xhi, ∀ ε : ℝ, 0 < ε → 0 < M.P {ω | |M.X i ω - x| < ε}) →
    M.IsConditionalValue v →
    ContinuousOn (Function.uncurry v) (Set.Icc xlo xhi ×ˢ Set.Icc xlo xhi) →
    (∀ y ∈ Set.Icc xlo xhi, StrictMonoOn (fun x => v x y) (Set.Icc xlo xhi)) →
    ((∃ b, M.IsSymmetricEquilibrium Format.firstPrice (fun _ => 0) b) ∧
      (∃ b, M.IsSymmetricEquilibrium Format.secondPrice (fun _ => 0) b ∧
        ∀ x ∈ Set.Icc xlo xhi, ∀ r, b 0 x r [] = v x x) ∧
      ∃ b, M.IsSymmetricEquilibrium Format.english (fun _ => 0) b) ∧
    (∃ bF bS bE, M.IsSymmetricEquilibrium Format.firstPrice (fun _ => 0) bF ∧
      M.IsSymmetricEquilibrium Format.secondPrice (fun _ => 0) bS ∧
      (∀ x ∈ Set.Icc xlo xhi, ∀ r, bS 0 x r [] = v x x) ∧
      M.IsSymmetricEquilibrium Format.english (fun _ => 0) bE ∧
      M.expectedPrice Format.firstPrice (fun _ => 0) (fun _ => bF) ≤
        M.expectedPrice Format.secondPrice (fun _ => 0) (fun _ => bS) ∧
      M.expectedPrice Format.secondPrice (fun _ => 0) (fun _ => bS) ≤
        M.expectedPrice Format.english (fun _ => 0) (fun _ => bE)) ∧
    (∀ (s : Fin (k + 1) → Strategy) (x : Fin (k + 1) → ℝ) (r : ℝ) (i : Fin (k + 1)),
      outcome Format.dutch s x r i = outcome Format.firstPrice s x r i) ∧
    ∀ (sig : SellerSignal M) (F : Format),
      (∃ b0 b1, M.IsSymmetricEquilibrium F (fun _ => 0) b0 ∧
        M.IsSymmetricEquilibrium F sig.X0 b1 ∧
        M.expectedPrice F (fun _ => 0) (fun _ => b0) ≤ M.expectedPrice F sig.X0 (fun _ => b1)) ∧
      ∃ b1, M.IsSymmetricEquilibrium F sig.X0 b1 ∧ ∀ (φ : ℝ → ℝ) (b : Strategy), Measurable φ →
        M.IsSymmetricEquilibrium F (fun ω => φ (sig.X0 ω)) b →
          M.expectedPrice F (fun ω => φ (sig.X0 ω)) (fun _ => b) ≤
            M.expectedPrice F sig.X0 (fun _ => b1)

/-! ## Linear contracts under Brownian moral hazard -/

-- Standard d-dimensional Brownian motion with respect to filt under P: adapted, continuous
-- paths from 0, and for s ≤ t, every E ∈ filt s and u ∈ ℝᵈ, E[1_E cos(u · (W_t - W_s))] = P(E)
-- exp(-|u|² (t - s) / 2) and the sine moment vanishes, i.e. increments are independent of the
-- past and Gaussian N(0, (t - s) I).
private def IsStandardBrownian {Ω : Type*} [m0 : MeasurableSpace Ω] {d : ℕ}
    (filt : MeasureTheory.Filtration ℝ m0) (P : MeasureTheory.Measure Ω)
    (W : ℝ → Ω → Fin d → ℝ) : Prop :=
  (∀ t ∈ Set.Icc (0 : ℝ) 1, @Measurable Ω (Fin d → ℝ) (filt t) _ (W t)) ∧
    (∀ ω, W 0 ω = 0) ∧ (∀ ω, ContinuousOn (fun t => W t ω) (Set.Icc 0 1)) ∧
    ∀ s t, 0 ≤ s → s ≤ t → t ≤ 1 → ∀ (u : Fin d → ℝ) (E : Set Ω),
      @MeasurableSet Ω (filt s) E →
      MeasureTheory.integral (P.restrict E)
          (fun ω => Real.cos (dotProduct u (W t ω - W s ω))) =
        (P E).toReal * Real.exp (-(dotProduct u u * (t - s)) / 2) ∧
      MeasureTheory.integral (P.restrict E)
          (fun ω => Real.sin (dotProduct u (W t ω - W s ω))) = 0

-- Progressive measurability on [0, 1] with respect to filt: for every t ∈ [0, 1], (s, ω) ↦ X s
-- ω is ℬ([0, t]) ⊗ filt t-measurable on [0, t] × Ω.
private def ProgMeasurable {Ω β : Type*} [m0 : MeasurableSpace Ω] [MeasurableSpace β]
    (filt : MeasureTheory.Filtration ℝ m0) (X : ℝ → Ω → β) : Prop :=
  ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
    @Measurable (Set.Icc (0 : ℝ) t × Ω) β (@Prod.instMeasurableSpace _ _ _ (filt t)) _
      (fun p => X p.1.1 p.2)

-- Brownian agency model (weak formulation). The observed account process X on [0, 1] generates
-- the filtration filt (filt t = σ(X s : 0 ≤ s ≤ t)); each admissible drift μ (progressively
-- measurable, with values in the compact convex set A with nonempty interior) induces a
-- probability law law μ under which X_t = ∫₀ᵗ μ_s ds + Σ W_t for a standard Brownian motion W
-- and a nonsingular matrix Σ. The flow cost c is strictly convex and C¹; the agent has CARA
-- coefficient r > 0 over the wage net of total effort cost and reservation wage wbar; the
-- principal values benefit · X₁ - w with CARA coefficient R ≥ 0 (R = 0: risk neutral).
private structure BrownianAgencyModel (Ω : Type*) [m0 : MeasurableSpace Ω] (d : ℕ) where
  -- The observation filtration.
  filt : MeasureTheory.Filtration ℝ m0
  -- The account process.
  X : ℝ → Ω → Fin d → ℝ
  X_zero : ∀ ω, X 0 ω = 0
  X_adapted : MeasureTheory.Adapted filt X
  filt_eq : ∀ t, filt t = ⨆ (s : ℝ) (_ : 0 ≤ s ∧ s ≤ t), MeasurableSpace.comap (X s) inferInstance
  -- The volatility matrix.
  Sig : Matrix (Fin d) (Fin d) ℝ
  Sig_det : Sig.det ≠ 0
  -- The drift set.
  A : Set (Fin d → ℝ)
  A_compact : IsCompact A
  A_convex : Convex ℝ A
  A_interior : (interior A).Nonempty
  -- The flow cost of effort.
  c : (Fin d → ℝ) → ℝ
  c_strictConvex : StrictConvexOn ℝ A c
  c_contDiff : ContDiff ℝ 1 c
  -- The agent's absolute risk aversion.
  r : ℝ
  r_pos : 0 < r
  -- The reservation wage.
  wbar : ℝ
  -- The principal's absolute risk aversion (0: risk neutral).
  R : ℝ
  R_nonneg : 0 ≤ R
  -- The principal's value of the terminal accounts.
  benefit : Fin d → ℝ
  -- The law of output paths induced by a drift process.
  law : (ℝ → Ω → Fin d → ℝ) → MeasureTheory.Measure Ω
  law_spec : ∀ μ : ℝ → Ω → Fin d → ℝ, ProgMeasurable filt μ →
    (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ ω, μ t ω ∈ A) →
    MeasureTheory.IsProbabilityMeasure (law μ) ∧ ∃ W, IsStandardBrownian filt (law μ) W ∧
      ∀ᶠ ω in MeasureTheory.ae (law μ), ∀ t ∈ Set.Icc (0 : ℝ) 1, X t ω =
        intervalIntegral (fun s => μ s ω) 0 t MeasureTheory.volume + Sig.mulVec (W t ω)

namespace BrownianAgencyModel

variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}

-- Admissible drift: progressively measurable for the observations and A-valued.
private def IsAdmissibleDrift (M : BrownianAgencyModel Ω d) (μ : ℝ → Ω → Fin d → ℝ) : Prop :=
  ProgMeasurable M.filt μ ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ ω, μ t ω ∈ M.A

-- Agent's expected utility E_μ[-exp(-r (w - ∫₀¹ c(μ_t) dt))].
private noncomputable def agentUtility (M : BrownianAgencyModel Ω d) (w : Ω → ℝ)
    (μ : ℝ → Ω → Fin d → ℝ) : ℝ :=
  MeasureTheory.integral (M.law μ) (fun ω =>
    -Real.exp (-(M.r * (w ω - intervalIntegral (fun t => M.c (μ t ω)) 0 1
      MeasureTheory.volume))))

open Classical in
-- Principal's expected utility of benefit · X₁ - w: linear if R = 0, CARA -exp(-R y) otherwise.
private noncomputable def principalUtility (M : BrownianAgencyModel Ω d) (w : Ω → ℝ)
    (μ : ℝ → Ω → Fin d → ℝ) : ℝ :=
  MeasureTheory.integral (M.law μ) (fun ω =>
    if M.R = 0 then dotProduct M.benefit (M.X 1 ω) - w ω
    else -Real.exp (-(M.R * (dotProduct M.benefit (M.X 1 ω) - w ω))))

-- Total effort cost ∫₀¹ c(μ_t) dt along a path.
private noncomputable def effortCost (M : BrownianAgencyModel Ω d) (μ : ℝ → Ω → Fin d → ℝ) (ω : Ω) :
    ℝ :=
  intervalIntegral (fun t => M.c (μ t ω)) 0 1 MeasureTheory.volume

open Classical in
-- Implementable contract: the wage is a measurable function of the path on [0, 1], the agent's
-- exponential utility and the principal's utility are integrable, the drift is optimal among
-- admissible drifts with integrable utility, and the agent accepts.
private def IsImplementable (M : BrownianAgencyModel Ω d) (w : Ω → ℝ) (μ : ℝ → Ω → Fin d → ℝ) :
    Prop :=
  @MeasureTheory.StronglyMeasurable Ω ℝ _ (M.filt 1) w ∧ M.IsAdmissibleDrift μ ∧
    MeasureTheory.Integrable (fun ω => Real.exp (-(M.r * (w ω - M.effortCost μ ω))))
      (M.law μ) ∧
    MeasureTheory.Integrable (fun ω => if M.R = 0 then dotProduct M.benefit (M.X 1 ω) - w ω
      else -Real.exp (-(M.R * (dotProduct M.benefit (M.X 1 ω) - w ω)))) (M.law μ) ∧
    (∀ μ', M.IsAdmissibleDrift μ' →
      MeasureTheory.Integrable (fun ω => Real.exp (-(M.r * (w ω - M.effortCost μ' ω))))
        (M.law μ') →
      M.agentUtility w μ' ≤ M.agentUtility w μ) ∧
    -Real.exp (-(M.r * M.wbar)) ≤ M.agentUtility w μ

-- Optimal contract: implementable and maximizing the principal's expected utility among
-- implementable pairs.
private def IsOptimalContract (M : BrownianAgencyModel Ω d) (w : Ω → ℝ) (μ : ℝ → Ω → Fin d → ℝ) :
    Prop :=
  M.IsImplementable w μ ∧ ∀ w' μ', M.IsImplementable w' μ' →
    M.principalUtility w' μ' ≤ M.principalUtility w μ

end BrownianAgencyModel

open BrownianAgencyModel in
/-- **Holmström–Milgrom linear contracts under Brownian moral hazard.**

A Brownian agency model in dimension $d$ consists of the following data on a measurable space
$\Omega$. An account process $X_t\in\mathbb{R}^d$, $t\in[0,1]$, with $X_0=0$, generates the
filtration $(\mathcal{F}_t)$, where $\mathcal{F}_t$ is the $\sigma$-algebra generated by the
$X_s$ with $0\le s\le t$. The volatility matrix $\Sigma\in\mathbb{R}^{d\times d}$ is nonsingular,
the drift set $A\subseteq\mathbb{R}^d$ is compact and convex with nonempty interior, and the flow
cost $c\colon\mathbb{R}^d\to\mathbb{R}$ is continuously differentiable and strictly convex on
$A$. The agent has constant absolute risk aversion $r>0$ and reservation wage $\bar w$; the
principal values $b\cdot X_1-w$, for a vector $b\in\mathbb{R}^d$, with constant absolute risk
aversion $R\ge 0$, where $R=0$ means risk neutrality. An admissible drift is an
$A$-valued process $\mu$ that is progressively measurable for $(\mathcal{F}_t)$. To every
admissible drift is attached a probability measure $P^\mu$ on $\Omega$ under which there is a
standard $d$-dimensional Brownian motion $W$ for $(\mathcal{F}_t)$, meaning that $W$ is adapted
with continuous paths from $W_0=0$ and, for $0\le s\le t\le 1$, $E\in\mathcal{F}_s$ and
$u\in\mathbb{R}^d$, $\mathbb{E}[1_E\cos(u\cdot(W_t-W_s))]=P^\mu(E)e^{-\lvert u\rvert^2(t-s)/2}$ and
$\mathbb{E}[1_E\sin(u\cdot(W_t-W_s))]=0$, with $X_t=\int_0^t\mu_s\,ds+\Sigma W_t$ for all
$t\in[0,1]$ almost surely. For a wage $w$ and an admissible drift $\mu$ the agent's expected
utility is $\mathbb{E}^{\mu}[-\exp(-r(w-\int_0^1c(\mu_t)\,dt))]$, and the principal's is
$\mathbb{E}^{\mu}[b\cdot X_1-w]$ if $R=0$ and $\mathbb{E}^{\mu}[-\exp(-R(b\cdot X_1-w))]$ if
$R>0$. A pair $(w,\mu)$ is implementable if $w$ is $\mathcal{F}_1$-measurable, $\mu$ is
admissible, the agent's exponential term and the principal's utility are integrable under
$P^\mu$, no admissible drift with integrable exponential term gives the agent a higher expected
utility, and the agent's expected utility is at least $-e^{-r\bar w}$. It is an optimal contract
if it is implementable and no implementable pair gives the principal a higher expected utility.

Holmström and Milgrom (1987, Section 4 and Section 5; not read; unverified) state that in the
Brownian model the optimal scheme is linear in the end-of-period account balances, and give explicit
solutions of the one-dimensional model.

The statement to prove here:

1. (Linearity.) In every Brownian agency model, in every dimension $d$, there are
   $\alpha\in\mathbb{R}$, $\beta\in\mathbb{R}^d$ and $m\in A$ such that the wage
   $\alpha+\beta\cdot X_1$ together with the constant drift $m$ is an optimal contract.
2. (The static normal problem.) Let $d=1$, $b=1$ and $\sigma=\Sigma_{11}$, and suppose that the
   wage $\alpha+\beta X_1$ together with a constant drift $m$ in the interior of $A$ is an
   optimal contract. Then $m$ maximizes
   $$m'-c(m')-\frac{\sigma^2}{2}\bigl(r\,c'(m')^2+R\,(1-c'(m'))^2\bigr)$$
   over $m'\in A$, and $\beta=c'(m)$, where $c'$ is the derivative of $c$.

Source: Bengt Holmström and Paul Milgrom, *Aggregation and Linearity in the Provision of
Intertemporal Incentives*, *Econometrica* 55(2):303–328, 1987, https://doi.org/10.2307/1913238,
Section 4 (the Brownian model, whose optimal scheme is linear in the end-of-period account
balances) and Section 5 (explicit solutions of the one-dimensional model) (not read; unverified).
-/
public theorem_wanted holmstrom_milgrom_linear_contracts (Ω : Type*) [MeasurableSpace Ω] :
    (∀ (d : ℕ) (M : BrownianAgencyModel Ω d), ∃ (α : ℝ) (β : Fin d → ℝ) (m : Fin d → ℝ),
      m ∈ M.A ∧ M.IsOptimalContract (fun ω => α + dotProduct β (M.X 1 ω)) (fun _ _ => m)) ∧
    ∀ (M : BrownianAgencyModel Ω 1) (α β : ℝ) (m : ℝ), M.benefit = (fun _ => 1) →
      (fun _ => m) ∈ interior M.A →
      M.IsOptimalContract (fun ω => α + β * M.X 1 ω 0) (fun _ _ => fun _ => m) →
      (∀ m' : ℝ, (fun _ => m') ∈ M.A →
        m' - M.c (fun _ => m') - M.Sig 0 0 ^ 2 / 2 *
            (M.r * deriv (fun t => M.c (fun _ => t)) m' ^ 2 +
              M.R * (1 - deriv (fun t => M.c (fun _ => t)) m') ^ 2) ≤
          m - M.c (fun _ => m) - M.Sig 0 0 ^ 2 / 2 *
            (M.r * deriv (fun t => M.c (fun _ => t)) m ^ 2 +
              M.R * (1 - deriv (fun t => M.c (fun _ => t)) m) ^ 2)) ∧
      β = deriv (fun t => M.c (fun _ => t)) m

end WantedExt.Economics.AffiliatedAuctionsLinkageWanted
