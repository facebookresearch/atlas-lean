/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Algebra.Order.Interval.Finset.SuccPred
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Introgression of a multilocus deleterious block

A recipient species receives migrants from a donor species fixed for a block of `L` equally spaced
loci, each carrying an allele that is deleterious in the recipient. Under rare introgression and
weak selection, recombination and migration, Fraïsse and Sachdeva write the frequency `P(y, t)` of
introgressed fragments carrying `y` consecutive deleterious alleles as the solution of

`∂P(y, t)/∂t = -[s y + c (y - 1)] P(y) + 2 c ∑_{y' = y + 1}^{L} P(y') + m δ_{y, L}`,

with sex-averaged parameters: `(x_F + x_M) / 2` for an autosomal block and `(2 x_F + x_M) / 3`
for an X-linked one, whose recombination rate is `2 c_F / 3` as it does not recombine in males.

## Main definitions

* `blockRate L s c m P y`: the right side of the equation at `y`.
* `IsBlockSolution L s c m P`: `P(y, t)` solves the equation for `1 ≤ y ≤ L` (`HasDerivAt` in `t`).
* `IsBlockEquilibrium L s c m P`: the right side vanishes for `1 ≤ y ≤ L`.
* `blockEquilibrium L s c m`: the explicit equilibrium `P*`.
* `meanFrequency L P`: the mean frequency `∑_{y=1}^{L} y P(y) / L` of deleterious alleles.
* `autosomalParameter`, `xLinkedParameter`: the sex-averaged parameters.

## Main results

* `isBlockEquilibrium_iff`: for `s > 0`, `c ≥ 0` and `L ≥ 1`, the equilibria are the constant
  solutions, and `P` is an equilibrium iff `P(L) = m / (s L + c (L - 1))` and
  `[s y + c (y - 1)] P(y) = 2 c ∑_{y' > y} P(y')` for `y < L`.
* `isBlockEquilibrium_iff_eq`: for `s > 0` and `c ≥ 0` the equilibrium is unique and equals `P*`.
* `blockEquilibrium_eq`: for `s, c > 0`, `P*` in terms of `m / s` and `θ = s / c`, so that it
  depends on the parameters only through `m / s` and `θ`.
* `xLinkedCoupling_eq`: with the same parameters in both sexes, `θ_X = (3/2) θ_A`.
* `meanFrequency_blockEquilibrium_self`: at `θ = 1`,
  `p̄ = (m / (s L)) ∑_{y=1}^{L} 1 / (2 y - 1) = (m / (2 S)) (γ + log (4 L) + ε_L)` with `S = s L`
  and `ε_L → 0`.

## Implementation notes

The source takes positive, small parameters (`s L, c L, m ≪ 1`). The definitions take any real
parameters and any frequencies; the results state the signs they need. Frequencies are indexed by
`y : ℕ` and only `1 ≤ y ≤ L` enter the equation, its solutions and equilibria.

Three statements of the source are not formalized here: the large-`L` regimes
`p̄ ∼ (m / S) L^(1 - 2θ)` for `θ ≪ 1` and `p̄ ∼ (m / S) (1 + 1/θ)` for `θ ≫ 1`, which the source
gives as approximations (its equation (2)); the derivation of the X-linked equation from the
dynamics of females and males at leading order, with `P_F = 2 P_X` and `P_M = P_X` (its
equations (3a)–(3b) and its Appendix A, which was not read); and the qualitative consequence that
X-linked alleles introgress less. The `θ = 1` regime is stated exactly: the tail sums
`∑_{y' ≥ y} P*(y')` equal `m / (s (2 y - 1))`, and `∑_{y=1}^{L} 1 / (2 y - 1)` is
`H_{2L} - H_L / 2` in harmonic numbers.

## References

* C. Fraïsse and H. Sachdeva, *The rates of introgression and barriers to genetic exchange between
  hybridizing species: sex chromosomes vs autosomes*, Genetics 217 (2021) iyaa025, read in the
  version on PubMed Central (PMC8045713): Model and methods; section "Introgression of multilocus
  deleterious blocks", equations (1)–(4); Table 2.
-/

@[expose] public section

set_option autoImplicit false

open Finset Filter Topology Real

namespace Domains.Biology.PopulationGenetics.IntrogressionBlock

/-- **Right side of the block-frequency equation.** Let $L \in \mathbb{N}$ be the number of loci of
a block, let $s$, $c$ and $m$ be real numbers, the selective effect per deleterious allele, the
recombination rate between adjacent loci and the migration rate, and let
$P = (P(y))_{y \in \mathbb{N}}$ be real numbers, $P(y)$ the frequency of introgressed fragments of
the block that carry $y$ consecutive deleterious alleles. The right side of the block-frequency
equation at $y$ is

$$-\bigl[s y + c (y - 1)\bigr] P(y) + 2 c \sum_{y' = y + 1}^{L} P(y') + m\, \delta_{y, L},$$

where $\delta_{y, L}$ is $1$ if $y = L$ and $0$ otherwise.

Source: introduced here, for the right side of equation (1) of C. Fraïsse and H. Sachdeva, *The
rates of introgression and barriers to genetic exchange between hybridizing species: sex chromosomes
vs autosomes*, Genetics 217 (2021) iyaa025, read in the version on PubMed Central (PMC8045713)
(section "Autosomal introgression", equation (1)), which is stated there for $1 \le y \le L$, with
the sex-averaged autosomal parameters $s_A$, $c_A$ and $m_A$, for rare introgressed blocks (almost
every individual carries at most one fragment of the block) and for $sL, cL, m \ll 1$, and in the
same form, with the X-linked parameters, as equation (3a) (section "X-linked introgression"). -/
def blockRate (L : ℕ) (s c m : ℝ) (P : ℕ → ℝ) (y : ℕ) : ℝ :=
  -(s * y + c * ((y : ℝ) - 1)) * P y + 2 * c * ∑ y' ∈ Ioc y L, P y' + if y = L then m else 0

/-- **Solution of the block-frequency equation.** Let $L \in \mathbb{N}$ be the number of loci of a
block, let $s$, $c$ and $m$ be real numbers, the selective effect per deleterious allele, the
recombination rate between adjacent loci and the migration rate, and let $P(y, t)$ be real numbers,
for $y \in \mathbb{N}$ and $t \in \mathbb{R}$. Then $P$ solves the block-frequency equation if, for
every time $t$ and every $1 \le y \le L$, the function $t \mapsto P(y, t)$ has at $t$ the derivative

$$\frac{\partial P(y, t)}{\partial t} = -\bigl[s y + c (y - 1)\bigr] P(y, t)
+ 2 c \sum_{y' = y + 1}^{L} P(y', t) + m\, \delta_{y, L},$$

where $\delta_{y, L}$ is $1$ if $y = L$ and $0$ otherwise.

Source: introduced here, for the dynamics of the block frequencies $P_A(y, t)$ of C. Fraïsse and H.
Sachdeva, *The rates of introgression and barriers to genetic exchange between hybridizing species:
sex chromosomes vs autosomes*, Genetics 217 (2021) iyaa025, read in the version on PubMed Central
(PMC8045713) (section "Autosomal introgression", equation (1)), which are stated there for the
sex-averaged autosomal parameters, for rare introgressed blocks (almost every individual carries at
most one fragment of the block) and for $sL, cL, m \ll 1$, and in the same form for an X-linked
block (equation (3a)). -/
def IsBlockSolution (L : ℕ) (s c m : ℝ) (P : ℝ → ℕ → ℝ) : Prop :=
  ∀ t : ℝ, ∀ y ∈ Icc 1 L, HasDerivAt (fun τ => P τ y) (blockRate L s c m (P t) y) t

/-- **Equilibrium of the block-frequency equation.** Let $L \in \mathbb{N}$ be the number of loci of
a block, let $s$, $c$ and $m$ be real numbers, the selective effect per deleterious allele, the
recombination rate between adjacent loci and the migration rate, and let
$P = (P(y))_{y \in \mathbb{N}}$ be real numbers. Then $P$ is an equilibrium of the block-frequency
equation if, for every $1 \le y \le L$,

$$-\bigl[s y + c (y - 1)\bigr] P(y) + 2 c \sum_{y' = y + 1}^{L} P(y') + m\, \delta_{y, L} = 0,$$

where $\delta_{y, L}$ is $1$ if $y = L$ and $0$ otherwise.

Source: introduced here, for the equilibrium of equation (1) of C. Fraïsse and H. Sachdeva, *The
rates of introgression and barriers to genetic exchange between hybridizing species: sex chromosomes
vs autosomes*, Genetics 217 (2021) iyaa025, read in the version on PubMed Central (PMC8045713)
(section "Autosomal introgression", the text after equation (1)), which is stated there for the
sex-averaged autosomal parameters, for rare introgressed blocks (almost every individual carries at
most one fragment of the block) and for $sL, cL, m \ll 1$, and in the same form for an X-linked
block (equation (3a)). -/
def IsBlockEquilibrium (L : ℕ) (s c m : ℝ) (P : ℕ → ℝ) : Prop :=
  ∀ y ∈ Icc 1 L, blockRate L s c m P y = 0

/-- **Explicit equilibrium block frequencies.** Let $L \in \mathbb{N}$ be the number of loci of a
block, let $s$, $c$ and $m$ be real numbers, the selective effect per deleterious allele, the
recombination rate between adjacent loci and the migration rate. The explicit equilibrium is
$P^*(L) = m / \bigl(sL + c(L - 1)\bigr)$ and, for $y \ne L$,

$$P^*(y) = \frac{2 c m \prod_{k = y + 1}^{L - 1} \bigl(s k + c (k + 1)\bigr)}
{\prod_{k = y}^{L} \bigl(s k + c (k - 1)\bigr)},$$

an empty product being $1$.

Source: introduced here, for the equilibrium block frequencies of C. Fraïsse and H. Sachdeva, *The
rates of introgression and barriers to genetic exchange between hybridizing species: sex chromosomes
vs autosomes*, Genetics 217 (2021) iyaa025, read in the version on PubMed Central (PMC8045713)
(section "X-linked introgression", equation (4)), which are stated there for $1 \le y \le L$, in
terms of $m/s$ and $\theta = s/c$, as the equilibrium of the X-linked equation (3a), which has the
form of equation (1). -/
noncomputable def blockEquilibrium (L : ℕ) (s c m : ℝ) (y : ℕ) : ℝ :=
  if y = L then m / (s * L + c * ((L : ℝ) - 1))
  else 2 * c * m * (∏ k ∈ Ioo y L, (s * k + c * ((k : ℝ) + 1))) /
    ∏ k ∈ Icc y L, (s * k + c * ((k : ℝ) - 1))

/-- **Mean frequency of deleterious alleles.** Let $L \in \mathbb{N}$ be the number of loci of a
block and let $P = (P(y))_{y \in \mathbb{N}}$ be real numbers, $P(y)$ the frequency of introgressed
fragments of the block that carry $y$ consecutive deleterious alleles. The mean frequency of
deleterious alleles over the loci of the block is

$$\bar p = \frac{1}{L} \sum_{y = 1}^{L} y\, P(y).$$

Source: introduced here, for the average equilibrium frequency $\bar p_A$ of deleterious alleles of
C. Fraïsse and H. Sachdeva, *The rates of introgression and barriers to genetic exchange between
hybridizing species: sex chromosomes vs autosomes*, Genetics 217 (2021) iyaa025, read in the version
on PubMed Central (PMC8045713) (section "Autosomal introgression", the text before equation (2)),
which is stated there for the equilibrium block frequencies. -/
noncomputable def meanFrequency (L : ℕ) (P : ℕ → ℝ) : ℝ :=
  (∑ y ∈ Icc 1 L, (y : ℝ) * P y) / L

/-- **Sex-averaged autosomal parameter.** For real numbers $x_F$ and $x_M$, values of a parameter in
females and in males, the sex-averaged autosomal parameter is $(x_F + x_M)/2$.

Source: introduced here, for the sex-averaged autosomal parameters $s_A = (s_F + s_M)/2$,
$c_A = (c_F + c_M)/2$ and $m_A = (m_F + m_M)/2$ of C. Fraïsse and H. Sachdeva, *The rates of
introgression and barriers to genetic exchange between hybridizing species: sex chromosomes vs
autosomes*, Genetics 217 (2021) iyaa025, read in the version on PubMed Central (PMC8045713) (Table
2), which are stated there for the heterozygous selective effects per deleterious allele, the
recombination rates between adjacent loci and the migration rates of females and males. -/
noncomputable def autosomalParameter (xF xM : ℝ) : ℝ := (xF + xM) / 2

/-- **Sex-averaged X-linked parameter.** For real numbers $x_F$ and $x_M$, values of a parameter in
females and in males, the sex-averaged X-linked parameter is $(2 x_F + x_M)/3$.

Source: introduced here, for the sex-averaged X-linked parameters $s_X = (2 s_F + s_M)/3$,
$m_X = (2 m_F + m_M)/3$ and $c_X = 2 c_F / 3$ of C. Fraïsse and H. Sachdeva, *The rates of
introgression and barriers to genetic exchange between hybridizing species: sex chromosomes vs
autosomes*, Genetics 217 (2021) iyaa025, read in the version on PubMed Central (PMC8045713) (Table
2), which are stated there for the heterozygous effect in females and hemizygous effect in males per
deleterious allele, the migration rates of females and males, and the recombination rate in females,
the block not recombining in males. -/
noncomputable def xLinkedParameter (xF xM : ℝ) : ℝ := (2 * xF + xM) / 3

/-- **Introgression of a multilocus deleterious block.** For $L \in \mathbb N$, let $P(y,t)$
be a real fragment frequency for each natural length $y$ and real time $t$. Take real selection
coefficients $s_F,s_M$, adjacent recombination rates $c_F,c_M$ and migration rates $m_F,m_M$ in
females and males. The leading-order model requires $L \ge 1$ and, for all $t$ and $1 \le y \le L$,

$$\frac{\partial P(y,t)}{\partial t} = -[s y + c(y-1)] P(y,t)
  + 2c \sum_{j=y+1}^L P(j,t) + m \mathbf{1}_{y=L}.$$

With no sex-specific trajectories the block is autosomal: $s,c,m$ are the arithmetic means of
the female and male parameters. With a pair of real trajectories $(P_F,P_M)$ the block is X-linked:
$s=(2s_F+s_M)/3$, $c=2c_F/3$ (no male recombination) and $m=(2m_F+m_M)/3$. At the same lengths and
times we require $P_F=2P$ and $P_M=P$, so $P=(P_F+P_M)/3$. Rarity and weak rates motivate the
approximation; this predicate imposes the equations, not bounds on the rates or frequencies.

Source: ATLAS roadmap, *Introgression of a multilocus deleterious block*, paragraphs
*Autosomal block* and *X-linked block*, for the two parameter choices and carrier split.
[C. Fraïsse and H. Sachdeva, *The rates of introgression and barriers to genetic exchange
between hybridizing species: sex chromosomes vs autosomes*, Genetics 217 (2021), iyaa025
(Model and methods, equations (1) and (3a)–(3b), Table 2)][fraisse2021introgression]
(not read; unverified). -/
def IsBlockIntrogression (L : ℕ) (sF sM cF cM mF mM : ℝ) (P : ℝ → ℕ → ℝ)
    (sexSpecific : Option ((ℝ → ℕ → ℝ) × (ℝ → ℕ → ℝ))) : Prop :=
  1 ≤ L ∧ match sexSpecific with
    | none => IsBlockSolution L (autosomalParameter sF sM) (autosomalParameter cF cM)
        (autosomalParameter mF mM) P
    | some (PF, PM) => IsBlockSolution L (xLinkedParameter sF sM) (xLinkedParameter cF 0)
        (xLinkedParameter mF mM) P ∧
        ∀ t : ℝ, ∀ y ∈ Icc 1 L, PF t y = 2 * P t y ∧ PM t y = P t y

variable {L : ℕ} {s c : ℝ}

private theorem lossRate_pos (hs : 0 < s) (hc : 0 ≤ c) {k : ℕ} (hk : 1 ≤ k) :
    0 < s * k + c * ((k : ℝ) - 1) := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h1 : s ≤ s * k := le_mul_of_one_le_right hs.le hk'
  have h2 : 0 ≤ c * ((k : ℝ) - 1) := mul_nonneg hc (by linarith)
  linarith

private theorem prod_lossRate_pos (hs : 0 < s) (hc : 0 ≤ c) {y : ℕ} (hy : 1 ≤ y) (L : ℕ) :
    0 < ∏ k ∈ Icc y L, (s * k + c * ((k : ℝ) - 1)) :=
  prod_pos fun _ hk => lossRate_pos hs hc (le_trans hy (mem_Icc.mp hk).1)

private theorem sum_Icc_blockEquilibrium (hs : 0 < s) (hc : 0 ≤ c) (m : ℝ) :
    ∀ d y : ℕ, y + d = L → 1 ≤ y →
      ∑ y' ∈ Icc y L, blockEquilibrium L s c m y' =
        m * (∏ k ∈ Ico y L, (s * k + c * ((k : ℝ) + 1))) /
          ∏ k ∈ Icc y L, (s * k + c * ((k : ℝ) - 1)) := by
  intro d
  induction d with
  | zero =>
    intro y hy _
    obtain rfl : y = L := by omega
    simp [blockEquilibrium]
  | succ d ih =>
    intro y hy hy1
    have hyL : y < L := by omega
    have h1 := ih (y + 1) (by omega) (by omega)
    have ha := lossRate_pos hs hc hy1
    have hA := prod_lossRate_pos hs hc (show 1 ≤ y + 1 by omega) L
    rw [Icc_eq_cons_Ioc hyL.le, sum_cons, prod_cons, ← Icc_add_one_left_eq_Ioc, h1,
      Ico_eq_cons_Ioo hyL, prod_cons, ← Ico_add_one_left_eq_Ioo, blockEquilibrium,
      ite_eq_right hyL.ne, ← Ico_add_one_left_eq_Ioo, Icc_eq_cons_Ioc hyL.le, prod_cons,
      ← Icc_add_one_left_eq_Ioc]
    field_simp
    ring

private theorem isBlockEquilibrium_blockEquilibrium (hs : 0 < s) (hc : 0 ≤ c) (m : ℝ) :
    IsBlockEquilibrium L s c m (blockEquilibrium L s c m) := by
  intro y hy
  obtain ⟨hy1, hyL⟩ := mem_Icc.mp hy
  have ha := lossRate_pos hs hc hy1
  rcases hyL.lt_or_eq with hlt | heq
  · have h1 := sum_Icc_blockEquilibrium (L := L) hs hc m (L - (y + 1)) (y + 1) (by omega)
      (by omega)
    rw [Icc_add_one_left_eq_Ioc] at h1
    have hA := prod_lossRate_pos hs hc (show 1 ≤ y + 1 by omega) L
    unfold blockRate
    rw [ite_eq_right hlt.ne, add_zero, h1, blockEquilibrium, ite_eq_right hlt.ne,
      ← Ico_add_one_left_eq_Ioo, Icc_eq_cons_Ioc hlt.le, prod_cons, ← Icc_add_one_left_eq_Ioc]
    field_simp
    ring
  · subst heq
    unfold blockRate
    rw [ite_eq_left rfl, Ioc_self, sum_empty, mul_zero, add_zero, blockEquilibrium, ite_eq_left rfl]
    field_simp
    ring

/-- If two sequences `P` and `Q` both make the right side of the block-frequency equation
vanish at some `y ≥ 1`, with `s > 0` and `c ≥ 0`, and agree at every `y < j ≤ L`, then they
agree at `y`. -/
private theorem eq_of_blockRate_eq_zero (hs : 0 < s) (hc : 0 ≤ c) {m : ℝ} {P Q : ℕ → ℝ} {y : ℕ}
    (hy1 : 1 ≤ y) (hP : blockRate L s c m P y = 0) (hQ : blockRate L s c m Q y = 0)
    (h : ∀ j ∈ Ioc y L, P j = Q j) : P y = Q y := by
  unfold blockRate at hP hQ
  rw [sum_congr rfl h] at hP
  exact mul_left_cancel₀ (lossRate_pos hs hc hy1).ne' (by linear_combination hQ - hP)

/-- **The equilibrium is unique and explicit.** Let $L \in \mathbb{N}$ be the number of loci of a
block, let $s$, $c$ and $m$ be real numbers, the selective effect per deleterious allele, the
recombination rate between adjacent loci and the migration rate, with $s > 0$ and $c \ge 0$, and let
$P = (P(y))_{y \in \mathbb{N}}$ be real numbers. Then $P$ is an equilibrium of the block-frequency
equation, that is, $-[s y + c(y - 1)] P(y) + 2c \sum_{y' = y + 1}^{L} P(y') + m\, \delta_{y, L} = 0$
for every $1 \le y \le L$, if and only if $P(y) = P^*(y)$ for every $1 \le y \le L$, where
$P^*(L) = m / (sL + c(L - 1))$ and, for $1 \le y < L$,

$$P^*(y) = \frac{2 c m \prod_{k = y + 1}^{L - 1} \bigl(s k + c (k + 1)\bigr)}
{\prod_{k = y}^{L} \bigl(s k + c (k - 1)\bigr)}.$$

Source: derived here. C. Fraïsse and H. Sachdeva, *The rates of introgression and barriers to
genetic exchange between hybridizing species: sex chromosomes vs autosomes*, Genetics 217 (2021)
iyaa025, read in the version on PubMed Central (PMC8045713) gives the equilibrium as equation (4)
(section "X-linked introgression"). -/
theorem isBlockEquilibrium_iff_eq (hs : 0 < s) (hc : 0 ≤ c) {m : ℝ} {P : ℕ → ℝ} :
    IsBlockEquilibrium L s c m P ↔ ∀ y ∈ Icc 1 L, P y = blockEquilibrium L s c m y := by
  have hE := isBlockEquilibrium_blockEquilibrium (L := L) hs hc m
  have hsub : ∀ y ∈ Icc 1 L, Ioc y L ⊆ Icc 1 L := fun y hy =>
    Ioc_subset_Icc_self.trans (Icc_subset_Icc_left (mem_Icc.mp hy).1)
  constructor
  · intro hP y hy
    induction hd : L - y using Nat.strong_induction_on generalizing y with
    | _ d ih =>
      exact eq_of_blockRate_eq_zero hs hc (mem_Icc.mp hy).1 (hP y hy) (hE y hy) fun j hj =>
        ih (L - j) (by have := mem_Ioc.mp hj; omega) j (hsub y hy hj) rfl
  · intro h y hy
    have : blockRate L s c m P y = blockRate L s c m (blockEquilibrium L s c m) y := by
      unfold blockRate
      rw [h y hy, sum_congr rfl fun j hj => h j (hsub y hy hj)]
    rw [this]
    exact hE y hy

private theorem isBlockSolution_const_iff {m : ℝ} {P : ℕ → ℝ} :
    IsBlockSolution L s c m (fun _ => P) ↔ IsBlockEquilibrium L s c m P := by
  constructor
  · intro h y hy
    exact (h 0 y hy).unique (hasDerivAt_const 0 (P y))
  · intro h t y hy
    rw [h y hy]
    exact hasDerivAt_const t (P y)

/-- **The equilibrium equations, and equilibria as constant solutions.** Let $L \ge 1$ be the
number of loci of a block, let $s > 0$, $c \ge 0$ and $m$ be real numbers, the selective effect per
deleterious allele, the recombination rate between adjacent loci and the migration rate, and let
$P = (P(y))_{y \in \mathbb{N}}$ be real numbers. Then the constant family $P(y, t) = P(y)$ solves
the block-frequency equation, that is, for every time $t$ and every $1 \le y \le L$,

$$\frac{\partial P(y, t)}{\partial t} = -\bigl[s y + c (y - 1)\bigr] P(y, t)
+ 2 c \sum_{y' = y + 1}^{L} P(y', t) + m\, \delta_{y, L},$$

where $\delta_{y, L}$ is $1$ if $y = L$ and $0$ otherwise, if and only if $P$ is an equilibrium,
that is, the right side vanishes at every $1 \le y \le L$; and $P$ is an equilibrium if and only if

$$P(L) = \frac{m}{sL + c(L - 1)} \quad\text{and}\quad
\bigl[s y + c (y - 1)\bigr] P(y) = 2 c \sum_{y' = y + 1}^{L} P(y') \quad (1 \le y < L).$$

Source: derived here, for equation (1) of C. Fraïsse and H. Sachdeva, *The rates of introgression
and barriers to genetic exchange between hybridizing species: sex chromosomes vs autosomes*,
Genetics 217 (2021) iyaa025, read in the version on PubMed Central (PMC8045713) (section "Autosomal
introgression"), whose equilibrium is stated there as equation (4) (section "X-linked
introgression"). -/
theorem isBlockEquilibrium_iff (hs : 0 < s) (hc : 0 ≤ c) (hL : 1 ≤ L) {m : ℝ} {P : ℕ → ℝ} :
    (IsBlockSolution L s c m (fun _ => P) ↔ IsBlockEquilibrium L s c m P) ∧
    (IsBlockEquilibrium L s c m P ↔
      P L = m / (s * L + c * ((L : ℝ) - 1)) ∧
        ∀ y ∈ Ico 1 L, (s * y + c * ((y : ℝ) - 1)) * P y = 2 * c * ∑ y' ∈ Ioc y L, P y') := by
  refine ⟨isBlockSolution_const_iff, ?_⟩
  have ha := lossRate_pos hs hc hL
  constructor
  · intro h
    refine ⟨?_, fun y hy => ?_⟩
    · have h1 := h L (mem_Icc.mpr ⟨hL, le_rfl⟩)
      unfold blockRate at h1
      rw [ite_eq_left rfl, Ioc_self, sum_empty, mul_zero, add_zero] at h1
      rw [eq_div_iff ha.ne']
      linear_combination -h1
    · obtain ⟨hy1, hyL⟩ := mem_Ico.mp hy
      have h1 := h y (mem_Icc.mpr ⟨hy1, hyL.le⟩)
      unfold blockRate at h1
      rw [ite_eq_right hyL.ne, add_zero] at h1
      linear_combination -h1
  · rintro ⟨hPL, hrec⟩ y hy
    obtain ⟨hy1, hyL⟩ := mem_Icc.mp hy
    unfold blockRate
    rcases hyL.lt_or_eq with hlt | rfl
    · rw [ite_eq_right hlt.ne, add_zero]
      linear_combination -(hrec y (mem_Ico.mpr ⟨hy1, hlt⟩))
    · rw [ite_eq_left rfl, Ioc_self, sum_empty, mul_zero, add_zero, hPL]
      field_simp
      ring

private theorem blockEquilibrium_eq_theta (hs : 0 < s) (hc : 0 < c) (m : ℝ) {θ : ℝ}
    (hθ : θ = s / c) :
    blockEquilibrium L s c m L = m / s * θ / (θ * L + L - 1) ∧
      ∀ y ∈ Ico 1 L, blockEquilibrium L s c m y =
        2 * (m / s) * θ * (∏ k ∈ Ioo y L, (θ * k + (k + 1))) /
          ∏ k ∈ Icc y L, (θ * k + (k - 1)) := by
  have hb : ∀ k : ℕ, s * k + c * ((k : ℝ) + 1) = c * (θ * k + (k + 1)) := fun k => by
    subst hθ; field_simp
  have ha : ∀ k : ℕ, s * k + c * ((k : ℝ) - 1) = c * (θ * k + (k - 1)) := fun k => by
    subst hθ; field_simp
  have hmθ : m / s * θ = m / c := by subst hθ; field_simp
  refine ⟨?_, fun y hy => ?_⟩
  · rw [blockEquilibrium, ite_eq_left rfl, hmθ, div_div, ha L]
    ring_nf
  · obtain ⟨hy1, hyL⟩ := mem_Ico.mp hy
    have hθpos : 0 < θ := by rw [hθ]; positivity
    have hY : 0 < ∏ k ∈ Icc y L, (θ * k + ((k : ℝ) - 1)) := prod_pos fun k hk => by
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast le_trans hy1 (mem_Icc.mp hk).1
      nlinarith
    rw [blockEquilibrium, ite_eq_right hyL.ne]
    simp only [hb, ha, prod_mul_distrib, prod_const, Nat.card_Ioo, Nat.card_Icc]
    rw [show L + 1 - y = (L - y - 1) + 2 by omega, pow_add, mul_assoc 2 (m / s), hmθ]
    field_simp

private theorem blockEquilibrium_eq_of_div_eq {s' c' m m' : ℝ} (hs : 0 < s) (hc : 0 < c)
    (hs' : 0 < s') (hc' : 0 < c') (hm : m / s = m' / s') (hθ : s / c = s' / c') {y : ℕ}
    (hy : y ∈ Icc 1 L) :
    blockEquilibrium L s c m y = blockEquilibrium L s' c' m' y := by
  obtain ⟨h1, h2⟩ := blockEquilibrium_eq_theta (L := L) hs hc m rfl
  obtain ⟨h1', h2'⟩ := blockEquilibrium_eq_theta (L := L) hs' hc' m' rfl
  obtain ⟨hy1, hyL⟩ := mem_Icc.mp hy
  rcases hyL.lt_or_eq with hlt | rfl
  · rw [h2 y (mem_Ico.mpr ⟨hy1, hlt⟩), h2' y (mem_Ico.mpr ⟨hy1, hlt⟩), hm, hθ]
  · rw [h1, h1', hm, hθ]

/-- **The equilibrium in terms of m/s and θ, on which alone it depends.** Let $L \in \mathbb{N}$ be
the number of loci of a block, let $s > 0$, $c > 0$ and $m$ be real numbers, the selective effect
per deleterious allele, the recombination rate between adjacent loci and the migration rate, and
let $\theta = s/c$. Then the explicit equilibrium, $P^*(L) = m / (sL + c(L - 1))$ and
$P^*(y) = 2 c m \prod_{k = y + 1}^{L - 1} (s k + c (k + 1)) / \prod_{k = y}^{L} (s k + c (k - 1))$
for $y \ne L$, satisfies $P^*(L) = (m/s)\, \theta / (\theta L + L - 1)$ and, for $1 \le y < L$,

$$P^*(y) = \frac{2 m}{s}\, \theta\,
\frac{\prod_{k = y + 1}^{L - 1} \bigl(\theta k + (k + 1)\bigr)}
{\prod_{k = y}^{L} \bigl(\theta k + (k - 1)\bigr)}.$$

Hence, if $s' > 0$, $c' > 0$ and $m'$ are a second set of parameters with $m'/s' = m/s$ and
$s'/c' = \theta$, the two explicit equilibria agree at every $1 \le y \le L$.

Source: C. Fraïsse and H. Sachdeva, *The rates of introgression and barriers to genetic exchange
between hybridizing species: sex chromosomes vs autosomes*, Genetics 217 (2021) iyaa025, read in
the version on PubMed Central (PMC8045713), equation (4) (section "X-linked introgression"), which
gives this form of the equilibrium for the X-linked equation (3a), of the form of equation (1).
That equal $m/s$ and $\theta$ give equal equilibria is derived here; the source says, in the text
after equation (4), that the distribution of lengths of X-linked introgressing blocks should be
nearly identical to that of autosomal ones when $m_X/s_X = m_A/s_A$ and $\theta_X = \theta_A$. -/
theorem blockEquilibrium_eq (hs : 0 < s) (hc : 0 < c) (m : ℝ) :
    blockEquilibrium L s c m L = m / s * (s / c) / (s / c * L + L - 1) ∧
    (∀ y ∈ Ico 1 L, blockEquilibrium L s c m y =
      2 * (m / s) * (s / c) * (∏ k ∈ Ioo y L, (s / c * k + (k + 1))) /
        ∏ k ∈ Icc y L, (s / c * k + (k - 1))) ∧
    ∀ s' c' m' : ℝ, 0 < s' → 0 < c' → m' / s' = m / s → s' / c' = s / c →
      ∀ y ∈ Icc 1 L, blockEquilibrium L s' c' m' y = blockEquilibrium L s c m y :=
  ⟨(blockEquilibrium_eq_theta hs hc m rfl).1, (blockEquilibrium_eq_theta hs hc m rfl).2,
    fun _ _ _ hs' hc' hm hθ _ hy => blockEquilibrium_eq_of_div_eq hs' hc' hs hc hm hθ hy⟩

/-- **The X-linked coupling is 3/2 the autosomal coupling.** Let $s$ and $c \ne 0$ be real
numbers, the selective effect per deleterious allele and the recombination rate between adjacent
loci, the same in females and in males. Let $s_A = (s + s)/2$ and $c_A = (c + c)/2$ be the
sex-averaged autosomal parameters, and $s_X = (2 s + s)/3$ and $c_X = (2 c + 0)/3$ the sex-averaged
X-linked ones, the block not recombining in males. Then $\theta_X = s_X / c_X$ and
$\theta_A = s_A / c_A$ satisfy $\theta_X = \tfrac32 \theta_A$, and $\theta_A < \theta_X$ if $s > 0$
and $c > 0$.

Source: C. Fraïsse and H. Sachdeva, *The rates of introgression and barriers to genetic exchange
between hybridizing species: sex chromosomes vs autosomes*, Genetics 217 (2021) iyaa025, read in
the version on PubMed Central (PMC8045713) (section "X-linked introgression", the text after
equation (4)), which states that autosomal and X-linked blocks with identical genetic
architectures and no sex bias have $\theta_X = \tfrac32 \theta_A$, that is, that deleterious
alleles on the X are more strongly coupled to each other than on autosomes, which for $s > 0$ and
$c > 0$ is $\theta_A < \theta_X$. -/
theorem xLinkedCoupling_eq (s : ℝ) {c : ℝ} (hc : c ≠ 0) :
    xLinkedParameter s s / xLinkedParameter c 0 =
      3 / 2 * (autosomalParameter s s / autosomalParameter c c) ∧
    (0 < s → 0 < c →
      autosomalParameter s s / autosomalParameter c c <
        xLinkedParameter s s / xLinkedParameter c 0) := by
  have heq : xLinkedParameter s s / xLinkedParameter c 0 =
      3 / 2 * (autosomalParameter s s / autosomalParameter c c) := by
    unfold xLinkedParameter autosomalParameter
    field_simp
    ring
  refine ⟨heq, fun hs hc' => ?_⟩
  rw [heq]
  have : 0 < autosomalParameter s s / autosomalParameter c c := by
    unfold autosomalParameter; positivity
  linarith

private theorem sum_mul_eq_sum_sum (f : ℕ → ℝ) (L : ℕ) :
    ∑ y ∈ Icc 1 L, (y : ℝ) * f y = ∑ y ∈ Icc 1 L, ∑ j ∈ Icc y L, f j := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [sum_Icc_succ_top (by omega), ih, sum_Icc_succ_top (by omega), Icc_self, sum_singleton]
    have h : ∀ y ∈ Icc 1 L, ∑ j ∈ Icc y (L + 1), f j = ∑ j ∈ Icc y L, f j + f (L + 1) :=
      fun y hy => sum_Icc_succ_top (by have := (mem_Icc.mp hy).2; omega) _
    rw [sum_congr rfl h, sum_add_distrib, sum_const, Nat.card_Icc, Nat.add_sub_cancel,
      nsmul_eq_mul]
    push_cast
    ring

private theorem prod_telescope (s : ℝ) {y : ℕ} (L : ℕ) (hL : y ≤ L) :
    (∏ k ∈ Ico y L, (s * k + s * ((k : ℝ) + 1))) * (s * y + s * ((y : ℝ) - 1)) =
      ∏ k ∈ Icc y L, (s * k + s * ((k : ℝ) - 1)) := by
  induction L, hL using Nat.le_induction with
  | base => simp
  | succ L hL ih =>
    rw [prod_Ico_succ_top hL, prod_Icc_succ_top (by omega), ← ih]
    push_cast
    ring

private theorem sum_Icc_blockEquilibrium_self (hs : 0 < s) (m : ℝ) {y : ℕ} (hy : y ∈ Icc 1 L) :
    ∑ y' ∈ Icc y L, blockEquilibrium L s s m y' = m / (s * (2 * y - 1)) := by
  obtain ⟨hy1, hyL⟩ := mem_Icc.mp hy
  rw [sum_Icc_blockEquilibrium hs hs.le m (L - y) y (by omega) hy1, ← prod_telescope s L hyL]
  have hB : 0 < ∏ k ∈ Ico y L, (s * k + s * ((k : ℝ) + 1)) := prod_pos fun k _ => by positivity
  have hy' : (1 : ℝ) ≤ y := by exact_mod_cast hy1
  have ha' : 0 < (2 * (y : ℝ) - 1) := by linarith
  rw [show s * y + s * ((y : ℝ) - 1) = s * (2 * y - 1) by ring]
  field_simp

private theorem meanFrequency_blockEquilibrium_self_eq (hs : 0 < s) (m : ℝ) (hL : 1 ≤ L) :
    meanFrequency L (blockEquilibrium L s s m) =
      m / (s * L) * ∑ y ∈ Icc 1 L, 1 / (2 * (y : ℝ) - 1) := by
  unfold meanFrequency
  rw [sum_mul_eq_sum_sum, sum_congr rfl fun y hy => sum_Icc_blockEquilibrium_self hs m hy,
    mul_sum, div_eq_mul_inv, sum_mul]
  refine sum_congr rfl fun y hy => ?_
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hy1 : (1 : ℝ) ≤ y := by exact_mod_cast (mem_Icc.mp hy).1
  have : (0 : ℝ) < 2 * y - 1 := by linarith
  field_simp

private theorem sum_inv_odd_eq (L : ℕ) :
    ∑ y ∈ Icc 1 L, 1 / (2 * (y : ℝ) - 1) = (harmonic (2 * L) : ℝ) - (harmonic L : ℝ) / 2 := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [sum_Icc_succ_top (by omega), ih, show 2 * (L + 1) = (2 * L + 1) + 1 by ring,
      harmonic_succ, harmonic_succ, harmonic_succ]
    push_cast
    have h1 : (0 : ℝ) < 2 * L + 1 := by positivity
    have h2 : (0 : ℝ) < 2 * L + 1 + 1 := by positivity
    have h3 : (0 : ℝ) < L + 1 := by positivity
    have h4 : (2 * ((L : ℝ) + 1) - 1) = 2 * L + 1 := by ring
    rw [h4]
    field_simp
    ring

private theorem tendsto_sum_inv_odd_sub_log :
    Tendsto (fun L : ℕ =>
      ∑ y ∈ Icc 1 L, 1 / (2 * (y : ℝ) - 1) - (eulerMascheroniConstant + log (4 * L)) / 2)
      atTop (𝓝 0) := by
  have h2 : Tendsto (fun L : ℕ => 2 * L) atTop atTop :=
    tendsto_atTop_mono (fun n => show n ≤ 2 * n by omega) tendsto_id
  have hA := tendsto_harmonic_sub_log.comp h2
  have hB := tendsto_harmonic_sub_log
  have h := (hA.sub (hB.div_const 2)).sub_const (eulerMascheroniConstant / 2)
  rw [show eulerMascheroniConstant - eulerMascheroniConstant / 2 - eulerMascheroniConstant / 2
    = 0 by ring] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with L hL
  simp only [Function.comp_def, sum_inv_odd_eq]
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  push_cast
  rw [log_mul (by norm_num) hL'.ne', log_mul (by norm_num) hL'.ne',
    show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]
  push_cast
  ring

private theorem meanFrequency_blockEquilibrium_self_asymptotics :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ L : ℕ, 1 ≤ L → ∀ s : ℝ, 0 < s → ∀ m : ℝ,
        meanFrequency L (blockEquilibrium L s s m) =
          m / (2 * (s * L)) * (eulerMascheroniConstant + log (4 * L) + ε L) := by
  refine ⟨fun L => 2 * (∑ y ∈ Icc 1 L, 1 / (2 * (y : ℝ) - 1) -
    (eulerMascheroniConstant + log (4 * L)) / 2), ?_, ?_⟩
  · simpa using tendsto_sum_inv_odd_sub_log.const_mul 2
  · intro L hL s hs m
    rw [meanFrequency_blockEquilibrium_self_eq hs m hL]
    have : (0 : ℝ) < L := by exact_mod_cast hL
    field_simp
    ring

/-- **The mean frequency of deleterious alleles at θ = 1, and its asymptotics.** There is a sequence
$(\varepsilon_L)_{L \in \mathbb{N}}$ of real numbers with $\varepsilon_L \to 0$ as $L \to \infty$
such that, for every number $L \ge 1$ of loci of a block, every $s > 0$, both the selective effect
per deleterious allele and the recombination rate between adjacent loci (so $\theta = 1$), and every
migration rate $m$, the mean frequency of deleterious alleles at the explicit equilibrium is

$$\bar p = \frac{1}{L} \sum_{y = 1}^{L} y\, P^*(y) = \frac{m}{sL} \sum_{y = 1}^{L} \frac{1}{2 y - 1}
= \frac{m}{2 S} \bigl(\gamma + \log(4 L) + \varepsilon_L\bigr),$$

where $S = sL$, $\gamma$ is the Euler–Mascheroni constant, $P^*(L) = m / (sL + s(L - 1))$ and
$P^*(y) = 2 s m \prod_{k = y + 1}^{L - 1} (s k + s (k + 1)) / \prod_{k = y}^{L} (s k + s (k - 1))$
for $y \ne L$.

Source: derived here. C. Fraïsse and H. Sachdeva, *The rates of introgression and barriers to
genetic exchange between hybridizing species: sex chromosomes vs autosomes*, Genetics 217 (2021)
iyaa025, read in the version on PubMed Central (PMC8045713) states
$\bar p_A \sim \frac{m_A}{2 S_A} (\gamma + \log 4L)$ for large $L$ at $\theta_A = 1$ (section
"Autosomal introgression", equation (2)). -/
theorem meanFrequency_blockEquilibrium_self :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ L : ℕ, 1 ≤ L → ∀ s : ℝ, 0 < s → ∀ m : ℝ,
        meanFrequency L (blockEquilibrium L s s m) =
            m / (s * L) * ∑ y ∈ Icc 1 L, 1 / (2 * (y : ℝ) - 1) ∧
          meanFrequency L (blockEquilibrium L s s m) =
            m / (2 * (s * L)) * (eulerMascheroniConstant + log (4 * L) + ε L) := by
  obtain ⟨ε, hε, h⟩ := meanFrequency_blockEquilibrium_self_asymptotics
  exact ⟨ε, hε, fun L hL s hs m => ⟨meanFrequency_blockEquilibrium_self_eq hs m hL, h L hL s hs m⟩⟩

end Domains.Biology.PopulationGenetics.IntrogressionBlock
