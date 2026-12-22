/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Onsager.PeriodicSquareLattice
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.BigOperators.Group.Finset.Pi

/-!
# Disorder lines in the periodic square-lattice Ising model

Finite Gibbs insertions equal seam partition ratios and respect region-cut deformations.

## i. Overview

A Kadanoff–Ceva disorder line reverses the couplings of the bonds crossed by a dual-lattice
seam. Its finite-volume correlation is the partition function with those reversed couplings,
divided by the original partition function. We use the existing periodic square lattice, with
one horizontal and one vertical bond per site, and allow a real coupling on each bond.
Thus the small-volume self bonds and parallel bonds of that model remain present.

The disorder observable is an exponential of the spin-bond sum on the seam. Its expectation
uses the actual normalized finite Gibbs sum. Local spin flips act by an involution on spin
configurations and reverse the couplings across the corresponding cut. On a torus, cut
deformations preserve a winding sector; arbitrary endpoint-only path independence requires
additional topology and is outside this module.

## ii. Key results

- `disorderObservable` : the spin-dependent exponential insertion
- `gibbsExpectation` : a normalized finite Boltzmann sum
- `flipCouplings` : reversal of couplings on a finite seam
- `cut` : bonds crossing a local spin-flip region
- `partition_unit` : exact agreement with the existing periodic partition
- `gibbsExpectation_disorderObservable` : the actual Gibbs insertion equals the seam ratio
- `partition_flip_cut` : local spin-flip invariance of the partition
- `gibbsExpectation_disorderObservable_cut` : cut-deformation invariance

## iii. Table of contents

- A. Bond couplings and Gibbs expectations
- B. Disorder insertions and local spin flips
- C. Finite Gibbs identities
- D. Local spin reindexing and cut deformations

## iv. References

- [E. Fradkin, *Disorder Operators and their Descendants*
  (§II.A, (2.2), (2.4), pp.4–6)][fradkin2016disorder-v1]
-/

@[expose] public section

open scoped BigOperators symmDiff
open Finset

namespace StatMech.Onsager.SquareLattice.DisorderLine

variable {L : ℕ} [NeZero L]

/-! ## A. Bond couplings and Gibbs expectations -/

/-- Let $L$ be a positive integer and $V=(\mathbb Z/L\mathbb Z)^2$ the periodic sites. Indexed
bonds are $E=V\times\{\mathrm{false},\mathrm{true}\}$; for $e=(p,d)$, $t(e)=p+(1,0)$ if
$d=\mathrm{false}$ and $t(e)=p+(0,1)$ otherwise, with addition modulo $L$. The site and
direction distinguish the two parallel horizontal bonds when $L=2$; self bonds are retained
when $L=1$.

Source: The stated finite periodic-lattice data and index conventions are prescribed here. -/
abbrev Bond (L : ℕ) [NeZero L] := IsingSite L × Bool

/-- Let $L$ be a positive integer and $V=(\mathbb Z/L\mathbb Z)^2$ the periodic sites. Indexed
bonds are $E=V\times\{\mathrm{false},\mathrm{true}\}$; for $e=(p,d)$, $t(e)=p+(1,0)$ if
$d=\mathrm{false}$ and $t(e)=p+(0,1)$ otherwise, with addition modulo $L$. This definition
returns the endpoint $t(e)\in V$ of an indexed bond $e\in E$.

Source: The stated finite periodic-lattice data and index conventions are prescribed here. -/
def endpoint (e : Bond L) : IsingSite L :=
  if e.2 then upNeighbour e.1 else rightNeighbour e.1

/-- Let $L$ be a positive integer and $V=(\mathbb Z/L\mathbb Z)^2$ the periodic sites. Indexed
bonds are $E=V\times\{\mathrm{false},\mathrm{true}\}$; for $e=(p,d)$, $t(e)=p+(1,0)$ if
$d=\mathrm{false}$ and $t(e)=p+(0,1)$ otherwise, with addition modulo $L$. For a Boolean spin
configuration $\sigma:V\to\{\mathrm{false},\mathrm{true}\}$, set $s_\sigma(p)=1$ if $\sigma(p)$
is true and $s_\sigma(p)=-1$ otherwise, and $q_\sigma(e)=s_\sigma(p)s_\sigma(t(e))$ for
$e=(p,d)$. This definition returns $q_\sigma(e)\in\mathbb R$.

Source: The stated finite periodic-lattice data and index conventions are prescribed here. -/
def bondSpin (σ : IsingSite L → Bool) (e : Bond L) : ℝ :=
  spinValue (σ e.1) * spinValue (σ (endpoint e))

/-- Let $L$ be a positive integer and $V=(\mathbb Z/L\mathbb Z)^2$ the periodic sites. Indexed
bonds are $E=V\times\{\mathrm{false},\mathrm{true}\}$; for $e=(p,d)$, $t(e)=p+(1,0)$ if
$d=\mathrm{false}$ and $t(e)=p+(0,1)$ otherwise, with addition modulo $L$. For a Boolean spin
configuration $\sigma:V\to\{\mathrm{false},\mathrm{true}\}$, set $s_\sigma(p)=1$ if $\sigma(p)$
is true and $s_\sigma(p)=-1$ otherwise, and $q_\sigma(e)=s_\sigma(p)s_\sigma(t(e))$ for
$e=(p,d)$. For real bond couplings $J:E\to\mathbb R$, write $H_J(\sigma)=\sum_{e\in E}J_e
q_\sigma(e)$. This definition returns the exchange sum $H_J(\sigma)$; its negative is the
zero-field energy.

Source: The stated finite periodic-lattice data and index conventions are prescribed here. -/
noncomputable def exchange (J : Bond L → ℝ) (σ : IsingSite L → Bool) : ℝ :=
  ∑ e : Bond L, J e * bondSpin σ e

/-- Let $L$ be a positive integer and $V=(\mathbb Z/L\mathbb Z)^2$ the periodic sites. Indexed
bonds are $E=V\times\{\mathrm{false},\mathrm{true}\}$; for $e=(p,d)$, $t(e)=p+(1,0)$ if
$d=\mathrm{false}$ and $t(e)=p+(0,1)$ otherwise, with addition modulo $L$. For a Boolean spin
configuration $\sigma:V\to\{\mathrm{false},\mathrm{true}\}$, set $s_\sigma(p)=1$ if $\sigma(p)$
is true and $s_\sigma(p)=-1$ otherwise, and $q_\sigma(e)=s_\sigma(p)s_\sigma(t(e))$ for
$e=(p,d)$. For real bond couplings $J:E\to\mathbb R$, write $H_J(\sigma)=\sum_{e\in E}J_e
q_\sigma(e)$. For every $\beta\in\mathbb R$, this defines the Boltzmann weight
$W_{\beta,J}(\sigma)=\exp(\beta H_J(\sigma))$.

Source: The stated finite periodic-lattice data and index conventions are prescribed here. -/
noncomputable def weight (β : ℝ) (J : Bond L → ℝ) (σ : IsingSite L → Bool) : ℝ :=
  Real.exp (β * exchange J σ)

/-- Let $L$ be a positive integer and $V=(\mathbb Z/L\mathbb Z)^2$ the periodic sites. Indexed
bonds are $E=V\times\{\mathrm{false},\mathrm{true}\}$; for $e=(p,d)$, $t(e)=p+(1,0)$ if
$d=\mathrm{false}$ and $t(e)=p+(0,1)$ otherwise, with addition modulo $L$. For a Boolean spin
configuration $\sigma:V\to\{\mathrm{false},\mathrm{true}\}$, set $s_\sigma(p)=1$ if $\sigma(p)$
is true and $s_\sigma(p)=-1$ otherwise, and $q_\sigma(e)=s_\sigma(p)s_\sigma(t(e))$ for
$e=(p,d)$. For real bond couplings $J:E\to\mathbb R$, write $H_J(\sigma)=\sum_{e\in E}J_e
q_\sigma(e)$. For $\beta\in\mathbb R$, put
$Z_{\beta,J}=\sum_{\sigma:V\to\{\mathrm{false},\mathrm{true}\}}\exp(\beta H_J(\sigma))$. This
definition is the finite partition sum $Z_{\beta,J}$ over all Boolean spin configurations.

Source: The stated finite periodic-lattice data and index conventions are prescribed here. -/
noncomputable def partition (β : ℝ) (J : Bond L → ℝ) : ℝ :=
  ∑ σ : IsingSite L → Bool, weight β J σ

/-- Let $L$ be a positive integer and $V=(\mathbb Z/L\mathbb Z)^2$ the periodic sites. Indexed
bonds are $E=V\times\{\mathrm{false},\mathrm{true}\}$; for $e=(p,d)$, $t(e)=p+(1,0)$ if
$d=\mathrm{false}$ and $t(e)=p+(0,1)$ otherwise, with addition modulo $L$. For a Boolean spin
configuration $\sigma:V\to\{\mathrm{false},\mathrm{true}\}$, set $s_\sigma(p)=1$ if $\sigma(p)$
is true and $s_\sigma(p)=-1$ otherwise, and $q_\sigma(e)=s_\sigma(p)s_\sigma(t(e))$ for
$e=(p,d)$. For real bond couplings $J:E\to\mathbb R$, write $H_J(\sigma)=\sum_{e\in E}J_e
q_\sigma(e)$. For $\beta\in\mathbb R$, put
$Z_{\beta,J}=\sum_{\sigma:V\to\{\mathrm{false},\mathrm{true}\}}\exp(\beta H_J(\sigma))$. For
$O:(V\to\{\mathrm{false},\mathrm{true}\})\to\mathbb R$, set $\langle
O\rangle_{\beta,J}=\bigl(\sum_\sigma\exp(\beta H_J(\sigma))O(\sigma)\bigr)/Z_{\beta,J}$. This
definition is the normalized finite Gibbs expectation.

Source: The stated finite periodic-lattice data and index conventions are prescribed here. -/
noncomputable def gibbsExpectation (β : ℝ) (J : Bond L → ℝ)
    (O : (IsingSite L → Bool) → ℝ) : ℝ :=
  (∑ σ : IsingSite L → Bool, weight β J σ * O σ) / partition β J

/-! ## B. Disorder insertions and local spin flips -/

/-- Let $L$ be a positive integer and $V=(\mathbb Z/L\mathbb Z)^2$ the periodic sites. Indexed
bonds are $E=V\times\{\mathrm{false},\mathrm{true}\}$; for $e=(p,d)$, $t(e)=p+(1,0)$ if
$d=\mathrm{false}$ and $t(e)=p+(0,1)$ otherwise, with addition modulo $L$. For $J:E\to\mathbb
R$ and finite $\Gamma\subseteq E$, define $J^\Gamma:E\to\mathbb R$ by $(J^\Gamma)_e=-J_e$ for
$e\in\Gamma$ and $(J^\Gamma)_e=J_e$ otherwise.

Source: The stated finite periodic-lattice data and index conventions are prescribed here. -/
noncomputable def flipCouplings (Γ : Finset (Bond L)) (J : Bond L → ℝ) : Bond L → ℝ :=
  fun e => if e ∈ Γ then -J e else J e

/-- Let $L$ be a positive integer and $V=(\mathbb Z/L\mathbb Z)^2$ the periodic sites. Indexed
bonds are $E=V\times\{\mathrm{false},\mathrm{true}\}$; for $e=(p,d)$, $t(e)=p+(1,0)$ if
$d=\mathrm{false}$ and $t(e)=p+(0,1)$ otherwise, with addition modulo $L$. For a Boolean spin
configuration $\sigma:V\to\{\mathrm{false},\mathrm{true}\}$, set $s_\sigma(p)=1$ if $\sigma(p)$
is true and $s_\sigma(p)=-1$ otherwise, and $q_\sigma(e)=s_\sigma(p)s_\sigma(t(e))$ for
$e=(p,d)$. For real bond couplings $J:E\to\mathbb R$, write $H_J(\sigma)=\sum_{e\in E}J_e
q_\sigma(e)$. For $\beta\in\mathbb R$, put
$Z_{\beta,J}=\sum_{\sigma:V\to\{\mathrm{false},\mathrm{true}\}}\exp(\beta H_J(\sigma))$. For
$O:(V\to\{\mathrm{false},\mathrm{true}\})\to\mathbb R$, set $\langle
O\rangle_{\beta,J}=\bigl(\sum_\sigma\exp(\beta H_J(\sigma))O(\sigma)\bigr)/Z_{\beta,J}$. For a
finite seam $\Gamma\subseteq E$, let $(J^\Gamma)_e=-J_e$ on $\Gamma$ and $(J^\Gamma)_e=J_e$
elsewhere. Define $D_{\beta,J,\Gamma}(\sigma)=\exp\bigl(-2\beta\sum_{e\in\Gamma}J_e
q_\sigma(e)\bigr)$. For arbitrary real $\beta$ and $J$, its Gibbs expectation is $\langle
D_{\beta,J,\Gamma}\rangle_{\beta,J}=Z_{\beta,J^\Gamma}/Z_{\beta,J}$, as proved by
`gibbsExpectation_disorderObservable`.

Source: [E. Fradkin, *Disorder Operators and their Descendants* (§II.A, (2.2), (2.4), pp.
4–5)][fradkin2016disorder-v1] defines the uniform-ferromagnetic-coupling seam partition ratio.
The explicit insertion identity and extension to arbitrary real couplings and inverse
temperature are derived here. -/
noncomputable def disorderObservable (β : ℝ) (J : Bond L → ℝ)
    (Γ : Finset (Bond L)) (σ : IsingSite L → Bool) : ℝ :=
  Real.exp (-2 * β * ∑ e ∈ Γ, J e * bondSpin σ e)

/-- Let $L$ be a positive integer and $V=(\mathbb Z/L\mathbb Z)^2$ the periodic sites. For a
Boolean region mask $\eta:V\to\{\mathrm{false},\mathrm{true}\}$, let $F_\eta\sigma$ negate the
Boolean spin at $p$ if $\eta(p)$ is true and leave it unchanged otherwise. This definition
returns the Boolean configuration $F_\eta\sigma$.

Source: The stated finite periodic-lattice data and index conventions are prescribed here. -/
def flipSpins (η σ : IsingSite L → Bool) : IsingSite L → Bool :=
  fun p => if η p then !(σ p) else σ p

/-- Let $L$ be a positive integer and $V=(\mathbb Z/L\mathbb Z)^2$ the periodic sites. Indexed
bonds are $E=V\times\{\mathrm{false},\mathrm{true}\}$; for $e=(p,d)$, $t(e)=p+(1,0)$ if
$d=\mathrm{false}$ and $t(e)=p+(0,1)$ otherwise, with addition modulo $L$. Let
$C_\eta=\{(p,d)\in E:\eta(p)\ne\eta(t(p,d))\}$. This finite set contains exactly the bonds
whose endpoints have different region-mask values; self bonds are never in the cut.

Source: The stated finite periodic-lattice data and index conventions are prescribed here. -/
noncomputable def cut (η : IsingSite L → Bool) : Finset (Bond L) :=
  univ.filter fun e => η e.1 ≠ η (endpoint e)


/-! ## C. Finite Gibbs identities -/

/-- Let $L$ be a positive integer and $V=(\mathbb Z/L\mathbb Z)^2$ the periodic sites. Indexed
bonds are $E=V\times\{\mathrm{false},\mathrm{true}\}$; for $e=(p,d)$, $t(e)=p+(1,0)$ if
$d=\mathrm{false}$ and $t(e)=p+(0,1)$ otherwise, with addition modulo $L$. For a Boolean spin
configuration $\sigma:V\to\{\mathrm{false},\mathrm{true}\}$, set $s_\sigma(p)=1$ if $\sigma(p)$
is true and $s_\sigma(p)=-1$ otherwise, and $q_\sigma(e)=s_\sigma(p)s_\sigma(t(e))$ for
$e=(p,d)$. For real bond couplings $J:E\to\mathbb R$, write $H_J(\sigma)=\sum_{e\in E}J_e
q_\sigma(e)$. For $\beta\in\mathbb R$, put
$Z_{\beta,J}=\sum_{\sigma:V\to\{\mathrm{false},\mathrm{true}\}}\exp(\beta H_J(\sigma))$. For
every real $\beta$ and $J$, the partition sum is strictly positive: $Z_{\beta,J}>0$.

Source: Derived here from the finite periodic-lattice definitions stated in this description. -/
lemma partition_pos (β : ℝ) (J : Bond L → ℝ) : 0 < partition β J := by
  classical
  unfold partition
  apply Finset.sum_pos
  · intro σ _; exact Real.exp_pos _
  · exact Finset.univ_nonempty

/-- Let $L$ be a positive integer and $V=(\mathbb Z/L\mathbb Z)^2$ the periodic sites. Indexed
bonds are $E=V\times\{\mathrm{false},\mathrm{true}\}$; for $e=(p,d)$, $t(e)=p+(1,0)$ if
$d=\mathrm{false}$ and $t(e)=p+(0,1)$ otherwise, with addition modulo $L$. For a Boolean spin
configuration $\sigma:V\to\{\mathrm{false},\mathrm{true}\}$, set $s_\sigma(p)=1$ if $\sigma(p)$
is true and $s_\sigma(p)=-1$ otherwise, and $q_\sigma(e)=s_\sigma(p)s_\sigma(t(e))$ for
$e=(p,d)$. For every spin configuration, $\sum_{e\in E}q_\sigma(e)=-E_L(\sigma)$, where the
existing periodic Ising energy is $E_L(\sigma)=-\sum_{p\in
V}\bigl(s_\sigma(p)s_\sigma(p+(1,0))+s_\sigma(p)s_\sigma(p+(0,1))\bigr)$.

Source: Derived here from the finite periodic-lattice definitions stated in this description. -/
lemma exchange_unit (σ : IsingSite L → Bool) :
    exchange (fun _ : Bond L => 1) σ = -isingEnergy L σ := by
  classical
  simp [exchange, Bond, Fintype.sum_prod_type, bondSpin,
    endpoint, isingEnergy, Finset.sum_add_distrib, add_comm]

/-- Let $L$ be a positive integer and $V=(\mathbb Z/L\mathbb Z)^2$ the periodic sites. Indexed
bonds are $E=V\times\{\mathrm{false},\mathrm{true}\}$; for $e=(p,d)$, $t(e)=p+(1,0)$ if
$d=\mathrm{false}$ and $t(e)=p+(0,1)$ otherwise, with addition modulo $L$. For a Boolean spin
configuration $\sigma:V\to\{\mathrm{false},\mathrm{true}\}$, set $s_\sigma(p)=1$ if $\sigma(p)$
is true and $s_\sigma(p)=-1$ otherwise, and $q_\sigma(e)=s_\sigma(p)s_\sigma(t(e))$ for
$e=(p,d)$. For real bond couplings $J:E\to\mathbb R$, write $H_J(\sigma)=\sum_{e\in E}J_e
q_\sigma(e)$. For $\beta\in\mathbb R$, put
$Z_{\beta,J}=\sum_{\sigma:V\to\{\mathrm{false},\mathrm{true}\}}\exp(\beta H_J(\sigma))$. For
every real $\beta$, $Z_{\beta,1}=\sum_\sigma\exp(-\beta E_L(\sigma))$, the existing periodic
Ising partition sum, where $E_L(\sigma)=-\sum_{p\in
V}\bigl(s_\sigma(p)s_\sigma(p+(1,0))+s_\sigma(p)s_\sigma(p+(0,1))\bigr)$.

Source: Derived here from the finite periodic-lattice definitions stated in this description. -/
lemma partition_unit (β : ℝ) :
    partition β (fun _ : Bond L => 1) = isingPartitionFunction L β := by
  simp only [partition, weight, exchange_unit, isingPartitionFunction, mul_neg, neg_mul]

/-- Let $L$ be a positive integer and $V=(\mathbb Z/L\mathbb Z)^2$ the periodic sites. Indexed
bonds are $E=V\times\{\mathrm{false},\mathrm{true}\}$; for $e=(p,d)$, $t(e)=p+(1,0)$ if
$d=\mathrm{false}$ and $t(e)=p+(0,1)$ otherwise, with addition modulo $L$. For a Boolean spin
configuration $\sigma:V\to\{\mathrm{false},\mathrm{true}\}$, set $s_\sigma(p)=1$ if $\sigma(p)$
is true and $s_\sigma(p)=-1$ otherwise, and $q_\sigma(e)=s_\sigma(p)s_\sigma(t(e))$ for
$e=(p,d)$. For real bond couplings $J:E\to\mathbb R$, write $H_J(\sigma)=\sum_{e\in E}J_e
q_\sigma(e)$. For a finite seam $\Gamma\subseteq E$, let $(J^\Gamma)_e=-J_e$ on $\Gamma$ and
$(J^\Gamma)_e=J_e$ elsewhere. For every spin configuration,
$H_{J^\Gamma}(\sigma)=H_J(\sigma)-2\sum_{e\in\Gamma}J_e q_\sigma(e)$.

Source: Derived here from the finite periodic-lattice definitions stated in this description. -/
lemma exchange_flipCouplings (J : Bond L → ℝ) (Γ : Finset (Bond L))
    (σ : IsingSite L → Bool) :
    exchange (flipCouplings Γ J) σ =
      exchange J σ - 2 * ∑ e ∈ Γ, J e * bondSpin σ e := by
  classical
  have hterm (e : Bond L) : flipCouplings Γ J e * bondSpin σ e =
      J e * bondSpin σ e - 2 * (if e ∈ Γ then J e * bondSpin σ e else 0) := by
    by_cases h : e ∈ Γ
    · simp only [flipCouplings, ite_eq_left h]
      ring
    · simp [flipCouplings, h]
  have hsum : (∑ e : Bond L, if e ∈ Γ then J e * bondSpin σ e else 0) =
      ∑ e ∈ Γ, J e * bondSpin σ e := by
    rw [← Finset.sum_filter]
    simp
  simp only [exchange, hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum]

/-- Let $L$ be a positive integer and $V=(\mathbb Z/L\mathbb Z)^2$ the periodic sites. Indexed
bonds are $E=V\times\{\mathrm{false},\mathrm{true}\}$; for $e=(p,d)$, $t(e)=p+(1,0)$ if
$d=\mathrm{false}$ and $t(e)=p+(0,1)$ otherwise, with addition modulo $L$. For a Boolean spin
configuration $\sigma:V\to\{\mathrm{false},\mathrm{true}\}$, set $s_\sigma(p)=1$ if $\sigma(p)$
is true and $s_\sigma(p)=-1$ otherwise, and $q_\sigma(e)=s_\sigma(p)s_\sigma(t(e))$ for
$e=(p,d)$. For real bond couplings $J:E\to\mathbb R$, write $H_J(\sigma)=\sum_{e\in E}J_e
q_\sigma(e)$. For a finite seam $\Gamma\subseteq E$, let $(J^\Gamma)_e=-J_e$ on $\Gamma$ and
$(J^\Gamma)_e=J_e$ elsewhere. Define
$D_{\beta,J,\Gamma}(\sigma)=\exp\bigl(-2\beta\sum_{e\in\Gamma}J_e q_\sigma(e)\bigr)$. For every
real $\beta$ and configuration $\sigma$, $\exp(\beta
H_J(\sigma))D_{\beta,J,\Gamma}(\sigma)=\exp(\beta H_{J^\Gamma}(\sigma))$.

Source: Derived here from the finite periodic-lattice definitions stated in this description. -/
lemma weight_mul_disorderObservable (β : ℝ) (J : Bond L → ℝ)
    (Γ : Finset (Bond L)) (σ : IsingSite L → Bool) :
    weight β J σ * disorderObservable β J Γ σ = weight β (flipCouplings Γ J) σ := by
  rw [weight, disorderObservable, ← Real.exp_add, weight, exchange_flipCouplings]
  congr 1
  ring

/-- Let $L$ be a positive integer and $V=(\mathbb Z/L\mathbb Z)^2$ the periodic sites. Indexed
bonds are $E=V\times\{\mathrm{false},\mathrm{true}\}$; for $e=(p,d)$, $t(e)=p+(1,0)$ if
$d=\mathrm{false}$ and $t(e)=p+(0,1)$ otherwise, with addition modulo $L$. For a Boolean spin
configuration $\sigma:V\to\{\mathrm{false},\mathrm{true}\}$, set $s_\sigma(p)=1$ if $\sigma(p)$
is true and $s_\sigma(p)=-1$ otherwise, and $q_\sigma(e)=s_\sigma(p)s_\sigma(t(e))$ for
$e=(p,d)$. For real bond couplings $J:E\to\mathbb R$, write $H_J(\sigma)=\sum_{e\in E}J_e
q_\sigma(e)$. For $\beta\in\mathbb R$, put
$Z_{\beta,J}=\sum_{\sigma:V\to\{\mathrm{false},\mathrm{true}\}}\exp(\beta H_J(\sigma))$. For
$O:(V\to\{\mathrm{false},\mathrm{true}\})\to\mathbb R$, set $\langle
O\rangle_{\beta,J}=\bigl(\sum_\sigma\exp(\beta H_J(\sigma))O(\sigma)\bigr)/Z_{\beta,J}$. For a
finite seam $\Gamma\subseteq E$, let $(J^\Gamma)_e=-J_e$ on $\Gamma$ and $(J^\Gamma)_e=J_e$
elsewhere. Define $D_{\beta,J,\Gamma}(\sigma)=\exp\bigl(-2\beta\sum_{e\in\Gamma}J_e
q_\sigma(e)\bigr)$. For all real couplings and inverse temperature, $\langle
D_{\beta,J,\Gamma}\rangle_{\beta,J}=Z_{\beta,J^\Gamma}/Z_{\beta,J}$. No positivity assumption
on $\beta$ or $J$ is required.

Source: [E. Fradkin, *Disorder Operators and their Descendants* (§II.A, (2.2), (2.4), pp.
4–5)][fradkin2016disorder-v1] defines the uniform-ferromagnetic-coupling seam partition ratio.
The explicit insertion identity and extension to arbitrary real couplings and inverse
temperature are derived here. -/
theorem gibbsExpectation_disorderObservable (β : ℝ) (J : Bond L → ℝ)
    (Γ : Finset (Bond L)) :
    gibbsExpectation β J (disorderObservable β J Γ) =
      partition β (flipCouplings Γ J) / partition β J := by
  simp only [gibbsExpectation, weight_mul_disorderObservable, partition]

/-- Let $L$ be a positive integer and $V=(\mathbb Z/L\mathbb Z)^2$ the periodic sites. Indexed
bonds are $E=V\times\{\mathrm{false},\mathrm{true}\}$; for $e=(p,d)$, $t(e)=p+(1,0)$ if
$d=\mathrm{false}$ and $t(e)=p+(0,1)$ otherwise, with addition modulo $L$. For a Boolean spin
configuration $\sigma:V\to\{\mathrm{false},\mathrm{true}\}$, set $s_\sigma(p)=1$ if $\sigma(p)$
is true and $s_\sigma(p)=-1$ otherwise, and $q_\sigma(e)=s_\sigma(p)s_\sigma(t(e))$ for
$e=(p,d)$. For real bond couplings $J:E\to\mathbb R$, write $H_J(\sigma)=\sum_{e\in E}J_e
q_\sigma(e)$. For $\beta\in\mathbb R$, put
$Z_{\beta,J}=\sum_{\sigma:V\to\{\mathrm{false},\mathrm{true}\}}\exp(\beta H_J(\sigma))$. For
$O:(V\to\{\mathrm{false},\mathrm{true}\})\to\mathbb R$, set $\langle
O\rangle_{\beta,J}=\bigl(\sum_\sigma\exp(\beta H_J(\sigma))O(\sigma)\bigr)/Z_{\beta,J}$. Define
$D_{\beta,J,\Gamma}(\sigma)=\exp\bigl(-2\beta\sum_{e\in\Gamma}J_e q_\sigma(e)\bigr)$. For all
real $\beta$ and $J$ and finite $\Gamma\subseteq E$, $\langle
D_{\beta,J,\Gamma}\rangle_{\beta,J}>0$.

Source: Derived here from the finite periodic-lattice definitions stated in this description. -/
lemma gibbsExpectation_disorderObservable_pos (β : ℝ) (J : Bond L → ℝ)
    (Γ : Finset (Bond L)) : 0 < gibbsExpectation β J (disorderObservable β J Γ) := by
  rw [gibbsExpectation_disorderObservable]
  exact div_pos (partition_pos _ _) (partition_pos _ _)

/-- Let $L$ be a positive integer and $V=(\mathbb Z/L\mathbb Z)^2$ the periodic sites. Indexed
bonds are $E=V\times\{\mathrm{false},\mathrm{true}\}$; for $e=(p,d)$, $t(e)=p+(1,0)$ if
$d=\mathrm{false}$ and $t(e)=p+(0,1)$ otherwise, with addition modulo $L$. For a Boolean spin
configuration $\sigma:V\to\{\mathrm{false},\mathrm{true}\}$, set $s_\sigma(p)=1$ if $\sigma(p)$
is true and $s_\sigma(p)=-1$ otherwise, and $q_\sigma(e)=s_\sigma(p)s_\sigma(t(e))$ for
$e=(p,d)$. Define $D_{\beta,J,\Gamma}(\sigma)=\exp\bigl(-2\beta\sum_{e\in\Gamma}J_e
q_\sigma(e)\bigr)$. For every real $\beta$ and coupling function $J:E\to\mathbb R$,
$D_{\beta,J,\varnothing}(\sigma)=1$ for every spin configuration.

Source: Derived here from the finite periodic-lattice definitions stated in this description. -/
@[simp]
lemma disorderObservable_empty (β : ℝ) (J : Bond L → ℝ) (σ : IsingSite L → Bool) :
    disorderObservable β J ∅ σ = 1 := by
  simp [disorderObservable]

/-- Let $L$ be a positive integer and $V=(\mathbb Z/L\mathbb Z)^2$ the periodic sites. Indexed
bonds are $E=V\times\{\mathrm{false},\mathrm{true}\}$; for $e=(p,d)$, $t(e)=p+(1,0)$ if
$d=\mathrm{false}$ and $t(e)=p+(0,1)$ otherwise, with addition modulo $L$. For a Boolean spin
configuration $\sigma:V\to\{\mathrm{false},\mathrm{true}\}$, set $s_\sigma(p)=1$ if $\sigma(p)$
is true and $s_\sigma(p)=-1$ otherwise, and $q_\sigma(e)=s_\sigma(p)s_\sigma(t(e))$ for
$e=(p,d)$. For real bond couplings $J:E\to\mathbb R$, write $H_J(\sigma)=\sum_{e\in E}J_e
q_\sigma(e)$. For $\beta\in\mathbb R$, put
$Z_{\beta,J}=\sum_{\sigma:V\to\{\mathrm{false},\mathrm{true}\}}\exp(\beta H_J(\sigma))$. For
$O:(V\to\{\mathrm{false},\mathrm{true}\})\to\mathbb R$, set $\langle
O\rangle_{\beta,J}=\bigl(\sum_\sigma\exp(\beta H_J(\sigma))O(\sigma)\bigr)/Z_{\beta,J}$. For
all real $\beta$ and $J$, the constant-one observable has $\langle1\rangle_{\beta,J}=1$.

Source: Derived here from the finite periodic-lattice definitions stated in this description. -/
lemma gibbsExpectation_one (β : ℝ) (J : Bond L → ℝ) :
    gibbsExpectation β J (fun _ => 1) = 1 := by
  simp only [gibbsExpectation, mul_one]
  exact div_self (ne_of_gt (partition_pos β J))

/-! ## D. Local spin reindexing and cut deformations -/

/-- Let $L$ be a positive integer and $V=(\mathbb Z/L\mathbb Z)^2$ the periodic sites. For a
Boolean region mask $\eta:V\to\{\mathrm{false},\mathrm{true}\}$, let $F_\eta\sigma$ negate the
Boolean spin at $p$ if $\eta(p)$ is true and leave it unchanged otherwise. For every region
mask and spin configuration, $F_\eta(F_\eta\sigma)=\sigma$.

Source: Derived here from the finite periodic-lattice definitions stated in this description. -/
@[simp]
lemma flipSpins_involutive (η σ : IsingSite L → Bool) :
    flipSpins η (flipSpins η σ) = σ := by
  funext p
  cases h : η p <;> simp [flipSpins, h]

/-- Let $L$ be a positive integer and $V=(\mathbb Z/L\mathbb Z)^2$ the periodic sites. For a
Boolean region mask $\eta:V\to\{\mathrm{false},\mathrm{true}\}$, let $F_\eta\sigma$ negate the
Boolean spin at $p$ if $\eta(p)$ is true and leave it unchanged otherwise. The map $F_\eta$ is
an equivalence of all Boolean spin configurations, with inverse $F_\eta$ itself.

Source: The stated finite periodic-lattice data and index conventions are prescribed here. -/
def flipSpinsEquiv (η : IsingSite L → Bool) : (IsingSite L → Bool) ≃ (IsingSite L → Bool) where
  toFun := flipSpins η
  invFun := flipSpins η
  left_inv := flipSpins_involutive η
  right_inv := flipSpins_involutive η

/-- Let $L$ be a positive integer and $V=(\mathbb Z/L\mathbb Z)^2$ the periodic sites. Indexed
bonds are $E=V\times\{\mathrm{false},\mathrm{true}\}$; for $e=(p,d)$, $t(e)=p+(1,0)$ if
$d=\mathrm{false}$ and $t(e)=p+(0,1)$ otherwise, with addition modulo $L$. For a Boolean spin
configuration $\sigma:V\to\{\mathrm{false},\mathrm{true}\}$, set $s_\sigma(p)=1$ if $\sigma(p)$
is true and $s_\sigma(p)=-1$ otherwise, and $q_\sigma(e)=s_\sigma(p)s_\sigma(t(e))$ for
$e=(p,d)$. For a Boolean region mask $\eta:V\to\{\mathrm{false},\mathrm{true}\}$, let
$F_\eta\sigma$ negate the Boolean spin at $p$ if $\eta(p)$ is true and leave it unchanged
otherwise. Let $C_\eta=\{(p,d)\in E:\eta(p)\ne\eta(t(p,d))\}$. For every $J:E\to\mathbb R$ and
indexed bond $e\in E$, $J^{C_\eta}_e q_\sigma(e)=J_e q_{F_\eta\sigma}(e)$, where $J^{C_\eta}$
reverses $J$ on $C_\eta$.

Source: Derived here from the finite periodic-lattice definitions stated in this description. -/
lemma cut_term (J : Bond L → ℝ) (η σ : IsingSite L → Bool) (e : Bond L) :
    flipCouplings (cut η) J e * bondSpin σ e = J e * bondSpin (flipSpins η σ) e := by
  classical
  cases h₁ : η e.1 <;> cases h₂ : η (endpoint e) <;>
    cases h₃ : σ e.1 <;> cases h₄ : σ (endpoint e) <;>
    simp [flipCouplings, cut, bondSpin, flipSpins, spinValue, h₁, h₂, h₃, h₄]

/-- Let $L$ be a positive integer and $V=(\mathbb Z/L\mathbb Z)^2$ the periodic sites. Indexed
bonds are $E=V\times\{\mathrm{false},\mathrm{true}\}$; for $e=(p,d)$, $t(e)=p+(1,0)$ if
$d=\mathrm{false}$ and $t(e)=p+(0,1)$ otherwise, with addition modulo $L$. For a Boolean spin
configuration $\sigma:V\to\{\mathrm{false},\mathrm{true}\}$, set $s_\sigma(p)=1$ if $\sigma(p)$
is true and $s_\sigma(p)=-1$ otherwise, and $q_\sigma(e)=s_\sigma(p)s_\sigma(t(e))$ for
$e=(p,d)$. For real bond couplings $J:E\to\mathbb R$, write $H_J(\sigma)=\sum_{e\in E}J_e
q_\sigma(e)$. For a Boolean region mask $\eta:V\to\{\mathrm{false},\mathrm{true}\}$, let
$F_\eta\sigma$ negate the Boolean spin at $p$ if $\eta(p)$ is true and leave it unchanged
otherwise. Let $C_\eta=\{(p,d)\in E:\eta(p)\ne\eta(t(p,d))\}$. If $J^{C_\eta}$ reverses the
couplings on $C_\eta$, then $H_{J^{C_\eta}}(\sigma)=H_J(F_\eta\sigma)$ for every real $J$ and
spin configuration.

Source: Derived here from the finite periodic-lattice definitions stated in this description. -/
lemma exchange_flip_cut (J : Bond L → ℝ) (η σ : IsingSite L → Bool) :
    exchange (flipCouplings (cut η) J) σ = exchange J (flipSpins η σ) := by
  classical
  exact Finset.sum_congr rfl (fun e _ => cut_term J η σ e)

/-- Let $L$ be a positive integer and $V=(\mathbb Z/L\mathbb Z)^2$ the periodic sites. Indexed
bonds are $E=V\times\{\mathrm{false},\mathrm{true}\}$; for $e=(p,d)$, $t(e)=p+(1,0)$ if
$d=\mathrm{false}$ and $t(e)=p+(0,1)$ otherwise, with addition modulo $L$. For a Boolean spin
configuration $\sigma:V\to\{\mathrm{false},\mathrm{true}\}$, set $s_\sigma(p)=1$ if $\sigma(p)$
is true and $s_\sigma(p)=-1$ otherwise, and $q_\sigma(e)=s_\sigma(p)s_\sigma(t(e))$ for
$e=(p,d)$. For real bond couplings $J:E\to\mathbb R$, write $H_J(\sigma)=\sum_{e\in E}J_e
q_\sigma(e)$. For $\beta\in\mathbb R$, put
$Z_{\beta,J}=\sum_{\sigma:V\to\{\mathrm{false},\mathrm{true}\}}\exp(\beta H_J(\sigma))$. For a
Boolean region mask $\eta:V\to\{\mathrm{false},\mathrm{true}\}$, let $F_\eta\sigma$ negate the
Boolean spin at $p$ if $\eta(p)$ is true and leave it unchanged otherwise. Let
$C_\eta=\{(p,d)\in E:\eta(p)\ne\eta(t(p,d))\}$. If $J^{C_\eta}$ reverses the couplings on
$C_\eta$, then $Z_{\beta,J^{C_\eta}}=Z_{\beta,J}$ for every real $\beta$ and $J$. The indexed
sums retain all periodic self and parallel bonds.

Source: [E. Fradkin, *Disorder Operators and their Descendants* (§II.A, paragraph after (2.4),
p. 5)][fradkin2016disorder-v1] gives the single-site gauge argument for uniform coupling and
bond signs $\tau=\pm1$. The arbitrary-coupling and whole-region identities are derived here. -/
theorem partition_flip_cut (β : ℝ) (J : Bond L → ℝ) (η : IsingSite L → Bool) :
    partition β (flipCouplings (cut η) J) = partition β J := by
  classical
  simp only [partition, weight, exchange_flip_cut]
  exact Equiv.sum_comp (flipSpinsEquiv η) (fun σ => Real.exp (β * exchange J σ))

/-- Let $L$ be a positive integer and $V=(\mathbb Z/L\mathbb Z)^2$ the periodic sites. Indexed
bonds are $E=V\times\{\mathrm{false},\mathrm{true}\}$; for $e=(p,d)$, $t(e)=p+(1,0)$ if
$d=\mathrm{false}$ and $t(e)=p+(0,1)$ otherwise, with addition modulo $L$. For finite seams
$\Gamma,\Delta\subseteq E$ and real $J:E\to\mathbb R$,
$J^{\Gamma\mathbin\triangle\Delta}=(J^\Gamma)^\Delta$, where $J^A$ reverses $J$ precisely on a
seam $A$.

Source: Derived here from the finite periodic-lattice definitions stated in this description. -/
lemma flipCouplings_symmDiff (Γ Δ : Finset (Bond L)) (J : Bond L → ℝ) :
    flipCouplings (Γ ∆ Δ) J = flipCouplings Δ (flipCouplings Γ J) := by
  classical
  funext e
  by_cases hΓ : e ∈ Γ <;> by_cases hΔ : e ∈ Δ <;>
    simp [flipCouplings, Finset.mem_symmDiff, hΓ, hΔ]

/-- Let $L$ be a positive integer and $V=(\mathbb Z/L\mathbb Z)^2$ the periodic sites. Indexed
bonds are $E=V\times\{\mathrm{false},\mathrm{true}\}$; for $e=(p,d)$, $t(e)=p+(1,0)$ if
$d=\mathrm{false}$ and $t(e)=p+(0,1)$ otherwise, with addition modulo $L$. For a Boolean spin
configuration $\sigma:V\to\{\mathrm{false},\mathrm{true}\}$, set $s_\sigma(p)=1$ if $\sigma(p)$
is true and $s_\sigma(p)=-1$ otherwise, and $q_\sigma(e)=s_\sigma(p)s_\sigma(t(e))$ for
$e=(p,d)$. For real bond couplings $J:E\to\mathbb R$, write $H_J(\sigma)=\sum_{e\in E}J_e
q_\sigma(e)$. For $\beta\in\mathbb R$, put
$Z_{\beta,J}=\sum_{\sigma:V\to\{\mathrm{false},\mathrm{true}\}}\exp(\beta H_J(\sigma))$. For
$O:(V\to\{\mathrm{false},\mathrm{true}\})\to\mathbb R$, set $\langle
O\rangle_{\beta,J}=\bigl(\sum_\sigma\exp(\beta H_J(\sigma))O(\sigma)\bigr)/Z_{\beta,J}$. Define
$D_{\beta,J,\Gamma}(\sigma)=\exp\bigl(-2\beta\sum_{e\in\Gamma}J_e q_\sigma(e)\bigr)$. For a
Boolean region mask $\eta:V\to\{\mathrm{false},\mathrm{true}\}$, let $F_\eta\sigma$ negate the
Boolean spin at $p$ if $\eta(p)$ is true and leave it unchanged otherwise. Let
$C_\eta=\{(p,d)\in E:\eta(p)\ne\eta(t(p,d))\}$. For every real $\beta$, $J$ and finite seam
$\Gamma$, $\langle D_{\beta,J,\Gamma\mathbin\triangle C_\eta}\rangle_{\beta,J}=\langle
D_{\beta,J,\Gamma}\rangle_{\beta,J}$. This is cut-deformation invariance; different torus
winding sectors are not identified.

Source: [E. Fradkin, *Disorder Operators and their Descendants* (§II.A, gauge argument after
(2.4), pp. 5–6)][fradkin2016disorder-v1] argues path independence for uniform coupling. The
explicit insertion identity for arbitrary real couplings and region-cut deformations is derived
here from the Gibbs ratio and partition reindexing. -/
theorem gibbsExpectation_disorderObservable_cut (β : ℝ) (J : Bond L → ℝ)
    (Γ : Finset (Bond L)) (η : IsingSite L → Bool) :
    gibbsExpectation β J (disorderObservable β J (Γ ∆ cut η)) =
      gibbsExpectation β J (disorderObservable β J Γ) := by
  rw [gibbsExpectation_disorderObservable, gibbsExpectation_disorderObservable,
    flipCouplings_symmDiff, partition_flip_cut]

/-- Let $L$ be a positive integer and $V=(\mathbb Z/L\mathbb Z)^2$ the periodic sites. Indexed
bonds are $E=V\times\{\mathrm{false},\mathrm{true}\}$; for $e=(p,d)$, $t(e)=p+(1,0)$ if
$d=\mathrm{false}$ and $t(e)=p+(0,1)$ otherwise, with addition modulo $L$. For a Boolean spin
configuration $\sigma:V\to\{\mathrm{false},\mathrm{true}\}$, set $s_\sigma(p)=1$ if $\sigma(p)$
is true and $s_\sigma(p)=-1$ otherwise, and $q_\sigma(e)=s_\sigma(p)s_\sigma(t(e))$ for
$e=(p,d)$. Define $D_{\beta,J,\Gamma}(\sigma)=\exp\bigl(-2\beta\sum_{e\in\Gamma}J_e
q_\sigma(e)\bigr)$. For real $\beta$ and $J$, if an indexed bond $e=(p,d)$ satisfies $t(e)=p$,
then $D_{\beta,J,\{e\}}(\sigma)=\exp(-2\beta J_e)$ for every spin configuration.

Source: Derived here from the finite periodic-lattice definitions stated in this description. -/
lemma disorderObservable_self_bond (β : ℝ) (J : Bond L → ℝ) (e : Bond L)
    (he : endpoint e = e.1) (σ : IsingSite L → Bool) :
    disorderObservable β J {e} σ = Real.exp (-2 * β * J e) := by
  classical
  simp only [disorderObservable, Finset.sum_singleton, bondSpin, he]
  cases h : σ e.1 <;> simp [spinValue]


/-- Let $L$ be a positive integer and $V=(\mathbb Z/L\mathbb Z)^2$ the periodic sites. Indexed
bonds are $E=V\times\{\mathrm{false},\mathrm{true}\}$; for $e=(p,d)$, $t(e)=p+(1,0)$ if
$d=\mathrm{false}$ and $t(e)=p+(0,1)$ otherwise, with addition modulo $L$. For a Boolean spin
configuration $\sigma:V\to\{\mathrm{false},\mathrm{true}\}$, set $s_\sigma(p)=1$ if $\sigma(p)$
is true and $s_\sigma(p)=-1$ otherwise, and $q_\sigma(e)=s_\sigma(p)s_\sigma(t(e))$ for
$e=(p,d)$. For real bond couplings $J:E\to\mathbb R$, write $H_J(\sigma)=\sum_{e\in E}J_e
q_\sigma(e)$. For $\beta\in\mathbb R$, put
$Z_{\beta,J}=\sum_{\sigma:V\to\{\mathrm{false},\mathrm{true}\}}\exp(\beta H_J(\sigma))$. For
$O:(V\to\{\mathrm{false},\mathrm{true}\})\to\mathbb R$, set $\langle
O\rangle_{\beta,J}=\bigl(\sum_\sigma\exp(\beta H_J(\sigma))O(\sigma)\bigr)/Z_{\beta,J}$. For
every real constant $c$, inverse temperature $\beta$ and coupling function $J$, $\langle
c\rangle_{\beta,J}=c$.

Source: Derived here from the finite periodic-lattice definitions stated in this description. -/
lemma gibbsExpectation_const (β : ℝ) (J : Bond L → ℝ) (c : ℝ) :
    gibbsExpectation β J (fun _ => c) = c := by
  rw [gibbsExpectation, ← Finset.sum_mul]
  change partition β J * c / partition β J = c
  rw [mul_comm, mul_div_assoc, div_self (ne_of_gt (partition_pos β J)), mul_one]

/-- Let $L$ be a positive integer and $V=(\mathbb Z/L\mathbb Z)^2$ the periodic sites. Indexed
bonds are $E=V\times\{\mathrm{false},\mathrm{true}\}$; for $e=(p,d)$, $t(e)=p+(1,0)$ if
$d=\mathrm{false}$ and $t(e)=p+(0,1)$ otherwise, with addition modulo $L$. For a Boolean spin
configuration $\sigma:V\to\{\mathrm{false},\mathrm{true}\}$, set $s_\sigma(p)=1$ if $\sigma(p)$
is true and $s_\sigma(p)=-1$ otherwise, and $q_\sigma(e)=s_\sigma(p)s_\sigma(t(e))$ for
$e=(p,d)$. For real bond couplings $J:E\to\mathbb R$, write $H_J(\sigma)=\sum_{e\in E}J_e
q_\sigma(e)$. For $\beta\in\mathbb R$, put
$Z_{\beta,J}=\sum_{\sigma:V\to\{\mathrm{false},\mathrm{true}\}}\exp(\beta H_J(\sigma))$. For
every real coupling function $J:E\to\mathbb R$, $Z_{0,J}=2^{L^2}$, the number of Boolean
configurations on the periodic sites.

Source: Derived here from the finite periodic-lattice definitions stated in this description. -/
lemma partition_zero_beta (J : Bond L → ℝ) :
    partition 0 J = (2 : ℝ) ^ (L * L) := by
  simp [partition, weight, IsingSite, Fintype.card_prod]

end StatMech.Onsager.SquareLattice.DisorderLine
