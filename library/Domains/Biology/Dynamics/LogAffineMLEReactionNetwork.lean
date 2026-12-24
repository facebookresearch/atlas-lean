/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.ComplexBalanced
public import Domains.Biology.Dynamics.ComplexDetailedBalance
public import MathlibExt.Combinatorics.SimpleGraph.Lattice.CycleRank
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.ToLin
import CSLibExt.Coding.LinearCode
import Domains.Biology.Dynamics.ComplexBalancedStability
import Domains.Biology.Dynamics.DeficiencyZero.API
import Domains.Biology.Dynamics.DeficiencyZero.RankIdentities
import MathlibExt.Analysis.ODE.InvariantRegions
import MathlibExt.Dynamics.PolynomialNetworks.MassAction

/-!
# Detailed-balanced reaction networks computing log-affine maximum likelihood estimates

An integer design matrix `A ∈ ℤ^{d×m}` and a positive vector `c ∈ ℝ^m` define the log-affine model
`logAffineModel A c`: the positive probability vectors `p` with `log p - log c` in the real row
space of `A`. A finite set `Λ ⊆ ℤ^m` defines the reaction network `logAffineNetwork Λ`, with the
reactions `γ⁻ → γ⁺` and `γ⁺ → γ⁻` for `γ ∈ Λ` (`γ⁺`, `γ⁻` the positive and negative parts of `γ`),
and `logAffineRates Λ c` gives them the rate constants `c^{γ⁺}` and `c^{γ⁻}`.

## Main results

* `logAffineNetwork_mle`: let `(1, …, 1)` lie in the real row space of `A`, let `c` have positive
  entries, and let `Λ` lie in the integer kernel of `A` with real span containing the real kernel of
  `A`. Then the system is detailed balanced, its positive steady states form the scaled positive
  toric variety `scaledToricVariety A c`, its stoichiometric subspace is `ker A`, the row space of
  `A` is the orthogonal complement of that subspace, and `A x(t)` is constant along solutions. For
  data `u` with nonnegative entries, `u ≠ 0`, such that `u / ∑ u + ker A` meets the positive
  orthant, the maximum likelihood estimate of `u` is the only positive steady state in the
  compatibility class of `u / ∑ u` and is locally asymptotically stable there. The deficiency is
  `|Λ| - r - dim ker A`, with `r` the cycle rank of the undirected reaction graph, when `-γ ∉ Λ`
  for every `γ ∈ Λ`, and is `0` when `Λ` is linearly independent.
* Its parts: `massActionField_logAffineNetwork`, `isDetailedBalanced_logAffineRateMatrix`,
  `stoichiometricSubspace_logAffineNetwork`, `positiveSteadyStates_logAffineNetwork`,
  `isMLE_logAffineModel_iff`, `deficiency_logAffineNetwork` and
  `deficiency_logAffineNetwork_eq_zero`.

## References

* [O. Henriksson, C. Améndola, J. I. Rodriguez and P. Y. Yu, *Maximum likelihood estimation of
  log-affine models using detailed-balanced reaction networks*][henriksson2025logaffine]
-/

public section

open Finset Matrix MathlibExt.Biology.Dynamics.ComplexBalanced

namespace Domains.Biology.Dynamics.LogAffineMLE

-- Implementation notes. Detailed balance is `ComplexDetailedBalance.IsDetailedBalanced` on the
-- graph `logAffineRateMatrix Λ c`, whose vertices are the reaction ends. The positive steady states
-- come from the Horn–Jackson description `ReactionNetwork.positiveEquilibria_eq` at the
-- complex-balanced point `c`, and the identity `row A = (ker A)^⊥` from the dual of a parity-check
-- code, `Cslib.CodingTheory.LinearCode.dual_ofParityCheck`. The maximum likelihood estimate is
-- found with `exists_pos_sub_mem_log_orthogonal` and recognised by Gibbs' inequality. Uniqueness in
-- the compatibility class is `ReactionNetwork.existsUnique_equilibrium_of_isComplexBalanced`, and
-- stability is `ComplexBalancedStability.exists_solution_of_near`, `stable` and `attractive`.
-- Conservation of `A x` along solutions is `MetaMathlibExt.linear_invariant_of_hasDerivAt`. The
-- cycle rank is `StatMech.Lattice.nullity` of `ReactionNetwork.linkageGraph`; when `-γ ∉ Λ` for
-- every `γ ∈ Λ`, the edges of that graph correspond to the elements of `Λ`.

variable {d m : ℕ}

/-- **Log-affine model.** Let $d, m \ge 0$, let $A = (A_{ij}) \in \mathbb{Z}^{d \times m}$ be an
integer matrix, write $\operatorname{row}(A) \subseteq \mathbb{R}^m$ for the real span of its rows,
and let $c \in \mathbb{R}^m$. The log-affine model $\mathcal{M}_{A,c}$ is the set of vectors
$p \in \mathbb{R}^m$ with $p_j > 0$ for every $j$, $p_1 + \dots + p_m = 1$ and
$(\log p_1 - \log c_1, \dots, \log p_m - \log c_m) \in \operatorname{row}(A)$. For $c_j \le 0$,
$\log c_j$ is read with the conventions $\log 0 = 0$ and $\log x = \log |x|$ for $x < 0$.

Source: introduced here, for the log-affine model of [O. Henriksson, C. Améndola, J. I. Rodriguez
and P. Y. Yu, *Maximum likelihood estimation of log-affine models using detailed-balanced reaction
networks* (Definition 2.1, p. 3)][henriksson2025logaffine], which is defined there for
$c \in \mathbb{R}^m_{>0}$ and a design matrix $A$ whose row span contains $(1, \dots, 1)$, as the
set of points $p$ in the interior of the probability simplex with
$\log p \in \log c + \operatorname{row}(A)$. -/
def logAffineModel (A : Matrix (Fin d) (Fin m) ℤ) (c : Fin m → ℝ) : Set (Fin m → ℝ) :=
  {p | (∀ j, 0 < p j) ∧ ∑ j, p j = 1 ∧
    (fun j => Real.log (p j) - Real.log (c j)) ∈
      Submodule.span ℝ (Set.range fun i j => (A i j : ℝ))}

/-- **Scaled positive toric variety.** Let $d, m \ge 0$, let
$A = (A_{ij}) \in \mathbb{Z}^{d \times m}$ and $c \in \mathbb{R}^m$, and for $t \in \mathbb{R}^d$
with positive entries and $1 \le j \le m$ write $t^{a_j} = \prod_{i=1}^d t_i^{A_{ij}}$ (integer
powers), $a_j$ being the $j$-th column of $A$. The scaled positive toric variety
$\mathcal{X}_{A,c} \subseteq \mathbb{R}^m$ is the set of the vectors
$(c_1 t^{a_1}, \dots, c_m t^{a_m})$ for all $t \in \mathbb{R}^d$ with positive entries.

Source: introduced here, for the scaled positive toric variety of [O. Henriksson, C. Améndola, J. I.
Rodriguez and P. Y. Yu, *Maximum likelihood estimation of log-affine models using detailed-balanced
reaction networks* ((2.1) and (2.2), p. 3)][henriksson2025logaffine], which is defined there for
$c \in \mathbb{R}^m_{>0}$ and a design matrix whose row span contains $(1, \dots, 1)$. -/
def scaledToricVariety (A : Matrix (Fin d) (Fin m) ℤ) (c : Fin m → ℝ) : Set (Fin m → ℝ) :=
  {x | ∃ t : Fin d → ℝ, (∀ i, 0 < t i) ∧ x = fun j => c j * ∏ i, t i ^ A i j}

/-- **Maximum likelihood estimate.** Let $m \ge 0$, let $M \subseteq \mathbb{R}^m$ and
$u \in \mathbb{R}^m$. A vector $p \in \mathbb{R}^m$ is called a maximum likelihood estimate of $u$
in $M$, or MLE, when $p \in M$ and $\prod_{j=1}^m q_j^{u_j} \le \prod_{j=1}^m p_j^{u_j}$ for every
$q \in M$. Here $x^y$ is the real power: $x^y = e^{y \log x}$ for $x > 0$, $0^0 = 1$, $0^y = 0$ for
$y \ne 0$, and $x^y = e^{y \log |x|} \cos(\pi y)$ for $x < 0$.

Source: introduced here, for the maximum likelihood estimate of [O. Henriksson, C. Améndola, J. I.
Rodriguez and P. Y. Yu, *Maximum likelihood estimation of log-affine models using detailed-balanced
reaction networks* (§2, p. 5)][henriksson2025logaffine], which is defined there for a model $M$
contained in the probability simplex and data $u \in \mathbb{R}^m_{\ge 0} \setminus \{0\}$, as a
point of $M$ at which the likelihood $p \mapsto p_1^{u_1} \cdots p_m^{u_m}$ is largest. -/
def IsMLE (M : Set (Fin m → ℝ)) (u p : Fin m → ℝ) : Prop :=
  p ∈ M ∧ ∀ q ∈ M, ∏ j, q j ^ u j ≤ ∏ j, p j ^ u j

/-- **The reaction network $G_\Lambda$.** Let $m \ge 0$ and let $\Lambda \subseteq \mathbb{Z}^m$ be
a finite set. For $\gamma \in \mathbb{Z}^m$ define $\gamma^+, \gamma^- \in \mathbb{Z}^m_{\ge 0}$ by
$\gamma^+_j = \max(\gamma_j, 0)$ and $\gamma^-_j = \max(-\gamma_j, 0)$. The network $G_\Lambda$ has
the species $X_1, \dots, X_m$; its complexes are vectors $y \in \mathbb{Z}^m_{\ge 0}$, standing for
$y_1 X_1 + \dots + y_m X_m$; and for each $\gamma \in \Lambda$ it has two reactions: the one indexed
$(\gamma, \mathrm{true})$ turns $\gamma^-$ into $\gamma^+$, and the one indexed
$(\gamma, \mathrm{false})$ turns $\gamma^+$ into $\gamma^-$. Reactions coming from different
elements of $\Lambda$ remain different reactions, even when their source and product complexes
agree.

Source: introduced here, for the network $G_\Lambda$ of [O. Henriksson, C. Améndola, J. I. Rodriguez
and P. Y. Yu, *Maximum likelihood estimation of log-affine models using detailed-balanced reaction
networks* (Construction 4.1, p. 12)][henriksson2025logaffine], which is defined there for a finite
$\Lambda \subseteq \mathbb{Z}^m$ spanning the real kernel of a design matrix, a reaction network
being a simple directed graph on its complexes there (Definition 3.1, p. 7). -/
def logAffineNetwork (Λ : Finset (Fin m → ℤ)) : ReactionNetwork (Fin m) (Λ × Bool) where
  src r j := (if r.2 then -(r.1 : Fin m → ℤ) j else (r.1 : Fin m → ℤ) j).toNat
  prod r j := (if r.2 then (r.1 : Fin m → ℤ) j else -(r.1 : Fin m → ℤ) j).toNat

/-- **Rate constants of $G_{\Lambda,c}$.** Let $\Lambda \subseteq \mathbb{Z}^m$ be finite and
$c \in \mathbb{R}^m$; for $\gamma \in \mathbb{Z}^m$ let $\gamma^+_j = \max(\gamma_j, 0)$ and
$\gamma^-_j = \max(-\gamma_j, 0)$, and for $b \in \mathbb{Z}^m_{\ge 0}$ let
$c^b = \prod_{j=1}^m c_j^{b_j}$. The network $G_\Lambda$ has the reactions $\gamma^- \to \gamma^+$
and $\gamma^+ \to \gamma^-$ for each $\gamma \in \Lambda$, and $G_{\Lambda,c}$ is the mass-action
system on $G_\Lambda$ with rate constant $c^{\gamma^+}$ on $\gamma^- \to \gamma^+$ and
$c^{\gamma^-}$ on $\gamma^+ \to \gamma^-$: each reaction gets $c$ raised to its product complex.

Source: introduced here, for the rate constants of [O. Henriksson, C. Améndola, J. I. Rodriguez and
P. Y. Yu, *Maximum likelihood estimation of log-affine models using detailed-balanced reaction
networks* (Construction 4.1, p. 12)][henriksson2025logaffine], which are defined there for
$c \in \mathbb{R}^m_{>0}$. -/
noncomputable def logAffineRates (Λ : Finset (Fin m → ℤ)) (c : Fin m → ℝ) (r : Λ × Bool) : ℝ :=
  ∏ j, c j ^ (logAffineNetwork Λ).prod r j

/-- **$G_{\Lambda,c}$ as a graph on reaction ends.** Let $\Lambda \subseteq \mathbb{Z}^m$ be finite
and $c \in \mathbb{R}^m$; for $\gamma \in \mathbb{Z}^m$ let $\gamma^+_j = \max(\gamma_j, 0)$ and
$\gamma^-_j = \max(-\gamma_j, 0)$, and for $b \in \mathbb{Z}^m_{\ge 0}$ let
$c^b = \prod_j c_j^{b_j}$. This encodes $G_{\Lambda,c}$ (the network $G_\Lambda$ with rate constant
$c^{\gamma^+}$ on $\gamma^- \to \gamma^+$ and $c^{\gamma^-}$ on $\gamma^+ \to \gamma^-$, for
$\gamma \in \Lambda$) as a weighted directed graph with vertices labelled by complexes. There is one
vertex $(\gamma, b)$ for each $\gamma \in \Lambda$ and Boolean $b$, labelled $\gamma^-$ when $b$ is
true and $\gamma^+$ when $b$ is false. The weight matrix $\kappa$ has
$\kappa_{(\gamma,\mathrm{true}),(\gamma,\mathrm{false})} = c^{\gamma^+}$ (the reaction
$\gamma^- \to \gamma^+$ with its rate constant),
$\kappa_{(\gamma,\mathrm{false}),(\gamma,\mathrm{true})} = c^{\gamma^-}$ (the reaction
$\gamma^+ \to \gamma^-$ with its rate constant), and all its other entries are $0$.

Source: introduced here, for the system $G_{\Lambda,c}$ of [O. Henriksson, C. Améndola, J. I.
Rodriguez and P. Y. Yu, *Maximum likelihood estimation of log-affine models using detailed-balanced
reaction networks* (Construction 4.1, p. 12)][henriksson2025logaffine], which is defined there for
$c \in \mathbb{R}^m_{>0}$. -/
noncomputable def logAffineRateMatrix (Λ : Finset (Fin m → ℤ)) (c : Fin m → ℝ)
    (r r' : Λ × Bool) : ℝ :=
  if r' = (r.1, !r.2) then logAffineRates Λ c r else 0

-- Unfolds `logAffineModel`.
theorem mem_logAffineModel_iff {A : Matrix (Fin d) (Fin m) ℤ} {c p : Fin m → ℝ} :
    p ∈ logAffineModel A c ↔ (∀ j, 0 < p j) ∧ ∑ j, p j = 1 ∧
      (fun j => Real.log (p j) - Real.log (c j)) ∈
        Submodule.span ℝ (Set.range fun i j => (A i j : ℝ)) := by
  unfold logAffineModel
  exact Iff.rfl

-- Unfolds `scaledToricVariety`.
theorem mem_scaledToricVariety_iff {A : Matrix (Fin d) (Fin m) ℤ} {c x : Fin m → ℝ} :
    x ∈ scaledToricVariety A c ↔
      ∃ t : Fin d → ℝ, (∀ i, 0 < t i) ∧ x = fun j => c j * ∏ i, t i ^ A i j := by
  unfold scaledToricVariety
  exact Iff.rfl

-- Unfolds `IsMLE`.
theorem isMLE_iff {M : Set (Fin m → ℝ)} {u p : Fin m → ℝ} :
    IsMLE M u p ↔ p ∈ M ∧ ∀ q ∈ M, ∏ j, q j ^ u j ≤ ∏ j, p j ^ u j := by
  unfold IsMLE
  exact Iff.rfl

-- The source complexes of `logAffineNetwork`.
theorem logAffineNetwork_src (Λ : Finset (Fin m → ℤ)) (r : Λ × Bool) (j : Fin m) :
    (logAffineNetwork Λ).src r j =
      (if r.2 then -(r.1 : Fin m → ℤ) j else (r.1 : Fin m → ℤ) j).toNat := by
  unfold logAffineNetwork
  rfl

-- The product complexes of `logAffineNetwork`.
theorem logAffineNetwork_prod (Λ : Finset (Fin m → ℤ)) (r : Λ × Bool) (j : Fin m) :
    (logAffineNetwork Λ).prod r j =
      (if r.2 then (r.1 : Fin m → ℤ) j else -(r.1 : Fin m → ℤ) j).toNat := by
  unfold logAffineNetwork
  rfl

-- Unfolds `logAffineRates`.
theorem logAffineRates_apply (Λ : Finset (Fin m → ℤ)) (c : Fin m → ℝ) (r : Λ × Bool) :
    logAffineRates Λ c r = ∏ j, c j ^ (logAffineNetwork Λ).prod r j := by
  rw [logAffineRates]

-- Unfolds `logAffineRateMatrix`.
theorem logAffineRateMatrix_apply (Λ : Finset (Fin m → ℤ)) (c : Fin m → ℝ) (r r' : Λ × Bool) :
    logAffineRateMatrix Λ c r r' = if r' = (r.1, !r.2) then logAffineRates Λ c r else 0 := by
  rw [logAffineRateMatrix]

section Network

variable (Λ : Finset (Fin m → ℤ))

private theorem src_flip (r : Λ × Bool) :
    (logAffineNetwork Λ).src (r.1, !r.2) = (logAffineNetwork Λ).prod r := by
  obtain ⟨γ, b⟩ := r
  cases b <;> rfl

private theorem prod_flip (r : Λ × Bool) :
    (logAffineNetwork Λ).prod (r.1, !r.2) = (logAffineNetwork Λ).src r := by
  obtain ⟨γ, b⟩ := r
  cases b <;> rfl

/-- The reaction vector of reaction `(γ, b)` is `γ` for `b = true` and `-γ` otherwise. -/
private theorem reactionVector_eq (r : Λ × Bool) :
    (fun j => ((logAffineNetwork Λ).prod r j : ℝ) - (logAffineNetwork Λ).src r j) =
      if r.2 then fun j => ((r.1 : Fin m → ℤ) j : ℝ) else -fun j => ((r.1 : Fin m → ℤ) j : ℝ) := by
  obtain ⟨γ, b⟩ := r
  funext j
  cases b
  · have h := Int.toNat_sub_toNat_neg (-(γ : Fin m → ℤ) j)
    rw [neg_neg] at h
    have h' : (((-(γ : Fin m → ℤ) j).toNat : ℕ) : ℝ) - (((γ : Fin m → ℤ) j).toNat : ℕ) =
        -((γ : Fin m → ℤ) j : ℝ) := by exact_mod_cast h
    simpa [logAffineNetwork] using h'
  · have h' : ((((γ : Fin m → ℤ) j).toNat : ℕ) : ℝ) - ((-(γ : Fin m → ℤ) j).toNat : ℕ) =
        ((γ : Fin m → ℤ) j : ℝ) := by exact_mod_cast Int.toNat_sub_toNat_neg ((γ : Fin m → ℤ) j)
    simpa [logAffineNetwork] using h'

/-- The point `c` is a complex-balanced point of `G_{Λ,c}`. -/
private theorem isComplexBalanced_self (c : Fin m → ℝ) :
    (logAffineNetwork Λ).IsComplexBalanced (logAffineRates Λ c) c := by
  intro z
  let σ : (Λ × Bool) ≃ (Λ × Bool) :=
    { toFun := fun r => (r.1, !r.2)
      invFun := fun r => (r.1, !r.2)
      left_inv := fun r => by simp
      right_inv := fun r => by simp }
  refine Finset.sum_equiv σ (fun r => ?_) fun r _ => ?_
  · change r ∈ univ.filter (fun r => (logAffineNetwork Λ).src r = z) ↔
      (r.1, !r.2) ∈ univ.filter (fun r => (logAffineNetwork Λ).prod r = z)
    simp [prod_flip]
  · change logAffineRates Λ c r * ∏ s, c s ^ (logAffineNetwork Λ).src r s =
      logAffineRates Λ c (r.1, !r.2) * ∏ s, c s ^ (logAffineNetwork Λ).src (r.1, !r.2) s
    simp only [logAffineRates, prod_flip, src_flip]
    ring

private theorem stoichiometricSubspace_eq_span :
    (logAffineNetwork Λ).stoichiometricSubspace =
      Submodule.span ℝ ((fun γ : Fin m → ℤ => fun j => (γ j : ℝ)) '' (Λ : Set (Fin m → ℤ))) := by
  apply le_antisymm
  · rw [ReactionNetwork.stoichiometricSubspace, Submodule.span_le]
    rintro _ ⟨r, rfl⟩
    rw [SetLike.mem_coe]
    dsimp only
    rw [reactionVector_eq]
    obtain ⟨γ, b⟩ := r
    have hγ : (fun j => ((γ : Fin m → ℤ) j : ℝ)) ∈
        Submodule.span ℝ ((fun γ : Fin m → ℤ => fun j => (γ j : ℝ)) '' (Λ : Set (Fin m → ℤ))) :=
      Submodule.subset_span ⟨γ, γ.2, rfl⟩
    cases b
    · simpa using Submodule.neg_mem _ hγ
    · simpa using hγ
  · rw [Submodule.span_le]
    rintro _ ⟨γ, hγ, rfl⟩
    have h := Submodule.subset_span (R := ℝ)
      (Set.mem_range_self (f := fun r : Λ × Bool => fun s =>
        ((logAffineNetwork Λ).prod r s : ℝ) - (logAffineNetwork Λ).src r s) (⟨γ, hγ⟩, true))
    rw [reactionVector_eq] at h
    simpa [ReactionNetwork.stoichiometricSubspace] using h

end Network

/-- **The stoichiometric subspace of $G_\Lambda$ is $\ker(A)$.** Let $A \in \mathbb{Z}^{d \times m}$
and write $\ker(A) \subseteq \mathbb{R}^m$ for its real kernel. Let $\Lambda \subseteq \mathbb{Z}^m$
be a finite set with $A\gamma = 0$ for every $\gamma \in \Lambda$ whose real span contains
$\ker(A)$, and let $G_\Lambda$ be the network with the reactions $\gamma^- \to \gamma^+$ and
$\gamma^+ \to \gamma^-$ for $\gamma \in \Lambda$, where $\gamma^+_j = \max(\gamma_j, 0)$ and
$\gamma^-_j = \max(-\gamma_j, 0)$. Then the stoichiometric subspace of $G_\Lambda$, the real span of
the vectors $y' - y$ over its reactions $y \to y'$, is $\ker(A)$.

Source: [O. Henriksson, C. Améndola, J. I. Rodriguez and P. Y. Yu, *Maximum likelihood estimation of
log-affine models using detailed-balanced reaction networks* (§4, p. 12, and Remark 4.3,
p. 12)][henriksson2025logaffine], which state it there for a design matrix whose row span contains
$(1, \dots, 1)$. -/
theorem stoichiometricSubspace_logAffineNetwork {A : Matrix (Fin d) (Fin m) ℤ}
    {Λ : Finset (Fin m → ℤ)} (hΛ : ∀ γ ∈ Λ, A *ᵥ γ = 0)
    (hspan : LinearMap.ker (A.map ((↑) : ℤ → ℝ)).mulVecLin ≤
      Submodule.span ℝ ((fun γ : Fin m → ℤ => fun j => (γ j : ℝ)) '' (Λ : Set (Fin m → ℤ)))) :
    (logAffineNetwork Λ).stoichiometricSubspace =
      LinearMap.ker (A.map ((↑) : ℤ → ℝ)).mulVecLin := by
  rw [stoichiometricSubspace_eq_span]
  refine le_antisymm ?_ hspan
  rw [Submodule.span_le]
  rintro _ ⟨γ, hγ, rfl⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker, Matrix.mulVecLin_apply]
  funext i
  have h := RingHom.map_mulVec (Int.castRingHom ℝ) A γ i
  simp only [hΛ γ hγ, Pi.zero_apply, map_zero] at h
  exact h.symm

/-- The real row space of `A` is the orthogonal complement of its real kernel. -/
private theorem mem_span_rows_iff {A : Matrix (Fin d) (Fin m) ℤ} {μ : Fin m → ℝ} :
    μ ∈ Submodule.span ℝ (Set.range fun i j => (A i j : ℝ)) ↔
      ∀ v ∈ LinearMap.ker (A.map ((↑) : ℤ → ℝ)).mulVecLin, μ ⬝ᵥ v = 0 := by
  have h := Cslib.CodingTheory.LinearCode.dual_ofParityCheck (A.map ((↑) : ℤ → ℝ))
  change μ ∈ Submodule.span ℝ (Set.range (A.map ((↑) : ℤ → ℝ)).row) ↔ _
  rw [← Cslib.CodingTheory.LinearCode.mem_ofGenerator_iff_mem_span_rows, ← h,
    Cslib.CodingTheory.LinearCode.mem_dual]
  rfl

/-- A positive vector lies in the scaled toric variety exactly when its logarithm differs from that
of `c` by a vector of the row space. -/
private theorem mem_scaledToricVariety_iff_log {A : Matrix (Fin d) (Fin m) ℤ} {c : Fin m → ℝ}
    (hc : ∀ j, 0 < c j) {x : Fin m → ℝ} :
    x ∈ scaledToricVariety A c ↔ (∀ j, 0 < x j) ∧
      (fun j => Real.log (x j) - Real.log (c j)) ∈
        Submodule.span ℝ (Set.range fun i j => (A i j : ℝ)) := by
  have key : ∀ t : Fin d → ℝ, (∀ i, 0 < t i) → ∀ j,
      Real.log (c j * ∏ i, t i ^ A i j) - Real.log (c j) = ∑ i, Real.log (t i) * (A i j : ℝ) := by
    intro t ht j
    have hp : ∀ i ∈ (univ : Finset (Fin d)), t i ^ A i j ≠ 0 := fun i _ => (zpow_pos (ht i) _).ne'
    rw [Real.log_mul (hc j).ne' (Finset.prod_ne_zero_iff.mpr hp), add_sub_cancel_left,
      Real.log_prod hp]
    simp [Real.log_zpow, mul_comm]
  constructor
  · rintro ⟨t, ht, rfl⟩
    refine ⟨fun j => mul_pos (hc j) (Finset.prod_pos fun i _ => zpow_pos (ht i) _), ?_⟩
    rw [Submodule.mem_span_range_iff_exists_fun]
    exact ⟨fun i => Real.log (t i), funext fun j => by simp [Finset.sum_apply, key t ht j]⟩
  · rintro ⟨hx, hμ⟩
    obtain ⟨θ, hθ⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hμ
    refine ⟨fun i => Real.exp (θ i), fun i => Real.exp_pos _, funext fun j => ?_⟩
    have hpos : 0 < c j * ∏ i, Real.exp (θ i) ^ A i j :=
      mul_pos (hc j) (Finset.prod_pos fun i _ => zpow_pos (Real.exp_pos _) _)
    apply Real.log_injOn_pos (Set.mem_Ioi.mpr (hx j)) (Set.mem_Ioi.mpr hpos)
    have h1 := key (fun i => Real.exp (θ i)) (fun i => Real.exp_pos _) j
    have h2 := congrFun hθ j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Real.log_exp] at h1 h2
    linarith

/-- **$G_{\Lambda,c}$ is detailed balanced.** Let $\Lambda \subseteq \mathbb{Z}^m$ be finite and let
$c \in \mathbb{R}^m$ have positive entries; for $\gamma \in \mathbb{Z}^m$ let
$\gamma^+_j = \max(\gamma_j, 0)$ and $\gamma^-_j = \max(-\gamma_j, 0)$, and for $x \in \mathbb{R}^m$
and $b \in \mathbb{Z}^m_{\ge 0}$ let $x^b = \prod_j x_j^{b_j}$. Write $G_{\Lambda,c}$ (rate constant
$c^{\gamma^+}$ on $\gamma^- \to \gamma^+$ and $c^{\gamma^-}$ on $\gamma^+ \to \gamma^-$ for
$\gamma \in \Lambda$) as the weighted directed graph with one vertex $(\gamma, b)$ for each
$\gamma \in \Lambda$ and Boolean $b$, labelled $y_{(\gamma,\mathrm{true})} = \gamma^-$ and
$y_{(\gamma,\mathrm{false})} = \gamma^+$, with weights
$\kappa_{(\gamma,\mathrm{true}),(\gamma,\mathrm{false})} = c^{\gamma^+}$ (the reaction
$\gamma^- \to \gamma^+$), $\kappa_{(\gamma,\mathrm{false}),(\gamma,\mathrm{true})} = c^{\gamma^-}$
(the reaction $\gamma^+ \to \gamma^-$) and all other weights $0$. Then $G_{\Lambda,c}$ is detailed
balanced: some $x \in \mathbb{R}^m$ with positive entries has
$\kappa_{vw}\, x^{y_v} = \kappa_{wv}\, x^{y_w}$ for all vertices $v$ and $w$.

Source: [O. Henriksson, C. Améndola, J. I. Rodriguez and P. Y. Yu, *Maximum likelihood estimation of
log-affine models using detailed-balanced reaction networks* (Theorem 4.2,
p. 12)][henriksson2025logaffine], which states it there for $\Lambda \subseteq \ker_{\mathbb{Z}}(A)$
spanning $\ker(A)$, for a design matrix $A$ whose row span contains $(1, \dots, 1)$, with detailed
balance as in Definition 3.4 (p. 8). -/
theorem isDetailedBalanced_logAffineRateMatrix (Λ : Finset (Fin m → ℤ)) {c : Fin m → ℝ}
    (hc : ∀ j, 0 < c j) :
    ComplexDetailedBalance.IsDetailedBalanced (logAffineNetwork Λ).src
      (logAffineRateMatrix Λ c) := by
  refine ⟨c, hc, fun i j => ?_⟩
  simp only [logAffineRateMatrix]
  split_ifs with h1 h2 h2
  · subst h1
    simp only [ComplexDetailedBalance.monomial, logAffineRates, src_flip, prod_flip]
    ring
  · exact absurd (by subst h1; simp) h2
  · exact absurd (by subst h2; simp) h1
  · rw [zero_mul, zero_mul]

/-- **Steady states of $G_{\Lambda,c}$ with positive entries.** Let
$A = (A_{ij}) \in \mathbb{Z}^{d \times m}$ with real kernel $\ker(A) \subseteq \mathbb{R}^m$, let
$c \in \mathbb{R}^m$ have positive entries, and let $\Lambda \subseteq \mathbb{Z}^m$ be a finite set
with $A\gamma = 0$ for every $\gamma \in \Lambda$ whose real span contains $\ker(A)$. For
$\gamma \in \mathbb{Z}^m$ let $\gamma^+_j = \max(\gamma_j, 0)$ and
$\gamma^-_j = \max(-\gamma_j, 0)$, and for $x \in \mathbb{R}^m$ and $b \in \mathbb{Z}^m_{\ge 0}$ let
$x^b = \prod_j x_j^{b_j}$. Let $f(x) = \sum \kappa\, x^{y} (y' - y)$ be the mass-action vector field
of $G_{\Lambda,c}$, summed over its reactions $y \to y'$ with rate constants $\kappa$: the reactions
$\gamma^- \to \gamma^+$, with rate constant $c^{\gamma^+}$, and $\gamma^+ \to \gamma^-$, with rate
constant $c^{\gamma^-}$, for $\gamma \in \Lambda$. Then the zeros of $f$ with positive entries are
exactly the points of the scaled positive toric variety
$\mathcal{X}_{A,c} = \{(c_1 t^{a_1}, \dots, c_m t^{a_m}) : t \in \mathbb{R}^d_{>0}\}$, where
$t^{a_j} = \prod_i t_i^{A_{ij}}$.

Source: [O. Henriksson, C. Améndola, J. I. Rodriguez and P. Y. Yu, *Maximum likelihood estimation of
log-affine models using detailed-balanced reaction networks* (Theorem 4.2,
p. 12)][henriksson2025logaffine], which states it there for a design matrix whose row span contains
$(1, \dots, 1)$. -/
theorem positiveSteadyStates_logAffineNetwork {A : Matrix (Fin d) (Fin m) ℤ} {c : Fin m → ℝ}
    (hc : ∀ j, 0 < c j) {Λ : Finset (Fin m → ℤ)} (hΛ : ∀ γ ∈ Λ, A *ᵥ γ = 0)
    (hspan : LinearMap.ker (A.map ((↑) : ℤ → ℝ)).mulVecLin ≤
      Submodule.span ℝ ((fun γ : Fin m → ℤ => fun j => (γ j : ℝ)) '' (Λ : Set (Fin m → ℤ)))) :
    {x | (∀ j, 0 < x j) ∧ (logAffineNetwork Λ).massActionField (logAffineRates Λ c) x = 0} =
      scaledToricVariety A c := by
  have hk : ∀ r, 0 < logAffineRates Λ c r := fun r => Finset.prod_pos fun j _ => pow_pos (hc j) _
  rw [ReactionNetwork.positiveEquilibria_eq _ hk hc (isComplexBalanced_self Λ c),
    stoichiometricSubspace_logAffineNetwork hΛ hspan]
  ext x
  rw [Set.mem_ofPred_eq, mem_scaledToricVariety_iff_log hc, mem_span_rows_iff]

private theorem likelihood_eq_exp {u q : Fin m → ℝ} (hq : ∀ j, 0 < q j) :
    ∏ j, q j ^ u j = Real.exp (∑ j, u j * Real.log (q j)) := by
  have hpos : ∀ j ∈ (univ : Finset (Fin m)), 0 < q j ^ u j := fun j _ =>
    Real.rpow_pos_of_pos (hq j) _
  rw [← Real.exp_log (Finset.prod_pos hpos), Real.log_prod fun j hj => (hpos j hj).ne']
  simp only [Real.log_rpow (hq _)]

/-- Gibbs' inequality on the log-affine model. -/
private theorem sum_mul_log_le {A : Matrix (Fin d) (Fin m) ℤ} {c u p q : Fin m → ℝ}
    (hu : 0 < ∑ j, u j) (hp : p ∈ logAffineModel A c) (hq : q ∈ logAffineModel A c)
    (hker : p - (∑ j, u j)⁻¹ • u ∈ LinearMap.ker (A.map ((↑) : ℤ → ℝ)).mulVecLin) :
    ∑ j, u j * Real.log (q j) ≤ ∑ j, u j * Real.log (p j) ∧
      (q ≠ p → ∑ j, u j * Real.log (q j) < ∑ j, u j * Real.log (p j)) := by
  obtain ⟨hp0, hp1, hpl⟩ := hp
  obtain ⟨hq0, hq1, hql⟩ := hq
  set μ : Fin m → ℝ := fun j => Real.log (q j) - Real.log (p j) with hμ_def
  have hμ : μ ∈ Submodule.span ℝ (Set.range fun i j => (A i j : ℝ)) := by
    have h := Submodule.sub_mem _ hql hpl
    convert h using 1
    funext j
    simp [μ]
  have h0 : μ ⬝ᵥ (p - (∑ j, u j)⁻¹ • u) = 0 := mem_span_rows_iff.mp hμ _ hker
  have hsplit : ∑ j, u j * μ j = (∑ j, u j) * ∑ j, p j * μ j := by
    simp only [dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub,
      Finset.sum_sub_distrib, sub_eq_zero] at h0
    have h1 : ∑ j, μ j * ((∑ i, u i)⁻¹ * u j) = (∑ i, u i)⁻¹ * ∑ j, u j * μ j := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [h1] at h0
    have h2 : ∑ j, p j * μ j = ∑ j, μ j * p j := Finset.sum_congr rfl fun j _ => mul_comm _ _
    rw [h2, h0, ← mul_assoc, mul_inv_cancel₀ hu.ne', one_mul]
  have hterm : ∀ j, p j * μ j ≤ q j - p j := by
    intro j
    have h := Real.log_le_sub_one_of_pos (div_pos (hq0 j) (hp0 j))
    rw [Real.log_div (hq0 j).ne' (hp0 j).ne'] at h
    calc p j * μ j ≤ p j * (q j / p j - 1) := mul_le_mul_of_nonneg_left h (hp0 j).le
      _ = q j - p j := by rw [mul_sub, mul_div_cancel₀ _ (hp0 j).ne', mul_one]
  have hsum0 : ∑ j, (q j - p j) = 0 := by rw [Finset.sum_sub_distrib, hp1, hq1, sub_self]
  have hle : ∑ j, p j * μ j ≤ 0 := hsum0 ▸ Finset.sum_le_sum fun j _ => hterm j
  have key : ∑ j, u j * Real.log (q j) - ∑ j, u j * Real.log (p j) = ∑ j, u j * μ j := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by simp [μ, mul_sub]
  refine ⟨?_, fun hne => ?_⟩
  · have := mul_nonpos_of_nonneg_of_nonpos hu.le hle
    linarith
  · obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
    have hstrict : p j * μ j < q j - p j := by
      have hne1 : q j / p j ≠ 1 := fun h => hj ((div_eq_one_iff_eq (hp0 j).ne').mp h)
      have h := Real.log_lt_sub_one_of_pos (div_pos (hq0 j) (hp0 j)) hne1
      rw [Real.log_div (hq0 j).ne' (hp0 j).ne'] at h
      calc p j * μ j < p j * (q j / p j - 1) := mul_lt_mul_of_pos_left h (hp0 j)
        _ = q j - p j := by rw [mul_sub, mul_div_cancel₀ _ (hp0 j).ne', mul_one]
    have hlt : ∑ j, p j * μ j < 0 :=
      hsum0 ▸ Finset.sum_lt_sum (fun j _ => hterm j) ⟨j, Finset.mem_univ j, hstrict⟩
    have := mul_neg_of_pos_of_neg hu hlt
    linarith

/-- **The MLE of a log-affine model.** Let $A \in \mathbb{Z}^{d \times m}$, write
$\ker(A) \subseteq \mathbb{R}^m$ for its real kernel and $\operatorname{row}(A)$ for the real span
of its rows, let $c \in \mathbb{R}^m$, and let $\mathcal{M}_{A,c}$ be the set of
$p \in \mathbb{R}^m$ with positive entries summing to $1$ and
$(\log p_j - \log c_j)_{j} \in \operatorname{row}(A)$. For $c_j \le 0$, $\log c_j$ is read with the
conventions $\log 0 = 0$ and $\log x = \log |x|$ for $x < 0$. Let $u \in \mathbb{R}^m$ have
nonnegative entries, $u \ne 0$, and put $\bar u = u / (u_1 + \dots + u_m)$. If
$p \in \mathcal{M}_{A,c}$ and $p - \bar u \in \ker(A)$, then $p$ is the only maximum likelihood
estimate of $u$ in $\mathcal{M}_{A,c}$: a vector $q$ lies in $\mathcal{M}_{A,c}$ and satisfies
$\prod_j r_j^{u_j} \le \prod_j q_j^{u_j}$ for all $r \in \mathcal{M}_{A,c}$ (real powers) exactly
when $q = p$.

Source: [O. Henriksson, C. Améndola, J. I. Rodriguez and P. Y. Yu, *Maximum likelihood estimation of
log-affine models using detailed-balanced reaction networks* (Theorem 2.5,
p. 5)][henriksson2025logaffine], which states there that, for $c \in \mathbb{R}^m_{>0}$, a design
matrix $A$ whose row span contains $(1, \dots, 1)$ and $\bar u + \ker(A)$ meeting
$\mathbb{R}^m_{>0}$, the unique $\hat p$ in the closure of $\mathcal{X}_{A,c}$ with
$A \hat p = A \bar u$ has positive entries and is the MLE of $u$ in $\mathcal{M}_{A,c}$. -/
theorem isMLE_logAffineModel_iff {A : Matrix (Fin d) (Fin m) ℤ} {c u p : Fin m → ℝ}
    (hu : ∀ j, 0 ≤ u j) (hu0 : u ≠ 0) (hp : p ∈ logAffineModel A c)
    (hker : p - (∑ j, u j)⁻¹ • u ∈ LinearMap.ker (A.map ((↑) : ℤ → ℝ)).mulVecLin)
    (q : Fin m → ℝ) : IsMLE (logAffineModel A c) u q ↔ q = p := by
  have hpos : 0 < ∑ j, u j := Fintype.sum_pos (lt_of_le_of_ne hu (Ne.symm hu0))
  constructor
  · rintro ⟨hqM, hmax⟩
    by_contra hne
    have h1 := hmax p hp
    rw [likelihood_eq_exp hp.1, likelihood_eq_exp hqM.1] at h1
    exact absurd (Real.exp_le_exp.mp h1) (not_le.mpr ((sum_mul_log_le hpos hp hqM hker).2 hne))
  · rintro rfl
    refine ⟨hp, fun q' hq' => ?_⟩
    rw [likelihood_eq_exp hq'.1, likelihood_eq_exp hp.1]
    exact Real.exp_le_exp.mpr (sum_mul_log_le hpos hp hq' hker).1

/-- **The vector field of $G_{\Lambda,c}$.** Let $\Lambda \subseteq \mathbb{Z}^m$ be finite and
$c \in \mathbb{R}^m$; for $\gamma \in \mathbb{Z}^m$ let $\gamma^+_j = \max(\gamma_j, 0)$ and
$\gamma^-_j = \max(-\gamma_j, 0)$, and for $x \in \mathbb{R}^m$ and $b \in \mathbb{Z}^m_{\ge 0}$ let
$x^b = \prod_{j=1}^m x_j^{b_j}$. Write $G_{\Lambda,c}$ for the mass-action system with the reactions
$\gamma^- \to \gamma^+$, rate constant $c^{\gamma^+}$, and $\gamma^+ \to \gamma^-$, rate constant
$c^{\gamma^-}$, for $\gamma \in \Lambda$, and let $f(x) = \sum \kappa\, x^{y} (y' - y)$ be its
mass-action vector field, summed over its reactions $y \to y'$ with rate constants $\kappa$. Then
for every $x \in \mathbb{R}^m$,
$$f(x) = \sum_{\gamma \in \Lambda} (c^{\gamma^+} x^{\gamma^-} - c^{\gamma^-} x^{\gamma^+}) \gamma.$$

Source: [O. Henriksson, C. Améndola, J. I. Rodriguez and P. Y. Yu, *Maximum likelihood estimation of
log-affine models using detailed-balanced reaction networks* (Construction 4.1,
p. 12)][henriksson2025logaffine], which states it there for $c \in \mathbb{R}^m_{>0}$ and $\Lambda$
spanning the real kernel of a design matrix. -/
theorem massActionField_logAffineNetwork (Λ : Finset (Fin m → ℤ)) (c x : Fin m → ℝ) :
    (logAffineNetwork Λ).massActionField (logAffineRates Λ c) x =
      ∑ γ ∈ Λ, ((∏ j, c j ^ (γ j).toNat) * (∏ j, x j ^ (-γ j).toNat) -
        (∏ j, c j ^ (-γ j).toNat) * (∏ j, x j ^ (γ j).toNat)) • fun j => (γ j : ℝ) := by
  funext s
  simp only [ReactionNetwork.massActionField, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Fintype.sum_prod_type, ← Finset.sum_coe_sort Λ]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [Fintype.sum_bool]
  have ht := congrFun (reactionVector_eq Λ (γ, true)) s
  have hf := congrFun (reactionVector_eq Λ (γ, false)) s
  simp only [ite_true, Bool.false_eq_true, ite_false, Pi.neg_apply] at ht hf
  rw [mul_assoc, ht, mul_assoc, hf]
  simp only [logAffineRates, logAffineNetwork, ite_true, Bool.false_eq_true, ite_false]
  ring

/-- When `-γ ∉ Λ` for every `γ ∈ Λ`, the undirected reaction graph of `G_Λ` has one edge for each
element of `Λ`. -/
private theorem ncard_edgeSet_linkageGraph {Λ : Finset (Fin m → ℤ)}
    (hopp : ∀ γ ∈ Λ, -γ ∉ Λ) :
    (logAffineNetwork Λ).linkageGraph.edgeSet.ncard = Λ.card := by
  classical
  set N := logAffineNetwork Λ with hN
  let s : Λ → N.complexes := fun γ => ⟨N.src (γ, true), ReactionNetwork.src_mem_complexes _⟩
  let t : Λ → N.complexes := fun γ => ⟨N.prod (γ, true), ReactionNetwork.prod_mem_complexes _⟩
  let e : Λ → Sym2 N.complexes := fun γ => s(s γ, t γ)
  have hrec : ∀ γ : Λ, (fun j => ((N.prod (γ, true) j : ℕ) : ℤ) - (N.src (γ, true) j : ℤ)) =
      (γ : Fin m → ℤ) := fun γ => funext fun j => Int.toNat_sub_toNat_neg _
  have hReacts : ∀ a b : N.complexes,
      N.Reacts a b ↔ ∃ γ, (s γ = a ∧ t γ = b) ∨ (s γ = b ∧ t γ = a) := by
    intro a b
    constructor
    · rintro ⟨⟨γ, (_ | _)⟩, h1, h2⟩
      · exact ⟨γ, Or.inr ⟨Subtype.ext h2, Subtype.ext h1⟩⟩
      · exact ⟨γ, Or.inl ⟨Subtype.ext h1, Subtype.ext h2⟩⟩
    · rintro ⟨γ, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact ⟨(γ, true), rfl, rfl⟩
      · exact ⟨(γ, false), rfl, rfl⟩
  have hst : ∀ γ : Λ, s γ ≠ t γ := by
    intro γ h
    have h0 : (γ : Fin m → ℤ) = 0 := by
      rw [← hrec γ]
      funext j
      have hj := congrFun (congrArg Subtype.val h) j
      simp only [s, t] at hj
      simp [hj]
    apply hopp γ γ.2
    rw [h0, neg_zero, ← h0]
    exact γ.2
  have hedge : N.linkageGraph.edgeSet = Set.range e := by
    ext z
    induction z using Sym2.ind with
    | _ a b =>
      rw [SimpleGraph.mem_edgeSet, ReactionNetwork.linkageGraph_adj, Set.mem_range]
      constructor
      · rintro ⟨-, h⟩
        obtain ⟨γ, hγ⟩ : ∃ γ, (s γ = a ∧ t γ = b) ∨ (s γ = b ∧ t γ = a) := by
          rcases h with h | h
          · exact (hReacts a b).mp h
          · obtain ⟨γ, hγ⟩ := (hReacts b a).mp h
            exact ⟨γ, hγ.symm⟩
        exact ⟨γ, Sym2.eq_iff.mpr hγ⟩
      · rintro ⟨γ, hγ⟩
        rcases Sym2.eq_iff.mp hγ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨hst γ, Or.inl ((hReacts _ _).mpr ⟨γ, Or.inl ⟨rfl, rfl⟩⟩)⟩
        · exact ⟨(hst γ).symm, Or.inl ((hReacts _ _).mpr ⟨γ, Or.inr ⟨rfl, rfl⟩⟩)⟩
  have hinj : Function.Injective e := by
    intro γ γ' h
    rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · apply Subtype.ext
      rw [← hrec γ, ← hrec γ']
      funext j
      have h1' := congrFun (congrArg Subtype.val h1) j
      have h2' := congrFun (congrArg Subtype.val h2) j
      simp only [s, t] at h1' h2'
      simp [h1', h2']
    · exfalso
      have hneg : (γ : Fin m → ℤ) = -(γ' : Fin m → ℤ) := by
        rw [← hrec γ, ← hrec γ']
        funext j
        have h1' := congrFun (congrArg Subtype.val h1) j
        have h2' := congrFun (congrArg Subtype.val h2) j
        simp only [s, t] at h1' h2'
        simp [h1', h2']
      exact hopp γ' γ'.2 (hneg ▸ γ.2)
  rw [hedge, Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_coe]

/-- **The deficiency of $G_\Lambda$.** Let $A \in \mathbb{Z}^{d \times m}$ with real kernel
$\ker(A) \subseteq \mathbb{R}^m$, and let $\Lambda \subseteq \mathbb{Z}^m$ be a finite set with
$A\gamma = 0$ for every $\gamma \in \Lambda$, whose real span contains $\ker(A)$, and with
$-\gamma \notin \Lambda$ for every $\gamma \in \Lambda$ (which also rules out $0 \in \Lambda$). Let
$G_\Lambda$ be the network with the reactions $\gamma^- \to \gamma^+$ and $\gamma^+ \to \gamma^-$
for $\gamma \in \Lambda$, where $\gamma^+_j = \max(\gamma_j, 0)$ and
$\gamma^-_j = \max(-\gamma_j, 0)$; let $n$ be the number of its complexes and $S$ its stoichiometric
subspace. Let $U$ be its undirected reaction graph, whose vertices are the complexes and in which
two different complexes are adjacent when one reacts to the other; let $\ell$ be the number of
connected components of $U$, $e$ the number of its edges and $r = e + \ell - n$ (a difference of
natural numbers, truncated at $0$) the cycle rank of $U$. Then the deficiency $n - \ell - \dim S$ of
$G_\Lambda$ equals $|\Lambda| - r - \dim \ker(A)$. The condition on opposite vectors cannot be
dropped: for the one-row matrix $A = (1\ 1)$ and $\Lambda = \{(1, -1), (-1, 1)\}$ the two sides
differ.

Source: [O. Henriksson, C. Améndola, J. I. Rodriguez and P. Y. Yu, *Maximum likelihood estimation of
log-affine models using detailed-balanced reaction networks* (Theorem 5.5(a),
p. 17)][henriksson2025logaffine], which states it there for finite
$\Lambda \subseteq \ker_{\mathbb{Z}}(A)$ spanning $\ker(A)$, with $r$ the cycle rank (number of
independent cycles) of the undirected graph underlying $G_\Lambda$; the condition on opposite
vectors and the example are derived here. -/
theorem deficiency_logAffineNetwork {A : Matrix (Fin d) (Fin m) ℤ} {Λ : Finset (Fin m → ℤ)}
    (hΛ : ∀ γ ∈ Λ, A *ᵥ γ = 0)
    (hspan : LinearMap.ker (A.map ((↑) : ℤ → ℝ)).mulVecLin ≤
      Submodule.span ℝ ((fun γ : Fin m → ℤ => fun j => (γ j : ℝ)) '' (Λ : Set (Fin m → ℤ))))
    (hopp : ∀ γ ∈ Λ, -γ ∉ Λ) :
    (logAffineNetwork Λ).deficiency = (Λ.card : ℤ) -
      StatMech.Lattice.nullity (logAffineNetwork Λ).linkageGraph -
      Module.finrank ℝ (LinearMap.ker (A.map ((↑) : ℤ → ℝ)).mulVecLin) := by
  have hE := ncard_edgeSet_linkageGraph hopp
  have hle := StatMech.Lattice.card_le_edgeSet_add_components (logAffineNetwork Λ).linkageGraph
  rw [hE] at hle
  rw [ReactionNetwork.deficiency, ReactionNetwork.numLinkageClasses, StatMech.Lattice.nullity,
    stoichiometricSubspace_logAffineNetwork hΛ hspan, hE]
  omega

/-- When the elements of `Λ` are linearly independent, `-γ ∉ Λ` for every `γ ∈ Λ`. -/
private theorem not_neg_mem_of_linearIndependent {Λ : Finset (Fin m → ℤ)}
    (hli : LinearIndependent ℝ (fun γ : Λ => fun j => ((γ : Fin m → ℤ) j : ℝ))) :
    ∀ γ ∈ Λ, -γ ∉ Λ := by
  classical
  intro γ hγ hγ'
  by_cases h0 : γ = 0
  · subst h0
    exact hli.ne_zero ⟨0, hγ⟩ (funext fun j => by simp)
  · have hne : (⟨γ, hγ⟩ : Λ) ≠ ⟨-γ, hγ'⟩ := by
      intro h
      apply h0
      funext j
      have hj := congrFun (congrArg Subtype.val h) j
      simp only [Pi.neg_apply] at hj
      simp only [Pi.zero_apply]
      omega
    let g : Λ → ℝ := fun x => if x = ⟨γ, hγ⟩ ∨ x = ⟨-γ, hγ'⟩ then 1 else 0
    have hsum : ∑ x, g x • (fun j => ((x : Fin m → ℤ) j : ℝ)) = 0 := by
      rw [Fintype.sum_eq_add ⟨γ, hγ⟩ ⟨-γ, hγ'⟩ hne fun x hx => by simp [g, hx.1, hx.2]]
      funext j
      simp [g]
    have h := Fintype.linearIndependent_iff.mp hli g hsum ⟨γ, hγ⟩
    simp [g] at h

/-- **Deficiency zero for a basis.** Let $A \in \mathbb{Z}^{d \times m}$ with real kernel
$\ker(A) \subseteq \mathbb{R}^m$, and let $\Lambda \subseteq \mathbb{Z}^m$ be a finite basis of the
real vector space $\ker(A)$: $A\gamma = 0$ for every $\gamma \in \Lambda$, the real span of
$\Lambda$ contains $\ker(A)$, and the elements of $\Lambda$ are linearly independent over
$\mathbb{R}$. Let $G_\Lambda$ be the network with the reactions $\gamma^- \to \gamma^+$ and
$\gamma^+ \to \gamma^-$ for $\gamma \in \Lambda$, where $\gamma^+_j = \max(\gamma_j, 0)$ and
$\gamma^-_j = \max(-\gamma_j, 0)$, with $n$ complexes and stoichiometric subspace $S$, and let $U$
be its undirected reaction graph (vertices the complexes, two different complexes adjacent when one
reacts to the other), with $e$ edges and $\ell$ connected components. Then the cycle rank
$e + \ell - n$ (a difference of natural numbers, truncated at $0$) of $U$ is $0$, and the deficiency
$n - \ell - \dim S$ of $G_\Lambda$ is $0$.

Source: [O. Henriksson, C. Améndola, J. I. Rodriguez and P. Y. Yu, *Maximum likelihood estimation of
log-affine models using detailed-balanced reaction networks* (Theorem 5.5(b),
p. 17)][henriksson2025logaffine]. -/
theorem deficiency_logAffineNetwork_eq_zero {A : Matrix (Fin d) (Fin m) ℤ}
    {Λ : Finset (Fin m → ℤ)} (hΛ : ∀ γ ∈ Λ, A *ᵥ γ = 0)
    (hspan : LinearMap.ker (A.map ((↑) : ℤ → ℝ)).mulVecLin ≤
      Submodule.span ℝ ((fun γ : Fin m → ℤ => fun j => (γ j : ℝ)) '' (Λ : Set (Fin m → ℤ))))
    (hli : LinearIndependent ℝ (fun γ : Λ => fun j => ((γ : Fin m → ℤ) j : ℝ))) :
    StatMech.Lattice.nullity (logAffineNetwork Λ).linkageGraph = 0 ∧
      (logAffineNetwork Λ).deficiency = 0 := by
  have hdef := deficiency_logAffineNetwork hΛ hspan (not_neg_mem_of_linearIndependent hli)
  have hcard : Module.finrank ℝ (LinearMap.ker (A.map ((↑) : ℤ → ℝ)).mulVecLin) = Λ.card := by
    have hrange : (fun γ : Fin m → ℤ => fun j => (γ j : ℝ)) '' (Λ : Set (Fin m → ℤ)) =
        Set.range fun γ : Λ => fun j => ((γ : Fin m → ℤ) j : ℝ) := by
      ext v
      constructor
      · rintro ⟨γ, hγ, rfl⟩
        exact ⟨⟨γ, hγ⟩, rfl⟩
      · rintro ⟨⟨γ, hγ⟩, rfl⟩
        exact ⟨γ, hγ, rfl⟩
    rw [← stoichiometricSubspace_logAffineNetwork hΛ hspan, stoichiometricSubspace_eq_span,
      hrange, finrank_span_eq_card hli, Fintype.card_coe]
  have hnonneg : 0 ≤ (logAffineNetwork Λ).deficiency :=
    ReactionNetwork.complexes_linkage_finrank_nonneg _ _ rfl _ rfl
  rw [hcard] at hdef
  omega

/-- **Detailed-balanced reaction networks compute maximum likelihood estimates for log-affine
models.** Let $d, m \ge 0$ and let $A = (A_{ij}) \in \mathbb{Z}^{d \times m}$ be an integer matrix
such that the real span $\operatorname{row}(A) \subseteq \mathbb{R}^m$ of its rows contains
$(1, \dots, 1)$; write $\ker(A) \subseteq \mathbb{R}^m$ for its real kernel. Let
$c \in \mathbb{R}^m$ have positive entries, and let $\Lambda \subseteq \mathbb{Z}^m$ be a finite set
with $A\gamma = 0$ for every $\gamma \in \Lambda$ whose real span contains $\ker(A)$. For
$\gamma \in \mathbb{Z}^m$ let $\gamma^+_j = \max(\gamma_j, 0)$ and
$\gamma^-_j = \max(-\gamma_j, 0)$, and for $x \in \mathbb{R}^m$ and $b \in \mathbb{Z}^m_{\ge 0}$ let
$x^b = \prod_j x_j^{b_j}$.

The system $G_{\Lambda,c}$ is a mass-action system with species $X_1, \dots, X_m$ (complexes are
vectors of $\mathbb{Z}^m_{\ge 0}$) and, for each $\gamma \in \Lambda$, the reaction
$\gamma^- \to \gamma^+$ with rate constant $c^{\gamma^+}$ and the reaction $\gamma^+ \to \gamma^-$
with rate constant $c^{\gamma^-}$, reactions of different elements of $\Lambda$ being kept apart.
Its vector field is $f(x) = \sum \kappa\, x^{y} (y' - y)$, summed over its reactions $y \to y'$ with
rate constants $\kappa$, and $S$, its stoichiometric subspace, is the real span of the vectors
$y' - y$. A solution is a map $x : \mathbb{R} \to \mathbb{R}^m$ with derivative $f(x(t))$ at every
$t \ge 0$ (two-sided, also at $t = 0$); distances are measured in the sup norm. Let
$\mathcal{X}_{A,c} = \{(c_1 t^{a_1}, \dots, c_m t^{a_m}) : t \in \mathbb{R}^d_{>0}\}$, where
$t^{a_j} = \prod_i t_i^{A_{ij}}$, and let $\mathcal{M}_{A,c}$ be the set of $p \in \mathbb{R}^m$
with positive entries summing to $1$ and $(\log p_j - \log c_j)_j \in \operatorname{row}(A)$. For
$u \in \mathbb{R}^m$, a maximum likelihood estimate of $u$ in $\mathcal{M}_{A,c}$, or MLE, is a
$p \in \mathcal{M}_{A,c}$ with $\prod_j q_j^{u_j} \le \prod_j p_j^{u_j}$ for every
$q \in \mathcal{M}_{A,c}$ (real powers). Then:

1. $G_{\Lambda,c}$ is detailed balanced. On the graph with one vertex $(\gamma, b)$ for each
   $\gamma \in \Lambda$ and Boolean $b$, labelled $y_{(\gamma,\mathrm{true})} = \gamma^-$ and
   $y_{(\gamma,\mathrm{false})} = \gamma^+$, with weights
   $\kappa_{(\gamma,\mathrm{true}),(\gamma,\mathrm{false})} = c^{\gamma^+}$,
   $\kappa_{(\gamma,\mathrm{false}),(\gamma,\mathrm{true})} = c^{\gamma^-}$ and all other weights
   $0$, some $x \in \mathbb{R}^m$ with positive entries has
   $\kappa_{vw}\, x^{y_v} = \kappa_{wv}\, x^{y_w}$ for all vertices $v$ and $w$.
2. The zeros of $f$ with positive entries are exactly the points of $\mathcal{X}_{A,c}$.
3. $S = \ker(A)$.
4. A vector $w \in \mathbb{R}^m$ lies in $\operatorname{row}(A)$ exactly when the dot product
   $w \cdot v = \sum_j w_j v_j$ is $0$ for every $v \in S$; and every solution $x$ has
   $A\,x(t) = A\,x(0)$ for all $t \ge 0$.
5. Let $u \in \mathbb{R}^m$ have nonnegative entries, $u \ne 0$, put
   $\bar u = u / (u_1 + \dots + u_m)$, and assume that some $x \in \mathbb{R}^m$ with positive
   entries has $x - \bar u \in \ker(A)$. Then $u$ has exactly one MLE $\hat p$ in
   $\mathcal{M}_{A,c}$. Among the $x \in \mathbb{R}^m$ with positive entries, $x - \bar u \in S$ and
   $f(x) = 0$, the only one is $\hat p$. Moreover $\hat p$ is locally asymptotically stable relative
   to $\hat p + S$: some $\eta > 0$ is such that every $z$ with $z - \hat p \in S$ and
   $\|z - \hat p\| < \eta$ is the value at $0$ of a solution; for every $\varepsilon > 0$ some
   $\eta > 0$ is such that every solution with $x(0) - \hat p \in S$ and $\|x(0) - \hat p\| < \eta$
   stays within $\varepsilon$ of $\hat p$ for all $t \ge 0$; and some $\eta > 0$ is such that every
   solution with $x(0) - \hat p \in S$ and $\|x(0) - \hat p\| < \eta$ converges to $\hat p$ as
   $t \to \infty$.
6. Let $U$ be the undirected reaction graph of $G_{\Lambda,c}$ (vertices the $n$ complexes, two
   different complexes adjacent when one reacts to the other), with $e$ edges, $\ell$ connected
   components and cycle rank $r = e + \ell - n$ (a difference of natural numbers, truncated at $0$).
   If $-\gamma \notin \Lambda$ for every $\gamma \in \Lambda$, the deficiency $n - \ell - \dim S$
   equals $|\Lambda| - r - \dim \ker(A)$. This condition cannot be dropped: for the one-row matrix
   $A = (1\ 1)$ and $\Lambda = \{(1, -1), (-1, 1)\}$ the two sides differ.
7. If the elements of $\Lambda$ are linearly independent over $\mathbb{R}$, then $r = 0$ and the
   deficiency is $0$.

Source: [O. Henriksson, C. Améndola, J. I. Rodriguez and P. Y. Yu, *Maximum likelihood estimation of
log-affine models using detailed-balanced reaction networks* (Theorems 4.2 and 4.6, pp. 12–14,
Remark 4.3, p. 12, and Theorem 5.5, p. 17)][henriksson2025logaffine], which state these for a finite
$\Lambda \subseteq \ker_{\mathbb{Z}}(A)$ spanning $\ker(A)$, with detailed balance as in Definition
3.4 (p. 8), asymptotic stability within the compatibility class as in Theorem 3.5(d) (p. 8), and $r$
in Theorem 5.5(a) the cycle rank of the undirected graph underlying $G_\Lambda$; the condition on
opposite vectors in item 6 and its example are derived here. -/
theorem logAffineNetwork_mle {A : Matrix (Fin d) (Fin m) ℤ}
    (hone : (fun _ => (1 : ℝ)) ∈ Submodule.span ℝ (Set.range fun i j => (A i j : ℝ)))
    {c : Fin m → ℝ} (hc : ∀ j, 0 < c j) {Λ : Finset (Fin m → ℤ)}
    (hΛ : ∀ γ ∈ Λ, A *ᵥ γ = 0)
    (hspan : LinearMap.ker (A.map ((↑) : ℤ → ℝ)).mulVecLin ≤
      Submodule.span ℝ ((fun γ : Fin m → ℤ => fun j => (γ j : ℝ)) '' (Λ : Set (Fin m → ℤ)))) :
    ComplexDetailedBalance.IsDetailedBalanced (logAffineNetwork Λ).src
        (logAffineRateMatrix Λ c) ∧
      {x | (∀ j, 0 < x j) ∧ (logAffineNetwork Λ).massActionField (logAffineRates Λ c) x = 0} =
        scaledToricVariety A c ∧
      (logAffineNetwork Λ).stoichiometricSubspace =
        LinearMap.ker (A.map ((↑) : ℤ → ℝ)).mulVecLin ∧
      (∀ w : Fin m → ℝ, w ∈ Submodule.span ℝ (Set.range fun i j => (A i j : ℝ)) ↔
        ∀ v ∈ (logAffineNetwork Λ).stoichiometricSubspace, w ⬝ᵥ v = 0) ∧
      (∀ x : ℝ → Fin m → ℝ, (∀ t, 0 ≤ t → HasDerivAt x
          ((logAffineNetwork Λ).massActionField (logAffineRates Λ c) (x t)) t) →
        ∀ t, 0 ≤ t → A.map ((↑) : ℤ → ℝ) *ᵥ x t = A.map ((↑) : ℤ → ℝ) *ᵥ x 0) ∧
      (∀ u : Fin m → ℝ, (∀ j, 0 ≤ u j) → u ≠ 0 → (∃ x : Fin m → ℝ, (∀ j, 0 < x j) ∧
          x - (∑ j, u j)⁻¹ • u ∈ LinearMap.ker (A.map ((↑) : ℤ → ℝ)).mulVecLin) →
        ∃ p : Fin m → ℝ, (∀ q, IsMLE (logAffineModel A c) u q ↔ q = p) ∧
        (∀ x : Fin m → ℝ, ((∀ j, 0 < x j) ∧
            x - (∑ j, u j)⁻¹ • u ∈ (logAffineNetwork Λ).stoichiometricSubspace ∧
            (logAffineNetwork Λ).massActionField (logAffineRates Λ c) x = 0) ↔ x = p) ∧
        (∃ η > 0, ∀ z : Fin m → ℝ, z - p ∈ (logAffineNetwork Λ).stoichiometricSubspace →
          ‖z - p‖ < η → ∃ x : ℝ → Fin m → ℝ, x 0 = z ∧ ∀ t, 0 ≤ t → HasDerivAt x
            ((logAffineNetwork Λ).massActionField (logAffineRates Λ c) (x t)) t) ∧
        (∀ ε > 0, ∃ η > 0, ∀ x : ℝ → Fin m → ℝ, (∀ t, 0 ≤ t → HasDerivAt x
            ((logAffineNetwork Λ).massActionField (logAffineRates Λ c) (x t)) t) →
          x 0 - p ∈ (logAffineNetwork Λ).stoichiometricSubspace → ‖x 0 - p‖ < η →
          ∀ t, 0 ≤ t → ‖x t - p‖ < ε) ∧
        (∃ η > 0, ∀ x : ℝ → Fin m → ℝ, (∀ t, 0 ≤ t → HasDerivAt x
            ((logAffineNetwork Λ).massActionField (logAffineRates Λ c) (x t)) t) →
          x 0 - p ∈ (logAffineNetwork Λ).stoichiometricSubspace → ‖x 0 - p‖ < η →
          Filter.Tendsto x Filter.atTop (nhds p))) ∧
      ((∀ γ ∈ Λ, -γ ∉ Λ) → (logAffineNetwork Λ).deficiency = (Λ.card : ℤ) -
        StatMech.Lattice.nullity (logAffineNetwork Λ).linkageGraph -
        Module.finrank ℝ (LinearMap.ker (A.map ((↑) : ℤ → ℝ)).mulVecLin)) ∧
      (LinearIndependent ℝ (fun γ : Λ => fun j => ((γ : Fin m → ℤ) j : ℝ)) →
        StatMech.Lattice.nullity (logAffineNetwork Λ).linkageGraph = 0 ∧
          (logAffineNetwork Λ).deficiency = 0) := by
  set N := logAffineNetwork Λ with hN
  set k := logAffineRates Λ c with hk_def
  have hk : ∀ r, 0 < k r := fun r => Finset.prod_pos fun j _ => pow_pos (hc j) _
  have hcb : N.IsComplexBalanced k c := isComplexBalanced_self Λ c
  have hS : N.stoichiometricSubspace = LinearMap.ker (A.map ((↑) : ℤ → ℝ)).mulVecLin :=
    stoichiometricSubspace_logAffineNetwork hΛ hspan
  have hE : {x | (∀ j, 0 < x j) ∧ N.massActionField k x = 0} = scaledToricVariety A c :=
    positiveSteadyStates_logAffineNetwork hc hΛ hspan
  refine ⟨isDetailedBalanced_logAffineRateMatrix Λ hc, hE, hS, fun w => ?_, fun x hx t ht => ?_,
    ?_, deficiency_logAffineNetwork hΛ hspan, deficiency_logAffineNetwork_eq_zero hΛ hspan⟩
  · rw [hS]
    exact mem_span_rows_iff
  · have hf : ∀ z, A.map ((↑) : ℤ → ℝ) *ᵥ N.massActionField k z = 0 := fun z => by
      have hz := ReactionNetwork.massActionField_mem N k z
      rw [hS, LinearMap.mem_ker, Matrix.mulVecLin_apply] at hz
      exact hz
    funext i
    exact MetaMathlibExt.linear_invariant_of_hasDerivAt (fun y => congrFun (hf y) i)
      (convex_Ici 0) (fun s hs => hx s hs) t ht 0 (Set.mem_Ici.mpr le_rfl)
  · intro u hu hu0 hclass
    obtain ⟨x₀, hx₀, hx₀k⟩ := hclass
    obtain ⟨p, hp, hpx₀, hporth⟩ :=
      exists_pos_sub_mem_log_orthogonal (LinearMap.ker (A.map ((↑) : ℤ → ℝ)).mulVecLin) hc hx₀
    have hpu : p - (∑ j, u j)⁻¹ • u ∈ LinearMap.ker (A.map ((↑) : ℤ → ℝ)).mulVecLin := by
      have h := Submodule.add_mem _ hpx₀ hx₀k
      rwa [sub_add_sub_cancel] at h
    have hrow : (fun j => Real.log (p j) - Real.log (c j)) ∈
        Submodule.span ℝ (Set.range fun i j => (A i j : ℝ)) := mem_span_rows_iff.mpr hporth
    have hpE : N.massActionField k p = 0 := by
      have h : p ∈ {x | (∀ j, 0 < x j) ∧ N.massActionField k x = 0} := by
        rw [hE, mem_scaledToricVariety_iff_log hc]
        exact ⟨hp, hrow⟩
      exact h.2
    have hpM : p ∈ logAffineModel A c := by
      refine ⟨hp, ?_, hrow⟩
      have h1 := mem_span_rows_iff.mp hone _ hpu
      have hpos : 0 < ∑ j, u j := Fintype.sum_pos (lt_of_le_of_ne hu (Ne.symm hu0))
      simp only [dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, one_mul,
        Finset.sum_sub_distrib, ← Finset.mul_sum, inv_mul_cancel₀ hpos.ne', sub_eq_zero] at h1
      exact h1
    refine ⟨p, isMLE_logAffineModel_iff hu hu0 hpM hpu, fun x => ⟨?_, ?_⟩, ?_, ?_, ?_⟩
    · rintro ⟨hxpos, hxS, hxf⟩
      refine (N.existsUnique_equilibrium_of_isComplexBalanced hk hc hcb hx₀).unique
        ⟨hxpos, ?_, hxf⟩ ⟨hp, by rw [hS]; exact hpx₀, hpE⟩
      rw [hS] at hxS ⊢
      have h := Submodule.sub_mem _ hxS hx₀k
      rwa [sub_sub_sub_cancel_right] at h
    · rintro rfl
      exact ⟨hp, by rw [hS]; exact hpu, hpE⟩
    · exact ComplexBalancedStability.exists_solution_of_near N k hk c hc hcb p hp hpE
    · exact fun ε hε => ComplexBalancedStability.stable N k hk c hc hcb p hp hpE ε hε
    · exact ComplexBalancedStability.attractive N k hk c hc hcb p hp hpE

end Domains.Biology.Dynamics.LogAffineMLE
