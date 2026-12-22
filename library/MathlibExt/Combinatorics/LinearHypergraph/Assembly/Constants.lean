/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.LinearHypergraph.EFLStatements
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import MathlibExt.Combinatorics.LinearHypergraph.Absorption
import MathlibExt.Combinatorics.LinearHypergraph.DifficultEdge
import MathlibExt.Combinatorics.LinearHypergraph.Reservoir
import MathlibExt.Combinatorics.SimpleGraph.ClassOneCorollary

/-!
# The constants of the proof of the Erdős–Faber–Lovász theorem

The proof of Theorem 1.1 in Section 11 of D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and
D. Osthus, *A proof of the Erdős–Faber–Lovász conjecture*, Ann. of Math. 198 (2023), 537–618
(arXiv:2101.04698), uses the hierarchy (2.1)
$$0 < 1/n_0 \ll 1/r_0 \ll \xi \ll 1/r_1 \ll \beta \ll \gamma_1 \ll \varepsilon_1 \ll \rho_1
  \ll \sigma \ll \delta \ll \gamma_2 \ll \rho_2 \ll \varepsilon_2 \ll 1$$
(the paper also lists $\kappa$, which no result used in Section 11 involves). This file fixes
one choice of these constants that lies in the filter of every result used, at every
parameter the proof passes to it, and records the arithmetic facts the proof uses.

For each result `XStatement` used, `XAt` is the property its statement asserts once all its
constants are fixed (so `XStatement` is `∀ᶠ …, XAt …` by definition).

## Main definitions

* `Consts`: the constants $\varepsilon_2, \rho_2, \gamma_2, \delta, \sigma, \rho_1,
  \varepsilon_1, \gamma_1, \beta, \xi, r_1, r_0$.
* `TypeParams`, `Consts.typeA1`, `Consts.typeA2`, `Consts.typeB`: the parameters
  $(\rho, \rho_{\mathrm{abs}}, \varepsilon, \gamma)$ of the three cases of Step 1.
* `Consts.Good`: the arithmetic conditions on the constants.
* `Consts.Inst`: every result used holds at the parameters the proof passes, at $n$.

## Main results

* `exists_consts`: from Theorem 4.5, Theorem 6.1, Lemma 8.2, Lemma 8.3 and Theorem 9.5, there
  are constants satisfying `Consts.Good` such that `Consts.Inst` holds for all large $n$.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.LinearHypergraph.ErdosFaberLovasz

open Filter Finset Topology

/-! ### The results at fixed constants -/

-- **Theorem 6.1 at fixed constants.** The property `Thm61Statement` asserts for the constants
-- $\gamma_2, \delta, \sigma, \gamma_1$, $q = (r_1, \beta)$, $r_0$ and $n$.
def Thm61At (γ₂ δ σ γ₁ : ℝ) (q : ℕ × ℝ) (r₀ n : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V], Fintype.card V = n →
  ∀ H : Finset (Finset V), IsLinear H → (∀ e ∈ H, q.1 < e.card) →
    (∃ c, IsTypeAColoring H q.1 r₀ q.2 γ₁ σ c) ∨ ∃ c, IsTypeBColoring H q.1 r₀ q.2 γ₁ δ γ₂ c

-- **Lemma 7.11 at fixed constants.**
def Lemma711At (ρε : ℝ × ℝ) (γ ξ : ℝ) (n : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V], Fintype.card V = n →
  ∀ H : Finset (Finset V), IsLinear H → ∀ R : Finset (Finset V), R ⊆ twoEdges id H →
  ∀ S : Finset V, S ⊆ nearFullVerts id H ρε.2 →
    ((1 - 10 * ρε.2) * n < (nearFullVerts id H ρε.2).card →
      (γ + ρε.2) * n < (S.card : ℝ)) →
  ∀ k : ℕ, (k : ℝ) ≤ γ * n → ∀ N : Fin k → Finset (Finset V), IsMatchingSystem id H N →
    (∀ i, AbsorbableBySmallness id H (N i) R S ρε.1 ρε.2 γ ξ ∨
      (AbsorbableByTypicality id H (N i) R S ρε.1 ρε.2 γ ξ ∧ ¬ IsDifficult id H ρε.2 (N i))) →
  ∃ N' : Fin k → Finset (Finset V), IsMatchingSystem id H N' ∧
    (∀ i, N i ⊆ N' i ∧ N' i \ N i ⊆ R) ∧
    (((nearFullVerts id H ρε.2).card : ℝ) ≤ (1 - 10 * ρε.2) * n →
      PerfectCoverage id N' (nearFullVerts id H ρε.2)) ∧
    ((1 - 10 * ρε.2) * n < (nearFullVerts id H ρε.2).card →
      NearlyPerfectCoverage id N' (nearFullVerts id H ρε.2) S)

-- **Lemma 7.12 at fixed constants.**
def Lemma712At (β : ℝ) (n : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V],
  Fintype.card V = n → ∀ H : Finset (Finset V), IsLinear H → (∀ f ∈ H, 2 ≤ f.card) →
  ∀ e ∈ H, β * n / 4 ≤ (e.card : ℝ) →
    (∃ M ⊆ H, e ∈ M ∧ (M : Set (Finset V)).PairwiseDisjoint id ∧
        (∀ f ∈ M, f ≠ e → f.card = 2) ∧ degEq H (n - 1) ⊆ M.biUnion id ∧
        (degEq H (n - 2) \ M.biUnion id).card ≤ 5) ∨
      EdgeColorable H n

-- **Lemma 8.2 at fixed constants.**
def Lemma82At (ερ : ℝ × ℝ) (γ : ℝ) (p : ℕ × ℝ × ℝ) (n : ℕ) : Prop :=
  ∀ D : ℕ, (n : ℝ) ^ (2 / 3 : ℝ) ≤ D → D ≤ n →
  ∀ (V : Type) [Fintype V] [DecidableEq V], Fintype.card V = n →
  ∀ (ι : Type) [DecidableEq ι] (E : ι → Finset V) (s : Finset ι), IsLinearFam E s →
  ∀ S : Finset V, S ⊆ nearFullVerts E s ερ.1 →
    ((1 - 2 * ερ.1) * n < (nearFullVerts E s ερ.1).card → D + γ * n ≤ (S.card : ℝ)) →
  ∀ (R 𝒱 : Finset (Finset V)), R ⊆ twoEdges E s → nearFullVerts E s ερ.1 ∈ 𝒱 → univ ∈ 𝒱 →
    IsAbsorber E s 𝒱 R ερ.2 γ p.2.1 ερ.1 →
  ∀ s' : Finset ι, s' ⊆ s → (∀ i ∈ s', E i ∉ R ∧ (E i).card ≤ p.1) →
    (∀ w, |(mdegree E s' w : ℝ) - D| ≤ p.2.2 * D) →
  ∀ M : Fin D → Finset ι, IsMatchingSystem E (s \ s') M → (∀ i, ∀ j ∈ M i, E j ∉ R) →
    (∀ i, ((covered E (M i)).card : ℝ) ≤ p.2.2 * D) →
    (∀ e ∈ s', ((univ.filter fun i => (E e ∩ covered E (M i)).Nonempty).card : ℝ) ≤
      p.2.2 * D) →
  ∃ N : Fin D → Finset ι, IsMatchingSystem E s N ∧
    (∀ i, M i ⊆ N i ∧ ∀ j ∈ N i \ M i, j ∈ s' ∨ E j ∈ R) ∧
    (∀ w, (((univ.biUnion N).filter fun j => E j ∈ R ∧ w ∈ E j).card : ℝ) ≤ γ * D ∧
      (((s'.filter fun j => w ∈ E j) \ univ.biUnion N).card : ℝ) ≤ γ * D) ∧
    (((nearFullVerts E s ερ.1).card : ℝ) ≤ (1 - 2 * ερ.1) * n →
      PerfectCoverage E N (nearFullVerts E s ερ.1)) ∧
    ((1 - 2 * ερ.1) * n < (nearFullVerts E s ερ.1).card →
      NearlyPerfectCoverage E N (nearFullVerts E s ερ.1) S)

-- **Lemma 8.3 at fixed constants.**
def Lemma83At (ρε : ℝ × ℝ) (γ : ℝ) (rξ : ℕ × ℝ) (n : ℕ) : Prop :=
  ∀ D : ℕ, (n : ℝ) ^ (2 / 3 : ℝ) ≤ D → D ≤ n →
  ∀ (V : Type) [Fintype V] [DecidableEq V], Fintype.card V = n →
  ∀ H : Finset (Finset V), IsLinear H →
  ∀ (C : Type) [Fintype C] [DecidableEq C], γ * D / 2 ≤ (Fintype.card C : ℝ) →
    (Fintype.card C : ℝ) ≤ γ * D →
  ∀ M : C → Finset (Finset V), IsMatchingSystem id H M →
    (∀ c, ((covered id (M c)).card : ℝ) ≤ γ * n / 2) →
  ∀ R : Finset (Finset V), R ⊆ twoEdges id H \ univ.biUnion M →
    IsAbsorber id H {univ, nearFullVerts id H ρε.2} R ρε.1 (10 * γ) rξ.2 ρε.2 →
  ∀ Hrem : Finset (Finset V), Hrem ⊆ H \ (R ∪ univ.biUnion M) →
    (∀ v, (degree Hrem v : ℝ) ≤ γ ^ 2 * D / 20) → (∀ e ∈ Hrem, e.card ≤ rξ.1) →
    (∀ e ∈ Hrem, ((univ.filter fun c => (e ∩ covered id (M c)).Nonempty).card : ℝ) ≤
      γ ^ 2 * D / 100) →
  ∀ S : Finset V, S ⊆ nearFullVerts id H ρε.2 →
    ((1 - 10 * ρε.2) * n < (nearFullVerts id H ρε.2).card →
      (γ + ρε.2) * n < (S.card : ℝ)) →
  ∃ N : C → Finset (Finset V), IsMatchingSystem id H N ∧ (∀ c, M c ⊆ N c) ∧
    Hrem ⊆ univ.biUnion (fun c => N c \ M c) ∧ univ.biUnion (fun c => N c \ M c) ⊆ Hrem ∪ R ∧
    (((nearFullVerts id H ρε.2).card : ℝ) ≤ (1 - 10 * ρε.2) * n →
      PerfectCoverage id N (nearFullVerts id H ρε.2)) ∧
    ((1 - 10 * ρε.2) * n < (nearFullVerts id H ρε.2).card →
      NearlyPerfectCoverage id N (nearFullVerts id H ρε.2) S)

-- **Proposition 10.3 at fixed constants.**
def Prop103At (ξ ε ρ : ℝ) (n : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V], Fintype.card V = n →
  ∀ H : Finset (Finset V), IsLinear H →
  ∀ 𝒱 : Finset (Finset V), (𝒱.card : ℝ) ≤ (n : ℝ) ^ Real.log n →
  ∃ Rrnd ⊆ twoEdges id H,
    IsAbsorber id H 𝒱 (Rrnd ∩ nearFullGraph id H ε) ρ ξ ξ ε ∧
    IsLowerReg (Rrnd ∩ nearFullGraph id H ε) (nearFullGraph id H ε) ρ ξ ∧
    IsPseudorandomReservoir H 𝒱 Rrnd ρ ξ ε

-- **Lemma 10.4 at fixed constants.**
def Lemma104At (ρ ε ξ : ℝ) (n : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V], Fintype.card V = n →
  ∀ H : Finset (Finset V), IsLinear H → IsFull H ρ ε →
  ∀ 𝒱 : Finset (Finset V), (𝒱.card : ℝ) ≤ (n : ℝ) ^ Real.log n → univ ∈ 𝒱 →
  ∀ Rabs : Finset (Finset V), IsAbsorber id H 𝒱 Rabs (ρ / 2) ξ ξ ε →
  ∃ Rreg, IsRegularisingReservoir H 𝒱 Rabs Rreg ρ ξ ε

-- **Lemma 10.6 at fixed constants.**
def Lemma106At (p : ℝ × ℝ × ℝ) (q : ℝ × ℕ) (n : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V], Fintype.card V = n →
  ∀ H : Finset (Finset V), IsLinear H →
  ∀ 𝒱 : Finset (Finset V), univ ∈ 𝒱 → ∀ Rres : Finset (Finset V), Rres ⊆ twoEdges id H →
    (IsReservoirA1 H 𝒱 Rres p.2.2 q.1 p.2.1 ∨ IsReservoirA2 H 𝒱 Rres p.2.2 q.1 p.2.1 ∨
      (IsReservoirB H 𝒱 Rres p.2.2 q.1 p.2.1 ∧ 3 * p.2.2 ≤ p.2.1)) →
  ∃ s' ⊆ regIndex H,
    (∀ e, Sum.inl e ∈ s' ↔ e ∈ smallEdges H q.2 ∧ e ∉ Rres) ∧
    ∀ w, |(mdegree regEdge s' w : ℝ) - (1 - p.2.2) * (n - 1)| ≤ (1 - p.2.2) * (p.1 * n)

-- **Corollary 9.6 at fixed constants.**
def Cor96At (p : ℝ) (ηε : ℝ × ℝ) (n : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V], Fintype.card V = n →
  ∀ G : Finset (Finset V), (∀ e ∈ G, e.card = 2) → IsLowerRegGraphOn univ G p ηε.2 →
  ∀ Δ : ℕ, (∀ v, degree G v ≤ Δ) → (∃ v, degree G v = Δ) →
    (∀ v, (Δ : ℝ) - degree G v ≤ ηε.1 * n) →
    Δ ≤ (univ.filter fun v => degree G v < Δ).card →
    EdgeColorable G Δ

-- **(2.2) at fixed constants.**
def Eq22At (α : ℝ) (n : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V],
    Fintype.card V = n → ∀ H : Finset (Finset V), IsLinear H →
    ((H.filter fun e => α * (n : ℝ) ≤ (e.card : ℝ)).card : ℝ) ≤ 2 / α

/-! ### Filter tools -/

/-- Small positive reals are positive. -/
private theorem eventually_pos_nhdsGT : ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < x := self_mem_nhdsWithin

/-- Small positive reals are below any positive bound. -/
private theorem eventually_lt_nhdsGT {a : ℝ} (ha : 0 < a) : ∀ᶠ x in 𝓝[>] (0 : ℝ), x < a :=
  Filter.Eventually.filter_mono nhdsWithin_le_nhds (eventually_lt_nhds ha)

/-- A map continuous at $0$, vanishing at $0$ and positive on $(0, \infty)$ sends small positive
reals to small positive reals. -/
private theorem tendsto_nhdsGT_of_continuousAt {f : ℝ → ℝ} (hf : ContinuousAt f 0) (h0 : f 0 = 0)
    (hpos : ∀ x, 0 < x → 0 < f x) : Tendsto f (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono fun x hx => hpos x hx⟩
  have := hf.tendsto
  rw [h0] at this
  exact this.mono_left nhdsWithin_le_nhds

/-- $x \mapsto c x$ for $c > 0$. -/
private theorem tendsto_const_mul_nhdsGT {c : ℝ} (hc : 0 < c) :
    Tendsto (fun x : ℝ => c * x) (𝓝[>] 0) (𝓝[>] 0) :=
  tendsto_nhdsGT_of_continuousAt (continuous_const.mul continuous_id).continuousAt
    (by simp) fun x hx => mul_pos hc hx

/-- $x \mapsto x / c$ for $c > 0$. -/
private theorem tendsto_div_const_nhdsGT {c : ℝ} (hc : 0 < c) :
    Tendsto (fun x : ℝ => x / c) (𝓝[>] 0) (𝓝[>] 0) :=
  tendsto_nhdsGT_of_continuousAt (continuous_id.div_const c).continuousAt
    (by simp) fun x hx => div_pos hx hc

/-- $x \mapsto c \sqrt x$ for $c > 0$. -/
private theorem tendsto_const_mul_sqrt_nhdsGT {c : ℝ} (hc : 0 < c) :
    Tendsto (fun x : ℝ => c * Real.sqrt x) (𝓝[>] 0) (𝓝[>] 0) :=
  tendsto_nhdsGT_of_continuousAt (continuous_const.mul Real.continuous_sqrt).continuousAt
    (by simp) fun x hx => mul_pos hc (Real.sqrt_pos.2 hx)

/-- Small positive reals have small square roots. -/
private theorem eventually_sqrt_lt_nhdsGT {a : ℝ} (ha : 0 < a) :
    ∀ᶠ x in 𝓝[>] (0 : ℝ), Real.sqrt x < a := by
  have := (tendsto_const_mul_sqrt_nhdsGT one_pos).eventually (eventually_lt_nhdsGT ha)
  simpa using this

/-- Large natural numbers are large reals. -/
private theorem eventually_le_natCast {a : ℝ} : ∀ᶠ r : ℕ in atTop, a ≤ (r : ℝ) :=
  tendsto_natCast_atTop_atTop.eventually_ge_atTop a

/-! ### The constants -/

/-- **The constants of the proof of Theorem 1.1** (Kang–Kelly–Kühn–Methuku–Osthus, the
hierarchy (2.1)). Real numbers $\varepsilon_2, \rho_2, \gamma_2, \delta, \sigma, \rho_1,
\varepsilon_1, \gamma_1, \beta, \xi$ and natural numbers $r_1, r_0$: the constants of the
hierarchy (2.1) other than $n_0$ and $\kappa$. No condition is imposed on them here; the
conditions the proof uses are those of **Arithmetic conditions on the constants**.

Source: [D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász
conjecture* (the constant hierarchy (2.1))][kang2023efl]. -/
structure Consts where
  -- $\varepsilon_2$.
  ε₂ : ℝ
  -- $\rho_2$.
  ρ₂ : ℝ
  -- $\gamma_2$.
  γ₂ : ℝ
  -- $\delta$.
  δ : ℝ
  -- $\sigma$.
  σ : ℝ
  -- $\rho_1$.
  ρ₁ : ℝ
  -- $\varepsilon_1$.
  ε₁ : ℝ
  -- $\gamma_1$.
  γ₁ : ℝ
  -- $\beta$.
  β : ℝ
  -- $\xi$.
  ξ : ℝ
  -- $r_1$.
  r₁ : ℕ
  -- $r_0$.
  r₀ : ℕ

-- **Parameters of one case of Step 1**: $(\rho, \rho_{\mathrm{abs}}, \varepsilon, \gamma)$.
structure TypeParams where
  -- $\rho$.
  ρ : ℝ
  -- $\rho_{\mathrm{abs}}$.
  ρa : ℝ
  -- $\varepsilon$.
  ε : ℝ
  -- $\gamma$.
  γ : ℝ

namespace Consts

variable (K : Consts)

-- Type $A_1$: $(\rho, \rho_{\mathrm{abs}}, \varepsilon, \gamma) =
-- (\rho_1, \rho_1, \varepsilon_1, \gamma_1)$.
def typeA1 : TypeParams := ⟨K.ρ₁, K.ρ₁, K.ε₁, K.γ₁⟩

-- Type $A_2$: $(\rho, \rho_{\mathrm{abs}}, \varepsilon, \gamma) =
-- (\rho_1, \rho_1/2, \varepsilon_1, \gamma_1)$.
noncomputable def typeA2 : TypeParams := ⟨K.ρ₁, K.ρ₁ / 2, K.ε₁, K.γ₁⟩

-- Type $B$: $(\rho, \rho_{\mathrm{abs}}, \varepsilon, \gamma) =
-- (\rho_2, \rho_2, \varepsilon_2, \gamma_2)$.
def typeB : TypeParams := ⟨K.ρ₂, K.ρ₂, K.ε₂, K.γ₂⟩

-- **Arithmetic conditions for one case.** With $g = \sqrt\gamma$:
-- $0 < \rho_{\mathrm{abs}} \le \rho \le 1/10$, $0 < \varepsilon \le 1/100$, $0 < \gamma$,
-- $100 g \le \varepsilon$, $24 g \le \rho$, $16(12 g + \xi) \le \rho\varepsilon$,
-- $4\xi \le \gamma$, $2\beta \le \gamma$, $r_1 \le \beta r_0$ and $8 \le \rho\varepsilon r_0$.
def TypeGood (t : TypeParams) : Prop :=
  0 < t.ρa ∧ t.ρa ≤ t.ρ ∧ t.ρ ≤ 1 / 10 ∧ 0 < t.ε ∧ t.ε ≤ 1 / 100 ∧ 0 < t.γ ∧
    100 * Real.sqrt t.γ ≤ t.ε ∧ 24 * Real.sqrt t.γ ≤ t.ρ ∧
    16 * (12 * Real.sqrt t.γ + K.ξ) ≤ t.ρ * t.ε ∧ 4 * K.ξ ≤ t.γ ∧ 2 * K.β ≤ t.γ ∧
    (K.r₁ : ℝ) ≤ K.β * K.r₀ ∧ 8 ≤ t.ρ * t.ε * K.r₀

/-- **Arithmetic conditions on the constants** (Kang–Kelly–Kühn–Methuku–Osthus, the hierarchy
(2.1), made explicit). Write $(\rho, \rho_{\mathrm{abs}}, \varepsilon, \gamma)$ for each of the
three tuples of Step 1: $(\rho_1, \rho_1, \varepsilon_1, \gamma_1)$ for Type $A_1$,
$(\rho_1, \rho_1/2, \varepsilon_1, \gamma_1)$ for Type $A_2$ and
$(\rho_2, \rho_2, \varepsilon_2, \gamma_2)$ for Type $B$. The constants
$\varepsilon_2, \rho_2, \gamma_2, \delta, \sigma, \rho_1, \varepsilon_1, \gamma_1, \beta, \xi
\in \mathbb R$ and $r_1, r_0 \in \mathbb N$ are good if

* for each of the three tuples, with $g = \sqrt\gamma$: $0 < \rho_{\mathrm{abs}} \le \rho \le
  1/10$, $0 < \varepsilon \le 1/100$, $0 < \gamma$, $100 g \le \varepsilon$, $24 g \le \rho$,
  $16(12 g + \xi) \le \rho\varepsilon$, $4\xi \le \gamma$, $2\beta \le \gamma$,
  $r_1 \le \beta r_0$ and $8 \le \rho\varepsilon r_0$;
* $r_1 \ge 3$, $0 < \xi$ and $0 < \beta$;
* for Type A: $0 < \sigma < 1/2$, $2\rho_1 \le \sigma$, $20\varepsilon_1 \le \rho_1$,
  $200\sqrt{\varepsilon_1} \le 1$, $28\sqrt{\gamma_1} \le \varepsilon_1$ and
  $12\bigl(\xi + \sqrt{14\sqrt{\gamma_1}}\bigr) \le \rho_1$;
* for Type B: $3\rho_2 \le \varepsilon_2$, $0 < \delta$, $28\delta \le \rho_2$, $8\delta < 1$,
  $\delta \le \varepsilon_2$, $\gamma_1 \le \delta$, $\beta \le \delta$, $1 \le \delta r_0$ and
  $\delta \le \gamma_2$;
* and $4\bigl(\xi + \sqrt{14\sqrt{\gamma_1}}\bigr) \le \sqrt{\varepsilon_1}$.

The explicit inequalities are derived here.

Source: [D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász
conjecture* (the constant hierarchy (2.1))][kang2023efl]. -/
def Good : Prop :=
  K.TypeGood K.typeA1 ∧ K.TypeGood K.typeA2 ∧ K.TypeGood K.typeB ∧ 3 ≤ K.r₁ ∧ 0 < K.ξ ∧
    0 < K.β ∧ 0 < K.σ ∧ K.σ < 1 / 2 ∧ 2 * K.ρ₁ ≤ K.σ ∧ 20 * K.ε₁ ≤ K.ρ₁ ∧
    200 * Real.sqrt K.ε₁ ≤ 1 ∧ 28 * Real.sqrt K.γ₁ ≤ K.ε₁ ∧
    12 * (K.ξ + Real.sqrt (14 * Real.sqrt K.γ₁)) ≤ K.ρ₁ ∧
    3 * K.ρ₂ ≤ K.ε₂ ∧ 0 < K.δ ∧ 28 * K.δ ≤ K.ρ₂ ∧ 8 * K.δ < 1 ∧ K.δ ≤ K.ε₂ ∧ K.γ₁ ≤ K.δ ∧
    K.β ≤ K.δ ∧ 1 ≤ K.δ * K.r₀ ∧ K.δ ≤ K.γ₂ ∧
    4 * (K.ξ + Real.sqrt (14 * Real.sqrt K.γ₁)) ≤ Real.sqrt K.ε₁

-- **The smallest scale.** $\mu = \beta \xi \delta \sqrt{\gamma_1} \sqrt{\gamma_2}
-- \varepsilon_1 \varepsilon_2 \rho_1 \rho_2$; "$n$ large" means $10^6 \le \mu n$.
noncomputable def μ : ℝ :=
  K.β * K.ξ * K.δ * Real.sqrt K.γ₁ * Real.sqrt K.γ₂ * K.ε₁ * K.ε₂ * K.ρ₁ * K.ρ₂

-- **The results used, for one case, at $n$.** Lemma 7.11 at
-- $((\rho_{\mathrm{abs}}, \varepsilon), 3\gamma/2, \xi)$, Lemma 8.2 at
-- $((\varepsilon, \rho_{\mathrm{abs}}), 2\gamma, (r_1, \xi, 2\beta))$ and Lemma 8.3 at
-- $((\rho_{\mathrm{abs}}, \varepsilon), 10\sqrt\gamma, (r_1, \xi))$.
def TypeInst (t : TypeParams) (n : ℕ) : Prop :=
  Lemma711At (t.ρa, t.ε) (3 / 2 * t.γ) K.ξ n ∧
    Lemma82At (t.ε, t.ρa) (2 * t.γ) (K.r₁, K.ξ, 2 * K.β) n ∧
    Lemma83At (t.ρa, t.ε) (10 * Real.sqrt t.γ) (K.r₁, K.ξ) n

/-- **The results used, at $n$** (Kang–Kelly–Kühn–Methuku–Osthus, the results applied in the
proof of Theorem 1.1, with the constants fixed). For constants as in **The constants of the
proof of Theorem 1.1** and a natural number $n$, each item below says that the conclusion of the
named result, as stated on its page, holds for every instance on an $n$-element vertex set when
its constants take the values given (named by the letters of the paper's statement). With the
three tuples $(\rho, \rho_{\mathrm{abs}}, \varepsilon, \gamma)$ of Step 1, namely
$(\rho_1, \rho_1, \varepsilon_1, \gamma_1)$, $(\rho_1, \rho_1/2, \varepsilon_1, \gamma_1)$ and
$(\rho_2, \rho_2, \varepsilon_2, \gamma_2)$:

* Theorem 6.1 with $\gamma_2, \delta, \sigma, \gamma_1, r_1, \beta, r_0$: every linear
  hypergraph on $n$ vertices all of whose edges have more than $r_1$ vertices has a Type A
  colouring with parameters $(r_1, r_0, \beta, \gamma_1, \sigma)$ or a Type B colouring with
  parameters $(r_1, r_0, \beta, \gamma_1, \delta, \gamma_2)$;
* for each of the three tuples: Lemma 7.11 with $(\rho, \varepsilon, \gamma, \xi) :=
  (\rho_{\mathrm{abs}}, \varepsilon, 3\gamma/2, \xi)$, Lemma 8.2 with
  $(\varepsilon, \rho, \gamma, r, \xi, \beta) := (\varepsilon, \rho_{\mathrm{abs}}, 2\gamma, r_1,
  \xi, 2\beta)$ and Lemma 8.3 with $(\rho, \varepsilon, \gamma, r, \xi) :=
  (\rho_{\mathrm{abs}}, \varepsilon, 10\sqrt\gamma, r_1, \xi)$;
* Lemma 10.6 with $(\beta, \varepsilon, \rho, \xi, r_1) := (\beta/2, \varepsilon_1, \rho_1, \xi,
  r_1)$ and with $(\beta/2, \varepsilon_2, \rho_2, \xi, r_1)$;
* Lemma 10.4 with $(\rho, \varepsilon, \xi) := (\rho_1, \varepsilon_1, \xi)$;
* Lemma 7.12 with $\beta$;
* Proposition 10.3 with $(\xi, \varepsilon, \rho) := (\xi, \varepsilon_1, \rho_1)$,
  $(\xi, \varepsilon_1, \rho_1/2)$ and $(\xi, \varepsilon_2, \rho_2)$;
* Corollary 9.6 with $(p, \eta, \varepsilon) := (\rho_1/4, 22\varepsilon_1,
  2\sqrt{\varepsilon_1})$;
* (2.2) with $\alpha = \beta/4$: every linear hypergraph on $n$ vertices has at most $8/\beta$
  edges with at least $\beta n/4$ vertices;
* $10^6 \le \mu n$, where $\mu = \beta \xi \delta \sqrt{\gamma_1} \sqrt{\gamma_2}
  \varepsilon_1 \varepsilon_2 \rho_1 \rho_2$.

Source: [D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász
conjecture* (Section 11)][kang2023efl]. -/
def Inst (n : ℕ) : Prop :=
  Thm61At K.γ₂ K.δ K.σ K.γ₁ (K.r₁, K.β) K.r₀ n ∧ K.TypeInst K.typeA1 n ∧
    K.TypeInst K.typeA2 n ∧ K.TypeInst K.typeB n ∧
    Lemma106At (K.β / 2, K.ε₁, K.ρ₁) (K.ξ, K.r₁) n ∧
    Lemma106At (K.β / 2, K.ε₂, K.ρ₂) (K.ξ, K.r₁) n ∧ Lemma104At K.ρ₁ K.ε₁ K.ξ n ∧
    Lemma712At K.β n ∧ Prop103At K.ξ K.ε₁ K.ρ₁ n ∧ Prop103At K.ξ K.ε₁ (K.ρ₁ / 2) n ∧
    Prop103At K.ξ K.ε₂ K.ρ₂ n ∧ Cor96At (K.ρ₁ / 4) (22 * K.ε₁, 2 * Real.sqrt K.ε₁) n ∧
    Eq22At (K.β / 4) n ∧ 10 ^ 6 ≤ K.μ * n

end Consts

/-! ### Choosing the constants -/

set_option maxHeartbeats 1000000 in
-- one long chain of filter selections
/-- **Choice of the constants** (Kang–Kelly–Kühn–Methuku–Osthus, the hierarchy (2.1)). Assume
Theorem 4.5 (Vizing's theorem, with its refinement for graphs with at most two vertices of
maximum degree), Theorem 6.1, Lemma 8.2, Lemma 8.3 and Theorem 9.5, each in the form stated on
its page. Then there are constants satisfying **Arithmetic conditions on the constants** such
that **The results used, at $n$** holds for every sufficiently large natural number $n$.

Theorem 4.5 enters through Lemma 7.12 and Theorem 9.5 through Corollary 9.6; the other results
used enter as theorems of this library. The constants are chosen in the order
$\varepsilon_2, \rho_2, \gamma_2, \delta, \sigma, \rho_1, \varepsilon_1, \gamma_1, \beta, r_1,
\xi, r_0$, each from the intersection of the filters of the results it enters.

The order of choice and the explicit constants are derived here.

Source: [D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász
conjecture* (the constant hierarchy (2.1))][kang2023efl]. -/
theorem exists_consts (h45 : Thm45Statement) (h61 : Thm61Statement) (h82 : Lemma82Statement)
    (h83 : Lemma83Statement) (h95 : Thm95Statement) :
    ∃ K : Consts, K.Good ∧ ∀ᶠ n in atTop, K.Inst n := by
  have h711 : Lemma711Statement := lemma_7_11
  have h96 : Cor96Statement := cor_9_6 h95
  have h712 : Lemma712Statement := lemma_7_12 h45
  have h104 : Lemma104Statement := lemma_10_4
  have h106 : Lemma106Statement := lemma_10_6
  -- split the joint filters
  obtain ⟨a82, ha82, b82, hb82, h82'⟩ := eventually_prod_iff.1 h82
  obtain ⟨a711, ha711, b711, hb711, h711'⟩ := eventually_prod_iff.1 h711
  obtain ⟨a83, ha83, b83, hb83, h83'⟩ := eventually_prod_iff.1 h83
  obtain ⟨aβ106, haβ106, q106, hq106, h106'⟩ := eventually_prod_iff.1 h106
  obtain ⟨aε106, haε106, aρ106, haρ106, hq106'⟩ := eventually_prod_iff.1 hq106
  have h3 : (0 : ℝ) < 3 / 2 := by norm_num
  -- ε₂
  obtain ⟨ε₂, ha82ε₂, hb711ε₂, hb83ε₂, haε106ε₂, hε₂0, hε₂1⟩ := (ha82.and (hb711.and
    (hb83.and (haε106.and (eventually_pos_nhdsGT.and
      (eventually_lt_nhdsGT (by norm_num : (0 : ℝ) < 1 / 100))))))).exists
  -- ρ₂
  obtain ⟨ρ₂, hb82ρ₂, ha711ρ₂, ha83ρ₂, haρ106ρ₂, hρ₂0, hρ₂1⟩ := (hb82.and (ha711.and
    (ha83.and (haρ106.and (eventually_pos_nhdsGT.and
      (eventually_lt_nhdsGT (by positivity : (0 : ℝ) < ε₂ / 3))))))).exists
  have P82B := h82' ha82ε₂ hb82ρ₂
  have P711B := h711' ha711ρ₂ hb711ε₂
  have P83B := h83' ha83ρ₂ hb83ε₂
  -- γ₂
  obtain ⟨γ₂, h61γ₂, P82Bγ, P711Bγ, P83Bγ, hγ₂0, hγ₂1, hγ₂2⟩ := (h61.and
    (((tendsto_const_mul_nhdsGT two_pos).eventually P82B).and
    (((tendsto_const_mul_nhdsGT h3).eventually P711B).and
    (((tendsto_const_mul_sqrt_nhdsGT (by norm_num : (0 : ℝ) < 10)).eventually P83B).and
    (eventually_pos_nhdsGT.and
    ((eventually_sqrt_lt_nhdsGT (by positivity : (0 : ℝ) < ε₂ / 100)).and
    (eventually_sqrt_lt_nhdsGT (by positivity : (0 : ℝ) < ρ₂ * ε₂ / 400)))))))).exists
  -- δ
  obtain ⟨δ, h61δ, hδ0, hδ1, hδ2, hδ3⟩ := (h61γ₂.and (eventually_pos_nhdsGT.and
    ((eventually_lt_nhdsGT (by positivity : (0 : ℝ) < ρ₂ / 28)).and
    ((eventually_lt_nhdsGT (by positivity : (0 : ℝ) < ε₂ / 8)).and
    (eventually_lt_nhdsGT hγ₂0))))).exists
  -- σ
  obtain ⟨σ, h61σ, hσ0, hσ1⟩ := (h61δ.and (eventually_pos_nhdsGT.and
    (eventually_lt_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)))).exists
  -- ρ₁
  have hhalf := tendsto_div_const_nhdsGT (two_pos : (0 : ℝ) < 2)
  obtain ⟨ρ₁, hb82ρ₁, hb82ρ₁', ha711ρ₁, ha711ρ₁', ha83ρ₁, ha83ρ₁', haρ106ρ₁, h104ρ₁, hρ₁0,
      hρ₁1, hρ₁2⟩ := (hb82.and ((hhalf.eventually hb82).and (ha711.and
    ((hhalf.eventually ha711).and (ha83.and ((hhalf.eventually ha83).and (haρ106.and
    (h104.and (eventually_pos_nhdsGT.and
    ((eventually_lt_nhdsGT (by positivity : (0 : ℝ) < σ / 2)).and
    (eventually_lt_nhdsGT (by norm_num : (0 : ℝ) < 1 / 10)))))))))))).exists
  have hp96 : ρ₁ / 4 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by positivity, by nlinarith⟩
  obtain ⟨aη96, haη96, aε96, haε96, h96'⟩ := eventually_prod_iff.1 (h96 (ρ₁ / 4) hp96)
  -- ε₁
  obtain ⟨ε₁, ha82ε₁, hb711ε₁, hb83ε₁, haε106ε₁, h104ε₁, haη96ε₁, haε96ε₁, hε₁0, hε₁1,
      hε₁2⟩ := (ha82.and (hb711.and (hb83.and (haε106.and (h104ρ₁.and
    (((tendsto_const_mul_nhdsGT (by norm_num : (0 : ℝ) < 22)).eventually haη96).and
    (((tendsto_const_mul_sqrt_nhdsGT two_pos).eventually haε96).and
    (eventually_pos_nhdsGT.and ((eventually_lt_nhdsGT (by positivity : (0 : ℝ) < ρ₁ / 20)).and
    (eventually_sqrt_lt_nhdsGT (by norm_num : (0 : ℝ) < 1 / 200))))))))))).exists
  have P82A1 := h82' ha82ε₁ hb82ρ₁
  have P82A2 := h82' ha82ε₁ hb82ρ₁'
  have P711A1 := h711' ha711ρ₁ hb711ε₁
  have P711A2 := h711' ha711ρ₁' hb711ε₁
  have P83A1 := h83' ha83ρ₁ hb83ε₁
  have P83A2 := h83' ha83ρ₁' hb83ε₁
  -- γ₁
  have hsε₁ : 0 < Real.sqrt ε₁ := Real.sqrt_pos.2 hε₁0
  obtain ⟨γ₁, h61γ₁, P82A1γ, P82A2γ, P711A1γ, P711A2γ, P83A1γ, P83A2γ, hγ₁0, hγ₁1, hγ₁2,
      hγ₁3, hγ₁4, hγ₁5⟩ := (h61σ.and
    (((tendsto_const_mul_nhdsGT two_pos).eventually P82A1).and
    (((tendsto_const_mul_nhdsGT two_pos).eventually P82A2).and
    (((tendsto_const_mul_nhdsGT h3).eventually P711A1).and
    (((tendsto_const_mul_nhdsGT h3).eventually P711A2).and
    (((tendsto_const_mul_sqrt_nhdsGT (by norm_num : (0 : ℝ) < 10)).eventually P83A1).and
    (((tendsto_const_mul_sqrt_nhdsGT (by norm_num : (0 : ℝ) < 10)).eventually P83A2).and
    (eventually_pos_nhdsGT.and
    ((eventually_sqrt_lt_nhdsGT (by positivity : (0 : ℝ) < ε₁ / 100)).and
    ((eventually_sqrt_lt_nhdsGT (by positivity : (0 : ℝ) < ρ₁ * ε₁ / 400)).and
    ((eventually_lt_nhdsGT hδ0).and
    (((tendsto_const_mul_sqrt_nhdsGT (by norm_num : (0 : ℝ) < 14)).eventually
      (eventually_sqrt_lt_nhdsGT (by positivity : (0 : ℝ) < ρ₁ / 24))).and
    ((tendsto_const_mul_sqrt_nhdsGT (by norm_num : (0 : ℝ) < 14)).eventually
      (eventually_sqrt_lt_nhdsGT (by positivity : (0 : ℝ) < Real.sqrt ε₁ / 8))))))))))))))).exists
  -- β: split Theorem 6.1's (r₁, β) and Lemma 8.2's (r, ξ, β) filters
  obtain ⟨ar61, har61, aβ61, haβ61, h61q⟩ := eventually_prod_iff.1 h61γ₁
  obtain ⟨ar82A1, har82A1, bξβ82A1, hbξβ82A1, h82A1'⟩ := eventually_prod_iff.1 P82A1γ
  obtain ⟨ar82A2, har82A2, bξβ82A2, hbξβ82A2, h82A2'⟩ := eventually_prod_iff.1 P82A2γ
  obtain ⟨ar82B, har82B, bξβ82B, hbξβ82B, h82B'⟩ := eventually_prod_iff.1 P82Bγ
  obtain ⟨aξ82A1, haξ82A1, aβ82A1, haβ82A1, h82A1''⟩ := eventually_prod_iff.1 hbξβ82A1
  obtain ⟨aξ82A2, haξ82A2, aβ82A2, haβ82A2, h82A2''⟩ := eventually_prod_iff.1 hbξβ82A2
  obtain ⟨aξ82B, haξ82B, aβ82B, haβ82B, h82B''⟩ := eventually_prod_iff.1 hbξβ82B
  obtain ⟨β, haβ61β, haβ82A1β, haβ82A2β, haβ82Bβ, haβ106β, h712β, hβ0, hβ1, hβ2⟩ :=
    (haβ61.and (((tendsto_const_mul_nhdsGT two_pos).eventually haβ82A1).and
    (((tendsto_const_mul_nhdsGT two_pos).eventually haβ82A2).and
    (((tendsto_const_mul_nhdsGT two_pos).eventually haβ82B).and
    ((hhalf.eventually haβ106).and (h712.and (eventually_pos_nhdsGT.and
    ((eventually_lt_nhdsGT (by positivity : (0 : ℝ) < γ₁ / 2)).and
    (eventually_lt_nhdsGT (by positivity : (0 : ℝ) < γ₁)))))))))).exists
  -- r₁: also split Lemma 8.3's (r, ξ) and Lemma 10.6's (ξ, r₁) filters
  obtain ⟨ar83A1, har83A1, aξ83A1, haξ83A1, h83A1'⟩ := eventually_prod_iff.1 P83A1γ
  obtain ⟨ar83A2, har83A2, aξ83A2, haξ83A2, h83A2'⟩ := eventually_prod_iff.1 P83A2γ
  obtain ⟨ar83B, har83B, aξ83B, haξ83B, h83B'⟩ := eventually_prod_iff.1 P83Bγ
  have P106A := h106' haβ106β (hq106' haε106ε₁ haρ106ρ₁)
  have P106B := h106' haβ106β (hq106' haε106ε₂ haρ106ρ₂)
  obtain ⟨aξ106A, haξ106A, ar106A, har106A, h106A'⟩ := eventually_prod_iff.1 P106A
  obtain ⟨aξ106B, haξ106B, ar106B, har106B, h106B'⟩ := eventually_prod_iff.1 P106B
  obtain ⟨r₁, har61r, har82A1r, har82A2r, har82Br, har83A1r, har83A2r, har83Br, har106Ar,
      har106Br, hr₁3⟩ := (har61.and (har82A1.and (har82A2.and (har82B.and (har83A1.and
    (har83A2.and (har83B.and (har106A.and (har106B.and (eventually_ge_atTop 3)))))))))).exists
  -- ξ
  obtain ⟨ξ, P711A1ξ, P711A2ξ, P711Bξ, haξ82A1ξ, haξ82A2ξ, haξ82Bξ, haξ83A1ξ, haξ83A2ξ,
      haξ83Bξ, haξ106Aξ, haξ106Bξ, h104ξ, hξ0, hξ1, hξ2, hξ3, hξ4, hξ5⟩ :=
    (P711A1γ.and (P711A2γ.and (P711Bγ.and (haξ82A1.and (haξ82A2.and (haξ82B.and (haξ83A1.and
    (haξ83A2.and (haξ83B.and (haξ106A.and (haξ106B.and (h104ε₁.and (eventually_pos_nhdsGT.and
    ((eventually_lt_nhdsGT (by positivity : (0 : ℝ) < γ₁ / 4)).and
    ((eventually_lt_nhdsGT (by positivity : (0 : ℝ) < γ₂ / 4)).and
    ((eventually_lt_nhdsGT (by positivity : (0 : ℝ) < ρ₁ * ε₁ / 32)).and
    ((eventually_lt_nhdsGT (by positivity : (0 : ℝ) < ρ₂ * ε₂ / 32)).and
    (eventually_lt_nhdsGT (by positivity : (0 : ℝ) < Real.sqrt ε₁ / 8))))))))))))))))))).exists
  -- r₀
  have h61r₀ := h61q har61r haβ61β
  obtain ⟨r₀, h61r₀', hr₀1, hr₀2, hr₀3, hr₀4⟩ := (h61r₀.and
    ((eventually_le_natCast (a := r₁ / β)).and
    ((eventually_le_natCast (a := 8 / (ρ₁ * ε₁))).and
    ((eventually_le_natCast (a := 8 / (ρ₂ * ε₂))).and
    (eventually_le_natCast (a := 1 / δ)))))).exists
  have hsγ₁ := Real.sqrt_nonneg γ₁
  have hsγ₂ := Real.sqrt_nonneg γ₂
  have hξ1' : ξ < 1 := by linarith
  have hε₁1 : ε₁ < 1 := by linarith
  have hρε₁ : ρ₁ * ε₁ ≤ ρ₁ := by nlinarith
  have hρε₂ : ρ₂ * ε₂ ≤ ρ₂ := by nlinarith
  have hr₀β : (r₁ : ℝ) ≤ β * r₀ := by
    rw [div_le_iff₀ hβ0] at hr₀1; linarith [mul_comm (r₀ : ℝ) β]
  have hr₀A : 8 ≤ ρ₁ * ε₁ * r₀ := by
    rw [div_le_iff₀ (by positivity)] at hr₀2; linarith [mul_comm (r₀ : ℝ) (ρ₁ * ε₁)]
  have hr₀B : 8 ≤ ρ₂ * ε₂ * r₀ := by
    rw [div_le_iff₀ (by positivity)] at hr₀3; linarith [mul_comm (r₀ : ℝ) (ρ₂ * ε₂)]
  have hr₀δ : 1 ≤ δ * r₀ := by
    rw [div_le_iff₀ hδ0] at hr₀4; linarith [mul_comm (r₀ : ℝ) δ]
  refine ⟨⟨ε₂, ρ₂, γ₂, δ, σ, ρ₁, ε₁, γ₁, β, ξ, r₁, r₀⟩, ?_, ?_⟩
  · dsimp only [Consts.Good, Consts.TypeGood, Consts.typeA1, Consts.typeA2, Consts.typeB]
    refine ⟨⟨hρ₁0, le_rfl, by linarith, hε₁0, by linarith, hγ₁0, by linarith, by linarith,
      by linarith, by linarith, by linarith, hr₀β, hr₀A⟩,
      ⟨by positivity, by linarith, by linarith, hε₁0, by linarith, hγ₁0, by linarith,
      by linarith, by linarith, by linarith, by linarith, hr₀β, hr₀A⟩,
      ⟨hρ₂0, le_rfl, by linarith, hε₂0, by linarith, hγ₂0, by linarith, by linarith,
      by linarith, by linarith, by linarith, hr₀β, hr₀B⟩,
      hr₁3, hξ0, hβ0, hσ0, hσ1, by linarith, by linarith, by linarith, by linarith,
      by linarith, by linarith, hδ0, by linarith, by linarith, by linarith, by linarith,
      by linarith, hr₀δ, by linarith, by linarith⟩
  · have hμ : 0 < Consts.μ ⟨ε₂, ρ₂, γ₂, δ, σ, ρ₁, ε₁, γ₁, β, ξ, r₁, r₀⟩ := by
      have := Real.sqrt_pos.2 hγ₁0
      have := Real.sqrt_pos.2 hγ₂0
      unfold Consts.μ
      positivity
    filter_upwards [h61r₀', P711A1ξ,
      h82A1' har82A1r (h82A1'' haξ82A1ξ haβ82A1β),
      h83A1' har83A1r haξ83A1ξ, P711A2ξ,
      h82A2' har82A2r (h82A2'' haξ82A2ξ haβ82A2β),
      h83A2' har83A2r haξ83A2ξ, P711Bξ,
      h82B' har82Br (h82B'' haξ82Bξ haβ82Bβ),
      h83B' har83Br haξ83Bξ, h106A' haξ106Aξ har106Ar,
      h106B' haξ106Bξ har106Br, h104ξ, h712β,
      prop_10_3 ξ ⟨hξ0, hξ1'⟩ ε₁ ⟨hε₁0, hε₁1⟩ ρ₁ ⟨hρ₁0, by linarith⟩,
      prop_10_3 ξ ⟨hξ0, hξ1'⟩ ε₁ ⟨hε₁0, hε₁1⟩ (ρ₁ / 2) ⟨by positivity, by linarith⟩,
      prop_10_3 ξ ⟨hξ0, hξ1'⟩ ε₂ ⟨hε₂0, by linarith⟩ ρ₂ ⟨hρ₂0, by linarith⟩,
      h96' haη96ε₁ haε96ε₁, eq22 (β / 4) ⟨by positivity, by linarith⟩,
      (tendsto_natCast_atTop_atTop.const_mul_atTop hμ).eventually_ge_atTop (10 ^ 6)]
      with n i1 i2 i3 i4 i5 i6 i7 i8 i9 i10 i11 i12 i13 i14 i15 i16 i17 i18 i19 i20
    exact ⟨i1, ⟨i2, i3, i4⟩, ⟨i5, i6, i7⟩, ⟨i8, i9, i10⟩, i11, i12, i13, i14, i15, i16, i17,
      i18, i19, i20⟩

end MathlibExt.Combinatorics.LinearHypergraph.ErdosFaberLovasz
