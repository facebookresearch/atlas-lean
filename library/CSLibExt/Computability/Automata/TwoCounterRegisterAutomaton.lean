/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Automata.BottomUpRegisterAutomata
public import Cslib.Foundations.Semantics.LTS.Basic
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Basic.Sign.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# The register automaton of a two-counter machine

A two-counter machine with states `1, …, n` and a transition function on the state and the zero
tests of its counters is turned into a one-state bottom-up register automaton over the
composition algebra of rational polynomials. It reads the symbol `⊥` and then transitions of the
machine, and its six registers hold the state, the two counters, the number of transitions read,
a polynomial used for zero tests, and a witness.
-/

public section

namespace Cslib.BottomUpRegisterAutomataWanted

open Polynomial

/-- **Two-counter machines.** A two-counter machine `M` has `M.n ≥ 1` states, where `i : Fin M.n`
stands for the state `i + 1` of `{1, …, n}`, and a total transition function
`M.δ : Fin M.n × Bool × Bool → Fin M.n × SignType × SignType`. For a state `i` and zero-test
bits `b₁, b₂` (`true` for `1`, a positive counter, and `false` for `0`, a zero counter),
`M.δ (i, b₁, b₂) = (j, d₁, d₂)` gives the next state `j` and the changes `d₁, d₂ ∈ {-1, 0, 1}`
of the two counters, and `d_k = -1` only when `b_k = 1`. The *transition*
`((i, b₁, b₂), (j, d₁, d₂))` is determined by its source triple `(i, b₁, b₂)`, which names it.

Source: the ATLAS roadmap page *The register automaton of a two-counter machine*, for the definition
in this form; Adrien Boiret, Radosław Piórkowski and Janusz Schmude, “Reducing Transducer
Equivalence to Register Automata Problems Solved by "Hilbert Method"”, FSTTCS 2018, LIPIcs 122, pp.
48:1–48:16, doi:10.4230/LIPIcs.FSTTCS.2018.48 (not read; unverified); read in arXiv:1806.04361v2:
Section 4, Definition 18, pp. 14–15. -/
structure TwoCounterMachine where
  /-- The number of states. -/
  n : ℕ
  /-- There is at least one state. -/
  one_le_n : 1 ≤ n
  /-- The transition function: the next state and the changes of the two counters. -/
  δ : Fin n × Bool × Bool → Fin n × SignType × SignType
  /-- The first counter is decreased only when its zero-test bit is `1`. -/
  dec_fst : ∀ x, (δ x).2.1 = SignType.neg → x.2.1 = true
  /-- The second counter is decreased only when its zero-test bit is `1`. -/
  dec_snd : ∀ x, (δ x).2.2 = SignType.neg → x.2.2 = true

namespace TwoCounterMachine

variable (M : TwoCounterMachine)

/-- **Configurations.** A configuration `(q, c₁, c₂)` of `M` is a state and the values of the two
counters.

Source: the ATLAS roadmap page *The register automaton of a two-counter machine*; Adrien Boiret,
Radosław Piórkowski and Janusz Schmude, “Reducing Transducer Equivalence to Register Automata
Problems Solved by "Hilbert Method"”, FSTTCS 2018, LIPIcs 122, pp. 48:1–48:16,
doi:10.4230/LIPIcs.FSTTCS.2018.48 (not read; unverified); read in arXiv:1806.04361v2: Section 4,
Definition 18, p. 15 (configurations). -/
abbrev Config : Type := Fin M.n × ℕ × ℕ

/-- **Steps.** The transition named `x = (i, b₁, b₂)`, with `M.δ x = (j, d₁, d₂)`, leads from
`(q, c₁, c₂)` to `(j, c₁ + d₁, c₂ + d₂)` when `q = i` and, for `k = 1, 2`, `c_k = 0` exactly when
`b_k = 0`.

Source: the ATLAS roadmap page *The register automaton of a two-counter machine*; Adrien Boiret,
Radosław Piórkowski and Janusz Schmude, “Reducing Transducer Equivalence to Register Automata
Problems Solved by "Hilbert Method"”, FSTTCS 2018, LIPIcs 122, pp. 48:1–48:16,
doi:10.4230/LIPIcs.FSTTCS.2018.48 (not read; unverified); read in arXiv:1806.04361v2: Section 4,
Definition 18, p. 15 (the steps between configurations). -/
def Leads (x : Fin M.n × Bool × Bool) (γ γ' : M.Config) : Prop :=
  γ.1 = x.1 ∧ (γ.2.1 = 0 ↔ x.2.1 = false) ∧ (γ.2.2 = 0 ↔ x.2.2 = false) ∧
    γ'.1 = (M.δ x).1 ∧ (γ'.2.1 : ℤ) = γ.2.1 + ((M.δ x).2.1 : ℤ) ∧
    (γ'.2.2 : ℤ) = γ.2.2 + ((M.δ x).2.2 : ℤ)

/-- **The initial configuration** `(1, 0, 0)`: the state `1` and both counters `0`.

Source: the ATLAS roadmap page *The register automaton of a two-counter machine*; Adrien Boiret,
Radosław Piórkowski and Janusz Schmude, “Reducing Transducer Equivalence to Register Automata
Problems Solved by "Hilbert Method"”, FSTTCS 2018, LIPIcs 122, pp. 48:1–48:16,
doi:10.4230/LIPIcs.FSTTCS.2018.48 (not read; unverified); read in arXiv:1806.04361v2: Section 4, p.
15 (the initial configuration, with state 1 after the states are renamed 1, …, n). -/
def init : M.Config := (⟨0, M.one_le_n⟩, 0, 0)

/-- **The transition system of `M`.** `M.lts` is the labelled transition system (`Cslib.LTS`) on
the configurations of `M` whose transitions are labelled by the names of the transitions of `M`,
with a transition labelled `x` from `γ` to `γ'` exactly when the transition named `x` leads from
`γ` to `γ'` (`TwoCounterMachine.Leads`).

Source: the ATLAS roadmap page *The register automaton of a two-counter machine*; Adrien Boiret,
Radosław Piórkowski and Janusz Schmude, “Reducing Transducer Equivalence to Register Automata
Problems Solved by "Hilbert Method"”, FSTTCS 2018, LIPIcs 122, pp. 48:1–48:16,
doi:10.4230/LIPIcs.FSTTCS.2018.48 (not read; unverified); read in arXiv:1806.04361v2: Section 4,
Definition 18, p. 15 (the steps between configurations). -/
def lts : Cslib.LTS M.Config (Fin M.n × Bool × Bool) where
  Tr γ x γ' := M.Leads x γ γ'

/-- **Computations from `(1, 0, 0)`.** `M.Computation xs γ` holds when the transitions named by
the list `xs`, in order, form a computation from `(1, 0, 0)` that ends in the configuration `γ`:
there are configurations `γ₀ = (1, 0, 0), γ₁, …, γ_m = γ` such that the `l`-th transition leads
from `γ_{l-1}` to `γ_l`, that is, a multistep transition of `M.lts` from `M.init` to `γ` labelled
by `xs` (`Cslib.LTS.MTr`). The empty list is a computation that ends in `(1, 0, 0)`.

Source: the ATLAS roadmap page *The register automaton of a two-counter machine*; Adrien Boiret,
Radosław Piórkowski and Janusz Schmude, “Reducing Transducer Equivalence to Register Automata
Problems Solved by "Hilbert Method"”, FSTTCS 2018, LIPIcs 122, pp. 48:1–48:16,
doi:10.4230/LIPIcs.FSTTCS.2018.48 (not read; unverified); read in arXiv:1806.04361v2: Section 4,
Definition 18 and the reachability problem, p. 15. -/
def Computation (xs : List (Fin M.n × Bool × Bool)) (γ : M.Config) : Prop :=
  M.lts.MTr M.init xs γ

/-- **Reachability of the last state.** The state `n` is reachable from the state `1` when some
computation from `(1, 0, 0)` ends in a configuration with state `n`.

Source: the ATLAS roadmap page *The register automaton of a two-counter machine*; Adrien Boiret,
Radosław Piórkowski and Janusz Schmude, “Reducing Transducer Equivalence to Register Automata
Problems Solved by "Hilbert Method"”, FSTTCS 2018, LIPIcs 122, pp. 48:1–48:16,
doi:10.4230/LIPIcs.FSTTCS.2018.48 (not read; unverified); read in arXiv:1806.04361v2: Section 4, p.
15 (reachability from state 1 to state n). -/
def LastReachable : Prop :=
  ∃ xs γ, M.Computation xs γ ∧ ((γ.1 : ℕ) + 1 = M.n)

/-- **The polynomials `E_i`.** For a state `i : Fin M.n`, standing for the state `i + 1`,
`M.E i` is the product of `x - (j + 1)` over the states `j ≠ i`, that is
`E_{i+1}(x) = ∏_{1 ≤ j ≤ n, j ≠ i + 1} (x - j)`, Mathlib's nodal polynomial `Lagrange.nodal` of the
nodes `j + 1` for the states `j ≠ i`; it is `1` when `n = 1` (`TwoCounterMachine.E_eq_one`).

Source: the ATLAS roadmap page *The register automaton of a two-counter machine*; Adrien Boiret,
Radosław Piórkowski and Janusz Schmude, “Reducing Transducer Equivalence to Register Automata
Problems Solved by "Hilbert Method"”, FSTTCS 2018, LIPIcs 122, pp. 48:1–48:16,
doi:10.4230/LIPIcs.FSTTCS.2018.48 (not read; unverified); read in arXiv:1806.04361v2: Section 4, p.
15 (the polynomial written P_{q=i} there). -/
noncomputable def E (i : Fin M.n) : ℚ[X] :=
  Lagrange.nodal (Finset.univ.erase i) fun j : Fin M.n => ((j : ℕ) : ℚ) + 1

/-- **The register update of a transition.** For the transition named `x = (i, b₁, b₂)` with
`M.δ x = (j, d₁, d₂)` and the registers `(r_q, r₁, r₂, r₊, r_z, r_w)` of the only child, at
positions `0, …, 5`, the new registers are `r_q ← j + 1`, `r₁ ← r₁ + d₁`, `r₂ ← r₂ + d₂`,
`r₊ ← r₊ + 1`, `r_z ← r_z × (x - r₊ - 1)` and `r_w ← r_w × (E_{i+1} ∘ r_q) × T₁ × T₂`, all
computed from the registers before the step, where `T_k = r_k` if `b_k = 1` and
`T_k = r_z ∘ r_k` if `b_k = 0`.

Source: the ATLAS roadmap page *The register automaton of a two-counter machine*; Adrien Boiret,
Radosław Piórkowski and Janusz Schmude, “Reducing Transducer Equivalence to Register Automata
Problems Solved by "Hilbert Method"”, FSTTCS 2018, LIPIcs 122, pp. 48:1–48:16,
doi:10.4230/LIPIcs.FSTTCS.2018.48 (not read; unverified); read in arXiv:1806.04361v2: Section 4, p.
16 (the register updates). -/
noncomputable def update (x : Fin M.n × Bool × Bool) (r : Fin 1 × Fin 6 → ℚ[X]) : Fin 6 → ℚ[X] :=
  ![C ((((M.δ x).1 : ℕ) : ℚ) + 1),
    r (0, 1) + C (((M.δ x).2.1 : ℤ) : ℚ),
    r (0, 2) + C (((M.δ x).2.2 : ℤ) : ℚ),
    r (0, 3) + 1,
    r (0, 4) * (X - r (0, 3) - 1),
    r (0, 5) * (M.E x.1).comp (r (0, 0)) *
      (if x.2.1 then r (0, 1) else (r (0, 4)).comp (r (0, 1))) *
      (if x.2.2 then r (0, 2) else (r (0, 4)).comp (r (0, 2)))]

/-- **The output function.** At the only state, the output on the registers
`(r_q, r₁, r₂, r₊, r_z, r_w)` is `(E_n ∘ r_q) × r_w`.

Source: the ATLAS roadmap page *The register automaton of a two-counter machine*; Adrien Boiret,
Radosław Piórkowski and Janusz Schmude, “Reducing Transducer Equivalence to Register Automata
Problems Solved by "Hilbert Method"”, FSTTCS 2018, LIPIcs 122, pp. 48:1–48:16,
doi:10.4230/LIPIcs.FSTTCS.2018.48 (not read; unverified); read in arXiv:1806.04361v2: Section 4, p.
16 (the output function). The source prints the output with the factor for a free index i; the page
takes the factor for the last state n, as the source's next sentence describes. -/
noncomputable def output (r : Fin 6 → ℚ[X]) : ℚ[X] :=
  (M.E ⟨M.n - 1, Nat.sub_lt M.one_le_n Nat.one_pos⟩).comp (r 0) * r 5

/-- Unfolds `TwoCounterMachine.Leads`. -/
theorem leads_iff (x : Fin M.n × Bool × Bool) (γ γ' : M.Config) :
    M.Leads x γ γ' ↔ γ.1 = x.1 ∧ (γ.2.1 = 0 ↔ x.2.1 = false) ∧ (γ.2.2 = 0 ↔ x.2.2 = false) ∧
      γ'.1 = (M.δ x).1 ∧ (γ'.2.1 : ℤ) = γ.2.1 + ((M.δ x).2.1 : ℤ) ∧
      (γ'.2.2 : ℤ) = γ.2.2 + ((M.δ x).2.2 : ℤ) := by
  unfold Leads
  exact Iff.rfl

/-- Unfolds `TwoCounterMachine.init`. -/
theorem init_def : M.init = (⟨0, M.one_le_n⟩, 0, 0) := by
  unfold init
  rfl

/-- Unfolds `TwoCounterMachine.LastReachable`. -/
theorem lastReachable_iff :
    M.LastReachable ↔ ∃ xs γ, M.Computation xs γ ∧ ((γ.1 : ℕ) + 1 = M.n) := by
  unfold LastReachable
  exact Iff.rfl

/-- Unfolds `TwoCounterMachine.E`. -/
theorem E_def (i : Fin M.n) : M.E i = ∏ j ∈ Finset.univ.erase i, (X - C (((j : ℕ) : ℚ) + 1)) := by
  unfold E
  exact Lagrange.nodal_eq _ _

/-- With a single state, the polynomial `E_1` is the empty product `1`.

Source: the ATLAS roadmap page *The register automaton of a two-counter machine*. -/
theorem E_eq_one (hn : M.n = 1) (i : Fin M.n) : M.E i = 1 := by
  have h : Finset.univ.erase i = ∅ := by
    ext j
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.notMem_empty, iff_false]
    exact fun hj => hj (Fin.ext (by omega))
  unfold E
  rw [h]
  exact Lagrange.nodal_empty

/-- Unfolds `TwoCounterMachine.lts`: its transition labelled `x` from `γ` to `γ'` is a step of the
transition named `x`. -/
theorem lts_tr (x : Fin M.n × Bool × Bool) (γ γ' : M.Config) :
    M.lts.Tr γ x γ' ↔ M.Leads x γ γ' := by
  unfold lts
  exact Iff.rfl

/-- Unfolds `TwoCounterMachine.Computation`: a computation from `(1, 0, 0)` is a multistep
transition of `M.lts` from `M.init`. -/
theorem computation_iff (xs : List (Fin M.n × Bool × Bool)) (γ : M.Config) :
    M.Computation xs γ ↔ M.lts.MTr M.init xs γ := by
  unfold Computation
  exact Iff.rfl

/-- Unfolds `TwoCounterMachine.update`. -/
theorem update_def (x : Fin M.n × Bool × Bool) (r : Fin 1 × Fin 6 → ℚ[X]) :
    M.update x r =
      ![C ((((M.δ x).1 : ℕ) : ℚ) + 1),
        r (0, 1) + C (((M.δ x).2.1 : ℤ) : ℚ),
        r (0, 2) + C (((M.δ x).2.2 : ℤ) : ℚ),
        r (0, 3) + 1,
        r (0, 4) * (X - r (0, 3) - 1),
        r (0, 5) * (M.E x.1).comp (r (0, 0)) *
          (if x.2.1 then r (0, 1) else (r (0, 4)).comp (r (0, 1))) *
          (if x.2.2 then r (0, 2) else (r (0, 4)).comp (r (0, 2)))] := by
  unfold update
  rfl

/-- Unfolds `TwoCounterMachine.output`. -/
theorem output_def (r : Fin 6 → ℚ[X]) :
    M.output r = (M.E ⟨M.n - 1, Nat.sub_lt M.one_le_n Nat.one_pos⟩).comp (r 0) * r 5 := by
  unfold output
  rfl


end TwoCounterMachine

section Polynomial

variable {I : Type*}

private theorem isPolynomial_const (p : ℚ[X]) :
    compositionAlgebra.IsPolynomial (fun _ : I → ℚ[X] => p) :=
  ⟨FirstOrder.Language.Term.var (Sum.inl p), fun _ => rfl⟩

private theorem isPolynomial_var (i : I) :
    compositionAlgebra.IsPolynomial (fun x : I → ℚ[X] => x i) :=
  ⟨FirstOrder.Language.Term.var (Sum.inr i), fun _ => rfl⟩

private theorem isPolynomial_op (k : Fin 3) {f g : (I → ℚ[X]) → ℚ[X]}
    (hf : compositionAlgebra.IsPolynomial f) (hg : compositionAlgebra.IsPolynomial g) :
    compositionAlgebra.IsPolynomial (fun x => if k = 0 then f x + g x
      else if k = 1 then f x * g x else (f x).comp (g x)) := by
  obtain ⟨s, hs⟩ := hf
  obtain ⟨t, ht⟩ := hg
  refine ⟨FirstOrder.Language.Term.func (L := compositionLanguage) ⟨k, rfl⟩ ![s, t], fun x => ?_⟩
  change _ = if k = 0 then f x + g x else if k = 1 then f x * g x else (f x).comp (g x)
  rw [← hs x, ← ht x]
  rfl

private theorem isPolynomial_add {f g : (I → ℚ[X]) → ℚ[X]}
    (hf : compositionAlgebra.IsPolynomial f) (hg : compositionAlgebra.IsPolynomial g) :
    compositionAlgebra.IsPolynomial (fun x => f x + g x) :=
  isPolynomial_op 0 hf hg

private theorem isPolynomial_mul {f g : (I → ℚ[X]) → ℚ[X]}
    (hf : compositionAlgebra.IsPolynomial f) (hg : compositionAlgebra.IsPolynomial g) :
    compositionAlgebra.IsPolynomial (fun x => f x * g x) :=
  isPolynomial_op 1 hf hg

private theorem isPolynomial_comp {f g : (I → ℚ[X]) → ℚ[X]}
    (hf : compositionAlgebra.IsPolynomial f) (hg : compositionAlgebra.IsPolynomial g) :
    compositionAlgebra.IsPolynomial (fun x => (f x).comp (g x)) :=
  isPolynomial_op 2 hf hg

private theorem isPolynomial_congr {f g : (I → ℚ[X]) → ℚ[X]}
    (hf : compositionAlgebra.IsPolynomial f) (h : ∀ x, f x = g x) :
    compositionAlgebra.IsPolynomial g := by
  obtain ⟨t, ht⟩ := hf
  exact ⟨t, fun x => (ht x).trans (h x)⟩

end Polynomial

namespace TwoCounterMachine

variable (M : TwoCounterMachine)

/-- The register update of every transition of `M` is a tuple of polynomial functions of the
composition algebra.

Source: the ATLAS roadmap page *The register automaton of a two-counter machine*. -/
theorem update_isPolynomialTuple (x : Fin M.n × Bool × Bool) :
    compositionAlgebra.IsPolynomialTuple (M.update x) := by
  intro j
  fin_cases j
  · exact isPolynomial_const _
  · exact isPolynomial_add (isPolynomial_var _) (isPolynomial_const _)
  · exact isPolynomial_add (isPolynomial_var _) (isPolynomial_const _)
  · exact isPolynomial_add (isPolynomial_var _) (isPolynomial_const _)
  · refine isPolynomial_mul (isPolynomial_var (0, 4)) (isPolynomial_congr
      (isPolynomial_add (isPolynomial_add (isPolynomial_const X)
        (isPolynomial_mul (isPolynomial_const (-1)) (isPolynomial_var (0, 3))))
        (isPolynomial_const (-1))) fun r => ?_)
    ring
  · have hT (b : Bool) (k : Fin 6) : compositionAlgebra.IsPolynomial
        (fun r : Fin 1 × Fin 6 → ℚ[X] =>
          if b then r (0, k) else (r (0, 4)).comp (r (0, k))) := by
      cases b
      · exact isPolynomial_comp (isPolynomial_var _) (isPolynomial_var _)
      · exact isPolynomial_var _
    exact isPolynomial_mul (isPolynomial_mul (isPolynomial_mul (isPolynomial_var _)
      (isPolynomial_comp (isPolynomial_const _) (isPolynomial_var _))) (hT _ 1)) (hT _ 2)

/-- The output function of `M` is a polynomial function of the composition algebra.

Source: the ATLAS roadmap page *The register automaton of a two-counter machine*. -/
theorem output_isPolynomial : compositionAlgebra.IsPolynomial M.output :=
  isPolynomial_mul (isPolynomial_comp (isPolynomial_const _) (isPolynomial_var _))
    (isPolynomial_var _)

/-- **Ranks of the input symbols.** The symbol `⊥`, written `none`, has rank `0`, and every
transition of `M`, written `some x` for the transition named `x`, has rank `1`.

Source: the ATLAS roadmap page *The register automaton of a two-counter machine*; Adrien Boiret,
Radosław Piórkowski and Janusz Schmude, “Reducing Transducer Equivalence to Register Automata
Problems Solved by "Hilbert Method"”, FSTTCS 2018, LIPIcs 122, pp. 48:1–48:16,
doi:10.4230/LIPIcs.FSTTCS.2018.48 (not read; unverified); read in arXiv:1806.04361v2: Section 4, p.
15 (the signature of ⊥ of rank 0 and the transitions of rank 1). -/
def symbolRank : Option (Fin M.n × Bool × Bool) → ℕ
  | none => 0
  | some _ => 1

/-- **The register automaton `M'` of a two-counter machine `M`.** It is the bottom-up register
automaton over `compositionAlgebra`, the composition algebra of rational polynomials, with:

* the input symbols `⊥` (written `none`), of rank `0`, and the transitions of `M` (written
  `some x` for the transition named `x`), of rank `1`;
* a single state and six registers `(r_q, r₁, r₂, r₊, r_z, r_w)`, at positions `0, …, 5`;
* for `⊥`, the single rule setting the registers to the constant polynomials
  `(1, 0, 0, 0, 1, 1)`;
* for each transition `x`, the single rule with the update `TwoCounterMachine.update`;
* the output `TwoCounterMachine.output`, that is `(E_n ∘ r_q) × r_w`, at the state; the index `n`
  is the page's reading of the source's output function, which prints the state factor with a
  free index.

The updates and the output are polynomial functions of the composition algebra, with the
polynomials `x`, `E_i` and the integers involved as constants.

Source: the ATLAS roadmap page *The register automaton of a two-counter machine*, for the automaton
in this form, including the initial register values, which are chosen there; Adrien Boiret, Radosław
Piórkowski and Janusz Schmude, “Reducing Transducer Equivalence to Register Automata Problems Solved
by "Hilbert Method"”, FSTTCS 2018, LIPIcs 122, pp. 48:1–48:16, doi:10.4230/LIPIcs.FSTTCS.2018.48
(not read; unverified); read in arXiv:1806.04361v2: Section 4, the reduction of two-counter
reachability, pp. 15–16 (the six registers, the zero-test and state polynomials, the register
updates and the output function). -/
noncomputable def registerAutomaton :
    BottomUpRegisterAutomaton compositionAlgebra Unit (Option (Fin M.n × Bool × Bool)) where
  finite_states := inferInstance
  finite_alphabet := inferInstance
  rank := M.symbolRank
  registers := 6
  transitions
    | none => {⟨Fin.elim0, (), fun _ => ![1, 0, 0, 0, 1, 1], fun _ => isPolynomial_const _⟩}
    | some x => {⟨fun _ => (), (), M.update x, M.update_isPolynomialTuple x⟩}
  finite_transitions := by
    refine (Set.finite_range fun a : Option (Fin M.n × Bool × Bool) =>
      (⟨a, match a with
        | none => ⟨Fin.elim0, (), fun _ => ![1, 0, 0, 0, 1, 1], fun _ => isPolynomial_const _⟩
        | some x => ⟨fun _ => (), (), M.update x, M.update_isPolynomialTuple x⟩⟩ :
        Σ a, RegisterTransition compositionAlgebra Unit (M.symbolRank a) 6)).subset ?_
    rintro ⟨a, d⟩ hd
    cases a with
    | none =>
      obtain rfl := Set.mem_singleton_iff.mp hd
      exact ⟨none, rfl⟩
    | some x =>
      obtain rfl := Set.mem_singleton_iff.mp hd
      exact ⟨some x, rfl⟩
  out _ := some ⟨M.output, M.output_isPolynomial⟩

/-- The symbol `⊥` has rank `0`. -/
@[simp] theorem symbolRank_none : M.symbolRank none = 0 := by
  unfold symbolRank
  rfl

/-- Every transition has rank `1`. -/
@[simp] theorem symbolRank_some (x : Fin M.n × Bool × Bool) : M.symbolRank (some x) = 1 := by
  unfold symbolRank
  rfl

/-- The ranks of the input symbols of `M.registerAutomaton` are given by `symbolRank`. -/
@[simp] theorem registerAutomaton_rank : M.registerAutomaton.rank = M.symbolRank := by
  unfold registerAutomaton
  rfl

/-- The symbol `⊥` has rank `0` in `M.registerAutomaton`. -/
theorem registerAutomaton_rank_none : M.registerAutomaton.rank none = 0 := by
  rw [registerAutomaton_rank, symbolRank_none]

/-- Every transition has rank `1` in `M.registerAutomaton`. -/
theorem registerAutomaton_rank_some (x : Fin M.n × Bool × Bool) :
    M.registerAutomaton.rank (some x) = 1 := by
  rw [registerAutomaton_rank, symbolRank_some]

/-- `M.registerAutomaton` has six registers. -/
@[simp] theorem registerAutomaton_registers : M.registerAutomaton.registers = 6 := by
  unfold registerAutomaton
  rfl

/-- The rules of `M.registerAutomaton` for `⊥` are exactly the rules whose update is the constant
tuple `(1, 0, 0, 0, 1, 1)`, with the registers numbered through `registerAutomaton_registers`. -/
theorem mem_registerAutomaton_transitions_none
    (d : RegisterTransition compositionAlgebra Unit (M.registerAutomaton.rank none)
      M.registerAutomaton.registers) :
    d ∈ M.registerAutomaton.transitions none ↔
      ∀ r j, d.update r j =
        (![1, 0, 0, 0, 1, 1] : Fin 6 → ℚ[X]) (Fin.cast M.registerAutomaton_registers j) := by
  constructor
  · intro h r j
    have h' : d = ⟨Fin.elim0, (), fun _ => ![1, 0, 0, 0, 1, 1], fun _ => isPolynomial_const _⟩ :=
      h
    subst h'
    rfl
  · intro h
    obtain ⟨c, p, u, hu⟩ := d
    have hu' : u = fun _ => ![1, 0, 0, 0, 1, 1] := funext fun r => funext fun j => h r j
    subst hu'
    rfl

/-- The rules of `M.registerAutomaton` for the transition named `x` are exactly the rules whose
update is `M.update x`, with the child positions and the registers numbered through
`registerAutomaton_rank_some` and `registerAutomaton_registers`. -/
theorem mem_registerAutomaton_transitions_some (x : Fin M.n × Bool × Bool)
    (d : RegisterTransition compositionAlgebra Unit (M.registerAutomaton.rank (some x))
      M.registerAutomaton.registers) :
    d ∈ M.registerAutomaton.transitions (some x) ↔
      ∀ r j, d.update r j =
        M.update x (fun p => r (Fin.cast (M.registerAutomaton_rank_some x).symm p.1,
          Fin.cast M.registerAutomaton_registers.symm p.2))
          (Fin.cast M.registerAutomaton_registers j) := by
  constructor
  · intro h r j
    have h' : d = ⟨fun _ => (), (), M.update x, M.update_isPolynomialTuple x⟩ := h
    subst h'
    rfl
  · intro h
    obtain ⟨c, p, u, hu⟩ := d
    have hu' : u = M.update x := funext fun r => funext fun j => h r j
    subst hu'
    rfl

/-- The output of `M.registerAutomaton` at its only state is `TwoCounterMachine.output`, with the
registers numbered through `registerAutomaton_registers`. -/
theorem registerAutomaton_out (q : Unit) :
    (M.registerAutomaton.out q).map Subtype.val =
      some fun rs => M.output (rs ∘ Fin.cast M.registerAutomaton_registers.symm) := by
  unfold registerAutomaton
  rfl

end TwoCounterMachine

end Cslib.BottomUpRegisterAutomataWanted
