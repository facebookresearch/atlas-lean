/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.SearchProblems
public import CSLibExt.Computability.SatTimeM
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Set.Card
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness

/-!
# Levin reductions

A Levin reduction from a relation `R₁` to a relation `R₂` on bitstrings is a triple `(f, g, h)`
of polynomial-time computable functions: `f` maps instances, `g` carries each witness `w` of an
instance `x` for `R₁` to a witness of `f x` for `R₂`, and `h` pulls each witness of `f x` for
`R₂` back to a witness of `x` for `R₁`. This file defines Levin reductions and Levin
reducibility, proves that the instance map of a Levin reduction is a polynomial-time many-one
(Karp) reduction between the languages of the relations, and defines honest reductions, the
canonical relation of SAT, NP-hardness under Levin reductions (which implies NP-hardness under
polynomial-time many-one reductions), promise problems given by relations, Levin reductions
between them, and randomized Levin reductions with `ε`-error.

Conventions:
* a relation `R ⊆ {0,1}* × {0,1}*` is a search relation `Cslib.SearchProblemsWanted.SearchRel`,
  with `R x w = true` meaning `(x, w) ∈ R`, and its language `L(R) = {x | ∃ w, (x, w) ∈ R}` is
  the decision problem `SearchRel.language R`;
* efficiently computable means polynomial-time computable under the canonical bitstring
  encodings, `MetaMathlibExt.ComplexityTheory.IsPolyTime`, as for the canonical classes and
  `Cslib.Complexity.PolyManyOneRed`;
* the probability of an event over a uniformly random `r ∈ {0,1}^n` is the number of such `r` in
  the event divided by `2 ^ n`, as for the canonical class `BPP`;
* SAT is the canonical CNF satisfiability problem `Cslib.CookLevin.satDec`, and its relation is
  the one checked by the verifier `Cslib.CookLevin.satVerifier` that puts it in NP: a witness is
  read as one bit per literal of the formula, in order, and a variable takes the bit at its first
  occurrence (false if the witness is too short).

## References

* Noam Mazor and Rafael Pass, "Gap MCSP is not (Levin) NP-complete in Obfustopia",
  *39th Computational Complexity Conference (CCC 2024)*, LIPIcs, 2024,
  https://doi.org/10.4230/LIPIcs.CCC.2024.36
-/

@[expose] public section

namespace Cslib.SearchProblemsWanted.SearchRel

open Cslib.Complexity

open Classical in
/-- **The language of a relation.** For a relation $R \subseteq \{0,1\}^* \times \{0,1\}^*$, its
language $L(R) = \{x : \exists w,\ (x, w) \in R\}$, as a decision problem: it accepts a bitstring
$x$ exactly when $(x, w) \in R$ for some bitstring $w$.

Source: Noam Mazor and Rafael Pass, "Gap MCSP is not (Levin) NP-complete in Obfustopia",
*39th Computational Complexity Conference (CCC 2024)*, LIPIcs, 2024,
https://doi.org/10.4230/LIPIcs.CCC.2024.36 (Section 2.4, before Definition 7). -/
noncomputable def language (R : SearchRel) : DecisionProblem :=
  fun x => decide (∃ w : List Bool, R x w = true)

@[simp]
theorem language_eq_true_iff {R : SearchRel} {x : List Bool} :
    R.language x = true ↔ ∃ w : List Bool, R x w = true := by
  simp [language]

end Cslib.SearchProblemsWanted.SearchRel

namespace Cslib.Complexity

open Cslib.SearchProblemsWanted (SearchRel)

/-- **Levin reductions.** Let $R_1, R_2 \subseteq \{0,1\}^* \times \{0,1\}^*$ be relations. A
triple $(f, g, h)$ of functions $f : \{0,1\}^* \to \{0,1\}^*$ and
$g, h : \{0,1\}^* \times \{0,1\}^* \to \{0,1\}^*$ is a Levin reduction from $R_1$ to $R_2$ when
$f$, $g$ and $h$ are polynomial-time computable and
* for every $(x, w) \in R_1$, $(f(x), g(x, w)) \in R_2$, and
* for all bitstrings $x$ and $w$, if $(f(x), w) \in R_2$ then $(x, h(x, w)) \in R_1$.

Polynomial time is measured under the canonical bitstring encodings, pairs included.

Source: Noam Mazor and Rafael Pass, "Gap MCSP is not (Levin) NP-complete in Obfustopia",
*39th Computational Complexity Conference (CCC 2024)*, LIPIcs, 2024,
https://doi.org/10.4230/LIPIcs.CCC.2024.36 (Definition 7). -/
def IsLevinReduction (R₁ R₂ : SearchRel) (f : List Bool → List Bool)
    (g h : List Bool × List Bool → List Bool) : Prop :=
  IsPolyTime f ∧ IsPolyTime g ∧ IsPolyTime h ∧
    (∀ x w : List Bool, R₁ x w = true → R₂ (f x) (g (x, w)) = true) ∧
    (∀ x w : List Bool, R₂ (f x) w = true → R₁ x (h (x, w)) = true)

/-- **Levin reducibility.** A relation $R_1 \subseteq \{0,1\}^* \times \{0,1\}^*$ Levin-reduces to
a relation $R_2 \subseteq \{0,1\}^* \times \{0,1\}^*$ when some triple $(f, g, h)$ is a Levin
reduction from $R_1$ to $R_2$: $f : \{0,1\}^* \to \{0,1\}^*$ and
$g, h : \{0,1\}^* \times \{0,1\}^* \to \{0,1\}^*$ are polynomial-time computable,
$(f(x), g(x, w)) \in R_2$ for every $(x, w) \in R_1$, and $(x, h(x, w)) \in R_1$ for all bitstrings
$x$ and $w$ with $(f(x), w) \in R_2$.

Source: Noam Mazor and Rafael Pass, "Gap MCSP is not (Levin) NP-complete in Obfustopia",
*39th Computational Complexity Conference (CCC 2024)*, LIPIcs, 2024,
https://doi.org/10.4230/LIPIcs.CCC.2024.36 (Definition 7). -/
def LevinRed (R₁ R₂ : SearchRel) : Prop :=
  ∃ (f : List Bool → List Bool) (g h : List Bool × List Bool → List Bool),
    IsLevinReduction R₁ R₂ f g h

/-- **The instance map of a Levin reduction is a Karp reduction.** Let $(f, g, h)$ be a Levin
reduction from a relation $R_1 \subseteq \{0,1\}^* \times \{0,1\}^*$ to a relation
$R_2 \subseteq \{0,1\}^* \times \{0,1\}^*$. Then $f$ is a Karp reduction from $L(R_1)$ to $L(R_2)$,
where $L(R) = \{x : \exists w,\ (x, w) \in R\}$: $f$ is polynomial-time computable and, for every
bitstring $x$, $x \in L(R_1)$ if and only if $f(x) \in L(R_2)$.

Source: Noam Mazor and Rafael Pass, "Gap MCSP is not (Levin) NP-complete in Obfustopia",
*39th Computational Complexity Conference (CCC 2024)*, LIPIcs, 2024,
https://doi.org/10.4230/LIPIcs.CCC.2024.36 (Remark 8). -/
theorem IsLevinReduction.isKarpReduction {R₁ R₂ : SearchRel} {f : List Bool → List Bool}
    {g h : List Bool × List Bool → List Bool} (hfgh : IsLevinReduction R₁ R₂ f g h) :
    IsPolyTime f ∧ ∀ x : List Bool, R₁.language x = R₂.language (f x) := by
  obtain ⟨hf, -, -, hg, hh⟩ := hfgh
  refine ⟨hf, fun x => Bool.eq_iff_iff.mpr ?_⟩
  simp only [SearchRel.language_eq_true_iff]
  exact ⟨fun ⟨w, hw⟩ => ⟨g (x, w), hg x w hw⟩, fun ⟨w, hw⟩ => ⟨h (x, w), hh x w hw⟩⟩

/-- **Levin reducibility implies Karp reducibility.** If a relation
$R_1 \subseteq \{0,1\}^* \times \{0,1\}^*$ Levin-reduces to a relation
$R_2 \subseteq \{0,1\}^* \times \{0,1\}^*$, then the language $L(R_1)$ is polynomial-time many-one
reducible to the language $L(R_2)$, where $L(R) = \{x : \exists w,\ (x, w) \in R\}$.

Source: Noam Mazor and Rafael Pass, "Gap MCSP is not (Levin) NP-complete in Obfustopia",
*39th Computational Complexity Conference (CCC 2024)*, LIPIcs, 2024,
https://doi.org/10.4230/LIPIcs.CCC.2024.36 (Remark 8). -/
theorem LevinRed.polyManyOneRed {R₁ R₂ : SearchRel} (h : LevinRed R₁ R₂) :
    PolyManyOneRed R₁.language R₂.language :=
  let ⟨f, _, _, hfgh⟩ := h
  ⟨f, hfgh.isKarpReduction⟩

/-- **Honest reductions.** A function $f : \{0,1\}^* \to \{0,1\}^*$, such as the instance map of a
Levin reduction $(f, g, h)$, is honest when there is a real number $\delta > 0$ with
$|f(x)| \ge |x|^{\delta}$ for all bitstrings $x$ of large enough length: there are $\delta > 0$ and
$N \in \mathbb{N}$ such that $|f(x)| \ge |x|^{\delta}$ for every bitstring $x$ with $|x| \ge N$.
A Levin reduction is honest when its instance map is.

Source: Noam Mazor and Rafael Pass, "Gap MCSP is not (Levin) NP-complete in Obfustopia",
*39th Computational Complexity Conference (CCC 2024)*, LIPIcs, 2024,
https://doi.org/10.4230/LIPIcs.CCC.2024.36 (Section 2.4, after Remark 8). -/
def IsHonest (f : List Bool → List Bool) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ x : List Bool, N ≤ x.length →
    (x.length : ℝ) ^ δ ≤ ((f x).length : ℝ)

/-- **The canonical relation of SAT.** $R_{\mathrm{SAT}} = \{(\phi, v) : \phi[v] = 1\}$, with
formulas and assignments written as bitstrings as the verifier that puts SAT in NP reads them:
$(x, v) \in R_{\mathrm{SAT}}$ exactly when $x$ is the length-prefixed binary code of a CNF formula
$\phi$, with variable indices written in binary, and every clause of $\phi$ has a literal $(i, b)$,
with variable $i$ and polarity $b$, such that $v_\phi(i) = b$. Here $v_\phi(i)$ is the bit of $v$ at
the first position at which $i$ occurs in the list of the variables of the literals of $\phi$,
taken clause by clause and in order, and is false if $v$ has no bit at that position; no other bit
of $v$ is read.

Source: Noam Mazor and Rafael Pass, "Gap MCSP is not (Levin) NP-complete in Obfustopia",
*39th Computational Complexity Conference (CCC 2024)*, LIPIcs, 2024,
https://doi.org/10.4230/LIPIcs.CCC.2024.36 (Section 2.4, after Remark 8). The source writes an
assignment to a formula over $n$ variables as $v \in \{0,1\}^n$, one bit per variable (Section 2.1),
and fixes no bitstring code of formulas; reading $v$ one bit per literal occurrence, as the verifier
does, is the choice made here. -/
def satRel : SearchRel := fun x v => (Cslib.CookLevin.satVerifier (x, v)).ret

/-- **The language of the canonical SAT relation is SAT.** For every bitstring $x$, there is a
bitstring $v$ with $(x, v) \in R_{\mathrm{SAT}}$ if and only if $x$ is the length-prefixed binary
code of a satisfiable CNF formula: $L(R_{\mathrm{SAT}})$ is the decision problem SAT.

Here $(x, v) \in R_{\mathrm{SAT}}$ exactly when $x$ is the length-prefixed binary code of a CNF
formula $\phi$, with variable indices written in binary, and every clause of $\phi$ has a literal
$(i, b)$, with variable $i$ and polarity $b$, such that $v_\phi(i) = b$, where $v_\phi(i)$ is the
bit of $v$ at the first position at which $i$ occurs in the list of the variables of the literals
of $\phi$, taken clause by clause and in order, and is false if $v$ has no bit at that position.

Source: Noam Mazor and Rafael Pass, "Gap MCSP is not (Levin) NP-complete in Obfustopia",
*39th Computational Complexity Conference (CCC 2024)*, LIPIcs, 2024,
https://doi.org/10.4230/LIPIcs.CCC.2024.36 (Section 2.4: the language of a relation before
Definition 7, the canonical relation of SAT after Remark 8). The source takes $R_{\mathrm{SAT}}$ as
the canonical relation of SAT; that its language is SAT, for these encodings, is derived here. -/
theorem language_satRel : satRel.language = Cslib.CookLevin.satDec := by
  funext x
  rw [Bool.eq_iff_iff, SearchRel.language_eq_true_iff]
  constructor
  · rintro ⟨v, hv⟩
    change (Cslib.CookLevin.satVerifier (x, v)).ret = true at hv
    cases hdec : Cslib.CookLevin.decodeCNF x with
    | none => simp [Cslib.CookLevin.satVerifier_none hdec] at hv
    | some φ =>
      rw [Cslib.CookLevin.satVerifier_some hdec, Cslib.CookLevin.checkCNF_ret] at hv
      have hmem : x ∈ Cslib.CookLevin.SATLang :=
        ⟨φ, ((Cslib.CookLevin.decodeCNF_eq_some_iff x φ).mp hdec).symm,
          Cslib.Logic.LegacyPL.cnfSat_iff_exists_satisfies.mpr ⟨_, hv⟩⟩
      simp [Cslib.CookLevin.satDec, hmem]
  · intro hx
    obtain ⟨v, -, hv⟩ := Cslib.CookLevin.satVerifier_verifies x |>.mp hx
    exact ⟨v, hv⟩

/-- **NP-hardness under Levin reductions.** A language taken with a fixed witness relation
$R \subseteq \{0,1\}^* \times \{0,1\}^*$, that is, the language
$L(R) = \{x : \exists w,\ (x, w) \in R\}$ with the relation $R$, is NP-hard under Levin reductions
when SAT, with its canonical relation $R_{\mathrm{SAT}} = \{(\phi, v) : \phi[v] = 1\}$,
Levin-reduces to it: some triple $(f, g, h)$ of polynomial-time computable functions is a Levin
reduction from $R_{\mathrm{SAT}}$ to $R$.

Formulas and assignments are written as bitstrings as the verifier that puts SAT in NP reads them:
$(x, v) \in R_{\mathrm{SAT}}$ exactly when $x$ is the length-prefixed binary code of a CNF formula
$\phi$, with variable indices written in binary, and every clause of $\phi$ has a literal $(i, b)$,
with variable $i$ and polarity $b$, such that $v_\phi(i) = b$. Here $v_\phi(i)$ is the bit of $v$ at
the first position at which $i$ occurs in the list of the variables of the literals of $\phi$,
taken clause by clause and in order, and is false if $v$ has no bit at that position.

Source: Noam Mazor and Rafael Pass, "Gap MCSP is not (Levin) NP-complete in Obfustopia",
*39th Computational Complexity Conference (CCC 2024)*, LIPIcs, 2024,
https://doi.org/10.4230/LIPIcs.CCC.2024.36 (Section 2.4, after Remark 8, with Levin
reductions as in Definition 7). The source writes an assignment to a formula over $n$ variables as
$v \in \{0,1\}^n$, one bit per variable (Section 2.1), and fixes no bitstring code of formulas;
reading $v$ one bit per literal occurrence, as the verifier does, is the choice made here. -/
def LevinNPHard (R : SearchRel) : Prop :=
  LevinRed satRel R

/-- **NP-hardness under Levin reductions implies NP-hardness.** Let
$R \subseteq \{0,1\}^* \times \{0,1\}^*$ be a relation such that $L(R)$, taken with $R$, is NP-hard
under Levin reductions: SAT, with its canonical relation $R_{\mathrm{SAT}}$, Levin-reduces to $R$.
Here $L(R) = \{x : \exists w,\ (x, w) \in R\}$. Then $L(R)$ is NP-hard: every decision problem in
NP is polynomial-time many-one reducible to $L(R)$.

Source: Noam Mazor and Rafael Pass, "Gap MCSP is not (Levin) NP-complete in Obfustopia",
*39th Computational Complexity Conference (CCC 2024)*, LIPIcs, 2024,
https://doi.org/10.4230/LIPIcs.CCC.2024.36 (Remark 8), which shows that the instance map of a
Levin reduction is a Karp reduction; the step through the Cook–Levin theorem is derived here. -/
theorem LevinNPHard.npHard {R : SearchRel} (h : LevinNPHard R) : NPHard R.language :=
  NPHard.of_polyManyOneRed (fun A hA => CookLevin.Hardness.satDec_npHard A hA)
    (language_satRel ▸ LevinRed.polyManyOneRed h)

/-- **Promise problems given by relations.** A promise problem $(\mathcal Y, \mathcal N)$ on
bitstrings given by relations $R_Y \subseteq R_N \subseteq \{0,1\}^* \times \{0,1\}^*$, with
yes-instances $\mathcal Y = L(R_Y)$ and no-instances $\mathcal N = \{0,1\}^* \setminus L(R_N)$, so
that $L(R_N)$ is the set of instances that are not no-instances, where
$L(R) = \{x : \exists w,\ (x, w) \in R\}$: a pair of relations $(R_Y, R_N)$ with
$R_Y \subseteq R_N$.

Source: Noam Mazor and Rafael Pass, "Gap MCSP is not (Levin) NP-complete in Obfustopia",
*39th Computational Complexity Conference (CCC 2024)*, LIPIcs, 2024,
https://doi.org/10.4230/LIPIcs.CCC.2024.36 (Section 2.4, before Definition 9). -/
structure PromiseRelations where
  /-- The relation $R_Y$, whose language is the set of yes-instances. -/
  yesRel : SearchRel
  /-- The relation $R_N$, whose language is the set of instances that are not no-instances. -/
  nonNoRel : SearchRel
  /-- $R_Y \subseteq R_N$: every pair in $R_Y$ lies in $R_N$. -/
  yesRel_subset : ∀ x w : List Bool, yesRel x w = true → nonNoRel x w = true

namespace PromiseRelations

/-- **Yes-instances of a promise problem given by relations.** For relations $R_Y \subseteq R_N$,
the set of yes-instances is $\mathcal Y = L(R_Y) = \{x : \exists w,\ (x, w) \in R_Y\}$, as a
decision problem.

Source: Noam Mazor and Rafael Pass, "Gap MCSP is not (Levin) NP-complete in Obfustopia",
*39th Computational Complexity Conference (CCC 2024)*, LIPIcs, 2024,
https://doi.org/10.4230/LIPIcs.CCC.2024.36 (Section 2.4, before Definition 9). -/
noncomputable def yes (P : PromiseRelations) : DecisionProblem :=
  P.yesRel.language

/-- **Non-no instances of a promise problem given by relations.** For relations
$R_Y \subseteq R_N$ with no-instances $\mathcal N = \{0,1\}^* \setminus L(R_N)$, the set
$L(R_N) = \{x : \exists w,\ (x, w) \in R_N\} = \{0,1\}^* \setminus \mathcal N$ of instances that
are not no-instances, as a decision problem.

Source: Noam Mazor and Rafael Pass, "Gap MCSP is not (Levin) NP-complete in Obfustopia",
*39th Computational Complexity Conference (CCC 2024)*, LIPIcs, 2024,
https://doi.org/10.4230/LIPIcs.CCC.2024.36 (Section 2.4, before Definition 9). -/
noncomputable def nonNo (P : PromiseRelations) : DecisionProblem :=
  P.nonNoRel.language

end PromiseRelations

/-- **Levin reductions between promise problems.** Let $(R^1_Y, R^1_N)$ and $(R^2_Y, R^2_N)$ be
pairs of relations on bitstrings with $R^1_Y \subseteq R^1_N$ and $R^2_Y \subseteq R^2_N$. A triple
$(f, g, h)$ of functions $f : \{0,1\}^* \to \{0,1\}^*$ and
$g, h : \{0,1\}^* \times \{0,1\}^* \to \{0,1\}^*$ is a Levin reduction from $(R^1_Y, R^1_N)$ to
$(R^2_Y, R^2_N)$ when $f$, $g$ and $h$ are polynomial-time computable and
* for every $(x, w) \in R^1_Y$, $(f(x), g(x, w)) \in R^2_Y$, and
* for all bitstrings $x$ and $w$, if $(f(x), w) \in R^2_N$ then $(x, h(x, w)) \in R^1_N$.

Source: Noam Mazor and Rafael Pass, "Gap MCSP is not (Levin) NP-complete in Obfustopia",
*39th Computational Complexity Conference (CCC 2024)*, LIPIcs, 2024,
https://doi.org/10.4230/LIPIcs.CCC.2024.36 (Definition 9). -/
def IsPromiseLevinReduction (P₁ P₂ : PromiseRelations) (f : List Bool → List Bool)
    (g h : List Bool × List Bool → List Bool) : Prop :=
  IsPolyTime f ∧ IsPolyTime g ∧ IsPolyTime h ∧
    (∀ x w : List Bool, P₁.yesRel x w = true → P₂.yesRel (f x) (g (x, w)) = true) ∧
    (∀ x w : List Bool, P₂.nonNoRel (f x) w = true → P₁.nonNoRel x (h (x, w)) = true)

/-- **Randomized Levin reductions with $\epsilon$-error.** Let $(R^1_Y, R^1_N)$ and
$(R^2_Y, R^2_N)$ be pairs of relations on bitstrings with $R^1_Y \subseteq R^1_N$ and
$R^2_Y \subseteq R^2_N$, let $\epsilon$ be a real number, and let $\ell$ and $m$ be polynomials with
natural-number coefficients. Functions $f(x; r_1)$, $g(x, w; r_1)$ and $h(x, w'; r_1, r_2)$ of
bitstrings, where $f$ uses randomness $r_1 \in \{0,1\}^{\ell(|x|)}$, $g$ and $h$ see $r_1$, and $h$
uses extra randomness $r_2 \in \{0,1\}^{m(|x| + |w'|)}$, form a randomized Levin reduction with
$\epsilon$-error from $(R^1_Y, R^1_N)$ to $(R^2_Y, R^2_N)$ when $f$, $g$ and $h$ are polynomial-time
computable as functions of all their arguments and
* for every $(x, w) \in R^1_Y$, with probability at least $1 - \epsilon$ over a uniformly random
  $r_1 \in \{0,1\}^{\ell(|x|)}$, both $(f(x; r_1), g(x, w; r_1)) \in R^2_Y$ and, for every
  bitstring $w'$ with $(f(x; r_1), w') \in R^2_N$,
  $\Pr_{r_2}[(x, h(x, w'; r_1, r_2)) \in R^1_N] \ge 1 - \epsilon$ for a uniformly random
  $r_2 \in \{0,1\}^{m(|x| + |w'|)}$; and
* for every bitstring $x \notin L(R^1_N)$, $\Pr_{r_1}[f(x; r_1) \in L(R^2_N)] \le \epsilon$ for a
  uniformly random $r_1 \in \{0,1\}^{\ell(|x|)}$,

where $L(R) = \{x : \exists w,\ (x, w) \in R\}$. The probability of an event over a uniformly
random $r \in \{0,1\}^n$ is the number of such $r$ in the event divided by $2^n$. No condition is
placed on $\epsilon$.

Source: Noam Mazor and Rafael Pass, "Gap MCSP is not (Levin) NP-complete in Obfustopia",
*39th Computational Complexity Conference (CCC 2024)*, LIPIcs, 2024,
https://doi.org/10.4230/LIPIcs.CCC.2024.36 (Definition 10). The source does not fix the lengths of
$r_1$ and $r_2$. -/
def IsRandomizedLevinReduction (P₁ P₂ : PromiseRelations) (ε : ℝ) (ℓ m : Polynomial ℕ)
    (f : List Bool × List Bool → List Bool)
    (g : List Bool × List Bool × List Bool → List Bool)
    (h : List Bool × List Bool × List Bool × List Bool → List Bool) : Prop :=
  IsPolyTime f ∧ IsPolyTime g ∧ IsPolyTime h ∧
    (∀ x w : List Bool, P₁.yesRel x w = true →
      (1 - ε) * 2 ^ ℓ.eval x.length ≤
        (Set.ncard {r₁ : Fin (ℓ.eval x.length) → Bool |
          P₂.yesRel (f (x, List.ofFn r₁)) (g (x, w, List.ofFn r₁)) = true ∧
          ∀ w' : List Bool, P₂.nonNoRel (f (x, List.ofFn r₁)) w' = true →
            (1 - ε) * 2 ^ m.eval (x.length + w'.length) ≤
              (Set.ncard {r₂ : Fin (m.eval (x.length + w'.length)) → Bool |
                P₁.nonNoRel x (h (x, w', List.ofFn r₁, List.ofFn r₂)) = true} : ℝ)} : ℝ)) ∧
    (∀ x : List Bool, P₁.nonNo x = false →
      (Set.ncard {r₁ : Fin (ℓ.eval x.length) → Bool | P₂.nonNo (f (x, List.ofFn r₁)) = true} : ℝ) ≤
        ε * 2 ^ ℓ.eval x.length)

end Cslib.Complexity
