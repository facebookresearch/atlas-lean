/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Complexity.Classes
public import CSLibExt.Logics.FinitelyUndecidable
public import CSLibExt.Logics.FirstOrder.BoundedArithmetic

/-!
# Results on Buss's theories `S^i_2` and `T^i_2`

The facts recorded about Buss's theories (`CSLibExt.Logics.FirstOrder.BoundedArithmetic`): the
definability of NP, coNP and `Σ^p_i` (`i ≥ 1`) by `Σ^b_1`-, `Π^b_1`- and `Σ^b_i`-formulas in the
standard model; the equivalent axiomatizations of `S^i_2` (`i ≥ 1`) by polynomial or length
induction for `Σ^b_i` or `Π^b_i`; the chain `T^0_2 ⊆ S^1_2 ⊆ T^1_2 ⊆ S^2_2 ⊆ ⋯`; the
characterization of the finite axiomatizability of `S_2`; and Pudlák's form of the collapse
theorem of Krajíček, Pudlák and Takeuti, which Pudlák states as their result: for `i ≥ 1`,
`Σ^p_{i+2} = Π^p_{i+2}` if `T^i_2 = S^{i+1}_2`.

Theories are compared by their consequences, `Theory.consequences T`, the sentences true in every
model of `T`: an inclusion `T ⊆ U` of theories is `T.consequences ⊆ U.consequences`, and two
axiomatizations of one theory have equal consequences. A set `A ⊆ ℕ` is in a complexity class
when some decision problem of the class accepts the binary encoding (`bitEncode`) of each
`n ∈ ℕ` exactly when `n ∈ A`.
-/

@[expose] public section

namespace Cslib.Logic.FOL.BoundedArithmetic

open FirstOrder FirstOrder.Language
open MetaMathlibExt.ComplexityTheory (NP coNP)
open MetaMathlibExt.BitstringEncoding (bitEncode)
open Cslib.Complexity.Classes (SigmaK PiK PH)

/-- **$\Sigma^b_1$-formulas define exactly the NP subsets of $\mathbb N$.** A set
$A\subseteq\mathbb N$ is defined in the standard model $\mathbb N$ by a $\Sigma^b_1$-formula
$\varphi(x)$ of $L$ (for every $n$, $\mathbb N\models\varphi(n)$ if and only if $n\in A$) if and
only if $A$ is in NP: some decision problem in NP accepts the binary encoding of each
$n\in\mathbb N$ exactly when $n\in A$.

Source: Olaf Beyersdorff, *On the correspondence between arithmetic theories and propositional
proof systems – a survey*, *Mathematical Logic Quarterly* 55(2):116–137, 2009,
doi:10.1002/malq.200710069 (Section 5: Theorem 5.1; numbering of the author's pre-review version
deposited at White Rose Research Online, <https://eprints.whiterose.ac.uk/id/eprint/74440/>);
Pavel Pudlák, *Incompleteness in the finite domain*, *Bulletin of Symbolic Logic*
23(4):405–441, 2017, doi:10.1017/bsl.2017.32, arXiv:1601.01487v2 (Section 2.3: the classes
$\Sigma^b_n$, $\Pi^b_n$). -/
public theorem_wanted isSigmaB_one_definable_iff_mem_NP (A : Set ℕ) :
    (∃ φ : BussLanguage.Formula (Fin 1),
        IsSigmaB 1 φ ∧ ∀ n : ℕ, φ.Realize (fun _ => n) ↔ n ∈ A) ↔
      ∃ L ∈ NP, ∀ n : ℕ, L (bitEncode n) = true ↔ n ∈ A

/-- **$\Pi^b_1$-formulas define exactly the coNP subsets of $\mathbb N$.** A set
$A\subseteq\mathbb N$ is defined in the standard model $\mathbb N$ by a $\Pi^b_1$-formula
$\varphi(x)$ of $L$ (for every $n$, $\mathbb N\models\varphi(n)$ if and only if $n\in A$) if and
only if $A$ is in coNP: some decision problem in coNP accepts the binary encoding of each
$n\in\mathbb N$ exactly when $n\in A$.

Source: Olaf Beyersdorff, *On the correspondence between arithmetic theories and propositional
proof systems – a survey*, *Mathematical Logic Quarterly* 55(2):116–137, 2009,
doi:10.1002/malq.200710069 (Section 5: Theorem 5.1; numbering of the author's pre-review version
deposited at White Rose Research Online, <https://eprints.whiterose.ac.uk/id/eprint/74440/>);
Pavel Pudlák, *Incompleteness in the finite domain*, *Bulletin of Symbolic Logic*
23(4):405–441, 2017, doi:10.1017/bsl.2017.32, arXiv:1601.01487v2 (Section 2.3: the classes
$\Sigma^b_n$, $\Pi^b_n$). -/
public theorem_wanted isPiB_one_definable_iff_mem_coNP (A : Set ℕ) :
    (∃ φ : BussLanguage.Formula (Fin 1),
        IsPiB 1 φ ∧ ∀ n : ℕ, φ.Realize (fun _ => n) ↔ n ∈ A) ↔
      ∃ L ∈ coNP, ∀ n : ℕ, L (bitEncode n) = true ↔ n ∈ A

/-- **$\Sigma^b_i$-formulas define exactly the $\Sigma^p_i$ subsets of $\mathbb N$.** For
$i\ge 1$, a set $A\subseteq\mathbb N$ is defined in the standard model $\mathbb N$ by a
$\Sigma^b_i$-formula $\varphi(x)$ of $L$ (for every $n$, $\mathbb N\models\varphi(n)$ if and only
if $n\in A$) if and only if $A$ is in $\Sigma^p_i$: some decision problem in $\Sigma^p_i$
accepts the binary encoding of each $n\in\mathbb N$ exactly when $n\in A$.

Source: Pavel Pudlák, *Incompleteness in the finite domain*, *Bulletin of Symbolic Logic*
23(4):405–441, 2017, doi:10.1017/bsl.2017.32, arXiv:1601.01487v2 (Section 2.3: the classes
$\Sigma^b_n$, $\Pi^b_n$); Samuel R. Buss, *Bounded arithmetic and propositional proof
complexity*, in *Logic of Computation* (H. Schwichtenberg, ed.), Springer, 1997, author's copy
<https://mathweb.ucsd.edu/~sbuss/ResearchWeb/marktoberdorf95/paper.pdf> (Section 2.1,
Theorem 2). -/
public theorem_wanted isSigmaB_definable_iff_mem_sigmaK (i : ℕ) (hi : 1 ≤ i) (A : Set ℕ) :
    (∃ φ : BussLanguage.Formula (Fin 1),
        IsSigmaB i φ ∧ ∀ n : ℕ, φ.Realize (fun _ => n) ↔ n ∈ A) ↔
      ∃ L ∈ SigmaK i, ∀ n : ℕ, L (bitEncode n) = true ↔ n ∈ A

/-- **Axiomatizations of $S^1_2$.** $S^1_2$ has the same consequences as each of BASIC with LIND
for $\Sigma^b_1$-formulas, BASIC with LIND for $\Pi^b_1$-formulas, and BASIC with PIND for
$\Pi^b_1$-formulas. The consequences of a theory are the sentences true in all its models.

Source: Olaf Beyersdorff, *On the correspondence between arithmetic theories and propositional
proof systems – a survey*, *Mathematical Logic Quarterly* 55(2):116–137, 2009,
doi:10.1002/malq.200710069 (Section 5: the axiomatizations of $S^1_2$ and $S^i_2$; numbering of
the author's pre-review version deposited at White Rose Research Online,
<https://eprints.whiterose.ac.uk/id/eprint/74440/>). -/
public theorem_wanted S2i_one_consequences_eq :
    (S2i 1).consequences = (BASIC ∪ LIND (IsSigmaB 1)).consequences ∧
      (S2i 1).consequences = (BASIC ∪ LIND (IsPiB 1)).consequences ∧
      (S2i 1).consequences = (BASIC ∪ PIND (IsPiB 1)).consequences

/-- **$S^i_2$ is axiomatized by $\Sigma^b_i$-LIND.** For $i\ge 1$, $S^i_2$ has the same
consequences as BASIC with LIND for $\Sigma^b_i$-formulas: the same sentences are true in all
models of each.

Source: Olaf Beyersdorff, *On the correspondence between arithmetic theories and propositional
proof systems – a survey*, *Mathematical Logic Quarterly* 55(2):116–137, 2009,
doi:10.1002/malq.200710069 (Section 5: the axiomatizations of $S^1_2$ and $S^i_2$; numbering of
the author's pre-review version deposited at White Rose Research Online,
<https://eprints.whiterose.ac.uk/id/eprint/74440/>). -/
public theorem_wanted S2i_consequences_eq_LIND (i : ℕ) (hi : 1 ≤ i) :
    (S2i i).consequences = (BASIC ∪ LIND (IsSigmaB i)).consequences

/-- **Equivalence of polynomial and length induction over BASIC.** For every integer $i\ge 1$,
$S^i_2$ (BASIC with polynomial induction for $\Sigma^b_i$) has the same consequences as each of
BASIC with polynomial induction for $\Pi^b_i$, BASIC with length induction for $\Sigma^b_i$,
and BASIC with length induction for $\Pi^b_i$. Each scheme allows any finite number of parameters,
including none. Consequences are the sentences true in every model of the theory.

Source: [Samuel R. Buss, *Bounded Arithmetic* (Chapter 2,
Theorems 2.4 and 2.5)][buss1986bounded] (not read; unverified). -/
public theorem_wanted S2i_consequences_eq_PIND_and_LIND (i : ℕ) :
    1 ≤ i →
      (S2i i).consequences = (BASIC ∪ PIND (IsPiB i)).consequences ∧
      (S2i i).consequences = (BASIC ∪ LIND (IsSigmaB i)).consequences ∧
      (S2i i).consequences = (BASIC ∪ LIND (IsPiB i)).consequences

/-- **The chain $T^0_2\subseteq S^1_2\subseteq T^1_2\subseteq S^2_2\subseteq\cdots$.** For every
$i\ge 0$, every consequence of $T^i_2$ is a consequence of $S^{i+1}_2$, and every consequence of
$S^{i+1}_2$ is a consequence of $T^{i+1}_2$; the consequences of a theory are the sentences true
in all its models.

Source: Samuel R. Buss, *Bounded arithmetic and propositional proof complexity*, in *Logic of
Computation* (H. Schwichtenberg, ed.), Springer, 1997, author's copy
<https://mathweb.ucsd.edu/~sbuss/ResearchWeb/marktoberdorf95/paper.pdf> (Theorem 3:
$T^i_2\vdash S^i_2$ and $S^i_2\vdash T^{i-1}_2$ for $i\ge 1$); Pavel Pudlák, *Some relations
between subsystems of arithmetic and complexity of computations*, in *Logic from Computer
Science* (Y. N. Moschovakis, ed.), MSRI Publications 21, Springer, 1992, pp. 499–519,
doi:10.1007/978-1-4612-2822-6_19 (Section 2: the chain of inclusions, under a convention that
enlarges $\Sigma^b_0$ and changes only $T^0_2$). -/
public theorem_wanted T2i_subset_S2i_succ_subset_T2i_succ (i : ℕ) :
    (T2i i).consequences ⊆ (S2i (i + 1)).consequences ∧
      (S2i (i + 1)).consequences ⊆ (T2i (i + 1)).consequences

/-- **Finite axiomatizability of $S_2$.** $S_2$ is finitely axiomatizable (some finite set of
sentences has the same consequences) if and only if the polynomial hierarchy collapses and the
collapse is provable in $S_2$: there is $k$ with $\mathrm{PH}=\Sigma^p_k$ such that, for every
$j$ and $n$, every $\Sigma^b_j$-formula $\varphi$ with free variables among $n$ variables is
equivalent in $S_2$ to some $\Sigma^b_k$-formula $\psi$ with free variables among the same $n$
variables ($\varphi\leftrightarrow\psi$ holds in every model of $S_2$ under every assignment).
The last clause is the sense given here to the collapse being provable in $S_2$.

Source: Olaf Beyersdorff, *On the correspondence between arithmetic theories and propositional
proof systems – a survey*, *Mathematical Logic Quarterly* 55(2):116–137, 2009,
doi:10.1002/malq.200710069 (Section 1: finite axiomatizability of $S_2$, shown by Buss and by
Zambella; numbering of the author's pre-review version deposited at White Rose Research Online,
<https://eprints.whiterose.ac.uk/id/eprint/74440/>); Samuel R. Buss, *Relating the bounded
arithmetic and polynomial time hierarchies*, *Annals of Pure and Applied Logic* 75(1–2):67–77,
1995, doi:10.1016/0168-0072(94)00057-A, author's copy
<https://mathweb.ucsd.edu/~sbuss/ResearchWeb/collapseBAPH/paper.pdf> (Abstract: $S_2$ is finitely
axiomatized if and only if the polynomial hierarchy provably collapses; Theorem 7: if
$T^i_2=S^{i+1}_2$, every bounded formula is $T^i_2$-provably equivalent to a Boolean combination
of $\Sigma^b_{i+2}$-formulas, which it calls a provable collapse of the polynomial hierarchy;
the sense of a provable collapse in the statement above is derived here, after Theorem 7). -/
public theorem_wanted S2_isFinitelyAxiomatizable_iff :
    S2.IsFinitelyAxiomatizable ↔
      ∃ k : ℕ, PH = SigmaK k ∧
        ∀ (j n : ℕ) (φ : BussLanguage.Formula (Fin n)), IsSigmaB j φ →
          ∃ ψ : BussLanguage.Formula (Fin n), IsSigmaB k ψ ∧ φ ⇔[S2] ψ

/-- **Pudlák's form of the collapse theorem of Krajíček, Pudlák and Takeuti.** Pudlák states, as
a result of Krajíček, Pudlák and Takeuti, that for $i\ge 1$, if $T^i_2$ and $S^{i+1}_2$ have the
same consequences (the same sentences are true in all models of each), then the classes
$\Sigma^p_{i+2}$ and $\Pi^p_{i+2}$ of the polynomial hierarchy are equal.

Source: Pavel Pudlák, *Some relations between subsystems of arithmetic and complexity of
computations*, in *Logic from Computer Science* (Y. N. Moschovakis, ed.), MSRI Publications 21,
Springer, 1992, pp. 499–519, doi:10.1007/978-1-4612-2822-6_19 (Abstract, p. 499: Krajíček,
Pudlák and Takeuti show that $T^i_2=S^{i+1}_2$ implies $\Sigma^p_{i+2}=\Pi^p_{i+2}$; Section 1,
p. 500, displays the hypothesis misprinted as $T^i_2=S^i_2$); Samuel R. Buss, *Relating the
bounded arithmetic and polynomial time hierarchies*, *Annals of Pure and Applied Logic*
75(1–2):67–77, 1995, doi:10.1016/0168-0072(94)00057-A, author's copy
<https://mathweb.ucsd.edu/~sbuss/ResearchWeb/collapseBAPH/paper.pdf> (Section 1: the result of
Krajíček, Pudlák and Takeuti, for every $i\ge 1$); Samuel R. Buss, *Bounded arithmetic and
propositional proof complexity*, in *Logic of Computation* (H. Schwichtenberg, ed.), Springer,
1997, author's copy <https://mathweb.ucsd.edu/~sbuss/ResearchWeb/marktoberdorf95/paper.pdf>
(Section 4.4, Theorem 23 (Krajíček, Pudlák and Takeuti; Buss; Zambella): if $T^i_2=S^{i+1}_2$
the polynomial hierarchy collapses). -/
public theorem_wanted sigmaK_eq_piK_of_T2i_consequences_eq (i : ℕ) (hi : 1 ≤ i)
    (h : (T2i i).consequences = (S2i (i + 1)).consequences) :
    SigmaK (i + 2) = PiK (i + 2)

end Cslib.Logic.FOL.BoundedArithmetic
