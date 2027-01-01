# Model checking one-counter automata against freeze LTL is Σ¹₁-complete

Checking whether some run of a nondeterministic one-counter automaton satisfies a sentence of LTL with registers is Σ¹₁-complete over infinite runs and Σ⁰₁-complete over finite runs, already for one register, the operators next and eventually, and no propositions.

**Setting.** A *one-counter automaton* $\mathcal A=(Q,q_I,\delta,F)$ has finitely many states $Q$, an initial state $q_I$, accepting states $F\subseteq Q$ and transitions $\delta\subseteq Q\times\{\mathtt{inc},\mathtt{dec},\mathtt{ifzero}\}\times Q$ acting on a counter in $\mathbb N$: $\mathtt{inc}$ adds $1$, $\mathtt{dec}$ subtracts $1$ when the result stays in $\mathbb N$, and $\mathtt{ifzero}$ requires the counter to be $0$. Runs start in $(q_I,0)$; a finite run is accepting if it ends in $F$, an infinite one if it visits $F$ infinitely often. A run is read as a data word whose letters are states and whose data values are the counter values. *LTL with registers* (freeze LTL) extends [LTL](../linear-temporal-logic/formula.md), with atoms that are states, by registers $r$: the *freeze* formula ${\downarrow_r}\varphi$ stores the current counter value in $r$ and evaluates $\varphi$, and the atom ${\uparrow_r}$ holds when the current counter value equals the value stored in $r$. The *existential model checking problem* asks, given $\mathcal A$ and a sentence $\varphi$, whether some accepting run $\rho$ satisfies $\rho,0\models\varphi$; the *pure* version allows no atoms other than ${\uparrow_r}$.

**Theorem (Demri, Lazić and Sangnier).**

1. For nondeterministic one-counter automata and sentences of LTL with registers that use only the next and eventually operators, model checking over infinite accepting runs is $\Sigma^1_1$-complete, and over finite accepting runs $\Sigma^0_1$-complete, already with one register (Theorems 18 and 17), and so are the pure versions with one register (Theorem 19).
2. For weakly deterministic one-counter automata, in which no two transitions from a state carry the same instruction, model checking pure one-register LTL with registers, with all its temporal operators, is $\Sigma^1_1$-complete over infinite runs and $\Sigma^0_1$-complete over finite runs (Theorem 21; its proof translates the next operator into an until).

Model checking first-order logic with data equality over runs of one-counter automata is $\Sigma^1_1$-complete over infinite runs and $\Sigma^0_1$-complete over finite runs, already for two variables without the successor predicate, and for four variables without state predicates (Corollary 20).

By contrast, over deterministic one-counter automata, model checking these logics is PSPACE-complete (Theorems 14 and 15, Corollary 16), and finitary satisfiability of one-register freeze LTL is decidable (Theorem 1, due to Demri and Lazić).

## Depends on

- [Formulas of linear temporal logic](../linear-temporal-logic/formula.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Recognizability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-recognizable.md)
- [The arithmetical class $\Sigma_n$](../../../TheoryOfComputation/degrees-and-hierarchies/arithmetical-hierarchy/is-sigma.md)
- [One-counter automata](one-counter-automaton.md)
- [Deterministic one-counter automata](deterministic-one-counter-automaton.md)
- [LTL with registers](ltl-with-registers.md)
- [Model checking one-counter automata against LTL with registers](model-checking-one-counter-automata-against-ltl-with-registers.md)
- [The analytical class Σ¹₁ and Σ¹₁-hardness under many-one reductions](../../../TheoryOfComputation/degrees-and-hierarchies/analytical-class-sigma-1-1.md)
- [Polynomial space for decision problems](../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/pspace.md)
- [Polynomial-time many-one reducibility](../../../TheoryOfComputation/complexity-classes/machine-models-and-simulation-overheads/polynomial-time-on-single-tape-machines/polytime-many-one.md)

## Proof depends on

- [Two-counter machines are universal](../../../TheoryOfComputation/equivalence-of-models/counter-machines/two-counter-machines-are-universal.md)
- [Recurring computations of two-counter machines are Σ¹₁-hard](../../../TheoryOfComputation/equivalence-of-models/counter-machines/recurring-computations-of-two-counter-machines.md)
- [Purification for LTL with registers](purification-for-ltl-with-registers.md)

## Expansion

- Define, for a finite alphabet $\Sigma$, the formulas of first-order logic with data equality $\mathrm{FO}^\Sigma(\sim,<,+1)$ by $\varphi ::= a(x) \mid x \sim y \mid x < y \mid x = y+1 \mid \neg\varphi \mid \varphi \wedge \varphi \mid \exists x\, \varphi$ with $a \in \Sigma$, interpreted on a data word $\sigma$ under a finite partial map $u$ from a countably infinite variable set to positions of $\sigma$; an atom is false unless all its arguments are assigned, and existential binding updates just the bound variable to a chosen position. For assigned arguments, $a(x)$ holds when $\sigma(u(x)) = a$, $x \sim y$ when $u(x) \sim_\sigma u(y)$, $x < y$ and $x = y + 1$ compare the positions $u(x)$ and $u(y)$; $\exists x$ ranges over the positions of $\sigma$ (Demri, Lazić and Sangnier, 2010, arXiv:0810.5517v2, §2.3).
- Define the finitary [resp. infinitary] model-checking problem of one-counter automata against first-order logic with data equality: given a one-counter automaton $\mathcal A$ with set of states $Q$ and a sentence $\varphi$ of $\mathrm{FO}^Q(\sim,<,+1)$, is there a finite [resp. infinite] accepting run $\rho$ of $\mathcal A$, read as a data word, with $\rho \models \varphi$ (Demri, Lazić and Sangnier, 2010, arXiv:0810.5517v2, §2.3).
- Define the restrictions of these model-checking problems to sentences with at most $n$ variables, and their pure versions, whose sentences have no atomic formulas $a(x)$ (Demri, Lazić and Sangnier, 2010, arXiv:0810.5517v2, §2.3).
- Define a one-counter automaton $(Q,q_I,\delta,F)$ to be weakly deterministic when for every state $q$ and transitions $(q,l,q'), (q,l',q'') \in \delta$, $l = l'$ implies $q' = q''$ (Demri, Lazić and Sangnier, 2010, arXiv:0810.5517v2, §4, before Theorem 21).
- Define PSPACE-completeness: a problem is PSPACE-complete when it lies in [PSPACE](../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/pspace.md) and every problem in PSPACE has a [polynomial-time many-one reduction](../../../TheoryOfComputation/complexity-classes/machine-models-and-simulation-overheads/polynomial-time-on-single-tape-machines/polytime-many-one.md) to it (used without proof in Demri, Lazić and Sangnier, 2010, arXiv:0810.5517v2, Theorem 14).
- Define the finitary satisfiability problem for LTL with registers: given a finite alphabet $\Sigma$ and a sentence $\varphi$ of LTL with registers over $\Sigma$, is there a finite data word $\sigma$ with $\sigma, 0 \models \varphi$ (Demri, Lazić and Sangnier, 2010, arXiv:0810.5517v2, §2.2).
- Prove that finitary satisfiability of sentences of LTL with registers restricted to one register is decidable (used without proof in Demri, Lazić and Sangnier, 2010, arXiv:0810.5517v2, Theorem 1, citing Demri and Lazić, Theorem 5.2).

## Sources

- S. Demri, R. Lazić and A. Sangnier, "Model checking memoryful linear-time logics over one-counter automata", *Theoretical Computer Science* 411(22–24), pp. 2298–2316, 2010, doi:[10.1016/j.tcs.2010.02.021](https://doi.org/10.1016/j.tcs.2010.02.021); read in arXiv:0810.5517v2 ([arXiv](https://arxiv.org/abs/0810.5517v2)), whose numbering is used: the definitions of one-counter automata, LTL with registers and the model checking problems, Theorem 1, Lemma 5 (purification), Theorems 14 and 15 and Corollary 16 (deterministic automata), Theorems 17–19, Corollary 20 and Theorem 21.
- S. Demri and R. Lazić, "LTL with the freeze quantifier and register automata", *ACM Transactions on Computational Logic* 10(3), 2009, Theorem 5.2.
- arXiv:0810.5517v2 (2010), read; published as S. Demri, R. Lazić and A. Sangnier, *Theoretical Computer Science* 411(22–24), pp. 2298–2316, 2010.
