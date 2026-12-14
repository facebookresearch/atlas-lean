# Existential model checking of one-counter automata against co-flat freeze LTL is undecidable

Whether some run of a one-counter automaton satisfies a co-flat freeze LTL sentence is undecidable.

**One-counter automata.** A one-counter automaton (OCA) has a finite set of states with an initial state, a labeling of states by finite sets of atomic propositions, and transitions that change a counter ranging over $\mathbb N$ by $+1$, $0$ or $-1$ or test it for zero, starting from counter value $0$; the model-checking problem below uses infinite runs, which are sequences of configurations, starting from the initial state with counter $0$, in which each configuration follows from the previous one by an enabled transition and the counter never becomes negative. A run induces the data word $(P_0,v_0)(P_1,v_1)\cdots$ of state labels $P_i$ and counter values $v_i$.

**Freeze LTL.** Formulas of freeze LTL are

$$
\phi::=p\mid{\bowtie}\,r\mid\neg\phi\mid\phi\vee\phi\mid\phi\wedge\phi\mid\mathsf X\phi\mid\phi\,\mathsf U\,\phi\mid\phi\,\mathsf R\,\phi\mid{\downarrow_r}\phi,
$$

with $p$ an atomic proposition, $r$ a register and ${\bowtie}\in\{<,=,>\}$. The *freeze quantifier* ${\downarrow_r}\phi$ stores the current counter value in register $r$, and the register test ${\bowtie}\,r$ compares the current counter value with the content of $r$. A sentence binds every test of $r$ inside the scope of a freeze for $r$, and is evaluated at position zero of the run’s data word. A formula is *flat* if for every occurrence of $\phi_1\,\mathsf U\,\phi_2$ (respectively $\phi_2\,\mathsf R\,\phi_1$) under an even number of negations no freeze quantifier occurs in $\phi_1$, and under an odd number of negations none occurs in $\phi_2$; a formula is *co-flat* if its negation is flat. For an OCA $\mathcal M$ and a sentence $\phi$, *universal model checking* asks whether every infinite initialized run of $\mathcal M$ satisfies $\phi$, and *existential model checking* whether some run does.

**Theorem (Bollig, Quaas and Sangnier).** Existential model checking of OCA against co-flat freeze LTL sentences is undecidable: no algorithm decides, given an OCA $\mathcal M$ and a co-flat sentence $\phi$, whether some infinite initialized run of $\mathcal M$ satisfies $\phi$.

## Depends on

- [Formulas of linear temporal logic](../linear-temporal-logic/formula.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Model checking one-counter automata against freeze LTL is Σ¹₁-complete](freeze-ltl-model-checking-over-one-counter.md)

## Proof sketch

Bollig, Quaas and Sangnier observe that the formulas in the reduction of Demri, Lazić and Sangnier’s Theorem 17 are co-flat. That earlier theorem is about finite accepting runs, whereas the present problem uses infinite initialized runs without an acceptance condition. To pass between them, add a fresh end-marked sink with a counter-preserving self-loop, and allow a counter-preserving step into it precisely from each original accepting state. Require eventual arrival at the sink.

Relativize the finite-run formula to the part before the first end marker. In the earlier reduction only $\mathsf X$ and $\mathsf F$ are primitive temporal operators (expand $\mathsf G$ by duality). Replace $\mathsf X\psi$ by $\mathsf X(\neg\mathit{end}\land\psi')$ and $\mathsf F\psi$ by $\neg\mathit{end}\,\mathsf U\,(\neg\mathit{end}\land\psi')$, where $\psi'$ is the translated operand. At every pre-end position these guards give the finite-run semantics, including failure of next at the final original position. The extra guards contain no freeze, and do not change its polarity or the side of an until where it occurs, so co-flatness is preserved. A finite accepting witness and an infinite witness reaching the sink then correspond.

## Sources

- B. Bollig, K. Quaas and A. Sangnier, "The complexity of flat freeze LTL", *Logical Methods in Computer Science* 15(3), paper 33, 2019, doi:[10.23638/LMCS-15(3:33)2019](https://doi.org/10.23638/LMCS-15(3:33)2019); read in arXiv:1609.06124v8 ([arXiv](https://arxiv.org/abs/1609.06124v8)): Definitions 2.1, 2.2 and 2.3 (one-counter automata, freeze LTL and its flat fragment), the definition of co-flat formulas in Section 5, and Theorem 5.1 with its proof.
- S. Demri, R. Lazić and A. Sangnier, “Model checking memoryful linear-time logics over one-counter automata”, *Theoretical Computer Science* 411 (2010), pp. 2298–2316, <https://doi.org/10.1016/j.tcs.2010.02.021>; Theorem 17 in [arXiv:0810.5517v2](https://arxiv.org/abs/0810.5517v2) is the finite-run reduction. The end-marker transfer is made explicit above.
