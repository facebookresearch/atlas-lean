# Language preservation for parametric event-recording automata is undecidable

No algorithm decides, given a parametric event-recording automaton and a reference parameter valuation, whether some other valuation yields the same untimed language, although event-recording automata are better behaved than timed automata without parameters.

**Theorem.** A *parametric event-recording automaton* (PERA) is a tuple $\mathcal A = (\Sigma, L, l_0, P, I, E)$ with a finite set $\Sigma$ of actions, a finite set $L$ of locations, an initial location $l_0$, a finite set $P$ of parameters, an invariant $I(l)$ for each location, and a finite set of edges $(l, g, a, l')$ with $a \in \Sigma$; guards and invariants are conjunctions of inequalities $x \bowtie \eta$ with $\bowtie \in \{<, \le, \ge, >\}$ and $\eta$ a parameter or an integer constant. There is one clock $x_a$ for each action $a$, and every transition labeled $a$ resets $x_a$. For a valuation $v : P \to \mathbb Q_{\ge 0}$, $v(\mathcal A)$ is the event-recording automaton obtained by replacing each parameter $p$ by $v(p)$, with the usual timed-transition semantics from $l_0$ with all clocks $0$. A run is *maximal* if it is infinite or cannot be extended by a discrete transition, and the untimed language $UL(v(\mathcal A))$ is the set of action sequences of maximal runs. The *language preservation problem* asks, given a PERA $\mathcal A$ and a reference valuation $v_0 : P \to \mathbb Q_{\ge 0}$ whose values are given as fractions of integers, whether there is a valuation $v : P \to \mathbb Q_{\ge 0}$, $v \neq v_0$, with $UL(v(\mathcal A)) = UL(v_0(\mathcal A))$. This problem is undecidable.

## Remarks

The source's claims beyond the statement above.

- Section 1: “In [AM15], we showed that the following language preservation problem is undecidable for PTAs: “given a PTA and a reference parameter valuation, does there exist another valuation with the same untimed language?”.”
- Section 3: “Our encoding requires a single parameter $p$ and four actions $a_t$, $a_1$, $a_2$, and $a_z$ […]”.
- Section 4.2: “We can wonder whether the undecidability comes from our definition of the language (consistent with [AM15]). We briefly discuss other cases to show that it does not.”

## Depends on

- [Timed automata over finite timed words](../decision-problems-for-timed-languages/timed-automata-over-finite-timed-words.md)
- [Parametric timed automata](parametric-timed-automata.md)
- [Decidability by multi-stack machines](../../../models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Two-counter machines are universal](../../../models-of-computation-and-computability/ram-and-alternative-models/counter-machines/two-counter-machines-are-universal.md)
- [Halting is undecidable](../../../models-of-computation-and-computability/computability-theory/halting-problem-and-rice-s-theorem/not-tm2-decidable-halts.md)

## Sources

- É. André and S.-W. Lin, "The language preservation problem is undecidable for parametric event-recording automata", *Information Processing Letters* 136:17–20, 2018, doi:[10.1016/j.ipl.2018.03.013](https://doi.org/10.1016/j.ipl.2018.03.013); read as arXiv:1812.08948v1, whose numbering is used here: Definitions 1 and 2 and the definition of $UL$ (Section 2), the encoding of Section 3, Theorem 1 with its proof, and Section 4.2.
