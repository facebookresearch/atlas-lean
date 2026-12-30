# Distributed synthesis for CTL and LTL specifications is undecidable for architecture A₀

**Theorem (Finkbeiner and Schewe).** For the two-process [distributed architecture](distributed-architectures-and-synthesis.md) $A_0$ (with environment $p_1$, no white-box processes, and two black-box processes $p_2$ and $p_3$ reading disjoint input variables $a$ and $b$ from $p_1$ and writing hidden output variables $c$ and $d$, respectively) and the designated root direction $\upsilon_0 = \emptyset$ (no start command at time $0$), both finite-state realizability and unrestricted realizability of $(A_0, \varphi, \emptyset)$ are undecidable for [CTL](../../computation-tree-logic/formula.md) specifications $\varphi$ over $\{a, b, c, d\}$ and for [LTL](../../linear-temporal-logic/formula.md) specifications $\varphi$ over $\{a, b, c, d\}$ (Finkbeiner and Schewe, Section 5, Lemma 5.1).

In the source's proof, for every deterministic Turing machine $M$ the constructed specification $\varphi_M$ (expressible in both CTL and LTL) is finite-state realizable if and only if it is unrestrictedly realizable if and only if $M$ halts on the empty input tape.

## Depends on

- [Distributed architectures and uniform distributed synthesis](distributed-architectures-and-synthesis.md)
- [Formulas of linear temporal logic](../../linear-temporal-logic/formula.md)
- [CTL formulas](../../computation-tree-logic/formula.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Halting of Turing machines with a left-end marker from the empty tape is undecidable](../../interval-temporal-logics/halting-from-the-empty-tape-is-undecidable.md)
- [Halting signals in the first column](halting-signals-in-the-first-column.md)
- [Selecting tile columns by the first inputs](selecting-tile-columns-by-first-inputs.md)
- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Expansion

The column reduction uses the left-end marker model. A halting computation gives a tiling constant beyond fixed bounds in each direction, hence finite-state strategies. Even unrestricted strategies would give a target hit and thus a halt. This proves undecidability without identifying the column formulas with the formulas of Lemma 5.1.

Check the original construction below against Lemma 5.1, in particular the start convention and the encoding on one bit per output. Its account of the specific formulas $\psi_M$ and $\varphi_M$ is separate from the column reduction.

In Finkbeiner and Schewe (Section 5, proof of Lemma 5.1), for a deterministic Turing machine $M$ one constructs a specification $\psi_M = \psi_{p_2} \wedge \psi_{p_3}$ expressible in both CTL and LTL: after the environment sends start commands on $a$ and $b$, each of $p_2$ and $p_3$ outputs the first two configurations of $M$ on the empty tape followed by a sequence of legal configurations, and whenever $p_2$ and $p_3$ concurrently output configurations $C$ and $C'$ standing in the successor relation $C \vdash C'$, their next configurations must stand in the successor relation as well. An induction on the configuration index shows that $\psi_M$ has only the canonical (not necessarily finite-state) implementation in which both processes output the run of $M$. Conjoining the requirement that $p_2$ and $p_3$ always eventually output the terminal state $\bot$ yields $\varphi_M$, which is finite-state realizable, and equivalently unrestrictedly realizable, if and only if $M$ halts on the empty input tape.

A complete expansion adds pages for:

- Constructing the CTL and LTL formulas $\psi_M$ and $\varphi_M$ from a deterministic Turing machine $M$ (encoding the tape symbols, states and terminal symbol $\bot$ of $M$ on the variables $c$ and $d$).
- Showing by induction that $\psi_M$ admits only the canonical implementation outputting the computation of $M$.
- Concluding that $\varphi_M$ is finite-state realizable (and equivalently unrestrictedly realizable) if and only if $M$ halts on the empty input tape, giving a computable many-one reduction from blank-tape halting.
- A computable map sending each input word $w$ to a deterministic Turing machine, in the source's machine model, that halts on the empty tape exactly when the fixed machine of [The halting problem for single-tape machines is undecidable](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-for-single-tape-turing-machines/exists-not-tm2-decidable-tm0-halts-on.md) halts on $w$ (it first writes $w$, then runs that machine), so that this machine's halting set many-one reduces to blank-tape halting, which is therefore undecidable.

Lemma 5.1 gives the reduction from blank-tape halting to realizability on $A_0$, which implies undecidability. Obtaining a $\Sigma^0_1$-hardness lower bound for $A_0$ additionally requires the completeness bridge from every $\Sigma^0_1$ set to blank-tape halting, via [Σ₁ is the class of recursively enumerable predicates](../../../../TheoryOfComputation/degrees-and-hierarchies/arithmetical-hierarchy/sigma-one-eq-re.md), [Every recognizable predicate many-one reduces to the halting set](../../../../TheoryOfComputation/degrees-and-hierarchies/completeness-of-the-halting-set/many-one-reducible-halting-set.md), and a computable many-one reduction from the halting set on input $0$ to blank-tape halting of a deterministic Turing machine.

## Remarks

The source's claims beyond the statement above. Finkbeiner and Schewe fix some designated root direction (Section 2) and do not discuss its choice in Lemma 5.1. Finkbeiner and Schewe recall that Pnueli and Rosner (FOCS 1990, pp. 746–757) (not read; unverified) proved undecidability of distributed LTL synthesis for $A_0$ by reducing the halting problem (Section 1 and Section 5, paragraph before Lemma 5.1). Finkbeiner and Schewe extend Lemma 5.1 to $A_0$ augmented with communication between $p_2$ and $p_3$ (Section 5, Lemma 5.2) and to every architecture containing an information fork (Section 5, Theorem 5.3), and prove that every architecture without an information fork is decidable via an automata-based synthesis algorithm (Section 4, Theorem 4.12; Section 5, Corollary 5.4).

## Sources

- B. Finkbeiner and S. Schewe, "Uniform Distributed Synthesis", in *Proceedings of the 20th Annual IEEE Symposium on Logic in Computer Science (LICS 2005)*, IEEE, 2005, pp. 321–330, doi:10.1109/LICS.2005.53, Sections 1, 2, 4 and 5, especially Lemma 5.1 and its proof.
