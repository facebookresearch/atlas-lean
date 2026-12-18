# Distributed synthesis for CTL and LTL specifications is undecidable for architecture A₀

**Theorem (Finkbeiner and Schewe).** For the two-process [distributed architecture](distributed-architectures-and-synthesis.md) $A_0$ (with environment $p_1$, no white-box processes, and two black-box processes $p_2$ and $p_3$ reading disjoint input variables $a$ and $b$ from $p_1$ and writing hidden output variables $c$ and $d$, respectively), the distributed synthesis problem is undecidable both for [CTL](../computation-tree-logic/formula.md) specifications and for [LTL](../linear-temporal-logic/formula.md) specifications: there is no algorithm deciding, given a CTL formula (respectively an LTL formula) $\varphi$ over $\{a, b, c, d\}$, whether $(A_0, \varphi, \emptyset)$ is realizable (Finkbeiner and Schewe, Section 5, Lemma 5.1).

In the source's proof, for every deterministic Turing machine $M$ the constructed specification $\varphi_M$ (expressible in both CTL and LTL) admits an implementation, and likewise a finite-state implementation, if and only if $M$ halts on the empty input tape, so undecidability holds both for finite-state implementations and for arbitrary strategies.

## Depends on

- [Distributed architectures and uniform distributed synthesis](distributed-architectures-and-synthesis.md)
- [Formulas of linear temporal logic](../linear-temporal-logic/formula.md)
- [CTL formulas](../computation-tree-logic/formula.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The halting problem for single-tape machines is undecidable](../../../TheoryOfComputation/computability/halting-problem-for-single-tape-turing-machines/exists-not-tm2-decidable-tm0-halts-on.md)
- [Decidability transfers along mapping reductions](../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Expansion

In Finkbeiner and Schewe (Section 5, proof of Lemma 5.1), for a deterministic Turing machine $M$ one constructs a specification $\psi_M = \psi_{p_2} \wedge \psi_{p_3}$ expressible in both CTL and LTL: after the environment sends start commands on $a$ and $b$, each of $p_2$ and $p_3$ outputs the first two configurations of $M$ on the empty tape followed by a sequence of legal configurations, and whenever $p_2$ and $p_3$ concurrently output configurations $C$ and $C'$ standing in the successor relation $C \vdash C'$, their next configurations must stand in the successor relation as well. An induction on the configuration index shows that $\psi_M$ has only the canonical (not necessarily finite-state) implementation in which both processes output the run of $M$. Conjoining the requirement that $p_2$ and $p_3$ always eventually output the terminal state $\bot$ yields $\varphi_M$, which has a (finite-state) implementation if and only if $M$ halts on the empty input tape.

A complete expansion adds pages for:

- Constructing the CTL and LTL formulas $\psi_M$ and $\varphi_M$ from a deterministic Turing machine $M$ (encoding the tape symbols, states and terminal symbol $\bot$ of $M$ on the variables $c$ and $d$).
- Showing by induction that $\psi_M$ admits only the canonical implementation outputting the computation of $M$.
- Concluding that $\varphi_M$ has a (finite-state) implementation if and only if $M$ halts on the empty input tape, giving a computable many-one reduction from the halting problem on the empty tape.

## Remarks

The source's claims beyond the statement above. Finkbeiner and Schewe recall that Pnueli and Rosner (FOCS 1990, pp. 746–757) (not read; unverified) proved undecidability of distributed LTL synthesis for $A_0$ by reducing the halting problem (Section 1 and Section 5, opening paragraph). Finkbeiner and Schewe extend Lemma 5.1 to $A_0$ augmented with communication between $p_2$ and $p_3$ (Section 5, Lemma 5.2) and to every architecture containing an information fork (Section 5, Theorem 5.3), and prove that every architecture without an information fork is decidable via an automata-based synthesis algorithm (Section 4, Theorem 4.12; Section 5, Corollary 5.4).

## Sources

- B. Finkbeiner and S. Schewe, "Uniform Distributed Synthesis", in *Proceedings of the 20th Annual IEEE Symposium on Logic in Computer Science (LICS 2005)*, IEEE, 2005, pp. 321–330, doi:10.1109/LICS.2005.53; read in the authors' PDF (<https://cgi.csc.liv.ac.uk/~sven/lics05.pdf>): Section 1, Figure 1(a), Section 4 (Theorem 4.12), and Section 5 (opening paragraph, Lemma 5.1 with its proof, Lemma 5.2, Theorem 5.3 and Corollary 5.4).
