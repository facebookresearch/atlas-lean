# Language emptiness of parametric timed automata with one integer parameter and three clocks is undecidable

No algorithm decides whether some integer value of a single parameter makes the language of a parametric timed automaton with three clocks nonempty, or empty, in continuous as well as discrete time.

The theorem is stated in the source's model (Section 2 of the source), which restricts the [parametric timed automata](parametric-timed-automata.md) of this folder: a *simple clock constraint* is $x \bowtie c$ with $x$ a clock, $c$ a natural number or a parameter, and ${\bowtie} \in \{<, \le, =, \ge, >\}$; *guards* are conjunctions of simple clock constraints, and *invariants* are conjunctions of simple clock constraints with ${\bowtie} \in \{<, \le\}$ only, that is, upper bounds $x < c$, $x \le c$, $x < p$, $x \le p$. Here parameter valuations $\gamma$ assign *nonnegative integers* to the parameters, while clocks take nonnegative real values; in the discrete-time semantics only integer delays are allowed. As in the source, the automaton also has a set $F$ of *final* (accepting) locations, and the *language* $L_\gamma(A)$ of the timed automaton obtained from a parameter valuation $\gamma$ is the set of timed words $(a_0, d_0)(a_1, d_1) \cdots (a_n, d_n)$, $n \ge 0$, for which there is a computation that starts in the initial location with all clocks $0$, delays $d_0$, takes a transition labelled $a_0$, and so on, delays $d_n$ and takes a transition labelled $a_n$ into a location of $F$, with all guards satisfied and the invariants holding throughout (Definition 1 and Section 2 of the source). A clock is *parametric* if it is compared with a parameter in some guard or invariant, and *nonparametric* otherwise. The *reachability problem* asks whether some parameter valuation $\gamma$ makes $L_\gamma(A)$ nonempty; the *safety problem* asks whether some parameter valuation makes it empty (Problems 1 and 2 of the source).

**Theorem.** The reachability and safety problems are undecidable for parametric timed automata with one integer parameter, three parametric clocks and no further nonparametric clocks, both in the continuous-time and in the discrete-time semantics (Theorem 1 of the source).

## Depends on

- [Parametric timed automata](parametric-timed-automata.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Two-counter machines are universal](../../../equivalence-of-models/counter-machines/two-counter-machines-are-universal.md)
- [The boundedness problem for two-counter Minsky machines is undecidable](boundedness-of-two-counter-minsky-machines.md)

## Proof outline

Reachability is reduced from the halting problem of two-counter Minsky machines started with both counters zero (Lemma 1 of the source), and safety from their [boundedness problem](boundedness-of-two-counter-minsky-machines.md) (Lemma 2), in Section 3 of the source. The automaton uses the parameter $p$ and three parametric clocks $x_1, x_2, z$: whenever it is in a location $\ell_i$ with $z = 0$, the values of $x_1, x_2$ are the two counters and $i$ is the next instruction. Gadgets for increment and for test-and-decrement keep this invariant as long as the counters stay below $p$. A halting computation reaches the accepting location for a large enough $p$. For safety, an extra transition into the accepting location is enabled when an increment makes a counter equal to $p$, so that some value of $p$ gives the empty language exactly when the computation is bounded. All guards are exact, so transitions are taken only after integer delays and the result holds in both semantics.

## Remarks

The source's claims beyond the statement above. "Our undecidability result holds both for discrete and continuous time semantics and it uses only a single parameter with three parametric clocks, hence strengthening the result from [3] where six parameters were necessary for the reduction." (Section 1, where [3] is R. Alur, T. A. Henzinger and M. Y. Vardi, "Parametric real-time reasoning", STOC 1993.) "Our main contributions, summarised in Table 1, are: (i) undecidability of the reachability and safety problems (in discrete and continuous-time semantics) for three parametric clocks, no additional nonparametric clocks and one integer parameter and (ii) decidability of the reachability and safety problems in the continuous-time semantics for one parametric clock with an arbitrary number of integer parameters and an unlimited number of additional nonparametric clocks. For reachability the problem is further decidable in NEXPTIME." (Section 1). "The study of parametric timed automata in continuous time with parameters ranging over the rational or real numbers showed undecidability already for one parametric clock [17]" (Section 1, where [17] is J. S. Miller, "Decidability and complexity results for timed automata and semi-linear hybrid automata", HSCC 2000).

## Sources

- Nikola Beneš, Peter Bezděk, Kim G. Larsen and Jiří Srba, "Language Emptiness of Continuous-Time Parametric Timed Automata", in *Automata, Languages, and Programming (ICALP 2015)*, Lecture Notes in Computer Science 9135, 2015, pp. 69–81, doi:[10.1007/978-3-662-47666-6_6](https://doi.org/10.1007/978-3-662-47666-6_6); read in the authors' copy of the proceedings version, whose numbering is used: Section 1 (Table 1 and related work), Section 2 (Definition 1, Problems 1 and 2), Section 3 (Lemmas 1 and 2, Theorem 1) and Section 4 (decidability for one parametric clock). The extended version arXiv:1504.07838v1 ([arXiv](https://arxiv.org/abs/1504.07838v1)) has the same numbering of these items and gives the full proof of Lemma 1 in its Appendix A.
