# Full and weak timed opacity of timed automata are undecidable

Whether an attacker who observes the timed traces of a timed automaton can never tell if a secret location was visited is undecidable, already for one action without silent transitions, for one clock, and for two clocks without silent transitions.

**Theorem.** Consider timed automata $\mathcal A = (\Sigma, L, \ell_0, L_{\mathrm{priv}}, L_f, X, I, E)$ with actions $\Sigma$, locations $L$, an initial location $\ell_0$, a set $L_{\mathrm{priv}} \subseteq L$ of *private* locations, a set $L_f \subseteq L$ of final locations, clocks $X$, invariants $I$, and edges $(\ell, g, a, R, \ell')$ with a guard $g$, an action $a \in \Sigma \cup \{\varepsilon\}$ ($\varepsilon$ unobservable) and a set $R$ of reset clocks, under the usual dense-time semantics. A run starts in $\ell_0$ with all clocks $0$ and ends at its first visit to a final location (no earlier location of the run is final, Definition 2.3); it is *private* if it visits $L_{\mathrm{priv}}$ and *public* otherwise. Its *trace* is the timed word of its observable actions with their absolute times. Delays are nonnegative reals (Definition 2.3), and a timed word has nondecreasing time stamps (Section 3.1), so several actions may occur at the same instant; unlike the linked [timed automata over finite timed words](timed-automata-over-finite-timed-words.md), whose delays are positive, the theorem is meant in this setting. Let $\mathrm{Tr}_{\mathrm{priv}}(\mathcal A)$ and $\mathrm{Tr}_{\mathrm{pub}}(\mathcal A)$ be the sets of traces of private and of public runs. $\mathcal A$ is *fully opaque* if $\mathrm{Tr}_{\mathrm{priv}}(\mathcal A) = \mathrm{Tr}_{\mathrm{pub}}(\mathcal A)$, and *weakly opaque* if $\mathrm{Tr}_{\mathrm{priv}}(\mathcal A) \subseteq \mathrm{Tr}_{\mathrm{pub}}(\mathcal A)$. The full opacity problem and the weak opacity problem, asking given $\mathcal A$ whether it is fully, respectively weakly, opaque, are undecidable in each of the following cases:

1. timed automata with one action and no $\varepsilon$-transition (Theorem 5.2 of the source);
2. timed automata with one clock, $\varepsilon$-transitions allowed (Theorem 5.4);
3. timed automata with at least two clocks, with or without $\varepsilon$-transitions (Theorem 5.7).

## Remarks

The source's claims beyond the statement above. "The full and weak opacity problems are decidable (with non-primitive recursive complexity) for one-clock TAs without ε-transitions." (Theorem 5.5) "The weak and full opacity problems for oERAs are PSPACE-complete." (Theorem 5.16), where "An observable event-recording automaton (oERA)" is defined in Definition 5.15. "The ∃-opacity problem is inter-reducible with the reachability problem for TAs." (Theorem 4.6)

## Depends on

- [Timed automata over finite timed words](timed-automata-over-finite-timed-words.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Universality of timed automata with two clocks or a single location is undecidable](universality-with-two-clocks-or-a-single-location.md)
- [Universality of one-clock timed automata with silent transitions or Büchi acceptance is undecidable](universality-of-one-clock-timed-automata-with-si.md)

## Proof sketch

All cases reduce universality of timed automata, whether a timed automaton accepts every finite timed word, which is undecidable for one-action automata ([Ouaknine and Worrell](universality-with-two-clocks-or-a-single-location.md)), for one-clock automata with $\varepsilon$-transitions (credited by the source to Abdulla, Deneux, Ouaknine, Quaas and Worrell; the [linked page](universality-of-one-clock-timed-automata-with-si.md) states the same result from Lasota and Walukiewicz) and for automata with two or more clocks ([Ouaknine and Worrell](universality-with-two-clocks-or-a-single-location.md)). For a one-action automaton $\mathcal A$, build $\mathcal B$ with a new initial location left urgently by two $a$-transitions: one enters a private location and then $\mathcal A$; the other reaches, after a second urgent $a$, a public location from which every timed word over $\{a\}$ can be read; both branches end with a final $a$. Then $\mathrm{Tr}_{\mathrm{priv}}(\mathcal B)$ encodes $\mathrm{Tr}(\mathcal A)$ and $\mathrm{Tr}_{\mathrm{pub}}(\mathcal B)$ encodes all timed words, so $\mathcal B$ is fully opaque iff $\mathcal A$ is universal. Full and weak opacity are inter-reducible (Theorem 4.5), by swapping the roles of private and public runs in a copy of the automaton.

## Sources

- É. André, S. Dépernet and E. Lefaucheux, "The Bright Side of Timed Opacity", *Logical Methods in Computer Science* 22(2), 2026, article 31, doi:[10.46298/lmcs-22(2:31)2026](https://doi.org/10.46298/lmcs-22(2:31)2026); read as arXiv:2408.12240v7, whose numbering is used here: Definitions 2.1, 2.3, 3.1 and 3.2 and Section 3.1 (private and public runs, traces), Theorems 4.5 and 4.6, Theorem 5.2 with its proof, Theorems 5.4, 5.5, 5.7 and 5.16, and Definition 5.15.
