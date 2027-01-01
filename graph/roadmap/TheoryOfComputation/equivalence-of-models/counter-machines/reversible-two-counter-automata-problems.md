# Decision problems for reversible two-counter automata are not semidecidable

For real-time reversible deterministic one-way counter automata with at least two counters, emptiness, finiteness, infiniteness, inclusion, equivalence, regularity and context-freeness are undecidable, and none of them is even semidecidable.

**Definitions.** A *deterministic one-way counter automaton* with $k \ge 0$ counters, $\mathrm{DCA}(k)$, is a system $M = \langle Q, \Sigma, k, \triangleright, \triangleleft, \delta, q_0, F \rangle$ with a finite state set $Q$, a finite input alphabet $\Sigma$, endmarkers $\triangleright, \triangleleft \notin \Sigma$, an initial state $q_0$, accepting states $F \subseteq Q$ and a partial transition function

$$
\delta : Q \times (\Sigma \cup \{\triangleright, \triangleleft\}) \times \{+, \bot\}^k \to Q \times \{0, 1\} \times \{-1, 0, 1\}^k,
$$

which, depending on the state, the scanned symbol and which counters are zero ($\bot$) or positive ($+$), chooses the next state, whether the head stays ($0$) or moves right ($1$), and how each counter changes; a zero counter is never decremented and the head never moves past the right endmarker. Configurations are $(q, w, h, c_1, \dots, c_k)$ with $w\in\Sigma^*$, head position $h \in \{0, \dots, |w|+1\}$ and $c_1,\dots,c_k\in\mathbb N$, starting from $(q_0, w, 0, 0, \dots, 0)$. The automaton halts when $\delta$ is undefined, and accepts $w$ if it halts in an accepting state. It is *reversible*, $\mathrm{REV\text{-}DCA}(k)$, if there is a reverse transition function

$$
\delta^{\leftarrow} : Q \times (\Sigma \cup \{\triangleright, \triangleleft\}) \times \{+, \bot\}^k \to Q \times \{0, -1\} \times \{-1, 0, 1\}^k
$$

whose induced relation $\vdash^{\leftarrow}_M$ is exactly the converse of the step relation: $(q', w, h', c'_1, \dots, c'_k) \vdash^{\leftarrow}_M (q, w, h, c_1, \dots, c_k)$ if and only if $(q, w, h, c_1, \dots, c_k) \vdash_M (q', w, h', c'_1, \dots, c'_k)$ (Section 2 of the source). So every configuration has at most one predecessor, which $\delta^{\leftarrow}$ computes when it exists, and the computation can be stepped back deterministically; initial configurations need not have a predecessor. It works in *real time* if it halts on every accepted input $w$ within $|w| + 2$ steps. A problem is *semidecidable* if its set of yes-instances is computably enumerable.

**Theorem.** Let $k \ge 2$, and let $M$ and $M'$ range over real-time $\mathrm{REV\text{-}DCA}(k)$. None of the following questions is semidecidable: whether $L(M) = \emptyset$; whether $L(M)$ is finite; whether $L(M)$ is infinite; whether $L(M) \subseteq L(M')$; whether $L(M) = L(M')$; whether $L(M)$ is regular; whether $L(M)$ is context-free (Theorem 14 of the source).

Being real-time is a condition on accepted inputs, so the inputs are promised to be real-time machines; the reduction of the source produces such machines, and the questions are not semidecidable already on them. In particular all of them are undecidable.

## Depends on

- [Context-free languages](../../automata-and-formal-languages/context-free-grammars-and-parsing/context-free-grammars/context-free-languages.md)
- [Recognizability by multi-stack machines](../../computability/decidable-and-recognizable-predicates/tm2-recognizable.md)
- [Decidability by multi-stack machines](../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Multiplying counter machines represent computably enumerable languages](multiplying-counter-language-representation.md)
- [Emptiness is not recognizable](../../computability/undecidable-properties-of-programs/emptiness-and-equivalence-problems-for-programs/not-tm2-recognizable-empty.md)
- [Finiteness is not recognizable](../../computability/undecidable-properties-of-programs/finiteness-problem-for-programs/not-tm2-recognizable-finite.md)
- [Finiteness is not co-recognizable](../../computability/undecidable-properties-of-programs/finiteness-problem-for-programs/not-tm2-co-recognizable-finite.md)
- [Pumping lemma for context-free languages](../../automata-and-formal-languages/context-free-closure-pumping-and-extensions/pumping-lemma-for-context-free-languages/pumping.md)
- [Finite languages are regular](../../automata-and-formal-languages/regular-languages-and-finite-automata/finite-languages/of-finite.md)
- [Regular languages over a finite alphabet are context-free](../../automata-and-formal-languages/context-free-grammars-and-parsing/context-free-grammars/is-context-free.md)

## Proof sketch

By the [multiplying-counter representation theorem](multiplying-counter-language-representation.md), a Turing-machine language over $\{1,2\}$ has an effectively constructed multiplying-counter representation with the ternary encoding and initial register $2^i$ specified there. The source modifies valid computation histories by marking their first block, padding to an even number of configurations, appending the state of each configuration to its end, and retaining the multiplier and division remainder needed to reverse a transition. Checking alternating pairs of consecutive configurations gives two languages accepted by real-time reversible one-counter automata (Lemma 12); their intersection is the language of the modified valid histories. The product construction uses one counter for each component and accepts this intersection in real time (Lemma 13).

The resulting history language is empty, finite or infinite exactly when the Turing-machine language is empty, finite or infinite. The three non-semidecidability results above therefore transfer to these real-time two-counter automata. Inclusion and equivalence follow by comparison with a real-time reversible two-counter automaton for the empty language. The valid-history language is regular, equivalently context-free, exactly when it is finite, giving the remaining two problems (Theorem 14 and its proof). These are constructions for reversible real-time automata, not merely simulations by unrestricted counter machines.

## Sources

- M. Kutrib and A. Malcher, "Reversible Computations of One-Way Counter Automata", in *Proceedings of the 12th International Workshop on Non-Classical Models of Automata and Applications (NCMA 2022)*, Electronic Proceedings in Theoretical Computer Science 367, pp. 126–142, 2022, doi:[10.4204/EPTCS.367.9](https://doi.org/10.4204/EPTCS.367.9); journal version: M. Kutrib and A. Malcher, "Reversible computations of one-way counter automata", *RAIRO – Theoretical Informatics and Applications* 58, article 5, 2024, doi:[10.1051/ita/2023011](https://doi.org/10.1051/ita/2023011). Read in the EPTCS version as posted at arXiv:2208.14720v1 ([arXiv](https://arxiv.org/abs/2208.14720v1)), whose numbering is used here: Definition 1 and the definitions of reversibility and real time in Section 2, Theorem 5 (quasi-real-time speedup) in Section 3, and Theorem 10 (multiplying counter machines), Lemmas 12–13 (valid-history recognition) and Theorem 14 with its proof in Section 4.
