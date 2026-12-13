# Model checking hyperlogics with pushdown automata is undecidable

For hyperlogics that quantify over traces of a finite transition system and check the quantified traces with an ω-pushdown automaton, model checking is undecidable as soon as one universal quantifier is allowed; with visibly pushdown automata it is undecidable once the stack may depend on a non-initial quantifier block, and decidable for one quantifier alternation when it depends only on the initial block.

**Logics.** A *transition system* $\mathcal T=(V,E,V_I,\lambda)$ has finitely many vertices labeled by letters of $\Sigma$, and its traces are the label sequences of its infinite paths from initial vertices. An *ω-pushdown automaton* (ω-PDA) is a pushdown automaton on infinite words with Büchi acceptance; it is *visibly* (an ω-VPA) if it has no ε-transitions and its input alphabet is partitioned into call, return and skip letters that push one symbol, pop one symbol (leaving an empty stack unchanged), and leave the stack unchanged, respectively. A formula of HyperPDA has the form $Q_0\pi_0.\,Q_1\pi_1.\cdots Q_{k-1}\pi_{k-1}.\,\mathcal A$ with quantifiers $Q_i\in\{\exists,\forall\}$ over traces and an ω-PDA $\mathcal A$ over $\Sigma^k$, which must accept the $k$-tuple of quantified traces read letter by letter. HyperVPA is the restriction to ω-VPA. $\Sigma_n$ and $\Pi_n$ are the formulas with $n-1$ quantifier alternations beginning with $\exists$, respectively $\forall$. An ω-VPA over $\Sigma^k$ is *controlled* by a set $I$ of indexes if whether a letter is a call, return or skip depends only on its components in $I$, and $\Sigma_{n,j}$, $\Pi_{n,j}$ are the HyperVPA formulas in $\Sigma_n$, $\Pi_n$ whose automaton is controlled by the indexes of the $j$-th quantifier block. *Model checking* asks whether the traces of a given transition system satisfy a given formula.

**Theorem (Winter and Zimmermann).**

1. HyperPDA model checking is undecidable for $\Pi_1$ formulas, hence for all $\Sigma_n$ with $n>1$ and all $\Pi_n$ with $n\ge1$ (Theorem 2(2) and Corollary 3; it follows at once from undecidable universality of ω-pushdown automata).
2. HyperVPA model checking is undecidable for $\Pi_{2,2}$ formulas (Theorem 19), and hence for $\Sigma_{n,j}$ and $\Pi_{n,j}$ whenever $n>1$ and $1<j\le n$ (Corollary 20).

On the decidable side, HyperPDA model checking for $\Sigma_1$ formulas is in EXPTIME and PSPACE-hard, HyperVPA model checking for $\Pi_1$ formulas is EXPTIME-complete, and for formulas with one quantifier alternation whose stack depends only on the initial quantifier block it is decidable (Theorem 16 and Corollary 18); the source leaves open $\Sigma_{n,1}$ and $\Pi_{n,1}$ for $n > 2$. Both logics subsume [HyperLTL](hyperltl.md).

## Depends on

- [Kripke structures with initial states](kripke-structures-with-initial-states.md)
- [HyperLTL](hyperltl.md)
- [Pushdown automaton](../../../TheoryOfComputation/context-free-languages/grammars-and-pushdown-automata/pushdown-automata/pda.md)
- [ω-visibly pushdown languages are closed under complement but not determinizable](../../../TheoryOfComputation/context-free-languages/visibly-pushdown-languages/omega-visibly-pushdown-languages.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Universality for Büchi pushdown automata](../../../TheoryOfComputation/omega-automata-and-games/weighted-and-counter-omega-automata/omega-languages-of-one-counter-automata/pushdown-universality-index-set.md)
- [Universality for real-time Büchi one-counter automata](../../../TheoryOfComputation/omega-automata-and-games/weighted-and-counter-omega-automata/omega-languages-of-one-counter-automata/one-counter-universality-index-set.md)

## Expansion

Part 1 is immediate from the undecidability of universality of ω-pushdown automata: a $\Pi_1$ formula $\forall\pi.\,\mathcal A$ over a transition system generating all words states that $\mathcal A$ is universal. For part 2, take a real-time Büchi one-counter automaton $\mathcal C$: the universal quantifier ranges over input words $w$ and the existential one over sequences of transitions of $\mathcal C$. Since $\mathcal C$ reads one letter per transition and changes its counter by at most one, an ω-VPA controlled by the second component, which pushes on increments and pops on decrements, checks that the sequence is an accepting run of $\mathcal C$ on $w$, so the $\Pi_{2,2}$ formula holds exactly when $\mathcal C$ is universal. Real-time Büchi one-counter automata are ω-PDA, so the linked Π¹₂-completeness of their universality gives both parts.

## Sources

- S. Winter and M. Zimmermann, "Logics for context-free hyperproperties", in *51st International Symposium on Mathematical Foundations of Computer Science (MFCS 2026)*, Leibniz International Proceedings in Informatics 386, pp. 54:1–54:18, 2026, doi:[10.4230/LIPIcs.MFCS.2026.54](https://doi.org/10.4230/LIPIcs.MFCS.2026.54), read in the open-access publisher copy, whose numbering is used: Section 2 (transition systems, ω-PDA and ω-VPA), Section 3 (HyperPDA, HyperVPA and their fragments), Theorem 2, Corollaries 3 and 6, Theorems 7, 16 and 19, Corollaries 18 and 20 with the remark after it, and Section 6 (Conclusion).
