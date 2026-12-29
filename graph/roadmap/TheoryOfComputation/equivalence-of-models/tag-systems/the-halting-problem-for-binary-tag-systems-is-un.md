# The halting problem for binary tag systems is undecidable

No algorithm decides, for a tag system over a two-letter alphabet and an initial word, whether the tag system halts.

A tag system $T$, as in [tag systems](tag-systems-and-cyclic-tag-systems.md), has a finite alphabet
$\Sigma$, a rule $a \to \alpha(a)$ with $\alpha(a) \in \Sigma^*$ for each $a \in \Sigma$, and a deletion number $\beta \ge 2$. On a dataword
$w = w_0 w_1 \cdots w_{|w|-1}$ with $|w| \ge \beta$ one step deletes the first $\beta$ symbols and appends the word $\alpha(w_0)$ of the first symbol:

$$
w_0 w_1 \cdots w_{\beta - 1} w_\beta \cdots w_{|w|-1} \ \vdash\ w_\beta \cdots w_{|w|-1}\, \alpha(w_0) .
$$

The tag system halts on $w$ if $w \vdash^* w'$ for some dataword with $|w'| < \beta$. The *halting problem for binary tag
systems* is: given a tag system with $|\Sigma| = 2$, its deletion number $\beta$ and a dataword $w$, decide whether it halts on
$w$.

**Theorem.** The halting problem for binary tag systems is undecidable.

The alphabet size is fixed at $2$, the minimum possible; the deletion number is part of the input. With two symbols there
are only two rules, and in the construction one of them is the trivial rule $b \to b$.

## Depends on

- [Tag systems](tag-systems-and-cyclic-tag-systems.md)
- [Decidability by multi-stack machines](../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Cyclic tag systems that signal the halting of a Turing machine](cyclic-tag-systems-that-signal-halting.md)
- [Binary tag systems that halt when a cyclic tag system uses an appendant](binary-tag-systems-that-halt-on-an-appendant.md)
- [The halting problem for single-tape machines is undecidable](../../computability/undecidable-properties-of-programs/halting-problem-for-single-tape-turing-machines/exists-not-tm2-decidable-tm0-halts-on.md)

## Sources

- T. Neary, "Undecidability in binary tag systems and the Post correspondence problem for five pairs of words", in *32nd Symposium on Theoretical Aspects of Computer Science (STACS 2015)*, LIPIcs 30, pp. 649–661, 2015, doi:10.4230/LIPIcs.STACS.2015.649: Definition 1 (tag systems), Definition 5, Theorem 6, Lemma 9, and Section 3. Read in the open-access copy https://drops.dagstuhl.de/storage/00lipics/lipics-vol030-stacs2015/LIPIcs.STACS.2015.649/LIPIcs.STACS.2015.649.pdf (the published version).
