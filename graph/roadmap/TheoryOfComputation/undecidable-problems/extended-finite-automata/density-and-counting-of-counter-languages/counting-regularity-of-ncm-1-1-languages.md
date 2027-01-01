# Counting-regularity is undecidable for real-time one-counter one-reversal machines

It is undecidable whether a given real-time nondeterministic one-counter machine whose counter makes at most one reversal accepts a counting-regular language, and equally whether its complement is counting-regular.

**Theorem.** It is undecidable, given a real-time machine $M$ in $\mathrm{NCM}(1, 1)$ (a [one-way nondeterministic one-counter machine](reversal-bounded-counter-machines.md) whose counter makes at most one reversal and which reads one input symbol at every move), whether $\overline{L(M)}$ is [counting-regular](../../counting-regular-languages/is-counting-regular.md). It is also undecidable, given such an $M$, whether $L(M)$ is counting-regular.

The machine built in the proof is $1$-reversal-bounded but not finitely ambiguous; the source proves the same undecidability for one-way $2$-ambiguous nondeterministic one-counter machines without a reversal bound (Theorem 30).

## Depends on

- [Reversal-bounded counter machines](reversal-bounded-counter-machines.md)
- [Counting-regular languages](../../counting-regular-languages/is-counting-regular.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The halting problem for single-tape machines is undecidable](../../../computability/undecidable-properties-of-programs/halting-problem-for-single-tape-turing-machines/exists-not-tm2-decidable-tm0-halts-on.md)
- [Padded halting histories with alternate step checks](padded-halting-histories.md)
- [A one-counter machine for errors in padded histories](one-counter-history-errors.md)
- [Counting-regularity in the two cases of the history test](balanced-prefix-counting-criterion.md)
- [Decidability by multi-stack machines is closed under complement](../../../computability/decidable-and-recognizable-predicates/not.md)
- [Decidability transfers along mapping reductions](../../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Expansion

The proof of Theorem 29 (pp. 18–19) starts with a deterministic single-tape Turing machine $Z$. It distinguishes an empty complement when $Z$ does not halt on the blank tape from a complement with one fixed middle word $w$ when it does. The counting argument is the one used in the [pushdown case](counting-regularity-of-pushdown-languages.md) (proofs of Theorems 27–28, p. 17).

The linked halting theorem varies the input to a fixed machine. A source or checked proof is still needed for the effective passage to the restricted blank-tape machines used here. In particular, account for the requirement of $2k$ configurations with $k\ge 2$, and show why the endpoint and padding conventions give exactly one history in the halting case. Connect the resulting construction on machine descriptions to the two decision problems.

## Sources

- O. H. Ibarra, I. McQuillan and B. Ravikumar, *On counting functions and slenderness of languages*, Theoretical Computer Science 777 (2019), 356–378; [arXiv:1903.03504v1](https://arxiv.org/pdf/1903.03504v1), §6, proofs of Theorems 27–28, p. 17 (pushdown case), Theorem 29 and its proof, pp. 18–19, and the note on ambiguity and Theorem 30, p. 19.
