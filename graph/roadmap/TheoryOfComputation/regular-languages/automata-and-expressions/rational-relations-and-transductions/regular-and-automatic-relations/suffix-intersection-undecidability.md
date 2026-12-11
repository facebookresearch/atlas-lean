# Suffix intersection for regular relations is undecidable

Fix a finite alphabet $\Sigma$ with at least two letters. The input is a nondeterministic finite automaton for a binary regular relation $R\subseteq\Sigma^*\times\Sigma^*$: it reads both words in parallel, padding the shorter on the right with a symbol $\bot\notin\Sigma$.

**Theorem.** No algorithm decides, from this automaton, whether there is a pair $(u,v)\in R$ for which $u$ is a suffix of $v$, that is, $v=xu$ for some $x\in\Sigma^*$. Neither the suffix nor the preceding word is required to be nonempty. This is undecidable already for $\Sigma=\{0,1\}$.

## Proof idea

Apply the [configuration-pair construction](regular-lba-configuration-pairs.md) to a linear bounded automaton $A$. The shorter word lists proposed successors $D_1,\ldots,D_m$; the longer lists $C_0,\ldots,C_m$, beginning in an initial configuration and ending in an accepting one. A suffix made of $m$ complete delimited blocks must consist of the last $m$ blocks. Thus $D_i=C_i$ for every $1\le i\le m$, and the checked transitions form an accepting run. Conversely, an accepting run supplies just such a suffix pair. A suffix-intersection algorithm would therefore decide whether $A$ accepts any word. In the input-slice formulation of LBA emptiness, the initial block is further restricted to the regular set of tapes in the given slice, with halting treated as acceptance.

To use only two letters, give the symbols of the construction alphabet $\Delta$ distinct binary codes of the same length $\lceil\log_2 |\Delta|\rceil$ and replace each symbol on both tracks by its code. A finite automaton reads one code block at a time, treating a block of padding as one padding symbol. A coded suffix starts on a block boundary because both word lengths are multiples of the block length and their right ends coincide. Decoding therefore recovers a suffix of the original word.

## Depends on

- [Regular relations](regular-relations.md)
- [Decidability by multi-stack machines](../../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [A regular relation of linear bounded automaton configuration pairs](regular-lba-configuration-pairs.md)
- [Emptiness of a linear bounded automaton on computable input slices is undecidable](../../../../undecidable-problems/emptiness-problem-for-linear-bounded-automata/exists-is-lba-not-computable-pred-forall.md)

## Sources

- P. Barceló, D. Figueira and L. Libkin, “Graph Logics with Rational Relations,” *Logical Methods in Computer Science* 9(3), paper 1 (2013), [doi:10.2168/LMCS-9(3:1)2013](https://doi.org/10.2168/LMCS-9%283%3A1%292013). [arXiv:1304.4150v2](https://arxiv.org/abs/1304.4150v2), §5.1, Theorem 5.1 (suffix case), pp. 12–14; the binary alphabet coding is on p. 14.
