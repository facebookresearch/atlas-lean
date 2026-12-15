# The Post correspondence problem is undecidable for five pairs of words

No algorithm decides, for a given list of five pairs of words, whether the list has a solution of the Post correspondence
problem.

Precisely, let $\mathrm{PCP}(5)$ be the restriction of the [Post correspondence problem](pcp.md) to instances with exactly
five pairs: given a finite alphabet $\Sigma$ and words $r_1, \dots, r_5, v_1, \dots, v_5 \in \Sigma^*$, decide whether there is a
nonempty sequence $i_1, \dots, i_\ell \in \{1, \dots, 5\}$ with

$$
r_{i_1} r_{i_2} \cdots r_{i_\ell} = v_{i_1} v_{i_2} \cdots v_{i_\ell} .
$$

Then $\mathrm{PCP}(5)$ is undecidable. The number of pairs is fixed; the words, and hence their lengths, vary. The instances
built in the proof use the alphabet $\{0, 1\}$.

This improves the earlier bound of seven pairs. The problem is decidable for two pairs (Ehrenfeucht, Karhumäki and
Rozenberg), and the source leaves the cases of three and four pairs open.

## Depends on

- [The Post correspondence problem](pcp.md)
- [Decidability by multi-stack machines](../../models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The halting problem for binary tag systems is undecidable](../../models-of-computation-and-computability/ram-and-alternative-models/tag-systems/the-halting-problem-for-binary-tag-systems-is-un.md)

## Expansion

A good expansion links a page for Lemma 9 of the source, the undecidability of the halting problem for binary tag systems "with deletion number $\beta$, alphabet $\{b, c\}$ and rules of the form $b \to b$ and $c \to u_0u_1 \dots u_lb$ ($u_i \in \{b, c\}$)" started on the input $u_{\beta-1}u_\beta \dots u_lb$, which the proof of Theorem 11 reduces to the Post correspondence problem for five pairs; the source derives its theorem on binary tag systems in general from it ("Our first main Theorem (Theorem 6) follows from Lemma 9.").

## Sources

- T. Neary, "Undecidability in binary tag systems and the Post correspondence problem for five pairs of words", in *32nd Symposium on Theoretical Aspects of Computer Science (STACS 2015)*, LIPIcs 30, pp. 649–661, 2015, doi:10.4230/LIPIcs.STACS.2015.649: Definition 10, Theorem 11 and its proof, Lemma 9 (the restricted tag systems), and Section 1 (earlier bounds and the decidable case of two pairs). Read in the open-access copy https://drops.dagstuhl.de/storage/00lipics/lipics-vol030-stacs2015/LIPIcs.STACS.2015.649/LIPIcs.STACS.2015.649.pdf (the published version).
