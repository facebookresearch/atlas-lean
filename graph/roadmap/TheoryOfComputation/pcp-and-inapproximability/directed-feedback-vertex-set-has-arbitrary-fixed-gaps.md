# Arbitrary fixed gaps for directed feedback vertex set, as a statement

This is the statement that for every real $A\ge 1$ and every binary language $L$ in NP, there is a deterministic polynomial-time reduction mapping every word $x$ to a finite loopless digraph $G_x$ with no repeated arcs and a positive integer $k_x$. Opposite arcs are allowed, hence directed cycles of length two count. Put $d(G)=\min |F|$ over sets of vertices $F$ meeting every directed cycle (a cyclic list of distinct vertices with all successive arcs, including the closing arc). If $x\in L$ then $d(G_x)\le k_x$; otherwise $A k_x<d(G_x)$, with the comparison in $\mathbb R$.

Here NP uses a polynomial bound in $|x|$ on a binary witness and a polynomial-time deterministic finite-stack verifier on the pair encoded as $1^{|x|}0\,x\,w$. The reduction uses a deterministic finite-stack machine with each stack alphabet finite. Its output explicitly lists the threshold, vertex count, all vertices including isolated ones, the arc count and the ordered endpoint pairs, with each natural $j$ written as $1^j0$.

Svensson (2013) showed, assuming the Unique Games Conjecture, that for any integer $k\ge2$ and every $\epsilon>0$ the Feedback Vertex Set problem on directed graphs is inapproximable within a factor $k-\epsilon$. A proof of the statement here has been claimed in an OpenAI preprint, "Constant-factor hardness of directed feedback vertex set" (23 September 2026).

This library's maintainers checked the cited formal development independently on 9 December 2026: Comparator against the challenge with only the three standard axioms, a kernel replay of every project module in the closure, and a second independent kernel (nanoda), all of which accepted it.

## Depends on

- Finite loopless arc lists, the directed cyclic enumeration, and the finite-alphabet verifier and reduction model defined above.
- [Finite-alphabet TM2 with binary input and output](../turing-machines/multi-tape-and-multi-stack/finite-alphabet-tm2-binary-abi.md)

## Proof depends on

- [Finite-alphabet NP verifiers reduce to framed three-slot CNF satisfiability](np-verifiers-reduce-to-framed-three-slot-cnf.md)
- [Binary 3SAT gap reduction to simple translation unique games, as a statement](pcp-constructions/translation-unique-games-binary-sat-gap.md)
- [Translation unique games give arbitrary fixed gaps for directed feedback vertex set](translation-unique-games-to-directed-feedback-vertex-set-gaps.md)
- [The composite polynomial-time multi-stack computation](../turing-machines/multi-tape-and-multi-stack/composition-of-multi-stack-machines/comp-computable.md)
- [Stack alphabets of the composite machine](../turing-machines/multi-tape-and-multi-stack/composition-of-multi-stack-machines/c.md)

## Sources

- Formal development in the openai/math repository at commit 3344da59: the statement `OAI.DirectedFeedback.main` in the challenge file [lean/ComparatorChallenges/DirectedFeedback.lean](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/DirectedFeedback.lean#L7-L99), with the [Comparator configuration](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/DirectedFeedback.json), which permits only the axioms propext, Quot.sound and Classical.choice.
- [Formalization scope](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/102.md)
- O. Svensson, *Hardness of vertex deletion and project scheduling*, Theory of Computing 9 (2013), Article 24: abstract; read at <https://theoryofcomputing.org/articles/v009a024/>.
- OpenAI, *Constant-factor hardness of directed feedback vertex set* (23 September 2026, released in the openai/math repository), [paper](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Constant-factor-hardness-of-directed-feedback-vertex-set-September-23-2026/paper.pdf). The source is a preprint; no published version is listed.
- The proof in the formal development: `OAI.DirectedFeedback.main`, [Main.lean, lines 1132–1144](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/DirectedFeedback/Main.lean#L1132-L1144), with the reduction `RawFamily.reduction`, [lines 1109–1122](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/DirectedFeedback/Main.lean#L1109-L1122), composed by `MachineSequential.composeBits`.
