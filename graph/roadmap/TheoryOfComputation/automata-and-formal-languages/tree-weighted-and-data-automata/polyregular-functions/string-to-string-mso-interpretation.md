# String-to-string MSO interpretation

An MSO interpretation of dimension $k$ represents each output position by a $k$-tuple of input positions; on strings this allows polynomial output, unlike MSO transductions, where each output position is a copy of one input position.

A $k$-dimensional MSO interpretation from structures over an input vocabulary to structures over an output vocabulary consists of a universe formula with $k$ free element variables and, for each output relation name of arity $n$, a formula with $k \cdot n$ free element variables, all in monadic second-order logic over the input vocabulary (they may quantify over sets, but their free variables range over elements). On an input structure the output universe is the set of $k$-tuples satisfying the universe formula, and an output relation holds of $n$ such tuples exactly when the concatenated $k n$-tuple satisfies its formula. First-order interpretations are defined in the same way with first-order formulas.

The *ordered model* of a string $w \in \Sigma^*$ has the positions of $w$ as universe, the order $\le$ on positions, and a unary predicate for each letter. A function $f \colon \Sigma^* \to \Gamma^*$ is a *string-to-string MSO interpretation* when the corresponding map on ordered models is an MSO interpretation for inputs of length at least two (short inputs are excluded so that copies of the input can be represented by higher dimension). A robust variant allows finitely many components, each with its own dimension $k_q \in \{0, 1, \dots\}$, the output universe being the disjoint union of the components; the dimension of the interpretation is then the largest $k_q$, and a dimension-zero component contributes at most one position: its universe sentence selects the empty tuple or rejects it, depending on the input.

**Remarks.** On an input with $n$ positions, component $q$ contributes at most $n^{k_q}$ positions. This counts candidate tuples: there is one empty tuple even on the empty input, whereas a positive-dimensional component on that input has no candidates. For example, the function sending $abbb$ to $a\,ba\,bba\,bbba$, the concatenation of all reversed prefixes, is a first-order interpretation of dimension $2$: a pair $(x_1, x_2)$ with $x_2 \le x_1$ stands for position $x_2$ of the prefix of length $x_1$, it inherits the label of $x_2$, and pairs are ordered lexicographically, increasing in $x_1$ and decreasing in $x_2$.

The ordered model matters. With the successor relation instead of the order, MSO interpretations of strings give a strictly larger class that is not closed under composition, and for successor-based first-order interpretations it is undecidable whether the inverse image of a regular language is nonempty.

## Depends on

- [Monadic second-order logic over words](../../../omega-automata-and-games/logic-and-tree-automata/monadic-second-order-logic-over-words.md)
- [Two-way transducers and MSO-definable string transductions](../../regular-languages-and-finite-automata/rational-relations-and-transductions/part-01/two-way-transducers-and-mso-transductions.md)

## Proof depends on

- [The halting problem for single-tape machines is undecidable](../../../computability/halting-problem-for-single-tape-turing-machines/exists-not-tm2-decidable-tm0-halts-on.md)

## Expansion

- Prove that if an alphabet $\Sigma$ contains two endmarkers $\vdash,\dashv$, there are a successor-MSO string-to-string interpretation $f\colon\Sigma^*\to(\Sigma\times\Sigma)^*$ and a regular language $L\subseteq(\Sigma\times\Sigma)^*$ such that $f(w)\in L$ if and only if $w=\vdash v\dashv$ for a palindrome $v$ containing neither endmarker (Bojańczyk–Kiefer–Lhote, Appendix A, proof of Theorem 4(1)).
- Prove that a language $L\subseteq\Sigma^*$ is regular if and only if its characteristic function, viewed as a string-to-string function into $\{0,1\}^*$, is a successor-MSO string-to-string interpretation (stated without proof in Bojańczyk–Kiefer–Lhote, Appendix A, Claim 18).
- Prove that if an alphabet $\Sigma$ contains two endmarkers $\vdash,\dashv$ and at least two further letters, the language $\{\vdash v\dashv : v\text{ a palindrome containing neither endmarker}\}$ is not regular (used without proof in Bojańczyk–Kiefer–Lhote, Appendix A, proof of Theorem 4(1)).
- Prove that every string-to-string MSO interpretation is a successor-MSO string-to-string interpretation (Bojańczyk–Kiefer–Lhote, Section 2.2).
- Prove that from a Turing machine $M$ one can compute alphabets $\Sigma,\Gamma$, a successor-first-order string-to-string interpretation $f\colon\Sigma^*\to\Gamma^*$ and a regular language $L\subseteq\Gamma^*$ such that $f^{-1}(L)$ is nonempty if and only if $M$ has an accepting computation (stated without proof in Bojańczyk–Kiefer–Lhote, Appendix A, proof of Theorem 4(2)).

## Sources

- M. Bojańczyk, S. Kiefer and N. Lhote, "String-to-string interpretations with polynomial-size output", ICALP 2019, LIPIcs 132, 106:1–106:14, [doi:10.4230/LIPIcs.ICALP.2019.106](https://doi.org/10.4230/LIPIcs.ICALP.2019.106): Section 2.1, Definition 1 (first-order and MSO interpretations of dimension $k$) and the paragraph on composition; Section 2.2, Definition 2 (ordered model, string-to-string interpretations, inputs of length at least two), Example 3 (reversed prefixes), and Theorem 4 (successor models).
- M. Bojańczyk, "On the growth rates of polyregular functions", LICS 2023, 1–13, [doi:10.1109/LICS56636.2023.10175808](https://doi.org/10.1109/LICS56636.2023.10175808); read in the author's version [arXiv:2212.11631v3](https://arxiv.org/abs/2212.11631v3), whose numbering is cited here: Section 2.1, Definition 2.1 (ordered representation) and Definition 2.2 (MSO interpretations with components of possibly different dimensions; dimension as the maximum).
