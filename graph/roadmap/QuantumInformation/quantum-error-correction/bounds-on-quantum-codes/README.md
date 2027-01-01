# Bounds on quantum codes

How many qubits a code of given distance can encode is bounded above by the quantum Hamming bound, which the counting
argument proves for nondegenerate codes, and by the quantum Singleton bound, which holds for all codes; the quantum Gilbert–Varshamov bound
and Calderbank and Shor's construction show that codes with positive rate and positive relative distance exist. Whether
degenerate codes can beat the quantum Hamming bound was posed as a question in 1997; published work has since excluded
violations for qubit codes of distance below $127$. For erasures, four qubits are needed to protect one qubit.

- [The quantum Hamming bound](quantum-hamming-bound.md)
- [The quantum Gilbert–Varshamov bound](quantum-gilbert-varshamov-bound.md)
- [Good CSS codes exist](good-css-codes-exist.md)
- [Degenerate codes and the quantum Hamming bound](degenerate-codes-and-the-quantum-hamming-bound.md)
- [Four qubits are needed to correct one erasure](four-qubits-are-needed-to-correct-one-erasure.md)
- [The quantum MacWilliams identity](quantum-macwilliams-identity.md)
- [The greedy Gilbert–Varshamov lemma for code families](greedy-gilbert-varshamov-lemma-for-code-families.md)
- [Weakly self-dual binary code](weakly-self-dual-binary-code.md)
- [Adjoining a word in the dual but outside the code](weakly-self-dual-span-bijection.md)
- [Weakly self-dual hyperplanes of a weakly self-dual code](weakly-self-dual-hyperplane-count.md)
- [Recurrence for the number of weakly self-dual codes](weakly-self-dual-count-recurrence.md)
- [Uniform extension counts for weakly self-dual codes](weakly-self-dual-extension-uniformity.md)
- [Weakly self-dual hyperplanes omitting a specified word](weakly-self-dual-hyperplanes-omitting-word.md)
- [Dual incidence from two extension counts](weakly-self-dual-dual-incidence-count.md)
- [Number of Pauli tensors of weight less than a threshold](low-weight-pauli-count.md)
- [Every stabilizer syndrome is realized by a Pauli operator](../stabilizer-formalism/every-syndrome-is-the-syndrome-of-a-pauli-operator.md): take $a=n-k$ generators; scalar phases do not change the commutation signs.
- [Order of the normalizer of a stabilizer group](../stabilizer-formalism/order-of-the-normalizer-of-a-stabilizer-group.md): after quotienting by the four scalar phases, the commuting Pauli classes form $V^\perp$, of dimension $n+k$, so there are $2^{n+k}=2^{2n-a}$ classes for $a=n-k$.
- [Uniform incidence in the duals of weakly self-dual codes](weakly-self-dual-dual-uniformity.md)

## Counting weakly self-dual codes

The greedy argument for good CSS codes uses a smaller set of words than the full-space lemma.
For even $n\ge 4$ and integers $1\le k\le n/2$, let $\varphi$ be the nonempty family of all
$k$-dimensional weakly self-dual binary codes of length $n$. For $C\in\varphi$, the dual $C^\perp$ consists of
even-weight words and contains both $0$ and the all-ones word $1_n$. For the other even-weight
words, write $W$ for the common number of codes $C\in\varphi$ whose dual contains the word.
Counting incidences on this restricted set gives

$$
(2^{n-1}-2)W=(2^{n-k}-2)|\varphi|.
$$

For an integer $0\le d\le n$, some $C\in\varphi$ has $C^\perp$ of minimum distance at least $d$ if

$$
\bigl|\{v\in\mathbb F_2^n : \mathrm{wt}(v)\text{ even},\ 1\le\mathrm{wt}(v)<d\}\bigr|
<\frac{2^{n-1}-2}{2^{n-k}-2},
$$

where $\mathrm{wt}$ counts nonzero coordinates. The restriction $d\le n$ keeps $1_n$ out of
this set. Under the strict inequality, the low-weight words together meet fewer than $|\varphi|$
duals. Calderbank and Shor give the full-space count in Lemma 3 and invoke the greedy argument
after (28); they do not print the two restricted formulas above.

## Related topics

- [The quantum Singleton bound](../distance-of-a-quantum-code/quantum-singleton-bound.md): the bound $n - k \ge 2(d - 1)$, valid for degenerate codes too.
- [Bounds on code size](../../../InformationTheory/error-correcting-codes/hamming-space-bounds/bounds-on-code-size/README.md): the classical Hamming, Singleton and Gilbert–Varshamov bounds.

## Sources

- A. R. Calderbank and P. W. Shor, [*Good quantum error-correcting codes exist*](https://arxiv.org/abs/quant-ph/9512032v2), Phys. Rev. A 54 (1996), arXiv:quant-ph/9512032v2, §V, pp. 13–15, Lemma 3 and (23)–(26) for the full-space argument, (27)–(28) and the discussion before (29) for its application to weakly self-dual codes.
- D. Gottesman, *Stabilizer codes and quantum error correction*, PhD thesis, California Institute of Technology (1997), arXiv:quant-ph/9705052, Chapter 7.
- J. Preskill, *Lecture Notes for Physics 229: Quantum Information and Computation*, Chapter 7 "Quantum Error Correction" (Caltech, 1998; https://www.preskill.caltech.edu/ph229/notes/chap7.pdf), Sections 7.8 and 7.14.
- D. Gottesman, *An introduction to quantum error correction and fault-tolerant quantum computation*, Proceedings of Symposia in Applied Mathematics 68 (2010), arXiv:0904.2557, Section 2.2.

- [Shor Laflamme A](shor-laflamme-a.md)

- [Shor Laflamme B](shor-laflamme-b.md)
