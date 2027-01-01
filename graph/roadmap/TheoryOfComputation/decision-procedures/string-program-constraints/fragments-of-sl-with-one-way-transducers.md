# Fragments of SL with one-way transducers

One-way finite transducers that read one letter per step, their functional ones, replaceAll with a constant replacement word and length assertions pick out the fragments $\mathrm{SL}[O]$ of the loop-free string-program language $\mathrm{SL}$ whose path feasibility is studied in the pages that depend on this one.

Let $\Sigma$ be a finite alphabet.

- A *finite transducer* (FT) over $\Sigma$ is a tuple $T = (\Sigma, Q, q_0, F, \delta)$ with $Q$ a finite set of states, $q_0 \in Q$ the initial state, $F \subseteq Q$ the final states and $\delta \subseteq Q \times \Sigma \times Q \times \Sigma^*$ a finite set of transitions $(q, a, q', w)$: in state $q$, read the letter $a$, go to $q'$ and emit the word $w$. A *run* of $T$ on a word $a_1 \cdots a_n$ is a sequence of pairs $(q_1, w_1), \dots, (q_n, w_n) \in Q \times \Sigma^*$ with $(q_{j-1}, a_j, q_j, w_j) \in \delta$ for every $j \in \{1, \dots, n\}$; it is *accepting* if $q_n \in F$ (for the empty word, if $q_0 \in F$), and then $w_1 \cdots w_n$ is its *output*. The relation $\mathcal{T}(T)$ consists of the pairs (input, output of an accepting run). The *size* $|T|$ is the sum of the sizes $|w| + 1$ of the transitions $(q, a, q', w)$.
- An FT is *functional* (an FFT) if $\mathcal{T}(T)$ is a function, that is, every input has at most one output.
- $\mathrm{sreplaceAll}$ is the special case of the replaceAll function $\mathrm{replaceAll}_e(x, y)$ of the [language $\mathrm{SL}$](string-constraint-language-sl.md) in which the replacement is a constant word $u \in \Sigma^*$: the unary operation $x \mapsto \mathrm{replaceAll}_e(x, u)$, where $e$ is a regular expression with $\varepsilon \notin L(e)$ and $\mathrm{replaceAll}$ is the [leftmost-longest replaceAll](leftmost-longest-replaceall.md).
- For a set $O$ of operations among the concatenation $\circ$, $\mathrm{replaceAll}$, $\mathrm{sreplaceAll}$, $\mathrm{reverse}$, FT and FFT (the last two for assignments $y := T(x)$ with $T$ an FT, respectively an FFT), $\mathrm{SL}[O]$ is the fragment of $\mathrm{SL}$ whose assignments use only operations of $O$; its assertions are still recognisable relations. Its *path feasibility* is that of [symbolic executions](backward-propagation-decides-path-feasibility.md).
- A *length assertion* is $\mathrm{assert}(a_1 t_1 + \dots + a_n t_n \le d)$ with integer constants $a_1, \dots, a_n, d$ written in binary, where each term $t_i$ is an integer variable ranging over $\mathbb{N}$, a length $|x|$ of a string variable $x$, or the number $|x|_a$ of occurrences of a letter $a \in \Sigma$ in $x$. $\mathrm{SL}[O]$ *extended with length assertions* also allows these assertions; path feasibility then asks for words for the input variables and natural numbers for the integer variables under which every assertion holds; the source does not spell this out.

Differences from the usual notions. An FT here reads exactly one letter of the input at each transition, while a transducer of [rational relations and transducers](../../automata-and-formal-languages/regular-languages-and-finite-automata/rational-relations-and-transductions/part-01/rational-relations-and-transducers.md) may read any word of $\Sigma^*$, the empty word included. In the source the FTs are the special case of the two-way transducers of $\mathrm{SL}$ with every transition of direction $1$ and the end-markers omitted. A replaceAll whose pattern may denote the empty word is not in $\mathrm{SL}$.

## Depends on

- [The string constraint language SL](string-constraint-language-sl.md)
- [Backward propagation decides path feasibility](backward-propagation-decides-path-feasibility.md)
- [Leftmost-longest replaceAll](leftmost-longest-replaceall.md)
- [Rational relations and transducers](../../automata-and-formal-languages/regular-languages-and-finite-automata/rational-relations-and-transductions/part-01/rational-relations-and-transducers.md)

## Proof depends on

None.

## Sources

- T. Chen, M. Hague, A. W. Lin, P. Rümmer and Z. Wu, "Decision procedures for path feasibility of string-manipulating programs with complex operations", Proceedings of the ACM on Programming Languages 3 (POPL), Article 49, 2019, doi:[10.1145/3290362](https://doi.org/10.1145/3290362); full version arXiv:1811.03167v1, <https://arxiv.org/abs/1811.03167v1>: Definition 2.3 (finite transducers, runs, outputs, size, functional transducers), Section 4.1 (the requirement $\varepsilon \notin L(e)$), Section 4.2 (the grammar (4), the notation $\mathrm{SL}[O]$, sreplaceAll, and the remark that an FT is a two-way transducer with $\delta \subseteq Q \times \Sigma \times \{1\} \times Q \times \Sigma^*$ and no end-markers), the opening of Section 5 (the two fragments) and Definition 5.8 (length assertions).
