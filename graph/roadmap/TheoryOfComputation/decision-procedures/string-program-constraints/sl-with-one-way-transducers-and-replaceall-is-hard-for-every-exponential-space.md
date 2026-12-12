# Path feasibility with one-way transducers and replaceAll is hard for every level of exponential space

Already for loop-free string programs whose only operations are one-way finite transducers and replaceAll with regular patterns, with assertions given by recognisable relations, path feasibility is hard for $n$-fold exponential space for every $n \ge 1$.

Let $\Sigma$ be a finite alphabet. A (nondeterministic) *one-way finite transducer* (FT) over $\Sigma$ is a tuple $T = (Q, q_0, F, \delta)$ of a finite set $Q$ of states, an initial state $q_0 \in Q$, a set $F \subseteq Q$ of final states and a finite set $\delta \subseteq Q \times \Sigma \times Q \times \Sigma^*$ of transitions. A run of $T$ on $a_1 \cdots a_n \in \Sigma^*$ is a sequence of transitions $(p_{j-1}, a_j, p_j, u_j) \in \delta$, $j = 1, \dots, n$, with $p_0 = q_0$; it is accepting if $p_n \in F$, and its output is then $u_1 \cdots u_n$. $T$ defines the relation of the pairs (input, output of an accepting run). Each transition reads exactly one letter, unlike the transitions of the transducers of [rational relations and transducers](../../regular-languages/automata-and-expressions/rational-relations-and-transductions/rational-relations-and-transducers.md), which may read any word, the empty word included; so an FT relates the empty input only to the empty output, and only when $q_0 \in F$.

For a natural number $k$ put $\exp_0(k) = k$ and $\exp_{j+1}(k) = 2^{\exp_j(k)}$. For $n \ge 1$, $n$-EXPSPACE is the class of decision problems decided by a deterministic Turing machine that uses at most $\exp_n(p(m))$ tape cells on every input of length $m$, for some polynomial $p$; for $n = 1$ this is [EXPSPACE](../../complexity-classes/time-and-space-complexity-classes/expspace.md). Let $\mathrm{SL}[\mathrm{FT}, \mathrm{replaceAll}]$ be the fragment of [the string constraint language SL](string-constraint-language-sl.md) whose assignments all have the form $y := T(x)$, which assigns to $y$ an output of an FT $T$ on $x$, or $z := \mathrm{replaceAll}_e(x, y)$, with a regular expression $e$ such that $\varepsilon \notin L(e)$ and a variable replacement $y$; its assertions are recognisable relations given by representations.

For every $n \ge 1$, the path feasibility problem of $\mathrm{SL}[\mathrm{FT}, \mathrm{replaceAll}]$ is $n$-EXPSPACE-hard under polynomial-time many-one reductions.

## Depends on

- [The string constraint language SL](string-constraint-language-sl.md)
- [The class EXPSPACE](../../complexity-classes/time-and-space-complexity-classes/expspace.md)

## Proof depends on

None.

## Informally uses

- [Path feasibility with two-way transducers is hard for every level of exponential space](sl-with-two-way-transducers-is-hard-for-every-exponential-space.md)

## Remarks

The source's claims beyond the statement above. The source gives this case as an adaptation of the reduction for two-way transducers: "The same proof strategy can be used for FTs+replaceAll. The 2FTs used in the proof above proceed by running completely over the word and producing some output, then silently moving back to the beginning of the word. An arbitrary number of passes are made in this way. We can simulate this behaviour using FTs and replaceAll." (Section 4.2, after Proposition 4.7) and "The proof can easily be adapted to the case of FTs replaceAll using the simulation described in Section 4.2." (Appendix A). It also states: "Note that an FT over $\Sigma$ is a 2FT such that $\delta \subseteq Q \times \Sigma \times \{1\} \times Q \times \Sigma^*$, with the two endmarkers $\triangleright$, $\triangleleft$ omitted." (Section 4.1, after Definition 4.3; two-way finite transducers are defined on [two-way finite transducers](two-way-finite-transducers.md).)

## Sources

- T. Chen, M. Hague, A. W. Lin, P. Rümmer and Z. Wu, "Decision procedures for path feasibility of string-manipulating programs with complex operations", Proceedings of the ACM on Programming Languages 3 (POPL), Article 49, 2019, doi:[10.1145/3290362](https://doi.org/10.1145/3290362); full version arXiv:1811.03167v1, <https://arxiv.org/abs/1811.03167v1>: Definition 2.3 (finite transducers, runs, outputs and transductions), Section 2 ("Computational Complexity"), Section 4.2 (the fragments $\mathrm{SL}[O]$), Proposition 4.7 with the simulation after its sketch, and the opening paragraph of Appendix A.
