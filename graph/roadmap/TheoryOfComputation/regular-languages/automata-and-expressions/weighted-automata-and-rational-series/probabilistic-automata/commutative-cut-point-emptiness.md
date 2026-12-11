# Non-strict cut-point emptiness for commutative polynomially ambiguous automata

Let $\mathcal A$ be a polynomially ambiguous probabilistic finite automaton over a finite alphabet $\Sigma=\{a_1,\ldots,a_t\}$. Its initial distribution and row-stochastic letter matrices are rational, and its final vector indicates a set of states. Suppose that its letter matrices commute pairwise. Write $f_{\mathcal A}(w)$ for the acceptance probability of the finite word $w$.

**Theorem (Bell, non-strict case).** Given such an automaton and a rational cut-point $\lambda\in[0,1]$, it is undecidable whether the following language is empty:

$$
\{w\in\Sigma^*: f_{\mathcal A}(w)\le\lambda\}.
$$

The problem is also undecidable with $f_{\mathcal A}(w)\ge\lambda$ in place of $f_{\mathcal A}(w)\le\lambda$. Both conclusions hold when the inputs are restricted to the letter monotonic language $a_1^*\cdots a_t^*$. Commutativity makes the acceptance probability depend only on the number of occurrences of each letter, not on their order.

## Depends on

- [Polynomial ambiguity of a probabilistic automaton](polynomial-ambiguity.md)
- [Letter-bounded languages](../../../../undecidable-problems/extended-finite-automata/is-letter-bounded.md)
- [Decidability by multi-stack machines](../../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Undecidability of Hilbert’s tenth problem over the natural numbers, already for nine unknowns](../../../../../NumberTheory/diophantine-equations/undecidable-diophantine-problems-over-the-integers/h10-over-n-with-nine-unknowns.md)
- [A Diophantine zero as a non-strict cut-point](diophantine-cut-point-encoding.md)
- [Parikh vector of a word](../../../../context-free-languages/closure-and-pumping/parikh-images-and-semilinear-sets/parikh-vector.md)

## Sources

- Paul C. Bell, [“Polynomially ambiguous probabilistic automata on restricted languages”](https://doi.org/10.1016/j.jcss.2022.02.002), *Journal of Computer and System Sciences* 127 (2022), 53–65, Theorem 1, first sentence (non-strict case); §§2.2–2.4 and 3.1, equation (12), absorption of the mandatory letter into the initial distribution, and exchange of final and nonfinal states. [Author’s manuscript](https://researchonline.ljmu.ac.uk/id/eprint/16436/1/BellJCSS.pdf); [arXiv:1902.09407v3](https://arxiv.org/abs/1902.09407v3).
