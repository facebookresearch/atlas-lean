# Non-strict cut-point emptiness on bounded binary inputs

Let $\mathcal A$ be a polynomially ambiguous probabilistic finite automaton over a two-letter alphabet, with rational transition probabilities and initial distribution. Its two letter matrices need not commute. Write $f_{\mathcal A}(w)$ for the acceptance probability of $w$.

**Theorem (Bell, non-strict case).** Given such an automaton, a rational cut-point $\lambda\in[0,1]$ and nonempty binary words $c_0,\ldots,c_{t-1}$ specifying the bounded input language $L=c_0^*\cdots c_{t-1}^*$, it is undecidable whether

$$
\{w\in L : f_{\mathcal A}(w)\le\lambda\}=\varnothing.
$$

The problem is also undecidable with $f_{\mathcal A}(w)\ge\lambda$ in place of $f_{\mathcal A}(w)\le\lambda$. In the two-letter encoding, the compulsory first letter of the Diophantine construction has already been read into the initial distribution. With the $t$ remaining letters renumbered from $0$, their codewords are $c_i=z^i y z^{t-i}$ for $0\le i<t$. Only these codewords are starred.

## Depends on

- [Polynomial ambiguity of a probabilistic automaton](polynomial-ambiguity.md)
- [Bounded languages](../../../../np-completeness/strings-and-puzzles/grammars-and-regular-expressions/is-bounded.md)
- [Decidability by multi-stack machines](../../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Non-strict cut-point emptiness for commutative polynomially ambiguous automata](commutative-cut-point-emptiness.md)
- [The two-letter block encoding in Bell’s reduction](binary-block-encoding.md)

## Sources

- Paul C. Bell, [“Polynomially ambiguous probabilistic automata on restricted languages”](https://doi.org/10.1016/j.jcss.2022.02.002), *Journal of Computer and System Sciences* 127 (2022), 53–65, Theorem 1, second sentence (non-strict case); §2.2 and §3.1, absorption of the first letter after equation (12) and “Binary alphabets and bounded languages.” [Author’s manuscript](https://researchonline.ljmu.ac.uk/id/eprint/16436/1/BellJCSS.pdf); [arXiv:1902.09407v3](https://arxiv.org/abs/1902.09407v3).
