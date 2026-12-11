# Cut-point emptiness on bounded binary inputs

Consider a polynomially ambiguous probabilistic finite automaton $\mathcal A$ over a two-letter alphabet, with rational transition probabilities and initial distribution. The two letter matrices need not commute. Write $f_{\mathcal A}(w)$ for the acceptance probability of $w$.

**Theorem (Bell).** For each comparison $R\in\{{>},{\ge}\}$, there is no algorithm that, given such an automaton, a rational cut-point $\lambda\in[0,1]$ and a bounded expression $L=u_0^*\cdots u_t^*$ specified by nonempty binary words $u_0,\ldots,u_t$, decides whether

$$
\{w\in L : f_{\mathcal A}(w)\mathrel R\lambda\}=\varnothing.
$$

Bell’s reduction uses the binary letters $y,z$ and the codewords $u_i=z^i y z^{t+1-i}$ for $0\le i\le t$. The factors in the bounded expression are words, not necessarily single letters.

## Depends on

- [Polynomial ambiguity of a probabilistic automaton](polynomial-ambiguity.md)
- [Bounded and letter monotonic input languages](bounded-and-letter-monotonic-inputs.md)
- [Decidability by multi-stack machines](../../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Cut-point emptiness for commutative polynomially ambiguous automata](commutative-cut-point-emptiness.md)
- [The two-letter block encoding in Bell’s reduction](binary-block-encoding.md)

## Sources

- Paul C. Bell, [“Polynomially ambiguous probabilistic automata on restricted languages”](https://doi.org/10.1016/j.jcss.2022.02.002), *Journal of Computer and System Sciences* 127 (2022), 53–65, Theorem 1, second sentence; §2.2 and the final part of §3.1, “Binary alphabets and bounded languages.” [Author’s manuscript](https://researchonline.ljmu.ac.uk/id/eprint/16436/1/BellJCSS.pdf); [arXiv:1902.09407v3](https://arxiv.org/abs/1902.09407v3).
