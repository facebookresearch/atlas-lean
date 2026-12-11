# The three machine constructions in the one-counter coding

To expand the machine construction used in the hardness proofs, give the three total computable injections on machine indices below. Write $L(D)$ for the infinite words accepted by a machine $D$ and $f(U)$ for the image of a language $U$ under a word map $f$.

1. **Turing machine to two counters (Lemma 3.6).** Starting with a nondeterministic Turing machine on infinite input with 1′-acceptance, construct a Büchi two-counter automaton on the same alphabet accepting exactly the same language. This first counter automaton is allowed empty-input transitions. The construction uses the change of acceptance condition credited to Cohen and Gold and the two-counter simulation described before the lemma.
2. **Two counters to eight real-time counters (Lemma 3.7).** For a finite alphabet $\Sigma$ of at least two letters, choose a fresh letter $E$, put $\Gamma=\Sigma\cup\{E\}$, $k=|\Sigma|+2$ and $S=(3k)^3$. Define $\theta_S$ by following the $n$th letter of the input with $S^n$ copies of $E$, starting with $n=1$. From a Büchi two-counter automaton recognizing $U\subseteq\Sigma^\omega$, construct a real-time Büchi eight-counter automaton recognizing $\theta_S(U)\cup(\Gamma^\omega\setminus\theta_S(\Sigma^\omega))$. The proof needs both the simulation on padded words and recognition of words outside the code, followed by effective finite union.
3. **Eight real-time counters to one (Lemma 3.8).** Let $K=2\cdot3\cdot5\cdot7\cdot11\cdot13\cdot17\cdot19$, and take fresh letters $A,B,0,F$. Put $D=\Gamma\cup\{A,B,0\}$ and $Y=D\cup\{F\}$. For $x=x_1x_2\ldots\in\Gamma^\omega$, the code $h_K(x)$ starts with $A0^Kx_1B$; for each $n\geq2$ it continues with the block $0^{K^n}A0^{K^n}x_nB$. The map $\phi_K:D^\omega\to Y^\omega$ inserts $K-1$ copies of $F$ **before** each letter. From a real-time Büchi eight-counter automaton recognizing $V\subseteq\Gamma^\omega$, construct a real-time Büchi one-counter automaton recognizing

    $$
    \phi_K\!\left(h_K(V)\cup(D^\omega\setminus h_K(\Gamma^\omega))\right)
    \;\cup\;\left(Y^\omega\setminus\phi_K(D^\omega)\right).
    $$

    This stage must account for words outside each code: the inner complement is taken **before** applying $\phi_K$, and the outer complement is taken in the full output space.

The index maps in this order are $H_1,H_2,H_3$. The universality and cofiniteness proofs use their composition $H_3\circ H_2\circ H_1$, with $\Sigma=\{a,b\}$.

## Depends on

- [1′-acceptance of infinite words by a Turing machine](one-prime-acceptance-of-infinite-words.md)
- [Büchi counter automata, with and without empty-input moves](real-time-buchi-one-counter-automata.md)

## Proof depends on

None.

## Sources

- Olivier Finkel, [“Highly Undecidable Problems for Infinite Computations”](https://doi.org/10.1051/ita/2009001), *RAIRO – Theoretical Informatics and Applications* 43 (2009), 339–364, Section 3, Lemmas 3.6–3.8 and the constructions immediately preceding them, pp. 345–348; [arXiv:0901.0373v1](https://arxiv.org/abs/0901.0373v1).
- Olivier Finkel, [“Borel ranks and Wadge degrees of context free ω-languages”](https://doi.org/10.1017/S0960129506005597), *Mathematical Structures in Computer Science* 16 (2006), 813–840; [arXiv:0712.1359v1](https://arxiv.org/abs/0712.1359v1), Lemma 7 and the eight-prime construction in the proof of Proposition 13.
