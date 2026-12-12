# Coding real-time Büchi one-counter automata by two-tape automata

A Büchi transducer can simulate a real-time Büchi one-counter automaton on coded pairs of infinite words and accept every pair outside the code.

Let $\Omega=\{a,b,E,A,B,F,0\}$, let $C$ be a new letter and put $X=(\Omega\cup\{C\})^\omega$.
For $x\in\Omega^\omega$, form $h(x)\in X$ and $\alpha\in X$ by concatenating blocks in order of increasing $n$, starting at $n=1$.
Block $n$ is $C\,0^n\,x(n)$ in $h(x)$ and $C\,0^n$ in $\alpha$, where $0^n$ denotes $n$ copies of the letter $0$ and $x(n)$ is the letter of $x$ at position $n$.
Write $h(S)=\{h(x):x\in S\}$ for $S\subseteq\Omega^\omega$.

Use the effective numberings of real-time Büchi one-counter automata $\mathcal C_z$ over $\Omega$ and Büchi transducers $\mathcal T_j$ over $\Omega\cup\{C\}$ on both tapes.
Let $L(\mathcal C_z)$ be the language accepted by $\mathcal C_z$ and $R(\mathcal T_j)$ the relation accepted by $\mathcal T_j$.
There is a total computable injection $H':\mathbb N\to\mathbb N$ such that for every $z\in\mathbb N$,

$$
R(\mathcal T_{H'(z)}) =
\bigl(h(L(\mathcal C_z))\cup (X\setminus h(\Omega^\omega))\bigr)\times\{\alpha\}
\;\cup\; X\times(X\setminus\{\alpha\}).
$$

## Depends on

- [Real-time Büchi one-counter automata](../../../../omega-automata-and-games/weighted-and-counter-omega-automata/omega-languages-of-one-counter-automata/real-time-buchi-one-counter-automata.md)
- [Infinitary rational relations and ω-rational functions](infinitary-rational-relations-and-omega-rational.md)
- [Total computable functions on coded sets](../../../../degrees-and-hierarchies/many-one-reducible-mk.md), here with domain and codomain $\mathbb N$.

## Proof depends on

Dependencies not recorded.

## Expansion

Separate two recognition problems for Büchi transducers:

- For each $z$, require acceptance of $(h(x),\alpha)$ exactly when $x\in L(\mathcal C_z)$, for every $x\in\Omega^\omega$. Impose no condition on other pairs.
- Recognize exactly $(X\times X)\setminus(h(\Omega^\omega)\times\{\alpha\})$.

Include the effective construction of the union transducer and the injectivity of the map on indices, not just existence of a transducer for each language.

## Sources

- [Olivier Finkel, *Highly Undecidable Problems For Infinite Computations*][finkel2009highly], *RAIRO – Theoretical Informatics and Applications* 43(2), 2009, 339–364. Journal numbering: §3, conventions before Theorem 3.9 (p. 348); §4, Definition 4.1 and the coding on p. 358, Lemmas 4.2–4.3, Proposition 4.4 and Lemma 4.5 (p. 359).
- Olivier Finkel, "On the Accepting Power of 2-Tape Büchi Automata", *STACS 2006*, Lecture Notes in Computer Science 3884, 301–312 (2006), doi:[10.1007/11672142_24](https://doi.org/10.1007/11672142_24); [arXiv:0712.0165v1](https://arxiv.org/abs/0712.0165v1), Lemmas 7–8 for the two constructions named above and the proof of Theorem 9 for their union.

[finkel2009highly]: https://www.numdam.org/item/ITA_2009__43_2_339_0.pdf
