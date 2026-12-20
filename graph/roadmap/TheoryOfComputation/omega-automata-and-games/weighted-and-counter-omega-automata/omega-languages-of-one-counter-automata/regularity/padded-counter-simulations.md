# Coding Turing machine languages by counter automata

Fix $\Sigma=\{a,b\}$, $\Gamma=\Sigma\cup\{E\}$, $\Delta=\Gamma\cup\{A,B,0\}$ and $\Omega=\Delta\cup\{F\}$, where the added letters are distinct and new. For an infinite word $x$, write $x_i$ for its $i$th letter, starting at $i=1$. Finkel uses three word maps:

- For $S=(3(|\Sigma|+2))^3$, the map $\theta_S:\Sigma^\omega\to\Gamma^\omega$ puts a block of $S^i$ copies of $E$ immediately after $x_i$.
- For $K=2\cdot3\cdot5\cdot7\cdot11\cdot13\cdot17\cdot19$, the map $h_K:\Gamma^\omega\to\Delta^\omega$ starts with $A0^Kx_1$. For each $i\ge2$, it then appends $B0^{K^i}A0^{K^i}x_i$.
- The map $\phi_K:\Delta^\omega\to\Omega^\omega$ inserts $K-1$ copies of $F$ immediately before every letter.

Let $M_z$ be the nondeterministic Turing machine of index $z$ over $\Sigma$ with $1'$-acceptance. Write $f[X]$ for the image of a language $X$ under a word map $f$, and set

$$
V_z=\theta_S[L(M_z)]\cup\bigl(\Gamma^\omega\setminus\theta_S[\Sigma^\omega]\bigr).
$$

There is a total computable injection $H:\mathbb N\to\mathbb N$ such that for every $z\in\mathbb N$, the real-time Büchi one-counter automaton $\mathcal C_{H(z)}$ over $\Omega$ accepts exactly

$$
\phi_K\!\left[h_K[V_z]\cup\bigl(\Delta^\omega\setminus h_K[\Gamma^\omega]\bigr)\right]
\;\cup\;\bigl(\Omega^\omega\setminus\phi_K[\Delta^\omega]\bigr).
$$

## Depends on

- [Turing machine acceptance of type $1'$](one-prime-acceptance.md)
- [Büchi counter automata and real time](../real-time-buchi-one-counter-automata.md)

## Proof depends on

None.

## Expansion

Separate the three index transformations whose composition is $H$: simulation by a Büchi two-counter automaton with the same language (Lemma 3.6), real-time eight-counter simulation accepting $V_z$ (Lemma 3.7), and real-time one-counter simulation with the $h_K$ and $\phi_K$ paddings (Lemma 3.8). Each needs its own input and output machine models, language identity and injectivity statement.

## Sources

- Olivier Finkel, [“Highly Undecidable Problems for Infinite Computations”](https://www.numdam.org/item/ITA_2009__43_2_339_0.pdf), *RAIRO – Theoretical Informatics and Applications* **43** (2009), 339–364, pp. 347–349, Lemmas 3.6–3.8, the conventions after Lemma 3.8 and the two language identities in the proof of Theorem 3.9.
