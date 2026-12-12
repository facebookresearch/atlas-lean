# Four reductions from one-counter languages to infinitary rational relations

A single map on machine indices preserves and reflects universality, cofiniteness, inclusion and equality.

Let $\Omega=\{a,b,E,A,B,F,0\}$ and $X=(\Omega\cup\{C\})^\omega$, where $C\notin\Omega$.
Use the effective numberings of real-time Büchi one-counter automata over $\Omega$ and Büchi transducers over $\Omega\cup\{C\}$ on both tapes.
Write $L_z\subseteq\Omega^\omega$ for the language of the automaton with index $z$ and $R_j\subseteq X\times X$ for the relation of the transducer with index $j$.

There is a total computable injection $f:\mathbb N\to\mathbb N$ such that for all $y,z\in\mathbb N$,

$$
\begin{aligned}
L_z=\Omega^\omega &\iff R_{f(z)}=X\times X,\\
\Omega^\omega\setminus L_z\text{ is finite} &\iff (X\times X)\setminus R_{f(z)}\text{ is finite},\\
L_y\subseteq L_z &\iff R_{f(y)}\subseteq R_{f(z)},\\
L_y=L_z &\iff R_{f(y)}=R_{f(z)}.
\end{aligned}
$$

## Depends on

- [Real-time Büchi one-counter automata](../../../../omega-automata-and-games/weighted-and-counter-omega-automata/omega-languages-of-one-counter-automata/real-time-buchi-one-counter-automata.md)
- [Infinitary rational relations and ω-rational functions](infinitary-rational-relations-and-omega-rational.md)
- [Total computable functions on coded sets](../../../../degrees-and-hierarchies/many-one-reducible-mk.md), here with domain and codomain $\mathbb N$.

## Proof depends on

- [Coding real-time Büchi one-counter automata by two-tape automata](one-counter-transducer-coding.md)

## Proof sketch

Let $f$ be the map $H'$ of the linked coding, with its $h$ and $\alpha$. The complement of $R_{f(z)}$ is $\{(h(x),\alpha):x\in\Omega^\omega\setminus L_z\}$, and $h$ is injective because of the separators $C$. So the complement of $R_{f(z)}$ is empty, or finite, exactly when that of $L_z$ is, and inclusions and equalities of the languages and of the relations correspond.

## Sources

- [Olivier Finkel, *Highly Undecidable Problems For Infinite Computations*][finkel2009highly], *RAIRO – Theoretical Informatics and Applications* 43(2), 2009, 339–364. Journal numbering: §4, Lemma 4.5 (p. 359) and the four equivalences in the proof of Theorem 4.6 (p. 360).

[finkel2009highly]: https://www.numdam.org/item/ITA_2009__43_2_339_0.pdf
