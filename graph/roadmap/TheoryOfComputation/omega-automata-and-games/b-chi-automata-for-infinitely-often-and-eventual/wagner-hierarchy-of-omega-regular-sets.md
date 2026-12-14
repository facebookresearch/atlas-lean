# Wagner's hierarchy of omega-regular languages

Under continuous reductions, the omega-regular languages over an alphabet with at least two letters form a hierarchy of height omega to the omega, in which each level is one self-dual degree or one pair of dual degrees, and the degree of a language given by a deterministic Muller automaton is computable.

**Theorem (Wagner, 1979).** Let $\Sigma$ be a finite alphabet with $|\Sigma| \ge 2$, and give $\Sigma^{\omega}$ the product topology. For $L, L' \subseteq \Sigma^{\omega}$ write $L \le_W L'$ (*Wadge reducibility*) if there is a continuous $f : \Sigma^{\omega} \to \Sigma^{\omega}$ with $L = f^{-1}(L')$, write $L \equiv_W L'$ if $L \le_W L' \le_W L$, and call the $\equiv_W$-class $[L]$ the *degree* of $L$; write $L^{c} = \Sigma^{\omega} \setminus L$, and call $L$ *self-dual* if $L \equiv_W L^{c}$. Restricted to $\omega$-regular languages $L, L' \subseteq \Sigma^{\omega}$:

- (a) $L \le_W L'$ or $L' \le_W L^{c}$ (Wadge's lemma);
- (b) $\le_W$ is well-founded, and incomparable degrees come only in pairs $\{[L], [L^{c}]\}$ with $L$ not self-dual; hence, identifying each non-self-dual degree with the degree of the complement, the degrees are linearly ordered into *levels*, each level consisting either of one self-dual degree or of one pair $\{[L], [L^{c}]\}$ of non-self-dual degrees;
- (c) the levels, ordered by $\le_W$, form a well-order of order type $\omega^{\omega}$; so to each $\omega$-regular $L$ is attached its *rank*, the ordinal $\rho(L) \lt \omega^{\omega}$ giving the order type of the set of levels strictly below that of $L$, and every ordinal below $\omega^{\omega}$ is the rank of some $\omega$-regular language over $\Sigma$;
- (d) given a deterministic Muller automaton for $L$, one can compute invariants that determine the degree of $L$; in particular $\rho(L)$ is computable, it is decidable whether $L$ is self-dual, and $L \le_W L'$ is decidable from deterministic Muller automata for $L$ and $L'$.

For $|\Sigma| = 1$ the hypothesis fails essentially: $\Sigma^{\omega}$ is a single point, and the only languages are $\emptyset$ and $\Sigma^{\omega}$.

## Expansion

Wagner analyses a deterministic Muller automaton (every $\omega$-regular language has one, by McNaughton's theorem) through its *loops*, the realizable sets of states visited infinitely often, each accepting or rejecting according to the table. The key invariants are the maximal lengths of chains of loops $S_1 \subsetneq S_2 \subsetneq \cdots$ alternating between accepting and rejecting (Wagner's chains), and how such maximal chains are arranged when several strongly connected components can be visited one after another (superchains), together with which kind of loop starts the chains. These finitely many integers determine an ordinal below $\omega^{\omega}$ in Cantor normal form and the self-duality type, and they are computable from the automaton. One shows by explicit continuous reductions that languages with the same invariants are Wadge equivalent, and by Wadge games, whose determinacy for these Borel sets yields (a), that larger invariants give strictly harder languages; realizing every combination of invariants by suitable automata over two letters gives height exactly $\omega^{\omega}$.

Key unstated prerequisites needed before this node is ready for formalization:

- Wadge reducibility, Wadge games and their determinacy for Borel (in particular $\omega$-regular) sets, giving Wadge's lemma and well-foundedness
- Deterministic Muller automata, their loops, and McNaughton's theorem
- Wagner's chain and superchain invariants and their computability from a deterministic Muller automaton
- Ordinals below $\omega^{\omega}$ in Cantor normal form, and the correspondence between invariants, ranks and self-duality

## Depends on

- [Rabin automaton](../rabin-and-streett-automata/rabin.md)

## Proof depends on

- [Rabin automaton](../rabin-and-streett-automata/rabin.md)
- [McNaughton's theorem](../rabin-and-streett-automata/mc-naughton-wanted.md)

## Sources

- K. Wagner, "On ω-regular sets", *Information and Control* 43 (1979), 123–177, [https://doi.org/10.1016/S0019-9958(79)90653-3](https://doi.org/10.1016/S0019-9958(79)90653-3) (main theorems: the Wadge hierarchy of $\omega$-regular sets has height $\omega^{\omega}$ and degrees are computable from deterministic Muller automata).
