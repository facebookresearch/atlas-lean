# Qualitative Büchi and co-Büchi languages

Let $Q$ be a finite state set, $\Sigma$ a finite alphabet, $\rho$ an initial distribution and $\delta(q,a)$ a distribution on $Q$ for every state $q$ and letter $a$. For $w\in\Sigma^\omega$, write $\mathbb P_w$ for the induced measure on runs $r=(q_i)_{i\ge0}$. A designated subset $F\subseteq Q$ gives two run events:

$$
B_F=\{r:\forall n\;\exists i\ge n,\ q_i\in F\},\qquad C_F=\{r:\exists n\;\forall i\ge n,\ q_i\in F\}.
$$

Büchi acceptance requires visiting $F$ infinitely often; co-Büchi acceptance requires eventually staying in $F$. For either event $E$, the **positive language** consists of the words $w$ for which $\mathbb P_w(E)>0$, and the **almost-sure language** of the words $w$ for which $\mathbb P_w(E)=1$. Thus acceptance is tested on the set of runs over a *fixed* word, not by taking a probability distribution on input words.

## Depends on

- [Run measure on an infinite word](probabilistic-run-measure.md)
- [Büchi acceptance condition](../emptiness-of-b-chi-automata/mem-language-iff.md)
- [Co-Büchi objective](../imperfect-information-and-multiplayer-games/partial-observation-games/plays-strategies-and-winning/co-buchi.md)

## Proof depends on

None.

## Sources

- C. Baier, M. Größer and N. Bertrand, [“Probabilistic ω-Automata”](https://doi.org/10.1145/2108242.2108243), *J. ACM* 59(1), 2012, §3.1 (word measure and qualitative semantics), §3.2 (Büchi event), and Corollary 8.2 and its proof (eventually staying in $F$ on a total automaton).
- K. Chatterjee, L. Doyen and T. A. Henzinger, [“Probabilistic Weighted Automata”](https://doi.org/10.1007/978-3-642-04081-8_17), CONCUR 2009, §2 (Boolean Büchi and co-Büchi cases).
