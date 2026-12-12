# R-mode languages of indexed counter grammars

An indexed counter grammar has a finite terminal alphabet $T$, a disjoint finite set $N$ of nonterminals, a fresh start symbol $S$, and a finite set of productions. There are two distinct index symbols, neither terminal nor nonterminal: a counting symbol $\gamma$ and a bottom marker $\#$. Write $\varepsilon$ for the empty word. In the R-mode convention of Herrmann and Mörbitz the production forms are as follows:

- A start rule is $S\to A\#$, with $A\in N$, or $S\to\varepsilon$.
- A rule $Ag\to\Theta$, with $A\in N$ and $g\in\{\varepsilon,\gamma\}$, has a right-hand side made of terminals and occurrences $B\gamma^k$, with $B\in N$ and $k\geq0$.
- A bottom rule has left-hand side $A\#$. In its right-hand side the bottom marker follows the index word of the first new nonterminal, not the index word of each new nonterminal. In the notation of the source its form is $A\#\to u_1 B_1\beta_1\#u_2 B_2\beta_2\cdots u_n B_n\beta_n u_{n+1}$, with terminal blocks $u_i\in T^*$ and $\beta_i\in\{\gamma\}^*$.

A step rewrites the **leftmost** nonterminal. For $Ag\to\Theta$, write the sentential form as $wAg\omega\Phi$, where $w$ is terminal and $\omega\in\{\gamma\}^*\#$ is the remaining index word. Replace $Ag\omega$ by $\Theta$ and append $\omega$ to the index word of the first nonterminal in **the whole continuation** $\Theta\Phi$. If there is none, only the terminal word remains. A bottom rule $A\#\to\Theta$ rewrites $wA\#\Phi$ to $w\Theta\Phi$. Thus the same counter can pass to a nonterminal that was already waiting to the right; it is not copied to every child. The R-mode language $L_R(G)$ is the set of terminal words derivable from $S$ in finitely many such steps, including the empty word when derivable.

## Depends on

None.

## Proof depends on

None.

## Sources

- L. Herrmann and R. Mörbitz, [“Global one-counter tree automata”](https://doi.org/10.1016/j.tcs.2026.115840), *Theoretical Computer Science* 1071 (2026), 115840. [arXiv:2406.15090v1](https://arxiv.org/abs/2406.15090v1), Appendix C.1, pp. 20–21, rules (S1), (S2), (T1), (T2) and footnote 3 (the single bottom marker in the R-mode convention).
- J. Duske, M. Middendorf and R. Parchmann, [“Indexed counter languages”](https://doi.org/10.1051/ita/1992260100931), *RAIRO – Theoretical Informatics and Applications* 26 (1992), 93–113, Definition 2.3 and §5, pp. 110–111 (the leftmost R-mode operation).
