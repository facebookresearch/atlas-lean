# Indexed counter grammars with R-mode derivations

An *indexed counter grammar* $G = (N \cup \{S\}, T, P, S)$ consists of disjoint finite sets $N$ of nonterminals and $T$ of terminals, an initial nonterminal $S \notin N \cup T$, and a finite set $P$ of productions. The counter is written with a bottom marker $\#$ and a counter symbol $\gamma$, neither in $N \cup T$; let $I = \{\gamma, \#\}$. In the productions below, $u_1, \ldots, u_{n+1}$ are terminal words, $B_1, \ldots, B_n \in N$, the $\beta_i$ are words over $I$, and $n \ge 0$. The productions have the following forms, named as in the source:

- (S1) $S \to A\#$ with $A \in N$, and (S2) $S \to \varepsilon$;
- (T1) $A g \to u_1 B_1 \beta_1 \cdots u_n B_n \beta_n u_{n+1}$ with $A \in N$ and $g$ either $\gamma$ or empty;
- (T2) $A \# \to u_1 B_1 \beta_1 \# u_2 B_2 \beta_2 \cdots u_n B_n \beta_n u_{n+1}$ with $A \in N$ and $n \ge 1$, where $\#$ occurs once, after $\beta_1$.

A sentential form is a word of terminals and of nonterminals each followed by a word over $I$. In *R-mode*, a derivation step rewrites the leftmost nonterminal, and $S$ is rewritten by (S1) or (S2). A (T1) rule $A g \to \Theta$ applies only when the counter word after $A$ is $\gamma^k\#$, with $k \ge 1$ if $g = \gamma$; if $g = \gamma$, one $\gamma$ is removed. The remaining counter word $\omega$ is appended to the counter word of the first nonterminal of the new sentential form: the first nonterminal of $\Theta$ if $\Theta$ has one, and otherwise the next nonterminal after the rewritten position. If no nonterminal is left, $\omega$ is discarded. So a single global counter is passed on rather than copied to every nonterminal. A (T2) rule $A\# \to \Theta$ applies when the counter word after $A$ is just $\#$, and replaces $A\#$ by $\Theta$. The language $L_R(G)$ is the set of terminal words derivable from $S$.

## Depends on

None.

## Sources

- Luisa Herrmann and Richard Mörbitz, "Global one-counter tree automata", *Theoretical Computer Science* 1071, 2026, article 115840, doi:[10.1016/j.tcs.2026.115840](https://doi.org/10.1016/j.tcs.2026.115840) (not read; unverified); read in [arXiv:2406.15090v1](https://arxiv.org/abs/2406.15090v1) (CC BY 4.0), whose numbering is used: Appendix C.1, pp. 20–21, the definition and the R-mode semantics; the condition $n \ge 1$ for (T2) is read off the display of (T2) on p. 20. The source takes them from Duske, Middendorf and Parchmann (below), Section 5, and its footnote 3 corrects the form of (T2) productions given there.
- J. Duske, M. Middendorf and R. Parchmann, *Indexed counter languages*, RAIRO – Theoretical Informatics and Applications 26(1), 1992, pp. 93–113, doi:[10.1051/ita/1992260100931](https://doi.org/10.1051/ita/1992260100931), Section 5 (not read; unverified): the origin of the definition according to the first source (Section 5.1, p. 10, and Appendix C.1, p. 20).
