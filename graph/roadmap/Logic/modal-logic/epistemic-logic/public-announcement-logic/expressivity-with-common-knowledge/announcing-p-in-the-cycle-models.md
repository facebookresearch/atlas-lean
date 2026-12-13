# Where q stays reachable after announcing p in the cycle models

For every even positive integer $n$, the [epistemic formula](../../formula.md) $\neg[p!]C_{\{A,B\}}\neg q$ holds in the [cycle model $C_n$](cycle-models-with-alternating-agents.md) exactly at the worlds $a_i$ with $2n + 2 \le i \le 5n$, under [satisfaction](../../sat.md) of epistemic formulas, where $\neg$ is [negation](../../not.md). In particular it fails at $a_{n+1}$ and holds at $a_{3n+1}$.

The page assumes that the source's public announcement $[\mathit{Pub}\ p]$ is the announcement $[p!]$ of epistemic formulas, whose satisfaction relativizes to the worlds where $p$ holds, and that $\Box^*_{A,B}$ is $C_{\{A,B\}}$.

## Remarks

The source states: "We will look at the sentence $\langle \mathit{Pub}\ p\rangle\Diamond^*_{A,B}q$, belonging to the language $\mathcal L_1(\Sigma_{\mathrm{pub}})$, and aim to evaluate in each of the models $C_n$. (Without abbreviations, this sentence would be $\neg[\mathit{Pub}\ p]\Box^*_{A,B}\neg q$.)" (p. 112), then "To save on notation, let us write $D_n$ for the model $C_n \otimes (\Sigma_{\mathrm{pub}}, \mathit{Pub}, \boldsymbol p)$." and "It now follows that $[\![\langle \mathit{Pub}\ p\rangle\Diamond^*_{A,B}q]\!]_{C_n} = \{a_i : (a_i, \mathit{Pub}) \in D_n\ \&\ (a_i, \mathit{Pub}) \in [\![\Diamond^*_{A,B}q]\!]_{D_n}\} = \{a_i : 2n + 2 \le i \le 5n\}$" and "The analysis above shows that $a_{n+1}$ does not belong to $[\![\langle \mathit{Pub}\ p\rangle\Diamond^*_{A,B}q]\!]_{C_n}$, but $a_{3n+1}$ does belong to it." (p. 112).

The source's claims beyond the statement above. "The intuition is that after we relativize the original cycle to $p$ by deleting $a_1$ and $a_{2n+1}$, there is no path from $a_{n+1}$ to $a_{4n+1}$. But even after we make the deletion, there is a path from $a_{3n+1}$ to $a_{4n+1}$, and this is why $a_{3n+1}$ satisfies the sentence $\langle \mathit{Pub}\ p\rangle\Diamond^*_{A,B}q$." (p. 112).

The source evaluates the sentence through the update product with the action signature of public announcements; the page adds the reading of $[\mathit{Pub}\ p]$ as $[p!]$ and of $\Box^*_{A,B}$ as $C_{\{A,B\}}$.

## Depends on

- [The cycle models with alternating agents](cycle-models-with-alternating-agents.md)
- [Epistemic formulas](../../formula.md)
- [Negation of epistemic formulas](../../not.md)
- [Satisfaction in an epistemic model](../../sat.md)

## Proof depends on

None.

## Sources

- A. Baltag, L. S. Moss and S. Solecki, "Logics for Epistemic Actions: Completeness, Decidability, Expressivity", *Logics* 1(2):97–147, 2023, [doi:10.3390/logics1020006](https://doi.org/10.3390/logics1020006), which its authors intended as the journal version of their TARK 1998 paper; read in the publisher's open-access PDF as revised on 27 June 2023, whose result and page numbers are used: Section 3.2, p. 112, the evaluation of the sentence in $C_n$.
