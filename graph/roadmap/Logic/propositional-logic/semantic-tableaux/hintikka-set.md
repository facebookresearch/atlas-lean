# Hintikka set

A set $H$ of propositional formulas, over any set of atoms and built as for [propositional semantic tableaux](propositional-semantic-tableau.md), is a *Hintikka set* if

1. there is no propositional variable $P$ with $P \in H$ and $\neg P \in H$;
2. $\bot \notin H$ and $\neg\top \notin H$;
3. if $\neg\neg F \in H$, then $F \in H$;
4. if $\alpha \in H$, then $\alpha_1 \in H$ and $\alpha_2 \in H$;
5. if $\beta \in H$, then $\beta_1 \in H$ or $\beta_2 \in H$,

where the formulas $\alpha$ and $\beta$ are those to which the rule table of [propositional semantic tableaux](propositional-semantic-tableau.md) assigns an $\alpha$ rule with conclusions $\alpha_1, \alpha_2$, or a $\beta$ rule with conclusions $\beta_1, \beta_2$.

## Sources

- U. Waldmann, *Automated Reasoning*, lecture notes, Max Planck Institute for Informatics, winter semester 2019/20, <https://rg1-teaching.mpi-inf.mpg.de/autrea-ws19/script.pdf>, Section 3.18, the definition of Hintikka sets, p. 98.
