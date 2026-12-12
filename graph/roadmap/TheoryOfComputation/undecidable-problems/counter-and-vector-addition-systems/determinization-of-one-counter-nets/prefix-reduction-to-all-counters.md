# A fresh initial letter reduces zero-determinizability to all-counter determinizability

Let $A$ be a one-counter net over $\Sigma$ with initial state $s_0$. Choose a fresh letter $\#$ and write $\Sigma'=\Sigma\cup\{\#\}$. Construct $B$ by retaining $A$ and adding a new, nonaccepting initial state and a new accepting state $q_{\mathrm{all}}$. From the new initial state, a $\#$-transition of effect $0$ leads to $s_0$, and a $\#$-transition of effect $-1$ leads to $q_{\mathrm{all}}$. The latter state has a loop of effect $0$ on every letter of $\Sigma'$. These are the only added transitions.

Then $A$ is $0$-determinizable if and only if $B$ is $\forall$-determinizable. At counter zero, $\mathcal L(B,0)=\{\#w:w\in\mathcal L(A,0)\}$; for every initial counter $c\ge1$, $\mathcal L(B,c)=\{\#w:w\in(\Sigma')^*\}$.

## Depends on

- [Determinization notions for one-counter nets](determinization-notions-for-one-counter-nets.md)

## Proof depends on

None.

## Sources

- Shaull Almagor and Asaf Yeshurun, [*Determinization of One-Counter Nets*](https://doi.org/10.4230/LIPIcs.CONCUR.2022.18), CONCUR 2022, §4.2, proof of Theorem 7 and Figure 2, p. 18:7.
