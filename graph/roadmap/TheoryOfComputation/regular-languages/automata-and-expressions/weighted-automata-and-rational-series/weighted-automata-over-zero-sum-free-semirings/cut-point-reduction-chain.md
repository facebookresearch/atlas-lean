# The labeled Markov chain for the cut-point emptiness reduction

Let $\mathcal A=\langle Q,\Sigma,M,F\rangle$ be a rational probabilistic automaton over $\Sigma=\{a,b\}$ with start state $q_s\notin F$. Construct a labeled Markov chain $\langle Q',\Sigma',\delta,F'\rangle$ with

$$
Q'=Q\uplus\{s,s',s'',s_0,t\},\qquad
\Sigma'=\{a,b,\mathrm{acc},\mathrm{rej},\vdash\},\qquad F'=\{t\},
$$

where $\uplus$ denotes disjoint union. Its transition weights are as follows:

- For $x\in\{a,b\}$ and $q,q'\in Q$, set $\delta(x)(q,q')=M(x)(q,q')/4$.
- For $q\in F$, set $\delta(\mathrm{acc})(q,q_s)=1/2$. For $q\in Q\setminus F$, set $\delta(\mathrm{rej})(q,t)=1/2$.
- From $s_0$, each of $a,b,\mathrm{acc}$ loops to $s_0$ with weight $1/4$; $\mathrm{rej}$ leads to $t$ with weight $1/4$.
- On $\vdash$, state $s$ goes to $s_0$ and $q_s$ with weight $1/2$ each; $s'$ goes to $s_0$ with weight $1$; $s''$ goes to $s_0$ with weight $99/100$ and to $q_s$ with weight $1/100$.

Every unspecified transition has weight zero. The construction is given for a two-letter alphabet; the procedure generalizes to arbitrary alphabets.

## Depends on

- [Probabilistic automata and cut-point languages](../probabilistic-automata-and-cut-point-languages.md)
- [Labeled Markov chains on finite words](labeled-markov-chain-on-finite-words.md)

## Sources

- D. Chistikov, S. Kiefer, A. S. Murawski and D. Purser, [“The Big-O Problem”](https://arxiv.org/pdf/2007.07694v6), *Logical Methods in Computer Science* 18(1):40 (2022), Construction 4.5, pp. 40:10–40:11; the transition-list convention following Definition 2.1, p. 40:5.
