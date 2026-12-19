# Residuality of the two anchor automata

Let $A=(\Sigma,Q,I,F,\delta)$ be a nondeterministic nominal automaton over equality atoms, with
$\Sigma\ne\varnothing$. Both automata $A_{\mathrm{anc}}$ and $A_{\top}$ from the
[anchor construction](anchor-construction.md) are residual: the language accepted from each state is a
left derivative $w^{-1}L=\{v:wv\in L\}$ of that automaton's language $L$.

## Proof

An anchor for a state is a word after which the set of states reachable from the initial states is
exactly that singleton. Such a word characterizes the state: its left derivative is the state's language.
In both automata the one-letter word $u_q$ anchors the new state $s_q$, and $v_q$ anchors the original
state $q$. In $A_{\top}$, any original letter $a\in\Sigma$ characterizes $\top$.

## Depends on

- [The anchor construction for nominal automata](anchor-construction.md)
- [Nominal automata and residual nominal automata](nominal-automata-and-residual-nominal-automata.md)

## Proof depends on

The witnesses above use only the transitions of the construction and the definition of a derivative.

## Sources

- Joshua Moerman and Matteo Sammartino, [“Residuality and learning for nondeterministic nominal automata”](https://arxiv.org/pdf/1910.11666v7), *Logical Methods in Computer Science* 18(1):29 (2022), §2.4 after Definition 2.7 (anchors), p. 29:6; Construction 5.2, observation (1), p. 29:16.
