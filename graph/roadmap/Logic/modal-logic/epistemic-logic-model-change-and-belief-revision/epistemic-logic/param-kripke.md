# Parameterized Kripke structure

Let $S$ be a type of states and $AP$ a finite type of
atomic propositions. A parameterized Kripke structure assigns to each state $s$ a size
$|s| \in \mathbb{N}$, the number of agents in $s$; it gives each agent $i < |s|$ a labelling
$L_i(s) \subseteq AP$, the propositions of agent $i$ true at $s$, and an indistinguishability
relation $s \to_i s'$, read "at $s$, agent $i$ considers $s'$ possible", which relates only
states of equal size and is reflexive: $s \to_i s$ for every $i < |s|$. It is an epistemic model
with worlds $S$, agents $\mathbb{N}$ and atoms $AP \times \mathbb{N}$, the atom $(p, i)$ true at
$s$ when $p \in L_i(s)$, and it has at least one state.

## Sources

- introduced here, for the parameterized Kripke structures of D. Stan and A. W. Lin, *Regular model checking approach to knowledge reasoning over parameterized systems*, AAMAS 2021, 1254–1262, Definition 3.1 (numbering of arXiv:2102.04361v3, the version read), which are defined there with possibly no states.
