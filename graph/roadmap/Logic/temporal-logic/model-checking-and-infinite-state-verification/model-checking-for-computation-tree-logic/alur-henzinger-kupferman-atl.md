# Alur–Henzinger–Kupferman alternating-time temporal logic

Alternating-time temporal logic, whose path quantifiers range over the strategies of coalitions in concurrent game structures, has a model-checking problem solvable in time linear in both the structure and the formula.

**Theorem (Alur, Henzinger and Kupferman, 2002).** A concurrent game structure has finitely many players $\Sigma$, a finite set of states, at each state a nonempty finite set of moves per player, and a transition function mapping each move vector to a successor. ATL formulas use the coalition quantifier $\langle\!\langle A \rangle\!\rangle$ for $A \subseteq \Sigma$ applied to $\mathbf X \varphi$, $\mathbf G \varphi$ and $\varphi \, \mathbf U \, \psi$, with $\langle\!\langle A \rangle\!\rangle \theta$ holding when the players in $A$ have a joint strategy enforcing $\theta$ against all behaviours of the other players. The ATL model-checking problem is solvable in time $O(m \cdot \ell)$, where $m$ is the number of transitions of the structure and $\ell$ the length of the formula, and it is $\mathrm{PTIME}$-complete. Model checking ATL$^*$, which allows arbitrary LTL path formulas under coalition quantifiers, is $\mathrm{2EXPTIME}$-complete.

## Expansion

For ATL each coalition operator is computed by a fixed-point iteration of the controllable predecessor operator, which returns the states from which $A$ can force the next state into a given set; with appropriate bookkeeping every transition is visited a bounded number of times, giving linear time. For ATL$^*$, the path formula is translated into a deterministic Rabin automaton of doubly exponential size, and solving the product Rabin game yields the bound; hardness follows from LTL realizability.

Key unstated prerequisites needed before this node is ready for formalization:

- Concurrent game structures and the controllable predecessor operator
- Determinization of LTL path formulas into Rabin automata and solution of Rabin games

## Depends on

None.

## Proof depends on

- [Safra–Piterman determinization of Büchi automata: state bound](../../../../TheoryOfComputation/omega-automata-and-games/parity-automata/safra-piterman-determinization-of-b-chi-automata/safra-piterman-wanted.md)

## Sources

- R. Alur, T. A. Henzinger and O. Kupferman, "Alternating-time temporal logic", Journal of the ACM 49(5) (2002), 672–713, [doi:10.1145/585265.585270](https://doi.org/10.1145/585265.585270) (main theorems).
