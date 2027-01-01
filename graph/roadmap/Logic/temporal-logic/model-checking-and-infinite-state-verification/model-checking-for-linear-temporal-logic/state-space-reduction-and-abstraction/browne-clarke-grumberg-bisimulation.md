# Browne–Clarke–Grumberg characterization of $\mathrm{CTL}^*$ by bisimulation

Over a fixed finite set of atomic propositions, two finite Kripke structures satisfy the same CTL star formulas exactly when they are bisimilar, the same holds for CTL, and divergence-sensitive stuttering bisimilarity characterizes equivalence under CTL star without next.

**Theorem (Browne, Clarke and Grumberg, 1988).** Fix a finite set $AP$ of atomic propositions. Let $M, M'$ be finite Kripke structures over $AP$ with total transition relations and $s, s'$ states. (i) $s$ and $s'$ satisfy the same $\mathrm{CTL}^*$ formulas over $AP$ iff they satisfy the same CTL formulas over $AP$ iff they are bisimilar. (ii) For every finite $M$ and state $s$ there is a CTL formula $F_{M,s}$ over $AP$ such that for every finite Kripke structure $M'$ over $AP$ and state $s'$, $M', s' \models F_{M,s}$ iff $s'$ is bisimilar to $s$. (iii) $s$ and $s'$ satisfy the same formulas of $\mathrm{CTL}^*$ without the next-time operator iff they are stuttering bisimilar in the divergence-sensitive sense of the paper: related states carry the same labels, every step from one is matched by a finite sequence of steps from the other through related states, and an infinite path staying within the class of one state is matched by an infinite path staying within the class of the other.

## Expansion

Bisimilar states satisfy the same $\mathrm{CTL}^*$ formulas by induction on formulas, with path formulas handled by matching paths step by step. Conversely, on finite structures the relation of satisfying the same CTL formulas is a bisimulation, because for any two non-bisimilar successors a distinguishing formula exists and finitely many distinguishing formulas can be conjoined. For the characteristic formula, conjunctions of distinguishing formulas give for each bisimilarity class $c$ of states of $M$ a CTL formula $\delta_c$ that is true in $M$ exactly at the states of $c$. The formula $F_{M,s}$ says that $\delta_c$ is true for the class $c$ of $s$, and that at every reachable state (operator $\mathbf{A}\mathbf{G}$) some $\delta_c$ is true, and whenever $\delta_c$ is true, the following holds: the atoms are those of the states in $c$, every successor satisfies $\delta_{c'}$ for some class $c'$ that $c$ can reach in one step, and each such class $c'$ is met by some successor. Relating the reachable states of $M'$ that satisfy $\delta_c$ to the states in $c$ then gives a bisimulation. The finiteness of $AP$ is needed for (ii), where the atoms of a class have to be listed, but not for (i): with infinitely many atoms, a finite formula mentions only finitely many of them, and changing a fresh atom at a one-state self-loop preserves the formula but destroys bisimilarity. For the next-free case, the divergence clause is needed because $\mathbf{E}\mathbf{G}$ formulas observe infinite stuttering.

Key unstated prerequisites needed before this node is ready for formalization:

- Bisimulation and divergence-sensitive stuttering bisimulation on finite Kripke structures
- Distinguishing formulas and characteristic formulas over a finite set of atoms

## Depends on

- [Kripke structures with initial states](../../../temporal-specification/kripke-structures-with-initial-states.md)

## Proof depends on

- [Bisimulation preserves CTL* and simulation preserves ACTL*](../../../temporal-specification/bisimulation-preserves-ctl-and-simulation.md)
- [The Hennessy–Milner theorem](../../../../../ComputerScience/process-calculi/hennessy-milner-logic/hennessy-milner-theorem.md)

## Sources

- M. C. Browne, E. M. Clarke and O. Grumberg, "Characterizing finite Kripke structures in propositional temporal logic", Theoretical Computer Science 59(1–2) (1988), 115–131, [doi:10.1016/0304-3975(88)90098-9](https://doi.org/10.1016/0304-3975%2888%2990098-9) (main theorems).
