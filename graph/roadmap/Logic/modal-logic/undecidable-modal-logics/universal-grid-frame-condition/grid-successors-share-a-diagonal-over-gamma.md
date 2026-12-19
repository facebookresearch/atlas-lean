# Horizontal and vertical successors share a diagonal successor over Γ

**Lemma (Michaliszyn, Otop and Witkowski, Section 3, pp. 145–146, square argument before Fact 6).** Let $(W,R,V)$ be a [Kripke model](../../kripke-semantics/kripke-model.md) whose frame satisfies the [degree-guarded grid sentence $\Gamma$](degree-guarded-grid-sentence.md) and in which the [modal grid formula $\tau$](modal-grid-formula-tau.md) holds at every world. For $i,j\in\{0,1,2\}$, write $i'=(i+1)\bmod 3$ and $j'=(j+1)\bmod 3$. A world has a label when the corresponding propositional letter is true there. If $x$ has label $P_{ij}$ and has successors $h$ and $v$ with labels $P_{i'j}$ and $P_{ij'}$, respectively, then there is a world $z$ with label $P_{i'j'}$ such that $hRz$ and $vRz$.

## Proof

Clause (ii) of $\tau$ gives $x$ an auxiliary successor $u$ labeled $A_{ij}$. Clause (iii) gives $u$ a successor $z$ labeled $P_{i'j'}$ and three successors labeled $E^0_{ij}$, $E^1_{ij}$ and $E^2_{ij}$. These four successors are distinct by clause (i), which allows only one grid label per world. The successors $h$ and $v$ of $x$ are distinct for the same reason. Clause (ii) also gives $z$ two distinct successors with the required horizontal and vertical labels. Thus $x$, $u$ and $z$ have at least two, four and two distinct successors, respectively. Apply $\Gamma$ to the edges $xRh$, $xRu$ and $uRz$ to obtain $hRz$. Apply it again with $v$ in place of $h$, using the same $u$ and $z$, to obtain $vRz$.

## Depends on

- [Kripke model](../../kripke-semantics/kripke-model.md)
- [The degree-guarded grid sentence Γ](degree-guarded-grid-sentence.md)
- [The modal grid formula τ](modal-grid-formula-tau.md)

## Sources

- J. Michaliszyn, J. Otop and P. Witkowski, "Satisfiability vs. Finite Satisfiability in Elementary Modal Logics", in *Proceedings of the Third International Symposium on Games, Automata, Logics and Formal Verification (GandALF 2012)*, Electronic Proceedings in Theoretical Computer Science 96, 2012, pp. 141–154, <https://doi.org/10.4204/EPTCS.96.11>; Section 3, pp. 145–146, definition of $\Gamma$, clauses (i)–(iii) of $\tau$, and the square-completion argument immediately before the domino encoding and Fact 6.
