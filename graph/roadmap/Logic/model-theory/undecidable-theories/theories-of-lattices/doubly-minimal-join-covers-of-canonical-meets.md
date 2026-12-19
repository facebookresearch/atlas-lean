# The doubly minimal join covers of a canonical meet in a free lattice are its joinand sets

In a free lattice, the nontrivial doubly minimal join covers of a canonical proper meet below no generator are exactly the sets of joinands of its meetands.

A *join cover* of an element $p$ of a lattice is a finite set $A$ with $p \le \bigvee A$; it is *nontrivial* if $p$ is below none of its members, *minimal* if $p \le \bigvee B$ with $B$ refining $A$ (every element of $B$ below some element of $A$) implies $A \subseteq B$, and *doubly minimal* if moreover $p \le \bigvee B \le \bigvee A$ nontrivially implies $\bigvee B = \bigvee A$. Write $p \mathrel{E} q$ if $p \neq q$ and $q$ lies in a doubly minimal join cover of $p$.

**Lemma (Nation and Paolini).** Let $\mathbf F$ be a free lattice and let $t=\bigwedge_{i=1}^k\bigvee_{j=1}^{m_i} t_{ij}$ be in canonical form, a proper meet below no generator. The nontrivial doubly minimal join covers of $t$ are precisely the sets $\{t_{i1},\ldots,t_{i m_i}\}$ for $1\le i\le k$; that is, the elements $u$ with $t \mathrel{E} u$ are precisely the $t_{ij}$. In particular $\{u \in F \mid t \mathrel{E} u\}$ is finite.

## Depends on

- [Free lattices](free-lattices.md)
- [Complete theory of a first-order structure](../../../first-order-logic/theory-of-structure.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

None.

## Expansion

The source states this lemma without a proof of its own, with the relation $E$ of Freese, Ježek and Nation's monograph *Free Lattices* (page 45). A good expansion links the canonical-form and minimal-cover results from the monograph (Lemmas 1.18 and 3.11, cited in §3 of the paper) and explains how they give the joinand sets. The relation $E$ excludes the singleton $\{t\}$; the cover claim here concerns nontrivial covers.

## Sources

- J. B. Nation and G. Paolini, "Elementary properties of free lattices III: Undecidability of the full theory", *Proceedings of the American Mathematical Society* 154(11):4893–4901, 2026, doi:10.1090/proc/17766; read as arXiv:2511.13149v1, <https://arxiv.org/abs/2511.13149v1>: Section 3 (join covers, the relation $E$, Lemma 3.1 and Lemma 3.2).
- R. Freese, J. Ježek and J. B. Nation, *Free Lattices*, Mathematical Surveys and Monographs 42, American Mathematical Society, 1995, as cited by the first source for the relation $E$.
