# The ∃∀-theory of finite bipartite graphs is hereditarily undecidable

The set of $\Sigma_2$ sentences, of the form $\exists\forall$, true in all finite bipartite graphs is hereditarily undecidable; already for some finite relational language the $\Sigma_2$ sentences true in all finite structures form a hereditarily undecidable set.

**Bipartite graphs.** A bipartite graph is a structure in the language with unary predicates $\mathrm{Le}$, $\mathrm{Ri}$ and a binary predicate $E$ satisfying $\forall x\,(\mathrm{Le}\,x \leftrightarrow \neg\mathrm{Ri}\,x)$ and $\forall x\,\forall y\,(E\,xy \to \mathrm{Le}\,x \wedge \mathrm{Ri}\,y)$; F-BiGraphs is the class of finite bipartite graphs.

**Theorem (Nies).** In the sense of [hereditarily undecidable theories](interpretability-and-hereditary-undecidability.md):

1. there is a finite relational language $L$ with equality such that the $\Sigma_2$ theory of the class of finite $L$-structures is hereditarily undecidable (Theorem 2.1);
2. $\Sigma_2\text{-}\mathrm{Th}(\text{F-BiGraphs})$ is hereditarily undecidable (Corollary 4.5).

## Depends on

- [Hereditarily undecidable theories of classes of structures](interpretability-and-hereditary-undecidability.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Recursively Inseparable](../recursively-inseparable.md)
- [Relation Symbol](../relation-symbol.md)

## Expansion

- Define a three-register machine with input and output registers: finitely many states $0, \dots, m-1$ with initial state $0$ and halting state $1$, configurations $(\mathrm{state}, \mathrm{input}, \mathrm{output}, r_0, r_1, r_2) \in \mathbb N^6$, and instructions that increment a register, decrement it with floor $0$, or test it for $0$ and branch, each followed by a jump to a state (Nies, 1996, proof of Theorem 2.1).
- Prove that there is a three-register machine $M$ such that the sets $\{k : M(k) = 0\}$ and $\{k : M(k) = 1\}$ of inputs on which $M$ halts with output $0$, respectively $1$, are [recursively inseparable](../recursively-inseparable.md) (used without proof in Nies, 1996, proof of Theorem 2.1).
- Prove that if $U_0, U_1$ are recursively inseparable, $V_0, V_1$ are disjoint and a total recursive $f$ satisfies $f(U_i) \subseteq V_i$ for $i = 0, 1$, then $V_0, V_1$ are recursively inseparable (Nies, 1996, Section 1, fact (2)).
- Prove that a set $U$ of $L$-sentences is [hereditarily undecidable](interpretability-and-hereditary-undecidability.md) if and only if $L\text{-Valid} \cap U$ and the complement of $U$ are recursively inseparable (stated without proof in Nies, 1996, Section 1).
- Define the finite relational language $L$ with equality consisting of unary symbols $\mathrm{Time}, \mathrm{State}, \mathrm{Input}, \mathrm{Output}, \mathrm{Reg}_0, \mathrm{Reg}_1, \mathrm{Reg}_2$, for each of them a binary symbol $f_X$ and a unary symbol $\mathrm{Zero}_X$, and a $7$-ary symbol $R$ (Nies, 1996, proof of Theorem 2.1).
- Define, for a three-register machine $M$ and an input $k$, the $L$-sentence $\gamma_k$ stating that each $f_X$ is a partial injective successor with a unique zero, that the configuration at each step is unique, that the configuration at step $0$ is the initial configuration on input $k$, and that every non-halting configuration at a step $t$ has a successor step carrying the configuration that $M$ computes next (Nies, 1996, proof of Theorem 2.1).
- Define $\varphi_k$ as the $L$-sentence stating that $\gamma_k$ implies that some step carries a halting configuration with output $0$ (Nies, 1996, proof of Theorem 2.1).
- Prove that each $\varphi_k$ is equivalent to a $\Sigma_2$ sentence, computably in $k$ (Nies, 1996, proof of Theorem 2.1).
- Prove that if $M(k) = 0$ then $\varphi_k$ holds in every $L$-structure (Nies, 1996, proof of Theorem 2.1).
- Prove that if $M(k) = 1$ then $\varphi_k$ fails in the finite $L$-structure coding the halting computation of $M$ on input $k$ (Nies, 1996, proof of Theorem 2.1).
- Define, for classes $\mathcal C$ and $\mathcal D$ of structures, that $\mathcal C$ is $\Sigma_k$-elementarily definable in $\mathcal D$: there are $\Sigma_k$ formulas defining a universe, each relation of $\mathcal C$ and the complement of each relation, such that every member of $\mathcal C$ is isomorphic to the structure they define in some member of $\mathcal D$ (Nies, 1996, Section 3).
- Prove that if $\mathcal C$ is $\Sigma_k$-elementarily definable in $\mathcal D$, its language contains equality and $r \ge 2$, $k \ge 1$, and $\Sigma_r\text{-}\mathrm{Th}(\mathcal C)$ is [hereditarily undecidable](interpretability-and-hereditary-undecidability.md), then $\Sigma_{r+k-1}\text{-}\mathrm{Th}(\mathcal D)$ is hereditarily undecidable (Nies, 1996, Transfer Lemma 3.1(i)).
- Define, for a finite structure $A$ in a finite relational language, the undirected graph $G_A$: the elements of $A$ and, for each [relation symbol](../relation-symbol.md) and its complement, the tuples in it are vertices marked by membership in two even cycles of fixed lengths specific to that set, and each tuple vertex is joined to its $i$-th entry by a chain of a fixed length depending on $i$ whose inner vertices carry marker cycles of the relation (Nies, 1996, proof of Theorem 4.2).
- Prove that for every finite relational language $L$ the class of finite $L$-structures is $\Sigma_1$-elementarily definable in the class of finite undirected graphs via $A \mapsto G_A$ (Nies, 1996, proof of Theorem 4.2).
- Prove that the graph $G_A$ can be built as a bipartite graph with the elements of $A$ and the tuple vertices in the left domain (Nies, 1996, proof of Corollary 4.5).
- Prove that the class of finite $L$-structures is $\Sigma_1$-elementarily definable in F-BiGraphs via the bipartite graphs $G_A$ (Nies, 1996, proof of Corollary 4.5).

## Sources

- A. Nies, "Undecidable fragments of elementary theories", *Algebra Universalis* 35(1):8–33, 1996, doi:10.1007/BF01190967; read in the author's open-access copy at <https://www.cs.auckland.ac.nz/~nies/papers/Fragments.pdf>: Section 2 (Theorem 2.1), the definition of bipartite graphs and Corollary 4.5 in Section 4.
