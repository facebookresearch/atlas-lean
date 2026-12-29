# Embedding countably infinite existentially-finitely-covered substructures

Let $\mathcal{L}$ be a countable first-order language, let $\mathcal{A}$ and $\mathcal{B}$ be $\mathcal{L}$-structures, and let $\mathcal{A}'$ be a countably infinite $\mathcal{L}$-substructure of $\mathcal{A}$ (with underlying domain $A'$). Suppose that:

1. $\mathcal{B} \models \operatorname{Th}_\exists(\mathcal{A})$ (every existential $\mathcal{L}$-sentence true in $\mathcal{A}$ is true in $\mathcal{B}$); and
2. for every $a \in A'$, there exists a parameter-free existential $\mathcal{L}$-formula $\theta(x)$ in one free variable such that $\mathcal{A} \models \theta(a)$ and both solution sets $\theta(\mathcal{A}) = \{c \in A \mid \mathcal{A} \models \theta(c)\}$ and $\theta(\mathcal{B}) = \{d \in B \mid \mathcal{B} \models \theta(d)\}$ are finite (not necessarily of equal cardinality).

Then there exists an $\mathcal{L}$-embedding of $\mathcal{A}'$ into $\mathcal{B}$.

## Depends on

- [Complete theory of a first-order structure](../../../first-order-logic/theory-of-structure.md)

## Proof depends on

- [Kőnig's lemma for inverse systems](../../../../ComputerScience/process-calculi/csp-semantic-models/konig-s-lemma-for-inverse-systems.md): yields an infinite coherent sequence $(b_0, b_1, \dots)$ from the nonempty finite sets $T_n \subseteq B^{n+1}$ of tuples satisfying the first $n + 1$ existential constraints under coordinate projection (Krapp 2024 uses the finite-branching tree form of Kőnig's lemma, p. 909)

## Sources

- L. S. Krapp, "Embedding the prime model of real exponentiation into o-minimal exponential fields", *Bulletin of the London Mathematical Society* 56(3) (2024), 907–913, doi:10.1112/blms.12972 (<https://kops.uni-konstanz.de/handle/123456789/68933>): §2, Theorem 2.1, p. 909.
