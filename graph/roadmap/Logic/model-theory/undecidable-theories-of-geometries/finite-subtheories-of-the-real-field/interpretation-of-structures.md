# Interpretation of one first-order structure in another

Let $\mathcal{L}_0$ and $\mathcal{L}_1$ be first-order languages, let $A$ be an $\mathcal{L}_1$-structure, and let $B$ be an $\mathcal{L}_0$-structure. An *unnested atomic* $\mathcal{L}_0$-formula is an atomic formula of one of the forms $x_i = x_j$, $x_i = c$ (for a constant symbol $c \in \mathcal{L}_0$), $f(x_{i_1}, \dots, x_{i_n}) = x_j$ (for an $n$-ary function symbol $f \in \mathcal{L}_0$), or $R(x_{i_1}, \dots, x_{i_n})$ (for an $n$-ary relation symbol $R \in \mathcal{L}_0$).

An *interpretation* of $B$ in $A$ consists of:

1. an $\mathcal{L}_1$-formula $\delta(x_1, \dots, x_n)$ for some integer $n \ge 1$;
2. for every unnested atomic $\mathcal{L}_0$-formula $\phi(y_1, \dots, y_m)$, an $\mathcal{L}_1$-formula $\phi'(\bar{x}_1, \dots, \bar{x}_m)$ in which the $\bar{x}_i$ are disjoint $n$-tuples of distinct variables;
3. a surjective function $f : \delta(A^n) \to B$, where $\delta(A^n) = \{\bar{a} \in A^n : A \models \delta(\bar{a})\}$,

such that for every unnested atomic $\mathcal{L}_0$-formula $\phi(y_1, \dots, y_m)$ and all $\bar{a}_1, \dots, \bar{a}_m \in \delta(A^n)$,

$$
B \models \phi(f(\bar{a}_1), \dots, f(\bar{a}_m)) \quad\Longleftrightarrow\quad A \models \phi'(\bar{a}_1, \dots, \bar{a}_m).
$$

The structure $B$ is *interpretable* in $A$ if such an interpretation exists. It is *interpretable in $A$ with parameters* if there exists a subset $S \subseteq A$ such that $B$ is interpretable in the expansion of $A$ to $\mathcal{L}_1(S)$ by constant symbols naming the elements of $S$.

## Depends on

- [Complete theory of a first-order structure](../../../first-order-logic/theory-of-structure.md)

## Proof depends on

None.

## Sources

- B. Tyrrell, *Undecidability in some Field Theories*, DPhil thesis, University of Oxford, March 2023, <https://ora.ox.ac.uk/objects/uuid:3f8d7c47-a54a-4f27-b156-d1116b11b92f/files/d02870w51w>: Appendix A.1, Definitions A.1 and A.2, pp. 108-109 (citing W. Hodges, *Model Theory*, Cambridge University Press, 1993, pp. 58 and 212 (not read; unverified)).
