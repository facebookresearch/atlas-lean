# Compatibility of pre-extender components

**Lemma (Steel, §2.1, p. 7).** Let $j : M \to N$ be a nontrivial $\Sigma_0$-elementary embedding, where $M$ is transitive and both $M$ and $N$ are rudimentarily closed. Let $\kappa$ be the critical point of $j$, and let $\kappa < \lambda < j(\kappa)$ with every ordinal below $\lambda$ in the wellfounded part of $N$.

Identify finite sets of ordinals with their increasing enumerations, and write $[\kappa]^n$ for the increasing $n$-tuples from $\kappa$. For each finite $d \subseteq \lambda$, the component derived from $j$ is $E_d = \{x \in M : x \subseteq [\kappa]^{|d|},\ d \in j(x)\}$, with membership in $j(x)$ evaluated in $N$.

Let $a \subseteq c$ be finite subsets of $\lambda$, and let $s$ list in increasing order the positions in $c$ occupied by elements of $a$. For $x \in M$ with $x \subseteq [\kappa]^{|a|}$, define

$$
x^{ac} = \{u \in [\kappa]^{|c|} : u \circ s \in x\}.
$$

Then $x \in E_a$ if and only if $x^{ac} \in E_c$. In other words, the two components give the same decision when the test on the larger index ignores the added coordinates.

## Depends on

- [Transitive set](../../axiomatic-set-theory/transitive-sets-and-von-neumann-ordinals/transitive-set.md)

## Sources

- [J. R. Steel, *An Outline of Inner Model Theory*](https://math.berkeley.edu/~steel/papers/steel1.pdf), author's preprint, October 26, 2006, §2.1: Definition 2.1 and the derived components (p. 6); coordinate pullback and the compatibility equivalence (p. 7).
