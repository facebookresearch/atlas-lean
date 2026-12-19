# Normality of pre-extender components

**Lemma (Steel, §2.1, p. 7).** Let $j : M \to N$ be a nontrivial $\Sigma_0$-elementary embedding, where $M$ is transitive and both $M$ and $N$ are rudimentarily closed. Let $\kappa$ be the critical point of $j$, and let $\kappa < \lambda < j(\kappa)$ with every ordinal below $\lambda$ in the wellfounded part of $N$.

Identify finite sets of ordinals with their increasing enumerations, and write $[\kappa]^n$ for the increasing $n$-tuples from $\kappa$. For each finite $d \subseteq \lambda$, the component derived from $j$ is $E_d = \{x \in M : x \subseteq [\kappa]^{|d|},\ d \in j(x)\}$, with membership in $j(x)$ evaluated in $N$.

Fix a finite $a \subseteq \lambda$, a coordinate $i < |a|$, and a function $f \in M$ with domain $[\kappa]^{|a|}$. Suppose

$$
\{u \in [\kappa]^{|a|} : f(u) \in u(i)\} \in E_a.
$$

Then there is an ordinal $\xi < a(i)$ with the following property. Put $c = a \cup \{\xi\}$, let $r$ be the position of $\xi$ in $c$, and let $s$ list in increasing order the positions in $c$ occupied by elements of $a$. Then

$$
\{v \in [\kappa]^{|c|} : f(v \circ s) = v(r)\} \in E_c.
$$

Steel takes $\xi = j(f)(a)$: the value of the image function at the original index becomes a coordinate of the enlarged index.

## Depends on

- [Transitive set](../../axiomatic-set-theory/transitive-sets-and-von-neumann-ordinals/transitive-set.md)

## Sources

- [J. R. Steel, *An Outline of Inner Model Theory*](https://math.berkeley.edu/~steel/papers/steel1.pdf), author's preprint, October 26, 2006, §2.1: Definition 2.1 and the derived components (p. 6); the normality implication and its witness $j(f)(a)$ (p. 7).
