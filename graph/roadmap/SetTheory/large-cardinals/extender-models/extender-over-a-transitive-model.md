# Extenders and their ultrapowers

An extender is a coherent system of ultrafilters that together generate one elementary embedding. The extender derived from an embedding can capture significantly more of the embedding's strength than the normal measure derived from it, and coherent sequences of extenders are the building blocks of the fine-structural inner models $L[\vec E]$.

Finite sets of ordinals are identified with their increasing enumerations, $[\lambda]^{<\omega}$ is the set of finite subsets of $\lambda$, and for a finite set $a$, $[\kappa]^{|a|}$ is the set of $|a|$-element subsets of $\kappa$.

**Definition.** Let $\kappa < \lambda$ and let $M$ be transitive and rudimentarily closed. A set $E$ is a *$(\kappa, \lambda)$ extender over $M$* if there is a nontrivial $\Sigma_0$-elementary embedding $j : M \to N$, with $N$ transitive and rudimentarily closed, such that $\kappa = \operatorname{crit}(j)$, $\lambda < j(\kappa)$, and

$$
E = \{\, (a, x) : a \in [\lambda]^{<\omega},\ x \subseteq [\kappa]^{|a|},\ x \in M,\ a \in j(x) \,\}.
$$

Then $E$ is *derived from* $j$, and $\operatorname{crit}(E) = \kappa$, $\operatorname{lh}(E) = \lambda$. If transitivity of $N$ is weakened to $\lambda \subseteq \operatorname{wfp}(N)$, the wellfounded part of $N$, then $E$ is a *$(\kappa, \lambda)$ pre-extender*.

**Components and ultrapower.** For a pre-extender $E$ and $a \in [\lambda]^{<\omega}$, $E_a = \{ x : (a, x) \in E \}$ is an $M$-$\kappa$-complete nonprincipal ultrafilter on the field of sets $\mathcal P([\kappa]^{|a|}) \cap M$. For $a \subseteq c$ in $[\lambda]^{<\omega}$, let $s$ enumerate $\{ i : c(i) \in a \}$ increasingly, put $x^{ac} = \{ u \in [\kappa]^{|c|} : u \circ s \in x \}$, and for $f$ with domain $[\kappa]^{|a|}$ put $f^{ac}(u) = f(u \circ s)$. On pairs $(a, f)$ with $f \in M$ and $\operatorname{dom}(f) = [\kappa]^{|a|}$ set

$$
(a, f) \sim (b, g) \iff \{ u : f^{a, a\cup b}(u) = g^{b, a \cup b}(u) \} \in E_{a \cup b},
$$

and define $[a, f] \mathrel{\tilde\in} [b, g]$ likewise with $\in$. The classes $[a, f]$ with $\tilde\in$ form the *ultrapower* $\operatorname{Ult}(M, E)$, its wellfounded part identified with its transitive collapse. If $M$ satisfies the axiom of choice, Łoś's theorem holds for $\Sigma_0$ formulas. The canonical map $i^M_E(x) = [\{0\}, c_x]$, with $c_x$ constant with value $x$, is then $\Sigma_1$-elementary. Moreover $[a, \mathrm{id}] = a$, $x \in E_a \iff a \in i^M_E(x)$, and $[a, f] = i^M_E(f)(a)$, so $E$ is derived from $i^M_E$. If $E$ is derived from $j : M \to N$, then $k([a, f]) = j(f)(a)$ defines $k : \operatorname{Ult}(M,E) \to N$ with $k \circ i^M_E = j$ and $k \restriction \lambda = \mathrm{id}$.

**Generators and support.** For $\xi \le \lambda$, $\xi$ is a *generator* of $E$ if $\xi \neq [a, f]$ for all $f \in M$ and $a \subseteq \xi$. The least generator is $\kappa$. The *support* of $E$ is $\nu(E) = \sup\big( (\kappa^+)^M \cup \{ \xi + 1 : \xi \text{ a generator of } E \}\big)$. A normal measure derived from $j$ is, in this language, the $(\kappa, \kappa+1)$ extender derived from $j$.

## Depends on

- [Transitive set](../../axiomatic-set-theory/transitive-sets-and-von-neumann-ordinals/transitive-set.md)

## Proof depends on

None.

## Expansion

The definition also uses notions that have no page yet. A good expansion adds them and links them under `## Depends on`:

- rudimentary functions and rudimentarily closed sets (required of $M$ and $N$; Steel's outline uses them without defining them);
- $\Sigma_0$-elementary embeddings between transitive rudimentarily closed structures, and the critical point $\operatorname{crit}(j)$ of such an embedding;
- the wellfounded part $\operatorname{wfp}(N)$ of a possibly illfounded structure, used for pre-extenders and for $\operatorname{Ult}(M, E)$.

## Remarks

- See also on main: [Normal ultrafilter](../measures-and-ultrapowers/normal-ultrafilter.md).
- See also on main: [Ultrapowers of the universe by measures](../measures-and-ultrapowers/ultrapowers-of-the-universe.md).

## Sources

- [J. R. Steel, *An Outline of Inner Model Theory*, author's preprint dated October 26, 2006](https://math.berkeley.edu/~steel/papers/steel1.pdf): §2.1, Definition 2.1 and the construction of Ult(M, E) with compatibility, normality, Łoś's theorem for Σ₀ formulas, the factor map and generators (pp. 6–8); Definition 2.2 and the remarks after it on what an extender captures (p. 9); §2, the opening paragraph on models of the form L[E] (p. 6). Published in M. Foreman and A. Kanamori (eds.), *Handbook of Set Theory*, Springer, 2010, pp. 1595–1684, [doi:10.1007/978-1-4020-5764-9_20](https://doi.org/10.1007/978-1-4020-5764-9_20); numbering and pages were checked in the preprint only.
