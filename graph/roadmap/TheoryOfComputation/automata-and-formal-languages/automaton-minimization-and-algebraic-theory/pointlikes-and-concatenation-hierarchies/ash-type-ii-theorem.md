# Ash's type II theorem

The elements of a finite monoid that relate to the identity under every relational morphism into a finite group form the least submonoid closed under weak conjugation, so this type II submonoid is computable.

**Theorem (Ash, 1991).** Let $M$ be a finite monoid. A *relational morphism* $\tau : M \to G$ into a group $G$ is a relation with $\tau(m) \ne \emptyset$, $1 \in \tau(1)$ and $\tau(m)\tau(n) \subseteq \tau(mn)$ for all $m, n$. The *type II submonoid* $K_G(M)$ is the set of $m \in M$ with $1 \in \tau(m)$ for every relational morphism $\tau$ from $M$ into a finite group. Call $\bar a \in M$ a weak inverse of $a$ if $\bar a a \bar a = \bar a$. Let $D(M)$ be the least submonoid of $M$ such that $a x \bar a \in D(M)$ and $\bar a x a \in D(M)$ whenever $x \in D(M)$, $a \in M$ and $\bar a$ is a weak inverse of $a$. Then $K_G(M) = D(M)$; in particular $K_G(M)$ is computable from the multiplication table of $M$.

## Expansion

The inclusion $D(M) \subseteq K_G(M)$ is elementary. Fix a relational morphism $\tau$ into a finite group $G$. First, $1 \in \tau(1)$, and if $1 \in \tau(x)$ and $1 \in \tau(y)$ then $1 = 1 \cdot 1 \in \tau(x)\tau(y) \subseteq \tau(xy)$. For weak conjugation, let $\bar a a \bar a = \bar a$, take any $g \in \tau(a)$ and any $h \in \tau(\bar a)$. For every $j \ge 0$ one has $\bar a (a \bar a)^j = \bar a$, hence

$$
h (g h)^j \in \tau(\bar a)\big(\tau(a)\tau(\bar a)\big)^j \subseteq \tau\big(\bar a (a \bar a)^j\big) = \tau(\bar a).
$$

Taking $j = \operatorname{ord}(gh) - 1$, where $\operatorname{ord}$ is the order in $G$, gives $h (gh)^{-1} = g^{-1} \in \tau(\bar a)$. This shows only that every $g \in \tau(a)$ has its inverse in $\tau(\bar a)$, not that arbitrary related values are mutually inverse, and that suffices: if $1 \in \tau(x)$, then $g \cdot 1 \cdot g^{-1} = 1 \in \tau(a)\tau(x)\tau(\bar a) \subseteq \tau(a x \bar a)$ and $g^{-1} \cdot 1 \cdot g = 1 \in \tau(\bar a)\tau(x)\tau(a) \subseteq \tau(\bar a x a)$. So $K_G(M)$ is a submonoid closed under weak conjugation, and it contains $D(M)$ by minimality.

The reverse inclusion $K_G(M) \subseteq D(M)$, known as Rhodes's type II conjecture, is established directly by Ash's type II theorem (Ash, 1991). In Ash's framework, for a finite directed multigraph $\Gamma = (V, E)$ with edges $e : u \to v$ labelled by $m_e \in M$, a labelling is *inevitable* if for every finite group $G$ and every relational morphism $\tau : M \to G$ there exist edge labels $g_e \in \tau(m_e)$ and a vertex potential $\phi : V \to G$ such that $\phi(u)\, g_e = \phi(v)$ for every edge $e : u \to v$ (equivalently, after adjoining a formal inverse edge $e^{-1} : v \to u$ labelled $g_e^{-1}$ for every $e \in E$, the product of group labels along every closed walk in the completed graph is $1$). For the graph with one vertex $u$ and one loop $e : u \to u$ labelled $m$, the potential condition $\phi(u)\, g_e = \phi(u)$ reduces to $g_e = 1$, so that labelling is inevitable if and only if $m \in K_G(M)$. Ash proves the type II equality $K_G(M) = D(M)$ by constructing, for any element outside $D(M)$ (and more generally in his inevitable-graphs method), a finite group and relational morphism separating it from $1$. Since $D(M)$ is obtained by closing $\{1\}$ under finitely many operations in the finite monoid $M$, it is computable from the multiplication table; Ribes and Zalesskii's product theorem for profinite groups gives an independent proof of the equality.

Key unstated prerequisites needed before this node is ready for formalization:

- Relational morphisms of finite monoids into groups and the definition of the type II submonoid $K_G(M)$.
- Weak inverses, weak conjugation and the closure $D(M)$, computed by saturation in the finite monoid $M$.
- Ash's finite-group separation construction establishing the reverse inclusion $K_G(M) \subseteq D(M)$ (Ash, 1991).

## Depends on

None.

## Proof depends on

None.

## Sources

- C. J. Ash, "Inevitable graphs: a proof of the type II conjecture and some related decision procedures", *International Journal of Algebra and Computation* 1 (1991), 127–146, [https://doi.org/10.1142/S0218196791000079](https://doi.org/10.1142/S0218196791000079) (main theorem: the type II conjecture via inevitable labelled graphs).
