# Homomorphisms, conjugacy and entropy of cellular automata

Cellular automata are compared as dynamical systems by continuous maps between their configuration spaces that intertwine their global maps, and their complexity is measured by the growth rate of the patterns in their space–time diagrams.

**One- and two-sided automata.** Let $\mathbb M = \mathbb N$ or $\mathbb M = \mathbb Z$, let $d \ge 1$ and let $A$ be a finite alphabet. Configurations are the elements of $A^{\mathbb M^d}$, with the product topology, and the shift maps $\sigma_u$, for $u \in \mathbb M^d$, are given by $\sigma_u(c)_v = c_{u+v}$. A *cellular automaton* on $A^{\mathbb M^d}$ is a continuous map $F : A^{\mathbb M^d} \to A^{\mathbb M^d}$ that commutes with every $\sigma_u$. A finite set $D \subseteq \mathbb M^d$ and a map $f : A^D \to A$ with $F(c)_u = f\bigl(\sigma_u(c)|_D\bigr)$ for all $c$ and $u$ are a *neighborhood* and a *local rule* of $F$. The automaton is *one-sided* when $\mathbb M = \mathbb N$ and *two-sided* when $\mathbb M = \mathbb Z$. A number $r$ with $D \subseteq [-r, r]^d$ is a *radius* of $F$. The automaton is *reversible* if some cellular automaton $G$ satisfies $F G = G F = \mathrm{id}$. As for [cellular automata on $\mathbb Z^d$](../cellular-automata-on-z-d.md), algorithms receive an automaton as its alphabet, a neighborhood $D$ and the table of a local rule $f$.

**Homomorphisms.** Let $F$ be a cellular automaton on $A^{\mathbb M^d}$ and $G$ one on $B^{\mathbb M^d}$. A *homomorphism* from $(A^{\mathbb M^d}, F)$ to $(B^{\mathbb M^d}, G)$ is a continuous map $H : A^{\mathbb M^d} \to B^{\mathbb M^d}$ with $H F = G H$. A surjective homomorphism is a *factor map*, and then $(B^{\mathbb M^d}, G)$ is a *factor* of $(A^{\mathbb M^d}, F)$. An injective homomorphism is an *embedding* of $(A^{\mathbb M^d}, F)$ into $(B^{\mathbb M^d}, G)$, and then $(A^{\mathbb M^d}, F)$ is a *subsystem* of $(B^{\mathbb M^d}, G)$. A bijective homomorphism is a *conjugacy*, and then the two automata are *conjugate*. A homomorphism that also commutes with all the shift maps is *strong*; the strong versions of factors, subsystems and conjugacy are defined by asking for a strong homomorphism.

**Entropy.** The *space–time diagrams* of $F$ are the sequences $(s^{(i)})_{i \in \mathbb N}$ of configurations with $s^{(i+1)} = F(s^{(i)})$ for all $i$. For $n, t \in \mathbb N$, with $C_n = [0, n)^d$, let $R_F(n, t)$ be the set of patterns on $C_n \times [0, t)$ that occur in space–time diagrams of $F$, that is, the set of the families $\bigl(s^{(i)}|_{C_n}\bigr)_{i < t}$ for the space–time diagrams $(s^{(i)})$. The *topological entropy* of $F$ is

$$
h\bigl(A^{\mathbb M^d}, F\bigr) = \lim_{n \to \infty} \lim_{t \to \infty} \frac{1}{t} \log_2 \lvert R_F(n, t) \rvert .
$$

The *direct product* of $F$ and $G$ is the automaton $F \times G$ on $A^{\mathbb M^d} \times B^{\mathbb M^d}$, identified with $(A \times B)^{\mathbb M^d}$, given by $(F \times G)(c, e) = (F(c), G(e))$.

## Depends on

- [Cellular automata on $\mathbb{Z}^d$](../cellular-automata-on-z-d.md)

## Proof depends on

None.

## Remarks

The source's claims beyond the statement above. Every cellular automaton has a neighborhood and a local rule (Section 2.2, p. 4, where the source credits the Curtis–Hedlund–Lyndon theorem to G. A. Hedlund, *Endomorphisms and automorphisms of the shift dynamical system*, Mathematical Systems Theory 3(4):320–375, 1969 (not read; unverified)); for two-sided automata this is the [Curtis–Hedlund–Lyndon theorem on $\mathbb Z^d$](../curtis-hedlund-lyndon-theorem-on-z-d.md), so they are the automata of [cellular automata on $\mathbb Z^d$](../cellular-automata-on-z-d.md). The entropy of a direct product is the sum of the entropies of the two automata (Section 2, pp. 4–5).

## Sources

- J. Jalonen and J. Kari, *On the conjugacy problem of cellular automata*, Information and Computation 274 (2020), article 104531, [doi:10.1016/j.ic.2020.104531](https://doi.org/10.1016/j.ic.2020.104531) (not read; unverified); read in [arXiv:1906.00796v1](https://arxiv.org/abs/1906.00796v1), whose numbering and pages are used: Section 2.1 and Section 2.2, with the definitions of cellular automata, local rules, radius, reversibility, homomorphisms, factors, subsystems, conjugacy and their strong forms, space–time diagrams, topological entropy and direct products (pp. 3–5). The source's sentence introducing subsystems (p. 4) names the two systems the other way round; its Proposition 1 and Corollary 1 use the reading given here.
