# Subshifts of finite type on a blueprint and its domino problem

A subshift on a blueprint pairs a model with a coloring of its words that respects the relations and avoids a set of forbidden patterns; the domino problem of the blueprint, or of one of its models, asks whether finitely many nearest-neighbor forbidden patterns leave a nonempty subshift.

Let $\Gamma = (M, S, \mathfrak{i}, \mathfrak{t}, R)$ be a [blueprint](blueprints-and-their-models.md) and $A$ a finite alphabet that does not contain the symbol $\varnothing$. For a map $f$ with values in a set containing $\varnothing$, $\mathrm{supp}(f)$ is the set of points where $f$ is not $\varnothing$. A *pattern* is a map $p\colon S^* \to (M \times A) \cup \{\varnothing\}$ with finite support.

**Subshifts on a model.** For a model $\varphi \in \mathcal{M}(\Gamma)$ and a set $\mathcal{F}$ of patterns, the *$\varphi$-subshift* $X[\Gamma, \varphi, \mathcal{F}]$ is the set of maps $x\colon S^* \to A \cup \{\varnothing\}$ such that

1. $\mathrm{supp}(x) = \mathrm{supp}(\varphi)$;
2. $x(u) = x(v)$ for every pair of $\Gamma$-equivalent words $u, v \in \mathrm{supp}(\varphi)$;
3. for every $p \in \mathcal{F}$ and every $w \in \mathrm{supp}(\varphi)$ there is $u \in \mathrm{supp}(p)$ with $(\varphi(wu), x(wu)) \ne p(u)$.

**Subshifts on the blueprint.** The *$\Gamma$-subshift* defined by $\mathcal{F}$ is the set

$$
X[\Gamma, \mathcal{F}] = \{ (\varphi, x) : \varphi \in \mathcal{M}(\Gamma),\ x \in X[\Gamma, \varphi, \mathcal{F}] \}.
$$

A $\varphi$-subshift (a $\Gamma$-subshift) is *of finite type*, a $\varphi$-SFT (a $\Gamma$-SFT), if it is $X[\Gamma, \varphi, \mathcal{F}]$ ($X[\Gamma, \mathcal{F}]$) for a finite set $\mathcal{F}$, and a *nearest-neighbor* SFT if moreover every pattern of $\mathcal{F}$ has support $\{\varepsilon, s\}$ for some generator $s \in S$.

**Domino problems.** An algorithm receives a pattern $p$ as the finite list of the triples $(m, a, w)$ with $w \in \mathrm{supp}(p)$ and $p(w) = (m, a)$. The *$\Gamma$-domino problem* asks, given an alphabet $A$ and a finite set $\mathcal{F}$ of nearest-neighbor forbidden patterns over $A$, whether $X[\Gamma, \mathcal{F}] \ne \varnothing$. For a model $\varphi \in \mathcal{M}(\Gamma)$, the *$\varphi$-domino problem* asks, for the same inputs, whether $X[\Gamma, \varphi, \mathcal{F}] \ne \varnothing$. A domino problem is *decidable* if some algorithm answers it correctly on every input, and *undecidable* otherwise. The inputs are finite data when $M$ and $S$ are finite, as for the finitely presented blueprints to which the source applies these problems.

## Depends on

- [Blueprints, their models and model graphs](blueprints-and-their-models.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

None.

## Sources

- S. Barbieri and N. Bitar, "A general framework for quasi-isometries in symbolic dynamics beyond groups", *Journal of Modern Dynamics* 22:417–467, 2026, doi:10.3934/jmd.2026011; read in arXiv:2504.05194v2, with the numbering of that version: Section 3 (Subshifts on blueprints), Definitions 3.1, 3.4, 3.6 and 3.8, the coding of patterns in Section 3.1, and Section 5.1 (Domino problems for blueprints and models), Definitions 5.1 and 5.2.
