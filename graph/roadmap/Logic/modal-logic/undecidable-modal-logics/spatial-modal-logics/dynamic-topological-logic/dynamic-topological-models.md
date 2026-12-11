# Dynamic topological models with N iterations

Let $\mathfrak{F} = (\mathfrak{T}, f)$ be a [dynamic topological structure](dynamic-topological-structures.md) on a set $T$. For $A \subseteq T$, $\mathbb{I}A$ is the [interior](../../../../../Topology/topological-spaces/open-and-closed-sets/interior-of-subset.md) and $\mathbb{C}A$ the [closure](../../../../../Topology/topological-spaces/open-and-closed-sets/closure-of-subset.md) of $A$ in $\mathfrak{T}$, and $f^n$ is the $n$-fold composite of $f$. For $N \in \mathbb{N} \cup \{\omega\}$, a *dynamic topological model with $N$ iterations* is a triple $\mathfrak{M} = (\mathfrak{F}, \mathfrak{V}, N)$ of $\mathfrak{F}$ and a valuation $\mathfrak{V}$, which assigns to every propositional variable $p$ a set $\mathfrak{V}(p) \subseteq T$. For every natural number $m \leq N$ (every natural number $m$ when $N = \omega$) and every $w \in T$, the relation $(\mathfrak{M}, w) \models_m \varphi$ for [$\mathcal{DTL}$-formulas](dynamic-topological-formulas.md) $\varphi$, read "$\varphi$ is true at $w$ after $m$ iterations of $f$", is defined by induction on $\varphi$:

- $(\mathfrak{M}, w) \models_m p$ iff $w \in \mathfrak{V}(p)$;
- $(\mathfrak{M}, w) \models_m \neg\varphi$ iff $(\mathfrak{M}, w) \not\models_m \varphi$, and $(\mathfrak{M}, w) \models_m \varphi \wedge \psi$ iff $(\mathfrak{M}, w) \models_m \varphi$ and $(\mathfrak{M}, w) \models_m \psi$;
- $(\mathfrak{M}, w) \models_m \mathbf{I}\varphi$ iff $w \in \mathbb{I}\{v \in T : (\mathfrak{M}, v) \models_m \varphi\}$, and $(\mathfrak{M}, w) \models_m \mathbf{C}\varphi$ iff $w \in \mathbb{C}\{v \in T : (\mathfrak{M}, v) \models_m \varphi\}$;
- $(\mathfrak{M}, w) \models_m \bigcirc\varphi$ iff $m < N$ and $(\mathfrak{M}, f(w)) \models_{m+1} \varphi$;
- $(\mathfrak{M}, w) \models_m \Box_F\varphi$ iff $(\mathfrak{M}, f^n(w)) \models_{m+n} \varphi$ for every $n \geq 1$ with $m + n \leq N$;
- $(\mathfrak{M}, w) \models_m \Diamond_F\varphi$ iff $(\mathfrak{M}, f^n(w)) \models_{m+n} \varphi$ for some $n \geq 1$ with $m + n \leq N$.

When $N = \omega$, the conditions $m < N$ and $m + n \leq N$ always hold. A formula $\varphi$ is *satisfied* in $\mathfrak{M}$ when $(\mathfrak{M}, w) \models_0 \varphi$ for some $w \in T$.

## Remarks

The first source states: "A *dynamic topological model with $N$, $N \leq \omega$, iterations* (or $\mathrm{DTM}_N$, for short) is a triple $\mathfrak{M} = \langle \mathfrak{F}, \mathfrak{V}, N \rangle$, where $\mathfrak{F}$ is a DTS and $\mathfrak{V}$, a *valuation*, associates with each variable $p$ a subset $\mathfrak{V}(p)$ of $T$." (Konev, Kontchakov, Wolter and Zakharyaschev, p. 3), and "If $(\mathfrak{M}, w) \models_0 \varphi$ for some $w \in T$, then we say that $\varphi$ is *satisfied* in $\mathfrak{M}$." (p. 4).

The second source states: "By a *dynamic topological model with $N \leq \omega$ iterations* ($\mathrm{DTM}_N$, for short) we understand a triple $\mathfrak{M} = (\mathfrak{D}, \mathfrak{V}, N)$, where $\mathfrak{D} = (\mathfrak{T}, g)$ is a DTS with $\mathfrak{T} = (\Delta, \mathbb{I})$, and $\mathfrak{V}$, a *valuation*, associates with each propositional variable $p$ a subset $\mathfrak{V}(p)$ of $\Delta$." (Gabelaia, Kurucz, Wolter and Zakharyaschev, p. 24).

## Depends on

- [Dynamic topological structures](dynamic-topological-structures.md)
- [Dynamic topological formulas](dynamic-topological-formulas.md)
- [Interior of a subset](../../../../../Topology/topological-spaces/open-and-closed-sets/interior-of-subset.md)
- [Closure of a subset](../../../../../Topology/topological-spaces/open-and-closed-sets/closure-of-subset.md)

## Proof depends on

None.

## Sources

- B. Konev, R. Kontchakov, F. Wolter and M. Zakharyaschev, "On dynamic topological and metric logics", *Studia Logica* 84(1):129–160, 2006, [doi:10.1007/s11225-006-9005-x](https://doi.org/10.1007/s11225-006-9005-x); read in the [authors' copy](http://titan.dcs.bbk.ac.uk/~roman/papers/dynamo-app.ps) of the version submitted on 10 February 2005, whose page and theorem numbers are used here: Section 2, pp. 3–4 (models with $N$ iterations and the truth relation).
- D. Gabelaia, A. Kurucz, F. Wolter and M. Zakharyaschev, "Non-primitive recursive decidability of products of modal logics with expanding domains", *Annals of Pure and Applied Logic* 142(1–3):245–268, 2006, [doi:10.1016/j.apal.2006.01.001](https://doi.org/10.1016/j.apal.2006.01.001); read in the second author's copy of the revised version, "Preprint submitted to Elsevier Science 19 November 2005", in the [Internet Archive](http://web.archive.org/web/20080419011516/http://www.dcs.kcl.ac.uk/staff/kuag/publi/expand.ps), whose page and theorem numbers are used here: Section 4, p. 24 (models with $N$ iterations and the truth relation).
