# Limit sets, attractors and stability of cellular automata

The limit set of a cellular automaton holds the configurations it can still produce arbitrarily late. It is the largest of the automaton's attractors, and the automaton is stable when finitely many steps already reach it.

Let $A$ be a finite alphabet with at least two elements. A *one-dimensional cellular automaton* $(A^{\mathbb{Z}}, F)$ is a [cellular automaton on $\mathbb{Z}^d$](../cellular-automata-on-z-d.md) of dimension $d = 1$: a map $F : A^{\mathbb{Z}} \to A^{\mathbb{Z}}$ with $F(x)_i = f(x_{i-r}, \dots, x_{i+r})$ for every $i \in \mathbb{Z}$, where the integer $r \ge 0$ is its *radius* and $f : A^{2r+1} \to A$ its *local rule*; an algorithm receives $A$, $r$ and $f$. The space $A^{\mathbb{Z}}$ carries the metric $d(x, y) = 2^{-\min\{|i| \,:\, x_i \ne y_i\}}$, which makes it compact. For a finite word $u$ over $A$ and $i \in \mathbb{Z}$, the *cylinder* $[u]_i = \{x \in A^{\mathbb{Z}} : x_{[i,\, i + |u| - 1]} = u\}$ is clopen, and every clopen subset of $A^{\mathbb{Z}}$ is a finite union of cylinders. The *shift* $\sigma$ is given by $\sigma(x)_i = x_{i+1}$, and a *subshift* is a nonempty closed set $\Sigma \subseteq A^{\mathbb{Z}}$ with $\sigma(\Sigma) = \Sigma$.

A set $U \subseteq A^{\mathbb{Z}}$ is *$F$-invariant* if $F(U) \subseteq U$, and the *$\omega$-limit* of $U$ is

$$
\omega_F(U) = \bigcap_{n > 0} \overline{\bigcup_{m > n} F^{m}(U)}.
$$

- A nonempty closed set $Y \subseteq A^{\mathbb{Z}}$ with $F(Y) = Y$ is an *attractor* of $(A^{\mathbb{Z}}, F)$ if $Y = \omega_F(U)$ for some clopen $F$-invariant set $U$. On the zero-dimensional space $A^{\mathbb{Z}}$ this asks the same as the following: for every $\varepsilon > 0$ there is $\delta > 0$ such that every $x \in A^{\mathbb{Z}}$ with $d(x, Y) < \delta$ satisfies $d(F^{n}(x), Y) < \varepsilon$ for all $n \in \mathbb{N}$ and $\lim_{n \to \infty} d(F^{n}(x), Y) = 0$.
- An attractor $Y$ with $\sigma(Y) = Y$ is a *subshift attractor*.
- The *limit set* of $(A^{\mathbb{Z}}, F)$ is $\Omega_F = \bigcap_{i \ge 0} F^{i}(A^{\mathbb{Z}}) = \omega_F(A^{\mathbb{Z}})$, which is also the set of configurations $x$ with $F^{-n}(x) \ne \emptyset$ for every $n \in \mathbb{N}$. It is a subshift attractor, and it is the maximal attractor: every attractor of $(A^{\mathbb{Z}}, F)$ is contained in it.
- $(A^{\mathbb{Z}}, F)$ is *stable* if $F^{n}(A^{\mathbb{Z}}) = \Omega_F$ for some $n \in \mathbb{N}$, and *unstable* otherwise.
- $(A^{\mathbb{Z}}, F)$ is *nilpotent* if $\Omega_F$ consists of a single configuration; a nilpotent automaton is stable.
- A state $s \in A$ is *spreading* if $f(x_1, \dots, x_{2r+1}) = s$ whenever $x_i = s$ for some $i$. When $r \ge 1$, the cylinder $[s]$ is then clopen and $F$-invariant, and $\omega_F([s])$ is the single configuration constantly equal to $s$, a *minimal* subshift attractor: one with no proper subset that is an attractor. The source states this for an arbitrary radius, while it needs $r \ge 1$.

## Depends on

- [Cellular automata on $\mathbb{Z}^d$](../cellular-automata-on-z-d.md)

## Proof depends on

None.

## Sources

- P. Di Lena and L. Margara, "Undecidable Properties of Limit Set Dynamics of Cellular Automata", in *26th International Symposium on Theoretical Aspects of Computer Science (STACS 2009)*, Leibniz International Proceedings in Informatics 3, Schloss Dagstuhl–Leibniz-Zentrum für Informatik, 2009, pp. 337–348, doi:[10.4230/LIPIcs.STACS.2009.1819](https://doi.org/10.4230/LIPIcs.STACS.2009.1819); read as arXiv:0902.1441v1, whose numbering is used here: Section 1.1 (symbolic dynamics), Section 1.2 (cellular automata, spreading states, stability and nilpotency) and Definitions 1.1, 1.2, 1.5 and 1.9.
