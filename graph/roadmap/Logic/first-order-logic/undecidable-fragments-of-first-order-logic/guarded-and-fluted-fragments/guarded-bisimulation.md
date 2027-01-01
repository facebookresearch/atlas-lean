# Guarded bisimulation

Guarded bisimulations generalize modal bisimulations to arbitrary relational structures by matching guarded tuples, those whose support (set of components) is itself a singleton or is contained in a true relational tuple, through partial isomorphisms satisfying back-and-forth conditions. Because the initial position is not required to be guarded, in a nonempty structure with no true relational facts the empty tuple can still be the initial position without being guarded.

Let $\sigma$ be a purely relational signature with equality, consisting of relation symbols $R_i$ of arity $r_i \ge 0$ for $i \in I$, and let $\mathfrak A = (A, (R_i^{\mathfrak A})_{i \in I})$ and $\mathfrak B = (B, (R_i^{\mathfrak B})_{i \in I})$ be $\sigma$-structures. For a tuple $\mathbf a = (a_1, \dots, a_k) \in A^k$ ($k \ge 0$), write $[\mathbf a] = \{a_1, \dots, a_k\} \subseteq A$ for the set of its components, with $[()] = \emptyset$ for the empty tuple $()$.

**Guarded sets and tuples.** A subset $s \subseteq A$ is *guarded* in $\mathfrak A$ if $s$ is a singleton set or there exist a relation symbol $R_i$ of $\sigma$ and a tuple $\mathbf c \in R_i^{\mathfrak A}$ such that $s \subseteq [\mathbf c]$. The *hypergraph of guarded sets* of $\mathfrak A$ is $H(\mathfrak A) = (A, S(\mathfrak A))$, where $S(\mathfrak A)$ is the set of all guarded subsets of $\mathfrak A$. A tuple $\mathbf a \in A^k$ is a *guarded tuple* in $\mathfrak A$ if $[\mathbf a] \in S(\mathfrak A)$.

**Partial isomorphisms.** For tuples $\mathbf a = (a_1, \dots, a_k) \in A^k$ and $\mathbf b = (b_1, \dots, b_k) \in B^k$ of the same length $k \ge 0$, write $p : \mathbf a \mapsto \mathbf b$ for a partial map $p$ from $A$ to $B$ with domain $[\mathbf a]$ and image $[\mathbf b]$ satisfying $p(a_j) = b_j$ for all $1 \le j \le k$ (for $k = 0$, $p : () \mapsto ()$ is the empty map $\emptyset \to \emptyset$). Such a map $p$ is a *partial isomorphism* between $\mathfrak A$ and $\mathfrak B$, written $p : \mathfrak A \upharpoonright [\mathbf a] \simeq \mathfrak B \upharpoonright [\mathbf b]$, if $p$ is a bijection from $[\mathbf a]$ onto $[\mathbf b]$ such that, for every relation symbol $R_i$ of $\sigma$ of arity $r_i$ and every tuple $(c_1, \dots, c_{r_i}) \in [\mathbf a]^{r_i}$, $(c_1, \dots, c_{r_i}) \in R_i^{\mathfrak A}$ if and only if $(p(c_1), \dots, p(c_{r_i})) \in R_i^{\mathfrak B}$ (for $r_i = 0$, this requires $() \in R_i^{\mathfrak A}$ if and only if $() \in R_i^{\mathfrak B}$).

**Guarded bisimulation.** A set $Z$ of finite partial maps from $A$ to $B$ is a *guarded bisimulation* between $\mathfrak A$ and $\mathfrak B$ if, for every $p : \mathbf a \mapsto \mathbf b$ in $Z$:

1. *(atom equivalence)* $p : \mathfrak A \upharpoonright [\mathbf a] \simeq \mathfrak B \upharpoonright [\mathbf b]$ is a partial isomorphism;
2. *(back)* for every guarded tuple $\mathbf b'$ of $\mathfrak B$ and every tuple $\mathbf b_0$ (possibly empty) with $[\mathbf b_0] \subseteq [\mathbf b] \cap [\mathbf b']$, there exist a guarded tuple $\mathbf a'$ of $\mathfrak A$ of the same length as $\mathbf b'$ and a map $p' : \mathbf a' \mapsto \mathbf b'$ in $Z$ such that $p'^{-1}(d) = p^{-1}(d)$ for every $d \in [\mathbf b_0]$;
3. *(forth)* for every guarded tuple $\mathbf a'$ of $\mathfrak A$ and every tuple $\mathbf a_0$ (possibly empty) with $[\mathbf a_0] \subseteq [\mathbf a] \cap [\mathbf a']$, there exist a guarded tuple $\mathbf b'$ of $\mathfrak B$ of the same length as $\mathbf a'$ and a map $p' : \mathbf a' \mapsto \mathbf b'$ in $Z$ such that $p'(c) = p(c)$ for every $c \in [\mathbf a_0]$.

For tuples $\mathbf a \in A^k$ and $\mathbf b \in B^k$ of the same length $k \ge 0$ (not required to be guarded, including the empty tuples when $k = 0$), $\mathfrak A, \mathbf a$ and $\mathfrak B, \mathbf b$ are *guarded bisimilar*, written $\mathfrak A, \mathbf a \sim_{\mathrm g} \mathfrak B, \mathbf b$, if there exists a guarded bisimulation $Z$ between $\mathfrak A$ and $\mathfrak B$ containing a map $p : \mathbf a \mapsto \mathbf b$. When $k = 0$ (so the empty partial map $\emptyset \to \emptyset$ belongs to $Z$), one writes $\mathfrak A \sim_{\mathrm g} \mathfrak B$.

## Remarks

The definitions of guarded subsets, guarded tuples, guarded bisimulations and guarded bisimulation equivalence $\sim_{\mathrm g}$ follow Grädel and Otto, Section 1.3.1, Definition 1.9 (p. 12) and Section 1.3.2, Definition 1.11 (pp. 13–14). Footnote 2 on p. 13 excepts the initial position from the guardedness requirement so that outermost free variables of guarded formulas need not be assigned guarded tuples, and Lemma 1.29 (p. 22) writes $\tilde{\mathfrak A}' \sim_{\mathrm g} \mathfrak B'$ for guarded bisimulation equivalence of structures without distinguished tuples. The page states explicitly the case $r_i = 0$ in partial isomorphisms and the empty-tuple case $k = 0$.

The source's claims beyond the statement above. Grädel and Otto also define the finite-round approximations $\sim^\ell_{\mathrm g}$ ($\ell \in \mathbb N$) corresponding to winning strategies for $\ell$ rounds in the guarded bisimulation game, and their common refinement $\sim^\omega_{\mathrm g}$ (Section 1.3.2, p. 14), and attribute the inception of the guarded fragment to their reference [1], H. Andréka, J. van Benthem and I. Németi, *Modal languages and bounded fragments of predicate logic*, *J. Philos. Logic* 27 (1998), pp. 217–274 (not read; unverified), in whose wake guarded bisimulation was studied (Section 1.1, p. 4; References, p. 30).

## Depends on

None.

## Proof depends on

None.

## Sources

- E. Grädel and M. Otto, "The Freedoms of (Guarded) Bisimulation", in A. Baltag and S. Smets (eds.), *Johan van Benthem on Logic and Information Dynamics*, Outstanding Contributions to Logic 5, Springer International Publishing Switzerland, 2014, Chapter 1, pp. 3–31, [doi:10.1007/978-3-319-06025-5_1](https://doi.org/10.1007/978-3-319-06025-5_1); read in the author's copy at <https://logic.rwth-aachen.de/pub/graedel/FreedomBisimulation.pdf>, whose published page numbers are used: Section 1.1, p. 4, Section 1.3.1, Definition 1.9, p. 12, Section 1.3.2, Definition 1.11 and footnote 2, pp. 13–14, Section 1.3.5, Lemma 1.29, p. 22, and References, p. 30.
