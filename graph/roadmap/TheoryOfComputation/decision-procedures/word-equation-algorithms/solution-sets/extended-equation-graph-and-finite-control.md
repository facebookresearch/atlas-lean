# The extended-equation graph and its finite control

In Ciobanu, Diekert and Elder’s construction, a vertex has the form $(W,B,\mathcal X,\theta,\mu)$. Here $B$ and $\mathcal X$ are the current constants and variables, $\theta$ specifies the partial commutations $xy=yx$, and $\mu$ records the finite-monoid constraints. The word $W$ is taken modulo these commutations. Its length is bounded by a constant times the initial length and its number of markers $\#$ is unchanged. For general monoid solutions the permitted types are the two families in §3.6, including types with target $c\bar c$.

The graph $\mathcal G_F$ of §3.7 is the induced graph on the extended equations with these types. A solution at a vertex is a pair $(\alpha,\sigma)$: $\sigma$ is a substitution fixing $B$ that respects the constraints and types and solves $W=\bar W$, and $\alpha$ maps the current constants back to words on the initial constants, fixing those initial constants and preserving the constraint map. The graph’s initial vertices have the initial word, original constants and variables, empty type and an initial constraint assignment. Its final vertices have no variables, empty type and $W=\bar W$. Compression arcs change the constants; their endomorphism labels expand words **back** toward the source. Substitution arcs change the variables and carry the identity endomorphism on the working alphabet. The automaton reads these endomorphisms, not the letters in a solution.

## Depends on

- [The initial equation with protected variables](initial-equation-with-protected-variables.md)
- [EDT0L language](edt0l-language.md)

## Proof depends on

None.

## Expansion

Specify the well-formed vertices and the six types of arcs (renaming, compression, alphabet reduction, removing a variable, typing a variable and substitution). For finite control, distinguish the final vertices of the equation graph from the additional accepting state: the final output map acts on the seed $\#$. The space calculation enumerates candidate vertices and arcs one at a time. A well-formed word and an arc label each have a description of $O(n\log n)$ bits for initial length $n$; the construction need not keep the whole graph in memory.

## Sources

- L. Ciobanu, V. Diekert and M. Elder, [*Solution Sets for Equations over Free Groups are EDT0L Languages*](https://doi.org/10.1007/978-3-662-47666-6_11), ICALP 2015; [full conference version](https://arxiv.org/abs/1502.03426v3), §§2.3–2.7, the augmentation at the start of §2.9, and §§3.5–3.7 for $\mathcal G_F$.
