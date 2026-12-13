# Pre-injectivity is the absence of distinct mutually erasable patterns

Let $G$ be a countable group, $A$ and $B$ finite nonempty sets, $X \subseteq A^G$ and $Y \subseteq B^G$ subshifts,
and $\tau \colon X \to Y$ a [cellular automaton](cellular-automata-on-groups.md). Then $\tau$ is
[pre-injective](pre-injectivity.md) if and only if it has no two distinct
[mutually erasable patterns](mutually-erasable-patterns.md). More precisely, if $(x_1, x_2)$ is a diamond of
$\tau$ with support $\Delta$ and $S$ is a memory set of $\tau$ with $1_G \in S$, then $x_1|_\Omega$ and
$x_2|_\Omega$ are distinct mutually erasable patterns for $\Omega = \Delta S^{-1} S$.

**Proof sketch.** If $p_1 \ne p_2$ are ME with support $\Omega$, any $(x_1, x_2) \in X_{p_1, p_2}$ is a diamond:
the configurations differ on $\Omega$, agree off the finite set $\Omega$, and have the same image. Conversely,
let $(x_1, x_2)$ be a diamond, with $\Delta$, $S$ and $\Omega$ as above, and $p_i = x_i|_\Omega$. Since
$1_G \in S$, $\Delta \subseteq \Omega$, so $p_1 \ne p_2$, and $(x_1, x_2) \in X_{p_1, p_2}$. Let
$(y_1, y_2) \in X_{p_1, p_2}$. The two agree off $\Omega$ by definition and on $\Omega \setminus \Delta$ because
$x_1$ and $x_2$ do, hence off $\Delta$. For $g \notin \Delta S^{-1}$, $gS$ misses $\Delta$, so
$\tau(y_1)(g) = \tau(y_2)(g)$. For $g \in \Delta S^{-1}$, $gS \subseteq \Omega$, where $y_i$ agrees with $x_i$,
so $\tau(y_1)(g) = \tau(x_1)(g) = \tau(x_2)(g) = \tau(y_2)(g)$. Hence $\tau(y_1) = \tau(y_2)$.

## Depends on

- [Pre-injective cellular automata over a group](pre-injectivity.md)
- [Mutually erasable patterns](mutually-erasable-patterns.md)

## Proof depends on

None beyond the definitions listed above; the argument is given on this page.

## Sources

- T. Ceccherini-Silberstein and M. Coornaert, "The Garden of Eden theorem: old and new", [arXiv:1707.08898v2](https://arxiv.org/abs/1707.08898v2): §3.5, Proposition 3.18 and its proof.
