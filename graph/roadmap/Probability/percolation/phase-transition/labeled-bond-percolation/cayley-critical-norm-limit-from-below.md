# The critical two-point norm as a limit from below for prescribed Cayley generators

Let $\Lambda$ be a group failing the right Følner condition from the [labelled-bond model](labelled-independent-bond-law.md). Thus for some finite $K\subseteq\Lambda$ and some $\varepsilon>0$, every finite nonempty $A\subseteq\Lambda$ has $|(Ak)\setminus A|\ge\varepsilon|A|$ for at least one $k\in K$. Fix a finite symmetric generating set $S$ of $\Lambda$ with $1\notin S$. Use the simple Cayley graph with vertex set $\Lambda$ and one bond for each distinct unordered pair $\{x,xs\}$, $x\in\Lambda$, $s\in S$, and retain the bonds independently with probability $p\in[0,1]$.

Write $\tau_p(x,y)=P_p(x\leftrightarrow y)$ for the two-point function, and $p_c$ for the infimum of the parameters at which the probability of some infinite cluster is positive. Let $N(p)\in[0,\infty]$ be the infimum of the norms $\|T\|$ of the bounded operators $T$ on complex $\ell^2(\Lambda)$ whose matrix is $(\tau_p(x,y))_{x,y\in\Lambda}$, that is, with $(T\delta_y)(x)=\tau_p(x,y)$ for all $x,y\in\Lambda$, and $N(p)=\infty$ when there is no such operator. Then the critical norm is the supremum of the norms below it:

$$\sup_{p\in[0,1],\ p<p_c}N(p)=N(p_c).$$

That $N(p_c)<\infty$ is [critical two-point operator boundedness for prescribed Cayley generators](cayley-critical-two-point-boundedness.md).

**Conventions.** Use the right Følner condition and the right-multiplication Cayley graph, with the labelled-bond framework above restricted to distinct Cayley edges.

## Depends on

- [Independent bonds with separate edge labels](labelled-independent-bond-law.md)

## Proof depends on

- [Critical two-point boundedness and a coupled nonuniqueness interval, as a statement](operator-threshold-and-simultaneous-nonuniqueness.md)

## Expansion

Show that for every prescribed $S$ the Cayley graph is infinite, connected, locally finite and transitive, and that failure of the right Følner condition gives it positive vertex expansion for the chosen generating set, so that the general labelled-bond statement applies. Keep this identity, a limit of operator norms from below, separate from [boundedness at the critical parameter](cayley-critical-two-point-boundedness.md) and from the [threshold gap and nonuniqueness conclusions](cayley-nonuniqueness-gap-for-prescribed-generators.md).

## Sources

- [Named Lean proof `OAI.Percolation.BenjaminiSchramm.cayley_main`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/BenjaminiSchramm/CayleyTheorem.lean#L14-L27): the first clause of [`MainConclusion`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/ComparatorChallenges/BenjaminiSchramm.lean#L81-L88) in the second conjunct of the [comparator statement](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/ComparatorChallenges/BenjaminiSchramm.lean#L228-L236); [operator norm and threshold definitions](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/ComparatorChallenges/BenjaminiSchramm.lean#L44-L70) and [right Følner definition](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/ComparatorChallenges/BenjaminiSchramm.lean#L202-L208).
- [Comparator configuration](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/ComparatorChallenges/BenjaminiSchramm.json) and [public record](https://github.com/carlostoledo1891/cert-machine/blob/250a6ce116bcb511254582ec10ee91667dfb8a8c/certs/openai-math-kernel.json) (`BenjaminiSchramm`).
- [Scope of the source formalization](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/214.md).
- [Accompanying manuscript: Nonuniqueness of percolation on nonamenable quasi-transitive graphs](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Nonuniqueness-of-percolation-on-nonamenable-quasi-transitive-graphs-September-24-2026/paper.pdf), an unrefereed preprint cited alongside the named proof above.
