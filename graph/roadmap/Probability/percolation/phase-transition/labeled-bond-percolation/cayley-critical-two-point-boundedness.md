# Critical two-point operator boundedness for prescribed Cayley generators

Let $\Lambda$ be a finitely generated group failing the right Følner condition from the [labelled-bond model](labelled-independent-bond-law.md). Thus for some finite $K\subseteq\Lambda$ and some $\varepsilon>0$, every finite nonempty $A\subseteq\Lambda$ has $|(Ak)\setminus A|\ge\varepsilon|A|$ for at least one $k\in K$. Fix a finite symmetric generating set $S$ with $1\notin S$. Use the simple Cayley graph with vertex set $\Lambda$ and one edge for each distinct unordered pair $\{x,xs\}$, $s\in S$.

At the bond percolation threshold $p_c$, the two-point matrix $(P_{p_c}(x\leftrightarrow y))_{x,y\in\Lambda}$ is the matrix of a bounded operator on complex $\ell^2(\Lambda)$. Here $p_c$ is the infimum of the parameters at which the probability of some infinite cluster is positive. The assertion concerns boundedness at the critical parameter, not a limit of operator norms from below.

## Depends on

- [Independent bonds with separate edge labels](labelled-independent-bond-law.md)

## Proof depends on

For the given $S$, the named Lean proof uses connectivity, local finiteness and transitivity for the Cayley graph, positive vertex expansion from failure of the right Følner condition, and critical operator boundedness from the transport and finiteness inputs. These enter its `cayley_critical_bounded` step.

## Expansion

Keep the unordered Cayley edge subtype separate from the generating set: different descriptions of an unordered pair do not create independent parallel bonds. Track the identification of the graph's two-point matrix with the operator on $\ell^2(\Lambda)$. Separate the critical boundedness step from the later threshold and phase conclusions.

## Sources

- [Named Lean proof `OAI.Percolation.BenjaminiSchramm.cayley_main`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/BenjaminiSchramm/CayleyTheorem.lean#L14-L27), first conjunct; [right Følner definition](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/ComparatorChallenges/BenjaminiSchramm.lean#L202-L208) and [comparator statement](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/ComparatorChallenges/BenjaminiSchramm.lean#L228-L235).
- [Comparator configuration](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/ComparatorChallenges/BenjaminiSchramm.json) and [public record](https://github.com/carlostoledo1891/cert-machine/blob/250a6ce116bcb511254582ec10ee91667dfb8a8c/certs/openai-math-kernel.json) (`BenjaminiSchramm`). The corresponding step within the named proof is [`cayley_critical_bounded`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/BenjaminiSchramm/CayleyCritical.lean#L32-L54).
- The separate [`OAI.Percolation.arbitrary_cayley`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/UnimodularPercolation/Cayley/Nonuniqueness.lean#L18-L29) states this clause in its `¬ AmenableGroup` formulation ([configuration](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/ComparatorChallenges/CayleyPercolation.json), `CayleyPercolation` entry in the same public record). The right Følner statement above uses `cayley_main` directly.
- The only source given for this statement is OpenAI's published material (the openai/math repository at revision fd4aeeb2), which we have not read; we have not checked the statement against a source.
