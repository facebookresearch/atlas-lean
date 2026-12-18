# Subshifts of finite type, sofic and effective subshifts

A subshift of $\Sigma^{\mathbb{Z}^d}$ is the set of colorings avoiding a family of forbidden patterns; it is of finite type, sofic or effective according to how the family can be given. A configuration is aperiodic when no nonzero translation fixes it.

**Definitions.** Let $\Sigma$ be a finite alphabet and $d \ge 1$. A *configuration* is a map $x : \mathbb{Z}^d \to \Sigma$, with value $x_i$ at $i \in \mathbb{Z}^d$, and a *pattern* is a map $w : D \to \Sigma$ on a finite domain $D \subseteq \mathbb{Z}^d$. The pattern $w$ *appears* in $x$ if there is $i \in \mathbb{Z}^d$ with $x_{i+j} = w_j$ for all $j \in D$. For a family $\mathcal{F}$ of patterns,

$$
X_{\mathcal{F}} = \{ x \in \Sigma^{\mathbb{Z}^d} : \text{no } w \in \mathcal{F} \text{ appears in } x \}.
$$

A *subshift* is a set of the form $X_{\mathcal{F}}$; equivalently, a closed subset of $\Sigma^{\mathbb{Z}^d}$ (product of discrete topologies) invariant under the shifts $\sigma^t(x)_i = x_{i-t}$. A subshift $Y$ is

- *of finite type* (an SFT) if $Y = X_{\mathcal{F}}$ for a finite family $\mathcal{F}$;
- *sofic* if $Y = \pi(X)$ for an SFT $X \subseteq {\Sigma'}^{\mathbb{Z}^d}$ and a letter-to-letter map $\pi : \Sigma' \to \Sigma$ applied at every cell;
- *effective* if $Y = X_{\mathcal{F}}$ for a recursively enumerable family $\mathcal{F}$.

Every SFT is sofic and every sofic subshift is effective. A vector $p \in \mathbb{Z}^d$ is *broken at* $i$ in $x$ if $x_{i+p} \ne x_i$, and $x$ is (strongly) *aperiodic* if every nonzero $p \in \mathbb{Z}^d$ is broken at some position, that is, $\sigma^p(x) \ne x$ for all $p \ne 0$.

## Depends on

- [Recognizability by multi-stack machines](../../../models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-recognizable.md)

## Proof depends on

None.

## Remarks

The source's version.

Callard and Hellouin de Menibus, Definition 1, item 2: a configuration $x \in \Sigma^{\mathbb{Z}^d}$ is (strongly) aperiodic when every vector $p \in \mathbb{Z}^d$ is broken in $x$. This definition holds only for nonzero $p$; see the description. Section 1 describes *aperiodic SFTs* as those containing only (strongly) aperiodic colorings, that is, colorings without a non-zero period.

## Related topics

- [Subshifts over monoids and groups](../../../models-of-computation-and-computability/ram-and-alternative-models/cellular-automata/group-foundations/subshifts-on-groups.md)
- [Every subshift is determined by its forbidden patterns](../../../models-of-computation-and-computability/ram-and-alternative-models/cellular-automata/group-foundations/subshifts-and-forbidden-patterns.md)
- [Subshifts of finite type on a finitely generated group](../../../../Dynamics/topological-symbolic-dynamics/decision-problems-for-subshifts-of-finite-type/subshifts-of-finite-type-on-groups.md)
- [Sofic subshifts on a finitely generated group](../../../../Dynamics/topological-symbolic-dynamics/decision-problems-for-subshifts-of-finite-type/sofic-subshifts-on-groups.md)

## Sources

- A. Callard and B. Hellouin de Menibus, "The Aperiodic Domino Problem in Higher Dimension", *39th International Symposium on Theoretical Aspects of Computer Science (STACS 2022)*, Leibniz International Proceedings in Informatics 219, 2022, Article 19, doi:[10.4230/LIPIcs.STACS.2022.19](https://doi.org/10.4230/LIPIcs.STACS.2022.19); numbering of arXiv:2202.07377v1: Definitions 1, 2 and 3 (periodicity and classes of subshifts).
