# Infinitary rational relations and ω-rational functions

Let $\Sigma$ and $\Gamma$ be finite alphabets and $D \subseteq \Sigma^\omega$ any set of infinite input words, possibly empty.
A partial function $f : D \to \Gamma^\omega$ is *ω-rational* if and only if its graph is an infinitary rational relation:
there is a Büchi transducer $\mathcal T$ such that

$$
R(\mathcal T) = \{(u,f(u)) : u \in D\}.
$$

In particular the transducer must accept no pair with input outside $D$.

**Büchi transducers.** A *Büchi transducer* is a tuple $\mathcal{T} = (K, \Sigma, \Gamma, \Delta, q_0, F)$ with a finite set
$K$ of states, finite input and output alphabets $\Sigma$ and $\Gamma$, a finite set
$\Delta \subseteq K \times \Sigma^* \times \Gamma^* \times K$ of transitions, an initial state $q_0$ and a set $F \subseteq K$
of accepting states. A computation is an infinite sequence of consecutive transitions
$(q_0, u_1, v_1, q_1), (q_1, u_2, v_2, q_2), \dots$; it satisfies the
[Büchi acceptance condition](../../../../omega-automata-and-games/emptiness-of-b-chi-automata/mem-language-iff.md)
if some state of $F$ occurs infinitely often among the $q_i$. One or both blocks on a transition may be empty.
A pair belongs to $R(\mathcal{T}) \subseteq \Sigma^\omega \times \Gamma^\omega$ if and only if some accepting computation
spells that pair as $(u_1 u_2 \cdots, v_1 v_2 \cdots)$, with unbounded lengths of the finite
concatenations on **each** tape. A relation is *infinitary rational* if it equals $R(\mathcal T)$
for some such transducer.

**ω-rational functions.** $R(\mathcal{T})$ is *functional* if for every $u$ in its domain exactly one $v$ satisfies
$(u, v) \in R(\mathcal{T})$; it then defines a partial function $F_{\mathcal{T}} : \mathrm{Dom}(R(\mathcal{T})) \to \Gamma^\omega$,
an [ω-rational function](../part-02/is-omega-rational-value.md).

**Continuity.** On each space of infinite words the [prefix metric](../part-02/mem-cylinder-succ-iff-dist-lt.md)
has $d(u,u)=0$ and $d(u,v)=2^{-\ell}$ for $u \ne v$, where $\ell$ is the length of their longest common prefix.
A partial function $f$ is [continuous at](../part-02/continuous-at-subtype-iff-prefix.md) $x \in D$ if for every integer
$n \ge 1$ there is an integer $k \ge 1$ such that $d(f(x), f(y)) < 2^{-n}$ whenever $d(x, y) < 2^{-k}$, for all $y \in D$.
The *continuity set* $C(f)$ is the set of points of $D$ at which $f$ is continuous;
[$f$ is continuous](../part-02/continuity-set-eq-domain-iff.md) if $C(f) = D$.

## Remarks

The source's claims beyond the statement above.

Decision problems about these objects take Büchi transducers as input, coded by natural numbers.
See [decidability by multi-stack machines](../../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md).

The [domain and image](../part-02/computable-projections.md) of $R(\mathcal T)$ are regular ω-languages, effectively
computable from $\mathcal T$. [Functionality of $R(\mathcal{T})$ is decidable](../part-02/tm2-decidable-functional.md) (Gire).
[Whether an ω-rational function is continuous is decidable](../part-02/tm2-decidable-functional-continuous.md) (Prieur).
Many problems about infinitary rational relations,
such as universality, equivalence, inclusion, cofiniteness and unambiguity, are $\Pi^1_2$-complete (Finkel, earlier work).

## Sources

- O. Finkel, "Three applications to rational relations of the high undecidability of the infinite Post correspondence problem in a regular ω-language", *International Journal of Foundations of Computer Science* 23(7):1481–1497, 2012, doi:[10.1142/S0129054112400606](https://doi.org/10.1142/S0129054112400606). Numbering of the version read, arXiv:1107.5886v1: Definition 4.1 (Büchi transducers), the definitions of functional relations, ω-rational functions, the prefix metric and continuity sets in Section 4.2, Theorem 4.3 (Gire) and Theorem 4.4 (Prieur).
