# The Borel σ-algebra of the space of probability measures

Let $X$ be a [separable](../../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md) metrizable space, and give the set $\mathcal P(X)$ of [probability measures](../../../Probability/foundations/probability-measures/is-probability-measure.md) on the [Borel σ-algebra](../../measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md) $\mathcal B_X$ of $X$ the weak topology: the weakest topology for which $p \mapsto \int f \, dp$ is continuous for every bounded continuous $f : X \to \mathbb R$. Let $\mathcal E$ be a collection of subsets of $X$ that generates $\mathcal B_X$ and is closed under finite intersections. Then the Borel σ-algebra of $\mathcal P(X)$ is the smallest σ-algebra for which every map $\theta_E : \mathcal P(X) \to [0, 1]$, $\theta_E(p) = p(E)$ with $E \in \mathcal E$, is measurable.

## Depends on

- [Separable space](../../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md)
- [Probability measure](../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Borel σ-algebra](../../measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)

## Proof depends on

- [Dynkin's π–λ theorem](../../measurable-spaces/pi-systems-and-the-theorem/dynkin-s-pi-lambda-theorem/induction-on-inter.md)
- [Portmanteau: upper bound on closed sets](portmanteau-upper-bound-on-closed-sets.md)
- [Monotone convergence theorem](../../integration/monotone-convergence-theorem/monotone-convergence-integrals.md)
- [Probability measures on a separable metrizable space form a separable metrizable space](probability-measures-on-a-separable-metrizable-space.md)

## Proof

Let $\mathcal F$ be the smallest σ-algebra on $\mathcal P(X)$ for which every $\theta_E$, $E \in \mathcal E$, is measurable, and for Borel $B \subseteq X$ write $\theta_B(p) = p(B)$. A class $\mathcal D \subseteq \mathcal B_X$ is a *Dynkin system* if it contains $X$, contains $A \setminus B$ whenever $B \subseteq A$ are in $\mathcal D$, and contains $\bigcup_n A_n$ whenever $A_1 \subseteq A_2 \subseteq \cdots$ are in $\mathcal D$. For any σ-algebra $\mathcal G$ on $\mathcal P(X)$, the class of Borel $B$ with $\theta_B$ $\mathcal G$-measurable is a Dynkin system: $\theta_X = 1$, $\theta_{A \setminus B} = \theta_A - \theta_B$ for $B \subseteq A$, and $\theta_{\bigcup_n A_n} = \lim_n \theta_{A_n}$ for increasing $A_n$ by continuity of measures from below.

1. *$\mathcal F$ is contained in the Borel σ-algebra.* Let $d$ be a metric inducing the topology of $X$. Every closed $F \subseteq X$ is the pointwise limit of the bounded continuous functions $f_n(x) = \max(0, 1 - n\, d(x, F))$ with values in $[0, 1]$ and $f_n = 1$ on $F$, so the portmanteau upper bound, applied along the neighbourhood filter of any $p \in \mathcal P(X)$, gives $\limsup_{q \to p} q(F) \le p(F)$. So $\theta_F$ is upper semicontinuous and in particular Borel. The class of Borel $B$ with $\theta_B$ Borel on $\mathcal P(X)$ is a Dynkin system containing the closed sets, which are closed under finite intersections and generate $\mathcal B_X$, so by Dynkin's π–λ theorem it is all of $\mathcal B_X$. In particular every $\theta_E$, $E \in \mathcal E \subseteq \mathcal B_X$, is Borel, so $\mathcal F$ is contained in the Borel σ-algebra of $\mathcal P(X)$.
2. *Every $\theta_B$ is $\mathcal F$-measurable.* The class of Borel $B$ with $\theta_B$ $\mathcal F$-measurable is a Dynkin system containing $\mathcal E$, so by Dynkin's π–λ theorem it is all of $\mathcal B_X$.
3. *$\theta_f(p) = \int f \, dp$ is $\mathcal F$-measurable for bounded continuous $f$.* By step 2 and linearity this holds for Borel simple $f$. A bounded continuous $f$ is the increasing limit of Borel simple functions $f_n$ bounded below by a common constant, so $\theta_{f_n} \uparrow \theta_f$ by the monotone convergence theorem, applied to $f_n - \inf f$, and $\theta_f$ is $\mathcal F$-measurable.
4. *The Borel σ-algebra is contained in $\mathcal F$.* By the definition of the weak topology, the sets $\theta_f^{-1}(U)$, with $f$ bounded continuous and $U \subseteq \mathbb R$ open, form a subbase, and by step 3 they lie in $\mathcal F$; so do the finite intersections of them, which form a base $\mathcal V$. By the linked page, $\mathcal P(X)$ is separable and metrizable, hence second countable: the open balls of rational radius about the points of a countable dense set form a countable base $(W_k)$. Every open $G \subseteq \mathcal P(X)$ is a union of members of $\mathcal V$; for each $k$ such that $W_k$ lies inside one of these members, choose one. Each point of $G$ lies in some member $V \subseteq G$ of $\mathcal V$ and in some $W_k \subseteq V$, so the countably many chosen members cover $G$, and $G \in \mathcal F$.

The source's last step refers to a remark after its Definition 7.6; step 4 gives that argument in full.

## Sources

- D. P. Bertsekas and S. E. Shreve, *Stochastic Optimal Control: The Discrete Time Case*, Academic Press, 1978 (republished by Athena Scientific, 1996), <https://web.mit.edu/dimitrib/www/soc.html>: Section 7.4, Proposition 7.25 and its proof (book p. 133), with the Dynkin system theorem, Proposition 7.24 (book p. 133).
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842, the evaluation σ-algebra on measures: `MeasureTheory.Measure.instMeasurableSpace` and `MeasureTheory.Measure.measurable_coe`, in `Mathlib.MeasureTheory.Measure.GiryMonad`.
