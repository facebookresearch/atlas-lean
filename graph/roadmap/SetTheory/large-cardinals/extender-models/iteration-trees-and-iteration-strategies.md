# Iteration trees and iteration strategies for premice

For mice below a strong cardinal, comparison by linear iteration, iterating away the least disagreement, already succeeds. Beyond a strong cardinal linear comparison moves generators, and, apart from tricks that reach a little further, comparing two mice requires iterating them by extenders along a tree of models. Iterability is the existence of a strategy that always provides wellfounded branches at limit stages.

Premice, initial segments $\trianglelefteq$, soundness and the projecta $\rho_n$ for $n \le \omega$, including the conventions $\rho_0(\mathcal M) = \mathrm{On} \cap C_0(\mathcal M)$, $p_0(\mathcal M) = \emptyset$ and 0-soundness of every potential premouse, are as on [fine extender sequences and premice](fine-extender-sequences-and-premice.md); extenders, $\operatorname{crit}$, $\operatorname{lh}$ and $\nu$ as on [extenders](extender-over-a-transitive-model.md). For a premouse $\mathcal N$, an extender $E$ over $C_0(\mathcal N)$ with $\operatorname{crit}(E) < \rho_n(\mathcal N)$, $\operatorname{Ult}_n(\mathcal N, E)$ is the premouse whose $\Sigma_0$ code is the $\Sigma_n$ ultrapower $\operatorname{Ult}_n(C_0(\mathcal N), E)$.

**Embeddings that preserve fine structure.** Let $\pi : C_0(\mathcal M) \to C_0(\mathcal N)$ and $n < \omega$. Then $\pi$ is an *$n$-embedding* if

1. $\mathcal M$ and $\mathcal N$ are $n$-sound;
2. $\pi$ is $r\Sigma_{n+1}$-elementary;
3. $\pi(p_i(\mathcal M)) = p_i(\mathcal N)$ for all $i \le n$; and
4. $\pi(\rho_i(\mathcal M)) = \rho_i(\mathcal N)$ for all $i < n$, and $\sup\{ \pi(\xi) : \xi < \rho_n(\mathcal M) \} = \rho_n(\mathcal N)$.

An *$\omega$-embedding* is a fully elementary $\pi$; such a map preserves all projecta and standard parameters.

**Tree orders.** A *tree order* on an ordinal $\alpha$ is a strict partial order $T$ on $\alpha$ with least element $0$ such that for all $\gamma < \alpha$: $\beta \mathrel T \gamma$ implies $\beta < \gamma$; $\{ \beta : \beta \mathrel T \gamma \}$ is wellordered by $T$; $\gamma$ is a successor ordinal iff it is a $T$-successor; and if $\gamma$ is a limit then $\{\beta : \beta \mathrel T \gamma\}$ is cofinal in $\gamma$. For a successor $\gamma$, $\operatorname{pred}_T(\gamma)$ is its immediate $T$-predecessor.

**The iteration game $\mathcal G_k(\mathcal M, \theta)$.** Let $k \le \omega$, $\mathcal M$ a $k$-sound premouse and $\theta$ an ordinal. Players I and II build a tree order $T$ on $\theta$, premice $\mathcal M_\alpha$ with $\mathcal M_0 = \mathcal M$, extenders $F_\alpha$, a set $D \subseteq \theta$ of drops, and embeddings $i_{\alpha, \beta}$ along $T$-branches that meet no drop.

- *Successor moves.* At move $\alpha + 1$, I must pick an extender $F_\alpha$ from the extender sequence of $\mathcal M_\alpha$ with $\operatorname{lh}(F_\xi) < \operatorname{lh}(F_\alpha)$ for all $\xi < \alpha$, or I loses. Let $\beta \le \alpha$ be least with $\operatorname{crit}(F_\alpha) < \nu(F_\beta)$, and let $\mathcal M^*_{\alpha+1} = \mathcal J^{\mathcal M_\beta}_\gamma$ for the largest $\gamma$ such that $F_\alpha$ is a pre-extender over $\mathcal J^{\mathcal M_\beta}_\gamma$. Put $\alpha + 1 \in D$ iff $\mathcal M^*_{\alpha+1} \triangleleft \mathcal M_\beta$. Let $n \le \omega$ be largest such that $\operatorname{crit}(F_\alpha) < \rho_n(\mathcal M^*_{\alpha+1})$ and, if $D \cap [0, \alpha+1]_T = \emptyset$, $n \le k$. Then $\mathcal M_{\alpha+1} = \operatorname{Ult}_n(\mathcal M^*_{\alpha+1}, F_\alpha)$ if this is wellfounded; otherwise II loses. Set $\operatorname{pred}_T(\alpha+1) = \beta$; if $\alpha+1 \notin D$, $i_{\beta, \alpha+1}$ is the canonical ultrapower embedding.
- *Limit moves.* At a limit $\lambda$, II must choose a branch $b$ of $T \restriction \lambda$ that is cofinal in $\lambda$ and wellfounded: $D \cap b$ is bounded in $\lambda$ and the direct limit of the models along $b$ past its last drop is wellfounded. Then $\mathcal M_\lambda$ is that direct limit, or II loses.

If no one has lost after $\theta$ moves, II wins.

**Definitions.** A *$k$-maximal iteration tree* on $\mathcal M$ is a partial play of $\mathcal G_k(\mathcal M, \theta)$ in which neither player has lost. Its length $\operatorname{lh}(\mathcal T)$ is the domain of its tree order, and $\mathcal M^{\mathcal T}_\alpha$, $E^{\mathcal T}_\alpha$ are its models and extenders. A *$(k, \theta)$-iteration strategy* for $\mathcal M$ is a winning strategy for II in $\mathcal G_k(\mathcal M, \theta)$, and $\mathcal M$ is *$(k, \theta)$-iterable* if it has one. A tree is *played according to* a strategy $\Sigma$ if II's choices in it are $\Sigma$'s. A branch $b$ *drops* (in model or degree) if $D \cap b \neq \emptyset$ or its eventual degree is below $k$.

The models of such a tree agree with one another below the lengths of its extenders, as on [agreement of models in an iteration tree](agreement-of-models-in-an-iteration-tree.md). “Mouse” is used informally for a sufficiently iterable premouse; how much iterability is meant has to be stated each time.

## Depends on

- [Fine extender sequences and premice](fine-extender-sequences-and-premice.md)
- [Extenders and their ultrapowers](extender-over-a-transitive-model.md)

## Proof depends on

None.

## Expansion

The [canonical ultrapower embedding lemma](canonical-embeddings-of-fine-structural-ultrapowers.md) shows that a degree-$n$ ultrapower map is an $n$-embedding. [Preservation under close ultrapowers](preservation-under-close-fine-structural-ultrapowers.md) records when subsets of the critical point, the next projectum, and the next standard parameter are preserved, and identifies the restriction of the ultrapower map to the next core. The [branch degree theorem](degree-along-iteration-tree-branches.md) records clauses 1–2 of Steel’s Theorem 3.8. A separate page is still needed for its “moreover” clause (preprint §3.1, p. 26): in the constant-degree case of clause 2, write $\pi=i_{\alpha+1,\beta}\circ i^*_{\alpha+1}$. If $D^{\mathcal T}\cap[0,\alpha]\ne\emptyset$ or $n<k$, then $\rho_{n+1}(\mathcal M^*_{\alpha+1})=\rho_{n+1}(\mathcal M_\beta)<\operatorname{crit}(\pi)$, $\pi(p_{n+1}(\mathcal M^*_{\alpha+1}))=p_{n+1}(\mathcal M_\beta)$, and $C_{n+1}(\mathcal M^*_{\alpha+1})=C_{n+1}(\mathcal M_\beta)$, where $C_{n+1}$ denotes the $(n+1)$-core. That page should also record the remark following the theorem: on the same interval without model drops, if $\mathcal M^*_{\alpha+1}$ is $(n+1)$-sound, $n+1\le\deg^{\mathcal T}(0)$ whenever $D^{\mathcal T}\cap[0,\alpha+1]_T=\emptyset$, and $\deg^{\mathcal T}(\alpha+1)=\deg^{\mathcal T}(\beta)=n$, the branch composite is the uncollapse map from $C_{n+1}(\mathcal M_\beta)$ to $C_n(\mathcal M_\beta)$. The precise definitions of $r\Sigma_n$ and the $\Sigma_n$ ultrapower, as well as the preservation proofs, remain to be supplied. Steel refers to Mitchell–Steel (1994), §4 for the hierarchy and construction and §§4.5–4.7 for the close-ultrapower and branch arguments.

## Sources

- [J. R. Steel, *An Outline of Inner Model Theory*, author's preprint dated October 26, 2006](https://math.berkeley.edu/~steel/papers/steel1.pdf): §2.4, the conventions on ρ₀, p₀ and 0-soundness and Definition 2.20 (p. 19), and the definition of Ult_n(M, E) after Lemma 2.23 (p. 20); §3, the discussion of linear iteration, comparison below a strong cardinal and moving generators beyond one (pp. 21–22); §3.1, Definitions 3.1–3.3 and the rules of G_k(M, θ) (pp. 22–25), Definition 3.4 and Lemma 3.5 (p. 25), Definition 3.7 and Definition 3.9 (p. 26), the remark on the informal use of ‘mouse’ (p. 27); §3.2, Definition 3.10 (p. 27). Published in M. Foreman and A. Kanamori (eds.), *Handbook of Set Theory*, Springer, 2010, pp. 1595–1684, [doi:10.1007/978-1-4020-5764-9_20](https://doi.org/10.1007/978-1-4020-5764-9_20); numbering and pages were checked in the preprint only.
