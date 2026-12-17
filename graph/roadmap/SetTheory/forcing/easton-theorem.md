# Easton's theorem on the continuum function at regular cardinals

Let $M$ be a countable transitive model of ZFC + GCH. In $M$, let $F \in M$ be a function whose
domain is a set of infinite regular cardinals and whose values are cardinals, such that for all
$\kappa, \lambda \in \mathrm{dom}(F)$:

1. $F(\kappa) > \kappa$;
2. $F(\kappa) \le F(\lambda)$ whenever $\kappa \le \lambda$;
3. $\mathrm{cf}(F(\kappa)) > \kappa$.

Then there is a generic extension $M[G]$ of $M$ such that $M$ and $M[G]$ have the same cardinals and
the same cofinalities, and $M[G] \models 2^\kappa = F(\kappa)$ for every $\kappa \in \mathrm{dom}(F)$.

Here $F$ is a set in $M$, so the theorem controls $2^\kappa$ on a set of infinite regular cardinals at once;
it says nothing about singular cardinals.

## Depends on

- [The generic model theorem](generic-extensions/generic-model-theorem.md)
- [ZFC: Zermelo–Fraenkel set theory with the axiom of choice](../axiomatic-set-theory/zermelo-fraenkel-axioms/zfc-axioms.md)
- [The generalized continuum hypothesis as a sentence of the language of set theory](../axiomatic-set-theory/zermelo-fraenkel-axioms/gch-sentence.md)

## Proof depends on

- [The Δ-system lemma for small sets](../infinitary-combinatorics/delta-systems/delta-system-lemma-for-small-sets.md): in the ground model, the chain-condition argument uses the cardinal-arithmetic hypothesis of the generalized Δ-system lemma.
- [The generic model theorem](generic-extensions/generic-model-theorem.md): the Easton product yields a generic extension of ZFC. The closure, product and name-counting lemmas still needed for the proof are identified below.
- [Forcing notions and generic filters](generic-extensions/generic-filter.md)

## Expansion

The source forces with the Easton product of the forcings
$P_\kappa = \mathrm{Fn}(F(\kappa) \times \kappa, 2, \kappa)$, $\kappa \in \mathrm{dom}(F)$: conditions
are functions $p$ on $\mathrm{dom}(F)$ with $p(\kappa) \in P_\kappa$ whose support has fewer than
$\lambda$ elements below each regular $\lambda$. A good expansion links pages for regular cardinals and cofinality, as computed inside $M$, among
the statement prerequisites, and has separate pages for: the
$\theta$-chain condition and $\theta$-closure, and the preservation of cardinals by $\theta$-cc and
by $\theta$-closed forcing (Koepke, Definition 90, Lemmas 92–93 and 95–97); the product lemma
(Theorem 102); the general Δ-system lemma under the hypothesis
$\forall \alpha < \theta\ |\alpha^{<\kappa}| < \theta$ (Lemma 112), which belongs to infinitary
combinatorics; the splitting of the Easton product at a regular $\lambda$ into a
$\lambda^+$-closed part and a part with the $\lambda^+$-chain condition (Lemmas 111 and 113); the
lemma that functions $\lambda \to M$ in the product extension already lie in the extension by the
chain-condition part (Lemma 114); and the counting of names giving $2^\kappa \le F(\kappa)$.

- Define, for $\kappa \in \mathrm{dom}(F)$, the forcing $P_\kappa = \mathrm{Fn}(F(\kappa) \times \kappa, 2, \kappa)$ of functions into $2$ with domain a subset of $F(\kappa) \times \kappa$ of size less than $\kappa$, ordered by reverse inclusion (Koepke, 2013, proof of Theorem 110).
- Define the Easton product $P$: the functions $p$ on $\mathrm{dom}(F)$ with $p_\kappa \in P_\kappa$ whose support $\{\kappa : p_\kappa \ne \emptyset\}$ meets every regular cardinal $\gamma$ in fewer than $\gamma$ points, ordered coordinatewise (Koepke, 2013, proof of Theorem 110).
- Define, for a cardinal $\lambda$, the parts $P_{\le\lambda}$ and $P_{>\lambda}$ of $P$: the conditions with support contained in $\lambda^+$ and the conditions with support disjoint from $\lambda^+$ (Koepke, 2013, proof of Theorem 110).
- Prove that $P$ is isomorphic to $P_{>\lambda} \times P_{\le\lambda}$ (stated without proof in Koepke, 2013, proof of Theorem 110).
- Prove that $G \subseteq P \times Q$ is $M$-generic if and only if $G = G_1 \times G_2$ with $G_1$ an [$M$-generic filter](generic-extensions/generic-filter.md) on $P$ and $G_2$ an $M[G_1]$-generic filter on $Q$ (Koepke, 2013, Theorem 102).
- Prove that $M[G_1 \times G_2] = M[G_1][G_2]$ for such filters (Koepke, 2013, Theorem 102).
- Define the $\theta$-chain condition of a forcing as the property that every antichain in it has fewer than $\theta$ elements (Koepke, 2013, Definition 90).
- Define a forcing to be $\theta$-closed when every chain in it with fewer than $\theta$ elements has a lower bound (Koepke, 2013, Definition 94).
- Prove that $P_{>\lambda}$ is $\lambda^+$-closed in $M$ (stated without proof in Koepke, 2013, Lemma 111).
- Prove that for regular $\lambda$ the forcing $P_{\le\lambda}$ has the $\lambda^+$-chain condition in $M$ (Koepke, 2013, Lemma 113).
- Prove that if $P'$ is $\lambda^+$-closed and $Q$ has the $\lambda^+$-chain condition in $M$, then every function from $\lambda$ to $M$ in $M[G \times H]$ lies in $M[H]$ (Koepke, 2013, Lemma 114).
- Prove that in a generic extension by a $\theta$-chain condition forcing, every function $f\colon \alpha \to \beta$ is covered by some $F\colon \alpha \to M$ in $M$ with $f(\xi) \in F(\xi)$ and $|F(\xi)|^M < \theta$ for all $\xi < \alpha$ (Koepke, 2013, Lemma 92).
- Prove that a forcing with the $\theta$-chain condition keeps every regular cardinal $\mu \ge \theta$ of $M$ regular (used without proof in Koepke, 2013, proof of Theorem 110).
- Prove that if a regular cardinal $\mu$ of $M$ has in $M[G]$ a cofinal map from some $\lambda < \mu$ that is regular in $M$, then such a map lies in $M[G_{\le\lambda}]$ (Koepke, 2013, proof of Theorem 110).
- Prove that for $\kappa \in \mathrm{dom}(F)$ the projection $G_\kappa = \{p_\kappa : p \in G\}$ is $M$-generic for $P_\kappa$ (stated without proof in Koepke, 2013, proof of Theorem 110).
- Prove that for $\kappa \in \mathrm{dom}(F)$ the filter $G_\kappa$ yields $F(\kappa)$ pairwise distinct subsets of $\kappa$ in $M[G]$ (Koepke, 2013, proof of Theorem 110).
- Prove that every subset of $\kappa$ in $M[G]$ lies in $M[G_{\le\kappa}]$ (Koepke, 2013, proof of Theorem 110).
- Prove that $|P_{\le\kappa}| \le F(\kappa)$ in $M$ for $\kappa \in \mathrm{dom}(F)$ (used without proof in Koepke, 2013, proof of Theorem 110).
- Prove that every subset of $\kappa$ in $M[G_{\le\kappa}]$ is the value of one of at most $F(\kappa)$ names in $M$ (used without proof in Koepke, 2013, proof of Theorem 110).

## Sources

- Peter Koepke, *Models of Set Theory I*, lecture notes, University of Bonn, summer semester 2013,
  Section 18, Theorem 110 (attributed to Easton) and Lemmas 111–114, with Sections 15–16 for the
  chain condition, closure and product lemmas,
  <http://www.math.uni-bonn.de/ag/logik/teaching/2013SS/models_of_set_theory_1/Skript.pdf>.
