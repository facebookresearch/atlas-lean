# Solvability of network coding is undecidable

No algorithm decides whether a network, with given source messages available at and demanded by its nodes, admits a coding scheme over some finite alphabet; consequently the alphabet size a solvable network may need is not bounded by any computable function.

**Networks (Li, following Dougherty, Freiling and Zeger).** A *network* is a finite acyclic [directed multigraph](../../../Biology/bioinformatics/walks-and-path-covers-in-assembly-graphs/omnitigs-and-safe-walks-in-genome-assembly/multigraph.md) $(\mathcal{N}, \mathcal{L})$ with source messages $M_1, \dots, M_n$; each node $v$ has access to the messages with indices in a set $\mathcal{C}_v \subseteq \{1, \dots, n\}$ and demands those with indices in $\mathcal{D}_v$. For an alphabet size $q \ge 2$, the messages are independent and uniformly distributed on sets of size $q$, and each edge $f$ carries a signal $X_f$ taking at most $q$ values. Writing $Y \le_\iota X$ when $Y$ is a function of $X$, the *coding constraint* is that, for every node $v$, the demanded messages and the signals on the outgoing edges of $v$ are functions of the accessible messages and the signals on the incoming edges:

$$
\bigl(M_{\mathcal{D}_v}, X_{\mathrm{out}(v)}\bigr) \le_\iota \bigl(M_{\mathcal{C}_v}, X_{\mathrm{in}(v)}\bigr).
$$

The network is *solvable* if for some $q \ge 2$ there are such messages and signals satisfying every coding constraint.

**Theorem (Li).** It is undecidable, given a network, whether it is solvable (Theorem 22 of the source).

The source also proves that for every fixed $c \ge 2$ it is undecidable, given a network, whether it is solvable with alphabet size $q = c^m$ for some $m \ge 1$, that is, with messages and signals that are blocks of symbols from an alphabet of size $c$ (Theorem 23). Writing $q_{\max}(m)$ for the largest minimum alphabet size of a solvable network with at most $m$ nodes, $m$ edges and $m$ source messages, there is no computable function $f$ with $q_{\max}(m) = O(f(m))$ (Corollary 30). Network coding for multiple unicast networks, and index coding, are undecidable as well, through known reductions to them. Earlier, Kühne and Yashfe proved that the existence of a vector linear network code is undecidable.

## Depends on

- [Directed multigraph](../../../Biology/bioinformatics/walks-and-path-covers-in-assembly-graphs/omnitigs-and-safe-walks-in-genome-assembly/multigraph.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on


- [The base-network constraints characterize the Fano–non-Fano condition](base-network-functional-constraints.md)

## Expansion

The reduction starts with Slobodskoi’s undecidability theorem for the uniform word problem for finite groups and the passage to the product-relations presentation in (23). For a finite group $G$ and a finite field $F$, the left regular action $L_g$ on the space $F^G$ of functions $G\to F$ is given by $(L_gx)(h)=x(g^{-1}h)$. It embeds $G$ faithfully into the automorphism group of the additive group of $F^G$. Proposition 24 bounds the rank of $L_g-\mathrm{id}_{F^G}$ below by $|G|/2$ for each nonidentity $g$.

The linked characterization describes the distinguished variables of the Dougherty–Freiling–Zeger base network and uses the criterion that reduces the Fano–non-Fano condition to the six triple tests and mutual independence of the three sources. The proof also needs the wiring in Figure 2 and the existence and converse realization of an abelian group labeling (Propositions 6 and 12). The subsequent construction represents endomorphisms by signals and uses subnetworks to enforce identity, invertibility, equality, and composition of the represented automorphisms. The final network uses these tests and a single edge with a smaller alphabet than the paired edges. Proposition 29 identifies solvability of that network with the existence of a finite-group assignment satisfying the given relations but violating the target equation, including when alphabet sizes are restricted to positive powers of a fixed integer base at least two.

Corollary 30 uses Rasala Lehman’s exhaustive-search argument: a computable upper bound on the minimum alphabet size of solvable networks would make the search over alphabet sizes and local coding functions finite, yielding a decision procedure contrary to Theorem 22. An eventual computable bound suffices because the finitely many exceptional sizes can be covered by constants.

## Sources

- C. T. Li, "Undecidability of network coding, conditional information inequalities, and conditional independence implication", IEEE Transactions on Information Theory 69 (2023), no. 6, 3493–3510, https://doi.org/10.1109/TIT.2023.3247570; read in arXiv:2205.11461v3 (Section IV, Theorems 22 and 23 and Corollary 30, and the introduction of arXiv:2205.11461v3).
