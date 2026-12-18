# Decidability of confluence of finite ground term rewriting systems

Confluence of finite ground term rewriting systems is decidable, by representing their rewrite relations with ground tree transducers, although confluence of arbitrary finite term rewriting systems is undecidable.

**Theorem (Dauchet, Heuillard, Lescanne and Tison, 1990).** Let $F$ be a finite signature and $\mathcal R$ a finite set of rewrite rules $l \to r$ in which $l$ and $r$ are ground terms over $F$ (a finite ground term rewriting system). It is decidable, given $F$ and $\mathcal R$, whether the rewrite relation $\to_{\mathcal R}$ on ground terms over $F$ is confluent: whether $s \to^*_{\mathcal R} t_1$ and $s \to^*_{\mathcal R} t_2$ always imply $t_1 \to^*_{\mathcal R} u$ and $t_2 \to^*_{\mathcal R} u$ for some $u$. By contrast, confluence of arbitrary finite term rewriting systems, with variables, is undecidable.

## Expansion

The proof follows the authors' INRIA report RR-0675, the predecessor of the journal paper. *Ground tree transducers.* A tree automaton $G$ over $F$ with state set $E_G$ is a finite rewriting system on terms over $F \cup E_G$ with rules $f(e_1, \dots, e_n) \to e$ and $e \to e'$ ($f \in F$ of arity $n$, $e_i, e, e' \in E_G$). A ground tree transducer (GTT) is a pair $T = (G, D)$ of tree automata, and its relation $R(T)$ on ground terms over $F$ is defined by: $(t, t') \in R(T)$ if and only if $t \to^{\ast}_G u \leftarrow^{\ast}_D t'$ for some term $u$ over $F \cup E_G \cup E_D$; equivalently, $t = c(t_1, \dots, t_n)$ and $t' = c(t'_1, \dots, t'_n)$ for a common context $c$ and terms with $t_i \to^{\ast}_G e_i \leftarrow^{\ast}_D t'_i$ for interface states $e_i \in E_G \cap E_D$ ($n = 0$ is allowed, so $R(T)$ is reflexive). By §3 of the report, GTT relations are effectively closed under inverse, composition and iteration (reflexive-transitive closure), and the precongruence closure of a union of GTT relations is a GTT relation. By §4, the relation $\to^{\ast}_{\mathcal R}$ of a finite ground system is effectively a GTT relation: a rule $s \to t$ gives the GTT $(G_s, D_t)$ in which $G_s$ reduces a term to a designated state $e_s$ exactly when the term is $s$, $D_t$ reduces a term to a designated state $e_t$ exactly when the term is $t$, and $G_s$ has the additional transition $e_s \to e_t$; the relation $\to^{\ast}_{\mathcal R}$ is then obtained from these GTTs by the precongruence closure of their union followed by iteration. Confluence is the inclusion

$$
{\leftarrow^{\ast}_{\mathcal R}} \circ {\to^{\ast}_{\mathcal R}} \ \subseteq\ {\to^{\ast}_{\mathcal R}} \circ {\leftarrow^{\ast}_{\mathcal R}}
$$

of the peak relation in the joinability relation, and both sides are GTT relations by the closure properties, computable from $\mathcal R$.

*Deciding inclusion of two GTT relations* (§5 of the report). Let $\sharp$ be a new binary symbol not in $F$. Encode a pair of ground terms over $F$ by the term $\langle t, t' \rangle$ over $F \cup \{\sharp\}$ defined by $\langle f(t_1, \dots, t_n), f(t'_1, \dots, t'_n) \rangle = f(\langle t_1, t'_1 \rangle, \dots, \langle t_n, t'_n \rangle)$ when both terms have the same root symbol $f$, and $\langle t, t' \rangle = \sharp(t, t')$ otherwise. This is the normal form of $\sharp(t, t')$ for the rules $\sharp(f(x_1, \dots, x_p), f(y_1, \dots, y_p)) \to f(\sharp(x_1, y_1), \dots, \sharp(x_p, y_p))$, which push $\sharp$ down through common root symbols; the map $(t, t') \mapsto \langle t, t' \rangle$ is injective, since both components are recovered by projecting. The *tensorial product* of a GTT $T$ is $L(T) = \{\langle t, t' \rangle : (t, t') \in R(T)\}$. From $T$ the report constructs a bottom-up tree automaton $A(T)$ over $F \cup \{\sharp\}$ recognizing $L(T)$. Its states are the states of $G$, a copy of the states of $D$, pairs of a state of $G$ and a state of $D$, and one final state $\mathrm{ok}$. It runs $G$ and the copy of $D$ on the two arguments of each $\sharp$ and the product of $G$ and $D$ on the common part below a cut. It enters $\mathrm{ok}$ from a pair state $(e, e)$ with $e$ in the interface, and propagates $\mathrm{ok}$ through the common context $c$; Theorem 1 of §5 shows that $A(T)$ accepts exactly the encodings $\langle t, t' \rangle$ of the pairs $(t, t') \in R(T)$. Since the encoding is injective, $R(T) \subseteq R(T')$ if and only if $L(T) \subseteq L(T')$ (Corollary 1). Inclusion of regular tree languages is decidable: determinize and complement $A(T')$ relative to all terms over $F \cup \{\sharp\}$, intersect with $A(T)$ by the product construction, and test the resulting automaton for emptiness, so that $L(T) \subseteq L(T')$ holds exactly when $L(T) \setminus L(T')$ is empty. This gives Corollary 2 (inclusion of GTT relations is decidable) and Corollary 3 (confluence of ground term rewriting systems is decidable).

Key unstated prerequisites needed before this node is ready for formalization:

- Ground tree transducers, the relation $R(T)$, and the effective closure of GTT relations under inverse, composition and iteration (§3 of the report).
- The construction of a GTT for $\to^{\ast}_{\mathcal R}$ from a finite ground system, and the reduction of confluence to inclusion of the peak relation in the joinability relation (§4).
- The injective encoding $\langle t, t' \rangle$, the automaton $A(T)$ for the tensorial product, and the equivalence $R(T) \subseteq R(T')$ iff $L(T) \subseteq L(T')$ (§5, Theorem 1 and Corollary 1).
- Determinization, complementation, product and emptiness of bottom-up finite tree automata.

## Depends on

None.

## Proof depends on

- [Bottom-up finite tree automata](../../../../TheoryOfComputation/omega-automata-and-games/logic-and-tree-automata/bottom-up-finite-tree-automata.md)
- [Determinization, closure and decision properties of regular tree languages](../../../../TheoryOfComputation/omega-automata-and-games/logic-and-tree-automata/determinization-closure-and-decision-properties.md)

## Sources

- M. Dauchet, T. Heuillard, P. Lescanne and S. Tison, "Decidability of the confluence of finite ground term rewrite systems and of other related term rewrite systems", Information and Computation 88(2) (1990), 187–201, [doi:10.1016/0890-5401(90)90015-A](https://doi.org/10.1016/0890-5401%2890%2990015-A) (main theorem: decidability of confluence of finite ground term rewriting systems).
- P. Lescanne, T. Heuillard, M. Dauchet and S. Tison, "Decidability of the confluence of ground term rewriting systems", Research Report RR-0675, INRIA, 1987, [https://inria.hal.science/inria-00075878](https://inria.hal.science/inria-00075878) (§3: closure of GTT relations; §4: reduction of confluence to inclusion of GTT relations; §5: the tensorial-product encoding, Theorem 1 and Corollaries 1–3).
