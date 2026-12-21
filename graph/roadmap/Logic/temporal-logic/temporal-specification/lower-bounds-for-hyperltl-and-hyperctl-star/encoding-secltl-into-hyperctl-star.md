# Encoding SecLTL into HyperCTL*

**Theorem (Clarkson, Finkbeiner, Koleini, Micinski, Rabe and Sánchez).** Let $\mathcal{V}_{\mathcal{I}}$ and $\mathcal{V}_{\mathcal{O}}$ be fixed disjoint finite sets of binary input and output variables, let $\Sigma = \mathrm{vals}(\mathcal{V}_{\mathcal{I}} \cup \mathcal{V}_{\mathcal{O}})$, and let $\psi$ be a [SecLTL](secltl.md) formula over $\mathcal{V}_{\mathcal{I}} \cup \mathcal{V}_{\mathcal{O}}$ without nested hide operators (in every subformula $\mathcal{H}_{H, O}\chi$, the release formula $\chi$ contains no $\mathcal{H}$). For each input-enabled transition system $M = (\mathcal{V}_{\mathcal{I}}, \mathcal{V}_{\mathcal{O}}, S, s_0, \delta)$, let $K_M$ be the [Kripke structure](../kripke-structures-with-initial-states.md) over the atomic propositions $\mathcal{V}_{\mathcal{I}} \cup \mathcal{V}_{\mathcal{O}}$ whose states are a fresh initial state $\iota$ and the pairs $(s, a) \in S \times \Sigma$, where $\iota$ has the empty label and $(s, a)$ has as label the set of variables in $\mathcal{V}_{\mathcal{I}} \cup \mathcal{V}_{\mathcal{O}}$ true under $a$, with transitions from $\iota$ to $(s', b)$ when $\delta(s_0, b) = s'$ and from $(s, a)$ to $(s', b)$ when $\delta(s, b) = s'$; this structure is finite with $|S| \cdot |\Sigma| + 1$ states and is total because $M$ is input-enabled (matching the single-initial-state total Kripke structures of [HyperCTL*](../hyperctl-star.md)). Then there is a [HyperCTL*](../hyperctl-star.md) formula $\varphi$ over $\mathcal{V}_{\mathcal{I}} \cup \mathcal{V}_{\mathcal{O}}$, depending only on $\psi$, $\mathcal{V}_{\mathcal{I}}$ and $\mathcal{V}_{\mathcal{O}}$, such that for every input-enabled transition system $M = (\mathcal{V}_{\mathcal{I}}, \mathcal{V}_{\mathcal{O}}, S, s_0, \delta)$, $M \models \psi$ if and only if $K_M \models \varphi$. Moreover, when the hide operator $\mathcal{H}$ does not occur in the scope of temporal operators in $\psi$, $\varphi$ can be chosen as a [HyperLTL](../hyperltl.md) formula.

## Depends on

- [SecLTL](secltl.md)
- [HyperCTL*](../hyperctl-star.md)
- [HyperLTL](../hyperltl.md)
- [Kripke structures with initial states](../kripke-structures-with-initial-states.md)

## Proof depends on

None.

## Remarks

The source's claims beyond the statement above. Clarkson et al. state Theorem 4 for arbitrary SecLTL formulas without ruling out nested hide operators (Section 5.3, Theorem 4, p. 12 of the authors' proceedings copy and arXiv:1401.4492v2), in a semantics that also allows extending a Kripke structure with unconstrained fresh atomic propositions outside its alphabet (Section 4, p. 8). General SecLTL can express dynamic creation of secrets and cannot be encoded in HyperLTL (Section 4, p. 9, and Section 5.3, p. 12). Combined with the PSPACE-hardness of SecLTL model checking in the size of the system, the encoding yields PSPACE-hardness of HyperCTL* model checking in the size of the Kripke structure for a fixed specification of alternation depth at least $1$ (Section 5.3, p. 12).

## Sources

- M. R. Clarkson, B. Finkbeiner, M. Koleini, K. K. Micinski, M. N. Rabe and C. Sánchez, "Temporal logics for hyperproperties", in *Principles of Security and Trust (POST 2014)*, Lecture Notes in Computer Science 8414, Springer, 2014, pp. 265–284, doi:[10.1007/978-3-642-54792-8_15](https://doi.org/10.1007/978-3-642-54792-8_15); read in the authors' proceedings copy (<https://software.imdea.org/~cesar/papers/clarkson14temporal.pdf>) and in the companion extended version arXiv:1401.4492v2 (<https://arxiv.org/abs/1401.4492v2>), which share the same section, theorem and page numbers here: Section 4 (pp. 8–9), Section 5.3, Theorem 4 (p. 12), and Section 6 (p. 14).
