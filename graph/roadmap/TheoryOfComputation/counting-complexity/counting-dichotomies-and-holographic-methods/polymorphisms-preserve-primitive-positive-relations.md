# Polymorphisms preserve primitive-positive relations

**Lemma (Dyer–Richerby, Lemma 4).** Let $D$ be a finite domain, let $\Gamma$ be a finite set of relations on $D$ that includes equality, and let $m:D^3\to D$. An operation preserves a relation when applying it coordinatewise to any three tuples in the relation gives another tuple in the relation. Then $m$ preserves every relation in $\Gamma$ if and only if it preserves every relation defined by a primitive-positive formula over $\Gamma$, that is, an existentially quantified conjunction of relation atoms from $\Gamma$.

**Proof.** Preservation of an atom is the hypothesis. If three assignments satisfy a conjunction, applying $m$ coordinatewise preserves each conjunct and therefore the conjunction. For an existential formula, choose witnesses for each of the three assignments to the free variables. Applying $m$ to the full assignments gives another satisfying assignment, whose quantified coordinates witness the result on the free variables. Conversely, every relation in $\Gamma$ is defined by a single atom.

## Sources

- M. Dyer and D. Richerby, “An effective dichotomy for the counting constraint satisfaction problem,” *SIAM Journal on Computing* 42(3):1245–1274, 2013, [doi:10.1137/100811258](https://doi.org/10.1137/100811258). [arXiv:1003.3879v4](https://arxiv.org/pdf/1003.3879v4), §§2.1–2.3, pp. 5–6, and §3, Lemma 4, p. 8.
