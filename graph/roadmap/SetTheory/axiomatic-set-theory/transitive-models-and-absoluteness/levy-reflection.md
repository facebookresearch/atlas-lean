# Lévy reflection theorem

Work in ZF. Let $(W_\alpha)_{\alpha \in \mathrm{On}}$ be a class-sequence of sets, defined by a
formula, that is *continuous*: $W_\alpha \subseteq W_\beta$ whenever $\alpha < \beta$, and
$W_\lambda = \bigcup_{\alpha < \lambda} W_\alpha$ for every limit ordinal $\lambda$; let
$W = \bigcup_{\alpha \in \mathrm{On}} W_\alpha$. Then for every finite list
$\varphi_0(\vec x), \dots, \varphi_{n-1}(\vec x)$ of formulas of the language of set theory, ZF
proves: for every ordinal $\theta_0$ there is a limit ordinal $\theta > \theta_0$ such that each
$\varphi_i$ is absolute between $W_\theta$ and $W$, that is,

$$\forall \vec x \in W_\theta\ \bigl(\varphi_i^{W_\theta}(\vec x) \leftrightarrow \varphi_i^{W}(\vec x)\bigr) \quad (i < n).$$

In particular, for the cumulative hierarchy, whose union is the universe under Foundation, every
finite list of formulas is reflected by some $V_\theta$ with $\theta$ arbitrarily large:
$\forall \vec x \in V_\theta\,(\varphi_i^{V_\theta}(\vec x) \leftrightarrow \varphi_i(\vec x))$.
The theorem is a schema, one theorem of ZF for each finite list; it gives no single set reflecting
all formulas at once.

## Depends on

- [Zermelo–Fraenkel set theory ZF as a first-order theory](../zermelo-fraenkel-axioms/zf-axioms.md)
- [Relativization and transitive models of set theory](relativization-and-transitive-models.md)
- [The cumulative hierarchy in ZF](../rank-and-the-von-neumann-hierarchy/cumulative-hierarchy.md)

## Proof depends on

- [Replacement in ZF](../zermelo-fraenkel-axioms/zf-axioms.md)
- [Recursive clauses for relativization](relativization-and-transitive-models.md)
- [The cumulative hierarchy in ZF](../rank-and-the-von-neumann-hierarchy/cumulative-hierarchy.md)
- [Foundation holds if and only if every set lies in the cumulative hierarchy](../rank-and-the-von-neumann-hierarchy/foundation-iff-every-set-in-cumulative-hierarchy.md)

## Expansion

State the missing prerequisites in first-order ZF, not for ordinals of the ambient type theory.

- For each existential subformula and parameter tuple, define the first stage containing a
  witness, with the matrix evaluated in $W$. Specify the case of no witness and the bound
  needed for all tuples from one stage.
- State the closure lemma in terms of those witness indices. Specify the recursion on $\omega$
  and the ordinal suprema needed to obtain a limit stage above $\theta_0$ that contains a
  witness whenever one exists in $W$ for parameters from that stage.
- Formulate the induction on a finite list enlarged to include all its subformulas. Require
  witnesses only for existential entries of this list, not for all formulas.
- For the application to $V_\alpha$, establish monotonicity at all stages and continuity at limits.

## Sources

- Peter Koepke, *Models of Set Theory I*, lecture notes, University of Bonn, summer semester 2013,
  Section 3, Definition 7 and Theorem 8 (Lévy reflection theorem) (not read; unverified),
  <http://www.math.uni-bonn.de/ag/logik/teaching/2013SS/models_of_set_theory_1/Skript.pdf>.
- Alexandre Miquel, *An Introduction to Forcing*, graduate course notes, Facultad de Ingeniería,
  Universidad de la República, Montevideo, 2014, Chapter 2, Theorem 2.20 (reflection scheme)
  (not read; unverified),
  <https://www.fing.edu.uy/~amiquel/forcing/forcing-chap2.pdf>.
- Possible reference for the recursion and ordinal prerequisites only: Jonathan Pila,
  *B1.2 Set Theory*, University of Oxford lecture notes, Michaelmas Term 2022, §4, Proposition 4.4,
  Definition 4.5 and Theorem 4.6, pp. 13–14; §5, proof of Theorem 5.1, claims 1–4, p. 16;
  §7, Definition 7.1 and Theorem 7.2, pp. 19–20; §12, Definition 12.3 and Propositions 12.4–12.5,
  pp. 32–33, Definition 12.9 and Theorem 12.11, pp. 34–35; §13, Theorem 13.1, p. 35
  (not read; unverified),
  <https://courses.maths.ox.ac.uk/pluginfile.php/30839/mod_resource/content/1/SetTheoryMT22.pdf>.
