# Cardinality bound for Σ₁-defined operations

Work in ZFC. Let $\varphi(x, y)$ be a $\Sigma_1$ formula such that ZFC proves that $\varphi$ defines
a functional relation $y = f(x)$ on its domain. Then for every $x$ in the domain of $f$,

$$|f(x)| \le \max(|\mathrm{TC}(x)|, \aleph_0),$$

where $\mathrm{TC}(x) = \bigcup_{n \in \omega} \bigcup^n x$ is the transitive closure of $x$, the least
transitive set containing $x$ as a subset. This is a schema, one theorem of ZFC for each such
formula.

## Depends on

- [ZFC: Zermelo–Fraenkel set theory with the axiom of choice](../zermelo-fraenkel-axioms/zfc-axioms.md)
- [Σ₁ formulas are upward absolute for transitive classes](../transitive-models-and-absoluteness/sigma-one-upward-absoluteness.md)
- [Transitive set](../transitive-sets-and-von-neumann-ordinals/transitive-set.md)

## Proof depends on

- [Lévy reflection theorem](../transitive-models-and-absoluteness/reflection-theorem.md)
- [Countable elementary submodels of (M, ∈)](../transitive-models-and-absoluteness/countable-elementary-submodel.md)
- [Mostowski collapse of an extensional set](../transitive-models-and-absoluteness/mostowski-collapse.md)

## Sources

- Alexandre Miquel, *An Introduction to Forcing*, graduate course notes, Facultad de Ingeniería,
  Universidad de la República, Montevideo, 2014, Chapter 2, Proposition 2.40 and its proof (reflect
  $\varphi$ to some $V_\beta$ containing $x$, take an elementary submodel of $(V_\beta, \in)$ of
  cardinality at most $\max(|\mathrm{TC}(x)|, \aleph_0)$ containing $\mathrm{TC}(\{x\})$, collapse it,
  and use upward absoluteness of $\varphi$), <https://www.fing.edu.uy/~amiquel/forcing/forcing-chap2.pdf>.
