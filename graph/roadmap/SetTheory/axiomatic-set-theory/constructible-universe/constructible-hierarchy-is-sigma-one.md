# The constructible hierarchy is Σ₁-definable

There is a $\Sigma_1$ formula $\varphi(\alpha, y)$ of the language of set theory that defines the
constructible hierarchy in ZF: ZF proves that for every ordinal $\alpha$ and every $y$, $y = L_\alpha$
if and only if $\varphi(\alpha, y)$. One such formula says that $\alpha$ is an ordinal and there is a
function $h$ with domain $\alpha + 1$ and $h(\alpha) = y$ such that

1. for every $\beta \le \alpha$ and every $\gamma < \beta$, $\mathrm{Def}(h(\gamma)) \subseteq h(\beta)$; and
2. for every $\beta \le \alpha$ and every $x \in h(\beta)$, there is $\gamma < \beta$ with
   $x \in \mathrm{Def}(h(\gamma))$.

Together the two clauses say $h(\beta) = \bigcup_{\gamma < \beta} \mathrm{Def}(h(\gamma))$ for every
$\beta \le \alpha$. Clause 2 at $\beta = 0$ forces $h(0) = \emptyset = L_0$; since the hierarchy is
increasing, the clauses give $h(\beta + 1) = \mathrm{Def}(h(\beta))$ and
$h(\lambda) = \bigcup_{\beta < \lambda} h(\beta)$ for limit $\lambda \le \alpha$, so $h(\beta) = L_\beta$. The
relation $Y = \mathrm{Def}(X)$ is $\Sigma_1$, every quantifier in the two clauses is bounded, and in ZF
the $\Sigma_1$ formulas are closed under conjunction, bounded quantification and existential
quantification, so $\varphi$ is $\Sigma_1$.

## Depends on

- [The constructible hierarchy and the constructible universe L](constructible-hierarchy.md)
- [Definable power set](definable-power-set.md)
- [Σ₁ formulas are upward absolute for transitive classes](../transitive-models-and-absoluteness/sigma-one-upward-absoluteness.md)

## Proof depends on

- [Codes of formulas and internal satisfaction](../transitive-models-and-absoluteness/codes-of-formulas-and-satisfaction.md)

## Sources

- Alexandre Miquel, *An Introduction to Forcing*, graduate course notes, Facultad de Ingeniería,
  Universidad de la República, Montevideo, 2014, Chapter 2, Facts 2.23–2.28 ($\Sigma_1$
  definitions of $\mathrm{Form}$, truth values and $\mathrm{Def}$), Fact 2.29 (its auxiliary formula
  $\varphi(\alpha, h)$ asks for $\mathrm{dom}(h) = \alpha$ and has the two clauses over $\beta < \alpha$;
  $y = L_\alpha$ is then stated as $\varphi(\alpha + 1, h)$ with $y = h(\alpha)$, which gives the two
  clauses above over all $\beta \le \alpha$), and Section 2.3.1 (the definition
  $L_\alpha = \bigcup_{\beta < \alpha} \mathrm{Def}(L_\beta)$, its monotonicity and the three cases), with
  Chapter 1, Proposition 1.31 and Exercises 1.13 and 1.14 (closure of the $\Sigma_1$ formulas in ZF
  under bounded quantification, which uses the Collection Scheme),
  <https://www.fing.edu.uy/~amiquel/forcing/forcing-chap2.pdf>,
  <https://www.fing.edu.uy/~amiquel/forcing/forcing-chap1.pdf>.
