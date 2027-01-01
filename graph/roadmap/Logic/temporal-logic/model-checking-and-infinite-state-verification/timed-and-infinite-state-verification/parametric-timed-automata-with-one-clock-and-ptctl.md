# Discrete-time parametric timed automata with one clock, and parametric timed CTL

Fix a finite set $\Theta$ of parameters, which take values in $\mathbb{N}$, and one clock $x$. A *linear term* is
$c_0 + c_1 \theta_1 + \dots + c_m \theta_m$ with $c_i \in \mathbb{N}$ and $\theta_i \in \Theta$.

**Automata.** A **parametric timed automaton** $\mathsf{A} = (Q, E, \mathsf{L}, \mathsf{I})$ has a finite set $Q$ of states, a labelling
$\mathsf{L}$ of the states by sets of atomic propositions, and an invariant $\mathsf{I}(q) \in \mathsf{G}$ for each state $q$, where
$\mathsf{G}$ is the set of finite conjunctions, possibly empty, of comparisons of $x$ with linear terms. Its edges are elements of
$Q \times \{0, 1\} \times \mathsf{G} \times 2^{\{x\}} \times Q$: a time increment $\tau$, a guard, and an optional reset of $x$.

Let $v \colon \Theta \to \mathbb{N}$ be a valuation. A configuration is a pair $(q, x)$ with $x \in \mathbb{N}$. There is a transition of
duration $\tau$ from $(q, x)$ to $(q', x')$ if $x$ satisfies $\mathsf{I}(q)$, some edge $(q, \tau, g, r, q')$ has a guard $g$ that is
satisfied by $x + \tau$, $x'$ is $0$ if the edge resets $x$ and $x + \tau$ otherwise, and $x'$ satisfies $\mathsf{I}(q')$, all under
$v$. A **run** is an infinite sequence of transitions of infinite total duration.

**Formulas.** The quantifier-free formulas are built from atomic propositions $\sigma$ and comparisons $\alpha \sim \beta$ of linear terms
with $\neg$, $\vee$, $\mathsf{EX}$ and the operators $\varphi\, \mathsf{EU}_{\sim \alpha}\, \psi$ and $\varphi\, \mathsf{AU}_{\sim \alpha}\, \psi$, where
$\sim$ is one of $<, \le, =, \ge, >$. A **PTCTL** formula is a block of quantifiers $\exists \theta$ and $\forall \theta$ over parameters followed by
a quantifier-free formula. Under a valuation $v$, at a configuration $(q, x)$:

- $\sigma$ holds if some run starts at $(q, x)$ and $\sigma \in \mathsf{L}(q)$;
- $\alpha \sim \beta$ holds if some run starts at $(q, x)$ and $v(\alpha) \sim v(\beta)$;
- $\mathsf{EX}\, \varphi$ holds if $\varphi$ holds at the second configuration of some run from $(q, x)$;
- $\varphi\, \mathsf{EU}_{\sim \alpha}\, \psi$ holds if some run from $(q, x)$ reaches, after a finite number of transitions of total duration $t$ with
  $t \sim v(\alpha)$, a configuration at which $\psi$ holds, and $\varphi$ holds at all earlier configurations of the run;
- $\varphi\, \mathsf{AU}_{\sim \alpha}\, \psi$ holds if every run from $(q, x)$ has this property.

The connectives $\neg$ and $\vee$ and the quantifiers over parameters are read as usual. The *model checking problem* asks, given
$\mathsf{A}$, a configuration $(q, x_0)$ and a PTCTL formula $f$ without free parameters, whether $f$ holds at $(q, x_0)$; the quantified
parameters are those of $\mathsf{A}$.

## Expansion

A good expansion first checks the definitions, in particular the form of the linear terms and the clauses that ask for a run,
against Definitions 2.2 to 2.5 of the source.

## Depends on

None.

## Sources

- V. Bruyère and J.-F. Raskin, "Real-time model-checking: parameters everywhere", *Logical Methods in Computer Science* 3(1),
  paper 7, 2007, doi:[10.2168/LMCS-3(1:7)2007](https://doi.org/10.2168/LMCS-3(1:7)2007), Definitions 2.2 to 2.5 in the numbering
  of arXiv:cs/0701138v2 (not read; unverified).
