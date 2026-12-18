# Model checking parametric timed CTL over one-clock parametric timed automata is undecidable

When parameters may occur both in a discrete-time timed automaton with one parametric clock and in the timed CTL formula, and the formula may use equality constraints, no algorithm decides the model checking problem.

**Parametric timed automata.** Fix a finite set $\Theta$ of parameters ranging over $\mathbb N$ and a single clock $x$. A *parametric timed automaton* $\mathsf A=(Q,E,\mathsf L,\mathsf I)$ has a finite set $Q$ of states, edges $E\subseteq Q\times\{0,1\}\times\mathsf G\times2^{\{x\}}\times Q$ carrying a time increment $\tau\in\{0,1\}$, a guard from the set $\mathsf G$ of conjunctions of comparisons of $x$ with linear terms over $\Theta$, and an optional reset of $x$, a labeling $\mathsf L$ of states by atomic propositions and an invariant $\mathsf I(q)\in\mathsf G$ for each state. Time is discrete: under a parameter valuation $v$, a transition $(q,x)\xrightarrow{\tau}(q',x')$ is allowed if $x$ satisfies $\mathsf I(q)$ under $v$, some edge $(q,\tau,g,r,q')$ has its guard $g$ satisfied by $x+\tau$ under $v$, $x'$ is $0$ if the edge resets $x$ and $x+\tau$ otherwise, and $x'$ satisfies $\mathsf I(q')$ under $v$ (Definition 2.3); runs are infinite and non-Zeno.

**Parametric timed CTL.** A PTCTL formula is a block of quantifiers over parameters followed by a quantifier-free temporal formula built from atomic propositions, comparisons of linear terms over the parameters, Boolean connectives, $\mathsf{EX}$, and the timed until operators $\varphi\,\mathsf{EU}_{\sim\alpha}\,\varphi$ and $\varphi\,\mathsf{AU}_{\sim\alpha}\,\varphi$, where $\sim\in\{<,\le,=,\ge,>\}$ and $\alpha$ is a linear term over the parameters; $\varphi\,\mathsf{EU}_{\sim\alpha}\,\psi$ holds at a configuration if some run reaches, after a duration $t$ with $t\sim\alpha$, a configuration satisfying $\psi$, with $\varphi$ holding before, and $\varphi\,\mathsf{AU}_{\sim\alpha}\,\psi$ is the same with every run in place of some run. As in Definition 2.5 of the source, an atomic proposition $\sigma$ holds at $(q, x)$ iff some run starts at $(q, x)$ and $\sigma \in \mathsf L(q)$, a comparison $\alpha \sim \beta$ holds iff some run starts at $(q, x)$ and $v(\alpha) \sim v(\beta)$, and $\mathsf{EX}\,\varphi$ holds iff some run from $(q, x)$ has its second configuration satisfying $\varphi$; negation and $\mathsf{AU}$ carry no such condition. So at a labelled configuration from which no run starts, $\sigma$ and even $0 = 0$ are false while $\neg\sigma$ is true. The *model checking problem* asks, given $\mathsf A$, a configuration $(q,x_0)$ and a PTCTL sentence $f$, whether $(q,x_0)\models f$.

**Theorem (Bruyère and Raskin).** For every sentence $\Phi$ of Presburger arithmetic with divisibility one can construct a parametric timed automaton $\mathsf A$ with one parametric clock, a configuration $(q,x_0)$ and a PTCTL formula $f$ such that $\Phi$ is true if and only if $(q,x_0)\models f$. Consequently, the model checking problem for PTCTL over discrete-time parametric timed automata with one parametric clock is undecidable.

The formulas produced use only the subscript $=$ in the timed until operators, and equality is what causes undecidability: for the fragment F-PTCTL, which forbids $=$ in the subscripts of both $\mathsf{EU}$ and $\mathsf{AU}$ and also forbids $>$ and $\ge$ in the subscripts of $\mathsf{AU}$ (Definition 3.1), the source shows that model checking and parameter synthesis are decidable (Corollaries 3.11 and 3.12). A footnote to Definition 3.1 records that the decidability proof given in the preliminary version for the larger fragment that also allows $\mathsf{AU}_{>\alpha}$ and $\mathsf{AU}_{\ge\alpha}$ contains a mistake.

## Depends on


- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Parametric timed automata](../../../TheoryOfComputation/omega-automata-and-games/timed-automata/parametric-timed-automata/parametric-timed-automata.md)

## Proof depends on


- [Finite-run durations of the one-clock divisibility gadget](../model-checking-for-computation-tree-logic/one-clock-divisibility-gadget-durations.md)
- [An exact-time CTL formula tests divisibility in the merged automaton](../model-checking-for-computation-tree-logic/merged-ptctl-divisibility-test.md)
- [The one-alternation fragment of Presburger arithmetic with divisibility is undecidable](../../model-theory/undecidable-theories/expansions-of-presburger-arithmetic/one-alternation-presburger-arithmetic-with.md)

## Expansion

Undecidability already holds in the one-alternation fragment of Presburger arithmetic with divisibility. The gadget duration result and the merged-automaton test account for each atom $z\mid z'$ with positive right-hand operand, including the role of the sink in supplying a non-Zeno continuation. The remaining steps are to justify the effective conversion to the prenex form (3.1), with atoms $z=\alpha$, $z>\alpha$, and $z\mid z'$ with positive right-hand operand, and to verify the sentence translation. Use the quantified variables as parameters. Show that the common initial configuration admits a non-Zeno run for every valuation, specifying a live initial configuration also when the input has no divisibility atoms. This run condition is needed for the direct PTCTL comparisons $z=\alpha$ and $z>\alpha$ to agree with arithmetic truth. Finally, verify that the atomwise correspondence is preserved by negation and the Boolean connectives and by copying the arithmetic quantifier prefix onto the parameters.

## Sources

- V. Bruyère and J.-F. Raskin, "Real-time model-checking: parameters everywhere", *Logical Methods in Computer Science* 3(1), paper 7, 2007, doi:[10.2168/LMCS-3(1:7)2007](https://doi.org/10.2168/LMCS-3(1:7)2007); read in arXiv:cs/0701138v2 ([arXiv](https://arxiv.org/abs/cs/0701138v2)): Definitions 2.2 to 2.5 (parametric timed automata and PTCTL) in Section 2, and the normal form (3.1), Theorem 3.2 with its proof, Corollary 3.3, Remark 3.4 (equality), Definition 3.1 (the fragment F-PTCTL) with its footnote, and Corollaries 3.11 (model checking) and 3.12 (parameter synthesis) in Section 3.
