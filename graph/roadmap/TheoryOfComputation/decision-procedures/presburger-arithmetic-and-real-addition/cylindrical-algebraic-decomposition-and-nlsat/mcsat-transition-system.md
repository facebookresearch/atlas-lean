# Model-Constructing Satisfiability Calculus (MCSAT)

The Model-Constructing Satisfiability Calculus (MCSAT) generalizes CDCL to trails mixing Boolean literal assignments and concrete first-order variable assignments $x \mapsto \alpha$, invoking a theory explanation procedure over a finite literal basis $\mathcal{B}$ whenever the trail becomes infeasible.

Let $T$ be a first-order theory and let $\mathcal{C}_0$ be a finite initial set of quantifier-free $T$-clauses over Boolean and first-order variables. Fix a finite *basis* $\mathcal{B}$ of literals (containing all literals of $\mathcal{C}_0$ and closed under negation) from which explanations and learned clauses are drawn.

**Definition (de Moura–Jovanović, Section 2, Figures 1–3).** An *MCSAT state* is either $\mathrm{sat}$, $\mathrm{unsat}$, a search state $\langle M, \mathcal{C} \rangle$, or a conflict-analysis state $\langle M, \mathcal{C} \rangle \vdash C$, where:

- $M$ is a *trail* mixing decided literals $L$, propagated literals $D \to L$ (justified by a clause $D$ or a theory explanation $E$), and decided model assignments $x \mapsto \alpha$ assigning a concrete domain value $\alpha$ to an unassigned first-order variable $x \in \mathrm{vars}_T(\mathcal{C})$ consistently with $M$;
- $\mathcal{C} \supseteq \mathcal{C}_0$ is the current clause set, where every learned clause is a clause over $\mathcal{B}$ entailed by $\mathcal{C}_0$ modulo $T$ (while each explanation returned by $\mathrm{explain}$ is a $T$-valid theory lemma over $\mathcal{B}$);
- $C$ (in conflict-analysis state) is a conflict clause entailed by $\mathcal{C}_0$ modulo $T$ that evaluates to false under $M$.

The MCSAT transition rules (de Moura–Jovanović 2013, Figures 1–3) comprise:

- *Clausal search rules (Figure 1):* `Decide`, `Propagate`, `Conflict`, `Sat`, and `Forget`;
- *Clausal conflict-analysis rules (Figure 2):* `Resolve`, `Consume`, `Backjump`, `Unsat`, and `Learn`;
- *Theory search and conflict rules (Figure 3):*
  - `T-Propagate`: for an unassigned $L \in \mathcal{B}$ whose negation makes $\llbracket M, \neg L \rrbracket$ infeasible, append $E \to L$ where $E = \mathrm{explain}(\llbracket M, \neg L \rrbracket)$ is a valid theory lemma over $\mathcal{B}$;
  - `T-Decide`: assign an unassigned $x \in \mathrm{vars}_T(\mathcal{C})$ to a value $\alpha$ keeping $\llbracket M, x \mapsto \alpha \rrbracket$ consistent;
  - `T-Conflict`: when $M$ is infeasible, transition to $\langle M, \mathcal{C} \rangle \vdash E$ with $E = \mathrm{explain}(\mathit{false}, M)$ over $\mathcal{B}$;
  - `T-Consume` and `T-Backjump-Decide`: drop an irrelevant model assignment $x \mapsto \alpha$ when $C$ remains false without it (`T-Consume`), or backjump across $x \mapsto \alpha$ by deciding a literal $L \in C$ that becomes undefined upon removing $x \mapsto \alpha$ (`T-Backjump-Decide`).

## Depends on

- [DPLL modulo theories transition system](../../satisfiability-modulo-theories/dpll-modulo-theories-transition-system.md)

## Proof depends on

- [DPLL modulo theories transition system](../../satisfiability-modulo-theories/dpll-modulo-theories-transition-system.md)

## Sources

- L. de Moura and D. Jovanović, "A model-constructing satisfiability calculus", in *VMCAI 2013*, LNCS 7737, Springer, 2013, pp. 1–16, [doi:10.1007/978-3-642-35873-9_1](https://doi.org/10.1007/978-3-642-35873-9_1), author's copy [https://dddejan.github.io/papers/mcsat-vmcai2013.pdf](https://dddejan.github.io/papers/mcsat-vmcai2013.pdf) (Sections 2.1–2.3, Figures 1–3: MCSAT states, mixed trails, finite basis $\mathcal{B}$, clausal search and conflict rules, and theory rules).
