# The action-model calculus with common knowledge

Let $L$ be an action-friendly base logic for the finite nonempty set $I$ of agents, and use the language EAL+C of action-model formulas with common knowledge, in which $C_GF$ is the common knowledge of $F$ among the agents of $G\subseteq I$. For $G\subseteq I$ write $E_GF$ for the conjunction of $K_aF$ over $a\in G$ (everybody in $G$ knows $F$; the empty conjunction is $\top$). For an action model $A$ with relations $Q_a$, write $Q_G^*$ for the reflexive and transitive closure of $\bigcup_{a\in G}Q_a$ on the events of $A$.

The theorems of $\mathrm{EAL}_C(L)$, written $\mathrm{EAL}_C(L)\vdash F$, form the least set of EAL+C formulas that contains

- every instance of the axiom schemes of the theory $\mathrm{EAL}(L)$ of [epistemic action logic](derivable.md), with its formula metavariables ranging over EAL+C formulas;
- the composition scheme $[A,e][B,f]F\leftrightarrow[A;B,(e,f)]F$ whenever both sides are in the language;
- for every $G\subseteq I$ and all formulas $F,H$, the distribution scheme $C_G(F\to H)\to(C_GF\to C_GH)$, the mix scheme $C_GF\leftrightarrow(F\land E_GC_GF)$ and the induction scheme $C_G(F\to E_GF)\to(F\to C_GF)$;

and that is closed under the rules of $\mathrm{EAL}(L)$ (modus ponens, modal necessitation and action necessitation), under common-knowledge necessitation (from $F$, infer $C_GF$), and under the following action and common-knowledge rule. Let $(A,e)$ be a pointed action model, $G\subseteq I$, $F$ a formula, and let $H_x$ be a formula for each event $x$ of $A$. If, for every event $f$ with $e\mathrel{Q_G^*}f$, the formula

$$
H_f\to\Bigl([A,f]F\land\bigl(\operatorname{pre}(f)\to\bigwedge_{a\in G}\ \bigwedge_{f\,Q_a\,g}K_aH_g\bigr)\Bigr)
$$

is a theorem, then $H_e\to[A,e]C_GF$ is a theorem. Here $\operatorname{pre}(f)$ is the precondition of $f$, and the inner conjunction is over the $a$-successors $g$ of $f$ in $A$.

For composition, the events of $A;B$ are pairs $(x,y)$ of events of $A$ and $B$. Agent $a$ relates $(x,y)$ to $(x',y')$ exactly when $x\,Q^A_a\,x'$ and $y\,Q^B_a\,y'$. The precondition at $(x,y)$ is $\operatorname{pre}_A(x)\land[A,x]\operatorname{pre}_B(y)$: the first update must be possible and make the second precondition true. This is an explicit additional scheme here, not one of the four inherited reduction schemes. The identification $((w,x),y)\mapsto(w,(x,y))$ preserves the updated worlds, relations and valuations, hence also paths for common knowledge.

## Depends on

- [Action-model formulas with common knowledge](common-knowledge-formula.md)
- [Theorems of epistemic action logic](derivable.md)
- [Reduction axioms for epistemic action logic](reduction-axioms.md)
- [Action-friendly modal logics](action-friendly-logic.md)
- [Action models](action-model.md)

## Proof depends on

None.

## Sources

- A. Baltag and B. Renne, *Dynamic Epistemic Logic*, Stanford Encyclopedia of Philosophy, Fall 2026 edition, [Appendix G §3, “The axiomatic theory EAL_C”](https://plato.stanford.edu/archives/fall2026/entries/dynamic-epistemic/appendix-G-EAL.html#CK): the axiom schemes and rules of the theory EAL of §3.3, the three schemes for common knowledge, common-knowledge necessitation and the action and common-knowledge rule. The source writes $[a]$ for $K_a$, $[B]$ for $E_B$, $[B*]$ for $C_B$, $R_B$ for the group relation of the action model and $G_x$ for the formulas called $H_x$ here, and notes that the theory is also called AMC by van Ditmarsch, van der Hoek and Kooi (2007).
