# Counter system of a quadratic word equation

Lin and Majumdar turn the rewriting of a quadratic word equation by Levi's method into a counter system. Its control states are the rewritten equations, its counters are the lengths of the variables, and each rewriting step tests and lowers the counter of the variable it shortens.

Let $A$ be a finite alphabet of constants and $E$ a quadratic word equation $L = R$, each variable occurring at most twice in $LR$, with set of variables $V$ disjoint from $A$. For a word $w$ over $A \cup V$, a variable $x$ and a word $u$, write $w[u/x]$ for $w$ with every occurrence of $x$ replaced by $u$, and $E[u/x]$ for the equation obtained by doing so on both sides.

**Levi's method** is the following nondeterministic rewriting relation $E \Rightarrow E'$ on quadratic equations.

- *Erasing a leading variable.* If one side of $E$ begins with a variable $y$, then $E'$ may be $E[\varepsilon/y]$: this guesses that $y$ is the empty word.
- *Removing a nonempty prefix.* Let $E$ be $\alpha w_1 = \beta w_2$ with $\alpha, \beta \in A \cup V$, where each of $\alpha, \beta$ that is a variable is guessed to be nonempty.
  - (P1) If $\alpha$ and $\beta$ are the same symbol, then $E'$ is $w_1 = w_2$.
  - (P2) If $\alpha \in A$ and $\beta \in V$, then $E'$ is $w_1[\alpha\beta/\beta] = \beta\, w_2[\alpha\beta/\beta]$.
  - (P3) If $\alpha \in V$ and $\beta \in A$, then $E'$ is $\alpha\, w_1[\beta\alpha/\alpha] = w_2[\beta\alpha/\alpha]$.
  - (P4) If $\alpha$ and $\beta$ are distinct variables, guess which is a prefix of the other. If $\alpha \preceq \beta$, then $E'$ is $w_1[\alpha\beta/\beta] = \beta\, w_2[\alpha\beta/\beta]$; if $\beta \preceq \alpha$, then $E'$ is $\alpha\, w_1[\beta\alpha/\alpha] = w_2[\beta\alpha/\alpha]$.

Each step keeps the equation quadratic and never makes it longer, so only finitely many equations, at most exponentially many in $|E| = |LR|$, are reachable from $E$.

The **counter system of $E$** is the [counter system](counter-systems-with-presburger-transitions.md) $\mathcal C(E) = (V, Q, \Delta)$. It has one counter for each variable of $E$, standing for the length of that variable, and the control states $Q = \{E' : E \Rightarrow^* E'\}$. For each step $E_1 \Rightarrow E_2$ with $E_1, E_2 \in Q$ there is a transition $(E_1, \Phi, E_2)$, whose formula $\Phi$ is

- $(y = 0) \wedge \mathrm{ID}$ if the step erases the leading variable $y$;
- $\mathrm{ID}$ for a step (P1);
- $\mathrm{DEC}_\beta$ for a step (P2), and $\mathrm{DEC}_\alpha$ for a step (P3);
- $\mathrm{SUB}_{\beta,\alpha}$ for a step (P4) with $\alpha \preceq \beta$, and $\mathrm{SUB}_{\alpha,\beta}$ for a step (P4) with $\beta \preceq \alpha$.

For example, for the equation $xy = yz$ the step (P4) with $x \preceq y$ gives $xy = yz$ again, a loop with formula $\mathrm{SUB}_{y,x}$, and erasing $x$ gives $y = yz$ with formula $(x = 0) \wedge \mathrm{ID}$.

## Depends on

- [Counter systems with Presburger transitions](counter-systems-with-presburger-transitions.md)
- [Quadratic, regular and regular-ordered word equations](restricted-classes-of-word-equations.md)

## Proof depends on

None.

## Expansion

This is a definition. Levi's method is a variant of the [Nielsen transformations](nielsen-transformations.md) of Day and Manea; it differs from them in its length-reducing steps, and results are not transferred between the two variants without proof. In the counter system, the guards of the formulas record the guesses of the steps: an erased variable has length $0$, a variable guessed nonempty has positive length, and in (P4) the prefix $\alpha \preceq \beta$ has positive length at most that of $\beta$. Each step that shortens a variable lowers its counter by the length of the removed prefix and leaves the other counters unchanged.

## Sources

- Anthony W. Lin and Rupak Majumdar, "Quadratic Word Equations with Length Constraints, Counter Systems, and Presburger Arithmetic with Divisibility", *Logical Methods in Computer Science* 17(4:4), 2021, <https://doi.org/10.46298/lmcs-17(4:4)2021>; numbers from the accepted version arXiv:2007.15478v6: Section 3.1 (Levi's method, rules (P1)–(P4), finiteness of the reachable equations) and Section 4 (the counter system $\mathcal C(E)$, transitions (r1) and (r2), and Figure 3 for $xy = yz$).
