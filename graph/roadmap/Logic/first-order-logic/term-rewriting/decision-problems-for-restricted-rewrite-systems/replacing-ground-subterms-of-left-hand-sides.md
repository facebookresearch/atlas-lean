# Replacing a non-constant ground proper subterm of left-hand sides by a new constant preserves termination

Replacing a non-constant ground term that is a proper subterm of some left-hand side by a new constant $c$, in all left-hand sides of a finite term rewriting system, and adding the rule that rewrites that term to $c$, does not change whether the system is terminating.

**Lemma (Barguñó, Godoy, Huntingford and Tiwari).** Let $R$ be a finite [term rewriting system](../../automated-deduction/term-rewriting-systems.md) over a finite signature $\Sigma$, with terms over $\Sigma$ and a set $X$ of variables, and let $u$ be a *ground* term over $\Sigma$, one in which no variable occurs, that is not a constant and is a proper subterm of the left-hand side of some rule of $R$. Let $c$ be a constant not in $\Sigma$, and for a term $t$ let $t[u := c]$ be the term obtained from $t$ by replacing every occurrence of $u$ by $c$. *Step a)* turns $R$ into the term rewriting system

$$
R' = \{u \to c\} \cup \{\, l[u := c] \to r : (l \to r) \in R \,\}
$$

over $\Sigma \cup \{c\}$. Call a system over a signature *terminating* when its rewrite relation on the terms over that signature and $X$ is [terminating](../abstract-reduction-system.md). Then $R$ is terminating if and only if $R'$ is terminating (the case of Lemma 3.2 of the source without a theory).

## Remarks

The source states: "step a) If there is a non-constant ground term $u$ that is a proper subterm of a left-hand side of a rule in $R$, then create a new constant $c$, replace all occurrences of $u$ in the left-hand sides of the rules of $R$ by $c$, and add the rule $u \to c$ to $R$. Formally, the new TRS $R'$ is $\{u \to c\} \cup \{\mathrm{NF}_{u \to c}(l) \to r \mid (l \to r) \in R\}$." (p. 6), where "When there is a unique normal form reachable from a given term $t$ using $R$, it is denoted by $\mathrm{NF}_R(t)$. When $R$ is singleton, say $R = \{l \to r\}$, then $\mathrm{NF}_R(t)$ will also be written as $\mathrm{NF}_{l \to r}(t)$." (p. 4).

The source's claims beyond the statement above. "**Lemma 3.2.** *Let $R$ be a TRS. Let $E$ be a permutative theory. Let $R'$ be obtained from $R$ by applying step a). Then, $R/E$ is (innermost) terminating if and only if $R'/E$ is (innermost) terminating.*" (p. 6), with "Given a TRS $R$ and a set of equations $E$, a term $s$ rewrites into a term $t$ with $R$ modulo $E$ in one step, denoted $s \to_{R/E} t$, if $s \to_E^* \to_R \to_E^* t$ holds." and "When $E$ contains just permutative rules we say that $E$ is a permutative theory." (p. 4). The page states the lemma for the empty theory $E$, for which $\to_{R/E}$ is $\to_R$, the case the source uses for flat systems: "Combining Theorem 8.1 with Lemmas 3.2 and 3.3, we have the following result." (p. 19).

## Depends on

- [Term rewriting systems](../../automated-deduction/term-rewriting-systems.md)
- [Abstract reduction system](../abstract-reduction-system.md)

## Sources

- L. Barguñó, G. Godoy, E. Huntingford and A. Tiwari, "Termination of Rewriting with Right-Flat Rules Modulo Permutative Theories", *Logical Methods in Computer Science* 6(3:8), 2010, pp. 1–20, <https://doi.org/10.2168/LMCS-6(3:8)2010>; read in the journal's PDF, which is the file of [arXiv:1006.0706v3](https://arxiv.org/abs/1006.0706v3) and carries the journal's page numbers: Section 2, p. 4 (normal forms, rewriting modulo a set of equations and permutative theories), Section 3, p. 6 (step a) and Lemma 3.2 with its proof), and Section 8, p. 19 (its use for Theorem 8.2).
