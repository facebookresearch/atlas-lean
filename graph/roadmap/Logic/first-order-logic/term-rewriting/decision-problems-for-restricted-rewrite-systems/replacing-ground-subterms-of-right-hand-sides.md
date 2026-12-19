# Replacing a non-constant ground proper subterm of right-hand sides by a new constant preserves termination

Replacing a non-constant ground term that is a proper subterm of some right-hand side by a new constant $c$, in all right-hand sides of a finite term rewriting system, and adding the rule that rewrites $c$ to that term, does not change whether the system is terminating.

**Lemma (Barguñó, Godoy, Huntingford and Tiwari).** Let $R$ be a finite [term rewriting system](../../automated-deduction/term-rewriting-systems.md) over a finite signature $\Sigma$, with terms over $\Sigma$ and a set $X$ of variables, and let $u$ be a *ground* term over $\Sigma$, one in which no variable occurs, that is not a constant and is a proper subterm of the right-hand side of some rule of $R$. Let $c$ be a constant not in $\Sigma$, and for a term $t$ let $t[u := c]$ be the term obtained from $t$ by replacing every occurrence of $u$ by $c$. *Step b)* turns $R$ into the term rewriting system

$$
R' = \{c \to u\} \cup \{\, l \to r[u := c] : (l \to r) \in R \,\}
$$

over $\Sigma \cup \{c\}$. Call a system over a signature *terminating* when its rewrite relation on the terms over that signature and $X$ is [terminating](../abstract-reduction-system.md). Then $R$ is terminating if and only if $R'$ is terminating (the case of Lemma 3.3 of the source without a theory).

## Remarks

The source states: "step b) If there is a non-constant ground term $u$ that is a proper subterm of a right-hand side of a rule in $R$, then create a new constant $c$, replace all occurrences of $u$ in the right-hand sides of the rules of $R$ by $c$, and add the rule $c \to u$ to $R$. Formally, the new TRS $R'$ is $\{c \to u\} \cup \{l \to \mathrm{NF}_{u \to c}(r) \mid (l \to r) \in R\}$." (p. 6), where "When there is a unique normal form reachable from a given term $t$ using $R$, it is denoted by $\mathrm{NF}_R(t)$. When $R$ is singleton, say $R = \{l \to r\}$, then $\mathrm{NF}_R(t)$ will also be written as $\mathrm{NF}_{l \to r}(t)$." (p. 4). Its proof of Lemma 3.3 is the sentence "The preservation of termination for the case of step b) is proved analogously." (p. 6), after the proof of Lemma 3.2.

The source's claims beyond the statement above. "**Lemma 3.3.** *Let $R$ be a TRS. Let $E$ be a permutative theory. Let $R'$ be obtained from $R$ by applying step b). Then, $R/E$ is (innermost) terminating if and only if $R'/E$ is (innermost) terminating.*" (p. 7), with "Given a TRS $R$ and a set of equations $E$, a term $s$ rewrites into a term $t$ with $R$ modulo $E$ in one step, denoted $s \to_{R/E} t$, if $s \to_E^* \to_R \to_E^* t$ holds." and "When $E$ contains just permutative rules we say that $E$ is a permutative theory." (p. 4). The page states the lemma for the empty theory $E$, for which $\to_{R/E}$ is $\to_R$, the case the source uses for flat systems: "Combining Theorem 8.1 with Lemmas 3.2 and 3.3, we have the following result." (p. 19).

## Depends on

- [Term rewriting systems](../../automated-deduction/term-rewriting-systems.md)
- [Abstract reduction system](../abstract-reduction-system.md)

## Sources

- L. Barguñó, G. Godoy, E. Huntingford and A. Tiwari, "Termination of Rewriting with Right-Flat Rules Modulo Permutative Theories", *Logical Methods in Computer Science* 6(3:8), 2010, pp. 1–20, <https://doi.org/10.2168/LMCS-6(3:8)2010>; read in the journal's PDF, which is the file of [arXiv:1006.0706v3](https://arxiv.org/abs/1006.0706v3) and carries the journal's page numbers: Section 2, p. 4 (normal forms, rewriting modulo a set of equations and permutative theories), Section 3, pp. 6–7 (step b), the proof of Lemma 3.2 and Lemma 3.3), and Section 8, p. 19 (their use for Theorem 8.2).
