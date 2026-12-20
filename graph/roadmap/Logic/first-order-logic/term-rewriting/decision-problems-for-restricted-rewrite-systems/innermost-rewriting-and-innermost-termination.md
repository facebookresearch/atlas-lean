# Innermost rewriting and innermost termination

A rewrite step of a term rewriting system is *innermost* when every proper subterm of the reduced subterm is irreducible, and the system is *innermost terminating* when no infinite derivation consists solely of innermost steps.

Let $\Sigma$ be a finite signature, a finite set of function symbols each with a nonnegative integer arity, those of arity $0$ being the *constants*, and let $X$ be a set of variables. Terms of $T(\Sigma, X)$ and finite [term rewriting systems](../../automated-deduction/term-rewriting-systems.md) over $\Sigma$ are as on that page (the source requires the rule set to be finite, p. 3).

The set $\mathrm{Pos}(t)$ of *positions* of a term $t \in T(\Sigma, X)$ consists of finite sequences of positive integers defined recursively as follows: if $t$ is a variable then $\mathrm{Pos}(t) = \{\lambda\}$, where $\lambda$ is the empty sequence; if $t = f(t_1, \dots, t_m)$ for a symbol $f \in \Sigma$ of arity $m \ge 0$, then

$$
\mathrm{Pos}(t) = \{\lambda\} \cup \{\, i.p : 1 \le i \le m,\ p \in \mathrm{Pos}(t_i) \,\},
$$

which equals $\{\lambda\}$ when $m = 0$ (a constant). The *subterm* $t|_p$ of $t$ at $p \in \mathrm{Pos}(t)$ is defined by $t|_\lambda = t$ and $f(t_1, \dots, t_m)|_{i.p} = t_i|_p$ for $1 \le i \le m$. The *replacement* $t[s]_p$ of the subterm of $t$ at $p \in \mathrm{Pos}(t)$ by a term $s$ is defined by $t[s]_\lambda = s$ and $f(t_1, \dots, t_m)[s]_{i.p} = f(t_1, \dots, t_{i-1}, t_i[s]_p, t_{i+1}, \dots, t_m)$. Write $p_1 > p_2$ (saying $p_1$ is *below* $p_2$) when $p_2$ is a proper prefix of $p_1$, that is, $p_1 = p_2.p'_2$ for some nonempty sequence $p'_2$.

For a finite term rewriting system $R$ over $\Sigma$, let $\to_R$ be its rewrite relation on $T(\Sigma, X)$ as on [Term rewriting systems](../../automated-deduction/term-rewriting-systems.md). A step of $\to_R$ at position $p \in \mathrm{Pos}(s)$, written $s \to_{R, p} t$, is a step with $s|_p = \sigma(l)$ and $t = s[\sigma(r)]_p$ for some rule $l \to r \in R$ and substitution $\sigma$. A term $s \in T(\Sigma, X)$ is *$R$-irreducible* (or in *$R$-normal form*) if there is no term $t \in T(\Sigma, X)$ such that $s \to_R t$.

A rewrite step $s \to_{R, p} t$ is an *innermost rewrite step* if $s|_{p'}$ is $R$-irreducible for every position $p' \in \mathrm{Pos}(s)$ with $p' > p$ (for a leaf position $p$, where no $p' \in \mathrm{Pos}(s)$ satisfies $p' > p$, this condition holds vacuously). Say that $s$ *innermost rewrites in one step* to $t$ if there exists a position $p \in \mathrm{Pos}(s)$ such that $s \to_{R, p} t$ is an innermost rewrite step. An *innermost derivation* from $s_0$ is a sequence $s_0, s_1, s_2, \dots$ of terms in $T(\Sigma, X)$ in which each $s_i$ innermost rewrites in one step to $s_{i+1}$. The system $R$ is *innermost terminating from $s$* if there is no infinite innermost derivation starting from $s$, and $R$ is *innermost terminating* on $T(\Sigma, X)$ if it is innermost terminating from every term $s \in T(\Sigma, X)$: when $T(\Sigma, X)$ is nonempty, the one-step innermost rewrite relation on $T(\Sigma, X)$ is [terminating](../abstract-reduction-system.md); when $T(\Sigma, X)$ is empty (no constants in $\Sigma$ and $X$ empty), $R$ is vacuously innermost terminating.

## Remarks

Section 2 of the source defines signatures, positions, subterms, replacement, the below order on positions, finite term rewrite systems, rewrite steps at a position and derivations (p. 3), and then defines termination from a term, termination, $R$-irreducibility (normal form) and innermost rewrite steps, noting that reachability and termination for innermost rewriting are defined in the corresponding way (p. 4). The empty term set case ($T(\Sigma, X) = \emptyset$) is noted because [abstract reduction system](../abstract-reduction-system.md) assumes a nonempty carrier.

The source's claims beyond the statement above. Section 2 also extends innermost rewriting and innermost termination to rewriting modulo a permutative theory $E$ (p. 4).

## Depends on

- [Term rewriting systems](../../automated-deduction/term-rewriting-systems.md)
- [Abstract reduction system](../abstract-reduction-system.md)

## Proof depends on

None.

## Sources

- L. Barguñó, G. Godoy, E. Huntingford and A. Tiwari, "Termination of Rewriting with Right-Flat Rules Modulo Permutative Theories", *Logical Methods in Computer Science* 6(3:8), 2010, pp. 1-20, <https://doi.org/10.2168/LMCS-6(3:8)2010>; read in the journal's PDF (identical to [arXiv:1006.0706v3](https://arxiv.org/abs/1006.0706v3), with the journal's page numbers): Section 2, pp. 3-4 (positions, subterms, replacement, below order, finite term rewrite systems, rewrite steps at a position, normal forms, termination, innermost rewrite steps and innermost termination).
