# Linear context-free rewriting system

Linear context-free rewriting systems abstract what context-free grammars, tree-adjoining grammars and head grammars share. Their derivation trees are context-free, but a nonterminal may derive a bounded tuple of possibly discontinuous strings instead of a single string. The tuple components are combined by linear, non-erasing operations.

**Definition (string form).** A *linear context-free rewriting system* consists of:

- a finite terminal alphabet $\Sigma$;
- a finite set of nonterminals $N$, each $B$ with a *fan-out* $\varphi(B) \ge 1$, and a start symbol $S$ with $\varphi(S) = 1$;
- a finite set of rules $B \to f(B_1, \dots, B_r)$ with $r \ge 0$.

In a rule, $f : (\Sigma^*)^{\varphi(B_1)} \times \dots \times (\Sigma^*)^{\varphi(B_r)} \to (\Sigma^*)^{\varphi(B)}$ is defined by

$$f\big((x_{1,1}, \dots, x_{1,\varphi(B_1)}), \dots, (x_{r,1}, \dots, x_{r,\varphi(B_r)})\big) = (z_1, \dots, z_{\varphi(B)}),$$

where each $z_j$ is a concatenation of terminal strings and argument variables $x_{q,p}$, and every argument variable occurs exactly once in $z_1 \cdots z_{\varphi(B)}$. This is the linear and non-erasing condition. For $r = 0$, $f$ is a constant tuple of terminal strings. The tuples *derived* from $B$ form the least family closed under the rules. The language is the set of strings $w$ such that the $1$-tuple $(w)$ is derived from $S$.

A context-free grammar is the case where every fan-out is $1$. A production $B \to u_1 B_1 u_2 \cdots u_r B_r u_{r+1}$ becomes $f(x_1, \dots, x_r) = u_1 x_1 u_2 \cdots u_r x_r u_{r+1}$. A tree-adjoining grammar is captured with fan-out $2$ for derived auxiliary trees: a pair records the yield to the left and to the right of the foot, and adjoining wraps a pair around the string spanned by the node where it adjoins.

**Example.** With $\varphi(B) = 2$, the rules $S \to f(B)$ with $f((x_1, x_2)) = x_1 x_2$, $B \to g(B)$ with $g((x_1, x_2)) = (a x_1 b, c x_2 d)$, and $B \to (\varepsilon, \varepsilon)$ generate $\{a^n b^n c^n d^n : n \ge 0\}$.

Because each rule is linear and non-erasing, the Parikh vector of a derived tuple equals the sum of those of the arguments plus a constant depending only on the rule. This is the starting point for semilinearity and polynomial-time recognition of these languages.

## Depends on

- [Context-free languages](../../context-free-grammars-and-parsing/context-free-grammars/context-free-languages.md)

## Proof depends on

None.

## Sources

- K. Vijay-Shanker, D. J. Weir and A. K. Joshi, "Characterizing structural descriptions produced by various grammatical formalisms", in *Proceedings of the 25th Annual Meeting of the Association for Computational Linguistics (ACL 1987)*, 1987, 104–111, [doi:10.3115/981175.981190](https://doi.org/10.3115/981175.981190), [ACL Anthology P87-1015](https://aclanthology.org/P87-1015/). Section 4.1 (definition of LCFRS: finite elementary structures, linear non-erasing composition operations, context-free derivation trees, the CFG and TAG instances); Section 4.3 (string-tuple representation f((x₁,…,x_{n₁}),(y₁,…,y_{n₂})) = (z₁,…,z_{n₃}) with each x_j and y_k used exactly once).
