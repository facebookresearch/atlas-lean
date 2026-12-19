# Linear context-free rewriting system

Linear context-free rewriting systems abstract what context-free grammars, tree-adjoining grammars and head grammars share. Their derivation trees are context-free, but a nonterminal may derive a bounded tuple of possibly discontinuous strings instead of a single string. The tuple components are combined by linear, non-erasing operations.

**Definition (string form).** A *linear context-free rewriting system* consists of:

- a finite terminal alphabet $\Sigma$;
- a finite set of nonterminals $N$, each $B$ with a *fan-out* $\varphi(B) \ge 1$, and a start symbol $S$ with $\varphi(S) = 1$;
- a finite list of rules $B \to f(B_1, \dots, B_r)$ with $r \ge 0$, where the child occurrences $B_1, \dots, B_r$ are ordered and may repeat a nonterminal.

In a rule, $f : (\Sigma^*)^{\varphi(B_1)} \times \dots \times (\Sigma^*)^{\varphi(B_r)} \to (\Sigma^*)^{\varphi(B)}$ is defined by

$$f\big((x_{1,1}, \dots, x_{1,\varphi(B_1)}), \dots, (x_{r,1}, \dots, x_{r,\varphi(B_r)})\big) = (z_1, \dots, z_{\varphi(B)}),$$

where each $z_j$ is a concatenation of terminal symbols and argument variables $x_{q,p}$, and every argument variable occurs exactly once in $z_1 \cdots z_{\varphi(B)}$. This is the linear and non-erasing condition. For $r = 0$, $f$ is a constant tuple of terminal strings. A tuple is *derived* from $B$ if it is $f(t_1, \dots, t_r)$ for a rule $B \to f(B_1, \dots, B_r)$ and tuples $t_q$ derived from $B_q$; derivations are finite. The language is the set of strings $w$ such that the $1$-tuple $(w)$ is derived from $S$.

## Remarks

The source's claims beyond the statement above.

- The derived tuples are [exactly those lying in every family closed under the rules](derives-iff-forall-closed.md), so they form the least such family.
- A context-free grammar is the case where every fan-out is $1$: [its fan-out-one translation](of-context-free-fan-out.md) [has the same language](of-context-free-language.md).
- With fan-out $2$ for an auxiliary nonterminal, [a four-block grammar](four-block-grammar-fan-out-true.md) [generates exactly the words $0^n 1^n 2^n 3^n$](mem-four-block-grammar-language-iff.md).

## Sources

- K. Vijay-Shanker, D. J. Weir and A. K. Joshi, "Characterizing structural descriptions produced by various grammatical formalisms", in *Proceedings of the 25th Annual Meeting of the Association for Computational Linguistics (ACL 1987)*, 1987, 104–111, [doi:10.3115/981175.981190](https://doi.org/10.3115/981175.981190), [ACL Anthology P87-1015](https://aclanthology.org/P87-1015/). Section 4.1 (definition of LCFRS: finite elementary structures, linear non-erasing composition operations, context-free derivation trees, the CFG and TAG instances); Section 4.3 (string-tuple representation f((x₁,…,x_{n₁}),(y₁,…,y_{n₂})) = (z₁,…,z_{n₃}) with each x_j and y_k used exactly once).
