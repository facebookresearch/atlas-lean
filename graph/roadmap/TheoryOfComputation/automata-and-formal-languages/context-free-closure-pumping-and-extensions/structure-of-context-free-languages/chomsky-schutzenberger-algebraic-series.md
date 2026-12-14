# Chomsky–Schützenberger enumeration theorem

The generating function counting the words of each length in an unambiguous context-free language is an algebraic power series with rational coefficients.

**Theorem (Chomsky and Schützenberger, 1963).** A context-free grammar is $G = (N, \Sigma, R, S)$ with finite disjoint alphabets $N$ (nonterminals) and $\Sigma$ (terminals), finite productions $R \subseteq N \times (N \cup \Sigma)^{\ast}$ and start symbol $S$; $L(G) = \{w \in \Sigma^{\ast} : S \Rightarrow^{\ast} w\}$. $G$ is *unambiguous* if every $w \in L(G)$ has exactly one leftmost derivation. If $L = L(G)$ for an unambiguous $G$, then the power series

$$
f_L(x) = \sum_{n \ge 0} |L \cap \Sigma^n|\, x^n \in \mathbb{Z}[[x]]
$$

is algebraic over $\mathbb{Q}(x)$: there is a nonzero polynomial $P(x, y) \in \mathbb{Q}[x, y]$ with $P(x, f_L(x)) = 0$.

## Expansion

*Trim and separate the empty word.* Remove the nonterminals that are not useful (not reachable from $S$, or deriving no terminal word); this keeps $L(G)$ and unambiguity. Write $f_L = e + g$ with $e = 1$ if $\varepsilon \in L$ and $e = 0$ otherwise, where $g$ counts the nonempty words of $L$; $f_L$ is algebraic iff $g$ is. For a useful nonterminal $A$, unambiguity of $G$ implies that every word derived from $A$ has exactly one leftmost derivation from $A$ (two derivations from $A$ of the same word would give two derivations from $S$ of a word of $L$); in particular a trimmed unambiguous grammar has no derivation $A \Rightarrow^{+} A$, which rules out unit cycles. A useless unit-cycle subsystem such as $B \to B$ must be removed first: it contributes the equation $f_B = f_B$, which has every power series as a solution and would destroy the uniqueness used below.

*A proper system.* The trimmed unambiguous grammar can be transformed into an unambiguous grammar for $L \setminus \{\varepsilon\}$ in Chomsky normal form (every production $A \to BC$ or $A \to a$), with the same number of derivations of each nonempty word. Replace every terminal by the variable $x$ and each nonterminal $A$ by an unknown series $g_A$ without constant term: the productions give the polynomial system $g_A = \sum_{A \to BC} g_B g_C + c_A x$, where $c_A$ is the number of productions $A \to a$. By unambiguity, the coefficient of $x^n$ in $g_A$ is the number of words of length $n$ derived from $A$, so $g = g_S$. The system is *proper* (no constant terms, and every monomial on the right has degree at least $2$ in the unknowns or contains $x$), hence it has a unique solution in power series without constant term, obtained as the limit of the iteration starting from $0$.

*Algebraicity.* The unique solution of a proper polynomial system over $\mathbb{Q}[x]$ is algebraic: eliminating the other unknowns (for instance by resultants or Gröbner bases, using that the solution set near the origin is zero-dimensional by the Jacobian criterion) yields a nonzero $P(x, y) \in \mathbb{Q}[x, y]$ with $P(x, g_S) = 0$. Then $f_L = e + g_S$ satisfies $P(x, f_L - e) = 0$.

Key unstated prerequisites needed before this node is ready for formalization:

- Trimming to useful nonterminals preserves the language and unambiguity, and a trimmed unambiguous grammar has no derivation $A \Rightarrow^{+} A$
- Conversion of an unambiguous grammar to an unambiguous Chomsky normal form grammar for $L \setminus \{\varepsilon\}$ with the same derivation counts
- Proper polynomial systems over formal power series and the uniqueness of their solution without constant term
- Algebraicity of the components of the unique solution of a proper polynomial system (elimination theory)

## Depends on

- [A classical inherently ambiguous context-free language](../../context-free-grammars-and-parsing/ambiguity-of-context-free-grammars/inherently-ambiguous-lang.md)
- [The Chomsky–Schützenberger theorem](../chomsky-sch-tzenberger-theorem/chomsky-schutzenberger.md)

## Proof depends on

- [A classical inherently ambiguous context-free language](../../context-free-grammars-and-parsing/ambiguity-of-context-free-grammars/inherently-ambiguous-lang.md)
- [The Chomsky–Schützenberger theorem](../chomsky-sch-tzenberger-theorem/chomsky-schutzenberger.md)

## Sources

- N. Chomsky and M. P. Schützenberger, "The algebraic theory of context-free languages", in *Computer Programming and Formal Systems*, Studies in Logic and the Foundations of Mathematics 35, North-Holland, 1963, 118–161, [https://doi.org/10.1016/S0049-237X(08)72023-8](https://doi.org/10.1016/S0049-237X(08)72023-8) (algebraicity of the generating function of an unambiguous language).
