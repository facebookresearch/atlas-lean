# Quadratic Greibach normal form for proper context-free grammars

A [proper context-free grammar](../elimination-of-empty-and-unit-productions/is-reduced.md) has
neither an empty production nor a production whose right-hand side is a single nonterminal. It is
in *quadratic Greibach normal form* when every production has the form
$A \to a B_1 \cdots B_m$, where $a$ is a terminal and $m \le 2$.

**Theorem.** From every proper context-free grammar one can effectively construct an equivalent
context-free grammar in quadratic Greibach normal form.

## Depends on

- [Greibach normal form](is-greibach-normal-form.md)
- [Reduced grammars](../elimination-of-empty-and-unit-productions/is-reduced.md)

## Proof depends on

- [Chomsky normal form theorem](../chomsky-normal-form/exists-chomsky-normal-form.md)
- [The $\varepsilon$-eliminated grammar generates the nonempty words](../elimination-of-empty-and-unit-productions/eps-grammar-language.md)
- [Productions of the $\varepsilon$-eliminated grammar come from productions of the original grammar](../elimination-of-empty-and-unit-productions/cases-of-mem-eps-grammar-rules.md)

## Sources

- J.-M. Autebert, J. Berstel and L. Boasson, "Context-Free Languages and Pushdown Automata",
  in G. Rozenberg and A. Salomaa (eds.), *Handbook of Formal Languages*, vol. 1, Springer,
  1997, pp. 111–174, doi:[10.1007/978-3-642-59136-5_3](https://doi.org/10.1007/978-3-642-59136-5_3):
  §3.2, definition of quadratic Greibach normal form, printed p. 125, and Theorem 3.2, printed
  p. 126.
