# Droste–Gastin theorem: weighted automata equal weighted monadic logic

Over a commutative semiring, the formal power series recognized by weighted finite automata are exactly those defined by sentences of restricted weighted monadic second-order logic, in which universal quantifiers are applied only to suitably simple formulas.

**Theorem (Droste and Gastin, 2007).** Let $K$ be a commutative semiring and $\Sigma$ a finite alphabet; words are finite, their positions are $1, \dots, |w|$, and a series is a map $r : \Sigma^{\ast} \to K$. A series is *recognizable* if it is computed by a weighted finite automaton over $K$ (the value of a word is the sum, over all runs, of the product of the initial weight, the transition weights and the final weight). *Weighted MSO formulas* are given by the grammar

$$
\varphi ::= k \mid P_a(x) \mid \neg P_a(x) \mid x \le y \mid \neg (x \le y) \mid x \in X \mid \neg (x \in X) \mid \varphi \vee \varphi \mid \varphi \wedge \varphi \mid \exists x\, \varphi \mid \exists X\, \varphi \mid \forall x\, \varphi \mid \forall X\, \varphi
$$

with $k \in K$, $a \in \Sigma$, first-order variables $x, y$ and second-order variables $X$; negation is applied only to atomic formulas. For a word $w$ and an assignment $\sigma$ of positions and sets of positions to the free variables, the semantics $[\![\varphi]\!](w, \sigma) \in K$ is: $k$ for the constant $k$; $1$ or $0$ for an atomic formula according as it holds or not (and the reverse for its negation); the sum for $\vee$ and the product for $\wedge$; the sum over all positions (respectively all sets of positions) of $w$ for $\exists x$ (respectively $\exists X$); and the product over all positions (respectively all sets of positions) for $\forall x$ (respectively $\forall X$). A formula is *unambiguous* if it belongs to the syntactically defined class of the source, which contains the atomic formulas and their negations and is closed under the source's unambiguous connectives and quantifiers; every unambiguous formula takes only the values $0$ and $1$ and coincides with its classical Boolean meaning, and the characteristic series of every MSO-definable language (with free variables encoded in an extended alphabet) is the semantics of an unambiguous formula. A *recognizable step function* is a series $\sum_{i=1}^{l} k_i\, \mathbf{1}_{L_i}$ with $k_i \in K$ and recognizable languages $L_i$ (over the extended alphabet that encodes the free variables). A formula is *restricted* if every subformula $\forall X\, \psi$ has $\psi$ unambiguous and every subformula $\forall x\, \psi$ has $[\![\psi]\!]$ a recognizable step function; there is no restriction on $\wedge$ in the commutative case. Then $r$ is recognizable if and only if $r = [\![\varphi]\!]$ for a restricted weighted MSO sentence $\varphi$; the same holds for restricted sentences that use second-order quantification only in an existential prefix. Unrestricted weighted MSO is strictly more expressive in general: for example over the natural numbers, $\forall x\, \forall y\, 2$ defines $w \mapsto 2^{|w|^2}$, which no weighted automaton computes.

## Expansion

From a weighted automaton, a restricted sentence existentially guesses the run with one second-order variable per transition, checks with an unambiguous formula that the guess is a run (Boolean conditions such as "every position carries exactly one transition and consecutive transitions match" are expressed unambiguously), and multiplies the weights with $\forall x$ applied to a recognizable step function that returns the weight of the transition at $x$, together with the initial and final weights. Conversely, by induction on restricted formulas: constants and atomic formulas are recognizable; $\vee$ is a sum of recognizable series; $\wedge$ is the Hadamard (pointwise) product, recognizable over a commutative semiring by the product construction; $\exists x$ and $\exists X$ are projections that erase a track of the extended alphabet; $\forall X\, \psi$ with $\psi$ unambiguous is the characteristic series of an MSO-definable language, which is recognizable by Büchi's theorem; and $\forall x\, \psi$ with $[\![\psi]\!] = \sum_i k_i \mathbf{1}_{L_i}$ (the $L_i$ may be taken pairwise disjoint) is computed by an automaton that reads $w$, tracks for each position $x$ which $L_i$ contains the word with $x$ marked, using a deterministic automaton for the partition, and multiplies the corresponding $k_i$.

Key unstated prerequisites needed before this node is ready for formalization:

- Weighted automata over a commutative semiring, and closure of recognizable series under sum, Hadamard product and projection.
- The encoding of assignments of free variables as words over $\Sigma \times \{0, 1\}^{V}$ and the validity condition for first-order tracks.
- The source's definition of unambiguous formulas and the lemma that every MSO formula has an unambiguous equivalent with the same Boolean meaning.
- Büchi's theorem on MSO-definable languages of finite words, and the construction for $\forall x$ over recognizable step functions.

## Depends on

- [Weighted automata over a semiring](../weighted-automata-and-rational-series/part-01/weighted-automata-over-a-semiring.md)
- [Kleene–Schützenberger theorem](../weighted-automata-and-rational-series/part-01/kleene-schutzenberger-theorem.md)
- [MSO-definable languages are regular](../../../omega-automata-and-games/monadic-logic-on-infinite-words/mso-definable-languages-are-regular.md)

## Proof depends on

- [Weighted automata over a semiring](../weighted-automata-and-rational-series/part-01/weighted-automata-over-a-semiring.md)
- [Kleene–Schützenberger theorem](../weighted-automata-and-rational-series/part-01/kleene-schutzenberger-theorem.md)
- [MSO-definable languages are regular](../../../omega-automata-and-games/monadic-logic-on-infinite-words/mso-definable-languages-are-regular.md)

## Sources

- M. Droste and P. Gastin, "Weighted automata and weighted logics", *Theoretical Computer Science* 380 (2007), 69–86, [https://doi.org/10.1016/j.tcs.2007.02.055](https://doi.org/10.1016/j.tcs.2007.02.055) (main theorem).
