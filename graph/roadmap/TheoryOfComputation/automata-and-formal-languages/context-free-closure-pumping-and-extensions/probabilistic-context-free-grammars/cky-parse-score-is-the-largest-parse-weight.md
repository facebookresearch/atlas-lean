# The CKY parse score is the largest weight of a parse of the span

Let $G$ have a finite terminal alphabet, a finite nonterminal alphabet with start symbol $S$, and a finite rule set in [Chomsky normal form](../../context-free-grammars-and-parsing/chomsky-normal-form/is-chomsky-normal-form.md) none of whose rules has an empty right side, so that every rule is $A \to B\,C$ with nonterminals $B, C$ or $A \to a$ with a terminal $a$. Let $q$ be [normalized rule weights](../../context-free-grammars-and-parsing/probabilistic-context-free-grammars-the-inside-r/is-normalized.md) on $G$: $q(r) \ge 0$ for every rule $r$ of $G$, and for every nonterminal the weights of its rules sum to $1$. Fix a sentence $x_1 \dots x_n$ of $n \ge 1$ terminals and let $\pi$ be its [max-product CKY parse score](max-product-cky-parse-score.md) for $G$ and $q$.

For a span $1 \le i \le j \le n$ and a nonterminal $X$, let $T(i, j, X)$ be the set of [valid derivation trees](../../context-free-grammars-and-parsing/probabilistic-context-free-grammars-the-inside-r/is-valid-tree.md) with [root](../../context-free-grammars-and-parsing/probabilistic-context-free-grammars-the-inside-r/root-of.md) $X$ and [yield](../../context-free-grammars-and-parsing/probabilistic-context-free-grammars-the-inside-r/yield-of.md) $x_i \dots x_j$. Write $w_q(t)$ for the [weight](../../context-free-grammars-and-parsing/probabilistic-context-free-grammars-the-inside-r/weight-of.md) of a tree $t$, the product of the weights of the rules it uses. Then, for every span $1 \le i \le j \le n$ and every nonterminal $X$:

- if $T(i, j, X)$ is nonempty, then $\pi(i, j, X) = \max_{t \in T(i, j, X)} w_q(t)$;
- if $T(i, j, X)$ is empty, then $\pi(i, j, X) = 0$.

In particular, for the start symbol $S$, $\pi(1, n, S)$ is the largest weight of a parse tree of the whole sentence, and $0$ if the sentence has no parse tree. The value $0$ is a convention for the absent case, not a test for it: a span that has parse trees, all of weight $0$, also scores $0$.

## Expansion

Collins specifies the trees by root and yield, without a depth parameter. For a finite representation, [a tree's depth is at most the length of its yield](../../context-free-grammars-and-parsing/probabilistic-context-free-grammars-the-inside-r/depth-of-le-length.md). Here that length is $j-i+1$. The [membership characterization](../../context-free-grammars-and-parsing/probabilistic-context-free-grammars-the-inside-r/mem-trees-up-to-iff.md) therefore identifies $T(i,j,X)$ with the [bounded tree set](../../context-free-grammars-and-parsing/probabilistic-context-free-grammars-the-inside-r/trees-up-to.md) at that depth: the bound excludes no valid tree for this span. This is a consequence of the two lemmas, not an extra condition on a parse.

## Example

Take the rules, with their weights,

| Rule | Weight | Rule | Weight |
| --- | ---: | --- | ---: |
| $S \to NP\;VP$ | $1$ | $NP \to \text{they}$ | $0.3$ |
| $VP \to V\;NP$ | $0.7$ | $NP \to \text{stars}$ | $0.3$ |
| $VP \to VP\;PP$ | $0.3$ | $NP \to \text{telescopes}$ | $0.3$ |
| $NP \to NP\;PP$ | $0.1$ | $NP \to \text{saw}$ | $0$ |
| $PP \to P\;NP$ | $1$ | $V \to \text{saw}$ | $1$ |
| | | $P \to \text{with}$ | $1$ |

The weights of the rules of each nonterminal sum to $1$, and every rule has one of the two allowed forms. The sentence is *they saw stars with telescopes*, so $x_1 = \text{they}, \dots, x_5 = \text{telescopes}$.

- **Ambiguity with unequal weights.** The span *saw stars with telescopes* has two parse trees rooted at $VP$. Attaching the prepositional phrase to the verb phrase ($VP \to VP\;PP$ at the top) gives weight $0.3 \cdot 0.7 \cdot 1 \cdot 0.3 \cdot 1 \cdot 1 \cdot 0.3 = 0.0189$; attaching it to the noun phrase ($VP \to V\;NP$ above $NP \to NP\;PP$) gives $0.7 \cdot 1 \cdot 0.1 \cdot 0.3 \cdot 1 \cdot 1 \cdot 0.3 = 0.0063$. The recursion finds $\pi(2, 5, VP) = 0.0189$, the larger weight, at split $s = 3$ with $VP \to VP\;PP$; the split $s = 2$ with $VP \to V\;NP$ gives $0.0063$. The whole sentence has exactly these two parses below $S \to NP\;VP$, and $\pi(1, 5, S) = 1 \cdot 0.3 \cdot 0.0189 = 0.00567$. [Summing over trees](../../context-free-grammars-and-parsing/probabilistic-context-free-grammars-the-inside-r/inside-eq-tree-sum.md) instead counts both parses: $0.0189 + 0.0063 = 0.0252$ for the verb phrase.
- **Impossible span.** The span *they saw* has no parse tree rooted at any nonterminal, so $\pi(1, 2, X) = 0$ for every $X$. For $X = S$ the only term of the recursion is $q(S \to NP\;VP)\,\pi(1, 1, NP)\,\pi(2, 2, VP) = 1 \cdot 0.3 \cdot 0 = 0$, since no rule rewrites $VP$ as *saw*.
- **Valid parse of weight zero.** The noun reading $NP \to \text{saw}$ has weight $0$. The span *saw* therefore has a parse tree rooted at $NP$, of weight $0$, and $\pi(2, 2, NP) = 0$: the same score as the impossible span, although a parse exists.

## Proof sketch

By induction on $j - i$, following the source. A one-word span has at most one tree rooted at $X$, the leaf for $X \to x_i$, since a binary node yields at least two words; its weight is the leaf weight. For $i < j$, no leaf yields $x_i \dots x_j$, and every tree in $T(i, j, X)$ consists of a rule $X \to Y\,Z$, a split point $s$, a tree in $T(i, s, Y)$ and a tree in $T(s + 1, j, Z)$, with weight $q(X \to Y\,Z)$ times the weights of the two subtrees; conversely every such choice gives a tree in $T(i, j, X)$. For a fixed rule and split with nonempty child tree sets, all factors are nonnegative, so choosing a largest-weight tree on each side attains the largest product. It need not be the only way to attain it: a zero rule weight makes every such product zero. A choice for which one side has no tree contributes the value $0$ to the maximum, which never exceeds the weight of a tree; when $T(i, j, X)$ is empty, every choice is of this kind, or there is none, and the score is $0$.

## Depends on

- [Max-product CKY parse score of a span](max-product-cky-parse-score.md)
- [Chomsky normal form](../../context-free-grammars-and-parsing/chomsky-normal-form/is-chomsky-normal-form.md)
- [Normalized PCFG](../../context-free-grammars-and-parsing/probabilistic-context-free-grammars-the-inside-r/is-normalized.md)
- [Valid derivation trees](../../context-free-grammars-and-parsing/probabilistic-context-free-grammars-the-inside-r/is-valid-tree.md)
- [Root of a derivation tree](../../context-free-grammars-and-parsing/probabilistic-context-free-grammars-the-inside-r/root-of.md)
- [Yield of a derivation tree](../../context-free-grammars-and-parsing/probabilistic-context-free-grammars-the-inside-r/yield-of.md)
- [Weight of a derivation tree](../../context-free-grammars-and-parsing/probabilistic-context-free-grammars-the-inside-r/weight-of.md)

## Proof depends on

- [Valid trees of bounded depth with given root and yield](../../context-free-grammars-and-parsing/probabilistic-context-free-grammars-the-inside-r/trees-up-to.md): the finite tree representation used in the expansion.
- [Max-product CKY parse score of a span](max-product-cky-parse-score.md): unfold the defining recurrence on each shorter span.
- [Every derivation tree yields a nonempty word](../../context-free-grammars-and-parsing/probabilistic-context-free-grammars-the-inside-r/yield-of-ne-nil.md)
- [A derivation tree is no deeper than its yield is long](../../context-free-grammars-and-parsing/probabilistic-context-free-grammars-the-inside-r/depth-of-le-length.md)
- [Membership in the bounded tree set](../../context-free-grammars-and-parsing/probabilistic-context-free-grammars-the-inside-r/mem-trees-up-to-iff.md)
- [Binary rule bodies are exactly the binary rules](../../context-free-grammars-and-parsing/probabilistic-context-free-grammars-the-inside-r/mem-bin-rules-iff.md).
- [Characterization of branch trees](../../context-free-grammars-and-parsing/probabilistic-context-free-grammars-the-inside-r/mem-branch-trees-iff.md): the binary rule, split and two subtrees in the induction step.
- [The bounded tree set at depth d + 1](../../context-free-grammars-and-parsing/probabilistic-context-free-grammars-the-inside-r/trees-up-to-succ.md)
- [Leaf trees of a one-letter word](../../context-free-grammars-and-parsing/probabilistic-context-free-grammars-the-inside-r/leaf-trees-singleton.md)
- [No leaf tree yields a word of length two or more](../../context-free-grammars-and-parsing/probabilistic-context-free-grammars-the-inside-r/leaf-trees-cons-cons.md)
- [Valid trees have nonnegative weight under nonnegative rule weights](../../context-free-grammars-and-parsing/probabilistic-context-free-grammars-the-inside-r/weight-of-nonneg-of-valid.md)

## Sources

- Michael Collins, [*Probabilistic Context-Free Grammars (PCFGs)*](https://www.cs.columbia.edu/~mcollins/courses/nlp2011/notes/pcfgs.pdf), Columbia University lecture notes: §3.2, Definition 1, p. 7, PCFGs and the probability of a tree as the product of its rule parameters; §3.4.1, Definition 2, p. 11, Chomsky normal form; §3.4.2, pp. 12–13, $T(i, j, X)$, $\pi(i, j, X)$ as the highest score of a tree in $T(i, j, X)$ with $\pi(i, j, X) = 0$ when $T(i, j, X)$ is empty, the base case and equation (1); Figure 6, p. 14, whose output is $\pi(1, n, S) = \max_{t \in T(s)} p(t)$; §3.4.3, pp. 15–16, the justification of the recursion.
