# A marked grammar star has exponential antichain growth exactly when the original language is not a chain

Let $G$ be a context-free grammar over a finite partially ordered alphabet $\Sigma$. Adjoin a fresh letter $0$ above every letter of $\Sigma$, keeping the original order on $\Sigma$. In polynomial time one can construct a context-free grammar $H$ with language

$$
L(H)=\{u0 : u\in L(G)\}^*.
$$

The star denotes finite concatenation, including the empty word. With the induced lexicographic orders, $L(H)$ has exponential antichain growth if and only if $L(G)$ is **not** a chain.

If $L(G)$ is a chain, its marked words form a prefix-free chain, whose star is a chain. If $u,v\in L(G)$ are incomparable, the marked words $u0,v0$ are still incomparable, and $\{u0,v0\}^*\subseteq L(H)$ contains an exponential antichain.

## Depends on

- [Context-free languages](../grammars-and-pushdown-automata/context-free-languages.md)
- [Antichain growth of a language](antichain-growth-of-a-language.md)
- [Polynomial-time computable functions](../../complexity-classes/the-classes-p-np-and-conp/is-poly-time.md)

## Proof depends on

- [Appending suffixes to words when neither is a prefix of the other](lexicographic-comparability-under-concatenation.md)
- [The Kleene star of a prefix-free chain is a chain](kleene-star-of-a-prefix-free-chain.md)
- [The Kleene star of an antichain is a quasiantichain](kleene-star-of-an-antichain.md)
- [An exponential quasiantichain contains an exponential antichain](exponential-antichain-in-a-quasiantichain.md)
- [Context-free languages are closed under letter maps](../closure-and-pumping/closure-properties-of-context-free-languages/map.md)
- [Finite languages are context-free](../closure-and-pumping/closure-properties-of-context-free-languages/of-finite.md)
- [Closure of context-free languages under concatenation](../closure-and-pumping/closure-properties-of-context-free-languages/mul.md)
- [Closure of context-free languages under Kleene star](../closure-and-pumping/closure-properties-of-context-free-languages/kstar.md)

## Sources

- David Mestel, [“Widths of Regular and Context-Free Languages”](https://doi.org/10.4230/LIPIcs.FSTTCS.2019.49), FSTTCS 2019, LIPIcs 150, article 49, §5, Definition 35 and Lemma 39 and its proof, pp. 49:10–49:11.
