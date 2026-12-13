# A tagged union of grammar languages is a chain exactly when they are disjoint

Let $G_1,G_2$ be context-free grammars over the same finite alphabet $\Sigma$. Give $\Sigma$ an arbitrary linear order and add two fresh letters $0,1$, both above every letter of $\Sigma$ and incomparable with each other. In polynomial time one can construct a context-free grammar $H$ with language

$$
L(H)=\{u0:u\in L(G_1)\}\;\cup\;\{v1:v\in L(G_2)\}.
$$

In the induced lexicographic order, $L(H)$ is a chain if and only if $L(G_1)\cap L(G_2)=\varnothing$.

## Depends on

- [Context-free languages](../grammars-and-pushdown-automata/context-free-languages.md)
- [Antichain growth of a language](antichain-growth-of-a-language.md)
- [Polynomial-time computable functions](../../complexity-classes/the-classes-p-np-and-conp/is-poly-time.md)

## Proof depends on

- [Context-free languages are closed under letter maps](../closure-and-pumping/closure-properties-of-context-free-languages/map.md)
- [Finite languages are context-free](../closure-and-pumping/closure-properties-of-context-free-languages/of-finite.md)
- [Closure of context-free languages under concatenation](../closure-and-pumping/closure-properties-of-context-free-languages/mul.md)
- [Closure of context-free languages under union](../closure-and-pumping/closure-properties-of-context-free-languages/add.md)

## Sources

- David Mestel, [“Widths of Regular and Context-Free Languages”](https://doi.org/10.4230/LIPIcs.FSTTCS.2019.49), FSTTCS 2019, LIPIcs 150, article 49, §5, Definition 35 and Lemma 37 and its proof, pp. 49:10–49:11.
