# Lebesgue measure of a half-open box

Let $\iota$ be a finite set and let $a,b\in\mathbb R^\iota$. The half-open box $\prod_{i\in\iota}[a_i,b_i)=\{x\in\mathbb R^\iota : a_i\le x_i<b_i\text{ for every }i\in\iota\}$ has Lebesgue measure $\prod_{i\in\iota}\max(b_i-a_i,0)$: the product of its side lengths $b_i-a_i$ when $a_i\le b_i$ for every $i$, and $0$ otherwise, when the box is empty. For $\iota$ empty, $\mathbb R^\iota$ is a single point, which is the box, and its measure is the empty product $1$.

Here Lebesgue measure on $\mathbb R^\iota$ is the product of copies of Lebesgue measure on the Borel σ-algebra of $\mathbb R$, as in [Lebesgue measure on $\mathbb R^n$](lebesgue-measure-on-rn.md).
