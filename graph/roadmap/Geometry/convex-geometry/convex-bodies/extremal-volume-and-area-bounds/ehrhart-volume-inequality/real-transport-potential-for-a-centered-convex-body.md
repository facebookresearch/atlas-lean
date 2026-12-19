# Real transport potential for a centered convex body

**Theorem (Berman and Berndtsson, as used in Chapter 8, §2).** Let $n\ge 1$ and let $K\subset\mathbb R^n$ be compact and convex with nonempty interior and barycenter $0$. Write $h_K(x)=\sup_{y\in K}\langle y,x\rangle$ for its support function. There is a smooth strictly convex function $\varphi:\mathbb R^n\to\mathbb R$ such that $\nabla\varphi$ is a diffeomorphism onto $\operatorname{int}(K)$ and, for some finite constant $C$,

$$ (\nabla\varphi)_*(e^{-\varphi(x)}\,dx)=\mathbf 1_K(y)\,dy,\qquad |\varphi(x)-h_K(x)|\le C\quad(x\in\mathbb R^n). $$

Here $dx$ and $dy$ are Lebesgue measure, $\mathbf 1_K$ is the indicator of $K$, and the subscript $*$ denotes pushforward of measures.

## Sources

- OpenAI, [*Ten Advances in Mathematics and Theoretical Computer Science*](https://cdn.openai.com/pdf/ten-proofs-oai.pdf), preprint, Chapter 8, §2, p. 221, equation (3) and the paragraph immediately following it, citing Berman and Berndtsson’s Theorem 1.1.
