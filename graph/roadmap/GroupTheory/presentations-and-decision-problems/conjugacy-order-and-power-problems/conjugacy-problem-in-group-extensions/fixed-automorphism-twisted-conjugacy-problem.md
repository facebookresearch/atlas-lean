# Twisted conjugacy problem for a fixed automorphism

Let $G$ be a group, $n$ a natural number and $\pi \colon F_n \to G$ a homomorphism from the free group on $x_1, \dots, x_n$. A *signed word* is a finite sequence of letters $x_i^{\pm 1}$, and $\pi(w) \in G$ is the value of the signed word $w$. For an automorphism $\varphi$ of $G$, elements $g, h \in G$ are [$\varphi$-twisted conjugate](twisted-conjugacy-iff.md) if $h = \varphi(x)^{-1} g\, x$ for some $x \in G$.

For a fixed automorphism $\varphi$, the *twisted conjugacy problem* $\mathrm{TCP}_\varphi(G)$ is solvable for $\pi$ if $\pi$ is surjective, so that $\pi(x_1), \dots, \pi(x_n)$ generate $G$, and some algorithm decides, given two signed words $u$ and $v$, whether $\pi(u)$ and $\pi(v)$ are $\varphi$-twisted conjugate. The automorphism is not part of the input, and the algorithm may depend on it.

## Sources

- O. Bogopolski, A. Martino and E. Ventura, "Orbit decidability and the conjugacy problem for some extensions of groups", Transactions of the American Mathematical Society 362 (2010), no. 4, 2003–2036, https://doi.org/10.1090/S0002-9947-09-04817-X; Sections 1–2 of arXiv:0712.3104v1, definition of $\mathrm{TCP}_\varphi(G)$.
